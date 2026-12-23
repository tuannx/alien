#ifndef ALIEN_ML_RT_DW_STREAM_WIRE_H
#define ALIEN_ML_RT_DW_STREAM_WIRE_H

/* Sources and wire framing for rt_dw_stream.c (frame/mem logic in rt_dw_stream_leaves.aln). */
_Static_assert(sizeof(rt_dw_shard_hdr_t) == RT_DW_HEADER_BYTES &&
               offsetof(rt_dw_shard_hdr_t, offsets) == 64, "ALDW v1 layout");

typedef struct {
    int fd, kind;
    off_t pos, end;
    const uint8_t *memory;
    size_t at, len;
} DwSource;
enum { DW_FILE, DW_FD, DW_SOCKET, DW_MEM };
_Static_assert(DW_FILE == 0, "DW_FILE must match rt_dw_stream_leaves.aln");

/* Poll a cancellation descriptor alongside the stream, including while
 * waiting for the last bytes of a partial frame. */
static int dw_read_exact(DwSource *s, int stop, uint8_t *p, size_t len, bool boundary) {
    size_t done = 0;
    while (done < len) {
        struct pollfd fds[] = {{stop, POLLIN, 0}, {s->fd, POLLIN, 0}};
        int r = poll(fds, s->kind == DW_FILE ? 1 : 2, s->kind == DW_FILE ? 0 : -1);
        if (r < 0 && errno == EINTR) continue;
        if (r < 0) return RT_DW_IO;
        if (fds[0].revents) return RT_DW_STOPPED;
        if (fds[1].revents & POLLNVAL) return RT_DW_IO;
        if (s->kind != DW_FILE && !fds[1].revents) continue;
        uint64_t want = 0;
        int wrc = dw_fs_read_want(s->kind, len, done, (uint64_t)s->pos, (uint64_t)s->end,
                                  (uint64_t)SSIZE_MAX, boundary ? 1 : 0, &want);
        if (wrc != RT_DW_OK) return wrc;
        ssize_t n;
        if (s->kind == DW_FILE) {
            n = pread(s->fd, p + done, (size_t)want, s->pos);
            if (n == 0) return RT_DW_FORMAT; /* File was shortened. */
        } else if (s->kind == DW_SOCKET) n = recv(s->fd, p + done, (size_t)want, MSG_DONTWAIT);
        else n = read(s->fd, p + done, (size_t)want);
        if (n < 0 && (errno == EINTR || errno == EAGAIN || errno == EWOULDBLOCK)) continue;
        if (n < 0) return RT_DW_IO;
        if (!n) return boundary && !done ? RT_DW_EOF : RT_DW_FORMAT;
        if (s->kind == DW_FILE) s->pos += n;
        done += (size_t)n;
    }
    return RT_DW_OK;
}

static int dw_read_batch(void *ctx, uint8_t *scratch, size_t cap, int stop,
                         const uint8_t **frame, size_t *len) {
    DwSource *s = ctx;
    if (s->kind == DW_MEM) return dw_fs_mem_next(s->memory, s->len, &s->at, cap, frame, len);
    if (cap < RT_DW_HEADER_BYTES) return RT_DW_LIMIT;
    int rc = dw_read_exact(s, stop, scratch, RT_DW_HEADER_BYTES, true);
    if (rc == RT_DW_OK) rc = dw_fs_frame_size(scratch, cap, len);
    if (rc == RT_DW_OK) rc = dw_read_exact(s, stop, scratch + RT_DW_HEADER_BYTES, *len - RT_DW_HEADER_BYTES, false);
    if (rc == RT_DW_OK) *frame = scratch;
    return rc;
}

static int dw_rewind(void *ctx) {
    DwSource *s = ctx;
    s->pos = 0;
    s->at = 0;
    return RT_DW_OK;
}

static void dw_source_close(void *ctx) {
    DwSource *s = ctx;
    if (s->fd >= 0) close(s->fd);
    free(s);
}

static rt_dw_source_t dw_source_open(DwSource spec) {
    DwSource *s = malloc(sizeof(*s));
    if (!s) {
        if (spec.fd >= 0) close(spec.fd);
        errno = ENOMEM;
        return (rt_dw_source_t){0};
    }
    *s = spec;
    return (rt_dw_source_t){dw_read_batch, (spec.kind == DW_FILE || spec.kind == DW_MEM) ? dw_rewind : NULL,
                            dw_source_close, s};
}

rt_dw_source_t rt_dw_source_file_open(const char *path) {
    if (!path) { errno = EINVAL; return (rt_dw_source_t){0}; }
    int fd = open(path, O_RDONLY | O_CLOEXEC | O_NONBLOCK);
    if (fd < 0) return (rt_dw_source_t){0};
    struct stat info;
    int rc = fstat(fd, &info);
    if (rc || !S_ISREG(info.st_mode) || info.st_size < 0) {
        int err = rc ? errno : EINVAL;
        close(fd);
        errno = err;
        return (rt_dw_source_t){0};
    }
    return dw_source_open((DwSource){.fd = fd, .kind = DW_FILE, .end = info.st_size});
}

rt_dw_source_t rt_dw_source_fd_open(int fd) {
    int copy = fcntl(fd, F_DUPFD_CLOEXEC, 0);
    if (copy < 0) return (rt_dw_source_t){0};
    int type;
    socklen_t size = sizeof(type);
    bool sock = getsockopt(copy, SOL_SOCKET, SO_TYPE, &type, &size) == 0;
    if (sock && type != SOCK_STREAM) {
        close(copy);
        errno = EINVAL;
        return (rt_dw_source_t){0};
    }
    return dw_source_open((DwSource){.fd = copy, .kind = sock ? DW_SOCKET : DW_FD});
}

rt_dw_source_t rt_dw_source_mem_open(const void *buf, size_t len) {
    if (!dw_fs_mem_open_ok(buf, len)) { errno = EINVAL; return (rt_dw_source_t){0}; }
    return dw_source_open((DwSource){.fd = -1, .kind = DW_MEM, .memory = buf, .len = len});
}

#endif

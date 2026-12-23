/*
 * AlienDB Mobile Native C11 Core: POSIX S1-S10 storage adapter.
 *
 * Implements docs/ALIEN-DB-MOBILE-STORAGE-DESIGN.md sections 3, 4, 5, 6, 11:
 *   - Descriptor-relative openat/fstatat/unlinkat with O_CLOEXEC, O_NOFOLLOW,
 *     AT_SYMLINK_NOFOLLOW, and pre-unlink type verification.
 *   - Exact section 3.2 6-state edition classifier + evidence-of-use check.
 *   - Section 4 durability class detection (/proc/self/mountinfo allowlist on Linux).
 *   - Section 5 lifecycle protocols (ancestry/creation/destruction barriers,
 *     2-check finishing-destruction gate, S4 create, S7/S8 open, S9 destroy).
 *   - Section 6.3 flock + in-process mutex exclusion.
 *   - Section 6.4 cached boot_id, 64-entry data & intent quarantine registries
 *     with fail-closed overflow latches, .write-failed (ADMF), atomic
 *     zero-byte .intent-failed-<boot_id> / .intent-failed-unknown.
 *   - Section 3.3 16-handle LRU cache (<= 23 FDs total), dirty-eviction early
 *     flush, 448-entry succeeded early-flush table, short-pwrite retry, poisoning.
 *   - Section 6.5 free space (fstatvfs) + deterministic fault-injection hooks.
 */
#if !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif

#include "adm_store.h"
#include "adm_apple_hooks.h"
#include "adm_leaf_s.h"

#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#ifdef ADM_ENABLE_TEST_HOOKS
#include <stdatomic.h>
#endif
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/statvfs.h>
#if defined(__linux__)
#include <sys/syscall.h>
#endif
#include <sys/types.h>
#include <unistd.h>

#if defined(__linux__)
#include <sys/random.h>
#include <sys/sysmacros.h>
#endif

#ifndef O_CLOEXEC
#define O_CLOEXEC 0
#endif
#if !defined(O_NOFOLLOW) || (O_NOFOLLOW == 0)
#error "AlienDB Mobile POSIX mmap target requires real O_NOFOLLOW != 0"
#endif
#if !defined(__APPLE__) && !(defined(__linux__) && defined(O_PATH))
#error "AlienDB Mobile POSIX target requires Linux/Android O_PATH or Apple F_GETPATH (vec parent ancestry check)"
#endif

/* W12F/12L/12S/12Z adm_store_posix_leaf_s.aln prototypes: verbatim --emit-header (checked by posix_leaf_s_test). */
#pragma GCC visibility push(hidden)
int64_t adm_sp_s_name_dir_plan(int64_t mode, int64_t step, int64_t k);
int64_t adm_sp_s_pinned_fd(const uint8_t *nm_base, int64_t nm_len, int64_t m0, int64_t m1, int64_t lfd, int64_t lseq);
int64_t adm_sp_s_rows_copy(uint8_t *d_base, int64_t d_len, const uint8_t *s_base, int64_t s_len, int64_t n, int64_t w);
int64_t adm_sp_s_name_class(const uint8_t *nm_base, int64_t nm_len);
int64_t adm_sp_s_errno_status(int64_t site, int64_t err, const uint8_t *errs_base, int64_t errs_len);
int64_t adm_sp_s_comp_next(uint8_t *comp_base, int64_t comp_len, const uint8_t *rel_base, int64_t rel_len, int64_t pos);
int64_t adm_sp_s_boot_ok(const uint8_t *b_base, int64_t b_len);
int64_t adm_sp_s_intent_active(const uint8_t *nm_base, int64_t nm_len, const uint8_t *b_base, int64_t b_len);
int64_t adm_sp_s_intent_name(uint8_t *out_base, int64_t out_len, const uint8_t *b_base, int64_t b_len);
#pragma GCC visibility pop

#if (defined(__GNUC__) || defined(__clang__)) && defined(__ELF__)
__asm__(".hidden adm_s_put_u64_dec\n.hidden adm_s_put_i64_dec\n.hidden adm_s_slice_eq_ci\n"
        ".hidden adm_s_destroy_one_ed\n.hidden adm_s_parse_log_prefix\n"
        ".hidden adm_s_pu16\n.hidden adm_s_pu32\n.hidden adm_s_pu64\n.hidden adm_s_put_le");
#endif

/* Portable non-Apple stubs for adm_apple_hooks.h (Apple builds link adm_apple_hooks.m). */
#ifndef __APPLE__
AdmStatus adm_apple_exclude_backup(const char *path) { (void)path; return ADM_OK; }
AdmStatus adm_apple_set_protection(const char *path) { (void)path; return ADM_OK; }
uint64_t adm_apple_proc_available_memory(void) { return UINT64_MAX; }
bool adm_apple_read_boot_id(char *out, size_t cap) { (void)out; (void)cap; return false; }
#endif

/* --------------------------------------------------------------------------
 * Fault-injection and low-level POSIX I/O helpers
 * -------------------------------------------------------------------------- */

static bool fault_should_fail(AdmStore *store, AdmFaultOp op, const char *name, int *out_err) {
    if (store == NULL || store->faults.fail_op != op) return false;
    bool mok = (store->faults.fail_match_name == NULL || store->faults.fail_match_name[0] == '\0' ||
                (name != NULL && strstr(name, store->faults.fail_match_name) != NULL));
    int64_t fv[5] = { (int64_t)store->faults.fail_op, (int64_t)store->faults.fail_countdown,
                      (int64_t)store->faults.fail_errno, store->faults.fail_once ? 1 : 0, mok ? 1 : 0 };
    int64_t fire = adm_s_fault_check((int64_t)op, fv);
    store->faults.fail_op = (AdmFaultOp)fv[0]; store->faults.fail_countdown = (int)fv[1];
    if (fire != 0 && out_err != NULL) *out_err = (int)fv[2];
    return fire != 0;
}

static inline int open_dir_nf(int dirfd, const char *name) {
    return openat(dirfd, name, O_RDONLY | O_DIRECTORY | O_CLOEXEC | O_NOFOLLOW);
}

static inline int open_ro_nf(int dirfd, const char *name) {
    return openat(dirfd, name, O_RDONLY | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK);
}

static inline void close_fd_p(int *fd) {
    if (*fd >= 0) close(*fd);
    *fd = -1;
}

/* Zero-GC Alien-S name class: 1 = edition dir, 2 = S4-created engine file, 3 = later engine file, 0 = other/NULL. */
static int64_t name_class(const char *n) { return n ? adm_sp_s_name_class((const uint8_t *)n, strnlen(n, 33)) : 0; }

static void emit_step(AdmStore *store, const char *step_tag, const char *enc_name, const char *ed_id) {
    if (store != NULL && store->faults.step_hook != NULL) store->faults.step_hook(store->faults.step_hook_ctx, step_tag, enc_name, ed_id);
}

/* Platform errno values in adm_sp_s_errno_status slot order; the per-site policy (sites 0..19) lives in the leaf. */
static const int32_t k_errnos[17] = { ENOENT, ENOSPC, EDQUOT, ELOOP, ENOTDIR, EISDIR, ENXIO, EINVAL, ENOMEM,
                                      EAGAIN, EWOULDBLOCK, EOPNOTSUPP, ENOLCK, EEXIST, ESPIPE, EBADF, EROFS };

static AdmStatus errno_status(int64_t site, int err) {
    return (AdmStatus)adm_sp_s_errno_status(site, err, (const uint8_t *)k_errnos, (int64_t)sizeof(k_errnos));
}

static AdmStatus errno_to_write_status(int err) { return errno_status(3, err); }
static bool check_io_span(uint64_t off, size_t len) { return adm_s_check_io_span((int64_t)off, (int64_t)len) != 0; }
static inline int set_err(int *out_err, int e) { if (out_err != NULL) *out_err = e; return -1; }

#ifdef ADM_TEST_FAULT_INJECT
typedef ssize_t (*AdmTestPwriteHookFn)(int fd, const char *name, const uint8_t *buf, size_t len, uint64_t off,
                                       int *out_errno);
AdmTestPwriteHookFn g_adm_test_pwrite_hook = NULL;
#endif

static int pwrite_all(AdmStore *store, int fd, const char *name, const uint8_t *buf, size_t len, uint64_t off, int *out_err) {
    if (!check_io_span(off, len)) return set_err(out_err, EOVERFLOW);
    int ferr = 0;
    if (fault_should_fail(store, ADM_FAULT_FILE_WRITE, name, &ferr)) return set_err(out_err, ferr);
    for (size_t done = 0; done < len; ) {
        ssize_t n;
#ifdef ADM_TEST_FAULT_INJECT
        if (g_adm_test_pwrite_hook != NULL) {
            int herr = 0;
            n = g_adm_test_pwrite_hook(fd, name, buf + done, len - done, off + (uint64_t)done, &herr);
            if (n < 0) errno = (herr != 0) ? herr : EIO;
            else if ((size_t)n > len - done) { errno = EIO; n = -1; }
        } else { n = pwrite(fd, buf + done, len - done, (off_t)(off + (uint64_t)done)); }
#else
        n = pwrite(fd, buf + done, len - done, (off_t)(off + (uint64_t)done));
#endif
        if (n < 0) { if (errno == EINTR) continue; return set_err(out_err, errno); }
        if (n == 0) return set_err(out_err, EIO);
        done += (size_t)n;
    }
    return 0;
}

static int pread_all(int fd, uint8_t *buf, size_t len, uint64_t off, size_t *out_read, int *out_err) {
    if (!check_io_span(off, len)) return set_err(out_err, EOVERFLOW);
    size_t done = 0;
    while (done < len) {
        ssize_t n = pread(fd, buf + done, len - done, (off_t)(off + (uint64_t)done));
        if (n < 0) { if (errno == EINTR) continue; return set_err(out_err, errno); }
        if (n == 0) break;
        done += (size_t)n;
    }
    if (out_read != NULL) *out_read = done;
    return 0;
}

static int flush_fd_kind(AdmStore *store, int fd, const char *name, bool is_dir, int *out_err) {
    if (store != NULL) { if (is_dir) store->faults.flush_dir_count++; else store->faults.flush_file_count++; }
    int ferr = 0, rc;
    if (fault_should_fail(store, is_dir ? ADM_FAULT_DIR_FLUSH : ADM_FAULT_FILE_FLUSH, name, &ferr)) return set_err(out_err, ferr);
#if defined(__APPLE__)
    do { rc = fsync(fd); } while (rc < 0 && errno == EINTR);
#else
    do { rc = is_dir ? fsync(fd) : fdatasync(fd); } while (rc < 0 && errno == EINTR);
#endif
    return (rc < 0) ? set_err(out_err, errno) : rc;
}
static int flush_file_fd(AdmStore *store, int fd, const char *name, int *out_err) { return flush_fd_kind(store, fd, name, false, out_err); }
static int flush_dir_fd(AdmStore *store, int dirfd, const char *name, int *out_err) { return flush_fd_kind(store, dirfd, name, true, out_err); }

/* Open name under dirfd as a directory or (fstat-verified) regular file and flush it: 0, or -1 on any failure. */
static int flush_named(AdmStore *store, int dirfd, const char *name, bool is_dir) {
    int fd = is_dir ? open_dir_nf(dirfd, name) : open_ro_nf(dirfd, name);
    struct stat st;
    int rc = (fd >= 0 && (is_dir || (fstat(fd, &st) == 0 && S_ISREG(st.st_mode))))
             ? flush_fd_kind(store, fd, name, is_dir, NULL) : -1;
    if (fd >= 0) close(fd);
    return rc;
}

/* Verify entry type via fstatat(AT_SYMLINK_NOFOLLOW) before unlinkat (section 3.2). */
static AdmStatus safe_unlinkat(AdmStore *store, int dirfd, const char *name, bool want_dir, bool *was_present) {
    if (was_present != NULL) *was_present = false;
    int ferr = 0;
    if (fault_should_fail(store, ADM_FAULT_STAT, name, &ferr)) return errno_status(15, ferr);
    struct stat st;
    if (fstatat(dirfd, name, &st, AT_SYMLINK_NOFOLLOW) < 0) return errno_status(15, errno);
    if (was_present != NULL) *was_present = true;
    if (S_ISLNK(st.st_mode) || (want_dir ? !S_ISDIR(st.st_mode) : !S_ISREG(st.st_mode))) return ADM_ERR_CORRUPT;
    if (fault_should_fail(store, ADM_FAULT_UNLINK, name, &ferr)) return ADM_ERR_PERSIST_FAILED;
    if (unlinkat(dirfd, name, want_dir ? AT_REMOVEDIR : 0) < 0) return errno_status(15, errno);
    return ADM_OK;
}

/* Effective boot id (the override in mode 1, unknown in mode 2, else the cached boot), borrowed in place: *out and
 * its length, or NULL and -1 when the boot is unknown (an unterminated or invalid override reads as unknown). */
static int64_t eff_boot(const AdmStore *store, const uint8_t **out) {
    const char *src = (store->faults.override_boot_mode == 1) ? store->faults.override_boot_id : store->boot_id;
    int64_t sl = (int64_t)strnlen(src, ADM_MAX_BOOT_BYTES + 1u);
    bool ok = (store->faults.override_boot_mode == 1) ? adm_sp_s_boot_ok((const uint8_t *)src, sl) != 0
            : ((store->faults.override_boot_mode != 2) && store->boot_known);
    *out = ok ? (const uint8_t *)src : NULL;
    return ok ? sl : -1;
}

/* --------------------------------------------------------------------------
 * Initialization, CSPRNG, boot_id, and mountinfo durability class detection
 * -------------------------------------------------------------------------- */

static int read_fd_into(int fd, uint8_t *buf, size_t cap, bool exact, size_t *out_len) {
    size_t got = 0u;
    while (got < cap) {
        ssize_t n = read(fd, buf + got, cap - got);
        if (n < 0) { if (errno == EINTR) continue; return -1; }
        if (n == 0) break;
        got += (size_t)n;
    }
    if (out_len != NULL) *out_len = got;
    return (!exact || got == cap) ? 0 : -1;
}

static bool read_linux_boot_id(char *out, size_t cap) {
#if defined(__linux__)
    int fd = open("/proc/sys/kernel/random/boot_id", O_RDONLY | O_CLOEXEC);
    if (fd < 0) return false;
    char buf[ADM_MAX_BOOT_BYTES + 8];
    size_t len = 0u;
    int rc = read_fd_into(fd, (uint8_t *)buf, sizeof(buf) - 1u, false, &len);
    close(fd);
    if (rc < 0) return false;
    int64_t tlen = adm_s_boot_id_op((uint8_t *)buf, (int64_t)sizeof(buf), NULL, 0, 0, (int64_t)len);
    if (tlen <= 0 || adm_sp_s_boot_ok((const uint8_t *)buf, tlen) == 0 || (size_t)tlen + 1u > cap) return false;
    memcpy(out, buf, (size_t)tlen + 1u);
    return true;
#else
    return adm_apple_read_boot_id(out, cap);
#endif
}

AdmStatus adm_store_init(AdmStore *store, const char *root_path, const char *container_path) {
    if (store == NULL || root_path == NULL || root_path[0] == '\0') return ADM_ERR_BAD_ARG;
    size_t rlen = strlen(root_path), clen = (container_path != NULL) ? strlen(container_path) : 0u;
    if (rlen >= sizeof(store->root_path) || clen >= sizeof(store->container_path)) return ADM_ERR_BAD_ARG;
    memset(store, 0, sizeof(*store));
    memcpy(store->root_path, root_path, rlen + 1u);
    if (clen > 0u) memcpy(store->container_path, container_path, clen + 1u);
    if (adm_s_path_norm_and_contain((uint8_t *)store->root_path, (int64_t)sizeof(store->root_path), (int64_t)rlen,
                                    (uint8_t *)store->container_path, (int64_t)sizeof(store->container_path), (int64_t)clen) == 0) {
        memset(store, 0, sizeof(*store));
        return ADM_ERR_BAD_ARG;
    }
    if (pthread_mutex_init(&store->mu, NULL) != 0) return ADM_ERR_IO;
    store->slot_scratch = (uint8_t *)calloc(1u, ADM_SLOT_FRAME_HEAD + ADM_ADMN_SLOT_BYTES + ADM_SLOT_FRAME_TAIL);
    store->boot_known = read_linux_boot_id(store->boot_id, sizeof(store->boot_id));
    adm_store_reset_faults(store);
    return ADM_OK;
}

void adm_store_destroy(AdmStore *store) {
    if (store == NULL) return;
    free(store->slot_scratch); pthread_mutex_destroy(&store->mu); memset(store, 0, sizeof(*store));
}

uint8_t *adm_store_borrow_slot_buf(AdmStore *store) {
    if (store != NULL && store->slot_scratch != NULL) {
        pthread_mutex_lock(&store->mu);
        uint8_t *p = (!store->slot_scratch_in_use) ? (store->slot_scratch_in_use = true, store->slot_scratch) : NULL;
        pthread_mutex_unlock(&store->mu);
        if (p != NULL) return p;
    }
    return (uint8_t *)malloc(ADM_SLOT_FRAME_HEAD + ADM_ADMN_SLOT_BYTES + ADM_SLOT_FRAME_TAIL);
}

void adm_store_release_slot_buf(AdmStore *store, uint8_t *buf) {
    if (buf == NULL) return;
    if (store != NULL && buf == store->slot_scratch) {
        pthread_mutex_lock(&store->mu); store->slot_scratch_in_use = false; pthread_mutex_unlock(&store->mu); return;
    }
    free(buf);
}

void adm_store_reset_faults(AdmStore *store) {
    if (store == NULL) return;
    memset(&store->faults, 0, sizeof(store->faults)); store->faults.override_class = -1; store->faults.override_free_space = -1;
}

bool adm_store_boot_id(const AdmStore *store, char *out, size_t out_cap) {
    if (store == NULL || out == NULL || out_cap == 0u) return false;
    const uint8_t *b = NULL;
    int64_t bl = eff_boot(store, &b);
    return adm_s_boot_id_op((uint8_t *)out, (int64_t)out_cap, b, (bl > 0) ? bl : 0, 1, bl >= 0) != 0;
}

AdmStatus adm_store_random_bytes(uint8_t *out, size_t len) {
    if (out == NULL && len > 0u) return ADM_ERR_BAD_ARG;
    if (len == 0u) return ADM_OK;
#if defined(__APPLE__) || defined(__ANDROID__)
    arc4random_buf(out, len);
    return ADM_OK;
#elif defined(__linux__)
    size_t done = 0;
    while (done < len) {
        ssize_t n = getrandom(out + done, len - done, 0);
        if (n < 0) { if (errno == EINTR) continue; break; }
        done += (size_t)n;
    }
    if (done == len) return ADM_OK;
#endif
    int fd = open("/dev/urandom", O_RDONLY | O_CLOEXEC);
    if (fd < 0) return ADM_ERR_IO;
    int rc = read_fd_into(fd, out, len, true, NULL);
    close(fd);
    return (rc == 0) ? ADM_OK : ADM_ERR_IO;
}

uint8_t adm_store_strongest_root_class(void) {
#if defined(__APPLE__)
    return ADM_DUR_CLASS_TERM;
#else
    return ADM_DUR_CLASS_POWER;
#endif
}

/* Parse /proc/self/mountinfo content for (dev_major, dev_minor) via pure-Alien adm_hc_parse_mountinfo_class. */
uint8_t adm_store_parse_mountinfo_class(const char *mountinfo_text, unsigned long dev_major, unsigned long dev_minor) {
    return (mountinfo_text == NULL) ? ADM_DUR_CLASS_TERM
        : (uint8_t)adm_hc_parse_mountinfo_class(mountinfo_text, (uint64_t)strlen(mountinfo_text), (uint64_t)dev_major, (uint64_t)dev_minor);
}

static bool find_nearest_existing_dir(const char *path, char *out, size_t out_cap) {
    size_t n = strlen(path);
    if (n == 0u || n >= out_cap) return false;
    memcpy(out, path, n + 1u);
    for (;;) {
        struct stat st;
        if (stat(out, &st) == 0 && S_ISDIR(st.st_mode)) return true;
        int64_t nl = 0;
        if (adm_s_path_split_parent((const uint8_t *)out, (int64_t)n, 0, &nl) == 0) return false;
        n = (size_t)nl; out[n] = '\0';
        if (n == 1u && out[0] == '/') return stat(out, &st) == 0 && S_ISDIR(st.st_mode);
    }
}

uint8_t adm_store_detect_class(AdmStore *store) {
    if (store == NULL) return ADM_DUR_CLASS_TERM;
    store->faults.class_probe_count++;
    if (store->faults.override_class >= 0) return (uint8_t)store->faults.override_class;
#if defined(__linux__) && !defined(__APPLE__)
    char probe_dir[1024];
    struct stat st;
    if (!find_nearest_existing_dir(store->root_path, probe_dir, sizeof(probe_dir)) || stat(probe_dir, &st) != 0) return ADM_DUR_CLASS_TERM;
    int fd = open(store->faults.override_mountinfo ? store->faults.override_mountinfo : "/proc/self/mountinfo", O_RDONLY | O_CLOEXEC);
    if (fd < 0) return ADM_DUR_CLASS_TERM;
    const size_t cap = 65536u;
    char *buf = (char *)malloc(cap + 1u);
    if (buf == NULL) { close(fd); return ADM_DUR_CLASS_TERM; }
    size_t total = 0u;
    int rc = read_fd_into(fd, (uint8_t *)buf, cap, false, &total);
    close(fd);
    uint8_t cls = (rc == 0 && total < cap) ? (buf[total] = '\0', adm_store_parse_mountinfo_class(buf, (unsigned long)major(st.st_dev), (unsigned long)minor(st.st_dev))) : ADM_DUR_CLASS_TERM;
    free(buf);
    return cls;
#else
    return ADM_DUR_CLASS_TERM;
#endif
}

static bool statvfs_fd_bytes(int fd, uint64_t *out) {
    struct statvfs vfs;
    if (fstatvfs(fd, &vfs) != 0 || vfs.f_frsize == 0u) return false;
    *out = (uint64_t)adm_s_statvfs_avail_bytes((int64_t)(uint64_t)vfs.f_bavail, (int64_t)(uint64_t)vfs.f_frsize);
    return true;
}

uint64_t adm_store_free_space(AdmStore *store) {
    if (store == NULL) return 0u;
    if (store->faults.override_free_space >= 0) return (uint64_t)store->faults.override_free_space;
    char probe_dir[1024];
    int fd = find_nearest_existing_dir(store->root_path, probe_dir, sizeof(probe_dir)) ? open(probe_dir, O_RDONLY | O_DIRECTORY | O_CLOEXEC) : -1;
    uint64_t out = 0u;
    if (fd >= 0) { (void)statvfs_fd_bytes(fd, &out); close(fd); }
    return out;
}

uint64_t adm_store_handle_free_space(const AdmStoreHandle *h) {
    if (h == NULL || h->store == NULL) return 0u;
    if (h->store->faults.override_free_space >= 0) return (uint64_t)h->store->faults.override_free_space;
    int pfd = (h->ed_fd >= 0) ? h->ed_fd : h->root_fd;
    uint64_t out = 0u;
    return (pfd >= 0 && statvfs_fd_bytes(pfd, &out)) ? out : adm_store_free_space(h->store);
}

/* --------------------------------------------------------------------------
 * Quarantine & in-process lock registries (sections 6.3, 6.4)
 * -------------------------------------------------------------------------- */

_Static_assert(sizeof(off_t) >= 8u, "64-bit off_t required");
_Static_assert(sizeof(AdmQuarEntry) == 259u && offsetof(AdmQuarEntry, enc_name) == 1u && offsetof(AdmQuarEntry, ed_id) == 242u, "AdmQuarEntry layout");
_Static_assert(sizeof(AdmLockEntry) == 242u && offsetof(AdmLockEntry, enc_name) == 1u, "AdmLockEntry layout");
_Static_assert(sizeof(AdmCacheSlot) == 88u && offsetof(AdmCacheSlot, fd) == 4u &&
               offsetof(AdmCacheSlot, lru_tick) == 16u && offsetof(AdmCacheSlot, name) == 24u &&
               ADM_HANDLE_CACHE_CAP == 16u, "AdmCacheSlot layout");
_Static_assert(ADM_QUAR_CAP == 64u && ADM_MAX_INPROC_LOCKS == 128u && ADM_EARLY_FLUSH_CAP == 448u &&
               ADM_MAX_LOGS == 16u && ADM_MMAP_FLAG_V2_CAP == 0x0100 &&
               ADM_ADMS_MAX_FILE_BYTES == 67108948u && ADM_ADMS_V2_MAX_FILE_BYTES == 67113060u &&
               ADM_ADME_LOG_HEADER_BYTES == 100u && ADM_ERR_LOCKED == -5 &&
               ADM_ERR_CAPACITY_EXCEEDED == -11, "adm_store_posix Alien-S constants");
_Static_assert(ADM_ADML_HEADER_BYTES == 36u && ADM_ADMP_VERSION == 1u &&
               ADM_MAX_ENC_NAME_BYTES == 240u && ADM_EDITION_ID_BYTES == 16u &&
               ADM_ADMN_SLOT_BYTES == 65536u && ADM_ADME_ROLE_LOG == 2u &&
               ADM_DUR_MODE_NONE == 0u && ADM_DUR_MODE_NORMAL == 1u && ADM_DUR_MODE_FULL == 2u &&
               ADM_DUR_CLASS_NONE == 0u && ADM_DUR_CLASS_TERM == 1u && ADM_DUR_CLASS_POWER == 2u &&
               EIO == 5 && ADM_ERR_BAD_ARG == -1 && ADM_ERR_NOT_FOUND == -3 && ADM_ERR_EXISTS == -4 &&
               ADM_ERR_CORRUPT == -6 && ADM_ERR_PERSIST_FAILED == -7 && ADM_ERR_DURABILITY_DEGRADED == -9 &&
               ADM_ERR_QUOTA_FULL == -10 && ADM_ERR_UNSUPPORTED_PLATFORM == -12 && ADM_ERR_POISONED == -13 &&
               ADM_ADMS_MIN_BYTES == 84u && ADM_ADMH_MIN_FILE_BYTES == 84u && ADM_ADMH_MAX_FILE_BYTES == 67108864u &&
               ADM_U60_MAX == UINT64_C(1152921504606846975) && ADM_FAULT_NONE == 0,
               "adm_store_posix protocol/durability/fault constants");

void adm_store_quar_mark(AdmQuarEntry *tab, bool *overflow, const char *enc_name, const char *ed_id) {
    if (tab == NULL || overflow == NULL || *overflow || enc_name == NULL || enc_name[0] == '\0' || ed_id == NULL || ed_id[0] == '\0') return;
    if (adm_s_quar_mark((uint8_t *)tab, (int64_t)(ADM_QUAR_CAP * sizeof(AdmQuarEntry)),
                        (const uint8_t *)enc_name, (int64_t)strlen(enc_name), (const uint8_t *)ed_id, (int64_t)strlen(ed_id)) != 0) *overflow = true;
}

bool adm_store_quar_has(const AdmQuarEntry *tab, bool overflow, const char *enc_name, const char *ed_id) {
    if (overflow || tab == NULL) return true;
    if (enc_name == NULL || (ed_id != NULL && ed_id[0] == '\0')) return false;
    return adm_s_quar_has((const uint8_t *)tab, (int64_t)(ADM_QUAR_CAP * sizeof(AdmQuarEntry)),
                          (const uint8_t *)enc_name, (int64_t)strlen(enc_name), (const uint8_t *)ed_id, ed_id ? (int64_t)strlen(ed_id) : 0) != 0;
}

/* Locked registry op on table k (0 = data, 1 = intent, 2 = unmap); NULL store/name/id reads as quarantined. */
static bool quar_op(AdmStore *s, int k, bool mark, const char *n, const char *e) {
    if (!s || !n || !e) return true;
    AdmQuarEntry *tab = (k == 0) ? s->data_quar : (k == 1) ? s->intent_quar : s->unmap_quar;
    bool *ov = (k == 0) ? &s->data_quar_overflow : (k == 1) ? &s->intent_quar_overflow : &s->unmap_quar_overflow;
    pthread_mutex_lock(&s->mu);
    bool r = mark ? (adm_store_quar_mark(tab, ov, n, e), true) : adm_store_quar_has(tab, *ov, n, e);
    pthread_mutex_unlock(&s->mu);
    return r;
}

void adm_store_mark_data_quarantine(AdmStore *s, const char *n, const char *e) { (void)quar_op(s, 0, true, n, e); }
bool adm_store_is_data_quarantined(AdmStore *s, const char *n, const char *e) { return quar_op(s, 0, false, n, e); }
void adm_store_mark_intent_quarantine(AdmStore *s, const char *n, const char *e) { (void)quar_op(s, 1, true, n, e); }
bool adm_store_is_intent_quarantined(AdmStore *s, const char *n, const char *e) { return quar_op(s, 1, false, n, e); }
void adm_store_mark_unmap_quarantine(AdmStore *s, const char *n, const char *e) { (void)quar_op(s, 2, true, n, e); }
bool adm_store_is_unmap_quarantined(AdmStore *s, const char *n, const char *e) { return quar_op(s, 2, false, n, e); }

/* Section 6.3 in-process name lock under store->mu: mode 0 = acquire, 1 = release. */
static AdmStatus inproc_lock_op(AdmStore *store, const char *enc_name, int64_t mode) {
    pthread_mutex_lock(&store->mu);
    AdmStatus st = (AdmStatus)adm_s_inproc_lock_op((uint8_t *)store->locks, (int64_t)sizeof(store->locks),
                                                   (const uint8_t *)enc_name, (int64_t)strlen(enc_name), mode);
    pthread_mutex_unlock(&store->mu);
    return st;
}

static AdmStatus flock_dir_nb(int dirfd) {
    int rc;
    do { rc = flock(dirfd, LOCK_EX | LOCK_NB); } while (rc < 0 && errno == EINTR);
    return (rc == 0) ? ADM_OK : errno_status(9, errno);
}

/* --------------------------------------------------------------------------
 * Record I/O and quarantine persistence (sections 3.2, 6.4)
 * -------------------------------------------------------------------------- */

typedef enum ReadState {
    READ_ABSENT = 0,
    READ_OK = 1,
    READ_UNREADABLE = 2
} ReadState;

static ReadState read_file_bounded(AdmStore *store, int dirfd, const char *name, uint8_t *buf, size_t max_len,
                                   size_t *out_len) {
    if (out_len != NULL) *out_len = 0u;
    int ferr = 0;
    if (fault_should_fail(store, ADM_FAULT_REC_READ, name, &ferr)) return READ_UNREADABLE;
    int fd = open_ro_nf(dirfd, name);
    if (fd < 0) return (errno == ENOENT) ? READ_ABSENT : READ_UNREADABLE;
    /* Fast read for small regular marker records: pread_all rejects dirs (EISDIR) and FIFOs (ESPIPE). */
    if (max_len >= 64u && max_len <= 512u && (store == NULL || store->faults.fail_op == ADM_FAULT_NONE)) {
        size_t fg = 0u;
        if (pread_all(fd, buf, max_len, 0u, &fg, NULL) < 0) { close(fd); return READ_UNREADABLE; }
        if (fg > 0u && fg < max_len) { close(fd); if (out_len != NULL) *out_len = fg; return READ_OK; }
    }
    struct stat st;
    if (fstat(fd, &st) < 0 || !S_ISREG(st.st_mode)) { close(fd); return READ_UNREADABLE; }
    size_t got = ((uint64_t)st.st_size > (uint64_t)max_len) ? max_len + 1u : 0u, eg = 0u; /* over cap: cap + 1 */
    uint8_t extra = 0u; /* a byte past a full read (EOF probe) also reads as cap + 1 */
    bool bad = got == 0u && max_len > 0u && pread_all(fd, buf, max_len, 0u, &got, NULL) < 0;
    bad = bad || (got == max_len && pread_all(fd, &extra, 1u, (uint64_t)max_len, &eg, NULL) < 0);
    close(fd);
    if (bad) return READ_UNREADABLE;
    if (out_len != NULL) *out_len = (eg > 0u) ? max_len + 1u : got;
    return READ_OK;
}

/* flush: 0 none, 1 file flush after a full write, 2 best-effort marker (O_WRONLY; the file flush runs even after a
 * failed or short write, before close, then the dir flush: the pre-Wave-12F .write-failed sequence). */
static AdmStatus write_new_file(AdmStore *store, int dirfd, const char *name, const uint8_t *data, size_t len,
                                int flush, bool *out_flush_failed) {
    if (out_flush_failed != NULL) *out_flush_failed = false;
    int ferr = 0;
    if (fault_should_fail(store, ADM_FAULT_CREATE, name, &ferr)) return errno_to_write_status(ferr);
    int fd = openat(dirfd, name, O_CREAT | O_EXCL | (flush > 1 ? O_WRONLY : O_RDWR) | O_CLOEXEC | O_NOFOLLOW, 0600);
    if (fd < 0) return errno_to_write_status(errno);
    int werr = 0;
    bool wfail = len > 0u && pwrite_all(store, fd, name, data, len, 0u, &werr) < 0;
    bool ffail = (flush > 1 || (flush == 1 && !wfail)) && flush_file_fd(store, fd, name, NULL) < 0;
    close(fd);
    if (flush > 1) (void)flush_dir_fd(store, dirfd, name, NULL);
    if (wfail) return errno_to_write_status(werr);
    if (ffail && out_flush_failed != NULL) *out_flush_failed = true;
    return ffail ? ADM_ERR_PERSIST_FAILED : ADM_OK;
}

/* Decode .write-failed and compare against current boot: 0=same boot, 1=different boot, -1=absent/corrupt. */
static int read_disk_wf_boot_cmp(AdmStore *store, int ed_fd, const char *enc_name, const char *ed_id) {
    const uint8_t *b = NULL;
    int64_t bl = eff_boot(store, &b);
    uint8_t buf[512]; size_t blen = 0u; AdmWriteFailedRec wf;
    if (read_file_bounded(store, ed_fd, ".write-failed", buf, sizeof(buf), &blen) != READ_OK ||
        blen > sizeof(buf) || adm_admf_decode(buf, blen, ed_id, enc_name, &wf) != ADM_OK) return -1;
    return (int)adm_s_boot_id_op((uint8_t *)b, (bl > 0) ? bl : 0, (const uint8_t *)wf.boot_id,
                                 wf.boot_known ? (int64_t)strlen(wf.boot_id) : 0, 2,
                                 (bl >= 0 ? 1 : 0) | (wf.boot_known ? 2 : 0));
}

/* Persist .write-failed (ADMF) and mark in-memory data-quarantine registry (section 6.4). */
static void record_data_quarantine(AdmStore *store, int ed_fd, const char *enc_name, const char *ed_id) {
    adm_store_mark_data_quarantine(store, enc_name, ed_id);
    if (ed_fd < 0 || read_disk_wf_boot_cmp(store, ed_fd, enc_name, ed_id) == 0) return;
    (void)safe_unlinkat(store, ed_fd, ".write-failed", false, NULL);
    AdmWriteFailedRec rec = { .boot_known = false }; /* the effective boot lands in rec ("" when unknown) */
    rec.boot_known = adm_store_boot_id(store, rec.boot_id, sizeof(rec.boot_id));
    uint8_t buf[512]; size_t blen = 0u;
    strcpy(rec.ed_id, ed_id); strcpy(rec.enc_name, enc_name);
    if (adm_admf_encode(&rec, buf, sizeof(buf), &blen) != ADM_OK) return;
    /* Best effort: a torn marker is still file- and dir-flushed and reads as quarantined. */
    (void)write_new_file(NULL, ed_fd, ".write-failed", buf, blen, 2, NULL);
}

/* Persist atomic zero-byte .intent-failed-<boot_id> and mark intent-quarantine registry (section 6.4). */
static void record_intent_quarantine(AdmStore *store, int ed_fd, const char *enc_name, const char *ed_id) {
    adm_store_mark_intent_quarantine(store, enc_name, ed_id);
    if (ed_fd < 0) return;
    const uint8_t *b = NULL;
    char fname[ADM_MAX_BOOT_BYTES + 32]; /* zero-GC Alien-S name: ".intent-failed-" + the boot id or "unknown" */
    int64_t bl = eff_boot(store, &b);
    int fd = (adm_sp_s_intent_name((uint8_t *)fname, (int64_t)sizeof(fname), b, bl) > 0)
             ? openat(ed_fd, fname, O_CREAT | O_WRONLY | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK, 0600) : -1;
    if (fd >= 0) { close(fd); (void)flush_dir_fd(NULL, ed_fd, fname, NULL); }
}

/* Check .write-failed on disk for open quarantine (returns true if quarantined, sets diff_boot if stale). */
static bool check_disk_write_failed(AdmStore *store, int ed_fd, const char *enc_name, const char *ed_id, bool *out_diff_boot) {
    if (out_diff_boot != NULL) *out_diff_boot = false;
    struct stat st;
    if (fstatat(ed_fd, ".write-failed", &st, AT_SYMLINK_NOFOLLOW) < 0) return (errno != ENOENT);
    if (!S_ISREG(st.st_mode) || read_disk_wf_boot_cmp(store, ed_fd, enc_name, ed_id) != 1) return true;
    if (out_diff_boot != NULL) *out_diff_boot = true;
    return false;
}

/* Walk directory entries via Linux getdents64 (or portable fdopendir/readdir); callback returns 0=continue, 1=stop, <0=err. */
typedef int (*AdmDirVisitFn)(const char *dname, void *ctx);

static int walk_dir_entries(int dirfd, bool rewind_first, AdmDirVisitFn fn, void *ctx) {
#if defined(__linux__) && defined(SYS_getdents64)
    if (rewind_first && lseek(dirfd, 0, SEEK_SET) == (off_t)-1) return -1;
    uint8_t dbuf[4096];
    for (;;) {
        long nread = syscall(SYS_getdents64, dirfd, dbuf, (size_t)sizeof(dbuf));
        if (nread < 0) { if (errno == EINTR) continue; return -1; }
        if (nread == 0) return 0;
        for (int64_t pos = 0; ; ) {
            int64_t ge[3] = {0};
            int64_t gr = adm_s_getdents64_next(dbuf, (int64_t)nread, pos, ge);
            if (gr == 0) break;
            if (gr < 0) return (int)gr;
            int rc = fn((const char *)(dbuf + (size_t)ge[0]), ctx);
            if (rc != 0) return (rc > 0) ? 0 : rc;
            pos = ge[2];
        }
    }
#else
    (void)rewind_first;
    int dupfd = dup(dirfd);
    if (dupfd < 0) return -1;
    DIR *dir = fdopendir(dupfd);
    if (dir == NULL) { close(dupfd); return -1; }
    rewinddir(dir);
    struct dirent *de;
    int rc = 0;
    while ((de = readdir(dir)) != NULL) {
        rc = fn(de->d_name, ctx);
        if (rc != 0) { if (rc > 0) rc = 0; break; }
    }
    closedir(dir);
    return rc;
#endif
}

/* Directory visitor: stop with -1 (read as quarantined) at an .intent-failed-* marker active for the boot id
 * (b NULL when the boot is unknown; bl measured once per walk) under the zero-GC Alien-S marker policy. */
typedef struct IntentQuarCtx { const uint8_t *b; int64_t bl; } IntentQuarCtx;
static int intent_quar_visit(const char *dname, void *ctx) {
    if (dname[0] != '.') return 0; /* every marker starts with '.': skip strlen and the leaf call */
    const IntentQuarCtx *q = (const IntentQuarCtx *)ctx;
    return (adm_sp_s_intent_active((const uint8_t *)dname, (int64_t)strlen(dname), q->b, q->bl) != 0) ? -1 : 0;
}

/* Check active native intent-flush quarantine on an inherited .destroying edition (section 5 check 2). */
static bool check_active_intent_quarantine(AdmStore *store, int ed_fd, const char *enc_name, const char *ed_id) {
    if (adm_store_is_intent_quarantined(store, enc_name, ed_id) ||
        fault_should_fail(store, ADM_FAULT_READDIR, ed_id, NULL)) return true;
    IntentQuarCtx q = { NULL, 0 };
    q.bl = eff_boot(store, &q.b);
    return walk_dir_entries(ed_fd, true, intent_quar_visit, &q) != 0;
}

/* --------------------------------------------------------------------------
 * Section 3.2 6-state edition classifier + evidence-of-use check
 * -------------------------------------------------------------------------- */

/* Slow-path read of manifest.<k> into out's slot k fields; with h, the slot buffer becomes h's cached slot k. */
static void inspect_slot(AdmStore *store, int ed_fd, int k, AdmEdClass *out, AdmStoreHandle *h) {
    bool *valid = k ? &out->slot1_valid : &out->slot0_valid, *unr = k ? &out->slot1_unreadable : &out->slot0_unreadable;
    *valid = *unr = false;
    uint8_t *slot = (uint8_t *)malloc(ADM_SLOT_FRAME_HEAD + ADM_ADMN_SLOT_BYTES + ADM_SLOT_FRAME_TAIL);
    if (slot == NULL) { *unr = true; return; }
    uint8_t *payload = slot + ADM_SLOT_FRAME_HEAD; size_t got = 0;
    ReadState rs = read_file_bounded(store, ed_fd, k ? "manifest.1" : "manifest.0", payload, ADM_ADMN_SLOT_BYTES, &got);
    AdmSlotHeader *hdr = k ? &out->slot1_hdr : &out->slot0_hdr;
    if (rs == READ_UNREADABLE) *unr = true;
    else if (rs == READ_OK) {
        if (got == ADM_ADMN_SLOT_BYTES && adm_admn_slot_header(payload, got, hdr) == ADM_OK) *valid = true;
        if (h != NULL && got <= ADM_ADMN_SLOT_BYTES) {
            *(k ? &h->cached_m1 : &h->cached_m0) = slot;
            *(k ? &h->cached_m1_len : &h->cached_m0_len) = got;
            return;
        }
    }
    free(slot);
}

/* Single-getdents64 edition scan state. The open products (engine listing, lazy-v2 premmap, pinned manifest fds,
 * cached manifest slots) land directly in h, which starts product-free; handle_drop_products releases them. */
typedef struct AdmEdScanCache {
    bool scan_ok;
    uint32_t saw_mask; /* bit 0=destroying, 1=created, 2=stable, 3=wf, 4=vec_staging, 5=m0, 6=m1, 7=log1 */
    AdmStoreHandle *h;
} AdmEdScanCache;

#if defined(__linux__) && defined(SYS_getdents64)
typedef struct EdScanVisitCtx {
    AdmStoreHandle *h;
    bool hint_lazy_v2;
    int64_t st[6];
    char *best_row_seg;
} EdScanVisitCtx;

static int ed_scan_visit(const char *dn, void *vctx) {
    EdScanVisitCtx *c = (EdScanVisitCtx *)vctx;
    size_t dlen = strlen(dn);
    int64_t k = adm_s_ed_scan_classify_name((const uint8_t *)dn, (int64_t)dlen);
    if ((k < 1 || k > 5) && name_class(dn) < 2) return 0;
    c->st[5] = (c->hint_lazy_v2 && k < 1) ? adm_sp_s_seq_name(1, (const uint8_t *)dn, (int64_t)dlen) : 0;
    c->st[4] = k;
    if (adm_s_ed_scan_step((const uint8_t *)dn, (int64_t)dlen, (uint8_t *)c->h->cached_eng_files,
                           (int64_t)sizeof(c->h->cached_eng_files), c->st) != 0) {
        memcpy(c->best_row_seg, dn, dlen + 1u);
    }
    return 0;
}
#endif

/* Open one manifest slot for open classification (O_RDWR when writable open requested, falling back to O_RDONLY). */
static int open_manifest_pref_fd(int ed_fd, const char *name, bool want_rw, bool *out_rw,
                                 struct stat *out_st, bool *out_st_ok, int *out_err) {
    int fd = want_rw ? openat(ed_fd, name, O_RDWR | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK) : -1;
    if (fd >= 0) *out_rw = true;
    else if (!want_rw || errno == EACCES || errno == EROFS) fd = open_ro_nf(ed_fd, name);
    *out_err = (fd < 0) ? errno : 0;
    if (fd >= 0 && fstat(fd, out_st) == 0) *out_st_ok = true;
    return fd;
}

#if defined(POSIX_FADV_WILLNEED)
static void fadvise_manifest_pair(int fd0, int fd1, bool m1_newer) {
    if (fd0 >= 0) (void)posix_fadvise(fd0, 0, (off_t)(m1_newer ? 4096u : ADM_ADMN_SLOT_BYTES), POSIX_FADV_WILLNEED);
    if (fd1 >= 0) (void)posix_fadvise(fd1, 0, (off_t)((!m1_newer && fd0 >= 0) ? 4096u : ADM_ADMN_SLOT_BYTES), POSIX_FADV_WILLNEED);
}

static void ed_prefetch_adrs_root(int idx_sfd, size_t idx_sfd_sz) {
    uint8_t hbuf[512];
    size_t hgot = 0u;
    uint64_t blks[16];
    if (idx_sfd_sz < 65616u || pread_all(idx_sfd, hbuf, sizeof(hbuf), 80u, &hgot, NULL) != 0) return;
    int64_t cnt = adm_s_adrs_prefetch_targets(hbuf, (int64_t)hgot, (int64_t)idx_sfd_sz, blks);
    for (int64_t i = 0; i < cnt; i++) {
        (void)posix_fadvise(idx_sfd, (off_t)blks[i * 2], (off_t)blks[i * 2 + 1], POSIX_FADV_WILLNEED);
    }
}
#endif

typedef struct EdManPref {
    int fd0, fd1, e0, e1, idx_sfd;
    bool fd0_rw, fd1_rw, st0_ok, st1_ok, m1_newer, active;
    struct stat st0, st1;
    size_t idx_sfd_sz;
} EdManPref;

static void ed_prefetch_manifest_and_seg(int ed_fd, bool saw_m0, bool saw_m1,
                                         bool want_rw_man, bool hint_lazy_v2, const char *best_row_seg,
                                         AdmStoreHandle *h, EdManPref *p) {
    p->active = true;
    if (saw_m0)
        p->fd0 = open_manifest_pref_fd(ed_fd, "manifest.0", want_rw_man, &p->fd0_rw, &p->st0, &p->st0_ok, &p->e0);
    if (saw_m1)
        p->fd1 = open_manifest_pref_fd(ed_fd, "manifest.1", want_rw_man, &p->fd1_rw, &p->st1, &p->st1_ok, &p->e1);
#if defined(__APPLE__)
    int64_t mv[6] = { p->st0_ok, p->st1_ok, (int64_t)p->st0.st_mtimespec.tv_sec, (int64_t)p->st0.st_mtimespec.tv_nsec,
                      (int64_t)p->st1.st_mtimespec.tv_sec, (int64_t)p->st1.st_mtimespec.tv_nsec };
#else
    int64_t mv[6] = { p->st0_ok, p->st1_ok, (int64_t)p->st0.st_mtim.tv_sec, (int64_t)p->st0.st_mtim.tv_nsec,
                      (int64_t)p->st1.st_mtim.tv_sec, (int64_t)p->st1.st_mtim.tv_nsec };
#endif
    p->m1_newer = adm_s_ed_fast_slot_plan(0, mv, NULL) != 0;
    /* Lazy-v2 premap of best_row_seg; a cold segment (or no premap attempt at all) also prefetches the manifests. */
    int sfd = (hint_lazy_v2 && h != NULL && best_row_seg[0] != '\0') ? open_ro_nf(ed_fd, best_row_seg) : -2;
    struct stat sst;
    bool seg_ok = sfd >= 0 && fstat(sfd, &sst) == 0 && S_ISREG(sst.st_mode) &&
                  sst.st_size >= (off_t)ADM_ADMS_V2_MIN_BYTES && (uint64_t)sst.st_size <= ADM_ADMS_V2_MAX_FILE_BYTES;
    size_t ssz = seg_ok ? (size_t)sst.st_size : 0u;
    void *pm = seg_ok ? mmap(NULL, ssz, PROT_READ, MAP_PRIVATE, sfd, 0) : MAP_FAILED;
    char p0 = 0; /* void * fits Linux and Apple mincore vec types */
    bool cold = pm != MAP_FAILED && !(mincore(pm, 4096u, (void *)&p0) == 0 && (((unsigned char)p0) & 1u) != 0u);
    int64_t sp[5] = {0};
    if (cold) (void)adm_s_seg_prefetch_spans((int64_t)ssz, sp);
#if defined(POSIX_FADV_WILLNEED)
    if (sfd == -2 || cold) fadvise_manifest_pair(p->fd0, p->fd1, p->m1_newer);
    if (cold) (void)posix_fadvise(sfd, 0, (off_t)sp[0], POSIX_FADV_WILLNEED);
    if (cold && sp[2] > 0) (void)posix_fadvise(sfd, (off_t)sp[1], (off_t)sp[2], POSIX_FADV_WILLNEED);
    if (cold && sp[3] != 0) {
        p->idx_sfd = sfd;
        p->idx_sfd_sz = ssz;
        sfd = -1;
    }
#endif
#if defined(MADV_RANDOM)
    bool adapt_rand = cold && sp[4] != 0;
    if (adapt_rand) (void)madvise(pm, ssz, MADV_RANDOM);
#else
    bool adapt_rand = false;
#endif
    if (pm != MAP_FAILED) {
        strcpy(h->premmap_name, best_row_seg);
        h->premmap_base = pm;
        h->premmap_len = ssz;
        h->premmap_adaptive_random = adapt_rand;
    }
    if (sfd >= 0) close(sfd);
}

/* 1 iff exactly len bytes were read from fd at off (pread_all reports a short read through its count). */
static bool pread_exact(int fd, uint8_t *buf, size_t len, uint64_t off) {
    size_t got = 0u;
    return pread_all(fd, buf, len, off, &got, NULL) == 0 && got == len;
}

/* Fast open slot pick: read the guessed-newer slot whole plus the other's 32-byte header, then (only when the other
 * wins) the rest of the other slot; the winning slot buffer lands in h's cached slot of that index. */
static bool ed_try_fast_manifest_slots(AdmStore *store, const EdManPref *p, AdmEdClass *out, AdmStoreHandle *h) {
    int fds[2] = { p->fd0, p->fd1 };
    int64_t fv[7] = {
        fds[0] >= 0, fds[1] >= 0, p->e0 == ENOENT, p->e1 == ENOENT,
        p->st0_ok && S_ISREG(p->st0.st_mode) && (uint64_t)p->st0.st_size == ADM_ADMN_SLOT_BYTES,
        p->st1_ok && S_ISREG(p->st1.st_mode) && (uint64_t)p->st1.st_size == ADM_ADMN_SLOT_BYTES, p->m1_newer
    };
    int64_t g1 = adm_s_ed_fast_slot_plan(1, fv, NULL);
    uint8_t *slot = (g1 >= 0) ? adm_store_borrow_slot_buf(store) : NULL;
    if (slot == NULL) return false;
    int win = (g1 != 0) ? 1 : 0, oth = 1 - win;
    bool opres = (fds[oth] >= 0);
    uint8_t *pay = slot + ADM_SLOT_FRAME_HEAD, ho[32];
    int64_t dec = -1;
    if (pread_exact(fds[win], pay, ADM_ADMN_SLOT_BYTES, 0u) && (!opres || pread_exact(fds[oth], ho, 32u, 0u)))
        dec = adm_s_admn_fast_pair_decide(pay, 32, opres ? ho : NULL, opres ? 32 : 0, opres ? 1 : 0);
    if (dec == 1) {
        win = oth;
        memcpy(pay, ho, 32u);
    }
    AdmSlotHeader whdr;
    if (dec >= 0 && (dec != 1 || pread_exact(fds[win], pay + 32u, ADM_ADMN_SLOT_BYTES - 32u, 32u)) &&
        adm_admn_slot_header(pay, ADM_ADMN_SLOT_BYTES, &whdr) == ADM_OK) {
        *(win ? &out->slot1_valid : &out->slot0_valid) = true;
        *(win ? &out->slot1_hdr : &out->slot0_hdr) = whdr;
        *(win ? &h->cached_m1 : &h->cached_m0) = slot;
        *(win ? &h->cached_m1_len : &h->cached_m0_len) = ADM_ADMN_SLOT_BYTES;
        return true;
    }
    adm_store_release_slot_buf(store, slot);
    return false;
}

static int ev_use_visit(const char *dname, void *vctx) {
    if (name_class(dname) != 3) return 0;
    *(bool *)vctx = true;
    return 1;
}

static bool ed_check_evidence_of_use(AdmStore *store, int ed_fd, const char *ed_dir,
                                     bool saw_log1, bool need_ev_scan, AdmEdClass *out) {
    struct stat lst;
    bool ev_unr = fault_should_fail(store, ADM_FAULT_STAT, "log-1.adml", NULL);
    int lr = (!ev_unr && saw_log1) ? fstatat(ed_fd, "log-1.adml", &lst, AT_SYMLINK_NOFOLLOW) : -2;
    if (lr == -1 && errno != ENOENT) ev_unr = true;
    int64_t l1_sz = (lr == 0 && lst.st_size > 0) ? (int64_t)lst.st_size : 0;
    int64_t ev[7] = { out->slot1_valid, out->slot0_valid, (int64_t)out->slot0_hdr.generation,
                      lr == 0, lr == 0 && S_ISREG(lst.st_mode), l1_sz, need_ev_scan };
    int64_t em = adm_s_store_policy(0, ev, NULL);
    if ((em & 1) != 0) out->evidence_of_use = true;
    if ((em & 2) != 0) ev_unr = true;
    if ((em & 4) != 0) {
        uint8_t lhdr[ADM_ADME_LOG_HEADER_BYTES]; size_t hlen = 0u;
        ReadState rs = read_file_bounded(store, ed_fd, "log-1.adml", lhdr, sizeof(lhdr), &hlen);
        if (rs == READ_UNREADABLE) ev_unr = true;
        else if (rs != READ_OK || hlen != ADM_ADME_LOG_HEADER_BYTES ||
                 adm_s_adme_log_hdr_valid(lhdr, (int64_t)hlen, (int64_t)adm_crc32c(lhdr, 96u)) == 0) out->evidence_of_use = true;
    }
    if (fault_should_fail(store, ADM_FAULT_READDIR, ed_dir, NULL) ||
        (need_ev_scan && walk_dir_entries(ed_fd, true, ev_use_visit, &out->evidence_of_use) < 0)) ev_unr = true;
    return ev_unr;
}

/* Decode marker kind 0 = .destroying, 1 = .created, 2 = .stable into out (setting its _unreadable flag). */
static bool read_ed_marker_rec(AdmStore *store, int ed_fd, const char *enc_name, AdmEdClass *out, int kind) {
    static const char *const fnames[3] = { ".destroying", ".created", ".stable" };
    bool *unr = (kind == 0) ? &out->destroying_unreadable
              : (kind == 1) ? &out->created_unreadable : &out->stable_unreadable;
    uint8_t rbuf[512]; size_t rlen = 0u;
    ReadState rs = read_file_bounded(store, ed_fd, fnames[kind], rbuf, sizeof(rbuf), &rlen);
    if (rs == READ_UNREADABLE) { *unr = true; return false; }
    if (rs != READ_OK || rlen > sizeof(rbuf)) return false;
    AdmStatus ds = (kind == 0) ? adm_admd_decode(rbuf, rlen, out->ed_id, enc_name, &out->destroy_rec)
                 : ((kind == 1) ? adm_admk_decode(rbuf, rlen, out->ed_id, enc_name, &out->created_rec)
                                : adm_admt_decode(rbuf, rlen, out->ed_id, enc_name, &out->stable_rec));
    return ds == ADM_OK;
}

/* Classify ed_dir into out. With scan (open path), the products land in the product-free handle scan->h. */
static AdmStatus classify_edition_internal(AdmStore *store, int name_fd, const char *enc_name, const char *ed_dir,
                                           AdmEdClass *out, int *out_ed_fd, bool hint_lazy_v2, bool want_rw_man,
                                           AdmEdScanCache *scan) {
    AdmStoreHandle *h = (scan != NULL) ? scan->h : NULL;
    if (out_ed_fd != NULL) *out_ed_fd = -1;
    if (store == NULL || name_fd < 0 || enc_name == NULL || out == NULL || name_class(ed_dir) != 1)
        return ADM_ERR_BAD_ARG;
    memset(out, 0, sizeof(*out));
    memcpy(out->ed_id, ed_dir + 3, ADM_EDITION_ID_BYTES + 1u);

    int ed_fd = open_dir_nf(name_fd, ed_dir);
    if (ed_fd < 0) { AdmStatus est = errno_status(1, errno); if (est != ADM_OK) return est; out->state = ADM_ED_UNREADABLE_META; return ADM_OK; }
    struct stat ed_st;
    if (fstat(ed_fd, &ed_st) == 0) { out->ed_stat_valid = true; out->ed_dev = (uint64_t)ed_st.st_dev; out->ed_ino = (uint64_t)ed_st.st_ino; }

    char best_row_seg[64] = {0}; uint32_t sm = 0xFFu; /* all bits = probe on disk unless the scan succeeds */
#if defined(__linux__) && defined(SYS_getdents64)
    if (h != NULL && store->faults.fail_op == ADM_FAULT_NONE) {
        EdScanVisitCtx vc = { .h = h, .hint_lazy_v2 = hint_lazy_v2, .best_row_seg = best_row_seg };
        if (walk_dir_entries(ed_fd, false, ed_scan_visit, &vc) == 0) {
            scan->scan_ok = true;
            sm = scan->saw_mask = (uint32_t)vc.st[0];
            h->cached_eng_cnt = (size_t)vc.st[1];
            h->cached_eng_valid = (vc.st[2] == 0);
        } else best_row_seg[0] = '\0';
    }
#endif
    if ((sm & 1u) != 0u && read_ed_marker_rec(store, ed_fd, enc_name, out, 0)) {
        out->has_destroying = true; out->state = ADM_ED_DESTROYING; close(ed_fd); return ADM_OK;
    }
    EdManPref mp = { .fd0 = -1, .fd1 = -1, .e0 = ENOENT, .e1 = ENOENT, .idx_sfd = -1 };
    if (h != NULL && !out->destroying_unreadable && store->faults.fail_op == ADM_FAULT_NONE && (sm & 6u) == 6u) {
        ed_prefetch_manifest_and_seg(ed_fd, (sm & 32u) != 0u, (sm & 64u) != 0u, want_rw_man, hint_lazy_v2,
                                     best_row_seg, h, &mp);
    }
    if ((sm & 2u) != 0u) out->has_created = read_ed_marker_rec(store, ed_fd, enc_name, out, 1);
    if ((sm & 4u) != 0u) out->has_stable = read_ed_marker_rec(store, ed_fd, enc_name, out, 2);

    bool fast_slot_ok = mp.active && out->has_created && out->has_stable &&
                        ed_try_fast_manifest_slots(store, &mp, out, h);
    if (h != NULL && want_rw_man && fast_slot_ok) {
        int64_t p0[5] = { mp.fd0, mp.fd0_rw, mp.st0_ok, mp.st0_ok && S_ISREG(mp.st0.st_mode), mp.st0_ok ? (int64_t)mp.st0.st_nlink : 0 };
        int64_t p1[5] = { mp.fd1, mp.fd1_rw, mp.st1_ok, mp.st1_ok && S_ISREG(mp.st1.st_mode), mp.st1_ok ? (int64_t)mp.st1.st_nlink : 0 };
        if (adm_s_store_policy(5, p0, NULL) != 0) { h->m0_fd = mp.fd0; mp.fd0 = -1; }
        if (adm_s_store_policy(5, p1, NULL) != 0) { h->m1_fd = mp.fd1; mp.fd1 = -1; }
    }
    if (mp.fd0 >= 0) close(mp.fd0);
    if (mp.fd1 >= 0) close(mp.fd1);
#if defined(POSIX_FADV_WILLNEED)
    if (mp.idx_sfd >= 0) { ed_prefetch_adrs_root(mp.idx_sfd, mp.idx_sfd_sz); close(mp.idx_sfd); }
#endif
    for (int k = 0; k < 2 && !fast_slot_ok; k++) inspect_slot(store, ed_fd, k, out, h);
    bool need_ev_scan = !(h != NULL && out->has_created && out->has_stable && store->faults.fail_op == ADM_FAULT_NONE);
    bool ev_unr = ed_check_evidence_of_use(store, ed_fd, ed_dir, (sm & 128u) != 0u, need_ev_scan, out);
    if (out_ed_fd != NULL) *out_ed_fd = ed_fd; else close(ed_fd);
    bool any_unr = out->destroying_unreadable || out->created_unreadable || out->stable_unreadable || out->slot0_unreadable || out->slot1_unreadable || ev_unr;
    int64_t cv[10] = { any_unr, out->has_created, out->created_rec.mode, out->created_rec.cls, (int64_t)out->created_rec.heap_budget,
                       out->has_stable, out->stable_rec.mode, out->stable_rec.cls, (int64_t)out->stable_rec.heap_budget, out->evidence_of_use };
    out->state = (AdmEdStateKind)adm_s_ed_classify_state(cv);
    return ADM_OK;
}

AdmStatus adm_store_classify_edition(AdmStore *store, int name_fd, const char *enc_name,
                                     const char *ed_dir, AdmEdClass *out) {
    return classify_edition_internal(store, name_fd, enc_name, ed_dir, out, NULL, false, false, NULL);
}

/* --------------------------------------------------------------------------
 * Section 5 barriers, finishing destruction, and garbage removal
 * -------------------------------------------------------------------------- */

static AdmStatus ancestry_flush(AdmStore *store, uint8_t cls) {
    if (cls == ADM_DUR_CLASS_NONE) return ADM_OK;
    pthread_mutex_lock(&store->mu);
    bool done = (store->ancestry_flushed_class >= cls);
    pthread_mutex_unlock(&store->mu);
    if (done) return ADM_OK;

    /* Flush each ancestor of root_path up to (and including) container_path or "/" via the Alien-S path walk. */
    _Static_assert(sizeof(store->container_path) == sizeof(store->root_path), "ancestry cur buffer bounds both paths");
    char cur[sizeof(store->root_path)];
    const uint8_t *rp = (const uint8_t *)store->root_path, *cp = (const uint8_t *)store->container_path;
    int64_t rl = (int64_t)strlen(store->root_path), cl = (int64_t)strlen(store->container_path);
    int64_t clen = adm_sp_s_ancestry_step((uint8_t *)cur, (int64_t)sizeof(cur), -1, rp, rl, cp, cl);
    if (clen == 0 && memchr(rp, '/', (size_t)rl) == NULL) return ADM_OK;
    for (int depth = 0; clen > 0; depth++) {
        if (depth >= 32 || flush_named(store, AT_FDCWD, cur, true) < 0) return ADM_ERR_PERSIST_FAILED;
        clen = adm_sp_s_ancestry_step((uint8_t *)cur, (int64_t)sizeof(cur), clen, rp, rl, cp, cl);
    }
    if (clen < 0) return ADM_ERR_PERSIST_FAILED;
    pthread_mutex_lock(&store->mu);
    if (store->ancestry_flushed_class < cls) store->ancestry_flushed_class = cls;
    pthread_mutex_unlock(&store->mu);
    return ADM_OK;
}

/* Section 5 creation/destruction barrier (ADM_OK for mode NONE): ancestry, marker files f1/f2, then the edition,
 * name, and root dir flushes. */
static AdmStatus edition_dir_barrier(AdmStore *store, int root_fd, int name_fd, int ed_fd,
                                     uint8_t mode, uint8_t cls, const char *f1, const char *f2) {
    return (mode == ADM_DUR_MODE_NONE ||
            (ancestry_flush(store, cls) == ADM_OK &&
             (f1 == NULL || flush_named(store, ed_fd, f1, false) == 0) &&
             (f2 == NULL || flush_named(store, ed_fd, f2, false) == 0) &&
             flush_dir_fd(store, ed_fd, "edition-dir", NULL) >= 0 &&
             flush_dir_fd(store, name_fd, "name-dir", NULL) >= 0 &&
             flush_dir_fd(store, root_fd, "root-dir", NULL) >= 0)) ? ADM_OK : ADM_ERR_PERSIST_FAILED;
}

static AdmStatus delete_edition_contents_except_depth(AdmStore *store, int ed_fd, const char *keep_name, bool allow_vec_staging) {
    const uint8_t *kp = (const uint8_t *)keep_name;
    int64_t kl = (keep_name != NULL) ? (int64_t)strlen(keep_name) : 0;
    for (;;) {
        int dupfd = dup(ed_fd);
        DIR *dir = (dupfd >= 0) ? fdopendir(dupfd) : NULL;
        if (dir == NULL) { if (dupfd >= 0) close(dupfd); return ADM_ERR_PERSIST_FAILED; }
        rewinddir(dir);
        /* Alien-S filter skips ".", "..", keep_name; -4 = name does not fit a 256-byte row (fail closed). */
        char batch[64][256]; int64_t nb = 0;
        _Static_assert(sizeof(batch) == 16384u && sizeof(batch[0]) == 256u, "adm_sp_s_batch_push 64x256");
        struct dirent *de;
        while (nb >= 0 && nb < 64 && (de = readdir(dir)) != NULL)
            nb = adm_sp_s_batch_push((uint8_t *)batch, (int64_t)sizeof(batch), nb,
                                     (const uint8_t *)de->d_name, (int64_t)strlen(de->d_name), kp, kl);
        closedir(dir);
        if (nb < 0) return (nb == -4) ? ADM_ERR_CORRUPT : ADM_ERR_PERSIST_FAILED;
        if (nb == 0) return ADM_OK;
        size_t removed = 0u;
        for (int64_t i = 0; i < nb; i++) {
            bool was_present = false;
            int sfd = (allow_vec_staging && strcmp(batch[i], "vec_staging") == 0) ? open_dir_nf(ed_fd, "vec_staging") : -1;
            AdmStatus st = (sfd >= 0) ? delete_edition_contents_except_depth(store, sfd, NULL, false) : ADM_OK;
            if (sfd >= 0) close(sfd);
            if (st == ADM_OK) st = safe_unlinkat(store, ed_fd, batch[i], sfd >= 0, &was_present);
            if (st != ADM_OK) return st;
            if (was_present) removed++;
        }
        if (removed == 0u) return ADM_ERR_PERSIST_FAILED;
    }
}

static AdmStatus remove_garbage_edition(AdmStore *store, int name_fd, const char *ed_dir) {
    int ed_fd = open_dir_nf(name_fd, ed_dir);
    if (ed_fd < 0) return errno_status(15, errno);
    AdmStatus st = delete_edition_contents_except_depth(store, ed_fd, NULL, true);
    close(ed_fd);
    return (st == ADM_OK) ? safe_unlinkat(store, name_fd, ed_dir, true, NULL) : st;
}

/* Finish a destroying edition (section 5: 2-check gate, barrier, delete .created first, dirfsync, unlink .destroying). */
static AdmStatus finish_destruction(AdmStore *store, int root_fd, int name_fd, const char *enc_name,
                                    const char *ed_dir, const AdmDestroyRec *rec, bool inherited_intent, bool preflight_done) {
    int ed_fd = open_dir_nf(name_fd, ed_dir);
    if (ed_fd < 0) return errno_status(15, errno);
    if (rec->mode != ADM_DUR_MODE_NONE && !preflight_done) {
        if (adm_store_detect_class(store) < rec->cls) { close(ed_fd); return ADM_ERR_DURABILITY_UNAVAILABLE; }
        if (inherited_intent && check_active_intent_quarantine(store, ed_fd, enc_name, rec->ed_id)) { close(ed_fd); return ADM_ERR_PERSIST_FAILED; }
    }
    AdmStatus st = edition_dir_barrier(store, root_fd, name_fd, ed_fd, rec->mode, rec->cls, ".destroying", NULL);
    if (st != ADM_OK) {
        record_intent_quarantine(store, ed_fd, enc_name, rec->ed_id);
        close(ed_fd);
        return st;
    }
    emit_step(store, "destroy.after_barrier", enc_name, rec->ed_id);
    if ((st = safe_unlinkat(store, ed_fd, ".created", false, NULL)) == ADM_OK &&
        (st = safe_unlinkat(store, ed_fd, ".stable", false, NULL)) == ADM_OK)
        st = delete_edition_contents_except_depth(store, ed_fd, ".destroying", true);
    if (st != ADM_OK) { close(ed_fd); return st; }
    emit_step(store, "destroy.before_post_del_dirsync", enc_name, rec->ed_id);
    if (rec->mode != ADM_DUR_MODE_NONE && flush_dir_fd(store, ed_fd, "post-del-edition-dir", NULL) < 0) {
        record_intent_quarantine(store, ed_fd, enc_name, rec->ed_id); close(ed_fd); return ADM_ERR_PERSIST_FAILED;
    }
    emit_step(store, "destroy.before_unlink_destroying", enc_name, rec->ed_id);
    st = safe_unlinkat(store, ed_fd, ".destroying", false, NULL);
    close(ed_fd);
    if (st == ADM_OK) st = safe_unlinkat(store, name_fd, ed_dir, true, NULL);
    if (st != ADM_OK) return st;
    if (rec->mode != ADM_DUR_MODE_NONE && flush_dir_fd(store, name_fd, "name-dir-post-rmdir", NULL) < 0) {
        adm_store_mark_intent_quarantine(store, enc_name, rec->ed_id); return ADM_ERR_PERSIST_FAILED;
    }
    return ADM_OK;
}

typedef struct ListRowsCtx { uint8_t *rows; int64_t rows_len, stride, cnt, class_mask; } ListRowsCtx;

/* Append names whose name_class bit is set in c->class_mask via the Alien-S row push; -3 = table full. */
static int list_rows_visit(const char *dname, void *vctx) {
    ListRowsCtx *c = (ListRowsCtx *)vctx;
    if (((c->class_mask >> name_class(dname)) & 1) == 0) return 0;
    int64_t r = adm_sp_s_row_push(c->rows, c->rows_len, c->cnt, c->stride, (const uint8_t *)dname,
                                  (int64_t)strlen(dname));
    if (r < 0) return (int)r;
    c->cnt = r; return 0;
}

/* Stream-enumerate ed-* directories inside name_fd; fails closed with ADM_ERR_CAPACITY_EXCEEDED on overflow. */
static AdmStatus list_edition_dirs_opt(AdmStore *store, int name_fd, bool fresh_fd,
                                       char dirs[][ADM_EDITION_DIR_BYTES + 1], size_t cap, size_t *out_count) {
    *out_count = 0u;
    if (fault_should_fail(store, ADM_FAULT_READDIR, "name-dir", NULL)) return ADM_ERR_PERSIST_FAILED;
    int64_t row = (int64_t)sizeof(dirs[0]);
    ListRowsCtx ctx = { (uint8_t *)dirs, (int64_t)cap * row, row, 0, 2 };
    int rc = walk_dir_entries(name_fd, !fresh_fd, list_rows_visit, &ctx);
    *out_count = (size_t)ctx.cnt;
    return (rc == -3) ? ADM_ERR_CAPACITY_EXCEEDED : (rc == 0) ? ADM_OK : ADM_ERR_PERSIST_FAILED;
}

/* Walk a relative/absolute path component-by-component with O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC. */
static AdmStatus walk_components_nofollow(int start_fd, const char *rel, bool create_missing, int *out_fd) {
    int cur_fd = start_fd;
    int64_t rlen = (int64_t)strlen(rel), pos = 0;
    for (;;) {
        char comp[256];
        pos = adm_sp_s_comp_next((uint8_t *)comp, (int64_t)sizeof(comp), (const uint8_t *)rel, rlen, pos);
        if (pos <= 0) break;
        int next_fd = open_dir_nf(cur_fd, comp);
        if (next_fd < 0 && errno == ENOENT && create_missing) {
            if (mkdirat(cur_fd, comp, 0700) != 0 && errno != EEXIST) {
                int err = errno; close(cur_fd); return errno_to_write_status(err);
            }
            next_fd = open_dir_nf(cur_fd, comp);
        }
        if (next_fd < 0) {
            int err = errno; close(cur_fd);
            return errno_status(create_missing ? 13 : 12, err);
        }
        struct stat st;
        if (fstat(next_fd, &st) < 0 || !S_ISDIR(st.st_mode)) { close(next_fd); close(cur_fd); return ADM_ERR_CORRUPT; }
        close(cur_fd);
        cur_fd = next_fd;
    }
    if (pos < 0) close(cur_fd); /* ".", "..", or an oversized component */
    else *out_fd = cur_fd;
    return (pos < 0) ? ADM_ERR_BAD_ARG : ADM_OK;
}

/* Open root_path component-by-component using O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC (never follow symlinks at any level). */
static AdmStatus open_root_dir_nofollow(const AdmStore *store, bool create_missing, int *out_fd) {
    if (store == NULL || out_fd == NULL || store->root_path[0] == '\0') return ADM_ERR_BAD_ARG;
    *out_fd = -1;
    const char *root = store->root_path, *cont = store->container_path;
    int64_t rp[3] = {0};
    int64_t pk = adm_s_root_dir_plan((const uint8_t *)root, (int64_t)strlen(root),
                                     (const uint8_t *)cont, (int64_t)strlen(cont), rp);
    if (pk < 0) return ADM_ERR_BAD_ARG;
    if (pk == 0 && rp[1] != 0 && !create_missing) {
        int rfd = open(root, O_RDONLY | O_DIRECTORY | (rp[2] != 0 ? O_NOFOLLOW : 0) | O_CLOEXEC);
        if (rfd >= 0) { *out_fd = rfd; return ADM_OK; }
        if (errno == ELOOP || errno == ENOTDIR) return ADM_ERR_CORRUPT;
        if (errno == ENOENT) return ADM_ERR_NOT_FOUND;
    }
    const char *sdir = (pk == 0) ? cont : ((pk == 1) ? "/" : ".");
    int cur_fd = open(sdir, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    if (cur_fd < 0) return (pk == 0 && !create_missing) ? errno_status(16, errno) : ADM_ERR_PERSIST_FAILED;
    struct stat st;
    if (fstat(cur_fd, &st) < 0 || !S_ISDIR(st.st_mode)) { close(cur_fd); return ADM_ERR_CORRUPT; }
    return walk_components_nofollow(cur_fd, root + (size_t)rp[0], create_missing, out_fd);
}

/* --------------------------------------------------------------------------
 * S4 Creation (section 5.1)
 * -------------------------------------------------------------------------- */

static AdmStatus write_marker_record_flushed(AdmStore *store, int ed_fd, const char *enc_name, const char *ed_id,
                                             const char *fname, const uint8_t *buf, size_t len, bool do_flush,
                                             const char *dir_tag, bool intent_quar) {
    bool fl_fail = false;
    AdmStatus st = write_new_file(store, ed_fd, fname, buf, len, do_flush, &fl_fail);
    if (st == ADM_OK && do_flush && dir_tag != NULL && flush_dir_fd(store, ed_fd, dir_tag, NULL) < 0) {
        fl_fail = true; st = ADM_ERR_PERSIST_FAILED;
    }
    if (st != ADM_OK && fl_fail) {
        if (intent_quar) record_intent_quarantine(store, ed_fd, enc_name, ed_id);
        else record_data_quarantine(store, ed_fd, enc_name, ed_id);
    }
    return st;
}

static AdmStatus write_crec_marker(AdmStore *store, int ed_fd, const char *enc_name, const char *ed_id,
                                     uint8_t mode, uint8_t cls, uint64_t heap_budget, bool is_stable,
                                     bool do_flush, const char *dir_tag) {
    AdmCreationRec crec = { .mode = mode, .cls = cls, .heap_budget = heap_budget };
    strcpy(crec.ed_id, ed_id); strcpy(crec.enc_name, enc_name);
    uint8_t buf[512]; size_t blen = 0u;
    AdmStatus st = is_stable ? adm_admt_encode(&crec, buf, sizeof(buf), &blen) : adm_admk_encode(&crec, buf, sizeof(buf), &blen);
    if (st != ADM_OK) return st;
    return write_marker_record_flushed(store, ed_fd, enc_name, ed_id, is_stable ? ".stable" : ".created", buf, blen, do_flush, dir_tag, false);
}

static AdmStatus create_write_ed_meta(AdmStore *store, int root_fd, int name_fd, int ed_fd,
                                      const char *enc_name, const char *ed_id, uint8_t dur_mode,
                                      uint8_t dur_class, uint64_t heap_budget, const AdmCreateFiles *files) {
    bool do_flush = (dur_mode != ADM_DUR_MODE_NONE), fl_fail = false;
    uint8_t *inv_slot1 = (uint8_t *)calloc(1u, ADM_ADMN_SLOT_BYTES);
    if (inv_slot1 == NULL) return ADM_ERR_CAPACITY_EXCEEDED;
    const struct { const char *n; const uint8_t *d; size_t l; } init_f[4] = {
        { "genesis.adms", files->genesis, files->genesis_len }, { "log-1.adml", files->log1_hdr, files->log1_hdr_len },
        { "manifest.0", files->manifest0, files->manifest0_len }, { "manifest.1", inv_slot1, ADM_ADMN_SLOT_BYTES }
    };
    AdmStatus st = ADM_OK;
    for (int i = 0; i < 4 && st == ADM_OK; i++) st = write_new_file(store, ed_fd, init_f[i].n, init_f[i].d, init_f[i].l, do_flush, &fl_fail);
    free(inv_slot1);
    if (st != ADM_OK) return st;
    if (do_flush && flush_dir_fd(store, ed_fd, "create-init-dir", NULL) < 0) return ADM_ERR_PERSIST_FAILED;
    emit_step(store, "create.before_created", enc_name, ed_id);
    if ((st = write_crec_marker(store, ed_fd, enc_name, ed_id, dur_mode, dur_class, heap_budget, false, do_flush, NULL)) != ADM_OK) return st;
    emit_step(store, "create.after_created", enc_name, ed_id);
    if ((st = edition_dir_barrier(store, root_fd, name_fd, ed_fd, dur_mode, dur_class, ".created", NULL)) != ADM_OK) {
        record_data_quarantine(store, ed_fd, enc_name, ed_id); return st;
    }
    emit_step(store, "create.before_stable", enc_name, ed_id);
    return write_crec_marker(store, ed_fd, enc_name, ed_id, dur_mode, dur_class, heap_budget, true, do_flush, "create-stable-dir");
}

/* Shared name-dir lock + root/enc_name open + flock helper (mode: 0=open, 1=create, 2=destroy). */
static AdmStatus store_open_locked_name_dir(AdmStore *store, const char *raw_name, int mode,
                                            char enc_name[ADM_MAX_ENC_NAME_BYTES + 1],
                                            int *out_root_fd, int *out_name_fd, bool *out_lock_held) {
    *out_root_fd = *out_name_fd = -1;
    *out_lock_held = false;
    AdmStatus st = adm_encode_name(raw_name, enc_name, ADM_MAX_ENC_NAME_BYTES + 1u);
    if (st != ADM_OK) return st;
    if ((st = inproc_lock_op(store, enc_name, 0)) != ADM_OK) return st;
    *out_lock_held = true;
    st = open_root_dir_nofollow(store, mode == 1, out_root_fd);
    if (st != ADM_OK) return (mode == 2 && st == ADM_ERR_NOT_FOUND) ? ADM_OK : st;
    /* Alien-S plan: k = fstatat outcome (0 dir, 1 non-dir, 2 ENOENT, 3 error); 1 = open, 2 = mkdir + open. */
    struct stat nst;
    int64_t k = (mode == 0) ? 0 : (fstatat(*out_root_fd, enc_name, &nst, AT_SYMLINK_NOFOLLOW) != 0)
                ? ((errno == ENOENT) ? 2 : 3) : (S_ISDIR(nst.st_mode) ? 0 : 1);
    int64_t plan = adm_sp_s_name_dir_plan(mode, 0, k);
    if (plan <= 0) return (AdmStatus)plan;
    if (plan == 2 && mkdirat(*out_root_fd, enc_name, 0700) != 0 && errno != EEXIST) return errno_to_write_status(errno);
    if ((*out_name_fd = open_dir_nf(*out_root_fd, enc_name)) < 0)
        return (mode == 0) ? errno_status(0, errno)
                           : (AdmStatus)adm_sp_s_name_dir_plan(mode, 1, (errno == ENOTDIR || errno == ELOOP) ? 0 : 1);
    return flock_dir_nb(*out_name_fd);
}

AdmStatus adm_store_create_edition(AdmStore *store, const char *raw_name, uint8_t dur_mode,
                                   uint8_t dur_class, uint64_t heap_budget,
                                   const AdmCreateFiles *files, char *out_ed_id, size_t out_ed_cap) {
    int64_t cv[5] = { (store != NULL && raw_name != NULL && files != NULL && files->genesis != NULL &&
                       files->log1_hdr != NULL && files->manifest0 != NULL),
                      files ? (int64_t)files->manifest0_len : 0, adm_durability_valid(dur_mode, dur_class),
                      (int64_t)heap_budget, (int64_t)dur_mode };
    int64_t cr = adm_s_store_policy(2, cv, NULL);
    if (cr < 0) return (AdmStatus)cr;
    char enc_name[ADM_MAX_ENC_NAME_BYTES + 1];
    AdmStatus st = adm_encode_name(raw_name, enc_name, sizeof(enc_name));
    if (st != ADM_OK) return st;
    if (cr == 1 && adm_store_detect_class(store) < dur_class) return ADM_ERR_DURABILITY_UNAVAILABLE;
    int root_fd = -1, name_fd = -1;
    bool locked = false;
    st = store_open_locked_name_dir(store, raw_name, 1, enc_name, &root_fd, &name_fd, &locked);
    if (st != ADM_OK) goto fail_unlock;

    char ed_dirs[64][ADM_EDITION_DIR_BYTES + 1];
    size_t ed_cnt = 0;
    if ((st = list_edition_dirs_opt(store, name_fd, false, ed_dirs, 64u, &ed_cnt)) != ADM_OK) goto fail_unlock;
    AdmEdClass classes[64];
    for (size_t i = 0; i < ed_cnt; i++) {
        if ((st = adm_store_classify_edition(store, name_fd, enc_name, ed_dirs[i], &classes[i])) != ADM_OK) goto fail_unlock;
        if ((st = (AdmStatus)adm_s_create_check_editions((const uint8_t *)&classes[i], (int64_t)sizeof(AdmEdClass), 1)) != ADM_OK) goto fail_unlock;
    }
    for (size_t i = 0; i < ed_cnt && st == ADM_OK; i++) {
        if (classes[i].state == ADM_ED_DESTROYING) st = finish_destruction(store, root_fd, name_fd, enc_name, ed_dirs[i], &classes[i].destroy_rec, true, false);
        else if (classes[i].state == ADM_ED_GARBAGE) st = remove_garbage_edition(store, name_fd, ed_dirs[i]);
    }
    if (st != ADM_OK) goto fail_unlock;

    store->faults.backup_exclude_count++;
    if (fault_should_fail(store, ADM_FAULT_BACKUP_EXCLUDE, "root", NULL) ||
        adm_apple_exclude_backup(store->root_path) != ADM_OK) { st = ADM_ERR_PERSIST_FAILED; goto fail_unlock; }
    (void)adm_apple_set_protection(store->root_path);

    char ed_dir[ADM_EDITION_DIR_BYTES + 1], ed_full[1400];
    const char *ed_id = ed_dir + 3;
    uint8_t rnd[8]; /* fresh "ed-" + 16 lowercase hex edition directory name */
    if ((st = adm_store_random_bytes(rnd, sizeof(rnd))) != ADM_OK) goto fail_unlock;
    (void)adm_s_hex16_encode(rnd, 8, (uint8_t *)ed_dir, ADM_EDITION_DIR_BYTES + 1, 1);
    if (mkdirat(name_fd, ed_dir, 0700) != 0) { st = errno_to_write_status(errno); goto fail_unlock; }
    snprintf(ed_full, sizeof(ed_full), "%s/%s/%s", store->root_path, enc_name, ed_dir);
    store->faults.backup_exclude_count++;
    if (fault_should_fail(store, ADM_FAULT_BACKUP_EXCLUDE, ed_dir, NULL) ||
        adm_apple_exclude_backup(ed_full) != ADM_OK) { st = ADM_ERR_PERSIST_FAILED; goto fail_unlock; }
    int ed_fd = open_dir_nf(name_fd, ed_dir);
    if (ed_fd < 0) { st = ADM_ERR_PERSIST_FAILED; goto fail_unlock; }
    st = create_write_ed_meta(store, root_fd, name_fd, ed_fd, enc_name, ed_id, dur_mode, dur_class, heap_budget, files);
    close(ed_fd);
    if (st == ADM_OK && out_ed_id != NULL && out_ed_cap > ADM_EDITION_ID_BYTES) memcpy(out_ed_id, ed_id, ADM_EDITION_ID_BYTES + 1u);

fail_unlock:
    if (name_fd >= 0) close(name_fd);
    if (root_fd >= 0) close(root_fd);
    if (locked) (void)inproc_lock_op(store, enc_name, 1);
    return st;
}

/* --------------------------------------------------------------------------
 * S7/S8 Opening (section 5.2) and Open Handle Operations (sections 3.3, 6.2)
 * -------------------------------------------------------------------------- */

static void handle_init_fds(AdmStoreHandle *h) {
    memset(h, 0, sizeof(*h));
    h->root_fd = h->name_fd = h->ed_fd = h->m0_fd = h->m1_fd = h->active_log_fd = -1;
    for (size_t i = 0; i < ADM_HANDLE_CACHE_CAP; i++) h->cache[i].fd = -1;
}

/* Drop one open candidate's products from h: pinned manifest fds, premmap, cached slots, and the engine listing. */
static void handle_drop_products(AdmStoreHandle *h) {
    close_fd_p(&h->m0_fd);
    close_fd_p(&h->m1_fd);
    adm_store_handle_discard_premmap(h);
    adm_store_release_slot_buf(h->store, h->cached_m0);
    adm_store_release_slot_buf(h->store, h->cached_m1);
    h->cached_m0 = h->cached_m1 = NULL;
    h->cached_m0_len = h->cached_m1_len = 0u;
    h->cached_eng_valid = false;
}

/* Classify every edition of the open name. The first non-garbage one is the selection (sel, *sel_fd, scan) with
 * its products in h; a garbage edition before it drops them again. An edition after the selection only needs its
 * garbage verdict (any other state is CORRUPT), so it is classified without products. */
static AdmStatus open_select_ed(AdmStore *store, AdmStoreHandle *h, const char *enc_name, bool hint_lazy_v2,
                                bool want_rw_man, char ed_dirs[64][ADM_EDITION_DIR_BYTES + 1], size_t *out_ed_cnt,
                                size_t *out_sel_idx, AdmEdClass *sel, AdmEdScanCache *scan, int *sel_fd) {
    AdmStatus st = list_edition_dirs_opt(store, h->name_fd, true, ed_dirs, 64u, out_ed_cnt);
    AdmEdClass tcls;
    size_t ng_cnt = 0u;
    for (size_t i = 0; i < *out_ed_cnt && st == ADM_OK; i++) {
        bool first = (ng_cnt == 0u);
        AdmEdScanCache sc = { .h = h };
        AdmEdClass *c = first ? sel : &tcls;
        int efd = -1;
        st = classify_edition_internal(store, h->name_fd, enc_name, ed_dirs[i], c, first ? &efd : NULL,
                                       hint_lazy_v2, want_rw_man, first ? &sc : NULL);
        if (st == ADM_OK && c->state != ADM_ED_GARBAGE && ng_cnt++ == 0u) {
            *out_sel_idx = i;
            *scan = sc;
            *sel_fd = efd;
        } else if (first) {
            close_fd_p(&efd);
            handle_drop_products(h);
        }
    }
    if (st != ADM_OK || ng_cnt > 1u) {
        close_fd_p(sel_fd);
        handle_drop_products(h);
        return (st != ADM_OK) ? st : ADM_ERR_CORRUPT;
    }
    for (size_t i = 0; i < *out_ed_cnt && ng_cnt == 0u; i++) {
        if (adm_store_is_unmap_quarantined(store, enc_name, ed_dirs[i] + 3u)) return ADM_ERR_IO;
        (void)remove_garbage_edition(store, h->name_fd, ed_dirs[i]);
    }
    return (ng_cnt == 0u) ? ADM_ERR_NOT_FOUND : ADM_OK;
}

/* Entries open must probe on disk: the scan saw_mask when trustworthy, else all. */
static uint32_t scan_need_mask(const AdmStore *store, const AdmEdScanCache *scan) {
    return (scan->scan_ok && store->faults.fail_op == ADM_FAULT_NONE) ? scan->saw_mask : 0xFFFFFFFFu;
}

static AdmStatus open_pin_writable_fds(AdmStore *store, AdmStoreHandle *out, const AdmEdScanCache *scan) {
    if (!out->writable) {
        close_fd_p(&out->m0_fd);
        close_fd_p(&out->m1_fd);
        return ADM_OK;
    }
    /* Scan saw_mask bits 5..7 (manifest.0, manifest.1, log-1.adml); a pinned manifest must be single-linked. */
    static const char *const names[3] = { "manifest.0", "manifest.1", "log-1.adml" };
    int *fds[3] = { &out->m0_fd, &out->m1_fd, &out->active_log_fd };
    uint32_t need = scan_need_mask(store, scan);
    struct stat st;
    int fd = -1;
    for (int i = 0; i < 3; i++) {
        if (i == 2 && out->m0_fd < 0 && out->m1_fd < 0) return ADM_ERR_CORRUPT;
        fd = (*fds[i] < 0 && (need & (32u << i)) != 0u)
             ? openat(out->ed_fd, names[i], O_RDWR | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK) : -1;
        if (fd >= 0 && (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode) || (i < 2 && st.st_nlink != 1))) {
            close(fd);
            return ADM_ERR_CORRUPT;
        }
        if (fd >= 0) *fds[i] = fd;
    }
    if (fd >= 0) { /* the last pass pinned log-1.adml (st is its stat): its ledger starts at the current size */
        out->active_log_seq = 1u;
        out->logs[0] = (AdmLogLedger){ .active = true, .log_seq = 1u, .end_offset = (uint64_t)st.st_size };
    }
    return ADM_OK;
}

AdmStatus adm_store_open_edition_v2(AdmStore *store, const char *raw_name, const AdmStoreOpenOpts *opts,
                                    bool hint_lazy_v2, AdmStoreHandle *out) {
    if (store == NULL || raw_name == NULL || opts == NULL || out == NULL ||
        (opts->require_writable && opts->read_only_requested)) return ADM_ERR_BAD_ARG;
    handle_init_fds(out);
    out->store = store;
    char enc_name[ADM_MAX_ENC_NAME_BYTES + 1];
    AdmStatus st = store_open_locked_name_dir(store, raw_name, 0, enc_name, &out->root_fd, &out->name_fd, &out->lock_held);
    if (out->lock_held) { strcpy(out->raw_name, raw_name); strcpy(out->enc_name, enc_name); }
    if (st != ADM_OK) goto fail;

    char ed_dirs[64][ADM_EDITION_DIR_BYTES + 1];
    size_t ed_cnt = 0u, ng_idx = 0u;
    AdmEdClass sel;
    AdmEdScanCache scan = { .h = out };
    int sel_fd = -1;
    if ((st = open_select_ed(store, out, enc_name, hint_lazy_v2, !opts->read_only_requested, ed_dirs, &ed_cnt,
                             &ng_idx, &sel, &scan, &sel_fd)) != ADM_OK) goto fail;
    out->had_garbage_eds = (ed_cnt > 1u);
    const AdmEdClass *ed = &sel;
    const char *ed_dir = ed_dirs[ng_idx], *eid = ed_dir + 3u; /* validated "ed-" + 16 hex */
    if (adm_store_is_unmap_quarantined(store, enc_name, eid)) { st = ADM_ERR_IO; goto fail_ed; }
    int64_t ev_out[3] = {0}, ev_r = adm_s_open_ed_eval((const uint8_t *)ed, (int64_t)sizeof(*ed), 0, NULL, ev_out);
    if (ev_r == 1) {
        close_fd_p(&sel_fd);
        st = finish_destruction(store, out->root_fd, out->name_fd, enc_name, ed_dir, &ed->destroy_rec, true, false);
        if (st == ADM_OK) st = ADM_ERR_NOT_FOUND;
        goto fail;
    }
    if (ev_r != 0) { st = (AdmStatus)ev_r; goto fail_ed; }

    if (sel_fd >= 0 && (ed->ed_stat_valid || ed_cnt == 1u)) {
        struct stat chk_st;
        if (ed_cnt > 1u && (fstatat(out->name_fd, ed_dir, &chk_st, AT_SYMLINK_NOFOLLOW) != 0 || !S_ISDIR(chk_st.st_mode) ||
                            (uint64_t)chk_st.st_dev != ed->ed_dev || (uint64_t)chk_st.st_ino != ed->ed_ino)) {
            st = ADM_ERR_PERSIST_FAILED; goto fail_ed;
        }
        out->ed_fd = sel_fd; out->ed_stat_valid = ed->ed_stat_valid; out->ed_dev = ed->ed_dev; out->ed_ino = ed->ed_ino;
    } else {
        close_fd_p(&sel_fd);
        if ((out->ed_fd = open_dir_nf(out->name_fd, ed_dir)) < 0) { st = ADM_ERR_PERSIST_FAILED; goto fail; }
        struct stat ed_st;
        if (fstat(out->ed_fd, &ed_st) == 0) { out->ed_stat_valid = true; out->ed_dev = (uint64_t)ed_st.st_dev; out->ed_ino = (uint64_t)ed_st.st_ino; }
        if (!ed->ed_stat_valid || !out->ed_stat_valid || out->ed_dev != ed->ed_dev || out->ed_ino != ed->ed_ino) {
            scan.scan_ok = false;
            handle_drop_products(out);
        }
    }
    strcpy(out->ed_id, ed->ed_id); out->dur_mode = ed->created_rec.mode; out->dur_class = ed->created_rec.cls;
    out->heap_budget = ed->created_rec.heap_budget; out->was_unstable = (ev_out[1] != 0);
    out->stable_valid = ed->has_stable; out->selected_manifest_gen = (uint64_t)ev_out[0];

    int64_t adp_c = (ev_out[2] != 0) ? (int64_t)adm_store_detect_class(store) : 0;
    bool diff_boot_wf = false, skip_wf = (scan_need_mask(store, &scan) & 8u) == 0u;
    bool quar = adm_store_is_data_quarantined(store, enc_name, out->ed_id) ||
                (!skip_wf && check_disk_write_failed(store, out->ed_fd, enc_name, out->ed_id, &diff_boot_wf));
    out->had_diff_boot_wf = diff_boot_wf;
    int64_t fin_v[7] = { opts->read_only_requested, opts->require_writable, out->was_unstable,
                         out->dur_mode, out->dur_class, adp_c, quar }, fin_o[2] = {0};
    st = (AdmStatus)adm_s_open_ed_eval(NULL, 0, 1, fin_v, fin_o);
    out->dur_degraded = (fin_o[0] != 0); out->writable = (fin_o[1] != 0);
    if (st != ADM_OK) goto fail;

    if (out->writable && out->ed_fd >= 0 && (scan_need_mask(store, &scan) & 16u) != 0u) { /* fail_op may change */
        int sfd = open_dir_nf(out->ed_fd, "vec_staging");
        if (sfd >= 0) { (void)delete_edition_contents_except_depth(store, sfd, NULL, false); close(sfd); }
    }
    if ((st = open_pin_writable_fds(store, out, &scan)) != ADM_OK) goto fail;
    return ADM_OK;
fail_ed:
    close_fd_p(&sel_fd);
fail:
    adm_store_handle_close(out);
    return st;
}

AdmStatus adm_store_open_edition(AdmStore *store, const char *raw_name, const AdmStoreOpenOpts *opts,
                                 AdmStoreHandle *out) {
    return adm_store_open_edition_v2(store, raw_name, opts, false, out);
}

/* Section 5.2 step 6: run creation barrier, stabilize .stable, clean different-boot .write-failed & garbage. */
AdmStatus adm_store_handle_prepare_mutation(AdmStoreHandle *h) {
    if (h == NULL || h->store == NULL) return ADM_ERR_BAD_ARG;
    bool fb = !h->cached_eng_valid || h->store->faults.fail_op != ADM_FAULT_NONE;
    int64_t pv[9] = { h->poisoned, h->writable, h->mutation_prepared, h->dur_mode, h->stable_valid,
                      h->was_unstable, (int64_t)h->selected_manifest_gen, fb || h->had_diff_boot_wf, fb || h->had_garbage_eds };
    int64_t pm = adm_s_store_policy(1, pv, NULL);
    if (pm <= 0) return (AdmStatus)pm;
    bool do_flush = (pm & 1) != 0;
    if ((pm & 2) != 0 && edition_dir_barrier(h->store, h->root_fd, h->name_fd, h->ed_fd, h->dur_mode, h->dur_class,
                                             ".created", h->stable_valid ? ".stable" : NULL) != ADM_OK) {
        record_data_quarantine(h->store, h->ed_fd, h->enc_name, h->ed_id);
        if (h->was_unstable) return ADM_ERR_PERSIST_FAILED;
        h->writable = false; h->dur_degraded = true; return ADM_ERR_DURABILITY_DEGRADED;
    }
    emit_step(h->store, "open.after_creation_barrier", h->enc_name, h->ed_id);
    if ((pm & 4) != 0) {
        bool was_present = false;
        AdmStatus st = safe_unlinkat(h->store, h->ed_fd, ".stable", false, &was_present);
        if (st == ADM_OK && was_present && do_flush && flush_dir_fd(h->store, h->ed_fd, "unlink-torn-stable", NULL) < 0) st = ADM_ERR_PERSIST_FAILED;
        if (st == ADM_OK) st = write_crec_marker(h->store, h->ed_fd, h->enc_name, h->ed_id, h->dur_mode, h->dur_class, h->heap_budget, true, do_flush, "stabilize-dir");
        if (st != ADM_OK) {
            if (h->was_unstable) return ADM_ERR_PERSIST_FAILED;
            h->writable = false; h->dur_degraded = true; return ADM_ERR_DURABILITY_DEGRADED;
        }
        h->stable_valid = true;
    }
    bool diff_boot = false; /* pm bit 8: drop a .write-failed proven to come from a different boot */
    if ((pm & 8) != 0 && !check_disk_write_failed(h->store, h->ed_fd, h->enc_name, h->ed_id, &diff_boot) && diff_boot)
        (void)safe_unlinkat(h->store, h->ed_fd, ".write-failed", false, NULL);
    if ((pm & 16) != 0) {
        char ed_dirs[64][ADM_EDITION_DIR_BYTES + 1]; size_t ed_cnt = 0;
        if (list_edition_dirs_opt(h->store, h->name_fd, false, ed_dirs, 64u, &ed_cnt) == ADM_OK) {
            for (size_t i = 0; i < ed_cnt; i++) {
                AdmEdClass c;
                if (strcmp(ed_dirs[i] + 3, h->ed_id) != 0 &&
                    adm_store_classify_edition(h->store, h->name_fd, h->enc_name, ed_dirs[i], &c) == ADM_OK &&
                    c.state == ADM_ED_GARBAGE) (void)remove_garbage_edition(h->store, h->name_fd, ed_dirs[i]);
            }
        }
    }
    h->mutation_prepared = true;
    return ADM_OK;
}

/* --------------------------------------------------------------------------
 * 16-entry LRU cache + 448-entry succeeded early-flush table (section 3.3)
 * -------------------------------------------------------------------------- */

_Static_assert(sizeof(AdmEarlyFlushEntry) == 80u && offsetof(AdmEarlyFlushEntry, seq) == 8u && offsetof(AdmEarlyFlushEntry, name) == 16u, "AdmEarlyFlushEntry layout");

static void early_flush_record(AdmStoreHandle *h, const char *fname) {
    if (h->early_flushed == NULL) h->early_flushed = calloc(ADM_EARLY_FLUSH_CAP, sizeof(*h->early_flushed));
    if (h->early_flushed == NULL) return;
    (void)adm_s_early_flush_op((uint8_t *)h->early_flushed, (int64_t)(ADM_EARLY_FLUSH_CAP * sizeof(AdmEarlyFlushEntry)),
                               (const uint8_t *)fname, (int64_t)strlen(fname), (int64_t)(++h->early_seq), 0);
}

static bool early_flush_consume(AdmStoreHandle *h, const char *fname) {
    if (h->early_flushed == NULL) return false;
    return adm_s_early_flush_op((uint8_t *)h->early_flushed, (int64_t)(ADM_EARLY_FLUSH_CAP * sizeof(AdmEarlyFlushEntry)),
                                (const uint8_t *)fname, (int64_t)strlen(fname), 0, 1) != 0;
}

/* Open a regular file with acc | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK; open errors map through errno policy site.
 * For an O_CREAT open, a non-NULL *out_created is set (never cleared) once openat succeeds on a file that was
 * absent before the open (a failed openat created nothing). */
static AdmStatus open_reg_in_ed(int ed_fd, const char *fname, int acc, int64_t site,
                                int *out_fd, uint64_t *out_sz, bool *out_created) {
    struct stat st;
    bool missed = out_created != NULL && (acc & O_CREAT) != 0 && fstatat(ed_fd, fname, &st, AT_SYMLINK_NOFOLLOW) < 0 &&
                  errno == ENOENT;
    int fd = openat(ed_fd, fname, acc | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK, 0600);
    if (fd < 0) return errno_status(site, errno);
    if (missed) *out_created = true;
    if (fstat(fd, &st) < 0 || !S_ISREG(st.st_mode)) { close(fd); return ADM_ERR_CORRUPT; }
    *out_fd = fd;
    if (out_sz != NULL) *out_sz = (st.st_size > 0) ? (uint64_t)st.st_size : 0u;
    return ADM_OK;
}

/* Close a used cache slot's fd and reset the slot to unused with fd -1. */
static void slot_reset(AdmCacheSlot *s) {
    if (s->used) close(s->fd);
    *s = (AdmCacheSlot){ .fd = -1 };
}

/* Evict used slot idx: a dirty slot is flushed first (recorded as early-flushed); a failed flush poisons the handle. */
static AdmStatus cache_evict_slot(AdmStoreHandle *h, size_t idx) {
    AdmCacheSlot *s = &h->cache[idx];
    bool fl = s->dirty && h->dur_mode != ADM_DUR_MODE_NONE;
    bool bad = fl && flush_file_fd(h->store, s->fd, s->name, NULL) < 0;
    if (fl && !bad) early_flush_record(h, s->name);
    slot_reset(s);
    if (!bad) return ADM_OK;
    h->poisoned = true;
    record_data_quarantine(h->store, h->ed_fd, h->enc_name, h->ed_id);
    return ADM_ERR_PERSIST_FAILED;
}

static AdmStatus cache_get_fd(AdmStoreHandle *h, const char *fname, bool for_write, bool create_if_missing,
                              int *out_fd, AdmCacheSlot **out_slot) {
    if (out_slot != NULL) *out_slot = NULL;
    size_t flen = strlen(fname);
    int64_t pin = adm_sp_s_pinned_fd((const uint8_t *)fname, (int64_t)flen, h->m0_fd, h->m1_fd, h->active_log_fd,
                                     (int64_t)h->active_log_seq);
    if (pin >= 0) {
        *out_fd = (int)pin;
        return ADM_OK;
    }
    int64_t sidx = 0;
    int64_t hit = adm_s_lru_cache_op((const uint8_t *)h->cache, (int64_t)sizeof(h->cache), (const uint8_t *)fname, (int64_t)flen, 0, &sidx);
    if (hit < 0) return ADM_ERR_IO;
    if (hit == 1) {
        AdmCacheSlot *sl = &h->cache[(size_t)sidx];
        if (for_write && !sl->writable) {
            int nfd = -1;
            AdmStatus ost = open_reg_in_ed(h->ed_fd, fname, O_RDWR, 10, &nfd, NULL, NULL);
            if (ost != ADM_OK) return ost;
            close(sl->fd); sl->fd = nfd; sl->writable = true;
        }
        sl->lru_tick = ++h->lru_clock; *out_fd = sl->fd; if (out_slot != NULL) *out_slot = sl;
        return ADM_OK;
    }
    size_t victim = (size_t)sidx;
    AdmStatus est = h->cache[victim].used ? cache_evict_slot(h, victim) : ADM_OK;
    if (est != ADM_OK) return est;
    int acc = (for_write ? O_RDWR : O_RDONLY) | (create_if_missing ? O_CREAT : 0);
    int fd = -1;
    AdmStatus ost = open_reg_in_ed(h->ed_fd, fname, acc, 10, &fd, NULL, &h->dir_dirty);
    if (ost != ADM_OK) return ost;
    h->cache[victim] = (AdmCacheSlot){ .used = true, .fd = fd, .writable = for_write, .lru_tick = ++h->lru_clock };
    int64_t nsz = (int64_t)sizeof(h->cache[victim].name); /* valid engine names (<= 32 B) always fit */
    (void)adm_sp_s_row_push((uint8_t *)h->cache[victim].name, nsz, 0, nsz, (const uint8_t *)fname, (int64_t)flen);
    *out_fd = fd; if (out_slot != NULL) *out_slot = &h->cache[victim];
    return ADM_OK;
}

AdmStatus adm_store_handle_read_file(AdmStoreHandle *h, const char *fname, uint64_t off,
                                     uint8_t *buf, size_t len, size_t *out_read) {
    if (h == NULL || name_class(fname) < 2 || (buf == NULL && len > 0u) ||
        !check_io_span(off, len)) return ADM_ERR_BAD_ARG;
    int fd = -1;
    AdmStatus st = cache_get_fd(h, fname, false, false, &fd, NULL);
    if (st != ADM_OK) return st;
    return (pread_all(fd, buf, len, off, out_read, NULL) < 0) ? ADM_ERR_IO : ADM_OK;
}

AdmStatus adm_store_handle_read_small_ro(AdmStoreHandle *h, const char *fname, uint64_t max_bytes,
                                         uint8_t *buf, size_t cap, uint64_t *out_size, size_t *out_read) {
    if (h == NULL || h->ed_fd < 0 || name_class(fname) < 2 ||
        (buf == NULL && cap > 0u) || out_size == NULL || out_read == NULL) return ADM_ERR_BAD_ARG;
    *out_size = 0u;
    *out_read = 0u;
    if (h->store != NULL && h->store->faults.fail_op != ADM_FAULT_NONE) return ADM_ERR_BUSY;
    int fd = open_ro_nf(h->ed_fd, fname);
    if (fd < 0) return errno_status(2, errno);
    if (cap >= 64u && max_bytes >= (uint64_t)cap) {
        size_t fg = 0u;
        int fe = 0;
        if (pread_all(fd, buf, cap, 0u, &fg, &fe) < 0) {
            close(fd);
            return errno_status(18, fe);
        }
        if (fg > 0u && fg < cap) { close(fd); *out_size = (uint64_t)fg; *out_read = fg; return ADM_OK; }
    }
    struct stat st;
    if (fstat(fd, &st) < 0) { close(fd); return ADM_ERR_IO; }
    int64_t sv[7] = { 5, S_ISREG(st.st_mode), 0, 0, (int64_t)st.st_size, (int64_t)max_bytes, (int64_t)cap };
    AdmStatus gst = (AdmStatus)adm_s_store_handle_guard(3, NULL, 0, NULL, 0, sv);
    if (gst == ADM_ERR_CORRUPT) { close(fd); return gst; }
    uint64_t fsz = (uint64_t)st.st_size;
    *out_size = fsz;
    if (gst != ADM_OK) { close(fd); return gst; }
    int rc = (fsz > 0u) ? pread_all(fd, buf, (size_t)fsz, 0u, out_read, NULL) : 0;
    close(fd);
    return (rc < 0) ? ADM_ERR_IO : ADM_OK;
}

#ifdef ADM_ENABLE_TEST_HOOKS
static _Atomic uint64_t g_adm_madv_normal_calls = 0u;
static _Atomic uint64_t g_adm_madv_random_calls = 0u;
static _Atomic uint64_t g_adm_madv_willneed_calls = 0u;

void adm_test_reset_madv_counts(void) {
    atomic_store_explicit(&g_adm_madv_normal_calls, 0u, memory_order_relaxed);
    atomic_store_explicit(&g_adm_madv_random_calls, 0u, memory_order_relaxed);
    atomic_store_explicit(&g_adm_madv_willneed_calls, 0u, memory_order_relaxed);
}

void adm_test_get_madv_counts(uint64_t *normal_out, uint64_t *random_out, uint64_t *willneed_out) {
    if (normal_out != NULL) *normal_out = atomic_load_explicit(&g_adm_madv_normal_calls, memory_order_relaxed);
    if (random_out != NULL) *random_out = atomic_load_explicit(&g_adm_madv_random_calls, memory_order_relaxed);
    if (willneed_out != NULL) *willneed_out = atomic_load_explicit(&g_adm_madv_willneed_calls, memory_order_relaxed);
}
#endif

static void record_madv_hook(bool is_random) {
#if defined(MADV_RANDOM) && defined(MADV_NORMAL) && defined(ADM_ENABLE_TEST_HOOKS)
    atomic_fetch_add_explicit(is_random ? &g_adm_madv_random_calls : &g_adm_madv_normal_calls, 1u, memory_order_relaxed);
#else
    (void)is_random;
#endif
}

AdmStatus adm_store_handle_mmap_segment(AdmStoreHandle *h, const char *fname, uint64_t expected_len,
                                        int seg_kind, void **out_base, size_t *out_len) {
    if (h == NULL || h->ed_fd < 0 || name_class(fname) < 2 || out_base == NULL || out_len == NULL)
        return ADM_ERR_BAD_ARG;
    *out_base = NULL; *out_len = 0u;
    int64_t gv[7] = { 4, 0, 0, 0, (int64_t)expected_len, (int64_t)seg_kind, (int64_t)adm_store_handle_open_fd_count(h) };
    AdmStatus gst = (AdmStatus)adm_s_store_handle_guard(3, NULL, 0, NULL, 0, gv);
    if (gst != ADM_OK) return gst;
    bool use_random = ((seg_kind & ADM_MMAP_FLAG_RANDOM) != 0);
    int fd = open_ro_nf(h->ed_fd, fname);
    if (fd < 0) return errno_status(7, errno);
    struct stat st;
    if (fstat(fd, &st) < 0) { (void)close(fd); return ADM_ERR_IO; }
    int64_t mv[4] = { S_ISREG(st.st_mode), (int64_t)st.st_size, adm_s_mmap_seg_max_bytes((int64_t)seg_kind),
                      (int64_t)expected_len };
    if (adm_s_store_policy(3, mv, NULL) != 0) { (void)close(fd); return ADM_ERR_CORRUPT; }
    size_t map_len = (size_t)st.st_size;
    void *base = mmap(NULL, map_len, PROT_READ, MAP_PRIVATE, fd, 0);
    int saved_errno = errno; (void)close(fd);
    if (base == MAP_FAILED) return errno_status(4, saved_errno);
#if defined(MADV_RANDOM) && defined(MADV_NORMAL)
    if (use_random) (void)madvise(base, map_len, MADV_RANDOM);
#endif
    record_madv_hook(use_random);
    *out_base = base; *out_len = map_len;
    return ADM_OK;
}

void adm_store_handle_discard_premmap(AdmStoreHandle *h) {
    if (h != NULL && h->premmap_base != NULL) {
        (void)munmap(h->premmap_base, h->premmap_len);
        h->premmap_base = NULL; h->premmap_len = 0u; h->premmap_name[0] = '\0'; h->premmap_adaptive_random = false;
    }
}

AdmStatus adm_store_handle_take_premmap(AdmStoreHandle *h, const char *fname, uint64_t expected_len,
                                        int seg_kind, void **out_base, size_t *out_len,
                                        bool *out_adaptive_random) {
    if (out_adaptive_random != NULL) *out_adaptive_random = false;
    int64_t pv[4] = { (h != NULL && h->premmap_base != NULL), h ? (int64_t)h->premmap_len : 0, (int64_t)expected_len, (int64_t)seg_kind };
    if (h != NULL && fname != NULL && out_base != NULL && out_len != NULL &&
        adm_s_store_handle_guard(1, (const uint8_t *)h->premmap_name, (int64_t)strlen(h->premmap_name),
                                 (const uint8_t *)fname, (int64_t)strlen(fname), pv) != 0) {
        bool was_ar = h->premmap_adaptive_random;
        *out_base = h->premmap_base; *out_len = h->premmap_len;
        if (out_adaptive_random != NULL) *out_adaptive_random = was_ar;
        h->premmap_base = NULL; h->premmap_len = 0u; h->premmap_name[0] = '\0'; h->premmap_adaptive_random = false;
        record_madv_hook(was_ar);
        return ADM_OK;
    }
    adm_store_handle_discard_premmap(h);
    return adm_store_handle_mmap_segment(h, fname, expected_len, seg_kind, out_base, out_len);
}

AdmStatus adm_store_handle_file_size(AdmStoreHandle *h, const char *fname, uint64_t *out_size) {
    if (h == NULL || name_class(fname) < 2 || out_size == NULL) return ADM_ERR_BAD_ARG;
    struct stat st;
    if (fstatat(h->ed_fd, fname, &st, AT_SYMLINK_NOFOLLOW) < 0) return errno_status(17, errno);
    if (!S_ISREG(st.st_mode)) return ADM_ERR_CORRUPT;
    *out_size = (uint64_t)st.st_size;
    return ADM_OK;
}

AdmStatus adm_store_handle_write_file(AdmStoreHandle *h, const char *fname, uint64_t off,
                                      const uint8_t *buf, size_t len, bool create_if_missing) {
    if (h == NULL || name_class(fname) < 2 || (buf == NULL && len > 0u)) return ADM_ERR_BAD_ARG;
    int64_t gv[7] = { 1, h->poisoned, h->writable, 0, (int64_t)off, (int64_t)len, 0 };
    AdmStatus gst = (AdmStatus)adm_s_store_handle_guard(3, NULL, 0, NULL, 0, gv);
    if (gst != ADM_OK) return gst;
    int fd = -1;
    AdmCacheSlot *slot = NULL;
    AdmStatus st = cache_get_fd(h, fname, true, create_if_missing, &fd, &slot);
    if (st != ADM_OK) return st;
    (void)early_flush_consume(h, fname);
    int werr = 0;
    if (pwrite_all(h->store, fd, fname, buf, len, off, &werr) < 0) { h->poisoned = true; return errno_to_write_status(werr); }
    if (slot != NULL) slot->dirty = true;
    return ADM_OK;
}

_Static_assert(sizeof(AdmLogLedger) == 40u && offsetof(AdmLogLedger, active) == 0u &&
               offsetof(AdmLogLedger, log_seq) == 8u && offsetof(AdmLogLedger, end_offset) == 16u &&
               offsetof(AdmLogLedger, appended_lsn) == 24u && offsetof(AdmLogLedger, flushed_lsn) == 32u &&
               _Generic(((AdmLogLedger *)0)->end_offset, uint64_t: 1, default: 0) == 1, "AdmLogLedger layout");

static AdmLogLedger *find_log_ledger(AdmStoreHandle *h, uint64_t log_seq) {
    int64_t idx = adm_s_log_ledger_op((uint8_t *)h->logs, (int64_t)sizeof(h->logs), (int64_t)log_seq, 0, 0, 0);
    return (idx >= 0) ? &h->logs[idx] : NULL;
}

static AdmLogLedger *alloc_log_ledger(AdmStoreHandle *h, uint64_t log_seq, uint64_t init_off) {
    int64_t idx = adm_s_log_ledger_op((uint8_t *)h->logs, (int64_t)sizeof(h->logs), (int64_t)log_seq, (int64_t)h->active_log_seq, (int64_t)init_off, 1);
    return (idx >= 0) ? &h->logs[idx] : NULL;
}

static void close_lru_slot_by_name(AdmStoreHandle *h, const char *fname) {
    size_t flen = strlen(fname);
    for (;;) {
        int64_t idx = adm_s_lru_cache_op((const uint8_t *)h->cache, (int64_t)sizeof(h->cache),
                                         (const uint8_t *)fname, (int64_t)flen, 1, NULL);
        if (idx < 0) break;
        slot_reset(&h->cache[(size_t)idx]);
    }
}

/* Pin ONLY the active log FD (H5); close previous active log on rotation so total FDs stay <= 23. */
static AdmStatus activate_log_fd(AdmStoreHandle *h, uint64_t log_seq, bool create_if_missing,
                                 AdmLogLedger **out_lg, char fname[64]) {
    (void)adm_s_fmt_log_name((int64_t)log_seq, (uint8_t *)fname, 64);
    if (h->active_log_fd >= 0 && h->active_log_seq == log_seq) {
        AdmLogLedger *lg = find_log_ledger(h, log_seq);
        if (lg == NULL) {
            struct stat lst;
            if (fstat(h->active_log_fd, &lst) != 0) return ADM_ERR_IO;
            lg = alloc_log_ledger(h, log_seq, (lst.st_size > 0) ? (uint64_t)lst.st_size : 0u);
            if (lg == NULL) return ADM_ERR_CAPACITY_EXCEEDED;
        }
        *out_lg = lg;
        return ADM_OK;
    }
    int fd = -1;
    uint64_t sz = 0u;
    AdmStatus ost = open_reg_in_ed(h->ed_fd, fname, O_RDWR | (create_if_missing ? O_CREAT : 0), 11, &fd, &sz,
                                   &h->dir_dirty); /* a created entry needs the dir flush even on a ledger reject */
    if (ost != ADM_OK) return ost;
    AdmLogLedger *lg = alloc_log_ledger(h, log_seq, sz);
    if (lg == NULL) { close(fd); return ADM_ERR_CAPACITY_EXCEEDED; }
    close_lru_slot_by_name(h, fname);
    if (h->active_log_fd >= 0) close(h->active_log_fd);
    h->active_log_fd = fd;
    h->active_log_seq = log_seq;
    *out_lg = lg;
    return ADM_OK;
}

AdmStatus adm_store_handle_append_log(AdmStoreHandle *h, uint64_t log_seq, uint64_t lsn,
                                      const uint8_t *frame, size_t frame_len) {
    if (h == NULL || frame == NULL) return ADM_ERR_BAD_ARG;
    int64_t gv[7] = { 0, h->poisoned, h->writable, 0, (int64_t)log_seq, (int64_t)lsn, (int64_t)frame_len };
    AdmStatus gst = (AdmStatus)adm_s_store_handle_guard(3, NULL, 0, NULL, 0, gv);
    if (gst != ADM_OK) return gst;
    AdmLogLedger *lg = NULL;
    char fname[64];
    AdmStatus st = activate_log_fd(h, log_seq, true, &lg, fname);
    if (st != ADM_OK) return st;
    int64_t idx = (int64_t)(lg - h->logs), uv[3] = { (int64_t)frame_len, (int64_t)lsn, 0 }, eoff = 0;
    if (adm_s_store_log_update(0, (uint8_t *)h->logs, (int64_t)sizeof(h->logs), idx, uv, &eoff) != 0) return ADM_ERR_BAD_ARG;
    int werr = 0;
    if (pwrite_all(h->store, h->active_log_fd, fname, frame, frame_len, (uint64_t)eoff, &werr) < 0) {
        h->poisoned = true; return errno_to_write_status(werr);
    }
    uv[2] = 1;
    (void)adm_s_store_log_update(0, (uint8_t *)h->logs, (int64_t)sizeof(h->logs), idx, uv, &eoff);
    return ADM_OK;
}

static AdmStatus handle_persist_fail(AdmStoreHandle *h) {
    h->poisoned = true; record_data_quarantine(h->store, h->ed_fd, h->enc_name, h->ed_id);
    return ADM_ERR_PERSIST_FAILED;
}

static AdmStatus handle_flush_dir_if_dirty(AdmStoreHandle *h) {
    if (!h->dir_dirty) return ADM_OK;
    if (flush_dir_fd(h->store, h->ed_fd, "edition-dir-dirty", NULL) < 0) return handle_persist_fail(h);
    h->dir_dirty = false; return ADM_OK;
}

AdmStatus adm_store_handle_flush_log(AdmStoreHandle *h, uint64_t log_seq, uint64_t *out_flushed_lsn) {
    if (h == NULL || log_seq == 0u || log_seq > ADM_U60_MAX) return ADM_ERR_BAD_ARG;
    if (h->poisoned) return ADM_ERR_POISONED;
    AdmLogLedger *lg = find_log_ledger(h, log_seq);
    char fname[64];
    (void)adm_s_fmt_log_name((int64_t)log_seq, (uint8_t *)fname, (int64_t)sizeof(fname));
    bool is_active = (h->active_log_fd >= 0 && h->active_log_seq == log_seq);
    int fd = is_active ? h->active_log_fd : -1;
    struct stat lst;
    uint64_t lsz = 0u; /* a missing ledger starts at the log's current size */
    AdmStatus ost = is_active ? ADM_OK : open_reg_in_ed(h->ed_fd, fname, O_RDWR, 16, &fd, &lsz, NULL);
    if (ost != ADM_OK) return ost;
    if (lg == NULL && is_active && fstat(fd, &lst) == 0) lsz = (uint64_t)lst.st_size;
    if (lg == NULL) lg = alloc_log_ledger(h, log_seq, lsz);
    int64_t idx = (lg != NULL) ? (int64_t)(lg - h->logs) : -1, fl_commit = 0, tgt_lsn = 0;
    if (idx >= 0) (void)adm_s_store_log_update(1, (uint8_t *)h->logs, (int64_t)sizeof(h->logs), idx, &fl_commit, &tgt_lsn);
    int flush_rc = (h->dur_mode != ADM_DUR_MODE_NONE) ? flush_file_fd(h->store, fd, fname, NULL) : 0;
    if (!is_active) close(fd);
    AdmStatus st = (h->dur_mode == ADM_DUR_MODE_NONE) ? ADM_OK
                 : (flush_rc < 0) ? handle_persist_fail(h) : handle_flush_dir_if_dirty(h);
    if (st != ADM_OK) return st;
    fl_commit = 1;
    if (idx >= 0) (void)adm_s_store_log_update(1, (uint8_t *)h->logs, (int64_t)sizeof(h->logs), idx, &fl_commit, NULL);
    if (out_flushed_lsn != NULL) *out_flushed_lsn = (uint64_t)tgt_lsn;
    return ADM_OK;
}

AdmStatus adm_store_handle_flush_file(AdmStoreHandle *h, const char *fname) {
    if (h == NULL || name_class(fname) < 2) return ADM_ERR_BAD_ARG;
    if (h->poisoned) return ADM_ERR_POISONED;
    bool early = early_flush_consume(h, fname); /* early-flushed, no later writes: retire without a syscall (3.3) */
    if (h->dur_mode == ADM_DUR_MODE_NONE) return ADM_OK;
    if (early) return handle_flush_dir_if_dirty(h);
    int fd = -1;
    AdmCacheSlot *slot = NULL;
    AdmStatus st = cache_get_fd(h, fname, false, false, &fd, &slot);
    if (st != ADM_OK) return st;
    if (flush_file_fd(h->store, fd, fname, NULL) < 0) return handle_persist_fail(h);
    if (slot != NULL) slot->dirty = false;
    return handle_flush_dir_if_dirty(h);
}

AdmStatus adm_store_handle_close_file(AdmStoreHandle *h, const char *fname) {
    if (h == NULL || name_class(fname) < 2) return ADM_ERR_BAD_ARG;
    close_lru_slot_by_name(h, fname);
    (void)early_flush_consume(h, fname);
    return ADM_OK;
}

AdmStatus adm_store_handle_write_manifest_slot(AdmStoreHandle *h, int slot_idx,
                                               const uint8_t *slot_bytes, size_t len) {
    if (h == NULL || slot_bytes == NULL) return ADM_ERR_BAD_ARG;
    int64_t gv[7] = { 2, h->poisoned, h->writable, 0, (int64_t)slot_idx, (int64_t)len, 0 };
    AdmStatus gst = (AdmStatus)adm_s_store_handle_guard(3, NULL, 0, NULL, 0, gv);
    if (gst != ADM_OK) return gst;
    int *mfd = (slot_idx == 0) ? &h->m0_fd : &h->m1_fd;
    const char *fname = (slot_idx == 0) ? "manifest.0" : "manifest.1";
    if (*mfd < 0) {
        if (h->ed_fd < 0) return ADM_ERR_IO;
        AdmStatus ost = open_reg_in_ed(h->ed_fd, fname, O_CREAT | O_EXCL | O_RDWR, 14, mfd, NULL, NULL);
        if (ost != ADM_OK) return ost;
        h->dir_dirty = true;
    }
    int fd = *mfd;
    int werr = 0;
    if (pwrite_all(h->store, fd, fname, slot_bytes, len, 0u, &werr) < 0) { h->poisoned = true; return errno_to_write_status(werr); }
    struct stat mst;
    if (fstat(fd, &mst) != 0 || (uint64_t)mst.st_size != ADM_ADMN_SLOT_BYTES) {
        int tr_rc = 0;
        do { tr_rc = ftruncate(fd, (off_t)ADM_ADMN_SLOT_BYTES); } while (tr_rc < 0 && errno == EINTR);
        if (tr_rc < 0) { int terr = errno; h->poisoned = true; return errno_to_write_status(terr); }
    }
    if (h->dur_mode == ADM_DUR_MODE_NONE) return ADM_OK;
    return (flush_file_fd(h->store, fd, fname, NULL) < 0) ? handle_persist_fail(h) : handle_flush_dir_if_dirty(h);
}

void adm_store_handle_set_active_log(AdmStoreHandle *h, uint64_t log_seq) {
    if (h == NULL || log_seq == 0u) return;
    if (h->active_log_seq != log_seq) close_fd_p(&h->active_log_fd);
    h->active_log_seq = log_seq;
}

AdmStatus adm_store_handle_delete_file(AdmStoreHandle *h, const char *fname) {
    if (h == NULL || name_class(fname) < 2) return ADM_ERR_BAD_ARG;
    size_t flen = strlen(fname);
    int64_t fk = adm_s_ed_scan_classify_name((const uint8_t *)fname, (int64_t)flen);
    int64_t dseq = adm_sp_s_seq_name(0, (const uint8_t *)fname, (int64_t)flen); /* canonical log-<u60>.adml, else 0 */
    bool act = dseq > 0 && (uint64_t)dseq == h->active_log_seq;
    int64_t gv[7] = { 3, h->poisoned, h->writable, h->mutation_prepared, fk, act, 0 };
    AdmStatus gst = (AdmStatus)adm_s_store_handle_guard(3, NULL, 0, NULL, 0, gv);
    if (gst != ADM_OK) return gst;
    close_lru_slot_by_name(h, fname);
    (void)early_flush_consume(h, fname);
    if (dseq > 0) (void)adm_s_log_ledger_op((uint8_t *)h->logs, (int64_t)sizeof(h->logs), dseq, 0, 0, 2);
    return safe_unlinkat(h->store, h->ed_fd, fname, false, NULL);
}

AdmStatus adm_store_handle_list_engine_files(AdmStoreHandle *h, char names[][64], size_t cap, size_t *out_count) {
    if (h == NULL || out_count == NULL || (names == NULL && cap > 0u)) return ADM_ERR_BAD_ARG;
    *out_count = 0u;
    int64_t rows_len = (cap > (size_t)INT64_MAX / sizeof(names[0])) ? INT64_MAX : (int64_t)(cap * sizeof(names[0]));
    if (h->cached_eng_valid) {
        h->cached_eng_valid = false; /* Alien-S copy; < 0 rescans the directory */
        int64_t cr = adm_sp_s_rows_copy((uint8_t *)names, rows_len, (const uint8_t *)h->cached_eng_files,
                                        (int64_t)sizeof(h->cached_eng_files), (int64_t)h->cached_eng_cnt, 64);
        if (cr >= 0) {
            *out_count = (size_t)cr;
            return ADM_OK;
        }
    }
    ListRowsCtx ctx = { (uint8_t *)names, rows_len, (int64_t)sizeof(names[0]), 0, 12 };
    int rc = walk_dir_entries(h->ed_fd, true, list_rows_visit, &ctx);
    *out_count = (size_t)ctx.cnt;
    return (rc == -3) ? ADM_ERR_CAPACITY_EXCEEDED : (rc == 0) ? ADM_OK : ADM_ERR_IO;
}

uint32_t adm_store_handle_open_fd_count(const AdmStoreHandle *h) {
    if (h == NULL) return 0u;
    int64_t fds[6] = { h->root_fd, h->name_fd, h->ed_fd, h->m0_fd, h->m1_fd, h->active_log_fd };
    return (uint32_t)adm_s_store_handle_guard(0, (const uint8_t *)h->cache, (int64_t)sizeof(h->cache), NULL, 0, fds);
}

void adm_store_handle_close(AdmStoreHandle *h) {
    if (h == NULL) return;
    for (size_t i = 0; i < ADM_HANDLE_CACHE_CAP; i++) {
        if (h->cache[i].used) { close_fd_p(&h->cache[i].fd); h->cache[i].used = false; }
    }
    for (size_t i = 0; i < ADM_MAX_LOGS; i++) h->logs[i].active = false;
    close_fd_p(&h->active_log_fd); h->active_log_seq = 0u;
    handle_drop_products(h);
    close_fd_p(&h->ed_fd);
    close_fd_p(&h->name_fd); close_fd_p(&h->root_fd);
    free(h->early_flushed); h->early_flushed = NULL;
    if (h->lock_held && h->store != NULL) { (void)inproc_lock_op(h->store, h->enc_name, 1); h->lock_held = false; }
}

/* --------------------------------------------------------------------------
 * S9 Destruction (section 5.3)
 * -------------------------------------------------------------------------- */

_Static_assert(sizeof(AdmEdClass) == 944u && offsetof(AdmEdClass, state) == 0u &&
               offsetof(AdmEdClass, destroying_unreadable) == 22u &&
               offsetof(AdmEdClass, destroy_rec) + offsetof(AdmDestroyRec, mode) == 23u &&
               offsetof(AdmEdClass, destroy_rec) + offsetof(AdmDestroyRec, cls) == 24u &&
               offsetof(AdmEdClass, has_created) == 283u &&
               offsetof(AdmEdClass, created_rec) + offsetof(AdmCreationRec, mode) == 288u &&
               offsetof(AdmEdClass, created_rec) + offsetof(AdmCreationRec, cls) == 289u &&
               offsetof(AdmEdClass, created_rec) + offsetof(AdmCreationRec, heap_budget) == 296u &&
               offsetof(AdmEdClass, has_stable) == 568u &&
               offsetof(AdmEdClass, stable_rec) + offsetof(AdmCreationRec, mode) == 576u &&
               offsetof(AdmEdClass, stable_rec) + offsetof(AdmCreationRec, cls) == 577u &&
               offsetof(AdmEdClass, stable_rec) + offsetof(AdmCreationRec, heap_budget) == 584u &&
               offsetof(AdmEdClass, slot0_valid) == 857u && offsetof(AdmEdClass, slot0_unreadable) == 858u &&
               offsetof(AdmEdClass, slot0_hdr) == 864u &&
               offsetof(AdmEdClass, slot1_valid) == 888u && offsetof(AdmEdClass, slot1_unreadable) == 889u &&
               offsetof(AdmEdClass, slot1_hdr) == 896u &&
               sizeof(AdmEdStateKind) == 4u && sizeof(bool) == 1u &&
               offsetof(AdmSlotHeader, generation) == 0u && offsetof(AdmSlotHeader, dur_mode) == 8u &&
               offsetof(AdmSlotHeader, dur_class) == 9u && offsetof(AdmSlotHeader, heap_budget) == 16u &&
               ADM_ED_DESTROYING == 1 && ADM_ED_UNREADABLE_META == 2 && ADM_ED_STABLE == 3 &&
               ADM_ED_UNSTABLE == 4 && ADM_ED_CORRUPT == 5 && ADM_ED_GARBAGE == 6 && ADM_MMAP_FLAG_RANDOM == 0x0200 &&
               ADM_ERR_DURABILITY_UNAVAILABLE == -8 && sizeof(void *) == 8u && sizeof(long) == 8u &&
               _Generic(((AdmSlotHeader *)0)->generation, uint64_t: 1, default: 0) == 1 &&
               _Generic(((AdmSlotHeader *)0)->heap_budget, int64_t: 1, default: 0) == 1 &&
               _Generic(((AdmCreationRec *)0)->heap_budget, uint64_t: 1, default: 0) == 1 &&
               _Generic(((AdmLogLedger *)0)->appended_lsn, uint64_t: 1, default: 0) == 1 &&
               _Generic(((AdmLogLedger *)0)->flushed_lsn, uint64_t: 1, default: 0) == 1 &&
               _Generic(((AdmCacheSlot *)0)->lru_tick, uint64_t: 1, default: 0) == 1,
               "AdmEdClass & store_leaf_s constants + LP64 signedness");

static AdmStatus destroy_write_fresh_intent(AdmStore *store, int name_fd, const char *enc_name,
                                            const char *ed_dir, const char *ed_id, uint8_t mode,
                                            uint8_t cls, AdmDestroyRec *out_rec) {
    int ed_fd = open_dir_nf(name_fd, ed_dir);
    if (ed_fd < 0) return ADM_ERR_PERSIST_FAILED;
    bool do_flush = (mode != ADM_DUR_MODE_NONE), had_invalid = false;
    AdmStatus st = safe_unlinkat(store, ed_fd, ".destroying", false, &had_invalid);
    if (st == ADM_OK && had_invalid && do_flush && flush_dir_fd(store, ed_fd, "unlink-invalid-destroying", NULL) < 0) {
        st = ADM_ERR_PERSIST_FAILED;
    }
    if (st != ADM_OK) { close(ed_fd); return st; }

    AdmDestroyRec drec = { .mode = mode, .cls = cls };
    strcpy(drec.ed_id, ed_id); strcpy(drec.enc_name, enc_name);
    uint8_t dbuf[512]; size_t dlen = 0;
    if ((st = adm_admd_encode(&drec, dbuf, sizeof(dbuf), &dlen)) == ADM_OK) {
        st = write_marker_record_flushed(store, ed_fd, enc_name, ed_id, ".destroying", dbuf, dlen, do_flush, "destroying-dir", true);
    }
    close(ed_fd);
    if (st == ADM_OK) *out_rec = drec;
    return st;
}

AdmStatus adm_store_destroy_name(AdmStore *store, const char *raw_name) {
    if (store == NULL || raw_name == NULL) return ADM_ERR_BAD_ARG;
    char enc_name[ADM_MAX_ENC_NAME_BYTES + 1];
    int root_fd = -1, name_fd = -1;
    bool locked = false;
    AdmStatus st = store_open_locked_name_dir(store, raw_name, 2, enc_name, &root_fd, &name_fd, &locked);
    if (st != ADM_OK || name_fd < 0) goto out;

    char ed_dirs[64][ADM_EDITION_DIR_BYTES + 1];
    size_t ed_cnt = 0;
    if ((st = list_edition_dirs_opt(store, name_fd, false, ed_dirs, 64u, &ed_cnt)) != ADM_OK || ed_cnt == 0u) goto out;
    for (size_t i = 0; i < ed_cnt; i++) {
        if (adm_store_is_unmap_quarantined(store, enc_name, ed_dirs[i] + 3u)) { st = ADM_ERR_IO; goto out; }
    }

    AdmEdClass classes[64];
    uint8_t req_mc[128] = {0}, act[64];
    _Static_assert(sizeof(req_mc) == 2u * sizeof(act) && sizeof(classes) == sizeof(act) * sizeof(AdmEdClass), "act");
    for (size_t i = 0; i < ed_cnt; i++) {
        if ((st = adm_store_classify_edition(store, name_fd, enc_name, ed_dirs[i], &classes[i])) != ADM_OK) goto out;
    }
    int64_t strong = (int64_t)adm_store_strongest_root_class();
    int64_t dplan = adm_s_destroy_plan_editions((const uint8_t *)classes, (int64_t)(ed_cnt * sizeof(AdmEdClass)),
                                                (int64_t)ed_cnt, -1, strong, req_mc);
    if (dplan == 1) {
        dplan = adm_s_destroy_plan_editions((const uint8_t *)classes, (int64_t)(ed_cnt * sizeof(AdmEdClass)),
                                            (int64_t)ed_cnt, (int64_t)adm_store_detect_class(store), strong, req_mc);
    }
    /* act: 1 = intent check, 2 = fresh intent, 4 = garbage, 8 = finish inherited */
    if (dplan == 0 && adm_sp_s_destroy_actions((const uint8_t *)classes, (int64_t)sizeof(classes), (int64_t)ed_cnt,
                                               req_mc, (int64_t)sizeof(req_mc), act, (int64_t)sizeof(act)) < 0)
        dplan = ADM_ERR_CORRUPT;
    if (dplan != 0) { st = (AdmStatus)dplan; goto out; }
    for (size_t i = 0; i < ed_cnt; i++) {
        if ((act[i] & 1u) != 0u) {
            int ed_fd = open_dir_nf(name_fd, ed_dirs[i]);
            bool iq = (ed_fd < 0) || check_active_intent_quarantine(store, ed_fd, enc_name, classes[i].ed_id);
            close_fd_p(&ed_fd);
            if (iq) { st = ADM_ERR_PERSIST_FAILED; goto out; }
        }
    }
    for (size_t i = 0; i < ed_cnt; i++) {
        if ((act[i] & 2u) != 0u &&
            (st = destroy_write_fresh_intent(store, name_fd, enc_name, ed_dirs[i], classes[i].ed_id, req_mc[i * 2u],
                                             req_mc[i * 2u + 1u], &classes[i].destroy_rec)) != ADM_OK) goto out;
    }
    for (size_t i = 0; i < ed_cnt; i++) {
        st = ((act[i] & 4u) != 0u) ? remove_garbage_edition(store, name_fd, ed_dirs[i])
            : finish_destruction(store, root_fd, name_fd, enc_name, ed_dirs[i], &classes[i].destroy_rec,
                                 (act[i] & 8u) != 0u, true);
        if (st != ADM_OK) goto out;
    }
    st = ADM_OK;
out:
    if (name_fd >= 0) close(name_fd);
    if (root_fd >= 0) close(root_fd);
    if (locked) (void)inproc_lock_op(store, enc_name, 1);
    return st;
}

/* --------------------------------------------------------------------------
 * Standalone ADMH v1 Vector Import/Export POSIX Helpers (Addendum section 2.5)
 * -------------------------------------------------------------------------- */

static uint64_t g_vec_exp_seq = 0u;

#if !defined(__APPLE__)
/* Store st's (st_dev, st_ino) at p[0..1] and return 1: one present pair of the store_handle_guard mode 2 vector
 * { has_ed, ed_dev, ed_ino, has_vs, vs_dev, vs_ino, dev, ino }. */
static int64_t vec_ident(int64_t *p, const struct stat *st) {
    p[0] = (int64_t)(uint64_t)st->st_dev;
    p[1] = (int64_t)(uint64_t)st->st_ino;
    return 1;
}
#endif

static AdmStatus vec_check_parent_outside_managed(const AdmStoreHandle *h, int pfd) {
    if (h == NULL || pfd < 0) return ADM_ERR_BAD_ARG;
#if defined(__APPLE__)
    if (h->ed_fd < 0) return ADM_ERR_BAD_ARG;
    char p_canon[PATH_MAX], e_canon[PATH_MAX];
    if (fcntl(pfd, F_GETPATH, p_canon) < 0 || fcntl(h->ed_fd, F_GETPATH, e_canon) < 0) return ADM_ERR_BAD_ARG;
    size_t plen = strlen(p_canon), elen = strlen(e_canon);
    if (plen == 0u || elen == 0u || (elen == 1u && e_canon[0] == '/') ||
        adm_s_path_norm_and_contain((uint8_t *)p_canon, (int64_t)sizeof(p_canon), (int64_t)plen,
                                    (uint8_t *)e_canon, (int64_t)sizeof(e_canon), (int64_t)elen) != 0) {
        return ADM_ERR_BAD_ARG;
    }
    return ADM_OK;
#else
    int64_t mv[8] = { h->ed_stat_valid, (int64_t)h->ed_dev, (int64_t)h->ed_ino, 0, 0, 0, 0, 0 };
    struct stat st;
    if (h->ed_fd >= 0 && !h->ed_stat_valid && fstat(h->ed_fd, &st) == 0) mv[0] = vec_ident(mv + 1, &st);
    if (h->ed_fd >= 0 && fstatat(h->ed_fd, "vec_staging", &st, AT_SYMLINK_NOFOLLOW) == 0)
        mv[3] = vec_ident(mv + 4, &st);
    /* Walk pfd and up to 4096 ancestors to the root: none may be the edition dir or its vec_staging. */
    int cur_fd = pfd;
    bool ok = mv[0] != 0 && fstat(pfd, &st) == 0, at_root = false;
    for (int depth = 0; ok; depth++) {
        (void)vec_ident(mv + 6, &st);
        bool managed = adm_s_store_handle_guard(2, NULL, 0, NULL, 0, mv) != 0;
        if (managed || at_root || depth == 4096) {
            ok = !managed && at_root;
            break;
        }
        int next_fd = openat(cur_fd, "..", O_PATH | O_DIRECTORY | O_CLOEXEC);
        ok = next_fd >= 0 && fstat(next_fd, &st) == 0;
        at_root = ok && (int64_t)(uint64_t)st.st_dev == mv[6] && (int64_t)(uint64_t)st.st_ino == mv[7];
        if (cur_fd != pfd) close(cur_fd);
        cur_fd = next_fd;
    }
    if (cur_fd >= 0 && cur_fd != pfd) close(cur_fd);
    return ok ? ADM_OK : ADM_ERR_BAD_ARG;
#endif
}

static int open_dir_with_opath(const char *dir_path, bool allow_opath, int *out_err) {
    int fd = openat(AT_FDCWD, dir_path, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
#if defined(__linux__) && defined(O_PATH)
    if (fd < 0 && allow_opath && errno == EACCES) fd = openat(AT_FDCWD, dir_path, O_PATH | O_DIRECTORY | O_CLOEXEC);
#else
    (void)allow_opath;
#endif
    *out_err = errno; return fd;
}

AdmStatus adm_store_vec_split_and_check_parent(const AdmStoreHandle *h, const char *path,
                                               bool allow_opath_fallback, uint32_t reserve_fds,
                                               int *out_parent_fd, char *out_leaf, size_t leaf_cap) {
    if (!h || !path || !path[0] || !out_parent_fd || !out_leaf || leaf_cap < 4u) return ADM_ERR_BAD_ARG;
    *out_parent_fd = -1; out_leaf[0] = '\0';
    int64_t pv[4] = {0};
    if (adm_s_path_split_parent((const uint8_t *)path, (int64_t)strlen(path), (int64_t)leaf_cap, pv) == 0) return ADM_ERR_BAD_ARG;
    uint32_t open_fds = adm_store_handle_open_fd_count(h);
    if (open_fds > 23u || reserve_fds > 23u - open_fds) return ADM_ERR_CAPACITY_EXCEEDED;
    int pfd = -1, open_err = 0;
    if (pv[0] == 0) pfd = open_dir_with_opath(".", allow_opath_fallback, &open_err);
    else if (pv[0] == 1) pfd = open_dir_with_opath("/", false, &open_err);
    else {
        char *pdir = strndup(path, (size_t)pv[1]);
        if (pdir == NULL) return ADM_ERR_CAPACITY_EXCEEDED;
        pfd = open_dir_with_opath(pdir, allow_opath_fallback, &open_err);
        free(pdir);
    }
    if (pfd < 0) return errno_status(5, open_err);
    AdmStatus ast = vec_check_parent_outside_managed(h, pfd);
    if (ast != ADM_OK) { close(pfd); return ast; }
    memcpy(out_leaf, path + (size_t)pv[2], (size_t)pv[3] + 1u);
    *out_parent_fd = pfd; return ADM_OK;
}

static bool vec_copy_fd_exact(int sfd, int dfd, uint64_t fsz, uint8_t *cbuf) {
    for (uint64_t copied = 0u; copied < fsz; ) {
        size_t want = ((fsz - copied) > 65536u) ? 65536u : (size_t)(fsz - copied);
        if (read_fd_into(sfd, cbuf, want, true, NULL) < 0 ||
            pwrite_all(NULL, dfd, "vec_staging", cbuf, want, copied, NULL) < 0) return false;
        copied += (uint64_t)want;
    }
    uint8_t extra = 0u;
    size_t eg = 1u;
    return read_fd_into(sfd, &extra, 1u, false, &eg) == 0 && eg == 0u;
}

static int vec_open_unique_excl(int dirfd, int mode, int64_t v0, int64_t v1,
                                const char *avoid, size_t avoid_len, char *out_name, size_t name_cap) {
    for (uint64_t attempt = 0u; attempt < 256u; attempt++) {
        int64_t fv[2] = { (mode == 0) ? (int64_t)((uint64_t)v0 + attempt) : v0,
                          (mode == 2) ? (int64_t)__sync_add_and_fetch(&g_vec_exp_seq, 1u) : v1 };
        int64_t fr = adm_s_store_fmt_name((uint8_t *)out_name, (int64_t)name_cap, mode, fv,
                                          (const uint8_t *)avoid, (int64_t)avoid_len);
        if (mode == 0 ? (fr < 0) : (fr != 1)) { if (mode == 0) break; continue; }
        int fd = openat(dirfd, out_name, O_CREAT | O_EXCL | O_NOFOLLOW | O_WRONLY | O_CLOEXEC, 0600);
        if (fd >= 0 || errno != EEXIST) return fd;
    }
    return -1;
}

AdmStatus adm_store_vec_open_and_stage(AdmStoreHandle *h, const char *path, bool copy_to_staging,
                                       uint64_t seq, int64_t sid, uint64_t *out_size, int *out_fd,
                                       char *out_stage_name, size_t stage_cap) {
    if (h == NULL || path == NULL || out_size == NULL || out_fd == NULL) return ADM_ERR_BAD_ARG;
    *out_size = 0u; *out_fd = -1;
    if (out_stage_name != NULL && stage_cap > 0u) out_stage_name[0] = '\0';
    int pfd = -1; char leaf[256];
    AdmStatus st = adm_store_vec_split_and_check_parent(h, path, true, copy_to_staging ? 4u : 3u, &pfd, leaf, sizeof(leaf));
    if (st != ADM_OK) return st;
    int sfd = open_ro_nf(pfd, leaf), oerr = errno;
    close(pfd);
    if (sfd < 0) return errno_status(8, oerr);
    struct stat sst;
    if (fstat(sfd, &sst) < 0) { close(sfd); return ADM_ERR_IO; }
    int64_t vv[7] = { S_ISREG(sst.st_mode), (int64_t)sst.st_size, copy_to_staging, h->writable,
                      h->ed_fd >= 0 && h->store != NULL, out_stage_name != NULL, (int64_t)stage_cap };
    int64_t vr = adm_s_store_policy(4, vv, NULL);
    if (vr < 0) { close(sfd); return (AdmStatus)vr; }
    uint64_t fsz = (uint64_t)sst.st_size;
    if (vr == 0) { *out_size = fsz; *out_fd = sfd; return ADM_OK; }
    if (adm_store_free_space(h->store) < fsz) { close(sfd); return ADM_ERR_QUOTA_FULL; }
    if (mkdirat(h->ed_fd, "vec_staging", 0700) < 0 && errno != EEXIST) { close(sfd); return ADM_ERR_IO; }
    int sdir_fd = open_dir_nf(h->ed_fd, "vec_staging"), dfd = -1, mfd = -1, derr = 0;
    if (sdir_fd < 0) { close(sfd); return ADM_ERR_IO; }
    char sname[96];
    if ((dfd = vec_open_unique_excl(sdir_fd, 0, (int64_t)seq, sid, NULL, 0u, sname, sizeof(sname))) < 0) { st = ADM_ERR_IO; goto fail_sdir; }
    uint8_t *cbuf = (uint8_t *)malloc(65536u);
    if (cbuf == NULL) { st = ADM_ERR_CAPACITY_EXCEEDED; goto fail_unlink; }
    bool copy_ok = vec_copy_fd_exact(sfd, dfd, fsz, cbuf);
    free(cbuf); close(sfd); sfd = -1;
    if (!copy_ok || fchmod(dfd, 0400) < 0 || fsync(dfd) < 0) { st = ADM_ERR_IO; goto fail_unlink; }
    close(dfd); dfd = -1;
    if (flush_dir_fd(h->store, sdir_fd, "vec_staging", &derr) < 0) st = errno_status(19, derr);
    if (st != ADM_OK) goto fail_unlink;
    struct stat mst;
    if ((mfd = open_ro_nf(sdir_fd, sname)) < 0) { st = ADM_ERR_IO; goto fail_unlink; }
    if (fstat(mfd, &mst) < 0 || !S_ISREG(mst.st_mode) || (uint64_t)mst.st_size != fsz) { st = ADM_ERR_CORRUPT; goto fail_unlink; }
    close(sdir_fd); snprintf(out_stage_name, stage_cap, "%s", sname); *out_size = fsz; *out_fd = mfd;
    return ADM_OK;
fail_unlink:
    if (mfd >= 0) close(mfd);
    if (dfd >= 0) close(dfd);
    (void)unlinkat(sdir_fd, sname, 0);
fail_sdir:
    close(sdir_fd); if (sfd >= 0) close(sfd);
    return st;
}

void adm_store_vec_unlink_staged(AdmStoreHandle *h, const char *stage_name) {
    if (h == NULL || h->ed_fd < 0 || stage_name == NULL || stage_name[0] == '\0') return;
    int sdir_fd = open_dir_nf(h->ed_fd, "vec_staging");
    if (sdir_fd >= 0) { (void)unlinkat(sdir_fd, stage_name, 0); close(sdir_fd); }
}

AdmStatus adm_store_vec_export_preflight(const AdmStoreHandle *h, const char *out_path,
                                         int *out_parent_fd, char *out_leaf, size_t leaf_cap) {
    int pfd = -1;
    AdmStatus st = adm_store_vec_split_and_check_parent(h, out_path, false, 3u, &pfd, out_leaf, leaf_cap);
    if (st != ADM_OK) return st;
    struct stat lst;
    int fr = fstatat(pfd, out_leaf, &lst, AT_SYMLINK_NOFOLLOW);
    if ((fr == 0 && !S_ISREG(lst.st_mode)) || (fr < 0 && errno != ENOENT)) {
        close(pfd); out_leaf[0] = '\0'; return (fr == 0) ? ADM_ERR_BAD_ARG : ADM_ERR_IO;
    }
    *out_parent_fd = pfd; return ADM_OK;
}

AdmStatus adm_store_vec_export_commit(int parent_fd, const char *leaf, const uint8_t *data, size_t len) {
    if (parent_fd < 0 || leaf == NULL || leaf[0] == '\0' || (data == NULL && len > 0u)) return ADM_ERR_BAD_ARG;
    char tmp_leaf[128];
    int tfd = vec_open_unique_excl(parent_fd, 2, (int64_t)(unsigned long)getpid(), 0, leaf, strlen(leaf), tmp_leaf, sizeof(tmp_leaf));
    if (tfd < 0) return ADM_ERR_IO;
    if (pwrite_all(NULL, tfd, tmp_leaf, data, len, 0u, NULL) < 0 || fsync(tfd) < 0) {
        close(tfd); (void)unlinkat(parent_fd, tmp_leaf, 0); return ADM_ERR_IO;
    }
    close(tfd);
    if (renameat(parent_fd, tmp_leaf, parent_fd, leaf) < 0) {
        int rerr = errno;
        (void)unlinkat(parent_fd, tmp_leaf, 0);
        return errno_status(6, rerr);
    }
    return (fsync(parent_fd) < 0) ? errno_status(19, errno) : ADM_OK;
}

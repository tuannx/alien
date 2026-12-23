#ifndef ALIEN_ML_RT_COMMON_H
#define ALIEN_ML_RT_COMMON_H

#define _GNU_SOURCE
#ifndef RT_NOINLINE
#if defined(__GNUC__) || defined(__clang__)
#define RT_NOINLINE __attribute__((noinline))
#else
#define RT_NOINLINE
#endif
#endif
#include <ctype.h>
#include <dirent.h>
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <fenv.h>
#include <inttypes.h>
#include <limits.h>
#include <math.h>
#include <poll.h>
#include <pthread.h>
#include <sched.h>
#include <setjmp.h>
#include <signal.h>
#include <stdarg.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/statvfs.h>
#include <sys/types.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
#if defined(__aarch64__) && defined(__linux__)
#include <sys/auxv.h>
#endif
/* Linux-only kernel interfaces (futex, prctl, getrandom); Darwin gets the POSIX equivalents in
 * the "Host portability" section below, so this header and alien_ml_rt.c build on both hosts. */
#if defined(__linux__)
#include <linux/futex.h>
#include <sys/prctl.h>
#include <sys/random.h>
#include <sys/syscall.h>
#elif defined(__APPLE__)
#include <sys/random.h> /* getentropy */
#include <sys/sysctl.h>
#endif

/* -------------------------------------------------------------------------
 * Host portability (Linux and Darwin)
 * ------------------------------------------------------------------------- */

/* Darwin has no MSG_NOSIGNAL on older SDKs: sockets get SO_NOSIGPIPE from rt_fd_cloexec_setup instead. */
#ifndef MSG_NOSIGNAL
#define MSG_NOSIGNAL 0
#endif
#ifndef FUTEX_BITSET_MATCH_ANY
#define FUTEX_BITSET_MATCH_ANY 0xffffffffu
#endif

/* Marks a new fd close-on-exec (and optionally non-blocking); sockets also get SO_NOSIGPIPE where the
 * host has it. Returns fd, or -1 after closing it when fcntl fails. */
static inline int rt_fd_cloexec_setup(int fd, bool nonblock, bool is_socket) {
    if (fd < 0) return fd;
    int fdf = fcntl(fd, F_GETFD);
    int fl = nonblock ? fcntl(fd, F_GETFL) : 0;
    if (fdf < 0 || fcntl(fd, F_SETFD, fdf | FD_CLOEXEC) != 0 || fl < 0 ||
        (nonblock && fcntl(fd, F_SETFL, fl | O_NONBLOCK) != 0)) {
        int saved = errno;
        close(fd);
        errno = saved;
        return -1;
    }
#if defined(SO_NOSIGPIPE)
    if (is_socket) {
        int one = 1;
        (void)setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof(one));
    }
#else
    (void)is_socket;
#endif
    return fd;
}

/* socket() with SOCK_CLOEXEC (and SOCK_NONBLOCK when asked) on Linux, fcntl afterwards elsewhere. */
static inline int rt_socket_cloexec(int domain, int type, bool nonblock) {
#if defined(__linux__)
    return socket(domain, type | SOCK_CLOEXEC | (nonblock ? SOCK_NONBLOCK : 0), 0);
#else
    return rt_fd_cloexec_setup(socket(domain, type, 0), nonblock, true);
#endif
}

/* accept4(SOCK_CLOEXEC) on Linux; accept + FD_CLOEXEC (+ SO_NOSIGPIPE) elsewhere. */
static inline int rt_accept_cloexec(int fd) {
#if defined(__linux__)
    return accept4(fd, NULL, NULL, SOCK_CLOEXEC);
#else
    return rt_fd_cloexec_setup(accept(fd, NULL, NULL), false, true);
#endif
}

/* posix_fallocate on Linux. Darwin has no hole-filling preallocation for an existing range, so it reports
 * EOPNOTSUPP, which callers treat like a filesystem without fallocate support. */
static inline int rt_posix_fallocate(int fd, off_t off, off_t len) {
#if defined(__linux__)
    return posix_fallocate(fd, off, len);
#else
    (void)fd;
    (void)off;
    (void)len;
    return EOPNOTSUPP;
#endif
}

#if !defined(__linux__)
/* Parent-death watchdog for hosts without PR_SET_PDEATHSIG: polls getppid() and sends SIGTERM to the
 * thread that armed it (the accept loop) once the parent is gone. */
typedef struct {
    pid_t ppid;
    pthread_t target;
} RtPdeathWatch;

static void *rt_pdeath_watch_main(void *arg) {
    RtPdeathWatch w = *(RtPdeathWatch *)arg;
    free(arg);
    const struct timespec tick = { 0, 100L * 1000L * 1000L };
    while (getppid() == w.ppid) (void)nanosleep(&tick, NULL);
    (void)pthread_kill(w.target, SIGTERM);
    return NULL;
}
#endif

/* Delivers SIGTERM to the daemon when its parent (pid orig_ppid) exits: prctl on Linux, a detached
 * getppid() watchdog thread elsewhere. */
static inline void rt_set_parent_death_sigterm(pid_t orig_ppid) {
#if defined(__linux__)
    (void)orig_ppid;
    (void)prctl(PR_SET_PDEATHSIG, SIGTERM);
#else
    RtPdeathWatch *w = (RtPdeathWatch *)malloc(sizeof(*w));
    if (!w) return;
    w->ppid = orig_ppid;
    w->target = pthread_self();
    pthread_attr_t attr;
    pthread_t th;
    if (pthread_attr_init(&attr) != 0) {
        free(w);
        return;
    }
    (void)pthread_attr_setdetachstate(&attr, PTHREAD_CREATE_DETACHED);
    if (pthread_create(&th, &attr, rt_pdeath_watch_main, w) != 0) free(w);
    (void)pthread_attr_destroy(&attr);
#endif
}

#if !defined(__linux__)
/* Process-private futex emulation: a striped mutex/condvar parking lot keyed by address. A waiter
 * re-checks the word under its bucket lock before sleeping and a waker broadcasts under the same lock
 * after its store, so no wakeup is lost; waking every waiter of a bucket (any bitset) is only a
 * spurious wakeup, which every futex caller already tolerates by re-checking its condition. */
#define RT_PARK_BUCKETS 64u
typedef struct {
    pthread_mutex_t mu;
    pthread_cond_t cv;
} RtParkBucket;
static RtParkBucket g_rt_park[RT_PARK_BUCKETS];
static pthread_once_t g_rt_park_once = PTHREAD_ONCE_INIT;

static void rt_park_init(void) {
    for (unsigned i = 0; i < RT_PARK_BUCKETS; ++i) {
        (void)pthread_mutex_init(&g_rt_park[i].mu, NULL);
        (void)pthread_cond_init(&g_rt_park[i].cv, NULL);
    }
}

static inline RtParkBucket *rt_park_bucket(const void *addr) {
    (void)pthread_once(&g_rt_park_once, rt_park_init);
    uint64_t h = (uint64_t)(uintptr_t)addr * UINT64_C(0x9E3779B97F4A7C15);
    return &g_rt_park[(unsigned)(h >> 58) % RT_PARK_BUCKETS];
}

static inline void rt_park_wait(_Atomic uint32_t *uaddr, uint32_t expected) {
    RtParkBucket *b = rt_park_bucket((const void *)uaddr);
    pthread_mutex_lock(&b->mu);
    if (atomic_load_explicit(uaddr, memory_order_seq_cst) == expected) pthread_cond_wait(&b->cv, &b->mu);
    pthread_mutex_unlock(&b->mu);
}

static inline void rt_park_wake(_Atomic uint32_t *uaddr) {
    RtParkBucket *b = rt_park_bucket((const void *)uaddr);
    pthread_mutex_lock(&b->mu);
    pthread_cond_broadcast(&b->cv);
    pthread_mutex_unlock(&b->mu);
}
#endif

/* GCC defines __SANITIZE_ADDRESS__ under -fsanitize=address; clang only exposes
 * __has_feature(address_sanitizer). ASan builds must bypass the host pool so freed
 * slot buffers reach ASan's quarantine and every slot keeps exact-size redzones. */
#if defined(__SANITIZE_ADDRESS__)
#define RT_ASAN 1
#elif defined(__has_feature)
#if __has_feature(address_sanitizer)
#define RT_ASAN 1
#endif
#endif

#define RT_HANDLE_SLOT_BITS 15
#define RT_MAX_SLOTS (1 << RT_HANDLE_SLOT_BITS)
/* Keep opaque handles positive and within Alien's signed 61-bit integer. */
#define RT_HANDLE_GEN_MASK ((UINT64_C(1) << (60 - RT_HANDLE_SLOT_BITS)) - 1)
#define RT_MAX_KERNEL_ARGS 64
#define RT_MAX_BLOBS 2048
#define RT_MAX_KERNELS 4096
#define RT_KERNEL_HASH_SIZE 8192
#define RT_KERNEL_HASH_MASK (RT_KERNEL_HASH_SIZE - 1)
#define RT_KERNEL_HT_EMPTY ((int16_t)0)
#define RT_KERNEL_HT_TOMB ((int16_t)-1)
#define RT_MAX_PLANS 256
/* The device free-list must hold one buffer per plan op plus every plan input during
 * pre-capture warm-up (RT_PLAN_MAX_OPS + RT_PLAN_MAX_IO, asserted in rt_plan.h).
 * Ordinary frees still park at most RT_POOL_EAGER_MAX blocks. PLAN_RUN trims the pool
 * back to that limit after capture, so the larger table does not retain more idle VRAM. */
#define RT_MAX_POOL 20480
#define RT_POOL_EAGER_MAX 2048
#define RT_HOST_POOL_MAX 256
#define RT_HOST_POOL_MAX_BYTES (64ULL * 1024ULL * 1024ULL)
#define RT_HOST_POOL_BUCKETS 36
#define RT_HOST_BUCKET_CAP 32
#define RT_HOST_POOL_MAX_ALLOC (16ULL * 1024ULL * 1024ULL)
#define RT_MAX_ALIASES 32
#define RT_POOL_DEFAULT_THREADS 8
#define RT_POOL_MAX_THREADS 16
#define RT_MAX_LINE_BYTES (16 * 1024 * 1024)
#define RT_MAX_BLOB_READ_BYTES (256ULL * 1024ULL * 1024ULL)
#define RT_MAX_TENSOR_BLOB_BYTES (4ULL * 1024ULL * 1024ULL * 1024ULL)
/* Pre-capture blocks FREEd during a CUDA Graph capture, returned to cu_pool after CGRAPH_END. */
#define RT_MAX_DEFERRED_FREES 256
/* Persistent cuBLAS workspace attached at handle creation (never allocated during capture). */
#define RT_CUBLAS_WORKSPACE_BYTES ((size_t)32 * 1024 * 1024)
#define RT_CUBLAS_MAX_WORKSPACES 20
#define RT_MAX_SLOT_BYTES (64ULL * 1024ULL * 1024ULL * 1024ULL)

static inline void rt_cpu_relax(void) {
#if defined(__x86_64__) || defined(__i386__)
    __builtin_ia32_pause();
#elif defined(__aarch64__)
    __asm__ __volatile__("yield" ::: "memory");
#endif
}

/* Scoped thread-local SIGBUS guard for mmap-backed table accesses.
 * Installed lazily by rt_sigbus_init with SA_SIGINFO | SA_ONSTACK; when armed on the faulting
 * thread it recovers via siglongjmp, so external truncation or ENOSPC returns ERR_IO without
 * terminating the process. An unarmed fault is chained to the handler that was installed before
 * ours, with the kernel's own siginfo_t and ucontext_t, and ours stays installed for later guarded
 * accesses. rt_sigbus_uninstall (the in-process library's destroy) restores that previous handler
 * while ours is still the current one, so no dangling handler survives a dlclose. */
static _Thread_local sigjmp_buf g_rt_sigbus_jmp;
static _Thread_local volatile sig_atomic_t g_rt_sigbus_armed = 0;

/* What rt_sigbus_handler chains an unarmed fault to: the replaced handler and the flags that change how
 * it is called. A record is immutable while published (one per distinct replaced disposition), and the
 * handler snapshots the record under g_rt_sigbus_in_flight before invoking any chained callback. Records
 * are freed only in rt_sigbus_fini() after restoring the previous disposition and draining in-flight
 * readers to zero, so an install, uninstall, or unload never races a live handler. */
typedef struct RtSigbusChain {
    void (*handler)(int);                     /* SIG_DFL, SIG_IGN or a function */
    void (*action)(int, siginfo_t *, void *); /* the same function, called when flags holds SA_SIGINFO */
    int flags;                                /* SA_SIGINFO, SA_RESETHAND, SA_NODEFER of the replaced action */
    sigset_t mask;                            /* sa_mask of the replaced action */
    struct RtSigbusChain *next;               /* every record made so far (g_rt_sigbus_chains) */
} RtSigbusChain;
static RtSigbusChain g_rt_sigbus_chain_dfl = {.handler = SIG_DFL, .action = NULL, .flags = 0, .next = NULL};
static RtSigbusChain g_rt_sigbus_chain_uninstalled = {.handler = SIG_DFL, .action = NULL, .flags = 0, .next = NULL};
static _Atomic(RtSigbusChain *) g_rt_sigbus_chain = &g_rt_sigbus_chain_dfl;
_Static_assert(ATOMIC_POINTER_LOCK_FREE == 2, "rt_sigbus_handler needs lock-free pointer atomics");
/* The full replaced action (restored by rt_sigbus_uninstall) and the record list: only under g_rt_sigbus_mu. */
static struct sigaction g_rt_sigbus_prev;
static RtSigbusChain *g_rt_sigbus_chains = NULL;
static _Atomic bool g_rt_sigbus_installed = false;
static _Atomic int g_rt_sigbus_in_flight = 0;
static _Thread_local int g_rt_sigbus_tls_depth = 0;
static _Atomic bool g_rt_sigbus_ever_entered = false;
#ifdef ALIEN_ML_RT_FFI_SELFTEST
static _Atomic bool g_rt_sigbus_fail_init = false;
#endif
static pthread_mutex_t g_rt_sigbus_mu = PTHREAD_MUTEX_INITIALIZER;

/* Marks file-scope state a translation unit may include without referencing (standalone header builds). */
#if defined(__GNUC__) || defined(__clang__)
#define RT_MAYBE_UNUSED __attribute__((unused))
#else
#define RT_MAYBE_UNUSED
#endif

/* Owner tag of the process-wide registries (ANN indexes, dynamic embedding tables, columnar readers and
 * process groups): the in-process FFI context whose call runs on this thread, NULL in the daemon (one
 * session per process). Entries record the creating owner; lookups from any other context miss, and a
 * context's destroy releases exactly the entries it owns, so no context can reach, free or outlive into
 * another context's registry state. */
RT_MAYBE_UNUSED static _Thread_local const void *g_rt_reg_owner = NULL;

/* True for the kernel's synchronous SIGBUS memory faults, which the faulting access raises again when it
 * re-executes; false for a signal sent by kill, raise or sigqueue and for asynchronous reports such as a
 * queued BUS_MCEERR_AO. */
static inline bool rt_sigbus_repeats(const siginfo_t *info) {
    if (info == NULL) return false;
    switch (info->si_code) {
        case BUS_ADRALN:
        case BUS_ADRERR:
        case BUS_OBJERR:
#ifdef BUS_MCEERR_AR
        case BUS_MCEERR_AR:
#endif
            return true;
        default:
            return false;
    }
}

/* Reconciles any positive g_rt_sigbus_tls_depth on the current thread left behind when a chained
 * host handler exited via siglongjmp instead of returning into rt_sigbus_handler. */
static inline void rt_sigbus_reconcile_tls(void) {
    if (g_rt_sigbus_tls_depth > 0) {
        int d = g_rt_sigbus_tls_depth;
        g_rt_sigbus_tls_depth = 0;
        atomic_fetch_sub_explicit(&g_rt_sigbus_in_flight, d, memory_order_seq_cst);
    }
}

static void rt_sigbus_handler(int sig, siginfo_t *info, void *uctx) {
    atomic_store_explicit(&g_rt_sigbus_ever_entered, true, memory_order_seq_cst);
    if (g_rt_sigbus_armed) {
        g_rt_sigbus_armed = 0;
        siglongjmp(g_rt_sigbus_jmp, 1);
    }
    atomic_fetch_add_explicit(&g_rt_sigbus_in_flight, 1, memory_order_seq_cst);
    g_rt_sigbus_tls_depth++;
    RtSigbusChain snap;
    for (;;) {
        RtSigbusChain *prev = atomic_load_explicit(&g_rt_sigbus_chain, memory_order_seq_cst);
        if (prev == &g_rt_sigbus_chain_uninstalled) {
            /* Concurrently uninstalled: do not clobber the restored host handler with SIG_DFL. */
            if (g_rt_sigbus_tls_depth > 0) g_rt_sigbus_tls_depth--;
            atomic_fetch_sub_explicit(&g_rt_sigbus_in_flight, 1, memory_order_seq_cst);
            return;
        }
        snap = *prev;
        if (snap.handler == SIG_DFL || snap.handler == SIG_IGN) break;
        /* The kernel resets a one-shot (SA_RESETHAND) handler to SIG_DFL on delivery: only the thread that
         * retires its record calls it, and later unarmed faults take the default action. */
        if ((snap.flags & SA_RESETHAND) &&
            !atomic_compare_exchange_strong_explicit(&g_rt_sigbus_chain, &prev, &g_rt_sigbus_chain_dfl,
                                                     memory_order_seq_cst, memory_order_seq_cst)) {
            continue; /* retry against the record that replaced it */
        }
        break;
    }
    if (snap.handler != SIG_DFL && snap.handler != SIG_IGN) {
        sigset_t saved_mask;
        sigset_t block_mask = snap.mask;
        (void)sigprocmask(SIG_BLOCK, &block_mask, &saved_mask);
        if ((snap.flags & SA_NODEFER) && sigismember(&snap.mask, sig) != 1) {
            sigset_t unblock_sig;
            sigemptyset(&unblock_sig);
            sigaddset(&unblock_sig, sig);
            (void)sigprocmask(SIG_UNBLOCK, &unblock_sig, NULL);
        }
        if (snap.flags & SA_SIGINFO) {
            snap.action(sig, info, uctx);
        } else {
            snap.handler(sig);
        }
        (void)sigprocmask(SIG_SETMASK, &saved_mask, NULL);
        if (g_rt_sigbus_tls_depth > 0) g_rt_sigbus_tls_depth--;
        atomic_fetch_sub_explicit(&g_rt_sigbus_in_flight, 1, memory_order_seq_cst);
        return;
    }
    bool repeats = rt_sigbus_repeats(info);
    if (snap.handler == SIG_IGN && !repeats) {
        if (g_rt_sigbus_tls_depth > 0) g_rt_sigbus_tls_depth--;
        atomic_fetch_sub_explicit(&g_rt_sigbus_in_flight, 1, memory_order_seq_cst);
        return;
    }
    /* Default action (a repeating fault cannot be ignored): reinstate SIG_DFL and forget our installation,
     * so a later guarded access installs the guard again should the process survive. A repeating fault then
     * re-executes and dies with its real siginfo; anything else is re-raised (it stays pending until this
     * handler returns). */
    struct sigaction dfl;
    memset(&dfl, 0, sizeof(dfl));
    dfl.sa_handler = SIG_DFL;
    sigemptyset(&dfl.sa_mask);
    (void)sigaction(sig, &dfl, NULL);
    atomic_store_explicit(&g_rt_sigbus_installed, false, memory_order_release);
    if (g_rt_sigbus_tls_depth > 0) g_rt_sigbus_tls_depth--;
    atomic_fetch_sub_explicit(&g_rt_sigbus_in_flight, 1, memory_order_seq_cst);
    if (!repeats) (void)raise(sig);
}

/* Copies the canonical signal membership of src into a zero-padded sigset_t so memcmp
 * deduplication never depends on uninitialized trailing bytes left by glibc sigaction(). */
static inline void rt_sigbus_normalize_mask(sigset_t *dst, const sigset_t *src) {
    memset(dst, 0, sizeof(*dst));
    sigemptyset(dst);
#if defined(NSIG)
    const int max_sig = NSIG;
#elif defined(_NSIG)
    const int max_sig = _NSIG;
#else
    const int max_sig = 65;
#endif
    for (int s = 1; s < max_sig; ++s) {
        if (sigismember(src, s) == 1) (void)sigaddset(dst, s);
    }
}

/* Returns the immutable chain record for the action sa (made on first sight), or NULL when out of memory.
 * Our own handler (another install of this code) is never chained to. Caller holds g_rt_sigbus_mu. */
static inline RtSigbusChain *rt_sigbus_chain_for(const struct sigaction *sa) {
    void (*h)(int) = sa->sa_handler;
    int flags = sa->sa_flags & (SA_SIGINFO | SA_RESETHAND | SA_NODEFER);
    if (h == SIG_DFL || ((flags & SA_SIGINFO) && sa->sa_sigaction == rt_sigbus_handler)) {
        return &g_rt_sigbus_chain_dfl;
    }
    sigset_t norm;
    rt_sigbus_normalize_mask(&norm, &sa->sa_mask);
    for (RtSigbusChain *c = g_rt_sigbus_chains; c != NULL; c = c->next) {
        if (c->handler == h && c->flags == flags && memcmp(&c->mask, &norm, sizeof(c->mask)) == 0)
            return c;
    }
    RtSigbusChain *c = (RtSigbusChain *)calloc(1, sizeof(RtSigbusChain));
    if (c == NULL) return NULL;
    c->handler = h;
    c->action = sa->sa_sigaction;
    c->flags = flags;
    c->mask = norm;
    c->next = g_rt_sigbus_chains;
    g_rt_sigbus_chains = c;
    return c;
}

/* Installs the chaining SIGBUS guard if not already installed, and verifies on every call that our
 * handler is still live (never clobbering a host replacement handler). Returns true only when our guard
 * is actively installed and ready to catch faults; callers must fail closed without touching mmap memory
 * on false. */
#if defined(__GNUC__) || defined(__clang__)
__attribute__((warn_unused_result))
#endif
static inline bool rt_sigbus_init(void) {
    pthread_mutex_lock(&g_rt_sigbus_mu);
#ifdef ALIEN_ML_RT_FFI_SELFTEST
    if (atomic_load_explicit(&g_rt_sigbus_fail_init, memory_order_relaxed)) {
        pthread_mutex_unlock(&g_rt_sigbus_mu);
        return false;
    }
#endif
    if (atomic_load_explicit(&g_rt_sigbus_installed, memory_order_relaxed)) {
        struct sigaction cur;
        memset(&cur, 0, sizeof(cur));
        bool live = (sigaction(SIGBUS, NULL, &cur) == 0 && (cur.sa_flags & SA_SIGINFO) &&
                     cur.sa_sigaction == rt_sigbus_handler);
        pthread_mutex_unlock(&g_rt_sigbus_mu);
        return live;
    }
    /* Publish the record of the handler being replaced before ours can run; when sigaction replaced
     * a different one (another thread changed it in between), publish that one instead. */
    struct sigaction cur;
    memset(&cur, 0, sizeof(cur));
    RtSigbusChain *c = sigaction(SIGBUS, NULL, &cur) == 0 ? rt_sigbus_chain_for(&cur) : NULL;
    if (c != NULL) {
        atomic_store_explicit(&g_rt_sigbus_chain, c, memory_order_seq_cst);
        struct sigaction sa;
        memset(&sa, 0, sizeof(sa));
        sa.sa_sigaction = rt_sigbus_handler;
        sigemptyset(&sa.sa_mask);
        sa.sa_flags = SA_SIGINFO | SA_ONSTACK;
        memset(&cur, 0, sizeof(cur));
        if (sigaction(SIGBUS, &sa, &cur) == 0) {
            RtSigbusChain *c2 = rt_sigbus_chain_for(&cur);
            if (c2 == NULL) {
                (void)sigaction(SIGBUS, &cur, NULL);
            } else {
                if (c2 != c) atomic_store_explicit(&g_rt_sigbus_chain, c2, memory_order_seq_cst);
                g_rt_sigbus_prev = cur;
                atomic_store_explicit(&g_rt_sigbus_installed, true, memory_order_release);
            }
        }
    }
    bool ok = atomic_load_explicit(&g_rt_sigbus_installed, memory_order_relaxed);
    pthread_mutex_unlock(&g_rt_sigbus_mu);
    return ok;
}

static inline bool rt_sigbus_drain_in_flight(void) {
    struct timespec t0, now;
    bool has_clk = (clock_gettime(CLOCK_MONOTONIC, &t0) == 0);
    for (int spin = 0; spin < 2000; ++spin) {
        if (atomic_load_explicit(&g_rt_sigbus_in_flight, memory_order_seq_cst) == 0) return true;
        if (has_clk && clock_gettime(CLOCK_MONOTONIC, &now) == 0) {
            int64_t elapsed_ns = (int64_t)(now.tv_sec - t0.tv_sec) * 1000000000LL +
                                 (int64_t)(now.tv_nsec - t0.tv_nsec);
            if (elapsed_ns >= 25000000LL) break;
        }
        if (spin < 256) {
            sched_yield();
        } else {
            struct timespec ts = {.tv_sec = 0, .tv_nsec = 200000};
            (void)nanosleep(&ts, NULL);
        }
    }
    return atomic_load_explicit(&g_rt_sigbus_in_flight, memory_order_seq_cst) == 0;
}

/* Restores the handler rt_sigbus_init replaced when ours is still the current one (SIG_DFL when that
 * was a one-shot handler that already ran). Returns false when ours stays installed because a later
 * handler replaced it (that handler may chain to ours, so our code must stay mapped). Callers must
 * have quiesced every guarded access. If chained_host_out is non-NULL, sets it to true iff the saved
 * previous disposition was a real host handler function (neither SIG_DFL nor SIG_IGN). */
static inline bool rt_sigbus_uninstall_ex(bool *chained_host_out) {
    rt_sigbus_reconcile_tls();
    bool removed = true;
    bool chained_host = false;
    pthread_mutex_lock(&g_rt_sigbus_mu);
    if (atomic_load_explicit(&g_rt_sigbus_installed, memory_order_relaxed)) {
        chained_host = (g_rt_sigbus_prev.sa_flags & SA_SIGINFO)
            ? (g_rt_sigbus_prev.sa_sigaction != NULL &&
               (uintptr_t)g_rt_sigbus_prev.sa_sigaction != (uintptr_t)SIG_IGN &&
               g_rt_sigbus_prev.sa_sigaction != rt_sigbus_handler)
            : (g_rt_sigbus_prev.sa_handler != SIG_DFL && g_rt_sigbus_prev.sa_handler != SIG_IGN);
        struct sigaction cur, dfl;
        memset(&dfl, 0, sizeof(dfl));
        dfl.sa_handler = SIG_DFL;
        sigemptyset(&dfl.sa_mask);
        bool spent = atomic_load_explicit(&g_rt_sigbus_chain, memory_order_acquire) == &g_rt_sigbus_chain_dfl;
        if (sigaction(SIGBUS, NULL, &cur) == 0 && (cur.sa_flags & SA_SIGINFO) &&
            cur.sa_sigaction == rt_sigbus_handler && sigaction(SIGBUS, spent ? &dfl : &g_rt_sigbus_prev, NULL) == 0) {
            atomic_store_explicit(&g_rt_sigbus_installed, false, memory_order_seq_cst);
        } else {
            removed = false;
        }
    }
    pthread_mutex_unlock(&g_rt_sigbus_mu);
    if (chained_host_out) *chained_host_out = chained_host;
    return removed;
}

static inline bool rt_sigbus_uninstall(void) {
    return rt_sigbus_uninstall_ex(NULL);
}

/* Uninstalls the SIGBUS guard and drains any in-flight chained host handler up to 25 ms.
 * When already_pinned is true, restores the host handler in O(1) without repeating the 25 ms
 * drain (zero repeated stalls on subsequent last-session destroys). Returns false when the
 * DSO must be pinned outside dlclose(): when another handler displaced ours, when a real host
 * handler function was chained, when rt_sigbus_handler was ever entered (closing the
 * sigaction-restore / fetch_sub-to-ret unload race), or when a callback is still in flight.
 * When prev was SIG_DFL/SIG_IGN, rt_sigbus_handler was never entered, and sigaction cleanly
 * restored prev, returns true so normal dlopen/dlclose cycles unload cleanly with 0 leaks. */
static inline bool rt_sigbus_uninstall_and_drain(bool already_pinned) {
    bool chained_host = false;
    bool removed = rt_sigbus_uninstall_ex(&chained_host);
    if (already_pinned) return false;
    if (!removed) return false;
    bool entered = atomic_load_explicit(&g_rt_sigbus_ever_entered, memory_order_seq_cst);
    if (!chained_host && !entered &&
        atomic_load_explicit(&g_rt_sigbus_in_flight, memory_order_seq_cst) == 0) {
        return true;
    }
    (void)rt_sigbus_drain_in_flight();
    return false;
}

/* Library unload / exit cleanup: restores the previous SIGBUS handler, publishes the uninstalled
 * sentinel with seq_cst Dekker ordering, drains any in-flight handler callbacks up to a bounded
 * 25 ms CLOCK_MONOTONIC grace window, and frees all chain records once quiescent. Leaves records
 * allocated on non-quiescent timeout (e.g. an external thread that siglongjmp'd out of a host
 * handler) so a late reader never hits a UAF and dlclose never stalls indefinitely. */
static inline bool rt_sigbus_fini(void) {
    if (!rt_sigbus_uninstall()) return false;
    bool quiescent = false;
    pthread_mutex_lock(&g_rt_sigbus_mu);
    if (!atomic_load_explicit(&g_rt_sigbus_installed, memory_order_relaxed)) {
        atomic_store_explicit(&g_rt_sigbus_chain, &g_rt_sigbus_chain_uninstalled, memory_order_seq_cst);
        quiescent = rt_sigbus_drain_in_flight();
        if (quiescent) {
            RtSigbusChain *c = g_rt_sigbus_chains;
            g_rt_sigbus_chains = NULL;
            while (c != NULL) {
                RtSigbusChain *next = c->next;
                free(c);
                c = next;
            }
        }
    }
    pthread_mutex_unlock(&g_rt_sigbus_mu);
    return quiescent;
}

/* Strict C11 7.13.1.1p4 compliant SIGBUS guard: sigsetjmp() is tested directly
 * as `if (sigsetjmp(g_rt_sigbus_jmp, 1) == 0)` (never passed as a call arg).
 * Signal fences stop the compiler from hoisting/sinking guarded memory accesses
 * across the arm/disarm stores. Callers must not read non-volatile locals that
 * were modified inside the try block after a fault (C11 7.13.2.1p3). */
#define RT_SIGBUS_TRY_BEGIN()                                                \
    if (sigsetjmp(g_rt_sigbus_jmp, 1) == 0) {                                \
        g_rt_sigbus_armed = 1;                                               \
        atomic_signal_fence(memory_order_seq_cst);
#define RT_SIGBUS_CATCH()                                                    \
        atomic_signal_fence(memory_order_seq_cst);                           \
        g_rt_sigbus_armed = 0;                                               \
    } else {                                                                 \
        atomic_signal_fence(memory_order_seq_cst);                           \
        g_rt_sigbus_armed = 0;
#define RT_SIGBUS_TRY_END()                                                  \
    }

static inline bool rt_memcpy_sigbus_guarded(void *dst, const void *src, size_t nbytes) {
    if (nbytes == 0) return true;
    if (!rt_sigbus_init()) return false;
    volatile bool ok = false;
    RT_SIGBUS_TRY_BEGIN()
        memcpy(dst, src, nbytes);
        ok = true;
    RT_SIGBUS_CATCH()
        ok = false;
    RT_SIGBUS_TRY_END()
    return ok;
}

typedef void (*RtPoolTaskFn)(void *ctx, int tid, int nthreads);

typedef struct RtPool RtPool;
typedef struct RtPoolCore RtPoolCore;

struct RtPool {
    bool initialized;
    int cpu_budget; /* Effective CPU capacity, cached on first use by the dispatch thread. */
    int nthreads;
    int nworkers;
    uint32_t plan_entry_parked; /* Dispatch-thread snapshot scoped to multi-op CPU plans. */
    RtPoolCore *core; /* 64-byte aligned dispatch/barrier state, allocated in rt_pool_init. */
};

/* Dtype codes matching AlienArg */
typedef enum {
    DT_F32 = 0,
    DT_F64 = 1,
    DT_I32 = 2,
    DT_U32 = 3,
    DT_I64 = 4,
    DT_U64 = 5,
    DT_BOOL = 6,
    DT_F16 = 7,
    DT_BF16 = 8,
    DT_U8 = 9
} RtDtype;

typedef struct {
    int32_t kind;     /* 0=scalar, 1=slice_ro, 2=slice_mut */
    int32_t dtype;    /* 0=f32, 1=f64, 2=i32, 3=u32, 4=i64, 5=u64, 6=bool, 7=f16, 8=bf16, 9=u8 */
    void *ptr;        /* for slices */
    int64_t len;      /* element count for slices */
    union {
        float f32;
        double f64;
        int32_t i32;
        uint32_t u32;
        int64_t i64;
        uint64_t u64;
        uint16_t u16;
        uint8_t b;
    } val;
} AlienArg;

typedef void (*AlienKernelFn)(uint32_t bid_x, uint32_t bid_y, uint32_t bid_z,
                              uint32_t gdim_x, uint32_t gdim_y, uint32_t gdim_z,
                              const AlienArg *args, int32_t nargs,
                              _Atomic uint32_t *err_flag);

typedef void (*AlienKernelGridFn)(uint32_t bx_start, uint32_t bx_end,
                                  uint32_t gdim_x, uint32_t gdim_y, uint32_t gdim_z,
                                  const AlienArg *args, int32_t nargs,
                                  _Atomic uint32_t *err_flag);

#include "rt_device_abi.h"

#define RT_XFORM_MAX_FNS 25
#define RT_FLASH_DET_MAX_FNS 9
#define RT_VIT_MAX_FNS 48

/* Owned chunk of graph-private capture workspaces: spliced in strict O(1) without heap allocation
 * or copying when a graph is freed during another graph's capture or on restore-mode poison. */
typedef struct RtDeferredWsChunk {
    struct RtDeferredWsChunk *next;
    int count;
    int cap;
    CUdeviceptr ptrs[];
} RtDeferredWsChunk;

typedef struct {
    void *dl_handle;
    bool loaded;
    CUdevice dev;
    CUcontext ctx;
    CUstream stream;
    CUresult (*cuInit)(unsigned int);
    CUresult (*cuDeviceGet)(CUdevice *, int);
    CUresult (*cuDevicePrimaryCtxRetain)(CUcontext *, CUdevice);
    CUresult (*cuCtxSetCurrent)(CUcontext);
    CUresult (*cuDevicePrimaryCtxRelease)(CUdevice);
    CUresult (*cuMemAlloc_v2)(CUdeviceptr *, size_t);
    CUresult (*cuMemFree_v2)(CUdeviceptr);
    CUresult (*cuMemcpyHtoD_v2)(CUdeviceptr, const void *, size_t);
    CUresult (*cuMemcpyDtoH_v2)(void *, CUdeviceptr, size_t);
    CUresult (*cuModuleLoadDataEx)(CUmodule *, const void *, unsigned int, CUjit_option *, void **);
    CUresult (*cuModuleGetFunction)(CUfunction *, CUmodule, const char *);
    CUresult (*cuModuleUnload)(CUmodule);
    CUresult (*cuLaunchKernel)(CUfunction, unsigned int, unsigned int, unsigned int,
                               unsigned int, unsigned int, unsigned int,
                               unsigned int, CUstream, void **, void **);
    CUresult (*cuStreamCreate)(CUstream *, unsigned int);
    CUresult (*cuStreamSynchronize)(CUstream);
    CUresult (*cuStreamDestroy_v2)(CUstream);
    CUresult (*cuEventCreate)(CUevent *, unsigned int);
    CUresult (*cuEventRecord)(CUevent, CUstream);
    CUresult (*cuEventSynchronize)(CUevent);
    CUresult (*cuEventDestroy_v2)(CUevent);
    /* Optional driver symbols (loaded via dlsym, non-fatal if absent) */
    CUresult (*cuDeviceGetCount)(int *);
    CUresult (*cuDeviceGetName)(char *, int, CUdevice);
    CUresult (*cuDeviceGetAttribute)(int *, int, CUdevice);
    CUresult (*cuFuncGetAttribute)(int *, int, CUfunction);
    CUresult (*cuFuncSetAttribute)(CUfunction, int, int);
    int max_smem_per_block;
    int max_smem_per_block_optin;
    CUresult (*cuStreamWaitEvent)(CUstream, CUevent, unsigned int);
    CUresult (*cuEventElapsedTime)(float *, CUevent, CUevent);
    CUresult (*cuMemsetD8Async)(CUdeviceptr, unsigned char, size_t, CUstream);
    CUresult (*cuMemsetD16Async)(CUdeviceptr, unsigned short, size_t, CUstream);
    CUresult (*cuMemsetD32Async)(CUdeviceptr, unsigned int, size_t, CUstream);
    CUresult (*cuMemsetD16_v2)(CUdeviceptr, unsigned short, size_t);
    CUresult (*cuMemcpyDtoD_v2)(CUdeviceptr, CUdeviceptr, size_t);
    CUresult (*cuMemcpyHtoDAsync_v2)(CUdeviceptr, const void *, size_t, CUstream);
    CUresult (*cuMemcpyDtoHAsync_v2)(void *, CUdeviceptr, size_t, CUstream);
    CUresult (*cuMemcpyDtoDAsync_v2)(CUdeviceptr, CUdeviceptr, size_t, CUstream);
    /* Optional CUDA Graph driver symbols */
    CUresult (*cuStreamBeginCapture_v2)(CUstream, CUstreamCaptureMode);
    CUresult (*cuStreamEndCapture)(CUstream, CUgraph *);
    CUresult (*cuStreamIsCapturing)(CUstream, int *);
    CUresult (*cuStreamGetCaptureInfo_v2)(CUstream, int *, uint64_t *, void **, void *const **, size_t *);
    CUresult (*cuGraphInstantiateWithFlags)(CUgraphExec *, CUgraph, unsigned long long);
    CUresult (*cuGraphLaunch)(CUgraphExec, CUstream);
    CUresult (*cuGraphExecDestroy)(CUgraphExec);
    CUresult (*cuGraphDestroy)(CUgraph);
    /* Optional: relaxed-mode cuMemAlloc during capture, and VRAM accounting for INFO */
    CUresult (*cuThreadExchangeStreamCaptureMode)(CUstreamCaptureMode *);
    CUresult (*cuMemGetInfo_v2)(size_t *, size_t *);
    /* Optional: lets the in-process library restore a caller thread's own context after a call. */
    CUresult (*cuCtxGetCurrent)(CUcontext *);
    /* The binding rt_cuda_init found on its thread before binding ctx (caller_ctx_known: the driver could
     * report it); a failed init and the in-process library's create hand it back. */
    CUcontext caller_ctx;
    bool caller_ctx_known;
    /* Reusable per-session batch timing events */
    CUevent ev_start;
    CUevent ev_stop;
    bool has_batch_events;
    /* Reusable capture-aware auxiliary stream for intra-graph fork/join concurrency */
    CUstream aux_stream;
    CUevent aux_ev_fork;
    CUevent aux_ev_join;
    CUstream aux_saved_stream;
    bool aux_forked;
    bool is_capturing;
    bool capture_stuck;
    bool async_dma_pending;
    CUstream async_dma_stream;
    CUstream cap_origin_stream;
    int cap_origin_sid;
    uint64_t cap_origin_id;
    CUevent cap_rejoin_ev;
    bool is_mock;
    int capturing_gid;  /* slot index in [1, RT_MAX_CGRAPHS-1] while capturing */
    int cgraph_serial;  /* monotonic serial counter for non-reusable graph IDs */
    /* Graph-private capture workspaces deferred while another graph capture is active (O(1) splice queue). */
    RtDeferredWsChunk *deferred_private_ws_head;
    RtDeferredWsChunk *deferred_private_ws_tail;
    /* Pre-reserved 1-element chunk for allocation-free quarantine on capture-mode restore failure. */
    RtDeferredWsChunk *restore_quarantine_slot;
    /* Built-in PTX 7.0 half-precision (bf16/f16) cast & strided-copy kernels */
    CUmodule half_mod;
    CUfunction fn_f32_to_bf16;
    CUfunction fn_bf16_to_f32;
    CUfunction fn_f32_to_f16;
    CUfunction fn_f16_to_f32;
    CUfunction fn_f64_to_bf16;
    CUfunction fn_bf16_to_f64;
    CUfunction fn_f64_to_f16;
    CUfunction fn_f16_to_f64;
    CUfunction fn_bf16_to_f16;
    CUfunction fn_f16_to_bf16;
    CUfunction fn_copy_u16;
    CUfunction fn_copy_strided_u16;
    CUfunction fn_fill_rand_f32;
    CUfunction fn_fill_rand_bf16;
    CUfunction fn_fill_rand_u32;
    /* Built-in PTX 7.0 vectorized 64-bit f32 elementwise, broadcast & mask kernels (S15) */
    CUmodule vec_mod;
    CUfunction fn_vec_add_f32;
    CUfunction fn_vec_sub_f32;
    CUfunction fn_vec_mul_f32;
    CUfunction fn_vec_div_f32;
    CUfunction fn_vec_max_f32; /* CR3-W2 */
    CUfunction fn_vec_bcast_f32;
    CUfunction fn_vec_exp_f32;
    CUfunction fn_vec_silu_f32;
    CUfunction fn_vec_rsqrt_f32;
    CUfunction fn_vec_tril_mask_f32;
    CUfunction fn_vec_copy_row_strided_f32;
    CUfunction fn_vec_copy_row_strided_u32_f32;
    CUfunction fn_vec_reduce_row_f32;
    CUfunction fn_vec_softmax_row_f32;
    /* Built-in PTX 7.0 fused RecSys + Optimizer kernels */
    CUmodule recsys_mod;
    CUfunction fn_tbe_fwd;
    CUfunction fn_tbe_fwd_d64;
    CUfunction fn_tbe_ht_clear;
    CUfunction fn_tbe_dedup_insert;
    CUfunction fn_tbe_dedup_lookup;
    CUfunction fn_tbe_zero_grads;
    CUfunction fn_tbe_zero_grads_d64;
    CUfunction fn_tbe_bwd_accum;
    /* ALIEN_ML_DETERMINISTIC TBE backward (fixed CSR-order row sums, S16). */
    CUfunction fn_tbe_dedup_insert_det;
    CUfunction fn_tbe_dedup_link_det;
    CUfunction fn_tbe_bwd_accum_det;
    CUfunction fn_tbe_adagrad_apply;
    CUfunction fn_tbe_adagrad_d64;
    CUfunction fn_interact_fwd;
    CUfunction fn_interact_bwd;
    CUfunction fn_bias_relu_fwd;
    CUfunction fn_relu_bias_bwd;
    CUfunction fn_bce_fwd_bwd;
    CUfunction fn_hinge_fwd_bwd;
    CUfunction fn_adam_advance;
    CUfunction fn_adam_step;
    CUfunction fn_copy_2d_to_3d;
    CUfunction fn_copy_3d_to_2d;
    CUfunction fn_copy_2d_slice;
    CUfunction fn_fill_u64;
    /* Built-in PTX 7.0 GPU plan op kernels (rt_cuda_plan_ops.h), lazy-loaded */
    CUmodule plan_ops_mod;
    CUfunction fn_plan_emb_bag;
    CUfunction fn_plan_emb_bag_bwd;
    CUfunction fn_plan_rwad_state;
    CUfunction fn_plan_rwad_param;
    CUfunction fn_plan_j2p;
    CUfunction fn_plan_p2j;
    CUfunction fn_plan_bucketize;
    CUfunction fn_plan_argsort;
    CUfunction fn_plan_unique_cons;
    CUfunction fn_plan_emb_bag_multi;
    CUfunction fn_plan_emb_bag_bwd_multi, fn_plan_emb_bag_bwd_atom, fn_plan_rwad_multi;
    /* CR2-W3 begin: built-in PTX 7.0 GPU plan RecSys kernels (RT_CUDA_PLAN_RECSYS_PTX), lazy-loaded */
    CUmodule plan_recsys_mod;
    CUmodule fp8_mod;
    CUfunction fn_fp8_qgemm, fn_fp8_lt_pack;
    CUfunction fn_pr_tbe_fwd;
    CUfunction fn_pr_tbe_insert;
    CUfunction fn_pr_tbe_assign;
    CUfunction fn_pr_tbe_accum;
    CUfunction fn_pr_tbe_adagrad;
    CUfunction fn_pr_tbe_qfwd;
    CUfunction fn_pr_interact_fwd;
    CUfunction fn_pr_interact_bwd;
    CUfunction fn_pr_interact_fwd_smem;
    CUfunction fn_pr_interact_bwd_smem;
    CUfunction fn_pr_gemm_epi;
    CUfunction fn_pr_p2j;
    CUfunction fn_pr_hstu_fwd;
    CUfunction fn_pr_hstu_dq;
    CUfunction fn_pr_hstu_dkv;
    CUfunction fn_pr_topk;
    CUfunction fn_pr_bcopy;
    int8_t bcopy_probe_state; /* 0 = unprobed, 1 = verified OK, -1 = unsupported */
    /* Built-in PTX 7.0 fused Transformer kernel pack (rt_cuda_xform_ops.h) */
    CUmodule xform_mod;
    CUfunction xform_fn[RT_XFORM_MAX_FNS];
    CUfunction xform_hot_fn[9];
    int xform_sm_count;
    /* Modular Hopper sm_90a residual RMSNorm module (rt_cuda_hopper_soc.h), lazy-loaded on sm_90 only. */
    CUmodule hsoc_rms_mod;
    CUfunction hsoc_rms_d8192;
    CUfunction hsoc_rms_gen;
    int8_t hsoc_rms_state; /* 0 = unchecked, 1 = ready, -1 = ineligible or disabled */
    uint64_t hsoc_rms_launches;
    uint64_t hsoc_gg_launches;
    uint64_t hsoc_fa3_bf16_launches;
    uint64_t hsoc_fa3_fp8_launches;
    uint64_t legacy_gg_tma_launches;
    uint64_t legacy_gg_fb_launches;
    uint64_t legacy_fa3_bf16_launches;
    uint64_t legacy_fa3_fp8_launches;
    /* SET_DETERMINISTIC embedding backward module (RT_CUDA_XFORM_DET_PTX), loaded on first deterministic use. */
    CUmodule xform_det_mod;
    CUfunction xform_det_fn;
    uint64_t xform_det_launches; /* deterministic XFORM_EMBED_BWD launches (INFO xform_det_embed_launches) */
    /* Built-in PTX FlashAttention kernels indexed by dtype, then head dimension. */
    struct {
        CUmodule mod, bwd_v2_mod;
        CUfunction fwd[2][3], decode[2][3], delta[2], dq[2][3], dkv[2][3];
        CUfunction bwd_v2_fn[2]; /* [0]=BHSD, [1]=BSHD D=128 BN=128/BM=64 staggered */
        uint64_t bwd_v2_launches;
        /* SET_DETERMINISTIC training backward module (RT_CUDA_FLASH_DET_PTX), loaded on first deterministic use. */
        CUmodule det_mod;
        CUfunction det_fn[RT_FLASH_DET_MAX_FNS];
        uint64_t det_launches; /* deterministic training backward launches (INFO flash_det_bwd_launches) */
    } flash;
    /* Split-K GQA decode module (additive, rt_cuda_flash_attn.h). */
    struct {
        CUmodule mod, gqa8_mod;
        CUfunction p1[2][3], p2[2][3]; /* [dim:d64/d128][g:g1/g2/g4] */
        CUfunction gqa8_p1, gqa8_p2;   /* TC m16n8k16 GQA-8 D=128 BF16 */
        CUfunction gqa16_p1;           /* TC m16n8k16 GQA-16 D=128 BF16 */
        uint64_t gqa16_launches;       /* counter of GQA-16 TC Split-K launches for INFO telemetry */
        int sm_count;                  /* cached CU_DEVICE_ATTRIBUTE_MULTIPROCESSOR_COUNT */
        CUdeviceptr scratch_O, scratch_M, scratch_S;
        size_t scratch_O_bytes, scratch_meta_bytes;
        bool used_in_cgraph;
        int8_t force_gqa8_tc; /* 0 = unqueried; else 1 | 2 (ALIEN_ML_FORCE_GQA8_TC=1) | 4 (ALIEN_ML_FA_GQA_DECODE=1 single-pass) */
    } splitk;
    /* Built-in PTX 7.0 Mixed-Precision (bf16/f16) RecSys v2 kernels */
    CUmodule recsys_v2_mod;
    CUfunction fn_v2_tbe_fwd_bf16_vec;
    CUfunction fn_v2_tbe_fwd_bf16_scalar;
    CUfunction fn_v2_tbe_fwd_f16_vec;
    CUfunction fn_v2_tbe_fwd_f16_scalar;
    CUfunction fn_v2_tbe_ht_clear;
    CUfunction fn_v2_tbe_dedup_insert;
    CUfunction fn_v2_tbe_dedup_lookup;
    CUfunction fn_v2_tbe_zero_grads;
    CUfunction fn_v2_tbe_zero_grads_v4;
    CUfunction fn_v2_tbe_bwd_accum_bf16;
    CUfunction fn_v2_tbe_adagrad_bf16;
    CUfunction fn_v2_tbe_adagrad_bf16_vec;
    CUfunction fn_v2_tbe_bwd_accum_f16;
    CUfunction fn_v2_tbe_adagrad_f16;
    CUfunction fn_v2_interact_fwd_bf16;
    CUfunction fn_v2_interact_bwd_bf16;
    CUfunction fn_v2_interact_bwd_bf16_smem;
    CUfunction fn_v2_bias_relu_fwd_bf16;
    CUfunction fn_v2_relu_bias_bwd_bf16;
    CUfunction fn_v2_bce_fwd_bwd_bf16;
    CUfunction fn_v2_adam_step_bf16;
    CUfunction fn_v2_copy_2d_to_3d_bf16;
    CUfunction fn_v2_copy_3d_to_2d_bf16;
    CUfunction fn_v2_copy_2d_slice_bf16;
    CUfunction fn_v2_copy_2d_slice_scaled_bf16;
    CUfunction fn_v2_unpack_sharded_bf16;
    /* Built-in PTX 7.0 multi-tensor optimizer engine (rt_cuda_optim.h) */
    CUmodule optim_mod;
    void *optim_ctx;
    void (*optim_ctx_free)(void *);
    /* Hopper sm_90a WGMMA+TMA engine (RtSm90WgmmaState*, rt_cuda_sm90a_wgmma.h) */
    void *sm90a_wgmma;
    void (*sm90a_wgmma_free)(void *, void *);
    bool sm90a_tried;
    CUmodule quant_mod;
    CUfunction quant_fn[8];
    /* PagedAttention decode + paged KV write state (RtPagedAttnState*, rt_cuda_paged_attn.h) */
    void *paged_attn;
    /* Quantized INT8/FP8 PagedAttention state (rt_cuda_kv_quant.h). */
    void *kv_quant;
    void (*kvq_lora_prior_teardown)(void *st);
    /* LoRA/QLoRA modules and stream-ordered eager scratch (rt_cuda_lora.h). */
    CUmodule lora_mod[2];
    CUfunction lora_fn[9];
    CUdeviceptr lora_scratch;
    size_t lora_scratch_bytes;
    CUevent lora_scratch_done;
    CUstream lora_scratch_stream;
    /* On-GPU sampling engine (rt_cuda_sampling.h): opaque ctx + teardown hook */
    void *sampling;
    void (*sampling_teardown)(void *st);
    CUmodule w4t_mod;
    CUfunction fn_w4t_pack, fn_w4t_gemv[3]; /* f16 fast, bf16 fast, general */
    /* W4T v2 layout (W4T_PACK_V2 / W4T_GEMV_V2; reads weight bytes once for all M rows). */
    CUmodule w4t_v2_mod;
    CUfunction fn_w4t_v2_pack, fn_w4t_v2_gemv[3];
    /* Per-RtState fallback RMSNorm & distributed BF16 cast modules (unloaded at ctx teardown). */
    CUmodule dma_rmsnorm_mod;
    CUfunction dma_rmsnorm_fn;
    bool dma_rmsnorm_failed;
    CUmodule dist_bf16_cast_mod;
    CUfunction dist_fn_f32_to_bf16;
    CUfunction dist_fn_bf16_to_f32;
    /* Native W8A8 SmoothQuant INT8 Tensor Core state (rt_cuda_w8a8.h): opaque ctx + teardown hook */
    void *w8a8;
    void (*w8a8_teardown)(void *st);
    /* Generic INT8 W8A16 / W8A8 quantized matmul state (rt_quant_matmul.h): opaque ctx + teardown hook */
    void *qm_state;
    void (*qm_teardown)(void *st);
    /* Production cuBLASLt FP8 GEMM engine (rt_cublaslt_fp8.h / rt_ffi_fp8_lt.h) */
    void *fp8_lt_state;
    void (*fp8_lt_teardown)(void *st);
    void (*fp8_lt_on_stream_free)(void *st, CUstream stream);
    /* Hardware 2:4 structured sparse tensor core engine (rt_cuda_sparse24.h) */
    void *sparse24;
    void (*sparse24_teardown)(void *st);
    /* Universal quantizer & calibrated pruning suite (rt_cuda_quant_suite.h) */
    void *qs_state;
    void (*qs_teardown)(void *st);
    /* RecSys quantized overarch fusion & fail-closed kernels (rt_cuda_recsys_quant.h) */
    void *rq_state;
    void (*rq_teardown)(void *st);
    /* Qwen3 QK-Norm & MoE serving kernels (rt_cuda_qwen3_moe.h) */
    CUmodule q3_mod;
    CUfunction q3_fn[18];
    /* Per-session fused argmax module (rt_cuda_llama3_argmax.h) */
    CUmodule l3am_mod;
    CUfunction l3am_shard, l3am_merge;
    bool l3am_tried;
    bool q3_wide_ok;  /* this session's chunk kernels accepted RT_Q3_WIDE_SMEM of dynamic shared memory */
    int q3_wide_mode; /* Q3_MOE_WIDE of this session: 0 = auto (default), 1 = on, 2 = off */
    /* BF16 Active-Expert MoE kernels (Q3_MOE_BF16_GATE_UP_SILU / Q3_MOE_BF16_DOWN_ACC) */
    CUmodule q3_bf16_mod;
    CUfunction q3_bf16_fn[2];
    /* Jagged FlashAttention-2 / HSTU state (RtJagState*, rt_cuda_jagged_attn.h) */
    void *jagged;
    void (*jagged_teardown)(void *st);
    /* Native AWQ & GPTQ W4A16 kernels (rt_cuda_awq_gptq.h) */
    CUmodule awq_mod;
    CUfunction awq_fn[16];
    CUdeviceptr awq_qw_buf, awq_qz_buf, awq_sc_buf, awq_xperm_buf;
    size_t awq_qw_alloc, awq_qz_alloc, awq_sc_alloc, awq_xperm_alloc;
    int awq_pbuf;
    /* Native NVFP4 (E2M1 + FP8-E4M3) kernels (rt_cuda_nvfp4.h) */
    CUmodule nvfp4_mod;
    CUfunction nvfp4_fn[64];
    CUstream nvfp4_aux_stream;
    CUevent nvfp4_deq_done[2];
    CUevent nvfp4_gemm_done[2];
    CUevent nvfp4_main_ready[2];
    bool nvfp4_deq_rec[2];
    bool nvfp4_gemm_rec[2];
    /* GPU constrained structured decoding (rt_cuda_grammar.h) */
    CUmodule grammar_mod;
    CUfunction grammar_fn[4];
    /* GPU RAG & Vector-Search ANN kernels (rt_cuda_ann.h) */
    CUmodule ann_mod;
    CUfunction ann_fn[20];
    /* Vision Foundation ViT kernels (rt_cuda_vision_vit.h) */
    CUmodule vitf_mod;
    CUfunction vitf_fn[32];
    /* Wave 7 HSTU Prefix & Multimodal RecSys kernels (rt_cuda_hstu_prefix.h) */
    CUmodule hstup_mod;
    CUfunction hstup_fn[32];
    /* Gated DeltaNet & Qwen3-Next hybrid serving kernels (rt_cuda_deltanet.h) */
    CUmodule dn_mod;
    CUfunction dn_fn[32];
    /* Mamba-2 SSD serving kernels (rt_cuda_mamba2.h) */
    CUmodule m2_mod;
    CUfunction m2_fn[16];
    /* Qwen3-VL multimodal Vision + MRoPE + DeepStack kernels (rt_cuda_vlm.h) */
    CUmodule vlm_mod;
    CUfunction vlm_fn[16];
    CUmodule vlm_flash_d80_mod;
    CUfunction vlm_flash_d80_fn;
    CUfunction vlm_flash_d80_bm128_fn;
    /* FLUX.1 MMDiT / VAE kernels + cuBLASLt plans (rt_cuda_flux.h) */
    void *flux;
    void (*flux_teardown)(void *st);
    /* Wan2.2 video DiT / causal 3D VAE kernels + cuBLASLt plans (rt_cuda_video_dit.h) */
    void *vdit;
    void (*vdit_teardown)(void *st);
    /* Wave 7 R2: per-session two-shot all-reduce block cap (0 = default 32; replaces process-global g_ts_cap). */
    unsigned ts_cap;
    /* Direct 1-D conv kernels (rt_cuda_conv1d_direct.h) */
    CUmodule c1d_mod;
    CUfunction c1d_fn[16];
    int c1d_max_smem;
    int c1d_sms;
    int c1d_force_tile;
    /* Fused MoE PTX and grouped expert state (rt_cuda_moe.h). */
    void *moe;
    /* 4-GPU LLM pretraining support verbs (rt_cuda_pretrain.h) */
    void *pretrain;
    void (*pretrain_teardown)(void *st);
    /* Fused DCNv2 / DIN / multi-task ranking kernels (rt_cuda_dcn_prod.h) */
    void *dcn_prod;
    void (*dcn_prod_teardown)(void *st);
    /* Batched dot-interaction BMM kernels (rt_cuda_interact_bmm.h) */
    void *interact_bmm;
    void (*interact_bmm_teardown)(void *st);
    /* Fused RL post-training (DPO/GRPO) & batched W4 decode kernels (rt_cuda_rl.h) */
    void *rl_ctx;
    void (*rl_teardown)(void *st);
    /* Serving PTX modules have the same lifetime as the session's CUDA graphs. */
    CUmodule l3_mod, sv_mod;
    CUfunction l3_fn[16], sv_fn[19];
    bool sv_force_l3;
    bool sv_gemv_off, sv_tc_off, sv_tc_all, sv_tc_ok;
    void (*serve_prior_teardown)(void *st);
    /* Fused ViT-B/16 kernel pack (rt_cuda_vit_fused.h), unloaded by a chained late teardown. */
    CUmodule vit_mod;
    CUfunction vit_fn[RT_VIT_MAX_FNS];
    void (*vit_prior_teardown)(void *st);
    void *vit_gemm; /* VIT_GEMM tuned cuBLASLt descriptor cache (rt_cuda_vit_fused.h) */
    /* CR5-W1: block-tiled column reduction kernels (rt_cuda_colred.h RT_COLRED_FN_*). */
    CUmodule colred_mod;
    CUfunction fn_colred[5]; /* RT_COLRED_NFN */
    /* Skinny-M GEMM, two-pass argmax and FP32 prefill plans (rt_cuda_skinny_gemm.h) + teardown link. */
    void *skinny;
    void (*skinny_prior_teardown)(void *st);
} CudaApi;

typedef struct {
    size_t alloc_bytes;
    CUdeviceptr dev_ptr;
    uint64_t free_epoch;
} CudaPoolEntry;

/* CR11-W5: every device block rt_cuda_alloc_dev hands out while a plan's own CUDA Graph capture is
 * open, so zero-copy pointer patching can prove a captured output buffer had exactly one owner. */
typedef struct {
    CUdeviceptr *ptrs;
    size_t *bytes;
    int n, cap;
    bool active, overflow;
} RtCgAllocLog;

#define RT_MAX_CGRAPHS 258

typedef struct {
    uint64_t first, last;
} RtGraphUses;

#define RT_CG_MAX_CAP_STREAMS 20 /* RT_MAX_STREAMS (16) + 4 (default/comm/aux/extra) */
typedef struct {
    CUstream stream;
    CudaPoolEntry ws;
} RtCgStreamWs;

typedef struct {
    RtCgStreamWs entries[RT_CG_MAX_CAP_STREAMS];
    int count;
} RtCgStreamWsTable;

typedef struct {
    bool in_use;
    bool failed_capture;
    bool engine_owned;
    uint64_t last_run;
    CUstream sampling_stream; /* Captured sampling nodes use stream-local scratch. */
    int id; /* monotonic session-local graph id = serial * RT_MAX_CGRAPHS + slot */
    CUgraphExec exec;
    /* Scratch VRAM buffers owned by this graph while live, returned to cu_pool on CGRAPH_FREE */
    int n_pinned_pool;
    int cap_pinned_pool;
    CudaPoolEntry *pinned_pool;
    /* Graph-private capture workspaces (PA, KVQ, LoRA): never referenced by other graphs,
     * released directly via cuMemFree_v2 in O(count) or spliced onto deferred_private_ws in O(1). */
    RtDeferredWsChunk *private_ws;
    /* Device blocks handed out during this graph's capture: freeing one while the graph
     * lives parks it in pinned_pool rather than cu_pool, so replays never alias it. */
    int n_owned;
    int cap_owned;
    CUdeviceptr *owned;
    /* Slot generations referenced by captured FlashAttention nodes. */
    uint64_t *flash_handles;
    size_t n_flash_handles, flash_handle_capacity, flash_sorted_n;
    /* Snapshot of live external handles at CGRAPH_END (for #168 stale-handle guard). */
    uint64_t *ref_handles;
    int n_ref_handles;
    int ref_active_handles;
    uint64_t ref_allocations;
    uint64_t cap_seq; /* capture order: later graphs may reference blocks owned by earlier ones */
    /* Non-overlapping engine workspaces pinned for the lifetime of this graph.
     * PA, KVQ, and LoRA are keyed by (graph, capture_stream) so parallel STREAM_CAP_SET
     * branches inside the same graph never alias scratch. */
    RtCgStreamWsTable kv_quant_ws, paged_attn_ws, lora_ws;
    /* Captured lazy embedding history pushes for fail-closed overflow checks on replay. */
    uint64_t emb_hist_handle, emb_tstate_handle;
    int emb_hist_cap, emb_hist_pushes;
    /* Captured FP32 static-weight K-major dependency (revoked by XFORM_STATIC_WEIGHTS 0). */
    bool uses_static_kmajor;
    uint64_t static_kmajor_epoch;
    /* Captured SHM DMA cap process-group generations (per-RtState; never collides across contexts). */
    uint32_t dma_pg_mask;
    uint64_t dma_gen[16];
    uint64_t optim_state_h[4];
    uint32_t optim_adv[4];
    uint32_t optim_req[4];
    uint8_t optim_skip[4];
    uint8_t optim_norm[4];
    uint8_t n_optim_adv;
} RtCudaGraph;

#define RT_MAX_EMB_HIST 16
typedef struct {
    bool in_use;
    uint64_t hist_handle;
    uint64_t tstate_handle;
    int max_hist;
    int rel_steps;
} RtEmbHistSlot;

typedef struct {
    void *dl_handle;
    bool loaded;
    cublasHandle_t handle;
    cublasStatus_t (*cublasCreate_v2)(cublasHandle_t *);
    cublasStatus_t (*cublasDestroy_v2)(cublasHandle_t);
    cublasStatus_t (*cublasSetStream_v2)(cublasHandle_t, CUstream);
    cublasStatus_t (*cublasSetMathMode)(cublasHandle_t, cublasMath_t);
    cublasStatus_t (*cublasSgemm_v2)(cublasHandle_t, cublasOperation_t, cublasOperation_t,
                                      int, int, int,
                                      const float *,
                                      const float *, int,
                                      const float *, int,
                                      const float *,
                                      float *, int);
    cublasStatus_t (*cublasDgemm_v2)(cublasHandle_t, cublasOperation_t, cublasOperation_t,
                                      int, int, int,
                                      const double *,
                                      const double *, int,
                                      const double *, int,
                                      const double *,
                                      double *, int);
    cublasStatus_t (*cublasSgemmStridedBatched)(cublasHandle_t, cublasOperation_t, cublasOperation_t,
                                                int, int, int,
                                                const float *,
                                                const float *, int, long long int,
                                                const float *, int, long long int,
                                                const float *,
                                                float *, int, long long int,
                                                int);
    cublasStatus_t (*cublasDgemmStridedBatched)(cublasHandle_t, cublasOperation_t, cublasOperation_t,
                                                int, int, int,
                                                const double *,
                                                const double *, int, long long int,
                                                const double *, int, long long int,
                                                const double *,
                                                double *, int, long long int,
                                                int);
    cublasStatus_t (*cublasGemmEx)(cublasHandle_t, cublasOperation_t, cublasOperation_t,
                                   int, int, int,
                                   const void *,
                                   const void *, cudaDataType_t, int,
                                   const void *, cudaDataType_t, int,
                                   const void *,
                                   void *, cudaDataType_t, int,
                                   cublasComputeType_t, cublasGemmAlgo_t);
    cublasStatus_t (*cublasGemmStridedBatchedEx)(cublasHandle_t, cublasOperation_t, cublasOperation_t,
                                                 int, int, int,
                                                 const void *,
                                                 const void *, cudaDataType_t, int, long long int,
                                                 const void *, cudaDataType_t, int, long long int,
                                                 const void *,
                                                 void *, cudaDataType_t, int, long long int,
                                                 int,
                                                 cublasComputeType_t, cublasGemmAlgo_t);
    /* Optional (cuBLAS >= 11): persistent device workspace so cuBLAS never allocates inside
     * CUDA Graph capture. cublasSetStream resets it, so it is re-attached after every switch. */
    cublasStatus_t (*cublasSetWorkspace_v2)(cublasHandle_t, void *, size_t);
    /* One workspace per stream the handle has been bound to (work on different streams may run
     * concurrently, so they must not share scratch). Allocated outside capture only. */
    struct { CUstream stream; CUdeviceptr ptr; } ws[RT_CUBLAS_MAX_WORKSPACES];
    int n_ws;
} CublasApi;

typedef struct {
    int64_t num_blocks;
    int64_t n_kv_heads;
    int64_t block_size;
    int64_t head_dim;
} KvPoolMeta;

/* Lifetime record of a slot buffer exported zero-copy as DLPack (alien_ml_rt.c). */
struct RtDlPin;

typedef struct {
    bool in_use;
    int next_free;    /* recycled slot link, valid only when !in_use */
    uint64_t gen;
    int epoch;
    RtDtype dtype;
    int64_t numel;
    size_t nbytes;
    size_t alloc_bytes;
    bool is_cuda;
    bool is_kv_pool;
    bool is_vocab;
    bool arena_owned;
    bool is_mmap;
    bool mmap_writable;
    bool is_readonly;      /* explicit read-only flag independent of is_external (DLPack imports stay writable) */
    bool is_view;          /* non-owning POP_VIEW alias: excluded from active_bytes accounting */
    bool is_optim_state;   /* OPTIM_STATE_NEW slot: generic mutators/uploads must reject writes */
    KvPoolMeta kv_meta;
    void *host_ptr;
    CUdeviceptr dev_ptr;
    bool is_metal;         /* host_ptr is the CPU view of a shared MTLBuffer (rt_metal_dispatch.h) */
    uint64_t metal_handle;
    bool is_external;      /* caller-owned device/host buffer (rt_dlpack.h): never freed to pools */
    void (*ext_free_fn)(void *);
    void *ext_free_ctx;
    /* Non-NULL once the buffer was exported as DLPack: while its dlpack_exports count is non-zero,
     * rt_free_slot_idx detaches the buffer instead of recycling it. NULL whenever the slot is free. */
    struct RtDlPin *dl_pin;
    /* Compute epoch at which this CUDA slot was last referenced by a GPU op or recycled from cu_pool. */
    uint64_t last_use_epoch;
    /* Non-zero once a non-accum FlashAttention backward wrote delta into this slot (1=BHSD, 2=BSHD).
     * Records dtype, shape (B, Hq, Sq) and (O, dO) pointers so accum/bshd_accum rejects cross-layout/shape reuse. */
    uint8_t flash_delta_ready;
    RtDtype flash_delta_dtype;
    int flash_delta_b;
    int flash_delta_hq;
    int flash_delta_sq;
    uint64_t flash_delta_o_ptr;
    uint64_t flash_delta_do_ptr;
    uint64_t flash_delta_self_ptr; /* this slot's own dev_ptr when delta was written (a rebind invalidates it) */
    uint32_t dlp_ref_seen;         /* per-call O(1) REF_HANDLE dedup generation stamp (RtState.dlp_ref_gen) */
    uint32_t reuse_seen;           /* per-call O(1) REUSE_OUTS duplicate check stamp (RtState.reuse_gen) */
} RtSlot;

/* True iff generic mutators must reject writes into slot s (read-only mmap, explicit is_readonly, or optim state). */
static inline bool rt_slot_is_readonly(const RtSlot *s) {
    return s && ((s->is_mmap && !s->mmap_writable) || s->is_readonly || s->is_optim_state);
}

/* True iff two slots refer to the same slot or overlapping non-empty byte ranges on the same backend. */
static inline bool rt_slots_overlap(const RtSlot *a, const RtSlot *b) {
    if (!a || !b) return false;
    if (a == b) return true;
    if (a->is_cuda != b->is_cuda || a->nbytes == 0 || b->nbytes == 0) return false;
    uintptr_t pa = a->is_cuda ? (uintptr_t)a->dev_ptr : (uintptr_t)a->host_ptr;
    uintptr_t pb = b->is_cuda ? (uintptr_t)b->dev_ptr : (uintptr_t)b->host_ptr;
    return pa && pb && pa < pb + b->nbytes && pb < pa + a->nbytes;
}

typedef struct {
    bool in_use;
    uint64_t id;
    char name[64];
    char path[PATH_MAX];
    size_t nbytes;
} RtBlob;

typedef struct {
    int ro_idx;
    int mut_idx;
} RtAlias;

typedef struct {
    bool in_use;
    int id;
    bool is_ptx;
    char name[128];
    char code_sha[65];
    uint32_t bx, by, bz;
    uint32_t smem_bytes;
    int naliases;
    RtAlias aliases[RT_MAX_ALIASES];
    void *dl_handle;
    AlienKernelFn cpu_fn;
    AlienKernelGridFn cpu_grid_fn;
    CUmodule cu_mod;
    CUfunction cu_fn;
    uint32_t static_smem_bytes;
    bool static_smem_known;
    uint32_t configured_max_dyn_smem;
    /* CR5-W1: nonzero when this PTX kernel is a generated axis-sum kernel that
     * rt_kernel_launch reroutes to the block-tiled column reduction (rt_cuda_colred.h). */
    uint8_t colred;
    /* Launch ABI arity, or -1 when unknown: the C11 kernel's exported
     * alien_kernel_nparams (one AlienArg per parameter), or the number of
     * .param entries of the PTX .entry (two per slice, plus the checked-mode
     * error flag). Launches with a different count are refused, since the
     * kernel (or the driver) would otherwise read arguments that were never
     * supplied. */
    int cpu_nargs;
    int ptx_nparams;
    uint16_t ht_pos_plus1; /* 0 = absent from kernel_ht; pos + 1 = exact bucket for O(1) removal */
} RtKernel;

typedef struct RtCompiledPlan RtCompiledPlan;

#define RT_PLAN_MMAP_MAX_IO_WORDS 64 /* one bit per input up to RT_PLAN_MAX_IO */
#define RT_PLAN_MMAP_EXT_INLINE 8

typedef struct {
    int plan_id;
    int n_ext_handles; /* -1 => >RT_PLAN_MMAP_EXT_INLINE external handles (fallback scan) */
    bool has_non_tbe_in;
    uint64_t ext_handles[RT_PLAN_MMAP_EXT_INLINE];
    uint64_t non_tbe_in_mask[RT_PLAN_MMAP_MAX_IO_WORDS];
} RtPlanMmapCache;

typedef struct {
    void (*fn)(void *);
    void *ctx;
} RtExtDefer;

typedef struct {
    bool is_cuda;
    bool is_metal;              /* --device metal session (rt_metal_dispatch.h) */
    struct RtMetalCtx *metal;
#ifdef ALIEN_ML_WITH_VULKAN
    struct RtVulkanCtx *vulkan; /* synchronous scratch backend; slots stay host-owned */
    bool vulkan_auto;           /* generic operations retain their CPU fallback */
#endif
    bool poisoned;
    /* ALIEN_ML_DETERMINISTIC=1 or SET_DETERMINISTIC 1: fixed-order (atomic-free) TBE backward and
     * bias-grad reductions, so identical CUDA Graph replays are bitwise identical. */
    bool deterministic;
    bool tf32;                  /* ALIEN_ML_TF32=1 or SET_TF32 1 */
    int plan_cgraph_mode;       /* 0 = env default, 1 = SET_PLAN_CGRAPH 1, -1 = SET_PLAN_CGRAPH 0 */
    /* CR2-W3: set while handle_plan_run's pre-capture warm-up pass runs. Ops that mutate
     * caller-visible state (in-place TBE backward) then only reserve their buffers, so the
     * capture run applies each update exactly once (in the first graph launch). */
    bool plan_warmup_dry;
    /* CR2-W3: set while handle_plan_run's own auto-capture is open (cu.is_capturing without it
     * means a caller's CGRAPH_BEGIN capture). */
    bool plan_own_capture;
    int epoch_depth;
    int active_handles;
    int active_mmap_handles;
    int free_slot_head;  /* 0 when the recycled slot list is empty */
    int last_new_slot;   /* slot 0 is reserved and the table starts zeroed */
    int active_blobs;
    size_t active_bytes;
    size_t peak_bytes;
    uint64_t qd_fast_hits;
    uint64_t next_blob_id;
    uint64_t handle_seed;
    int next_kernel_id;
    char session_dir[PATH_MAX];
    char sock_path[PATH_MAX];
    char cache_dir[PATH_MAX];
    int dir_fd;
    int lock_fd;
    CudaApi cu;
    CublasApi cublas;
    struct RtCublasLt *cublaslt;
    int device_id;
    int device_count;
    char device_name[128];
    char sm_arch[16];
    CudaPoolEntry cu_pool[RT_MAX_POOL];
    int cu_pool_len;
    size_t cu_pool_bytes;
    /* CR11-W5: cap on idle cu_pool bytes (0 = unbounded; ALIEN_ML_CU_POOL_MAX_MB, CU_POOL_CAP or
     * rt_ctx_set_pool_cap_mb) and reclaim telemetry: trims run, bytes and blocks they freed, and
     * out-of-memory flushes of the whole pool before an allocation retry. */
    size_t cu_pool_cap_bytes;
    uint64_t cu_pool_trims;
    uint64_t cu_pool_trimmed_bytes;
    uint64_t cu_pool_evictions;
    uint64_t cu_pool_oom_flushes;
    /* Frees left before cap enforcement retries after a failed stream join (a busy comm stream). */
    int cu_pool_cap_backoff;
    /* Joins every stream and pending replay before pooled blocks go back to the driver (set by
     * rt_cuda_init to rt_cu_pool_join; NULL leaves rt_cuda_retry_oom without a flush). */
    bool (*cu_pool_join_fn)(void *st);
    RtCgAllocLog cg_alloc_log;
    /* CR11-W5: session totals of zero-copy CUDA Graph pointer patching (rt_cuda_cg_patch.h). */
    uint64_t cg_patch_hits;
    uint64_t cg_patch_fallbacks;
    uint64_t cg_d2d_bytes_saved;
    uint64_t cg_patch_node_sets;
    uint64_t cg_patch_plans;
    uint64_t cg_patch_rejects;
    /* External-input guard: a block allocated before CGRAPH_BEGIN and FREEd mid-capture is
     * parked here (not in cu_pool, where a later capture-time allocation could alias memory
     * the captured work reads on every replay) and drained right after the capture ends. */
    CudaPoolEntry deferred_frees[RT_MAX_DEFERRED_FREES];
    int n_deferred_frees;
    void *host_pool[RT_HOST_POOL_BUCKETS][RT_HOST_BUCKET_CAP];
    unsigned int host_bucket_len[RT_HOST_POOL_BUCKETS];
    int host_pool_len;
    size_t host_pool_bytes;
    uint64_t cuda_allocs;
    uint64_t cuda_reuses;
    uint64_t cuda_launches;
    uint64_t cuda_syncs;
    uint64_t cublas_calls;
    uint64_t lt_tune_scratch_allocs;
    uint8_t lt_no_stall_cache_state;      /* 0 = uncached, 1 = off, 2 = on */
    unsigned int lt_tune_min_hits_cached; /* 0 = uncached, >= 1 = cached ALIEN_ML_LT_TUNE_MIN_HITS */
    double last_batch_ms;
    RtPool pool;
    RtSlot slots[RT_MAX_SLOTS];
    RtBlob blobs[RT_MAX_BLOBS];
    RtKernel kernels[RT_MAX_KERNELS];
    int16_t kernel_ht[RT_KERNEL_HASH_SIZE]; /* O(1) dedup table: 0=empty, -1=tombstone, 1..4095=slot */
    int kernel_ht_used;                     /* live + tombstone entries in kernel_ht */
    uint16_t kernel_free_stack[RT_MAX_KERNELS]; /* O(1) LIFO recycled slot IDs in [1, RT_MAX_KERNELS) */
    int kernel_free_top;                    /* number of recycled IDs on kernel_free_stack */
    int kernel_bump;                        /* high-water bump allocator in [0, RT_MAX_KERNELS - 1] */
    int kernel_count;                       /* exact number of live kernels in [0, RT_MAX_KERNELS - 1] */
    RtCudaGraph cgraphs[RT_MAX_CGRAPHS];
    int live_cgraph_count;
    int live_plan_cgraph_count;
    RtCompiledPlan *plans[RT_MAX_PLANS];
    RtPlanMmapCache plan_mmap[RT_MAX_PLANS];
    void *streams_state;
    struct HtState *hybrid_tbe_state;
    struct RtCudaProfile *profile;
    bool prof_enabled;
    void *mxfp4_state; /* RtMxfp4State* (rt_cuda_mxfp4.h): native MXFP4 + sink-attn + MoE module */
    void *fp4_lt_state; /* RtFp4LtState* (rt_cublaslt_fp4.h): Blackwell hardware FP4 cuBLASLt + GEMV */
    void (*fp4_lt_teardown)(void *);
    void *flash_b128_state; /* RtFlashB128State* (rt_cuda_flash_b128.h): Br=128 BF16 + FP8 FlashAttn */
    void (*flash_b128_teardown)(void *);
    uint64_t cgraph_clock;
    struct RtLlama3Model *llama3_aux; /* W7: parked second engine (LLAMA3_AUX_SWAP), e.g. the lender of a share twin */
    /* Per-context Elastic Giant-TBE state (RtEtbeState*, rt_cuda_elastic_tbe.h): module, scratch, gather
     * buffer and delta-checkpoint writer, freed by rt_etbe_shutdown when this context closes. */
    void *etbe_state;
    int ext_multi_depth;
    void *jba_state; /* Tensor Core jagged attention/BMM state. */
    /* POSIX shared-memory SPSC RPC ring state */
    void *shm_base;
    size_t shm_size;
    uint32_t shm_req_off;
    uint32_t shm_req_cap;
    uint32_t shm_resp_off;
    uint32_t shm_resp_cap;
    uint32_t shm_last_req_seq;
    bool shm_active;
    bool shm_detach_requested;
    bool shm_resp_capture;
    bool shm_resp_overflow;
    size_t shm_resp_pos;
    char shm_path[PATH_MAX];

    /* Generation counter tagging plan ids, so a stale or double-freed id never
     * names a plan created later in the same table slot. */
    uint32_t plan_seq;
    void *tbe_scratch;
    void *qgemm_scratch;
    void *qd_scratch;      /* rt_qdecode.h activation scratch, freed in rt_cleanup_all */
    size_t qd_scratch_cap;
    int64_t istft_tw_nfft; /* cached CPU_ISTFT_F64 twiddle table size, freed in rt_qd_scratch_free */
    double *istft_tw_buf;
    void *hstu_scratch;
    int hstu_scratch_cap;
    /* rt_cpu_bf16.h session BF16 GEMM workspace (prepacked panels, accumulators), reused across
     * calls and freed in rt_cleanup_all; bf16_ws_busy hands it to one caller at a time. */
    void *bf16_ws;
    size_t bf16_ws_cap;
    _Atomic int bf16_ws_busy;
    void *arena_bind_ptr;
    size_t arena_bind_nbytes;
    int arena_live_slots;
    uint64_t host_allocs;
    uint64_t arena_slot_reuses;
    size_t arena_total_bytes;
    /* CUDA Graph capture interval-packing scratch arena binding (256B-aligned). */
    CUdeviceptr cuda_arena_bind_ptr;
    size_t cuda_arena_bind_nbytes;
    RtDtype cuda_arena_bind_dtype;
    uint64_t cuda_slot_allocs;
    /* In-process library session (libalien_ml_rt.so): handle_line refuses every SHM_* verb, since the
     * SHM capture fields point at the caller's response buffer rather than a ring. */
    bool is_inproc;
    /* CUDA buffers of freed slots that DLPack exports still reference, released through the normal
     * device free path once their last export is gone (alien_ml_rt.c). */
    struct RtDlPin *dl_zombies;
    struct RtLlama3Model *llama3_model;
    /* CR5-W1: plan-owned partial-sum scratch lent to the next rerouted column reduction
     * (0 = none: eager work uses the session buffer below, a caller's CGRAPH capture borrows a
     * pooled block that CGRAPH_END pins), plus the number of rerouted launches this session. */
    CUdeviceptr colred_ws;
    size_t colred_ws_bytes;
    uint64_t colred_launches;
    /* CR5-W1: session-owned partial buffer of eager (uncaptured) reductions without plan scratch.
     * Never pooled; colred_ev, recorded after each use on colred_ev_stream, orders a later use on
     * another stream (or a regrowth) behind the last writer without a stream sync. */
    CUdeviceptr colred_eager_ws;
    size_t colred_eager_bytes;
    size_t colred_eager_alloc;
    CUevent colred_ev;
    CUstream colred_ev_stream;
    CUstream dlpack_saved_stream;
    bool dlpack_stream_active;
    CUevent dlpack_pool_ev;
    CUstream dlpack_pool_stream;
    bool dlpack_pool_ev_pending;
    CUstream dlpack_eager_stream;
    bool dlpack_eager_active;
    CUdeviceptr dlpack_out_target_ptr;
    size_t dlpack_out_target_bytes;
    RtDtype dlpack_out_target_dtype;
    bool dlpack_out_target_armed;
    RtExtDefer *ext_defers;
    int n_ext_defers;
    int cap_ext_defers;
    bool colred_ev_pending;
    /* CR5-W1: nonzero only while PLAN_RUN parks its pre-capture warm-up outputs in cu_pool: the
     * pool limit that admits every one of them (<= RT_MAX_POOL). Trimmed back after the run. */
    int plan_pool_limit;
    /* CR8-W2: compute-stream epoch tracking for zero-race H2D overlap and small-upload sync contract. */
    uint64_t comp_epoch;
    /* Set by rt_plan_async_mark; cleared once a full scan/join proves no plan has an unjoined async replay. */
    bool plan_async_maybe;
    /* Sticky: set when rt_plan_cg_destroy drops a plan with an unconfirmed async replay. */
    bool plan_async_lost;
    uint64_t comp_completed_epoch;
    uint64_t comp_any_slot_epoch;
    uint64_t last_alloc_free_epoch;
    /* Set by the first stream feature other than the bulk copy streams (rt_streams_ensure): client work may
     * then run on streams the epochs above do not track, so small bulk uploads join and the overlap lanes
     * stand down. */
    bool has_user_streams;
    /* Authoritative host-side lazy embedding history step trackers (keyed by full 64-bit handle). */
    RtEmbHistSlot emb_hist[RT_MAX_EMB_HIST];
    /* Per-session lazily allocated scratch buffers (host-only malloc, freed in rt_cleanup_all_ex
     * and ffi_fork_drop_abandoned_ctxs so concurrent sessions never race and dlclose leaks 0 B). */
    void *plan_scratch;
    void *plan_capture_scratch;
    void *ffi_scratch;
    void *dlp_scratch;
    void *disp_scratch;
    void *bulk_scratch;
    void *batch_scratch;
    /* Per-session lazily allocated CUDA extension module/engine states (freed in
     * their respective shutdown/cleanup hooks and rt_session_ext_states_free_host). */
    void *ackpt_state;
    void *scale8_state;
    void *q3ep_state;
    void *q3vl_state;
    void *ds_state;
    void *km_state;
    void *l4_state;
    void *mx_state;
    void *mw_state;
    void *wh_state;
    void *tts_state;
    void *omni_state;
    void *ot_state;
    void *mig_state;
    /* Monotonic generation counters for O(1) per-slot deduplication (wraparound resets all slots). */
    uint32_t dlp_ref_gen;
    uint32_t reuse_gen;
    CUfunction fn_plan_muon[4];
} RtState;

/* Advances RtState.dlp_ref_gen for O(1) per-slot REF_HANDLE deduplication (wraparound-safe). */
static inline uint32_t rt_state_next_dlp_ref_gen(RtState *st) {
    uint32_t g = ++st->dlp_ref_gen;
    if (g == 0u) {
        for (int i = 0; i < RT_MAX_SLOTS; ++i) st->slots[i].dlp_ref_seen = 0u;
        st->dlp_ref_gen = 1u;
        g = 1u;
    }
    return g;
}

/* Advances RtState.reuse_gen for O(1) per-slot REUSE_OUTS duplicate detection (wraparound-safe). */
static inline uint32_t rt_state_next_reuse_gen(RtState *st) {
    uint32_t g = ++st->reuse_gen;
    if (g == 0u) {
        for (int i = 0; i < RT_MAX_SLOTS; ++i) st->slots[i].reuse_seen = 0u;
        st->reuse_gen = 1u;
        g = 1u;
    }
    return g;
}

#ifndef RT_PLAN_MAX_IO
#define RT_PLAN_MAX_IO 4096
#endif
#ifndef RT_DIST_MAX_WORLD
#define RT_DIST_MAX_WORLD 256
#endif
#ifndef RT_NCCL_MULTI_MAX
#define RT_NCCL_MULTI_MAX 512
#endif

#ifdef ALIEN_ML_RT_FFI_SELFTEST
/* Bitmask for deterministic selftest OOM injection on per-session scratch allocations:
 * bit 0=plan, 1=plan_capture, 2=ffi, 3=dlp, 4=disp, 5=bulk, 6=batch, 7=cgp_nodes,
 * 8=cgp_param_scratch, 9=cg_alloc_idx, 10=cgp_node_remap, 11=dlp_ref_ranges. */
static _Atomic uint32_t g_rt_scratch_oom_mask = 0;
/* Optional selftest skip count for bit 11 (allows first N heap growths before injecting OOM). */
static _Atomic uint32_t g_rt_scratch_oom11_skip = 0;
static inline bool rt_scratch_oom_hit(uint32_t bit) {
    if ((atomic_load_explicit(&g_rt_scratch_oom_mask, memory_order_relaxed) & (1u << bit)) == 0u) {
        return false;
    }
    if (bit == 11u) {
        uint32_t skip = atomic_load_explicit(&g_rt_scratch_oom11_skip, memory_order_relaxed);
        while (skip > 0u) {
            if (atomic_compare_exchange_weak_explicit(&g_rt_scratch_oom11_skip, &skip, skip - 1u,
                                                      memory_order_relaxed, memory_order_relaxed)) {
                return false;
            }
        }
    }
    return true;
}
#define RT_SCRATCH_OOM_HIT(bit) rt_scratch_oom_hit((uint32_t)(bit))
#else
#define RT_SCRATCH_OOM_HIT(bit) (0)
#endif

/* Per-session non-aliasing scratch for wire dispatch, distributed FFI dispatch, and greedy decode
 * fallback (owned by RtState.disp_scratch; freed in rt_session_scratch_free). */
typedef struct {
    char *line_toks[RT_PLAN_MAX_IO * 2 + 16];
    uint32_t split_offs[RT_PLAN_MAX_IO * 2 + 16];
    char *qd_ptoks[RT_PLAN_MAX_IO + 8];
    char *qd_rt[RT_PLAN_MAX_IO + 4];
    char *dist_toks[RT_DIST_MAX_WORLD * 2 + 16];
    int64_t dist_ss[RT_DIST_MAX_WORLD];
    int64_t dist_rs[RT_DIST_MAX_WORLD];
    uint64_t nccl_in_hs[RT_NCCL_MULTI_MAX];
    uint64_t nccl_out_hs[RT_NCCL_MULTI_MAX];
    RtSlot *nccl_ins[RT_NCCL_MULTI_MAX];
    RtSlot *nccl_outs[RT_NCCL_MULTI_MAX];
} RtDispatchScratch;

static inline RtDispatchScratch *rt_disp_ensure_scratch(RtState *st) {
    if (!st) return NULL;
    if (st->disp_scratch) return (RtDispatchScratch *)st->disp_scratch;
    if (RT_SCRATCH_OOM_HIT(4)) return NULL;
    RtDispatchScratch *ds = (RtDispatchScratch *)malloc(sizeof(*ds));
    if (!ds) return NULL;
    st->disp_scratch = ds;
    return ds;
}

/* Pinned layout and constant assertions matching ext/ml/kernels/rt_common_leaves.aln. */
_Static_assert(RT_HANDLE_SLOT_BITS == 15 && RT_MAX_EMB_HIST == 16,
               "RT_HANDLE_SLOT_BITS and RT_MAX_EMB_HIST must match rt_common_leaves.aln");
_Static_assert(sizeof(RtEmbHistSlot) == 32 && offsetof(RtEmbHistSlot, in_use) == 0 &&
               offsetof(RtEmbHistSlot, hist_handle) == 8 && offsetof(RtEmbHistSlot, tstate_handle) == 16 &&
               offsetof(RtEmbHistSlot, max_hist) == 24 && offsetof(RtEmbHistSlot, rel_steps) == 28,
               "RtEmbHistSlot layout must match CmnEmbHistSlot");
_Static_assert(sizeof(RtGraphUses) == 16 && offsetof(RtGraphUses, first) == 0 &&
               offsetof(RtGraphUses, last) == 8, "RtGraphUses layout must match CmnGraphUses");

#ifndef ALIEN_ML_HAVE_W2H_LEAVES
#error "rt_common.h requires -DALIEN_ML_HAVE_W2H_LEAVES and rt_common_leaves.o"
#endif
extern int64_t cmn_as_dtype_size(int64_t dt);
extern int64_t cmn_as_parse_dtype(const uint8_t *s, int64_t n);
extern int64_t cmn_as_advance_gen(int64_t gen);
extern int64_t cmn_as_make_handle(int64_t slot, int64_t gen);
extern int64_t cmn_as_handle_slot(int64_t h);
extern int64_t cmn_as_handle_gen(int64_t h);
extern int64_t cmn_as_parse_u64(const uint8_t *s, int64_t n, uint8_t *out, int64_t out_n);
extern int64_t cmn_as_parse_i64(const uint8_t *s, int64_t n, uint8_t *out, int64_t out_n);
extern int64_t cmn_as_parse_hex_u64(const uint8_t *s, int64_t n, uint8_t *out, int64_t out_n);
extern int64_t cmn_as_fmt_u64(uint8_t *dst, int64_t dst_n, int64_t v);
extern int64_t cmn_as_parse_scalar_int(int64_t dt, const uint8_t *tok, int64_t n, uint8_t *out, int64_t out_n);
extern int64_t cmn_as_f16_to_f32_bits(int64_t h);
extern int64_t cmn_as_f32_to_f16_bits(int64_t u);
extern int64_t cmn_as_f64_to_f16_bits(int64_t u);
extern int64_t cmn_as_f32_to_bf16_bits(int64_t u);
extern int64_t cmn_as_f64_to_bf16_bits(int64_t u);
extern int64_t cmn_as_f32_to_lowp_buf(const uint8_t *src, int64_t slen, uint8_t *dst, int64_t dlen, int64_t n, int64_t is_bf16);
extern int64_t cmn_as_lowp_to_f32_buf(const uint8_t *src, int64_t slen, uint8_t *dst, int64_t dlen, int64_t n, int64_t is_bf16);
extern int64_t cmn_as_crc32_init_tab(uint8_t *tab, int64_t tab_n);
extern int64_t cmn_as_crc32_tab(int64_t crc, const uint8_t *p, int64_t n, const uint8_t *tab, int64_t tab_n);
extern int64_t cmn_as_crc32(int64_t crc, const uint8_t *p, int64_t n);
extern int64_t cmn_as_png_size(int64_t w, int64_t h, uint8_t *meta, int64_t meta_n);
extern int64_t cmn_as_png_encode(const uint8_t *rgb, int64_t rgb_n, uint8_t *png, int64_t png_n, const uint8_t *cfg, int64_t cfg_n);
extern int64_t cmn_as_sha256_init(uint8_t *ctx, int64_t ctx_n);
extern int64_t cmn_as_sha256_update(uint8_t *ctx, int64_t ctx_n, const uint8_t *data, int64_t n, uint8_t *w, int64_t wn);
extern int64_t cmn_as_sha256_hex(uint8_t *ctx, int64_t ctx_n, uint8_t *out, int64_t out_n, uint8_t *w, int64_t wn);
extern int64_t cmn_as_emb_hist_find(uint8_t *arr, int64_t arr_n, int64_t hist_h, int64_t create);
extern int64_t cmn_as_emb_hist_reset(uint8_t *arr, int64_t arr_n, int64_t h, int64_t remove);
extern int64_t cmn_as_cgroup_limit(int64_t quota, int64_t period, int64_t cur_n);
extern int64_t cmn_as_spin_iters(int64_t best_ns, int64_t spin_us);
extern int64_t cmn_as_cgraph_note_use(uint8_t *uses, int64_t uses_n, int64_t seq);
extern int64_t cmn_as_cgroup_parse_line(const uint8_t *line, int64_t n, uint8_t *out, int64_t out_n);
extern int64_t cmn_as_pool_gemv_workers(int64_t cap, int64_t parked_pair, int64_t ratio);

/* Shared race-free 256-entry table-driven IEEE 802.3 CRC32 (polynomial 0xedb88320u). */
RT_MAYBE_UNUSED static pthread_once_t g_rt_crc32_once = PTHREAD_ONCE_INIT;
RT_MAYBE_UNUSED static uint32_t g_rt_crc32_tab[256];
RT_MAYBE_UNUSED static void rt_crc32_init_once(void) { (void)cmn_as_crc32_init_tab((uint8_t *)g_rt_crc32_tab, (int64_t)sizeof(g_rt_crc32_tab)); }
static inline const uint8_t *rt_crc32_table_bytes(void) {
    (void)pthread_once(&g_rt_crc32_once, rt_crc32_init_once);
    return (const uint8_t *)g_rt_crc32_tab;
}
static inline uint32_t rt_ieee_crc32_update(uint32_t crc, const uint8_t *p, size_t n) {
    return (uint32_t)cmn_as_crc32_tab((int64_t)crc, p, (int64_t)n, rt_crc32_table_bytes(), (int64_t)sizeof(g_rt_crc32_tab));
}

/* Shared 8-bit RGB PNG encoder (zlib stored DEFLATE blocks, table-driven IEEE CRC32). */
static inline uint8_t *rt_png_encode_rgb(const uint8_t *rgb, uint32_t w, uint32_t h, size_t *out_len) {
    if (!rgb || !out_len || w == 0u || h == 0u) return NULL;
    uint8_t meta[24];
    int64_t tot = cmn_as_png_size((int64_t)w, (int64_t)h, meta, (int64_t)sizeof(meta));
    if (tot <= 0) return NULL;
    uint8_t *png = (uint8_t *)malloc((size_t)tot);
    if (!png) return NULL;
    uint8_t cfg[16 + 1024];
    uint64_t w64 = w, h64 = h;
    memcpy(cfg, &w64, 8);
    memcpy(cfg + 8, &h64, 8);
    memcpy(cfg + 16, rt_crc32_table_bytes(), 1024);
    int64_t rgb_n = (int64_t)((uint64_t)h * (uint64_t)w * 3u);
    int64_t written = cmn_as_png_encode(rgb, rgb_n, png, tot, cfg, (int64_t)sizeof(cfg));
    if (written != tot) { free(png); return NULL; }
    *out_len = (size_t)written;
    return png;
}

/* Releases pure-host per-session scratch allocations (safe under stuck capture and post-fork). */
static inline void rt_session_scratch_free(RtState *st) {
    if (!st) return;
    free(st->plan_scratch);
    st->plan_scratch = NULL;
    free(st->plan_capture_scratch);
    st->plan_capture_scratch = NULL;
    free(st->ffi_scratch);
    st->ffi_scratch = NULL;
    free(st->dlp_scratch);
    st->dlp_scratch = NULL;
    free(st->disp_scratch);
    st->disp_scratch = NULL;
    free(st->bulk_scratch);
    st->bulk_scratch = NULL;
}

/* Releases pure-host per-session lazy extension state structs (post-fork abandoned teardown). */
static inline void rt_session_ext_states_free_host(RtState *st) {
    if (!st) return;
    free(st->scale8_state); st->scale8_state = NULL;
    free(st->q3ep_state);   st->q3ep_state = NULL;
    free(st->q3vl_state);   st->q3vl_state = NULL;
    free(st->ds_state);     st->ds_state = NULL;
    free(st->km_state);     st->km_state = NULL;
    free(st->l4_state);     st->l4_state = NULL;
    free(st->mx_state);     st->mx_state = NULL;
    free(st->mw_state);     st->mw_state = NULL;
    free(st->wh_state);     st->wh_state = NULL;
    free(st->tts_state);    st->tts_state = NULL;
    free(st->omni_state);   st->omni_state = NULL;
    free(st->ot_state);     st->ot_state = NULL;
    free(st->mig_state);    st->mig_state = NULL;
}

/* Finds (or allocates when create=true) the lazy embedding history tracker for hist_h. */
static inline RtEmbHistSlot *rt_emb_hist_find(RtState *st, uint64_t hist_h, bool create) {
    if (!st || !hist_h) return NULL;
    int64_t idx = cmn_as_emb_hist_find((uint8_t *)st->emb_hist, (int64_t)sizeof(st->emb_hist), (int64_t)hist_h, create ? 1 : 0);
    return idx >= 0 ? &st->emb_hist[idx] : NULL;
}

/* Resets (or removes on handle free) any lazy embedding history tracker referencing handle h. */
static inline void rt_emb_hist_reset_handle(RtState *st, uint64_t h, bool remove) {
    if (st && h) (void)cmn_as_emb_hist_reset((uint8_t *)st->emb_hist, (int64_t)sizeof(st->emb_hist), (int64_t)h, remove ? 1 : 0);
}

/* CR5-W1: how many freed device blocks cu_pool may park right now (see RT_POOL_EAGER_MAX). */
static inline int rt_cu_pool_limit(const RtState *st) {
    return st->plan_pool_limit > 0 ? st->plan_pool_limit : RT_POOL_EAGER_MAX;
}

static inline size_t rt_dtype_size(RtDtype dt) { return (size_t)cmn_as_dtype_size((int64_t)dt); }

static inline bool rt_parse_dtype(const char *s, RtDtype *out) {
    if (!s) return false;
    int64_t r = cmn_as_parse_dtype((const uint8_t *)s, (int64_t)strlen(s));
    if (r < 0) return false;
    *out = (RtDtype)r;
    return true;
}

/* Hook registered by rt_nccl_p2p.h when per-PG NCCL comm streams are active; NULL in standalone
 * rt_common.h builds so -Werror never sees an undefined static forward declaration. */
typedef bool (*RtDistSyncCommFn)(RtState *st, bool abort_on_timeout, bool only_waited,
                                 char *errcode, char *errbuf, size_t errsz);
RT_MAYBE_UNUSED static RtDistSyncCommFn g_rt_dist_sync_comm_fn = NULL;

/* Queries active CUDA stream capture state: 0 = not capturing, 1 = capturing, -1 = driver query fault.
 * Maps CUDA_ERROR_STREAM_CAPTURE_IMPLICIT (906) to capturing (1) so legacy stream 0 is not poisoned. */
/* Checks capture status of an explicit CUDA stream (runtime-owned OR external/caller-owned). */
static inline int rt_cuda_stream_capture_state(const RtState *st, CUstream stream) {
    if (!st || !st->is_cuda) return 0;
    if (st->cu.is_capturing || st->cu.capture_stuck) return 1;
    if (st->cu.cuStreamIsCapturing) {
        int cap_status = 0;
        CUresult cr = st->cu.cuStreamIsCapturing(stream, &cap_status);
        if (cr == (CUresult)906) return 1; /* CUDA_ERROR_STREAM_CAPTURE_IMPLICIT */
        if (cr != CUDA_SUCCESS) return -1;
        if (cap_status != 0) return 1;
    }
    return 0;
}

static inline int rt_cuda_capture_state(const RtState *st) {
    if (!st || !st->is_cuda) return 0;
    return rt_cuda_stream_capture_state(st, st->cu.stream);
}

/* Returns capture status covering BOTH the current active stream and saved async DMA stream. */
static inline int rt_cuda_async_dma_capture_state(const RtState *st) {
    if (!st || !st->is_cuda || !st->cu.async_dma_pending) return 0;
    int c0 = rt_cuda_stream_capture_state(st, st->cu.stream);
    if (c0 != 0) return c0;
    if (st->cu.async_dma_stream != st->cu.stream) {
        return rt_cuda_stream_capture_state(st, st->cu.async_dma_stream);
    }
    return 0;
}

/* Returns true iff st's active CUDA stream is confirmed capturing (runtime-owned OR caller-owned). */
static inline bool rt_cuda_any_capturing(const RtState *st) {
    return rt_cuda_capture_state(st) > 0;
}

/* Drains any pending async DMA submitted on st->cu.async_dma_stream (even across later stream switches). */
static inline bool rt_cuda_drain_async_dma(RtState *st) {
    if (!st || !st->is_cuda || !st->cu.async_dma_pending) return true;
    if (!st->cu.loaded || !st->cu.cuStreamSynchronize) {
        st->cu.async_dma_pending = false;
        st->cu.async_dma_stream = NULL;
        return true;
    }
    int cap_st = rt_cuda_async_dma_capture_state(st);
    if (cap_st > 0) return false;
    if (cap_st < 0) {
        st->poisoned = true;
        return false;
    }
    CUresult cr = st->cu.cuStreamSynchronize(st->cu.async_dma_stream);
    if (cr != CUDA_SUCCESS) {
        st->poisoned = true;
        return false;
    }
    st->cu.async_dma_pending = false;
    st->cu.async_dma_stream = NULL;
    return true;
}

/* A failed synchronization may leave queued writes or a faulted CUDA context.
 * Do not let a later RPC continue using those allocations. */
static inline CUresult rt_cuda_sync(RtState *st) {
    /* Synchronizing a capturing stream is illegal and would invalidate the capture: report
     * it as a recoverable error (the failing RPC aborts the capture) instead of poisoning.
     * A sticky asynchronous CUDA fault reported by cuStreamIsCapturing MUST poison the session. */
    int cap_st = rt_cuda_capture_state(st);
    if (cap_st > 0) return CUDA_ERROR_STREAM_CAPTURE_UNSUPPORTED;
    if (cap_st < 0) {
        st->poisoned = true;
        return (CUresult)999; /* CUDA_ERROR_UNKNOWN */
    }
    /* Only drain per-PG NCCL comm streams that st->cu.stream actually depends on (via
     * DIST_COMM_WAIT or sync-op ordering). Unrelated tensor downloads/ops skip this
     * completely so they never block on or abort healthy in-flight collectives. */
    if (g_rt_dist_sync_comm_fn && !g_rt_dist_sync_comm_fn(st, true, true, NULL, NULL, 0)) {
        return (CUresult)999; /* CUDA_ERROR_UNKNOWN */
    }
    CUresult r = st->cu.cuStreamSynchronize(st->cu.stream);
    if (r == CUDA_SUCCESS) {
        if (st->cu.async_dma_pending && st->cu.async_dma_stream == st->cu.stream) {
            st->cu.async_dma_pending = false;
            st->cu.async_dma_stream = NULL;
        }
        st->cuda_syncs++;
        if (!st->has_user_streams) {
            uint64_t ep = st->comp_epoch ? st->comp_epoch : 1u;
            if (ep > st->comp_completed_epoch) st->comp_completed_epoch = ep;
            st->comp_epoch = ep + 1u;
        }
    } else st->poisoned = true;
    return r;
}

static inline CUresult rt_cu_htod(RtState *st, CUdeviceptr dst, const void *src, size_t n) {
    return st->cu.cuMemcpyHtoD_v2(dst, src, n);
}
static inline CUresult rt_cu_dtoh(RtState *st, void *dst, CUdeviceptr src, size_t n) {
    return st->cu.cuMemcpyDtoH_v2(dst, src, n);
}
static inline CUresult rt_cu_dtod(RtState *st, CUdeviceptr dst, CUdeviceptr src, size_t n) {
    return st->cu.cuMemcpyDtoD_v2(dst, src, n);
}

static inline const char *rt_cuda_sync_errcode(const RtState *st, CUresult r) {
    (void)r;
    return st->poisoned ? "ERR_SESSION_POISONED" : "ERR_CUDA";
}

static inline CUresult rt_cuda_free_quiesced(RtState *st, CUdeviceptr p) {
    if (!st || !st->cu.loaded || st->cu.is_capturing || st->cu.capture_stuck || !st->cu.cuMemFree_v2) {
        return CUDA_SUCCESS;
    }
    return st->cu.cuMemFree_v2(p);
}

static inline CUresult rt_cuda_sync_quiesced(RtState *st) {
    return rt_cuda_sync(st);
}

static inline void rt_cgraph_note_use(RtState *st, RtGraphUses *u) {
    if (!st || !u || !st->cu.is_capturing) return;
    int gid = st->cu.capturing_gid;
    if (gid <= 0 || gid >= RT_MAX_CGRAPHS || !st->cgraphs[gid].cap_seq) return;
    (void)cmn_as_cgraph_note_use((uint8_t *)u, (int64_t)sizeof(*u), (int64_t)st->cgraphs[gid].cap_seq);
}

static inline bool rt_cgraph_uses_live(const RtState *st, RtGraphUses u) {
    if (!st || !u.first) return false;
    for (int i = 1; i < RT_MAX_CGRAPHS; ++i) {
        const RtCudaGraph *cg = &st->cgraphs[i];
        if (cg->in_use && cg->cap_seq >= u.first && cg->cap_seq <= u.last) return true;
    }
    return false;
}

#define RT_CUDA_ERROR_OUT_OF_MEMORY 2

RT_MAYBE_UNUSED static const RtSlot *g_rt_l3_sem_slot;
RT_MAYBE_UNUSED static bool g_rt_l3_sem_dirty = true;

static inline bool rt_dlpack_pool_sync(RtState *st) {
    if (!st->is_cuda || !st->cu.loaded) return true;
    if (st->dlpack_eager_active && st->cu.cuStreamSynchronize) {
        if (st->cu.cuStreamSynchronize(st->dlpack_eager_stream) != CUDA_SUCCESS) {
            st->poisoned = true;
            return false;
        }
        st->cuda_syncs++;
    }
    if (st->dlpack_pool_ev_pending && st->dlpack_pool_ev && st->cu.cuEventSynchronize) {
        if (st->cu.cuEventSynchronize(st->dlpack_pool_ev) != CUDA_SUCCESS) {
            st->poisoned = true;
            return false;
        }
        st->cuda_syncs++;
        st->dlpack_pool_ev_pending = false;
    }
    return true;
}

/* Orders stream after any pending DLPack pool event: uses zero-host-stall cuStreamWaitEvent on the
 * same-stream path (guarding against ABA CUstream handle pointer reuse after cuStreamDestroy), or
 * syncs the host when switching streams or when cuStreamWaitEvent is unavailable/fails. */
static inline bool rt_dlpack_pool_wait_stream(RtState *st, CUstream stream) {
    if (!st->is_cuda || !st->cu.loaded || st->cu.is_capturing || !st->dlpack_pool_ev_pending) return true;
    if (st->dlpack_pool_stream != stream) {
        return rt_dlpack_pool_sync(st);
    }
    if (st->dlpack_pool_ev && st->cu.cuStreamWaitEvent) {
        if (st->cu.cuStreamWaitEvent(stream, st->dlpack_pool_ev, 0u) == CUDA_SUCCESS) {
            return true;
        }
    }
    return rt_dlpack_pool_sync(st);
}

static inline CUresult rt_cuda_retry_oom(RtState *st, CUdeviceptr *p, size_t alloc, CUresult r) {
    if (r != RT_CUDA_ERROR_OUT_OF_MEMORY || st->cu.is_capturing || st->cu_pool_len == 0) return r;
    /* CR11-W5: a pooled block may still be read by queued work on any stream: join first. */
    if (st->poisoned || !rt_dlpack_pool_sync(st)) return r;
    if (!st->cu_pool_join_fn || !st->cu_pool_join_fn(st)) return r;
    for (int i = 0; i < st->cu_pool_len; ++i) {
        if (st->cu_pool[i].dev_ptr) (void)st->cu.cuMemFree_v2(st->cu_pool[i].dev_ptr);
    }
    st->cu_pool_oom_flushes++; /* CR11-W5 */
    st->cu_pool_trimmed_bytes += st->cu_pool_bytes;
    st->cu_pool_evictions += (uint64_t)st->cu_pool_len;
    st->cu_pool_len = 0;
    st->cu_pool_bytes = 0;
    return st->cu.cuMemAlloc_v2(p, alloc);
}

static inline uint64_t rt_fast_now_ns(void) {
    struct timespec now;
    clock_gettime(CLOCK_MONOTONIC, &now);
    return (uint64_t)now.tv_sec * UINT64_C(1000000000) + (uint64_t)now.tv_nsec;
}

static inline uint64_t rt_advance_gen(uint64_t gen) { return (uint64_t)cmn_as_advance_gen((int64_t)gen); }
static inline uint64_t rt_make_handle(int slot, uint64_t gen) { return (uint64_t)cmn_as_make_handle((int64_t)slot, (int64_t)gen); }
static inline uint64_t rt_slot_handle(const RtState *st, const RtSlot *s) {
    if (!st || !s) return 0;
    int64_t idx = (int64_t)(s - st->slots);
    return (idx > 0 && idx < RT_MAX_SLOTS) ? rt_make_handle((int)idx, s->gen) : 0;
}
static inline int rt_handle_slot(uint64_t h) { return (int)cmn_as_handle_slot((int64_t)h); }
static inline uint64_t rt_handle_gen(uint64_t h) { return (uint64_t)cmn_as_handle_gen((int64_t)h); }

static inline RtSlot *rt_lookup_handle_peek(RtState *st, uint64_t h) {
    int slot = rt_handle_slot(h);
    uint64_t gen = rt_handle_gen(h);
    if (slot <= 0 || slot >= RT_MAX_SLOTS || gen == 0) return NULL;
    RtSlot *s = &st->slots[slot];
    return (s->in_use && s->gen == gen) ? s : NULL;
}
static inline RtSlot *rt_lookup_handle_raw(RtState *st, uint64_t h) {
    return rt_lookup_handle_peek(st, h);
}

static inline RtSlot *rt_lookup_any(RtState *st, uint64_t h) {
    RtSlot *s = rt_lookup_handle_raw(st, h);
    if (s && s->is_cuda) s->last_use_epoch = st->comp_epoch ? st->comp_epoch : 1u;
    return s;
}
static inline RtSlot *rt_lookup_handle(RtState *st, uint64_t h) {
    RtSlot *s = rt_lookup_any(st, h);
    return (s && !s->is_optim_state) ? s : NULL;
}

/* Protocol integers are ASCII digits, without locale, separators, or a '+'. */
static inline bool rt_parse_u64(const char *s, uint64_t *out) {
    return s && *s && cmn_as_parse_u64((const uint8_t *)s, (int64_t)strlen(s), (uint8_t *)out, 8) == 1;
}
static inline bool rt_parse_i64(const char *s, int64_t *out) {
    return s && *s && cmn_as_parse_i64((const uint8_t *)s, (int64_t)strlen(s), (uint8_t *)out, 8) == 1;
}
static inline bool rt_parse_int(const char *s, int *out) {
    int64_t n = 0;
    if (!rt_parse_i64(s, &n) || n < INT_MIN || n > INT_MAX) return false;
    *out = (int)n;
    return true;
}
static inline bool rt_parse_f64_str(const char *s, double *out) {
    if (!s || !s[0] || isspace((unsigned char)s[0])) return false;
    char *end = NULL; errno = 0;
    double v = strtod(s, &end);
    if (!end || *end != '\0' || !isfinite(v)) return false;
    *out = v;
    return true;
}
static inline size_t rt_fmt_u64(char *dst, uint64_t v) { return (size_t)cmn_as_fmt_u64((uint8_t *)dst, 20, (int64_t)v); }
static inline bool rt_parse_hex_u64(const char *s, uint64_t *out) {
    return s && *s && cmn_as_parse_hex_u64((const uint8_t *)s, (int64_t)strlen(s), (uint8_t *)out, 8) == 1;
}

/* Exact IEEE-754 binary16 (FP16) and bfloat16 (BF16) bit conversions */
static inline float rt_f16_to_f32(uint16_t h) {
    uint32_t u = (uint32_t)cmn_as_f16_to_f32_bits((int64_t)h);
    float out; memcpy(&out, &u, sizeof(out)); return out;
}
static inline uint16_t rt_f32_to_f16(float f) { uint32_t u; memcpy(&u, &f, 4); return (uint16_t)cmn_as_f32_to_f16_bits((int64_t)u); }
static inline uint16_t rt_f64_to_f16(double d) { uint64_t u; memcpy(&u, &d, 8); return (uint16_t)cmn_as_f64_to_f16_bits((int64_t)u); }
static inline float rt_bf16_to_f32(uint16_t b) { uint32_t u = (uint32_t)b << 16; float out; memcpy(&out, &u, 4); return out; }
static inline uint16_t rt_f32_to_bf16(float f) { uint32_t u; memcpy(&u, &f, 4); return (uint16_t)cmn_as_f32_to_bf16_bits((int64_t)u); }
static inline uint16_t rt_f64_to_bf16(double d) { uint64_t u; memcpy(&u, &d, 8); return (uint16_t)cmn_as_f64_to_bf16_bits((int64_t)u); }

static inline bool rt_parse_scalar_val(RtDtype dt, const char *tok, AlienArg *arg) {
    memset(&arg->val, 0, sizeof(arg->val));
    arg->kind = 0; arg->dtype = (int32_t)dt;
    if (!tok || tok[0] == '\0' || isspace((unsigned char)tok[0])) return false;
    uint64_t raw = 0;
    int64_t r = cmn_as_parse_scalar_int((int64_t)dt, (const uint8_t *)tok, (int64_t)strlen(tok), (uint8_t *)&raw, 8);
    if (r == 0) return false;
    if (r == 1) {
        if (dt == DT_F32) { uint32_t u = (uint32_t)raw; memcpy(&arg->val.f32, &u, 4); }
        else if (dt == DT_F64) memcpy(&arg->val.f64, &raw, 8);
        else if (dt == DT_F16 || dt == DT_BF16) arg->val.u16 = (uint16_t)raw;
        else if (dt == DT_I32) arg->val.i32 = (int32_t)(int64_t)raw;
        else if (dt == DT_U32) arg->val.u32 = (uint32_t)raw;
        else if (dt == DT_I64) arg->val.i64 = (int64_t)raw;
        else if (dt == DT_U64) arg->val.u64 = raw;
        else arg->val.b = (uint8_t)raw;
        return true;
    }
    char *end = NULL; errno = 0;
    if (dt == DT_F32) {
        float fv = strtof(tok, &end);
        if (!end || *end != '\0' || (errno == ERANGE && (fv == 0.0f || isinf(fv))) || (errno != 0 && errno != ERANGE)) return false;
        arg->val.f32 = fv; return true;
    }
    double dv = strtod(tok, &end);
    if (!end || *end != '\0' || (errno == ERANGE && (dv == 0.0 || isinf(dv))) || (errno != 0 && errno != ERANGE)) return false;
    if (dt == DT_F64) arg->val.f64 = dv;
    else arg->val.u16 = (dt == DT_F16) ? rt_f64_to_f16(dv) : rt_f64_to_bf16(dv);
    return true;
}

/* Minimal SHA-256 for compiled kernel cache verification (pinned to CmnSha256). */
typedef struct { uint32_t h[8]; uint64_t len; uint8_t buf[64]; size_t pos; } RtSha256;
_Static_assert(sizeof(RtSha256) == 112 && offsetof(RtSha256, h) == 0 && offsetof(RtSha256, len) == 32 &&
               offsetof(RtSha256, buf) == 40 && offsetof(RtSha256, pos) == 104, "RtSha256 layout must match CmnSha256");

static inline void rt_sha256_init(RtSha256 *c) { (void)cmn_as_sha256_init((uint8_t *)c, (int64_t)sizeof(*c)); }
static inline void rt_sha256_update(RtSha256 *c, const void *data, size_t n) {
    uint32_t w[64];
    (void)cmn_as_sha256_update((uint8_t *)c, (int64_t)sizeof(*c), (const uint8_t *)data, (int64_t)n, (uint8_t *)w, 256);
}
static inline void rt_sha256_hex(RtSha256 *c, char out[65]) {
    uint32_t w[64];
    (void)cmn_as_sha256_hex((uint8_t *)c, (int64_t)sizeof(*c), (uint8_t *)out, 65, (uint8_t *)w, 256);
}

/* Forward declarations for pool helpers defined later in this header. The cross-module
 * slot/file/stream forward declarations live after the include guard (see the end of file). */
static void rt_pool_run(RtPool *p, int max_threads, RtPoolTaskFn fn, void *ctx);
static void rt_pool_destroy(RtPool *p);

/* Linux can have a kernel CPU mask larger than the libc cpu_set_t. Retry with
 * a larger mask only in that case; online CPUs are a fallback, not the limit. */
static long rt_pool_affinity_count(void) {
#if defined(__linux__)
    cpu_set_t set;
    if (sched_getaffinity(0, sizeof(set), &set) == 0) return CPU_COUNT(&set);
    if (errno == EINVAL) {
        for (int bits = 2 * CPU_SETSIZE; bits <= 65536; bits *= 2) {
            cpu_set_t *big = CPU_ALLOC(bits);
            if (!big) break;
            size_t sz = CPU_ALLOC_SIZE(bits);
            int rc = sched_getaffinity(0, sz, big);
            int saved = errno;
            int count = rc == 0 ? CPU_COUNT_S(sz, big) : 0;
            CPU_FREE(big);
            if (rc == 0) return count;
            if (saved != EINVAL) break;
        }
    }
#endif
    return sysconf(_SC_NPROCESSORS_ONLN);
}

static bool rt_pool_read_quota(const char *dir, const char *name,
                               uint64_t *quota, uint64_t *period) {
    char file[PATH_MAX], a[32], b[32];
    int len = snprintf(file, sizeof(file), "%s/%s", dir, name);
    if (len < 0 || (size_t)len >= sizeof(file)) return false;
    FILE *f = fopen(file, "r");
    if (!f) return false;
    int fields = period ? fscanf(f, "%31s %31s", a, b) : fscanf(f, "%31s", a);
    fclose(f);
    return fields == (period ? 2 : 1) && rt_parse_u64(a, quota) &&
           (!period || rt_parse_u64(b, period));
}

/* A child may say "max" while a parent still has a quota. Check the membership
 * path and its ancestors on the usual Linux cgroup mounts. Missing/unlimited
 * files don't constrain the affinity count. */
static int rt_pool_limit_cgroup(const char *root, const char *member, bool v2, int n) {
    char dir[PATH_MAX];
    size_t rootlen = strlen(root);
    int len = snprintf(dir, sizeof(dir), "%s%s", root, member);
    if (len < 0 || (size_t)len >= sizeof(dir)) return n;
    for (;;) {
        uint64_t quota = 0, period = 0;
        bool found = v2 ? rt_pool_read_quota(dir, "cpu.max", &quota, &period) :
            (rt_pool_read_quota(dir, "cpu.cfs_quota_us", &quota, NULL) &&
             rt_pool_read_quota(dir, "cpu.cfs_period_us", &period, NULL));
        if (found && quota && period) n = (int)cmn_as_cgroup_limit((int64_t)quota, (int64_t)period, (int64_t)n);
        if (n <= 1 || dir[rootlen] == '\0') break;
        *strrchr(dir + rootlen, '/') = '\0';
    }
    return n;
}

static int rt_pool_cpu_budget(RtPool *p) {
    if (p->cpu_budget) return p->cpu_budget;
    long allowed = rt_pool_affinity_count();
    int n = allowed < 1 ? 1 : (allowed > RT_POOL_MAX_THREADS ? RT_POOL_MAX_THREADS : (int)allowed);
    n = rt_pool_limit_cgroup("/sys/fs/cgroup", "", true, n);
    FILE *groups = n > 1 ? fopen("/proc/self/cgroup", "r") : NULL;
    if (groups) {
        char line[PATH_MAX + 128];
        while (n > 1 && fgets(line, sizeof(line), groups)) {
            uint64_t ml[2] = {0, 0};
            int64_t kind = cmn_as_cgroup_parse_line((const uint8_t *)line, (int64_t)strlen(line), (uint8_t *)ml, 16);
            if (kind == 0) continue;
            line[ml[0] + ml[1]] = '\0';
            const char *member = line + ml[0];
            if (kind == 1) {
                n = rt_pool_limit_cgroup("/sys/fs/cgroup", member, true, n);
            } else {
                n = rt_pool_limit_cgroup("/sys/fs/cgroup/cpu", member, false, n);
                n = rt_pool_limit_cgroup("/sys/fs/cgroup/cpu,cpuacct", member, false, n);
                n = rt_pool_limit_cgroup("/sys/fs/cgroup/cpuacct,cpu", member, false, n);
            }
        }
        fclose(groups);
    }
    p->cpu_budget = n;
    return n;
}

static int rt_pool_default_threads(RtPool *p) {
    int budget = rt_pool_cpu_budget(p);
    long wanted = RT_POOL_DEFAULT_THREADS;
    const char *env = getenv("ALIEN_ML_THREADS");
    if (env && env[0] != '\0') {
        /* Clamp in long before narrowing: (int)4294967297L would wrap to 1. */
        long v = strtol(env, NULL, 10);
        if (v > 0) wanted = v;
    }
    return wanted < budget ? (int)wanted : budget;
}

#if defined(__has_feature)
#if __has_feature(address_sanitizer)
#define RT_HAS_ASAN 1
#endif
#if __has_feature(thread_sanitizer)
#define RT_HAS_TSAN 1
#endif
#endif
#if defined(__SANITIZE_ADDRESS__) && !defined(RT_HAS_ASAN)
#define RT_HAS_ASAN 1
#endif
#if defined(__SANITIZE_THREAD__) && !defined(RT_HAS_TSAN)
#define RT_HAS_TSAN 1
#endif

#if defined(RT_HAS_ASAN)
/* A sanitizing toolchain need not ship <sanitizer/asan_interface.h> (a plain clang without the compiler-rt
 * headers fails the whole build on it), and the two entry points this file uses are exported by the ASan
 * runtime itself, so declare them when the header is absent. */
#if defined(__has_include)
#if __has_include(<sanitizer/asan_interface.h>)
#include <sanitizer/asan_interface.h>
#define RT_ASAN_IFACE_DECLARED 1
#endif
#endif
#if !defined(RT_ASAN_IFACE_DECLARED)
void __asan_poison_memory_region(void const volatile *addr, size_t size);
void __asan_unpoison_memory_region(void const volatile *addr, size_t size);
#endif
#define RT_ASAN_POISON(addr, size)   __asan_poison_memory_region((addr), (size))
#define RT_ASAN_UNPOISON(addr, size) __asan_unpoison_memory_region((addr), (size))
#define RT_ARENA_REDZONE ((size_t)64u)
#else
#define RT_ASAN_POISON(addr, size)   ((void)(addr), (void)(size))
#define RT_ASAN_UNPOISON(addr, size) ((void)(addr), (void)(size))
#define RT_ARENA_REDZONE ((size_t)0u)
#endif

#define RT_POOL_DEFAULT_SPIN_US 220u
#define RT_POOL_TSAN_DEFAULT_SPIN_US 20u
#define RT_POOL_MAX_SPIN_US 1000000u
#define RT_POOL_MAX_SPIN_ITERS 2000000u
_Static_assert(RT_POOL_MAX_SPIN_ITERS == 2000000u, "RT_POOL_MAX_SPIN_ITERS must match rt_common_leaves.aln");
#define RT_POOL_MAIN_YIELD_ITERS 8
#define RT_POOL_TAG_SHUTDOWN 0xFFu
#define RT_POOL_GEN_MAX (UINT64_MAX >> 8)

_Static_assert(RT_POOL_MAX_THREADS <= 30, "RtPool bitmasks must fit in uint32_t");
_Static_assert(ATOMIC_INT_LOCK_FREE == 2, "RtPool futex words require lock-free 32-bit atomics");
_Static_assert(sizeof(_Atomic uint32_t) == sizeof(uint32_t) &&
               _Alignof(_Atomic uint32_t) == _Alignof(uint32_t),
               "RtPool futex words must match uint32_t layout");

typedef struct {
    _Alignas(64) _Atomic uint64_t done_gen;
    RtPoolCore *core;
    int tid;
} RtPoolWorkerSlot;

/* Cache-line isolated thread-pool core allocated 64-byte aligned via posix_memalign so
 * embedding RtPool in calloc()-allocated RtState never violates alignment rules. */
struct RtPoolCore {
    /* Line 0: job payload + single-word dispatch ((gen << 8) | tag).
     * Packing fn, ctx, and dispatch on one line delivers all three to waking workers in a
     * single cross-core coherence transfer while remaining strictly synchronized via
     * dispatch (release/acquire) going in and slots[t].done_gen (release/acquire) coming out. */
    _Alignas(64) RtPoolTaskFn fn;
    void *ctx;
    _Atomic uint64_t dispatch;
    uint32_t fp_mxcsr;
    int fp_round;

    /* Line 1: slow-path worker park/wake state (untouched on warm spin bursts). */
    _Alignas(64) _Atomic uint32_t parked_mask;
    _Atomic uint32_t wake_epoch;

    /* Line 2: slow-path main-thread barrier park/wake state (untouched on warm bursts). */
    _Alignas(64) _Atomic uint32_t main_waiting;
    _Atomic uint32_t done_epoch;

    /* Lines 3..: per-worker private completion cache lines (zero inter-worker RMW contention). */
    _Alignas(64) RtPoolWorkerSlot slots[RT_POOL_MAX_THREADS];

    /* Cold metadata owned by the dispatch thread (read-only by workers after init). */
    _Alignas(64) uint64_t cur_gen;
    int worker_spin_iters;
    int main_spin_iters;
    pthread_t threads[RT_POOL_MAX_THREADS];
};

_Static_assert(_Alignof(RtPoolCore) == 64 && (sizeof(RtPoolCore) % 64u) == 0u,
               "RtPoolCore must be 64-byte aligned");

#if defined(__linux__)
static inline void rt_pool_futex_wait_bitset(_Atomic uint32_t *uaddr, uint32_t expected,
                                             uint32_t bitset) {
    (void)syscall(SYS_futex, (void *)uaddr, FUTEX_WAIT_BITSET_PRIVATE,
                  expected, NULL, NULL, bitset);
}

static inline void rt_pool_futex_wake_bitset(_Atomic uint32_t *uaddr, int count,
                                             uint32_t bitset) {
    (void)syscall(SYS_futex, (void *)uaddr, FUTEX_WAKE_BITSET_PRIVATE,
                  count, NULL, NULL, bitset);
}

static inline void rt_pool_futex_wait(_Atomic uint32_t *uaddr, uint32_t expected) {
    (void)syscall(SYS_futex, (void *)uaddr, FUTEX_WAIT_PRIVATE, expected, NULL, NULL, 0);
}

static inline void rt_pool_futex_wake(_Atomic uint32_t *uaddr, int count) {
    (void)syscall(SYS_futex, (void *)uaddr, FUTEX_WAKE_PRIVATE, count, NULL, NULL, 0);
}
#else
/* Darwin: the parking lot wakes every waiter of the word, a superset of any bitset or count. */
static inline void rt_pool_futex_wait_bitset(_Atomic uint32_t *uaddr, uint32_t expected,
                                             uint32_t bitset) {
    (void)bitset;
    rt_park_wait(uaddr, expected);
}

static inline void rt_pool_futex_wake_bitset(_Atomic uint32_t *uaddr, int count,
                                             uint32_t bitset) {
    (void)count;
    (void)bitset;
    rt_park_wake(uaddr);
}

static inline void rt_pool_futex_wait(_Atomic uint32_t *uaddr, uint32_t expected) {
    rt_park_wait(uaddr, expected);
}

static inline void rt_pool_futex_wake(_Atomic uint32_t *uaddr, int count) {
    (void)count;
    rt_park_wake(uaddr);
}
#endif

static uint64_t rt_pool_spin_us(void) {
    const char *env = getenv("ALIEN_ML_POOL_SPIN_US");
    if (env && env[0] != '\0') {
        uint64_t us = 0;
        if (rt_parse_u64(env, &us)) {
            return us > RT_POOL_MAX_SPIN_US ? RT_POOL_MAX_SPIN_US : us;
        }
    }
#if defined(RT_HAS_TSAN)
    return RT_POOL_TSAN_DEFAULT_SPIN_US;
#else
    return RT_POOL_DEFAULT_SPIN_US;
#endif
}

/* One-time micro-calibration of (rt_cpu_relax + acquire load) so ALIEN_ML_POOL_SPIN_US maps
 * accurately to wall-clock microseconds across Zen, Skylake, ARM64, and sanitizer builds
 * without calling clock_gettime inside the hot spin loop. */
static int rt_pool_calibrate_spin_iters(uint64_t spin_us) {
    if (spin_us == 0u) return 0;
    if (spin_us > RT_POOL_MAX_SPIN_US) spin_us = RT_POOL_MAX_SPIN_US;

    _Atomic uint64_t probe = 0;
    int64_t best_ns = INT64_MAX;
    for (int trial = 0; trial < 3; ++trial) {
        struct timespec t0, t1;
        if (clock_gettime(CLOCK_MONOTONIC, &t0) != 0) {
            best_ns = 0;
            break;
        }
        uint64_t sink = 0;
        for (int i = 0; i < 128; ++i) {
            rt_cpu_relax();
            sink += atomic_load_explicit(&probe, memory_order_acquire);
        }
        if (sink != 0u) atomic_store_explicit(&probe, sink, memory_order_relaxed);
        if (clock_gettime(CLOCK_MONOTONIC, &t1) != 0) {
            best_ns = 0;
            break;
        }
        int64_t dt = (int64_t)(t1.tv_sec - t0.tv_sec) * 1000000000LL +
                     (int64_t)(t1.tv_nsec - t0.tv_nsec);
        if (dt > 0 && dt < best_ns) best_ns = dt;
    }

    return (int)cmn_as_spin_iters(best_ns, (int64_t)spin_us);
}

static inline uint32_t rt_mxcsr_get(void) {
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
    uint32_t m = 0; __asm__ volatile("stmxcsr %0" : "=m"(m)); return m & 0xFFC0u;
#elif defined(__aarch64__) && (defined(__GNUC__) || defined(__clang__))
    uint64_t f = 0; __asm__ volatile("mrs %0, fpcr" : "=r"(f)); return (uint32_t)f;
#else
    return 0u;
#endif
}
static inline void rt_mxcsr_set(uint32_t ctrl) {
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
    uint32_t m = 0; __asm__ volatile("stmxcsr %0" : "=m"(m)); m = (m & 0x3Fu) | (ctrl & 0xFFC0u); __asm__ volatile("ldmxcsr %0" :: "m"(m));
#elif defined(__aarch64__) && (defined(__GNUC__) || defined(__clang__))
    uint64_t f = (uint64_t)ctrl; __asm__ volatile("msr fpcr, %0" :: "r"(f));
#else
    (void)ctrl;
#endif
}

static void *rt_pool_worker_main(void *arg) {
    RtPoolWorkerSlot *sl = (RtPoolWorkerSlot *)arg;
    RtPoolCore *c = sl->core;
    const int tid = sl->tid;
    const uint32_t my_bit = 1u << (unsigned)tid;
    const int spin_limit = c->worker_spin_iters;
    uint64_t my_dispatch = 0;
    uint32_t my_mx = rt_mxcsr_get();
    int my_rm = fegetround();

    for (;;) {
        uint64_t w = atomic_load_explicit(&c->dispatch, memory_order_acquire);
        uint32_t tag = (uint32_t)(w & 0xFFu);
        if (w == my_dispatch || (tag != RT_POOL_TAG_SHUTDOWN && (uint32_t)tid >= tag)) {
            my_dispatch = w;
            /* Phase 1: bounded pause-spin so back-to-back dispatches wake in ~1 us.
             * Jobs that do not include tid advance my_dispatch without resetting the spin
             * budget so unused workers still park cleanly at 0% idle CPU. */
            for (int spin = 0; spin < spin_limit; ++spin) {
                rt_cpu_relax();
                w = atomic_load_explicit(&c->dispatch, memory_order_acquire);
                if (w != my_dispatch) {
                    tag = (uint32_t)(w & 0xFFu);
                    if (tag == RT_POOL_TAG_SHUTDOWN || (uint32_t)tid < tag) break;
                    my_dispatch = w;
                }
            }
        }

        /* Phase 2: Dekker-verified futex park (0.0% idle CPU, zero lost wakeups). */
        if (w == my_dispatch || (tag != RT_POOL_TAG_SHUTDOWN && (uint32_t)tid >= tag)) {
            my_dispatch = w;
            for (;;) {
                uint32_t ep = atomic_load_explicit(&c->wake_epoch, memory_order_acquire);
                atomic_fetch_or_explicit(&c->parked_mask, my_bit, memory_order_seq_cst);
                w = atomic_load_explicit(&c->dispatch, memory_order_seq_cst);
                if (w != my_dispatch) {
                    tag = (uint32_t)(w & 0xFFu);
                    if (tag == RT_POOL_TAG_SHUTDOWN || (uint32_t)tid < tag) break;
                    my_dispatch = w;
                    continue;
                }
                rt_pool_futex_wait_bitset(&c->wake_epoch, ep, my_bit);
                w = atomic_load_explicit(&c->dispatch, memory_order_acquire);
                if (w != my_dispatch) {
                    tag = (uint32_t)(w & 0xFFu);
                    if (tag == RT_POOL_TAG_SHUTDOWN || (uint32_t)tid < tag) break;
                    my_dispatch = w;
                }
            }
            atomic_fetch_and_explicit(&c->parked_mask, ~my_bit, memory_order_acq_rel);
        }

        if (tag == RT_POOL_TAG_SHUTDOWN) break;
        my_dispatch = w;

        RtPoolTaskFn fn = c->fn;
        void *ctx = c->ctx;
        if (__builtin_expect(c->fp_round != my_rm || c->fp_mxcsr != my_mx, 0)) {
            if (c->fp_round != my_rm) { my_rm = c->fp_round; (void)fesetround(my_rm); }
            my_mx = c->fp_mxcsr; rt_mxcsr_set(my_mx);
        }
        if (fn) fn(ctx, tid, (int)tag);

        /* Publish private completion gen with SC Dekker check against main_waiting. */
        atomic_store_explicit(&sl->done_gen, w >> 8, memory_order_seq_cst);
        if (__builtin_expect(atomic_load_explicit(&c->main_waiting, memory_order_seq_cst) != 0u, 0)) {
            atomic_fetch_add_explicit(&c->done_epoch, 1u, memory_order_seq_cst);
            rt_pool_futex_wake(&c->done_epoch, 1);
        }
    }
    return NULL;
}

static void rt_pool_init(RtPool *p) {
    if (p->initialized) return;
    p->initialized = true;
    p->core = NULL;

    int nt = rt_pool_default_threads(p);
    if (nt <= 1) {
        p->nthreads = 1;
        p->nworkers = 0;
        return;
    }

    void *mem = NULL;
    if (posix_memalign(&mem, 64u, sizeof(RtPoolCore)) != 0 || !mem) {
        p->nthreads = 1;
        p->nworkers = 0;
        return;
    }
    RtPoolCore *c = (RtPoolCore *)mem;
    memset(c, 0, sizeof(*c));
    int spin_iters = rt_pool_calibrate_spin_iters(rt_pool_spin_us());
    c->worker_spin_iters = spin_iters;
    c->main_spin_iters = spin_iters;
    atomic_store_explicit(&c->dispatch, 0u, memory_order_relaxed);
    atomic_store_explicit(&c->parked_mask, 0u, memory_order_relaxed);
    atomic_store_explicit(&c->wake_epoch, 0u, memory_order_relaxed);
    atomic_store_explicit(&c->main_waiting, 0u, memory_order_relaxed);
    atomic_store_explicit(&c->done_epoch, 0u, memory_order_relaxed);

    int created = 0;
    for (int t = 1; t < nt; ++t) {
        RtPoolWorkerSlot *sl = &c->slots[t];
        sl->core = c;
        sl->tid = t;
        atomic_store_explicit(&sl->done_gen, 0u, memory_order_relaxed);
        if (pthread_create(&c->threads[t], NULL, rt_pool_worker_main, sl) != 0) {
            break;
        }
        created++;
    }
    if (created == 0) {
        free(c);
        p->nworkers = 0;
        p->nthreads = 1;
        return;
    }
    p->core = c;
    p->nworkers = created;
    p->nthreads = created + 1;
}

/* Read an advisory snapshot; rt_pool_run still owns wakeup synchronization. */
static inline uint32_t rt_pool_parked_snapshot(const RtPool *p) {
    return p->core ? atomic_load_explicit(&p->core->parked_mask, memory_order_relaxed) : UINT32_MAX;
}

/* Keep full fanout for a spinning pool. A partially warm pool can expand on
 * the next request, but avoid a second futex wake in the middle of a cold plan. */
static inline int rt_pool_gemv_workers(const RtPool *p, int cap, double work,
                                      double parked_macs_per_thread) {
    if (p->initialized && p->nthreads < cap) cap = p->nthreads;
    if (cap <= 1 || !(parked_macs_per_thread > 0.0) || !(work < parked_macs_per_thread * cap)) return cap;
    int64_t ratio = (work < 2.0 * parked_macs_per_thread) ? 1 : (int64_t)(work / parked_macs_per_thread);
    int64_t pp = (int64_t)((uint64_t)rt_pool_parked_snapshot(p) | ((uint64_t)p->plan_entry_parked << 32));
    return (int)cmn_as_pool_gemv_workers((int64_t)cap, pp, ratio);
}

RT_MAYBE_UNUSED static void rt_pool_run(RtPool *p, int max_threads, RtPoolTaskFn fn, void *ctx) {
    if (!fn) return;
    if (!p || max_threads <= 1) {
        fn(ctx, 0, 1);
        return;
    }
    /* The dispatch word has only 56 generation bits. Recreate workers before reusing a
     * generation: an inactive worker's last dispatch or completion can be arbitrarily old. */
    if (p->core && __builtin_expect(p->core->cur_gen == RT_POOL_GEN_MAX, 0)) {
        rt_pool_destroy(p);
    }
    if (!p->initialized) {
        rt_pool_init(p);
    }
    if (p->nworkers <= 0 || !p->core) {
        fn(ctx, 0, 1);
        return;
    }
    int nt = max_threads < p->nthreads ? max_threads : p->nthreads;
    if (nt > RT_POOL_MAX_THREADS) nt = RT_POOL_MAX_THREADS;
    if (nt <= 1) {
        fn(ctx, 0, 1);
        return;
    }

    RtPoolCore *c = p->core;
    c->fn = fn;
    c->ctx = ctx;
    c->fp_mxcsr = rt_mxcsr_get();
    c->fp_round = fegetround();
    c->cur_gen++;
    const uint64_t gen = c->cur_gen;
    const uint64_t next_dispatch = (gen << 8) | (uint64_t)(unsigned)nt;
    const uint32_t active_mask = ((1u << (unsigned)nt) - 1u) & ~1u;

    /* Publish job to all workers in one cache-line write; Dekker-check parked_mask. */
    atomic_store_explicit(&c->dispatch, next_dispatch, memory_order_seq_cst);
    if (__builtin_expect((atomic_load_explicit(&c->parked_mask, memory_order_seq_cst) & active_mask) != 0u, 0)) {
        atomic_fetch_add_explicit(&c->wake_epoch, 1u, memory_order_seq_cst);
        rt_pool_futex_wake_bitset(&c->wake_epoch, INT_MAX, active_mask);
    }

    fn(ctx, 0, nt);

    /* MLP bitmask sweep over private done_gen lines: issues all worker completion loads
     * concurrently instead of stalling serially on one worker cache line at a time. */
    uint32_t pending = active_mask;
    int spin_left = c->main_spin_iters;
    int yield_left = spin_left > 0 ? RT_POOL_MAIN_YIELD_ITERS : 0;
    while (pending != 0u) {
        uint32_t m = pending;
        while (m != 0u) {
            int t = __builtin_ctz(m);
            m &= m - 1u;
            if (atomic_load_explicit(&c->slots[t].done_gen, memory_order_acquire) == gen) {
                pending &= ~(1u << (unsigned)t);
            }
        }
        if (pending == 0u) return;
        if (spin_left > 0) {
            --spin_left;
            rt_cpu_relax();
            continue;
        }
        if (yield_left > 0) {
            --yield_left;
            sched_yield();
            continue;
        }
        /* Slow path: Dekker-verified park on done_epoch until remaining workers finish. */
        uint32_t ep = atomic_load_explicit(&c->done_epoch, memory_order_acquire);
        atomic_store_explicit(&c->main_waiting, 1u, memory_order_seq_cst);
        m = pending;
        while (m != 0u) {
            int t = __builtin_ctz(m);
            m &= m - 1u;
            if (atomic_load_explicit(&c->slots[t].done_gen, memory_order_seq_cst) == gen) {
                pending &= ~(1u << (unsigned)t);
            }
        }
        if (pending != 0u) {
            rt_pool_futex_wait(&c->done_epoch, ep);
        }
        atomic_store_explicit(&c->main_waiting, 0u, memory_order_relaxed);
    }
}

static void rt_pool_destroy(RtPool *p) {
    if (!p || !p->initialized) return;
    RtPoolCore *c = p->core;
    if (c && p->nworkers > 0) {
        c->cur_gen++;
        uint64_t stop_word = (c->cur_gen << 8) | (uint64_t)RT_POOL_TAG_SHUTDOWN;
        atomic_store_explicit(&c->dispatch, stop_word, memory_order_seq_cst);
        atomic_fetch_add_explicit(&c->wake_epoch, 1u, memory_order_seq_cst);
        rt_pool_futex_wake_bitset(&c->wake_epoch, INT_MAX, FUTEX_BITSET_MATCH_ANY);
        for (int t = 1; t <= p->nworkers; ++t) {
            pthread_join(c->threads[t], NULL);
        }
    }
    free(c);
    p->core = NULL;
    p->initialized = false;
    p->nworkers = 0;
    p->nthreads = 0;
}

/* Fixed C11 prologue prepended before every compiled Alien-S-GPU CPU kernel */
static const char ALIEN_KERNEL_PROLOGUE[] =
"#define _GNU_SOURCE\n"
"#include <stdint.h>\n"
"#include <stddef.h>\n"
"#include <stdbool.h>\n"
"#include <math.h>\n"
"#include <string.h>\n"
"#include <stdatomic.h>\n"
"typedef struct {\n"
"    int32_t kind;\n"
"    int32_t dtype;\n"
"    void *ptr;\n"
"    int64_t len;\n"
"    union {\n"
"        float f32;\n"
"        double f64;\n"
"        int32_t i32;\n"
"        uint32_t u32;\n"
"        int64_t i64;\n"
"        uint64_t u64;\n"
"        uint16_t u16;\n"
"        uint8_t b;\n"
"    } val;\n"
"} AlienArg;\n"
"static inline uint32_t alien_f32_to_u32(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }\n"
"static inline float alien_u32_to_f32(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }\n"
"static inline float alien_exp2f(float x) {\n"
"    /* Branch-free so fused loops stay vectorized. The clamp keeps x only when the compare\n"
"     * holds, so NaN becomes a safe -150 before the int conversion and is restored at the end;\n"
"     * [-150, 129] covers 2^-150 (rounds to 0) through 2^129 (overflows); 2^k is applied as two\n"
"     * normal-range factors, exact while the result is normal, so subnormal and overflowing\n"
"     * results round once instead of flushing to 0 or saturating finite values to +inf. */\n"
"    float xl = (x > -150.0f) ? x : -150.0f;\n"
"    float xc = (xl < 129.0f) ? xl : 129.0f;\n"
"    int32_t kb = (int32_t)(xc + 150.5f);\n"
"    float f = xc - (float)(kb - 150);\n"
"    float f2 = f * f;\n"
"    float p = (1.0f + 0.69314718f * f) + f2 * (0.24022651f + 0.05550411f * f) + (f2 * f2) * (0.00961813f + 0.00133336f * f);\n"
"    int32_t h = kb >> 1;\n"
"    float r = (p * alien_u32_to_f32((uint32_t)(h + 52) << 23)) * alien_u32_to_f32((uint32_t)(kb - h + 52) << 23);\n"
"    return (x == x) ? r : x;\n"
"}\n"
"static inline uint64_t alien_f64_to_u64(double x) { uint64_t u; memcpy(&u, &x, 8); return u; }\n"
"static inline double alien_u64_to_f64(uint64_t u) { double x; memcpy(&x, &u, 8); return x; }\n"
"static inline float alien_max_nan_f32(float a, float b) { uint32_t ua = alien_f32_to_u32(a), ub = alien_f32_to_u32(b); float r = (a > b) ? a : ((b > a) ? b : alien_u32_to_f32(ua & ub)); return (a != a || b != b) ? (float)NAN : r; }\n"
"static inline float alien_min_nan_f32(float a, float b) { uint32_t ua = alien_f32_to_u32(a), ub = alien_f32_to_u32(b); float r = (a < b) ? a : ((b < a) ? b : alien_u32_to_f32(ua | ub)); return (a != a || b != b) ? (float)NAN : r; }\n"
"static inline double alien_max_nan_f64(double a, double b) { uint64_t ua = alien_f64_to_u64(a), ub = alien_f64_to_u64(b); double r = (a > b) ? a : ((b > a) ? b : alien_u64_to_f64(ua & ub)); return (a != a || b != b) ? (double)NAN : r; }\n"
"static inline double alien_min_nan_f64(double a, double b) { uint64_t ua = alien_f64_to_u64(a), ub = alien_f64_to_u64(b); double r = (a < b) ? a : ((b < a) ? b : alien_u64_to_f64(ua | ub)); return (a != a || b != b) ? (double)NAN : r; }\n"
"static inline float alien_atomic_add_f32(float *addr, float val) {\n"
"    _Atomic uint32_t *ap = (_Atomic uint32_t *)(void *)addr;\n"
"    uint32_t old_u = atomic_load_explicit(ap, memory_order_relaxed);\n"
"    for (;;) {\n"
"        float nv = alien_u32_to_f32(old_u) + val;\n"
"        uint32_t new_u = alien_f32_to_u32(nv);\n"
"        if (atomic_compare_exchange_weak_explicit(ap, &old_u, new_u, memory_order_acq_rel, memory_order_relaxed))\n"
"            return alien_u32_to_f32(old_u);\n"
"    }\n"
"}\n"
"static inline int32_t alien_atomic_add_i32(int32_t *addr, int32_t val) {\n"
"    _Atomic uint32_t *ap = (_Atomic uint32_t *)(void *)addr;\n"
"    return (int32_t)atomic_fetch_add_explicit(ap, (uint32_t)val, memory_order_acq_rel);\n"
"}\n"
"static inline uint32_t alien_atomic_add_u32(uint32_t *addr, uint32_t val) {\n"
"    _Atomic uint32_t *ap = (_Atomic uint32_t *)(void *)addr;\n"
"    return atomic_fetch_add_explicit(ap, val, memory_order_acq_rel);\n"
"}\n"
"static inline int64_t alien_atomic_add_i64(int64_t *addr, int64_t val) {\n"
"    _Atomic uint64_t *ap = (_Atomic uint64_t *)(void *)addr;\n"
"    return (int64_t)atomic_fetch_add_explicit(ap, (uint64_t)val, memory_order_acq_rel);\n"
"}\n"
"static inline uint64_t alien_atomic_add_u64(uint64_t *addr, uint64_t val) {\n"
"    _Atomic uint64_t *ap = (_Atomic uint64_t *)(void *)addr;\n"
"    return atomic_fetch_add_explicit(ap, val, memory_order_acq_rel);\n"
"}\n"
"static inline int32_t alien_sar_i32(int32_t x, uint32_t sh) {\n"
"    uint32_t s = sh & 31u;\n"
"    if (s == 0u) return x;\n"
"    uint32_t ux = (uint32_t)x;\n"
"    uint32_t res = (ux >> s) | ((x < 0) ? (~0u << (32u - s)) : 0u);\n"
"    return (int32_t)res;\n"
"}\n"
"static inline int64_t alien_sar_i64(int64_t x, uint32_t sh) {\n"
"    uint32_t s = sh & 63u;\n"
"    if (s == 0u) return x;\n"
"    uint64_t ux = (uint64_t)x;\n"
"    uint64_t res = (ux >> s) | ((x < 0) ? (~0ull << (64u - s)) : 0ull);\n"
"    return (int64_t)res;\n"
"}\n\n";

/* Shared -Wformat-checked error-reporting helper across runtime headers (exact strcpy + vsnprintf + return false). */
#if defined(__GNUC__) || defined(__clang__)
__attribute__((format(printf, 5, 6)))
#endif
static inline bool rt_op_errf(char *errcode, char *errbuf, size_t errsz,
                              const char *code, const char *fmt, ...) {
    if (errcode && code) strcpy(errcode, code);
    if (errbuf && errsz > 0) {
        va_list ap;
        va_start(ap, fmt);
        vsnprintf(errbuf, errsz, fmt, ap);
        va_end(ap);
    }
    return false;
}

/* Shared 40-byte slot descriptor passed to Wave 5A freestanding Alien-S planning leaves. */
typedef struct {
    int64_t present, dtype, numel;
    uint64_t ptr, nbytes;
} W5aSlot;
_Static_assert(sizeof(W5aSlot) == 40 && offsetof(W5aSlot, dtype) == 8 && offsetof(W5aSlot, numel) == 16 &&
               offsetof(W5aSlot, ptr) == 24 && offsetof(W5aSlot, nbytes) == 32, "W5aSlot ABI");

/* Shared Wave 4C freestanding Typed Alien-S C-ABI request/slot/plan descriptors (single canonical definition). */
typedef struct { uint64_t dev_ptr, nbytes; int64_t numel; uint32_t dtype, flags; } W4cSlot;
typedef struct { uint64_t op; int64_t p[15]; } W4cReq;
typedef struct { uint64_t gx, gy, gz, bx, by, smem, fn, flags, v[4]; } W4cPlan;
_Static_assert(sizeof(W4cSlot) == 32 && offsetof(W4cSlot, dev_ptr) == 0 && offsetof(W4cSlot, nbytes) == 8 &&
               offsetof(W4cSlot, numel) == 16 && offsetof(W4cSlot, dtype) == 24 && offsetof(W4cSlot, flags) == 28, "W4cSlot");
_Static_assert(sizeof(W4cReq) == 128 && offsetof(W4cReq, op) == 0 && offsetof(W4cReq, p) == 8, "W4cReq");
_Static_assert(sizeof(W4cPlan) == 96 && offsetof(W4cPlan, gx) == 0 && offsetof(W4cPlan, gy) == 8 &&
               offsetof(W4cPlan, gz) == 16 && offsetof(W4cPlan, bx) == 24 && offsetof(W4cPlan, by) == 32 &&
               offsetof(W4cPlan, smem) == 40 && offsetof(W4cPlan, fn) == 48 && offsetof(W4cPlan, flags) == 56 &&
               offsetof(W4cPlan, v) == 64, "W4cPlan");
_Static_assert(DT_F32 == 0 && DT_I32 == 2 && DT_U32 == 3 && DT_I64 == 4 && DT_F16 == 7 && DT_BF16 == 8 && DT_U8 == 9, "RtDtype");
static inline W4cSlot w4c_pack_slot(const RtSlot *s, bool tag) {
    if (!s) return (W4cSlot){0, 0, 0, 0, 0};
    return (W4cSlot){(uint64_t)s->dev_ptr, (uint64_t)s->nbytes, (int64_t)s->numel, (uint32_t)s->dtype,
                     1u | ((s->is_cuda && s->dev_ptr) ? 2u : 0u) | (tag ? 4u : 0u)};
}

#endif /* ALIEN_ML_RT_COMMON_H */

/* Forward declarations shared between modules, defined in alien_ml_rt.c and rt_cuda_streams.h.
 * GCC reports "declared static but never defined" at end of TU regardless of attributes or
 * pragmas, so a harness that includes only this header (directly from its main file, include
 * level 1) skips them. Any nested include (alien_ml_rt.c, rt_interact_ops.h, ...) emits them exactly
 * once, even when this header was already included directly. A harness that includes this header
 * directly and then a header that calls these without including rt_common.h itself (rt_gemm.h,
 * rt_ops.h, ...) must either define its own stubs first or define RT_COMMON_WANT_FWD_DECLS. */
#if !defined(ALIEN_ML_RT_COMMON_FWD_H) && \
    (defined(RT_COMMON_WANT_FWD_DECLS) || !defined(__INCLUDE_LEVEL__) || __INCLUDE_LEVEL__ > 1)
#define ALIEN_ML_RT_COMMON_FWD_H
static int rt_alloc_slot_ex(RtState *st, RtDtype dt, int64_t numel, bool zero_init,
                            uint64_t *out_h, char *errbuf, size_t errsz);
static int rt_alloc_slot(RtState *st, RtDtype dt, int64_t numel, uint64_t *out_h, char *errbuf, size_t errsz);
static void rt_free_slot_idx(RtState *st, int slot);
static bool rt_read_file_all(int dirfd, const char *name, uint8_t **out_buf, size_t *out_len);
static bool rt_write_file_all(int fd, const void *buf, size_t len);
static void rt_cuda_streams_sync_comm(RtState *st);
static void rt_cuda_streams_shutdown(RtState *st);
#endif /* ALIEN_ML_RT_COMMON_FWD_H */

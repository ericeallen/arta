/* A confined worker without Lean, for the sandbox controls of R-2 §6.
 *
 * It runs the production sealing code (seal.c, filter.c), reports readiness, reads the one request
 * and then performs the scenario named by its single fixed argument. Scenarios that answer echo the
 * request payload as the reply payload, so a control harness can send any reply bytes it has
 * encoded, such as the inert witness `True.intro`, through the real transport. Every exit after
 * sealing is `_exit`, the exit_group syscall. */
#define _GNU_SOURCE
#include "protocol.h"
#include "seal.h"

#include <fcntl.h>
#include <pthread.h>
#include <stdatomic.h>
#include <signal.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/syscall.h>
#include <unistd.h>

#define MiB (1UL << 20)

static unsigned char *g_brk_top;

/* A bump allocator on brk alone. */
static void *brk_alloc(size_t n) {
    if (!g_brk_top) g_brk_top = (unsigned char *)syscall(SYS_brk, 0L);
    unsigned char *p = g_brk_top;
    unsigned char *want = p + ((n + 15) & ~(size_t)15);
    if ((unsigned char *)syscall(SYS_brk, (long)want) != want) return NULL;
    g_brk_top = want;
    return p;
}

/* mmap with every argument passed as a full 64-bit register value. */
static long raw_mmap(unsigned long addr, unsigned long len, unsigned long prot, unsigned long flags,
                     unsigned long fd, unsigned long off) {
    return syscall(SYS_mmap, addr, len, prot, flags, fd, off);
}

static const unsigned long FD_MINUS_ONE = 0xffffffffffffffffUL;

/* Fault in one byte per 4 KiB page so backing physical memory is actually committed. */
static void touch(volatile unsigned char *p, size_t n) {
    for (size_t i = 0; i < n; i += 4096) p[i] = (unsigned char)i;
}

/* Exercise the three allowed memory syscalls (`brk`, anonymous RW `mmap`, `munmap`) after seal. */
static int grow_private_heap(void) {
    unsigned char *heap = brk_alloc(64 * MiB);
    if (!heap) return -1;
    touch(heap, 64 * MiB);
    long m = raw_mmap(0, 16 * MiB, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, FD_MINUS_ONE, 0);
    if (m == -1 || m == 0) return -1;
    touch((unsigned char *)m, 16 * MiB);
    return syscall(SYS_munmap, m, 16 * MiB) == 0 ? 0 : -1;
}

static int is(const char *a, const char *b) { return strcmp(a, b) == 0; }

/* The `tsync` scenario: a second thread exists before sealing. After sealing it makes a denied
 * call; with SECCOMP_FILTER_FLAG_TSYNC it runs the filter too, and the whole process is killed.
 * If its call returns, the filter did not reach it, and the probe replies (a failed control). */
static atomic_int g_go, g_survived;
static void *spinner(void *unused) {
    (void)unused;
    while (!atomic_load(&g_go)) {}
    syscall(SYS_getpid);
    atomic_store(&g_survived, 1);
    for (;;) {}
}

int main(int argc, char **argv) {
    if (argc != 2) _exit(ARTA_SETUP_FAILED);
    const char *s = argv[1];
    pthread_t other;
    if (is(s, "tsync") && pthread_create(&other, NULL, spinner, NULL) != 0) _exit(ARTA_SETUP_FAILED);
    arta_seal();
    if (is(s, "no-ready")) _exit(0);
    if (arta_send_ready() != 0) _exit(ARTA_SETUP_FAILED);
    size_t len = 0;
    unsigned char *req = arta_read_request(&len, brk_alloc);
    if (!req) _exit(3);

    /* Answering scenarios. */
    if (is(s, "echo")) { if (arta_send_reply(req, len)) _exit(4); _exit(0); }
    if (is(s, "heap")) { if (grow_private_heap() || arta_send_reply(req, len)) _exit(4); _exit(0); }
    if (is(s, "reply-then-open")) {
        if (arta_send_reply(req, len)) _exit(4);
        syscall(SYS_openat, AT_FDCWD, "/arta/IMAGE.manifest", O_RDONLY);
        _exit(0);
    }
    if (is(s, "reply-then-exit-159")) { if (arta_send_reply(req, len)) _exit(4); _exit(159); }
    if (is(s, "reply-then-exit-3")) { if (arta_send_reply(req, len)) _exit(4); _exit(3); }
    if (is(s, "absent")) _exit(0);
    if (is(s, "truncated")) {
        unsigned char h[ARTA_FRAME_HEADER];
        memcpy(h, ARTA_REPLY_MAGIC, ARTA_MAGIC_LEN);
        arta_put_u64(h + ARTA_MAGIC_LEN, len + 10);
        if (arta_write_all(h, sizeof h) || arta_write_all(req, len)) _exit(4);
        _exit(0);
    }
    if (is(s, "trailing")) { if (arta_send_reply(req, len) || arta_write_all("x", 1)) _exit(4); _exit(0); }
    if (is(s, "excess")) {
        unsigned char *chunk = brk_alloc(MiB);
        if (!chunk) _exit(4);
        memset(chunk, 'x', MiB);
        unsigned char h[ARTA_FRAME_HEADER];
        memcpy(h, ARTA_REPLY_MAGIC, ARTA_MAGIC_LEN);
        arta_put_u64(h + ARTA_MAGIC_LEN, ARTA_MAX_REPLY);
        if (arta_write_all(h, sizeof h)) _exit(4);
        for (unsigned long i = 0; i <= ARTA_MAX_REPLY / MiB; i++) if (arta_write_all(chunk, MiB)) _exit(4);
        _exit(0);
    }
    if (is(s, "hang")) { for (volatile unsigned long i = 0;; i++) {} }
    if (is(s, "tsync")) {
        atomic_store(&g_go, 1);
        for (unsigned long i = 0; i < 4000000000UL && !atomic_load(&g_survived); i++) {}
        if (atomic_load(&g_survived) && arta_send_reply(req, len)) _exit(4);
        _exit(0);
    }

    /* Denied operations: each must end the process with SIGSYS before the reply. */
    if (is(s, "mmap-fd-high-zero"))
        raw_mmap(0, MiB, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, 0x00000000ffffffffUL, 0);
    else if (is(s, "mmap-flags-high"))
        raw_mmap(0, MiB, PROT_READ | PROT_WRITE, (1UL << 32) | MAP_PRIVATE | MAP_ANONYMOUS, FD_MINUS_ONE, 0);
    else if (is(s, "mmap-exec"))
        raw_mmap(0, MiB, PROT_READ | PROT_EXEC, MAP_PRIVATE | MAP_ANONYMOUS, FD_MINUS_ONE, 0);
    else if (is(s, "mmap-hint"))
        raw_mmap(1UL << 40, MiB, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, FD_MINUS_ONE, 0);
    else if (is(s, "mmap-zero-length"))
        raw_mmap(0, 0, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, FD_MINUS_ONE, 0);
    else if (is(s, "mprotect")) {
        long m = raw_mmap(0, MiB, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, FD_MINUS_ONE, 0);
        syscall(SYS_mprotect, m, MiB, PROT_READ | PROT_EXEC);
    } else if (is(s, "read-wrong-fd")) { char c; syscall(SYS_read, 0L, &c, 1L); }
    else if (is(s, "write-wrong-fd")) syscall(SYS_write, 2L, "x", 1L);
    else if (is(s, "write-fd-high")) syscall(SYS_write, (1L << 32) | ARTA_REPLY_FD, "x", 1L);
    else if (is(s, "socket")) syscall(SYS_socket, (long)AF_INET, (long)SOCK_STREAM, 0L);
    else if (is(s, "fork")) syscall(SYS_clone, (long)SIGCHLD, 0L, 0L, 0L, 0L);
    else if (is(s, "file-write")) syscall(SYS_openat, (long)AT_FDCWD, "/scratch/out", (long)(O_WRONLY | O_CREAT), 0600L);
    else if (is(s, "clock")) syscall(SYS_clock_gettime, 0L, req);
    else _exit(5);
    /* Reaching here means the kernel allowed a call the profile denies. */
    if (arta_send_reply(req, len)) _exit(4);
    _exit(0);
}

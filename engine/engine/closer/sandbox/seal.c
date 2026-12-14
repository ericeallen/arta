/* Worker sealing and post-seal framed pipe I/O.
 *
 * `arta_seal` locks the process down before any request byte is read: it verifies that fd 3 and
 * fd 4 are read-only and write-only pipes, drops the working directory to `/`, closes every other
 * descriptor via `close_range`, marks the process nondumpable, clears `READ_IMPLIES_EXEC` so
 * anonymous RW `mmap` pages cannot execute, and installs the TSYNC seven-syscall seccomp filter.
 * Any failure exits immediately with `ARTA_SETUP_FAILED` (125).
 *
 * After sealing, `arta_send_ready`, `arta_read_request`, and `arta_send_reply` use only `read(3)`
 * and `write(4)`, enforcing `ARTA_MAX_REQUEST` and exact EOF after a single request frame. */
#define _GNU_SOURCE
#include "seal.h"

#include "filter.h"
#include "protocol.h"

#include <errno.h>
#include <fcntl.h>
#include <string.h>
#include <sys/personality.h>
#include <sys/prctl.h>
#include <sys/syscall.h>
#include <unistd.h>

static void setup_failed(void) { _exit(ARTA_SETUP_FAILED); }

/* A pipe end: open with exactly `mode`, and not seekable (ESPIPE). */
static void require_pipe(int fd, int mode) {
    int flags = fcntl(fd, F_GETFL);
    if (flags < 0 || (flags & O_ACCMODE) != mode) setup_failed();
    errno = 0;
    if (lseek(fd, 0, SEEK_CUR) != -1 || errno != ESPIPE) setup_failed();
}

void arta_seal(void) {
    require_pipe(ARTA_REQUEST_FD, O_RDONLY);
    require_pipe(ARTA_REPLY_FD, O_WRONLY);
    if (chdir("/") != 0) setup_failed();
    if (syscall(SYS_close_range, 0U, 2U, 0) != 0 || syscall(SYS_close_range, 5U, ~0U, 0) != 0) setup_failed();
    if (prctl(PR_SET_DUMPABLE, 0L, 0L, 0L, 0L) != 0) setup_failed();
    int persona = personality(0xffffffff);
    if (persona == -1) setup_failed();
    if ((persona & READ_IMPLIES_EXEC) && personality((unsigned long)(persona & ~READ_IMPLIES_EXEC)) == -1) setup_failed();
    if (personality(0xffffffff) & READ_IMPLIES_EXEC) setup_failed();
    if (arta_filter_install() != 0) setup_failed();
}

int arta_write_all(const void *p, size_t n) {
    const unsigned char *c = p;
    while (n > 0) {
        ssize_t w = write(ARTA_REPLY_FD, c, n);
        if (w < 0 && errno == EINTR) continue;
        if (w <= 0) return -1;
        c += w;
        n -= (size_t)w;
    }
    return 0;
}

/* Read `n` bytes from fd 3 into `p`, retrying EINTR and failing on short read or error. */
static int read_exact(void *p, size_t n) {
    unsigned char *c = p;
    while (n > 0) {
        ssize_t r = read(ARTA_REQUEST_FD, c, n);
        if (r < 0 && errno == EINTR) continue;
        if (r <= 0) return -1;
        c += r;
        n -= (size_t)r;
    }
    return 0;
}

int arta_send_ready(void) { return arta_write_all(ARTA_READY, ARTA_MAGIC_LEN); }

void *arta_read_request(size_t *len, void *(*alloc)(size_t)) {
    unsigned char header[ARTA_FRAME_HEADER];
    if (read_exact(header, sizeof header) != 0 || memcmp(header, ARTA_REQUEST_MAGIC, ARTA_MAGIC_LEN) != 0) return NULL;
    uint64_t n = arta_get_u64(header + ARTA_MAGIC_LEN);
    if (n > ARTA_MAX_REQUEST) return NULL;
    unsigned char *payload = alloc((size_t)n + 1);
    if (!payload || read_exact(payload, (size_t)n) != 0) return NULL;
    unsigned char extra;
    for (;;) { /* exactly one frame, then EOF */
        ssize_t r = read(ARTA_REQUEST_FD, &extra, 1);
        if (r < 0 && errno == EINTR) continue;
        if (r != 0) return NULL;
        break;
    }
    *len = (size_t)n;
    return payload;
}

int arta_send_reply(const void *payload, size_t len) {
    unsigned char header[ARTA_FRAME_HEADER];
    memcpy(header, ARTA_REPLY_MAGIC, ARTA_MAGIC_LEN);
    arta_put_u64(header + ARTA_MAGIC_LEN, len);
    return arta_write_all(header, sizeof header) == 0 && arta_write_all(payload, len) == 0 ? 0 : -1;
}

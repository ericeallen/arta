/* The Linux closer launcher of R-2 §3: one fresh, confined worker per call.
 *
 *   arta-launch [--container] --image DIR --image-digest HEX --program NAME [--arg WORD]
 *               --request FILE|- --reply FILE|- [--deadline-ms N]
 *
 * The launcher checks the installed image against its digest, starts the fixed wait supervisor as
 * the command of `bwrap --unshare-pid --json-status-fd`, waits for the worker's readiness, sends one
 * length-framed request, bounds and drains the reply, and accounts for completion: the JSON start
 * record and final exit code, the wait supervisor's tagged record, EOF on every channel, the normal
 * exit of bubblewrap, and an empty process group. It prints a line-oriented report and exits
 *   0  a complete transport: exact reply frame, EOF, Exited(0), consistent statuses, clean teardown
 *   2  no verdict, with every observed cause listed
 * It never interprets the reply payload; the trusted verifier does.
 *
 * One deadline from the start (--deadline-ms, 120 s by default) covers the image check, the
 * request, the worker and the reply. The teardown and the reply's write end by GRACE_MS after it,
 * and the report's write GRACE_MS after that, so the launcher exits within the deadline and
 * GRACE_MS with responsive output and within the deadline and twice GRACE_MS on the dispatcher's
 * pipes. This assumes a single reader per input and writer per output. Racing readers or writers,
 * stopped terminals and host failures reported by exit 64 are outside that bound. SIGINT, SIGTERM
 * and SIGHUP cancel the call through delivery of the reply.
 *
 * With --container it is the trusted guest supervisor of the macOS path (§3, "On macOS"): the
 * pinned container already supplies the private namespaces, the read-only root with the image at
 * /arta, the nonroot identity, the empty capability sets, no_new_privs and the noexec scratch, so
 * the wait supervisor runs directly as the launcher's child, in its own process group, and the
 * completion evidence is its tagged record checked against its observed exit status. The same
 * bootstrap installs the same filter. `-` reads the request from stdin and writes the reply
 * payload to stdout; the report then goes to stderr. */
#define _GNU_SOURCE
#include "protocol.h"
#include "sha256.h"

#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <linux/openat2.h>
#include <poll.h>
#include <signal.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/prctl.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#define BWRAP "/usr/bin/bwrap"
#define SANDBOX_ID "65534"
#define CPU_SECONDS "600"
#define ADDRESS_SPACE "68719476736" /* 64 GiB of address space: the pinned data is mapped, not read */
#define SCRATCH_BYTES "16777216"
#define MAX_DIAGNOSTIC 65536
#define MAX_STATUS 4096
#define GRACE_MS 10000

/* ---------- report ---------- */

/* The report is built in memory and written once, at the end, under a bound of its own: a report
 * written through stdio could block forever in its final flush on a pipe nobody reads. */
static FILE *g_report;
static char *g_report_text;
static size_t g_report_len;

__attribute__((format(printf, 1, 2))) static void report(const char *format, ...) {
    va_list args;
    va_start(args, format);
    vfprintf(g_report, format, args);
    va_end(args);
}

#define MAX_CAUSES 32
static const char *g_causes[MAX_CAUSES];
static int g_cause_count;

/* Record a distinct failure cause in the report (capped at MAX_CAUSES). */
static void cause(const char *c) {
    for (int i = 0; i < g_cause_count; i++)
        if (strcmp(g_causes[i], c) == 0) return;
    if (g_cause_count < MAX_CAUSES) g_causes[g_cause_count++] = c;
}

static void usage(void) {
    fprintf(stderr, "usage: arta-launch [--container] --image DIR --image-digest HEX --program NAME [--arg WORD]\n"
                    "                   --request FILE|- --reply FILE|- [--deadline-ms N]\n");
    exit(64);
}

/* ---------- waits ---------- */

static int g_signal_pipe[2] = {-1, -1};

/* Self-pipe signal handler: write one byte to wake the `poll` loop safely from async signals. */
static void on_signal(int sig) {
    unsigned char b = (unsigned char)sig;
    int saved = errno;
    (void)!write(g_signal_pipe[1], &b, 1);
    errno = saved;
}

static long long now_ms(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (long long)t.tv_sec * 1000 + t.tv_nsec / 1000000;
}

/* Even the largest command-line timeout denotes an end in the future. */
static long long after_ms(long long start, long long duration) {
    return duration > LLONG_MAX - start ? LLONG_MAX : start + duration;
}

/* How a wait ended: what it waited for is ready (an error or EOF included), its end came, a signal
 * cancelled the call, or the wait itself failed. */
enum wait_end { WAIT_READY, WAIT_DEADLINE, WAIT_CANCELLED, WAIT_FAILED };

/* Consumes a byte the signal handler wrote, if there is one, and records the cancellation. */
static int take_signal(void) {
    unsigned char b;
    if (read(g_signal_pipe[0], &b, 1) != 1) return 0;
    cause("cancelled");
    return 1;
}

/* Waits until `fd` has one of `events` (any revents counts, so EOF and errors are seen), until the
 * monotonic time `until`, or, when `cancellable`, until a signal. A negative `fd` waits for the time
 * or a signal alone. The end also applies to a peer that stays continuously ready. Records
 * `cause cancelled`; the caller records what a deadline means. */
static enum wait_end wait_for(int fd, short events, long long until, int cancellable) {
    for (;;) {
        struct pollfd p[2] = {{fd, events, 0}, {g_signal_pipe[0], POLLIN, 0}};
        long long left = until - now_ms();
        if (left <= 0) return WAIT_DEADLINE;
        int r = poll(p, cancellable ? 2 : 1, left > INT_MAX ? INT_MAX : (int)left);
        if (r < 0 && errno == EINTR) continue;
        if (r < 0) return WAIT_FAILED;
        if (cancellable && (p[1].revents & POLLIN) && take_signal()) return WAIT_CANCELLED;
        if (now_ms() >= until) return WAIT_DEADLINE;
        if (p[0].revents) return WAIT_READY;
    }
}

/* Whether the call must stop now, without waiting: its end has passed (DEADLINE, recorded as
 * `cause deadline`) or a signal came (CANCELLED); READY otherwise. */
static enum wait_end check_stop(long long until) {
    if (take_signal()) return WAIT_CANCELLED;
    if (now_ms() >= until) { cause("deadline"); return WAIT_DEADLINE; }
    return WAIT_READY;
}

/* Writes all of `p` to `fd`, at most PIPE_BUF bytes at a time and only after `poll` says the
 * descriptor is writable, so that no write blocks on a pipe even when the description is blocking
 * and not ours: a pipe that polls writable has a free slot, and a write of at most PIPE_BUF bytes
 * fits in it when this is the only writer. */
static enum wait_end write_until(int fd, const unsigned char *p, size_t n, long long until, int cancellable) {
    while (n > 0) {
        enum wait_end w = wait_for(fd, POLLOUT, until, cancellable);
        if (w != WAIT_READY) return w;
        ssize_t k = write(fd, p, n < (size_t)PIPE_BUF ? n : (size_t)PIPE_BUF);
        if (k < 0 && (errno == EAGAIN || errno == EINTR)) continue;
        if (k <= 0) return WAIT_FAILED;
        p += k;
        n -= (size_t)k;
    }
    return WAIT_READY;
}

/* ---------- image check ---------- */

/* Stream `fd` through SHA-256 and format the 64-character lowercase hex digest into `out`. Returns
 * -2, with the stop's cause recorded, when the call must stop before the file's end. */
static int hex_digest_of_fd(int fd, char out[65], long long until) {
    struct arta_sha256 s;
    arta_sha256_init(&s);
    unsigned char buf[1 << 16];
    for (;;) {
        if (check_stop(until) != WAIT_READY) return -2;
        ssize_t r = read(fd, buf, sizeof buf);
        if (r < 0 && errno == EINTR) continue;
        if (r < 0) return -1;
        if (r == 0) break;
        arta_sha256_update(&s, buf, (size_t)r);
    }
    unsigned char d[32];
    arta_sha256_final(&s, d);
    for (int i = 0; i < 32; i++) sprintf(out + 2 * i, "%02x", d[i]);
    return 0;
}

static int digest_of_regular_file(int dirfd, const char *rel, char out[65], long long until) {
    /* Resolve beneath the image directory with no symbolic link at any component, not only the
     * last (O_NOFOLLOW alone). A kernel without openat2 fails the check: no verdict. O_NONBLOCK, so
     * that a FIFO is opened at once and then refused as not a regular file, not waited on. */
    struct open_how how = {.flags = O_RDONLY | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK,
                           .resolve = RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS | RESOLVE_NO_MAGICLINKS};
    int fd = (int)syscall(SYS_openat2, dirfd, rel, &how, sizeof how);
    if (fd < 0) return -1;
    struct stat st;
    int r = fstat(fd, &st) == 0 && S_ISREG(st.st_mode) ? hex_digest_of_fd(fd, out, until) : -1;
    close(fd);
    return r;
}

/* Reject empty, absolute, or `.`/`..` path components in IMAGE.manifest entries. */
static int safe_relative(const char *p) {
    if (*p == '\0' || *p == '/') return 0;
    for (const char *s = p; *s; s++)
        if ((s == p || s[-1] == '/') && s[0] == '.' && (s[1] == '/' || s[1] == '\0' || (s[1] == '.' && (s[2] == '/' || s[2] == '\0'))))
            return 0;
    return 1;
}

/* IMAGE.manifest lists "<sha256>  <relative path>" for every executable, library and data
 * manifest the sandbox may see. Its own digest is the image digest. Returns 0 when the image
 * matches, -1 with the mismatch recorded, and -2 when the call had to stop first (by `until` or a
 * signal), which records no mismatch. */
static int check_image(const char *dir, const char *digest, const char *program, long long until) {
    int dirfd = open(dir, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    if (dirfd < 0) return -1;
    char actual[65];
    int r = digest_of_regular_file(dirfd, "IMAGE.manifest", actual, until);
    if (r == -2) { close(dirfd); return -2; }
    int ok = r == 0 && strcmp(actual, digest) == 0;
    if (!ok) { close(dirfd); cause("image-digest-mismatch"); return -1; }
    struct open_how how = {.flags = O_RDONLY | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK,
                           .resolve = RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS | RESOLVE_NO_MAGICLINKS};
    int fd = (int)syscall(SYS_openat2, dirfd, "IMAGE.manifest", &how, sizeof how);
    FILE *m = fd >= 0 ? fdopen(fd, "r") : NULL;
    if (!m) { close(dirfd); return -1; }
    char line[PATH_MAX + 80];
    int saw_wait = 0, saw_program = 0;
    char want_program[PATH_MAX];
    snprintf(want_program, sizeof want_program, "bin/%s", program);
    while (fgets(line, sizeof line, m)) {
        size_t n = strlen(line);
        if (n == 0 || line[n - 1] != '\n') { ok = 0; break; }
        line[n - 1] = '\0';
        if (n < 68 || line[64] != ' ' || line[65] != ' ' || !safe_relative(line + 66)) { ok = 0; break; }
        line[64] = '\0';
        const char *rel = line + 66;
        r = digest_of_regular_file(dirfd, rel, actual, until);
        if (r == -2) break;
        if (r != 0 || strcmp(actual, line) != 0) { ok = 0; break; }
        saw_wait |= strcmp(rel, "bin/arta-wait") == 0;
        saw_program |= strcmp(rel, want_program) == 0;
    }
    fclose(m);
    close(dirfd);
    if (r == -2) return -2;
    if (!ok || !saw_wait || !saw_program) { cause("image-content-mismatch"); return -1; }
    return 0;
}

/* ---------- bubblewrap status ---------- */

struct json_status { int docs; long long child_pid; long long exit_code; int well_formed; };

/* bwrap writes flat objects of string keys and integer values, one per line. Accept exactly two:
 * a start record holding "child-pid" (and namespace identifiers), then {"exit-code": N}. */
static struct json_status parse_status(const char *s, size_t n) {
    struct json_status r = {0, -1, -1, 1};
    size_t i = 0;
#define WS() while (i < n && (s[i] == ' ' || s[i] == '\n' || s[i] == '\t' || s[i] == '\r')) i++
    for (;;) {
        WS();
        if (i == n) break;
        if (s[i++] != '{') { r.well_formed = 0; return r; }
        int keys = 0, saw_child = 0, saw_exit = 0;
        WS();
        if (i < n && s[i] == '}') { r.well_formed = 0; return r; }
        for (;;) {
            WS();
            if (i >= n || s[i++] != '"') { r.well_formed = 0; return r; }
            size_t k = i;
            while (i < n && s[i] != '"' && s[i] != '\\') i++;
            if (i >= n || s[i] != '"') { r.well_formed = 0; return r; }
            size_t klen = i++ - k;
            WS();
            if (i >= n || s[i++] != ':') { r.well_formed = 0; return r; }
            WS();
            int neg = 0;
            if (i < n && s[i] == '-') { neg = 1; i++; }
            if (i >= n || s[i] < '0' || s[i] > '9') { r.well_formed = 0; return r; }
            long long v = 0;
            while (i < n && s[i] >= '0' && s[i] <= '9') {
                if (v > (LLONG_MAX - 9) / 10) { r.well_formed = 0; return r; }
                v = v * 10 + (s[i++] - '0');
            }
            if (neg) v = -v;
            keys++;
            if (klen == 9 && memcmp(s + k, "child-pid", 9) == 0) { saw_child = 1; r.child_pid = v; }
            else if (klen == 9 && memcmp(s + k, "exit-code", 9) == 0) { saw_exit = 1; r.exit_code = v; }
            else if (!(klen > 10 && memcmp(s + k + klen - 10, "-namespace", 10) == 0)) { r.well_formed = 0; return r; }
            WS();
            if (i < n && s[i] == ',') { i++; continue; }
            if (i < n && s[i] == '}') { i++; break; }
            r.well_formed = 0;
            return r;
        }
        r.docs++;
        if (r.docs == 1 && !(saw_child && !saw_exit)) r.well_formed = 0;
        if (r.docs == 2 && !(saw_exit && keys == 1)) r.well_formed = 0;
        if (r.docs > 2) r.well_formed = 0;
    }
#undef WS
    if (r.docs != 2) r.well_formed = 0;
    return r;
}

/* ---------- process control ---------- */

static void make_pipe(int p[2]) {
    if (pipe2(p, O_CLOEXEC) != 0) { perror("arta-launch: pipe"); exit(64); }
}

/* Moves `fd` to `target` in the child, clearing close-on-exec. */
static void place(int fd, int target) {
    if (fd == target) {
        int flags = fcntl(fd, F_GETFD);
        if (flags < 0 || fcntl(fd, F_SETFD, flags & ~FD_CLOEXEC) != 0) _exit(127);
    } else if (dup2(fd, target) != target) {
        _exit(127);
    }
}

struct buffer { unsigned char *data; size_t len, cap, limit; int overflow, eof; };

static void buffer_init(struct buffer *b, size_t limit) {
    b->data = NULL; b->len = b->cap = 0; b->limit = limit; b->overflow = 0; b->eof = 0;
}

/* Reads what is available. Returns 0 to keep the descriptor, 1 at EOF or error. Bytes beyond
 * `limit` set `overflow` and are discarded. */
static int drain(int fd, struct buffer *b) {
    unsigned char tmp[1 << 16];
    ssize_t r = read(fd, tmp, sizeof tmp);
    if (r < 0 && (errno == EINTR || errno == EAGAIN)) return 0;
    if (r <= 0) { b->eof = 1; return 1; }
    size_t room = b->limit - b->len;
    size_t keep = (size_t)r < room ? (size_t)r : room;
    if ((size_t)r > room) b->overflow = 1;
    if (keep > 0) {
        if (b->len + keep > b->cap) {
            size_t cap = b->cap ? b->cap : 4096;
            while (cap < b->len + keep) cap *= 2;
            if (cap > b->limit) cap = b->limit;
            unsigned char *d = realloc(b->data, cap);
            if (!d) { perror("arta-launch: memory"); exit(64); }
            b->data = d; b->cap = cap;
        }
        memcpy(b->data + b->len, tmp, keep);
        b->len += keep;
    }
    return 0;
}

static int g_reply_out = -1; /* the original stdout when the reply goes there */

/* Read the request payload from stdin (`-`) or `path` until EOF, `until`, or a signal, failing with
 * `request-too-large` if it exceeds `ARTA_MAX_REQUEST`. Stdin is read as it is, its flags untouched
 * (its description may be shared); a FILE is opened O_NONBLOCK, so a FIFO without a writer opens at
 * once, and Linux holds back POLLHUP on it until a writer has come, so the wait is for the writer. */
static unsigned char *read_request(const char *path, size_t *len, long long until) {
    int fd = strcmp(path, "-") == 0 ? STDIN_FILENO : open(path, O_RDONLY | O_CLOEXEC | O_NONBLOCK);
    if (fd < 0) return NULL;
    struct buffer b;
    buffer_init(&b, ARTA_MAX_REQUEST + 1);
    enum wait_end w;
    do {
        w = wait_for(fd, POLLIN, until, 1);
        if (w != WAIT_READY || drain(fd, &b)) break;
    } while (b.len <= ARTA_MAX_REQUEST);
    close(fd);
    if (w == WAIT_DEADLINE) cause("deadline");
    if (w != WAIT_READY) { free(b.data); return NULL; }
    if (b.overflow || b.len > ARTA_MAX_REQUEST) { free(b.data); cause("request-too-large"); return NULL; }
    *len = b.len;
    return b.data ? b.data : calloc(1, 1);
}

/* Opens the reply's destination for writing: the original stdout for `-`; otherwise `path`,
 * O_NONBLOCK, so that a FIFO with no reader fails at once (ENXIO) instead of blocking, and is tried
 * again every 10 ms until `until` or a signal. */
static enum wait_end open_reply(const char *path, long long until, int *fd) {
    for (;;) {
        enum wait_end stop = check_stop(until);
        if (stop != WAIT_READY) return stop;
        if (strcmp(path, "-") == 0) { *fd = g_reply_out; return WAIT_READY; }
        *fd = open(path, O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC | O_NONBLOCK, 0600);
        if (*fd >= 0) return WAIT_READY;
        if (errno == EINTR) continue;
        if (errno != ENXIO) return WAIT_FAILED;
        long long tick = now_ms() + 10;
        enum wait_end w = wait_for(-1, 0, tick < until ? tick : until, 1);
        if (w == WAIT_CANCELLED || w == WAIT_FAILED) return w;
        if (now_ms() >= until) return WAIT_DEADLINE;
    }
}

/* Stops the worker's process group, once: from then on the call only tears down, until at most
 * GRACE_MS from now. `teardown_end` only decreases. */
static void stop_group(pid_t group, int *killed, long long *teardown_end) {
    if (*killed) return;
    *killed = 1;
    kill(-group, SIGKILL);
    long long end = now_ms() + GRACE_MS;
    if (end < *teardown_end) *teardown_end = end;
}

int main(int argc, char **argv) {
    const char *image = NULL, *digest = NULL, *program = NULL, *arg = NULL, *request_path = NULL, *reply_path = NULL;
    long long deadline_ms = 120000;
    int container = argc > 1 && strcmp(argv[1], "--container") == 0;
    for (int i = 1 + container; i < argc; i++) {
        if (i + 1 >= argc) usage();
        const char *k = argv[i], *v = argv[++i];
        if (!strcmp(k, "--image")) image = v;
        else if (!strcmp(k, "--image-digest")) digest = v;
        else if (!strcmp(k, "--program")) program = v;
        else if (!strcmp(k, "--arg")) arg = v;
        else if (!strcmp(k, "--request")) request_path = v;
        else if (!strcmp(k, "--reply")) reply_path = v;
        else if (!strcmp(k, "--deadline-ms")) { char *e; deadline_ms = strtoll(v, &e, 10); if (*e || deadline_ms <= 0) usage(); }
        else usage();
    }
    const long long deadline_at = after_ms(now_ms(), deadline_ms);
    long long teardown_end = after_ms(deadline_at, GRACE_MS);
    if (!image || !digest || !program || !request_path || !reply_path || strlen(digest) != 64) usage();
    if (strchr(program, '/') || (arg && (strlen(arg) > 64 || strspn(arg, "abcdefghijklmnopqrstuvwxyz0123456789-") != strlen(arg)))) usage();
    /* In the container the image is the read-only root's /arta, where the worker's loader looks. */
    if (container && strcmp(image, "/arta") != 0) usage();
    if (strcmp(reply_path, "-") == 0) {
        g_reply_out = fcntl(STDOUT_FILENO, F_DUPFD_CLOEXEC, 10);
        if (g_reply_out < 0 || dup2(STDERR_FILENO, STDOUT_FILENO) < 0) { perror("arta-launch: reply"); return 64; }
    }

    /* Parent loss tears the whole invocation down; orphans of the sandbox are reaped here. */
    if (prctl(PR_SET_PDEATHSIG, SIGKILL, 0L, 0L, 0L) != 0 || prctl(PR_SET_CHILD_SUBREAPER, 1L, 0L, 0L, 0L) != 0) {
        perror("arta-launch: prctl");
        return 64;
    }
    g_report = open_memstream(&g_report_text, &g_report_len);
    if (!g_report) { perror("arta-launch: memory"); return 64; }
    make_pipe(g_signal_pipe);
    /* Both ends nonblocking: the handler must never block, and a reader only takes a byte that is
     * there. */
    if (fcntl(g_signal_pipe[0], F_SETFL, O_NONBLOCK) < 0 ||
        fcntl(g_signal_pipe[1], F_SETFL, O_NONBLOCK) < 0) {
        perror("arta-launch: signal pipe");
        return 64;
    }
    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_handler = on_signal;
    sigaction(SIGTERM, &sa, NULL);
    sigaction(SIGINT, &sa, NULL);
    sigaction(SIGHUP, &sa, NULL);
    signal(SIGPIPE, SIG_IGN);

    report("arta-launch 1\nmode %s\nimage %s\nprogram %s%s%s\n", container ? "container" : "bwrap", digest, program,
           arg ? " " : "", arg ? arg : "");
    size_t request_len = 0;
    unsigned char *request = NULL;
    int launched = 0;
    if (check_image(image, digest, program, deadline_at) != 0) cause("image-check-failed");
    else if (!(request = read_request(request_path, &request_len, deadline_at))) cause("request-unreadable");
    else launched = 1;

    struct buffer reply, record, status, diag;
    buffer_init(&reply, ARTA_MAGIC_LEN + ARTA_FRAME_HEADER + ARTA_MAX_REPLY + 1);
    buffer_init(&record, ARTA_RECORD_LEN + 1);
    buffer_init(&status, MAX_STATUS);
    buffer_init(&diag, MAX_DIAGNOSTIC);
    int ready = 0, delivered = 0, killed = 0, bwrap_reaped = 0, bwrap_status = 0;
    pid_t bwrap = -1;

    if (launched) {
        int req[2], rep[2], rec[2], js[2], err[2];
        make_pipe(req); make_pipe(rep); make_pipe(rec); make_pipe(js); make_pipe(err);
        char wait_path[] = "/arta/bin/arta-wait";
        char program_path[PATH_MAX];
        snprintf(program_path, sizeof program_path, "/arta/bin/%s", program);
        char *bargv[64];
        int n = 0;
#define A(x) bargv[n++] = (char *)(x)
        if (container) {
            A(wait_path); A("--container"); A(CPU_SECONDS); A(ADDRESS_SPACE); A("--"); A(program_path);
            if (arg) A(arg);
        } else {
        A(BWRAP);
        A("--unshare-user"); A("--unshare-ipc"); A("--unshare-pid"); A("--unshare-net"); A("--unshare-uts");
        A("--unshare-cgroup");
        A("--uid"); A(SANDBOX_ID); A("--gid"); A(SANDBOX_ID);
        /* No --disable-userns: it nests the command in a child user namespace, which then cannot
         * remount the scratch. The worker cannot create namespaces: clone and unshare are outside
         * the seven-syscall filter, and the bootstrap and wait supervisor are fixed code. */
        A("--die-with-parent");
        /* Held only by the wait supervisor, to remount the scratch noexec; it drops both before the
         * worker starts and checks that every set is empty. */
        A("--cap-add"); A("CAP_SYS_ADMIN"); A("--cap-add"); A("CAP_SETPCAP");
        A("--clearenv");
        A("--ro-bind"); A(image); A("/arta");
        A("--size"); A(SCRATCH_BYTES); A("--perms"); A("0700"); A("--tmpfs"); A("/scratch");
        A("--chdir"); A("/");
        A("--json-status-fd"); A("6");
        A("--");
        A(wait_path); A(CPU_SECONDS); A(ADDRESS_SPACE); A("--"); A(program_path);
        if (arg) A(arg);
        }
        bargv[n] = NULL;
#undef A
        bwrap = fork();
        if (bwrap < 0) { perror("arta-launch: fork"); return 64; }
        if (bwrap == 0) {
            if (setpgid(0, 0) != 0) _exit(127);
            int devnull = open("/dev/null", O_RDONLY);
            if (devnull < 0) _exit(127);
            /* Lift every source above the targets first so no dup2 clobbers another. */
            int src[6] = {devnull, req[0], rep[1], rec[1], js[1], err[1]};
            for (int i = 0; i < 6; i++) {
                int high = fcntl(src[i], F_DUPFD_CLOEXEC, 64);
                if (high < 0) _exit(127);
                src[i] = high;
            }
            place(src[0], 0); place(src[5], 1); place(src[5], 2);
            place(src[1], ARTA_REQUEST_FD); place(src[2], ARTA_REPLY_FD); place(src[3], ARTA_RECORD_FD);
            place(src[4], 6);
            if (syscall(SYS_close_range, 7, ~0U, 0) != 0) _exit(127);
            char *const envp[] = {NULL};
            execve(bargv[0], bargv, envp);
            _exit(127);
        }
        setpgid(bwrap, bwrap);
        close(req[0]); close(rep[1]); close(rec[1]); close(js[1]); close(err[1]);
        int req_w = req[1], rep_r = rep[0], rec_r = rec[0], js_r = js[0], err_r = err[0];
        fcntl(req_w, F_SETFL, O_NONBLOCK);
        int pidfd = (int)syscall(SYS_pidfd_open, bwrap, 0);
        if (pidfd < 0) { perror("arta-launch: pidfd_open"); kill(-bwrap, SIGKILL); return 64; }

        unsigned char header[ARTA_FRAME_HEADER];
        memcpy(header, ARTA_REQUEST_MAGIC, ARTA_MAGIC_LEN);
        arta_put_u64(header + ARTA_MAGIC_LEN, request_len);
        size_t sent = 0, total = ARTA_FRAME_HEADER + request_len;

        /* Multiplex all pipes, signals (self-pipe), and child exit (`pidfd`) in one `poll` loop.
         * The request frame is sent only after the worker writes `ARTA-RDY` on fd 4; any bad
         * readiness, reply overflow, signal, or deadline kills the whole process group `-bwrap`. */
        for (;;) {
            struct pollfd p[7];
            int k = 0, i_rep = -1, i_rec = -1, i_js = -1, i_err = -1, i_req = -1, i_sig, i_pid = -1;
            if (rep_r >= 0) { p[k] = (struct pollfd){rep_r, POLLIN, 0}; i_rep = k++; }
            if (rec_r >= 0) { p[k] = (struct pollfd){rec_r, POLLIN, 0}; i_rec = k++; }
            if (js_r >= 0) { p[k] = (struct pollfd){js_r, POLLIN, 0}; i_js = k++; }
            if (err_r >= 0) { p[k] = (struct pollfd){err_r, POLLIN, 0}; i_err = k++; }
            if (req_w >= 0 && ready && !killed) { p[k] = (struct pollfd){req_w, POLLOUT, 0}; i_req = k++; }
            p[k] = (struct pollfd){g_signal_pipe[0], POLLIN, 0}; i_sig = k++;
            if (!bwrap_reaped) { p[k] = (struct pollfd){pidfd, POLLIN, 0}; i_pid = k++; }
            if (rep_r < 0 && rec_r < 0 && js_r < 0 && err_r < 0 && bwrap_reaped) break;
            long long left = (killed ? teardown_end : deadline_at) - now_ms();
            if (left <= 0) {
                if (killed) { cause("teardown-timeout"); break; }
                cause("deadline");
                stop_group(bwrap, &killed, &teardown_end);
                continue;
            }
            int r = poll(p, (nfds_t)k, (int)(left > 1000 ? 1000 : left));
            if (r < 0 && errno == EINTR) continue;
            if (r < 0) { perror("arta-launch: poll"); kill(-bwrap, SIGKILL); return 64; }
            if ((p[i_sig].revents & POLLIN) && take_signal()) stop_group(bwrap, &killed, &teardown_end);
            if (i_rep >= 0 && p[i_rep].revents) {
                if (drain(rep_r, &reply)) { close(rep_r); rep_r = -1; }
                if (!ready && reply.len >= ARTA_MAGIC_LEN) {
                    if (memcmp(reply.data, ARTA_READY, ARTA_MAGIC_LEN) == 0) ready = 1;
                    else if (!killed) { cause("bad-readiness"); stop_group(bwrap, &killed, &teardown_end); }
                }
                if (reply.overflow && !killed) { cause("excess-output"); stop_group(bwrap, &killed, &teardown_end); }
            }
            if (i_rec >= 0 && p[i_rec].revents && drain(rec_r, &record)) { close(rec_r); rec_r = -1; }
            if (i_js >= 0 && p[i_js].revents && drain(js_r, &status)) { close(js_r); js_r = -1; }
            if (i_err >= 0 && p[i_err].revents && drain(err_r, &diag)) { close(err_r); err_r = -1; }
            if (i_req >= 0 && p[i_req].revents) {
                if (p[i_req].revents & (POLLERR | POLLHUP)) { close(req_w); req_w = -1; }
                else {
                    const unsigned char *src = sent < ARTA_FRAME_HEADER ? header + sent : request + (sent - ARTA_FRAME_HEADER);
                    size_t want = sent < ARTA_FRAME_HEADER ? ARTA_FRAME_HEADER - sent : total - sent;
                    ssize_t w = write(req_w, src, want);
                    if (w > 0) sent += (size_t)w;
                    else if (w < 0 && errno != EAGAIN && errno != EINTR) { close(req_w); req_w = -1; }
                    if (sent == total) { delivered = 1; close(req_w); req_w = -1; }
                }
            }
            if (i_pid >= 0 && (p[i_pid].revents & POLLIN)) {
                if (waitpid(bwrap, &bwrap_status, WNOHANG) == bwrap) bwrap_reaped = 1;
            }
            /* The worker side has finished: nothing more may arrive, so the request writer closes. */
            if (rep_r < 0 && req_w >= 0) { close(req_w); req_w = -1; }
        }
        if (req_w >= 0) close(req_w);
        if (rep_r >= 0) close(rep_r);
        if (rec_r >= 0) close(rec_r);
        if (js_r >= 0) close(js_r);
        if (err_r >= 0) close(err_r);
        /* After a teardown timeout: one last look, never a blocking wait. */
        if (!bwrap_reaped) {
            kill(-bwrap, SIGKILL);
            if (waitpid(bwrap, &bwrap_status, WNOHANG) == bwrap) bwrap_reaped = 1;
        }
        close(pidfd);
    }

    /* Account for every process of the invocation: reap reparented orphans until the group is empty. */
    const char *cleanup = "not-started";
    if (bwrap > 0) {
        cleanup = "group-not-empty";
        long long until = now_ms() + GRACE_MS;
        if (teardown_end < until) until = teardown_end;
        for (;;) { /* looks at least once, even past the teardown's end */
            while (waitpid(-1, NULL, WNOHANG) > 0) {}
            if (kill(-bwrap, 0) != 0 && errno == ESRCH) { cleanup = "group-empty"; break; }
            long long now = now_ms();
            if (now >= until) break;
            kill(-bwrap, SIGKILL);
            (void)wait_for(-1, 0, now + 20 < until ? now + 20 : until, 1);
        }
        if (strcmp(cleanup, "group-empty") != 0) cause("cleanup-incomplete");
    }

    /* ---------- classification ---------- */
    report("ready %s\n", ready ? "yes" : "no");
    report("request-delivered %s %zu\n", delivered ? "yes" : "no", request_len);
    if (launched && !ready) cause("no-readiness");
    if (launched && ready && !delivered) cause("request-undelivered");

    const char *frame = "absent";
    size_t payload_len = 0;
    const unsigned char *payload = NULL;
    if (reply.overflow) frame = "excess";
    else if (reply.len > ARTA_MAGIC_LEN) {
        size_t body = reply.len - ARTA_MAGIC_LEN;
        const unsigned char *f = reply.data + ARTA_MAGIC_LEN;
        if (body < ARTA_FRAME_HEADER) frame = "truncated";
        else if (memcmp(f, ARTA_REPLY_MAGIC, ARTA_MAGIC_LEN) != 0) frame = "malformed";
        else {
            uint64_t declared = arta_get_u64(f + ARTA_MAGIC_LEN);
            if (declared > ARTA_MAX_REPLY) frame = "excess";
            else if (body - ARTA_FRAME_HEADER < declared) frame = "truncated";
            else if (body - ARTA_FRAME_HEADER > declared) frame = "trailing";
            else { frame = "complete"; payload_len = (size_t)declared; payload = f + ARTA_FRAME_HEADER; }
        }
    }
    if (!reply.eof) cause("reply-no-eof");
    report("reply-frame %s %zu\n", frame, payload_len);
    if (strcmp(frame, "complete") != 0) cause("reply-frame-incomplete");

    int record_ok = record.len == ARTA_RECORD_LEN && !record.overflow && record.eof &&
                    memcmp(record.data, ARTA_RECORD_MAGIC, 4) == 0 && (record.data[4] == 'E' || record.data[4] == 'S') &&
                    record.data[6] == 0 && record.data[7] == 0;
    int record_shell = -1;
    if (record_ok) {
        int v = record.data[5];
        record_shell = record.data[4] == 'E' ? v : 128 + v;
        report("worker-record %s %d\n", record.data[4] == 'E' ? "exited" : "signaled", v);
        if (record.data[4] == 'S') cause(v == SIGSYS ? "worker-signaled-sigsys" : "worker-signaled");
        else if (v != 0) cause(v == 159 ? "worker-exited-159" : "worker-exited-nonzero");
    } else {
        report("worker-record %s\n", record.len == 0 ? "missing" : "malformed");
        cause("wait-record-missing");
    }

    const char *child_name = container ? "wait" : "bwrap";
    struct json_status js = parse_status((const char *)status.data, status.len);
    if (container) {
        /* Nothing writes the status channel in the container; any byte on it is a contradiction. */
        if (status.len != 0 || !status.eof) { report("bwrap-status unexpected\n"); cause("launcher-status-missing"); }
    } else if (js.well_formed && !status.overflow && status.eof)
        report("bwrap-status child-pid %lld exit-code %lld\n", js.child_pid, js.exit_code);
    else { report("bwrap-status incomplete\n"); cause("launcher-status-missing"); }

    if (bwrap_reaped && WIFEXITED(bwrap_status)) report("%s-exit %d\n", child_name, WEXITSTATUS(bwrap_status));
    else if (bwrap_reaped && WIFSIGNALED(bwrap_status)) { report("%s-signaled %d\n", child_name, WTERMSIG(bwrap_status)); cause("launcher-status-missing"); }
    else if (launched) { report("%s-exit unknown\n", child_name); cause("launcher-status-missing"); }

    int consistent = record_ok && bwrap_reaped && WIFEXITED(bwrap_status) &&
                     (container ? WEXITSTATUS(bwrap_status) == record_shell
                                : js.well_formed && WEXITSTATUS(bwrap_status) == js.exit_code && js.exit_code == record_shell);
    report("consistent %s\n", consistent ? "yes" : "no");
    if (launched && !consistent) cause("completion-inconsistent");
    report("cleanup %s\n", cleanup);
    if (diag.len > 0) report("diagnostic-bytes %zu%s\n", diag.len, diag.overflow ? " truncated" : "");

    /* The reply first, within the teardown's end, so that a slow reader of the diagnostics or the
     * report cannot use up its time. */
    int complete = launched && g_cause_count == 0 && consistent && record_shell == 0 && payload != NULL;
    if (complete) {
        int fd = -1;
        enum wait_end w = open_reply(reply_path, teardown_end, &fd);
        if (w == WAIT_READY) w = write_until(fd, payload, payload_len, teardown_end, 1);
        if (fd >= 0 && close(fd) != 0 && w == WAIT_READY) w = WAIT_FAILED;
        if (w == WAIT_DEADLINE) cause("deadline");
        if (w == WAIT_DEADLINE || w == WAIT_FAILED) cause("reply-unwritable");
        complete = w == WAIT_READY;
    }
    for (int i = 0; i < g_cause_count; i++) report("cause %s\n", g_causes[i]);
    report("outcome %s\n", complete ? "complete" : "no-verdict");

    /* Then the diagnostics on stderr and the report on stdout (with `--reply -`, stdout is stderr, and
     * the diagnostics come first, as before), both within one end, not cancellable. An unwritten
     * report gives no verdict. */
    long long report_end = now_ms() + GRACE_MS;
    if (diag.len > 0) (void)write_until(STDERR_FILENO, diag.data, diag.len, report_end, 0);
    int reported = fflush(g_report) == 0 && !ferror(g_report) &&
                   write_until(STDOUT_FILENO, (const unsigned char *)g_report_text, g_report_len, report_end, 0) == WAIT_READY;
    return complete && reported ? 0 : 2;
}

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

#define MAX_CAUSES 32
static const char *g_causes[MAX_CAUSES];
static int g_cause_count;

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

/* ---------- image check ---------- */

static int hex_digest_of_fd(int fd, char out[65]) {
    struct arta_sha256 s;
    arta_sha256_init(&s);
    unsigned char buf[1 << 16];
    for (;;) {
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

static int digest_of_regular_file(int dirfd, const char *rel, char out[65]) {
    /* Resolve beneath the image directory with no symbolic link at any component, not only the
     * last (O_NOFOLLOW alone). A kernel without openat2 fails the check: no verdict. */
    struct open_how how = {.flags = O_RDONLY | O_CLOEXEC | O_NOFOLLOW,
                           .resolve = RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS | RESOLVE_NO_MAGICLINKS};
    int fd = (int)syscall(SYS_openat2, dirfd, rel, &how, sizeof how);
    if (fd < 0) return -1;
    struct stat st;
    int r = fstat(fd, &st) == 0 && S_ISREG(st.st_mode) ? hex_digest_of_fd(fd, out) : -1;
    close(fd);
    return r;
}

static int safe_relative(const char *p) {
    if (*p == '\0' || *p == '/') return 0;
    for (const char *s = p; *s; s++)
        if ((s == p || s[-1] == '/') && s[0] == '.' && (s[1] == '/' || s[1] == '\0' || (s[1] == '.' && (s[2] == '/' || s[2] == '\0'))))
            return 0;
    return 1;
}

/* IMAGE.manifest lists "<sha256>  <relative path>" for every executable, library and data
 * manifest the sandbox may see. Its own digest is the image digest. */
static int check_image(const char *dir, const char *digest, const char *program) {
    int dirfd = open(dir, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    if (dirfd < 0) return -1;
    char actual[65];
    int ok = digest_of_regular_file(dirfd, "IMAGE.manifest", actual) == 0 && strcmp(actual, digest) == 0;
    if (!ok) { close(dirfd); cause("image-digest-mismatch"); return -1; }
    struct open_how how = {.flags = O_RDONLY | O_CLOEXEC | O_NOFOLLOW,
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
        if (digest_of_regular_file(dirfd, rel, actual) != 0 || strcmp(actual, line) != 0) { ok = 0; break; }
        saw_wait |= strcmp(rel, "bin/arta-wait") == 0;
        saw_program |= strcmp(rel, want_program) == 0;
    }
    fclose(m);
    close(dirfd);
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

static int g_signal_pipe[2] = {-1, -1};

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

static unsigned char *read_request(const char *path, size_t *len) {
    int fd = strcmp(path, "-") == 0 ? STDIN_FILENO : open(path, O_RDONLY | O_CLOEXEC);
    if (fd < 0) return NULL;
    struct buffer b;
    buffer_init(&b, ARTA_MAX_REQUEST + 1);
    while (!drain(fd, &b)) {}
    close(fd);
    if (b.overflow || b.len > ARTA_MAX_REQUEST) { free(b.data); cause("request-too-large"); return NULL; }
    *len = b.len;
    return b.data ? b.data : calloc(1, 1);
}

static int write_file(const char *path, const unsigned char *p, size_t n) {
    int fd = strcmp(path, "-") == 0 ? g_reply_out : open(path, O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0600);
    if (fd < 0) return -1;
    while (n > 0) {
        ssize_t w = write(fd, p, n);
        if (w < 0 && errno == EINTR) continue;
        if (w <= 0) { close(fd); return -1; }
        p += w; n -= (size_t)w;
    }
    return close(fd);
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
    make_pipe(g_signal_pipe);
    fcntl(g_signal_pipe[1], F_SETFL, O_NONBLOCK);
    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_handler = on_signal;
    sigaction(SIGTERM, &sa, NULL);
    sigaction(SIGINT, &sa, NULL);
    sigaction(SIGHUP, &sa, NULL);
    signal(SIGPIPE, SIG_IGN);

    printf("arta-launch 1\nmode %s\nimage %s\nprogram %s%s%s\n", container ? "container" : "bwrap", digest, program,
           arg ? " " : "", arg ? arg : "");
    size_t request_len = 0;
    unsigned char *request = NULL;
    int launched = 0;
    if (check_image(image, digest, program) != 0) cause("image-check-failed");
    else if (!(request = read_request(request_path, &request_len))) cause("request-unreadable");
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
        long long start = now_ms(), hard_stop = start + deadline_ms;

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
            long long left = hard_stop - now_ms();
            if (left <= 0) {
                if (killed) { cause("teardown-timeout"); break; }
                cause("deadline");
                killed = 1;
                kill(-bwrap, SIGKILL);
                hard_stop = now_ms() + GRACE_MS;
                continue;
            }
            int r = poll(p, (nfds_t)k, (int)(left > 1000 ? 1000 : left));
            if (r < 0 && errno == EINTR) continue;
            if (r < 0) { perror("arta-launch: poll"); kill(-bwrap, SIGKILL); return 64; }
            if (p[i_sig].revents & POLLIN) {
                unsigned char b;
                (void)!read(g_signal_pipe[0], &b, 1);
                cause("cancelled");
                if (!killed) { killed = 1; kill(-bwrap, SIGKILL); hard_stop = now_ms() + GRACE_MS; }
            }
            if (i_rep >= 0 && p[i_rep].revents) {
                if (drain(rep_r, &reply)) { close(rep_r); rep_r = -1; }
                if (!ready && reply.len >= ARTA_MAGIC_LEN) {
                    if (memcmp(reply.data, ARTA_READY, ARTA_MAGIC_LEN) == 0) ready = 1;
                    else if (!killed) { cause("bad-readiness"); killed = 1; kill(-bwrap, SIGKILL); hard_stop = now_ms() + GRACE_MS; }
                }
                if (reply.overflow && !killed) { cause("excess-output"); killed = 1; kill(-bwrap, SIGKILL); hard_stop = now_ms() + GRACE_MS; }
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
        if (!bwrap_reaped) {
            kill(-bwrap, SIGKILL);
            if (waitpid(bwrap, &bwrap_status, 0) == bwrap) bwrap_reaped = 1;
        }
        close(pidfd);
    }

    /* Account for every process of the invocation: reap reparented orphans until the group is empty. */
    const char *cleanup = "not-started";
    if (bwrap > 0) {
        cleanup = "group-not-empty";
        long long until = now_ms() + GRACE_MS;
        while (now_ms() < until) {
            while (waitpid(-1, NULL, WNOHANG) > 0) {}
            if (kill(-bwrap, 0) != 0 && errno == ESRCH) { cleanup = "group-empty"; break; }
            kill(-bwrap, SIGKILL);
            struct timespec t = {0, 20 * 1000000};
            nanosleep(&t, NULL);
        }
        if (strcmp(cleanup, "group-empty") != 0) cause("cleanup-incomplete");
    }

    /* ---------- classification ---------- */
    printf("ready %s\n", ready ? "yes" : "no");
    printf("request-delivered %s %zu\n", delivered ? "yes" : "no", request_len);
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
    printf("reply-frame %s %zu\n", frame, payload_len);
    if (strcmp(frame, "complete") != 0) cause("reply-frame-incomplete");

    int record_ok = record.len == ARTA_RECORD_LEN && !record.overflow && record.eof &&
                    memcmp(record.data, ARTA_RECORD_MAGIC, 4) == 0 && (record.data[4] == 'E' || record.data[4] == 'S') &&
                    record.data[6] == 0 && record.data[7] == 0;
    int record_shell = -1;
    if (record_ok) {
        int v = record.data[5];
        record_shell = record.data[4] == 'E' ? v : 128 + v;
        printf("worker-record %s %d\n", record.data[4] == 'E' ? "exited" : "signaled", v);
        if (record.data[4] == 'S') cause(v == SIGSYS ? "worker-signaled-sigsys" : "worker-signaled");
        else if (v != 0) cause(v == 159 ? "worker-exited-159" : "worker-exited-nonzero");
    } else {
        printf("worker-record %s\n", record.len == 0 ? "missing" : "malformed");
        cause("wait-record-missing");
    }

    const char *child_name = container ? "wait" : "bwrap";
    struct json_status js = parse_status((const char *)status.data, status.len);
    if (container) {
        /* Nothing writes the status channel in the container; any byte on it is a contradiction. */
        if (status.len != 0 || !status.eof) { printf("bwrap-status unexpected\n"); cause("launcher-status-missing"); }
    } else if (js.well_formed && !status.overflow && status.eof)
        printf("bwrap-status child-pid %lld exit-code %lld\n", js.child_pid, js.exit_code);
    else { printf("bwrap-status incomplete\n"); cause("launcher-status-missing"); }

    if (bwrap_reaped && WIFEXITED(bwrap_status)) printf("%s-exit %d\n", child_name, WEXITSTATUS(bwrap_status));
    else if (bwrap_reaped && WIFSIGNALED(bwrap_status)) { printf("%s-signaled %d\n", child_name, WTERMSIG(bwrap_status)); cause("launcher-status-missing"); }
    else if (launched) { printf("%s-exit unknown\n", child_name); cause("launcher-status-missing"); }

    int consistent = record_ok && bwrap_reaped && WIFEXITED(bwrap_status) &&
                     (container ? WEXITSTATUS(bwrap_status) == record_shell
                                : js.well_formed && WEXITSTATUS(bwrap_status) == js.exit_code && js.exit_code == record_shell);
    printf("consistent %s\n", consistent ? "yes" : "no");
    if (launched && !consistent) cause("completion-inconsistent");
    printf("cleanup %s\n", cleanup);
    if (diag.len > 0) {
        printf("diagnostic-bytes %zu%s\n", diag.len, diag.overflow ? " truncated" : "");
        fwrite(diag.data, 1, diag.len, stderr);
    }

    int complete = launched && g_cause_count == 0 && consistent && record_shell == 0 && payload != NULL;
    if (complete && write_file(reply_path, payload, payload_len) != 0) { cause("reply-unwritable"); complete = 0; }
    for (int i = 0; i < g_cause_count; i++) printf("cause %s\n", g_causes[i]);
    printf("outcome %s\n", complete ? "complete" : "no-verdict");
    fflush(stdout);
    return complete ? 0 : 2;
}

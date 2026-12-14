/* The fixed wait supervisor of R-2 §3 ("Linux completion", R2b-F4).
 *
 * Bubblewrap runs this program as the sandbox command with fds 3 (request read end), 4 (reply
 * write end) and 5 (launcher record pipe). It
 *   1. closes every other descriptor, including any status writer bubblewrap left open;
 *   2. remounts the private scratch noexec,nosuid,nodev, then drops every capability it was given
 *      for that, so the worker starts with empty capability and bounding sets;
 *   3. starts the worker with fixed arguments, a fixed empty environment, the CPU, address-space
 *      and core limits, and the record pipe closed;
 *   4. closes its own copies of the data pipes and waits for its direct child;
 *   5. writes one tagged record, Exited(WEXITSTATUS) or Signaled(WTERMSIG), and exits with the
 *      corresponding shell status.
 * Any failure before the record exits with status 125 and no record, which the launcher reports
 * as missing completion evidence (no verdict).
 *
 * With --container (the macOS path's pinned container) the container runtime has already mounted
 * the scratch noexec,nosuid,nodev and dropped capabilities; step 2 checks the scratch flags instead
 * of remounting, and drops only what remains. Both modes end with the same checks: the scratch
 * is noexec,nosuid,nodev and every capability set is empty. */
#define _GNU_SOURCE
#include "protocol.h"

#include <errno.h>
#include <fcntl.h>
#include <linux/capability.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mount.h>
#include <sys/prctl.h>
#include <sys/resource.h>
#include <sys/statvfs.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>

#define SETUP_FAILED 125
#define SCRATCH "/scratch"

/* Limits applied to the worker; the launcher passes them as fixed decimal arguments. */
struct limits { unsigned long long cpu_seconds, address_space; };

static void fail(const char *what) {
    /* fd 2 is closed after step 2; this message reaches the launcher's diagnostics only before. */
    char buf[160];
    int e = errno;
    size_t n = strlen(what);
    if (n > sizeof buf - 24) n = sizeof buf - 24;
    memcpy(buf, what, n);
    n += (size_t)snprintf(buf + n, sizeof buf - n, " (errno %d)\n", e);
    (void)!write(2, buf, n);
    _exit(SETUP_FAILED);
}

static int parse_u64(const char *s, unsigned long long *out) {
    if (*s == '\0') return -1;
    unsigned long long v = 0;
    for (; *s; s++) {
        if (*s < '0' || *s > '9') return -1;
        unsigned long long d = (unsigned long long)(*s - '0');
        if (v > (~0ULL - d) / 10) return -1;
        v = v * 10 + d;
    }
    *out = v;
    return 0;
}

/* Confirm fds 3..5 exist and close every higher descriptor before dropping privileges. */
static void close_all_except_protocol(void) {
    for (int fd = ARTA_REQUEST_FD; fd <= ARTA_RECORD_FD; fd++)
        if (fcntl(fd, F_GETFD) == -1) fail("arta-wait: protocol descriptor missing");
    if (syscall(SYS_close_range, ARTA_RECORD_FD + 1, ~0U, 0) != 0) fail("arta-wait: close_range");
}

static int in_bounding_set(int cap) { return prctl(PR_CAPBSET_READ, (long)cap, 0L, 0L, 0L) == 1; }

/* Ensure `/scratch` is mounted noexec,nosuid,nodev (remounting outside `--container`), then
 * clear ambient, bounding, effective, permitted, and inheritable capability sets and re-check. */
static void seal_scratch_and_drop_capabilities(int container) {
    if (!container && mount(NULL, SCRATCH, NULL, MS_REMOUNT | MS_BIND | MS_NOEXEC | MS_NOSUID | MS_NODEV, NULL) != 0)
        fail("arta-wait: cannot remount scratch noexec,nosuid,nodev");
    struct statvfs sv;
    if (statvfs(SCRATCH, &sv) != 0) fail("arta-wait: scratch");
    unsigned long need = ST_NOEXEC | ST_NOSUID | ST_NODEV;
    if ((sv.f_flag & need) != need) fail("arta-wait: scratch is not noexec,nosuid,nodev");
    if (prctl(PR_CAP_AMBIENT, PR_CAP_AMBIENT_CLEAR_ALL, 0L, 0L, 0L) != 0) fail("arta-wait: ambient");
    /* CAP_SETPCAP goes last: dropping bounding entries needs it. */
    for (int cap = 0; cap <= CAP_LAST_CAP; cap++)
        if (cap != CAP_SETPCAP && in_bounding_set(cap) && prctl(PR_CAPBSET_DROP, (long)cap, 0L, 0L, 0L) != 0)
            fail("arta-wait: bounding set");
    if (in_bounding_set(CAP_SETPCAP) && prctl(PR_CAPBSET_DROP, (long)CAP_SETPCAP, 0L, 0L, 0L) != 0)
        fail("arta-wait: bounding set");
    struct __user_cap_header_struct header = {_LINUX_CAPABILITY_VERSION_3, 0};
    struct __user_cap_data_struct data[2];
    memset(data, 0, sizeof data);
    if (syscall(SYS_capset, &header, data) != 0) fail("arta-wait: capset");
    if (syscall(SYS_capget, &header, data) != 0) fail("arta-wait: capget");
    for (int i = 0; i < 2; i++)
        if (data[i].effective || data[i].permitted || data[i].inheritable) fail("arta-wait: capabilities remain");
    for (int cap = 0; cap <= CAP_LAST_CAP; cap++)
        if (prctl(PR_CAPBSET_READ, (long)cap, 0L, 0L, 0L) == 1) fail("arta-wait: bounding set remains");
}

static void set_limit(int resource, unsigned long long value) {
    struct rlimit r = {value, value};
    if (setrlimit(resource, &r) != 0) _exit(SETUP_FAILED);
}

/* Child setup before `execve`: tie lifetime to supervisor via `PR_SET_PDEATHSIG`, close the
 * record pipe and stdio, enforce core/CPU/AS limits, and exec the worker with an empty envp. */
static void start_worker(const struct limits *l, char *const argv[]) {
    if (prctl(PR_SET_PDEATHSIG, SIGKILL, 0L, 0L, 0L) != 0) _exit(SETUP_FAILED);
    if (getppid() == 1) _exit(SETUP_FAILED); /* the supervisor is already gone */
    if (close(ARTA_RECORD_FD) != 0) _exit(SETUP_FAILED);
    for (int fd = 0; fd <= 2; fd++) close(fd);
    set_limit(RLIMIT_CORE, 0);
    set_limit(RLIMIT_CPU, l->cpu_seconds);
    set_limit(RLIMIT_AS, l->address_space);
    char *const envp[] = {NULL};
    execve(argv[0], argv, envp);
    _exit(SETUP_FAILED);
}

static int write_all(int fd, const unsigned char *p, size_t n) {
    while (n > 0) {
        ssize_t w = write(fd, p, n);
        if (w < 0 && errno == EINTR) continue;
        if (w <= 0) return -1;
        p += w;
        n -= (size_t)w;
    }
    return 0;
}

int main(int argc, char **argv) {
    /* arta-wait [--container] CPU_SECONDS ADDRESS_SPACE -- PROGRAM [ARG] */
    struct limits l;
    int container = argc > 1 && strcmp(argv[1], "--container") == 0;
    argc -= container;
    argv += container;
    if (argc < 5 || argc > 6 || strcmp(argv[3], "--") != 0 || parse_u64(argv[1], &l.cpu_seconds) != 0 ||
        parse_u64(argv[2], &l.address_space) != 0)
        fail("usage: arta-wait [--container] CPU_SECONDS ADDRESS_SPACE -- PROGRAM [ARG]");
    close_all_except_protocol();
    seal_scratch_and_drop_capabilities(container);
    for (int fd = 0; fd <= 2; fd++) close(fd);

    pid_t child = fork();
    if (child < 0) _exit(SETUP_FAILED);
    if (child == 0) start_worker(&l, &argv[4]);

    if (close(ARTA_REQUEST_FD) != 0 || close(ARTA_REPLY_FD) != 0) _exit(SETUP_FAILED);
    int status;
    for (;;) {
        pid_t r = waitpid(child, &status, 0);
        if (r == child) break;
        if (r < 0 && errno == EINTR) continue;
        _exit(SETUP_FAILED);
    }
    unsigned char record[ARTA_RECORD_LEN] = {'A', 'W', 'R', '1', 0, 0, 0, 0};
    int shell;
    if (WIFEXITED(status)) {
        record[4] = 'E';
        record[5] = (unsigned char)WEXITSTATUS(status);
        shell = WEXITSTATUS(status);
    } else if (WIFSIGNALED(status)) {
        record[4] = 'S';
        record[5] = (unsigned char)WTERMSIG(status);
        shell = 128 + WTERMSIG(status);
    } else {
        _exit(SETUP_FAILED);
    }
    if (write_all(ARTA_RECORD_FD, record, sizeof record) != 0 || close(ARTA_RECORD_FD) != 0)
        _exit(SETUP_FAILED);
    _exit(shell);
}

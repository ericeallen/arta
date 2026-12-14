/* arta-exec: run a program with exactly the environment named on the command line.

     arta-exec --reap-group PGID START
     arta-exec [--record-group=DIRECTORY] NAME VALUE [NAME VALUE]... -- PROGRAM [ARG]...

   On macOS arta-kernel runs each checker through this program (Main.lean, spawnArgs), because Lean
   4.36 cannot give a child an environment of its own there: a child starts from the parent's, from
   which unsetenv cannot remove an entry without '=', or from an empty one, in which
   setting a variable faults. arta-kernel starts this program with an empty environment, and this
   program execs PROGRAM with one entry per pair and no other. It is process plumbing, kept outside
   arta-kernel's audited link so that the trusted binary gains no way to exec a program it names.

   Each NAME is nonempty, holds no '=' and is given once, so that the environment is a map. PROGRAM
   is a path, run without a search of PATH. On any failure this program writes one line to stderr,
   nothing to stdout, and exits 127, the shell's status for a program that could not be run. */
#define _POSIX_C_SOURCE 200809L
#ifdef __APPLE__
#define _DARWIN_C_SOURCE
#include <libproc.h>
#include <sys/proc.h>
#endif
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <poll.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static int fail(const char *why, const char *what) {
  fprintf(stderr, "arta-exec: %s%s\n", why, what);
  return 127;
}

/* A start time from the kernel survives exec. On Linux ticks are boot-relative, so
   keep the boot ID with them. Return ESRCH only for a missing process. */
static int group_start(pid_t pid, char stamp[80]) {
#ifdef __APPLE__
  struct proc_bsdinfo info;
  int n = proc_pidinfo(pid, PROC_PIDTBSDINFO, 0, &info, sizeof info);
  if (n <= 0) return errno ? errno : EIO;
  if ((size_t)n != sizeof info) return EIO;
  snprintf(stamp, 80, "%llu.%06llu", (unsigned long long)info.pbi_start_tvsec,
           (unsigned long long)info.pbi_start_tvusec);
#else
  char path[64], boot[37];
  FILE *file = fopen("/proc/sys/kernel/random/boot_id", "r");
  if (!file) return errno;
  int fields = fscanf(file, "%36[0-9a-f-]", boot);
  fclose(file);
  if (fields != 1 || strlen(boot) != 36) return EIO;
  snprintf(path, sizeof path, "/proc/%d/stat", (int)pid);
  file = fopen(path, "r");
  if (!file) return errno == ENOENT ? ESRCH : errno;
  char *stat = NULL;
  size_t size = 0;
  // The parenthesized command (field 2) may itself contain spaces, ')' and newlines.
  errno = 0;
  ssize_t count = getdelim(&stat, &size, '\0', file);
  int read_error = errno;
  fclose(file);
  if (count <= 0) {
    free(stat);
    return read_error ? read_error : EIO;
  }
  char *tail = strrchr(stat, ')');
  char *save = NULL, *field = tail ? strtok_r(tail + 1, " ", &save) : NULL;
  for (int i = 3; i < 22 && field; i++) field = strtok_r(NULL, " ", &save);
  int valid = field && *field && strlen(field) <= 20 && field[strspn(field, "0123456789")] == '\0';
  if (valid) snprintf(stamp, 80, "%s:%.20s", boot, field);
  free(stat);
  if (!valid) return EIO;
#endif
  return 0;
}

static int record_group(const char *dir) {
  pid_t pid = getpid();
  if (dir[0] != '/' || pid != getpgrp()) return EINVAL;
  char stamp[80], staging[PATH_MAX], record[PATH_MAX];
  int error = group_start(pid, stamp);
  if (error) return error;
  if (snprintf(staging, sizeof staging, "%s/.pending-XXXXXX", dir) >= (int)sizeof staging ||
      snprintf(record, sizeof record, "%s/%d.group", dir, (int)pid) >= (int)sizeof record)
    return ENAMETOOLONG;
  int fd = mkstemp(staging);
  if (fd < 0) return errno;
  if (dprintf(fd, "%d %s\n", (int)pid, stamp) < 0) error = errno;
  if (close(fd) < 0 && !error) error = errno;
  if (!error && rename(staging, record) < 0) error = errno;
  if (error) unlink(staging);
  return error;
}

/* The keeper owns the only writer of .owner. A checker witness remains in the original
   session, but in a different process group, until the checker group disappears or the
   writer closes. POSIX reserves the session ID for that entire interval. Thus even after
   the checker leader is reaped, a signal from the witness cannot reach a reused PGID. */
static void watch_checker(int owner, int directory, pid_t group, int ready) {
  if (setpgid(0, 0) || getsid(0) != group) _exit(1);
  DIR *descriptors = opendir("/dev/fd");
  if (!descriptors) _exit(1);
  struct dirent *entry;
  while ((entry = readdir(descriptors))) {
    char *end;
    long fd = strtol(entry->d_name, &end, 10);
    if (!*end && fd != owner && fd != directory && fd != ready && fd != dirfd(descriptors))
      close((int)fd);
  }
  closedir(descriptors);
  char record[40], byte;
  snprintf(record, sizeof record, "%d.group", (int)group);
  if (write(ready, "R", 1) != 1) _exit(1);
  close(ready);
  const long poll_ns = 50000000;
  struct timespec deadline = {0, 0};
  int stopping = 0;
  for (;;) {
    if (kill(-group, 0) < 0 && errno == ESRCH) {
      unlinkat(directory, record, 0);
      _exit(0);
    }
    struct timespec interval = {0, poll_ns};
    if (stopping || read(owner, &byte, 1) >= 0 || (errno != EAGAIN && errno != EINTR)) {
      /* A fork in progress can miss one broadcast. This witness reserves the session ID
         through every retry. The keeper only inspects the group. */
      struct timespec now;
      if (clock_gettime(CLOCK_MONOTONIC, &now) < 0) {
        kill(-group, SIGKILL);
        _exit(1);
      }
      if (!stopping) {
        deadline = now;
        deadline.tv_sec += 5;
        stopping = 1;
      }
      int64_t left_ns = (deadline.tv_sec - now.tv_sec) * INT64_C(1000000000)
                        + deadline.tv_nsec - now.tv_nsec;
      if (left_ns <= 0) _exit(1);
      kill(-group, SIGKILL);
      if (left_ns < poll_ns) interval.tv_nsec = (long)left_ns;
    }
    nanosleep(&interval, NULL);
  }
}

/* Give the checker no extra child to wait for. Admit it only after the witness has moved
   out of its group and released the command's pipes. The intermediate child does only a fork. */
static int start_witness(int owner, int directory, pid_t group) {
  int ready[2];
  if (pipe(ready) < 0) return errno;
  pid_t child = fork();
  if (child == 0) {
    close(ready[0]);
    pid_t witness = fork();
    if (witness == 0) watch_checker(owner, directory, group, ready[1]);
    _exit(witness < 0 ? 1 : 0);
  }
  int error = child < 0 ? errno : 0;
  close(ready[1]);
  if (!error) {
    struct pollfd pipe = {ready[0], POLLIN, 0};
    struct timespec start, now;
    if (clock_gettime(CLOCK_MONOTONIC, &start) < 0) error = errno;
    int count = error ? -1 : poll(&pipe, 1, 5000);
    char byte;
    if (count < 0) error = errno;
    else if (!count) error = ETIMEDOUT;
    else if (read(ready[0], &byte, 1) != 1 || byte != 'R') error = EIO;
    /* The witness can acknowledge before the intermediate child has returned from fork. */
    const struct timespec interval = {0, 1000000};
    int status;
    for (;;) {
      pid_t ended = waitpid(child, &status, WNOHANG);
      if (ended == child) {
        if (!error && (!WIFEXITED(status) || WEXITSTATUS(status) != 0)) error = EIO;
        break;
      }
      if (ended < 0 && errno != EINTR) { if (!error) error = errno; break; }
      if (error || clock_gettime(CLOCK_MONOTONIC, &now) < 0 || now.tv_sec > start.tv_sec + 5 ||
          (now.tv_sec == start.tv_sec + 5 && now.tv_nsec >= start.tv_nsec)) {
        kill(child, SIGKILL);  /* our own unreaped child */
        if (!error) error = ETIMEDOUT;
        break;
      }
      nanosleep(&interval, NULL);
    }
  }
  close(ready[0]);
  return error;
}

static int register_checker(const char *dir) {
  int directory = open(dir, O_RDONLY | O_DIRECTORY | O_NOFOLLOW);
  if (directory < 0) return errno;
  int owner = openat(directory, ".owner", O_RDONLY | O_NONBLOCK | O_NOFOLLOW);
  if (owner < 0) {
    int error = errno;
    close(directory);
    /* A standalone registration directory keeps the original PID and start-stamp interface. */
    return error == ENOENT ? record_group(dir) : error;
  }
  pid_t group = getpid();
  struct stat info;
  char byte;
  int error = 0;
  if (fstat(owner, &info) < 0) error = errno;
  else if (!S_ISFIFO(info.st_mode) || getsid(0) != group) error = EINVAL;
  else if (read(owner, &byte, 1) != -1 || errno != EAGAIN) error = ECANCELED;
  else error = record_group(dir);
  if (!error) error = start_witness(owner, directory, group);
  close(owner);
  close(directory);
  return error;
}

#ifdef __APPLE__
#ifdef ARTA_EXEC_TEST_HOOK
/* Test builds only (a control compiles this file with -DARTA_EXEC_TEST_HOOK): run the program that
   the environment variable VARIABLE names, if any, so that a control can change the group at the
   point in zombie_group that the variable's name gives. */
static void run_test_hook(const char *variable) {
  const char *hook = getenv(variable);
  if (hook == NULL) return;
  pid_t child = fork();
  if (child == 0) {
    execl(hook, hook, (char *)NULL);
    _exit(127);
  }
  if (child > 0) waitpid(child, NULL, 0);
}
#else
static void run_test_hook(const char *variable) { (void)variable; }
#endif

enum { GROUP_LIMIT = 1024 };

static int compare_pids(const void *a, const void *b) {
  pid_t x = *(const pid_t *)a, y = *(const pid_t *)b;
  return (x > y) - (x < y);
}

/* Fill members with the group's members in ascending order and return their number, or -1 when the
   list may be incomplete. */
static int list_members(pid_t group, pid_t members[GROUP_LIMIT]) {
  int size = GROUP_LIMIT * (int)sizeof *members;
  errno = 0;
  int bytes = proc_listpids(PROC_PGRP_ONLY, (uint32_t)group, members, size);
  if (bytes < 0 || (bytes == 0 && errno) || bytes >= size) return -1;
  int count = bytes / (int)sizeof *members;
  qsort(members, (size_t)count, sizeof *members, compare_pids);
  return count;
}

/* Whether no listed member can be read as a live member of the group. proc_pidinfo fails with ESRCH
   only for a zombie or a process that has exited, and a process now in another group has left this
   one or taken a reaped member's number. A member that cannot be read counts as live. */
static int none_live(pid_t group, const pid_t *members, int count) {
  for (int i = 0; i < count; i++) {
    struct proc_bsdinfo info;
    errno = 0;
    int n = proc_pidinfo(members[i], PROC_PIDTBSDINFO, 0, &info, sizeof info);
    if (n <= 0 && errno == ESRCH) continue;
    if (n != (int)sizeof info) return 0;
    if (info.pbi_pgid == (uint32_t)group && info.pbi_status != SZOMB) return 0;
  }
  return 1;
}

/* After kill(-group) failed with EPERM, return 0 if the group is gone and an error if not. Darwin's
   kill fails so when every member is a zombie, which no signal reaches and which runs nothing more,
   and also when a live member cannot be signaled, which keeps the error.

   One list is not enough. A listed live member can put a process in the group that the list missed,
   by forking, and exit before it is read, and a process in the group's session can join it with
   setpgid; either way every listed member then reads as a zombie. So after a list in which none is
   live, kill the group again. If that succeeds, a live member was there and is now signaled; ESRCH
   means no member is left. Another EPERM means that at that moment every member was a zombie or
   could not be signaled, and a zombie forks nothing. The group is gone only if a second list holds
   the same members and none reads as live: a process that joined before it is listed there, and
   one that could not be signaled reads as live.

   The window that remains: a live process outside the group, in its session, can setpgid into it
   after the second list. Each checker leads its own session (arta-kernel starts it with setsid), so
   only the checker's own descendants could; Arta's own code only ever starts a new group. */
static int zombie_group(pid_t group) {
  pid_t first[GROUP_LIMIT], second[GROUP_LIMIT];
  int count = list_members(group, first);
  if (count < 0) return EPERM;
  run_test_hook("ARTA_EXEC_TEST_HOOK_AFTER_FIRST_LIST");
  if (!none_live(group, first, count)) return EPERM;
  if (kill(-group, SIGKILL) == 0 || errno == ESRCH) return 0;
  if (errno != EPERM) return errno;
  run_test_hook("ARTA_EXEC_TEST_HOOK_AFTER_SECOND_KILL");
  int again = list_members(group, second);
  if (again != count || memcmp(first, second, (size_t)count * sizeof *first) != 0 ||
      !none_live(group, second, count))
    return EPERM;
  return 0;
}
#endif

static int reap_group(const char *number, const char *expected) {
  char *end, actual[80];
  errno = 0;
  long pid = strtol(number, &end, 10);
  if (errno || *end || pid <= 1 || pid > INT_MAX) return EINVAL;
  int error = group_start((pid_t)pid, actual);
  if (error && error != ESRCH) return error;
  if (!error && strcmp(expected, actual) != 0) return 0;
  /* A reaped leader can leave descendants in its process group. */
  if (kill(-(pid_t)pid, SIGKILL) == 0) return 0;
  error = errno;
#ifdef __APPLE__
  if (error == EPERM) return zombie_group((pid_t)pid);
#endif
  return error == ESRCH ? 0 : error;
}

int main(int argc, char **argv) {
  if (argc == 4 && strcmp(argv[1], "--reap-group") == 0) {
    int error = reap_group(argv[2], argv[3]);
    return error ? fail("cannot reap checker group: ", strerror(error)) : 0;
  }
  const char *prefix = "--record-group=";
  const char *dir = NULL;
  if (argc > 1 && strncmp(argv[1], prefix, strlen(prefix)) == 0) {
    dir = argv[1] + strlen(prefix);
    argv++;
    argc--;
  }
  /* The pairs end at the first "--" in a name's place, so that a value may be anything. */
  int end = 1;
  while (end + 1 < argc && strcmp(argv[end], "--") != 0) end += 2;
  if (end + 1 >= argc || strcmp(argv[end], "--") != 0)
    return fail("usage: arta-exec NAME VALUE [NAME VALUE]... -- PROGRAM [ARG]...", "");
  int pairs = (end - 1) / 2;
  char **envp = calloc((size_t)pairs + 1, sizeof *envp);
  if (envp == NULL) return fail("out of memory", "");
  for (int i = 0; i < pairs; i++) {
    const char *name = argv[1 + 2 * i], *value = argv[2 + 2 * i];
    if (name[0] == '\0' || strchr(name, '=') != NULL) return fail("invalid variable name: ", name);
    for (int j = 0; j < i; j++)
      if (strcmp(argv[1 + 2 * j], name) == 0) return fail("variable given twice: ", name);
    size_t size = strlen(name) + 1 + strlen(value) + 1;
    envp[i] = malloc(size);
    if (envp[i] == NULL) return fail("out of memory", "");
    snprintf(envp[i], size, "%s=%s", name, value);
  }
  char **program = argv + end + 1;
  if (dir) {
    int error = register_checker(dir);
    if (error) return fail("cannot record checker group: ", strerror(error));
  }
  execve(program[0], program, envp);
  int error = errno;
  fprintf(stderr, "arta-exec: cannot run %s: %s\n", program[0], strerror(error));
  return 127;
}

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
#endif
#include <errno.h>
#include <limits.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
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

static int reap_group(const char *number, const char *expected) {
  char *end, actual[80];
  errno = 0;
  long pid = strtol(number, &end, 10);
  if (errno || *end || pid <= 1 || pid > INT_MAX) return EINVAL;
  int error = group_start((pid_t)pid, actual);
  if (error && error != ESRCH) return error;
  if (!error && strcmp(expected, actual) != 0) return 0;
  /* A reaped leader can leave descendants in its process group. */
  if (kill(-(pid_t)pid, SIGKILL) < 0 && errno != ESRCH) return errno;
  return 0;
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
    int error = record_group(dir);
    if (error) return fail("cannot record checker group: ", strerror(error));
  }
  execve(program[0], program, envp);
  int error = errno;
  fprintf(stderr, "arta-exec: cannot run %s: %s\n", program[0], strerror(error));
  return 127;
}

/* Start the audited reader with its fixed environment before Lean initializes. */
#include <errno.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include "arta_startup_record.h"
#ifdef __APPLE__
#include <mach-o/dyld.h>
#endif

extern char **environ;
extern int arta_lean_main(int argc, char **argv);

static int startup_failure(const char *detail) {
    fprintf(stderr, "Could not start the installed Arta reader: %s\n", detail);
    fwrite(arta_startup_record, 1, sizeof arta_startup_record, stdout);
    fflush(stdout);
    return arta_startup_exit;
}

int main(int argc, char **argv) {
    char *const environment[] = {"PATH=/usr/bin:/bin", "LEAN_ABORT_ON_PANIC=1", "LEAN_NUM_THREADS=2", NULL};
    size_t i = 0;
    while (environ && environment[i] && environ[i] && strcmp(environment[i], environ[i]) == 0) ++i;
    if (environ && !environment[i] && !environ[i]) return arta_lean_main(argc, argv);
    char path[PATH_MAX];
#ifdef __APPLE__
    uint32_t capacity = sizeof(path);
    if (_NSGetExecutablePath(path, &capacity) != 0) return startup_failure("executable path too long");
#else
    ssize_t end = readlink("/proc/self/exe", path, sizeof(path) - 1);
    if (end < 0) return startup_failure(strerror(errno));
    if ((size_t)end >= sizeof(path) - 1) return startup_failure("executable path too long");
    path[end] = '\0';
#endif
    execve(path, argv, environment);
    return startup_failure(strerror(errno));
}

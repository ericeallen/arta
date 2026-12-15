/* Start the audited reader with its fixed environment before Lean initializes. */
#define _POSIX_C_SOURCE 200809L
#define _DEFAULT_SOURCE
#ifdef __linux__
#define _GNU_SOURCE
#endif
#ifdef __APPLE__
#define _DARWIN_C_SOURCE
#endif
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <time.h>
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

static const int directory_flags = O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC;
/* Directories the check only passes through need search permission, not read: an execute-only
   ancestor (0711, 0100) or a sandbox that denies listing still lets the check reach its work.
   Linux's O_PATH serves for openat, fstat, mkdirat and fchdir. fdopendir and flock still need
   directory_flags. */
#if defined(O_SEARCH)
static const int search_flags = O_SEARCH | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC;
#elif defined(O_PATH)
static const int search_flags = O_PATH | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC;
#else
#error "launch.c needs O_SEARCH or O_PATH to pass through directories it may not read"
#endif
static const char owner_name[] = ".owner";

struct check_work {
    int root;
    int owner;
    char name[sizeof "run-XXXXXX"];
    char path[PATH_MAX];
};

/* The canonical path handed to Lean must stay beneath directories the caller or the
   system controls. A shared writable ancestor must protect children with its sticky bit. */
static int open_temp_base(const char *path, uid_t uid) {
    int directory = open("/", search_flags);
    if (directory < 0) return -1;
    char components[PATH_MAX];
    strcpy(components, path);
    char *rest;
    for (const char *part = strtok_r(components, "/", &rest); part; part = strtok_r(NULL, "/", &rest)) {
        int child = openat(directory, part, search_flags);
        int error = errno;
        close(directory);
        if (child < 0) {
            errno = error;
            return -1;
        }
        struct stat info;
        if (fstat(child, &info) < 0) {
            error = errno;
        } else if ((info.st_uid != uid && info.st_uid != 0) ||
                   ((info.st_mode & (S_IWGRP | S_IWOTH)) && !(info.st_mode & S_ISVTX))) {
            error = EACCES;
        } else {
            directory = child;
            continue;
        }
        close(child);
        errno = error;
        return -1;
    }
    return directory;
}

/* The root lock serializes reservation and reaping. It is released before running Lean. */
static int lock_root(int root) {
    struct timespec start, now;
    const struct timespec interval = {0, 20000000};
    if (clock_gettime(CLOCK_MONOTONIC, &start) < 0) return errno;
    while (flock(root, LOCK_EX | LOCK_NB) < 0) {
        if (errno != EWOULDBLOCK && errno != EINTR) return errno;
        if (clock_gettime(CLOCK_MONOTONIC, &now) < 0) return errno;
        if (now.tv_sec > start.tv_sec + 30 || (now.tv_sec == start.tv_sec + 30 && now.tv_nsec >= start.tv_nsec))
            return ETIMEDOUT;
        nanosleep(&interval, NULL);
    }
    return 0;
}

static int compare_names(const void *left, const void *right) {
    return strcmp(*(char *const *)left, *(char *const *)right);
}

/* fdopendir takes ownership. All visits are relative to that directory's descriptor. The names
   are read before the first visit, because POSIX leaves readdir unspecified once a visit changes
   the directory. They are visited in sorted order, where every dead-* precedes every run-*: a
   retired tree is gone before a run is renamed onto its name. */
static int visit_entries(int directory, int (*visit)(int, const char *)) {
    if (directory < 0) return errno;
    DIR *entries = fdopendir(directory);
    if (!entries) {
        int error = errno;
        close(directory);
        return error;
    }
    char **names = NULL;
    size_t count = 0, capacity = 0;
    int error = 0;
    for (;;) {
        errno = 0;
        struct dirent *entry = readdir(entries);
        if (!entry) {
            error = errno;
            break;
        }
        if (!strcmp(entry->d_name, ".") || !strcmp(entry->d_name, "..")) continue;
        if (count == capacity) {
            capacity = capacity ? 2 * capacity : 16;
            char **grown = realloc(names, capacity * sizeof *names);
            if (!grown) {
                error = ENOMEM;
                break;
            }
            names = grown;
        }
        if (!(names[count] = strdup(entry->d_name))) {
            error = ENOMEM;
            break;
        }
        ++count;
    }
    if (!error && count) qsort(names, count, sizeof *names, compare_names);
    for (size_t i = 0; i < count; ++i) {
        if (!error) error = visit(directory, names[i]);
        free(names[i]);
    }
    free(names);
    closedir(entries);
    return error;
}

static int remove_entry(int directory, const char *name) {
    int child = openat(directory, name, directory_flags);
    int flags = 0;
    if (child >= 0) {
        int error = visit_entries(child, remove_entry);
        if (error) return error;
        flags = AT_REMOVEDIR;
    } else if (errno != ENOTDIR && errno != ELOOP) {
        return errno == ENOENT ? 0 : errno;
    }
    if (unlinkat(directory, name, flags) < 0 && errno != ENOENT) return errno;
    return 0;
}

/* Withdraw the absolute input path before walking the tree. The orphan kernel may still
   be finishing an open through the old path. A crash after the rename leaves a dead-* tree. */
static int remove_run(int root, const char *name, int retired) {
    char destination[sizeof "dead-XXXXXX"];
    if (!retired) {
        snprintf(destination, sizeof destination, "dead-%s", name + sizeof "run-" - 1);
        if (renameat(root, name, root, destination) < 0) return errno == ENOENT ? 0 : errno;
        name = destination;
    }
    int error = remove_entry(root, name);
    return error == ENOTEMPTY ? remove_entry(root, name) : error;
}

static int recover_entry(int root, const char *name) {
    const char *suffix;
    int retired = strncmp(name, "dead-", sizeof "dead-" - 1) == 0;
    if (retired) suffix = name + sizeof "dead-" - 1;
    else if (strncmp(name, "run-", sizeof "run-" - 1) == 0) suffix = name + sizeof "run-" - 1;
    else return 0;
    if (strlen(suffix) != 6 ||
        strspn(suffix, "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ") != 6) return 0;

    int directory = openat(root, name, directory_flags);
    if (directory < 0) return errno == ENOENT || errno == ENOTDIR || errno == ELOOP ? 0 : errno;
    int owner = openat(directory, owner_name, O_RDONLY | O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC);
    int error = owner < 0 && errno != ENOENT ? errno : 0;
    close(directory);
    if (!error && owner >= 0) {
        struct stat info;
        if (fstat(owner, &info) < 0) error = errno;
        else if (!S_ISREG(info.st_mode)) error = EINVAL;
        else if (flock(owner, LOCK_EX | LOCK_NB) < 0) {
            error = errno;
            close(owner);
            return error == EWOULDBLOCK ? 0 : error;
        }
    }
    if (!error) error = remove_run(root, name, retired);
    if (owner >= 0) close(owner);
    return error;
}

static int reserve_run(struct check_work *work) {
    int cwd = open(".", search_flags);
    if (cwd < 0) return errno;
    int error = 0;
    if (fchdir(work->root) < 0) error = errno;
    else {
        if (!mkdtemp(work->name)) error = errno;
        if (fchdir(cwd) < 0) error = errno;
    }
    close(cwd);
    if (error) return error;
    int directory = openat(work->root, work->name, directory_flags);
    if (directory < 0) return errno;
    work->owner = openat(directory, owner_name, O_CREAT | O_EXCL | O_RDWR | O_CLOEXEC, 0600);
    error = work->owner < 0 ? errno : 0;
    close(directory);
    if (!error && flock(work->owner, LOCK_EX | LOCK_NB) < 0) error = errno;
    return error;
}

static int start_work(struct check_work *work) {
    const char *tmp = getenv("TMPDIR");
    char base[PATH_MAX], name[sizeof "arta-check-" + 3 * sizeof(uid_t)];
    if (!realpath(tmp && *tmp ? tmp : "/tmp", base)) return errno;
    uid_t uid = geteuid();
    snprintf(name, sizeof name, "arta-check-%lu", (unsigned long)uid);
    const char *separator = strcmp(base, "/") == 0 ? "" : "/";
    /* Formatted with the run's template, whose length mkdtemp keeps, before anything is created. */
    int length = snprintf(work->path, sizeof work->path, "%s%s%s/%s", base, separator, name, work->name);
    if (length < 0) return errno;
    if ((size_t)length >= sizeof work->path) return ENAMETOOLONG;

    int parent = open_temp_base(base, uid);
    if (parent < 0) return errno;
    int error = 0;
    if (mkdirat(parent, name, 0700) < 0 && errno != EEXIST) error = errno;
    if (!error) {
        work->root = openat(parent, name, directory_flags);
        if (work->root < 0) error = errno;
    }
    close(parent);
    if (error) return error;
    struct stat info;
    if (fstat(work->root, &info) < 0) return errno;
    if (info.st_uid != uid || (info.st_mode & (S_IRWXG | S_IRWXO))) return EACCES;
    error = lock_root(work->root);
    if (!error) error = visit_entries(openat(work->root, ".", directory_flags), recover_entry);
    if (!error) error = reserve_run(work);
    if (error) return error;
    if (flock(work->root, LOCK_UN) < 0) return errno;
    memcpy(work->path + length - strlen(work->name), work->name, strlen(work->name));
    if (setenv("TMPDIR", work->path, 1) < 0) return errno;
    return 0;
}

static int check(int argc, char **argv) {
    struct check_work work = {.root = -1, .owner = -1, .name = "run-XXXXXX"};
    int error = start_work(&work);
    if (error) {
        char detail[256];
        snprintf(detail, sizeof detail, "preparing temporary work: %s", strerror(error));
        return startup_failure(detail);
    }
    int status = arta_lean_main(argc, argv);
    error = lock_root(work.root);
    if (!error) error = remove_run(work.root, work.name, 0);
    if (error) fprintf(stderr, "Could not remove Arta temporary work %s: %s\n", work.path, strerror(error));
    close(work.owner);
    close(work.root);
    return status;
}

int main(int argc, char **argv) {
    int is_check = argc > 1 && strcmp(argv[1], "check") == 0;
    char *environment[] = {"PATH=/usr/bin:/bin", "LEAN_ABORT_ON_PANIC=1", "LEAN_NUM_THREADS=2", NULL, NULL};
    for (char **entry = environ; is_check && entry && *entry; ++entry) {
        if (strncmp(*entry, "TMPDIR=", sizeof "TMPDIR=" - 1) == 0) {
            environment[3] = *entry;
            break;
        }
    }
    size_t i = 0;
    while (environ && environment[i] && environ[i] && strcmp(environment[i], environ[i]) == 0) ++i;
    if (environ && !environment[i] && !environ[i])
        return is_check ? check(argc, argv) : arta_lean_main(argc, argv);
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

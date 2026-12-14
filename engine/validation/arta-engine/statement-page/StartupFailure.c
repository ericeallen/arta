/* A failed OS re-exec, before the trusted Lean driver can initialize. */
#include <errno.h>

int arta_test_execve(const char *path, char *const argv[], char *const envp[]) {
    errno = ENOENT;
    return -1;
}

int arta_lean_main(int argc, char **argv) {
    return 97;
}

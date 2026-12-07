/* Run the generated Lean main on a fixed, guarded stack. Report its high-water mark
   on stderr so the executable's stdout and exit status remain independently testable. */
#define _GNU_SOURCE
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

int lean_program_main(int argc, char **argv);

struct run {
    int argc;
    char **argv;
    unsigned char *stack;
    int status;
};

static void check(int error) {
    if (error) {
        fprintf(stderr, "pthread: %s\n", strerror(error));
        exit(1);
    }
}

static void *run_lean(void *arg) {
    struct run *r = arg;
#ifdef __APPLE__
    size_t size = pthread_get_stacksize_np(pthread_self());
    unsigned char *base = (unsigned char *)pthread_get_stackaddr_np(pthread_self()) - size;
#else
    pthread_attr_t attr;
    void *base;
    size_t size;
    check(pthread_getattr_np(pthread_self(), &attr));
    check(pthread_attr_getstack(&attr, &base, &size));
    check(pthread_attr_destroy(&attr));
#endif
    if (base != r->stack || size != STACK_BYTES) {
        fprintf(stderr, "pthread did not use the requested %d-byte stack\n", STACK_BYTES);
        return NULL;
    }
    r->status = lean_program_main(r->argc, r->argv);
    return NULL;
}

int main(int argc, char **argv) {
    long page = sysconf(_SC_PAGESIZE);
    if (page <= 0 || STACK_BYTES % page != 0) return 1;
    size_t span = page + STACK_BYTES;
    unsigned char *memory = mmap(NULL, span, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (memory == MAP_FAILED || mprotect(memory, page, PROT_NONE)) {
        perror("stack");
        return 1;
    }
    unsigned char *stack = memory + page;
    memset(stack, 0xa5, STACK_BYTES);
    if (setenv("LEAN_MAIN_USE_THREAD", "0", 1) || setenv("LEAN_ABORT_ON_PANIC", "1", 1)) return 1;
    struct run r = {argc, argv, stack, 1};
    pthread_attr_t attr;
    pthread_t thread;
    check(pthread_attr_init(&attr));
    check(pthread_attr_setstack(&attr, stack, STACK_BYTES));
    check(pthread_create(&thread, &attr, run_lean, &r));
    check(pthread_join(thread, NULL));
    check(pthread_attr_destroy(&attr));
    size_t clean = 0;
    while (clean < STACK_BYTES && stack[clean] == 0xa5) ++clean;
    size_t used = STACK_BYTES - clean;
    size_t rounded = ((used + page - 1) / page) * page;
    fprintf(stderr, "stack: %zu bytes, %zu page-rounded, %d available (ceiling %d)\n",
            used, rounded, STACK_BYTES, PEAK_BYTES);
    if (munmap(memory, span) || !used || rounded > PEAK_BYTES) return 1;
    return r.status;
}

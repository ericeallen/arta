/* The worker's minimal runtime (R-2 §3, "Worker runtime", R2b-F2 option b).
 *
 * 1. A worker-specific lean_initialize_runtime_module that runs the pinned runtime's own
 *    initializers except stack-overflow signal setup, libuv initialization and cadical's solver
 *    class. Defining the three symbols of the runtime's init_module.cpp keeps that member out of
 *    the link. The C++ entry points are named by their Itanium mangling.
 * 2. The runtime calls that would make a syscall during startup are answered without one: the
 *    stack-size query returns the limit the bootstrap observed before sealing, the SIGPIPE handler
 *    installation in initialize_io is omitted (a write to a closed reply pipe then ends the worker,
 *    which is no verdict), the processor count is one, and IO.getRandomBytes returns zero bytes.
 * 3. Lean's olean reader (library/module.cpp) runs unchanged over the pinned data mapped before
 *    sealing: open, fstat, read, lseek, mmap, munmap and close of a path under /arta/data are
 *    answered from that table through virtual descriptors. Every other call goes to the C library
 *    and, after sealing, meets the filter.
 * The link wraps these symbols (-Wl,--wrap=...); see build.sh. */
#define _GNU_SOURCE
#include "mapped.h"

#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <unistd.h>

#include <lean/lean.h>

void arta_rt_initialize_alloc(void) __asm__("_ZN4lean16initialize_allocEv");
void arta_rt_initialize_debug(void) __asm__("_ZN4lean16initialize_debugEv");
void arta_rt_initialize_object(void) __asm__("_ZN4lean17initialize_objectEv");
void arta_rt_initialize_io(void) __asm__("_ZN4lean13initialize_ioEv");
void arta_rt_initialize_thread(void) __asm__("_ZN4lean17initialize_threadEv");
void arta_rt_initialize_mutex(void) __asm__("_ZN4lean16initialize_mutexEv");
void arta_rt_initialize_process(void) __asm__("_ZN4lean18initialize_processEv");
void arta_rt_initialize_runtime_module(void) __asm__("_ZN4lean25initialize_runtime_moduleEv");
void arta_rt_finalize_runtime_module(void) __asm__("_ZN4lean23finalize_runtime_moduleEv");

static int g_runtime_initialized;

LEAN_EXPORT void lean_initialize_runtime_module(void) {
    if (g_runtime_initialized) return;
    g_runtime_initialized = 1;
    arta_rt_initialize_alloc();
    arta_rt_initialize_debug();
    arta_rt_initialize_object();
    arta_rt_initialize_io();
    arta_rt_initialize_thread();
    arta_rt_initialize_mutex();
    arta_rt_initialize_process();
    /* Omitted: initialize_stack_overflow (sigaltstack, sigaction), initialize_libuv (event loop
     * descriptors) and initialize_cadical. A stack overflow is then a fatal signal. */
}

void arta_rt_initialize_runtime_module(void) { lean_initialize_runtime_module(); }
void arta_rt_finalize_runtime_module(void) {}

/* mimalloc's throwing array allocation. Failure ends the worker, which is no verdict. */
void *mi_new_n(size_t count, size_t size) {
    if (size != 0 && count > SIZE_MAX / size) lean_internal_panic_out_of_memory();
    void *p = malloc(count * size);
    if (!p) lean_internal_panic_out_of_memory();
    return p;
}

/* ---------- answers without a syscall ---------- */

int __wrap_getrlimit(int resource, struct rlimit *r) {
    if (resource == RLIMIT_STACK && r) {
        r->rlim_cur = r->rlim_max = (rlim_t)arta_stack_limit;
        return 0;
    }
    errno = EPERM;
    return -1;
}

typedef void (*arta_handler)(int);
arta_handler __wrap_signal(int sig, arta_handler h) {
    if (sig == SIGPIPE && h == SIG_IGN) return SIG_DFL; /* omitted installation */
    errno = EPERM;
    return SIG_ERR;
}

/* The processor count (std::thread::hardware_concurrency, which Lean.Shell's initializer queries)
 * reads /sys. The worker runs on its one calling thread, so it reports one processor. Every other
 * name goes to the C library. */
long __real_sysconf(int name);
long __wrap_sysconf(int name) {
    if (name == _SC_NPROCESSORS_ONLN || name == _SC_NPROCESSORS_CONF) return 1;
    return __real_sysconf(name);
}

/* IO.getRandomBytes reads /dev/urandom; Init.Data.Random's initializer seeds IO.stdGenRef with
 * it. The worker answers with zero bytes instead: no syscall, and a call is reproducible. */
LEAN_EXPORT lean_obj_res __wrap_lean_io_get_random_bytes(size_t nbytes) {
    if (lean_alloc_sarray_would_overflow(1, nbytes)) lean_internal_panic_out_of_memory();
    lean_obj_res bytes = lean_alloc_sarray(1, nbytes, nbytes);
    memset(lean_sarray_cptr(bytes), 0, nbytes);
    return lean_io_result_mk_ok(bytes);
}

/* ---------- virtual descriptors over the pinned mappings ---------- */

int __real_open(const char *path, int flags, ...);
int __real___fxstat(int ver, int fd, struct stat *st);
ssize_t __real_read(int fd, void *buf, size_t n);
off_t __real_lseek(int fd, off_t off, int whence);
void *__real_mmap(void *addr, size_t len, int prot, int flags, int fd, off_t off);
int __real_munmap(void *addr, size_t len);
int __real_close(int fd);

/* Virtual file descriptors start at 2^24, disjoint from OS pipe descriptors 3 and 4. */
#define VFD_BASE (1 << 24)
static size_t *g_sorted; /* file indices sorted by path */

static int compare_paths(const void *a, const void *b) {
    return strcmp(arta_files[*(const size_t *)a].path, arta_files[*(const size_t *)b].path);
}

/* Build the sorted path index over `arta_files`, exiting 125 on duplicate manifest paths. */
void arta_index_files(void) {
    g_sorted = malloc(sizeof(size_t) * (arta_file_count ? arta_file_count : 1));
    if (!g_sorted) _exit(125);
    for (size_t i = 0; i < arta_file_count; i++) g_sorted[i] = i;
    qsort(g_sorted, arta_file_count, sizeof(size_t), compare_paths);
    for (size_t i = 1; i < arta_file_count; i++)
        if (strcmp(arta_files[g_sorted[i - 1]].path, arta_files[g_sorted[i]].path) == 0) _exit(125);
}

static long find_file(const char *path) {
    size_t lo = 0, hi = arta_file_count;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        int c = strcmp(arta_files[g_sorted[mid]].path, path);
        if (c == 0) return (long)g_sorted[mid];
        if (c < 0) lo = mid + 1; else hi = mid;
    }
    return -1;
}

/* Resolve an open virtual descriptor back to its pre-mapped `arta_mapped_file`, or NULL. */
static struct arta_mapped_file *virtual_file(int fd) {
    if (fd < VFD_BASE || (size_t)(fd - VFD_BASE) >= arta_file_count) return NULL;
    struct arta_mapped_file *f = &arta_files[fd - VFD_BASE];
    return f->open ? f : NULL;
}

int __wrap_open(const char *path, int flags, ...) {
    if (g_sorted && strncmp(path, ARTA_DATA_DIR, sizeof ARTA_DATA_DIR - 1) == 0) {
        long i = find_file(path);
        if (i < 0 || (flags & O_ACCMODE) != O_RDONLY || (flags & (O_CREAT | O_TRUNC))) { errno = ENOENT; return -1; }
        arta_files[i].open = 1;
        arta_files[i].position = 0;
        return VFD_BASE + (int)i;
    }
    int mode = 0;
    if (flags & O_CREAT) { va_list ap; va_start(ap, flags); mode = va_arg(ap, int); va_end(ap); }
    return __real_open(path, flags, mode);
}

int __wrap___fxstat(int ver, int fd, struct stat *st) {
    struct arta_mapped_file *f = virtual_file(fd);
    if (f) {
        memset(st, 0, sizeof *st);
        st->st_mode = S_IFREG | 0444;
        st->st_size = (off_t)f->size;
        st->st_nlink = 1;
        return 0;
    }
    return __real___fxstat(ver, fd, st);
}

ssize_t __wrap_read(int fd, void *buf, size_t n) {
    struct arta_mapped_file *f = virtual_file(fd);
    if (f) {
        size_t left = f->position < f->size ? f->size - f->position : 0;
        size_t k = n < left ? n : left;
        memcpy(buf, f->data + f->position, k);
        f->position += k;
        return (ssize_t)k;
    }
    return __real_read(fd, buf, n);
}

off_t __wrap_lseek(int fd, off_t off, int whence) {
    struct arta_mapped_file *f = virtual_file(fd);
    if (f) {
        off_t base = whence == SEEK_SET ? 0 : whence == SEEK_CUR ? (off_t)f->position : whence == SEEK_END ? (off_t)f->size : -1;
        if (base < 0 || base + off < 0) { errno = EINVAL; return -1; }
        f->position = (size_t)(base + off);
        return (off_t)f->position;
    }
    return __real_lseek(fd, off, whence);
}

/* The reader maps a whole file at the base address its header records and uses the mapping only if
 * it landed there; otherwise it reads the file into memory and relocates. The bootstrap already
 * made that attempt, so a request for exactly that mapping returns it and any other fails. */
void *__wrap_mmap(void *addr, size_t len, int prot, int flags, int fd, off_t off) {
    struct arta_mapped_file *f = virtual_file(fd);
    if (f) {
        if (f->at_base && addr == (void *)f->data && len == f->size && off == 0 && (flags & MAP_PRIVATE)) return f->data;
        errno = EEXIST;
        return MAP_FAILED;
    }
    return __real_mmap(addr, len, prot, flags, fd, off);
}

int __wrap_munmap(void *addr, size_t len) {
    for (size_t i = 0; i < arta_file_count; i++)
        if ((void *)arta_files[i].data == addr) return 0; /* the pinned mapping stays for the worker's life */
    return __real_munmap(addr, len);
}

int __wrap_close(int fd) {
    struct arta_mapped_file *f = virtual_file(fd);
    if (f) { f->open = 0; return 0; }
    return __real_close(fd);
}

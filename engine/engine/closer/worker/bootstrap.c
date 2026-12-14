/* The closer worker's bootstrap (R-2 §3).
 *
 * Before sealing it runs only fixed loader and bootstrap setup: it maps the pinned data listed in
 * /arta/data/MODULES and records the stack limit. It then seals (seal.c: descriptors, dumpable,
 * personality, the seven-syscall filter with TSYNC). After sealing it runs the minimal runtime
 * startup and the fixed Lean initializers with the calling thread as the sole worker thread, and
 * hands over to ArtaWorker.Main, which imports the pinned host from the mappings, emits readiness,
 * answers the one request and returns the exit status. Every exit is _exit (exit_group). */
#define _GNU_SOURCE
#include "mapped.h"
#include "../sandbox/protocol.h"
#include "../sandbox/seal.h"

#include <fcntl.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <unistd.h>

#include <lean/lean.h>

#ifndef MAP_FIXED_NOREPLACE
#define MAP_FIXED_NOREPLACE 0x100000
#endif

struct arta_mapped_file *arta_files;
size_t arta_file_count;
struct arta_module *arta_modules;
size_t arta_module_count;
char **arta_roots;
size_t arta_root_count;
unsigned long long arta_stack_limit;

int __real_open(const char *path, int flags, ...);
ssize_t __real_read(int fd, void *buf, size_t n);
off_t __real_lseek(int fd, off_t off, int whence);
void *__real_mmap(void *addr, size_t len, int prot, int flags, int fd, off_t off);
int __real_munmap(void *addr, size_t len);
int __real_close(int fd);
int __real_getrlimit(int resource, struct rlimit *r);
void arta_index_files(void);

static void setup_failed(void) { _exit(ARTA_SETUP_FAILED); }

static void *xmalloc(size_t n) {
    void *p = malloc(n ? n : 1);
    if (!p) setup_failed();
    return p;
}

/* Read /arta/data/MODULES (capped at 64 MiB) using raw syscalls before sealing. */
static char *read_manifest(size_t *len) {
    int fd = __real_open(ARTA_DATA_DIR "MODULES", O_RDONLY | O_CLOEXEC);
    if (fd < 0) setup_failed();
    off_t size = __real_lseek(fd, 0, SEEK_END);
    if (size <= 0 || size > (64 << 20) || __real_lseek(fd, 0, SEEK_SET) != 0) setup_failed();
    char *buf = xmalloc((size_t)size + 1);
    size_t got = 0;
    while (got < (size_t)size) {
        ssize_t r = __real_read(fd, buf + got, (size_t)size - got);
        if (r <= 0) setup_failed();
        got += (size_t)r;
    }
    __real_close(fd);
    buf[size] = '\0';
    *len = (size_t)size;
    return buf;
}

/* Maps one pinned file at its recorded base address if that range is free, else anywhere. */
static void map_file(struct arta_mapped_file *f) {
    int fd = __real_open(f->path, O_RDONLY | O_CLOEXEC);
    if (fd < 0) setup_failed();
    off_t size = __real_lseek(fd, 0, SEEK_END);
    unsigned char header[88];
    if (size < (off_t)sizeof header || __real_lseek(fd, 0, SEEK_SET) != 0 ||
        __real_read(fd, header, sizeof header) != (ssize_t)sizeof header || memcmp(header, "olean", 5) != 0)
        setup_failed();
    uint64_t base;
    memcpy(&base, header + 80, sizeof base);
    f->size = (size_t)size;
    void *p = __real_mmap((void *)(uintptr_t)base, f->size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_FIXED_NOREPLACE, fd, 0);
    if (p != MAP_FAILED && p == (void *)(uintptr_t)base) {
        f->at_base = 1;
    } else {
        if (p != MAP_FAILED) __real_munmap(p, f->size);
        p = __real_mmap(NULL, f->size, PROT_READ | PROT_WRITE, MAP_PRIVATE, fd, 0);
        if (p == MAP_FAILED) setup_failed();
        f->at_base = 0;
    }
    f->data = p;
    __real_close(fd);
}

static char *dup_range(const char *s, size_t n) {
    char *d = xmalloc(n + 1);
    memcpy(d, s, n);
    d[n] = '\0';
    return d;
}

static char *join_data(const char *rel, size_t n) {
    size_t k = sizeof ARTA_DATA_DIR - 1;
    char *d = xmalloc(k + n + 1);
    memcpy(d, ARTA_DATA_DIR, k);
    memcpy(d + k, rel, n);
    d[k + n] = '\0';
    return d;
}

static int safe_relative(const char *s, size_t n) {
    if (n == 0 || s[0] == '/') return 0;
    for (size_t i = 0; i < n; i++) {
        if (s[i] == '\0') return 0;
        if ((i == 0 || s[i - 1] == '/') && s[i] == '.' && i + 1 < n && s[i + 1] == '.') return 0;
    }
    return 1;
}

static size_t parse_count(const char **p) {
    size_t v = 0;
    if (**p < '0' || **p > '9') setup_failed();
    while (**p >= '0' && **p <= '9') {
        v = v * 10 + (size_t)(**p - '0');
        if (v > 1000000) setup_failed();
        (*p)++;
    }
    return v;
}

/* Parse /arta/data/MODULES and privately mmap every listed olean/IR file before sealing. */
static void map_data(void) {
    size_t len;
    char *text = read_manifest(&len);
    size_t lines = 0;
    for (size_t i = 0; i < len; i++) lines += text[i] == '\n';
    arta_files = xmalloc(sizeof *arta_files * lines);
    arta_modules = xmalloc(sizeof *arta_modules * lines);
    arta_roots = xmalloc(sizeof *arta_roots * lines);
    size_t pending = 0;
    for (char *line = text; line < text + len;) {
        char *end = memchr(line, '\n', (size_t)(text + len - line));
        if (!end) setup_failed();
        size_t n = (size_t)(end - line);
        if (n > 5 && memcmp(line, "root ", 5) == 0) {
            if (pending) setup_failed();
            arta_roots[arta_root_count++] = dup_range(line + 5, n - 5);
        } else if (n > 7 && memcmp(line, "module ", 7) == 0) {
            if (pending) setup_failed();
            const char *sp = memchr(line + 7, ' ', n - 7);
            if (!sp) setup_failed();
            struct arta_module *m = &arta_modules[arta_module_count++];
            m->name = dup_range(line + 7, (size_t)(sp - line - 7));
            const char *q = sp + 1;
            m->oleans = parse_count(&q);
            if (*q++ != ' ') setup_failed();
            m->irs = parse_count(&q);
            if (q != end || m->oleans == 0) setup_failed();
            m->first_file = arta_file_count;
            pending = m->oleans + m->irs;
        } else if (n > 5 && memcmp(line, "file ", 5) == 0) {
            if (!pending || !safe_relative(line + 5, n - 5)) setup_failed();
            struct arta_mapped_file *f = &arta_files[arta_file_count++];
            memset(f, 0, sizeof *f);
            f->path = join_data(line + 5, n - 5);
            map_file(f);
            pending--;
        } else {
            setup_failed();
        }
        line = end + 1;
    }
    if (pending || arta_root_count == 0 || arta_module_count == 0) setup_failed();
}

/* ---------- the Lean side's interface ---------- */

static lean_object *string_array(char **items, size_t n) {
    lean_object *a = lean_alloc_array(n, n);
    for (size_t i = 0; i < n; i++) lean_array_set_core(a, i, lean_mk_string(items[i]));
    return a;
}

/* Array (String × Array String × Array String): each module with its olean and IR paths. */
LEAN_EXPORT lean_object *arta_worker_modules(lean_object *unit) {
    (void)unit;
    lean_object *a = lean_alloc_array(arta_module_count, arta_module_count);
    for (size_t i = 0; i < arta_module_count; i++) {
        struct arta_module *m = &arta_modules[i];
        lean_object *oleans = lean_alloc_array(m->oleans, m->oleans);
        for (size_t k = 0; k < m->oleans; k++)
            lean_array_set_core(oleans, k, lean_mk_string(arta_files[m->first_file + k].path));
        lean_object *irs = lean_alloc_array(m->irs, m->irs);
        for (size_t k = 0; k < m->irs; k++)
            lean_array_set_core(irs, k, lean_mk_string(arta_files[m->first_file + m->oleans + k].path));
        lean_object *parts = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(parts, 0, oleans);
        lean_ctor_set(parts, 1, irs);
        lean_object *entry = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(entry, 0, lean_mk_string(m->name));
        lean_ctor_set(entry, 1, parts);
        lean_array_set_core(a, i, entry);
    }
    return a;
}

/* Return the fixed root module names parsed from /arta/data/MODULES as a Lean Array String. */
LEAN_EXPORT lean_object *arta_worker_roots(lean_object *unit) {
    (void)unit;
    return string_array(arta_roots, arta_root_count);
}

static lean_object *io_error(const char *msg) {
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg)));
}

/* FFI wrappers exposing the post-seal framed pipe protocol (`seal.c`) to `ArtaWorker.Main`. */
LEAN_EXPORT lean_object *arta_worker_send_ready(lean_object *unit, lean_object *world) {
    (void)unit; (void)world;
    return arta_send_ready() == 0 ? lean_io_result_mk_ok(lean_box(0)) : io_error("readiness not delivered");
}

LEAN_EXPORT lean_object *arta_worker_read_request(lean_object *unit, lean_object *world) {
    (void)unit; (void)world;
    size_t n = 0;
    unsigned char *payload = arta_read_request(&n, malloc);
    if (!payload) return io_error("malformed request frame");
    lean_object *bytes = lean_alloc_sarray(1, n, n);
    memcpy(lean_sarray_cptr(bytes), payload, n);
    free(payload);
    return lean_io_result_mk_ok(bytes);
}

LEAN_EXPORT lean_object *arta_worker_send_reply(b_lean_obj_arg bytes, lean_object *world) {
    (void)world;
    return arta_send_reply(lean_sarray_cptr(bytes), lean_sarray_size(bytes)) == 0
        ? lean_io_result_mk_ok(lean_box(0)) : io_error("reply not delivered");
}

/* ---------- startup ---------- */

void lean_initialize(void);
void lean_io_mark_end_initialization(void);
lean_object *initialize_ArtaWorker_Main(uint8_t builtin);
lean_object *arta_worker_main(lean_object *world);

int main(int argc, char **argv) {
    (void)argv;
    if (argc != 1) setup_failed();
    /* Before sealing: fixed bootstrap setup only. */
    map_data();
    arta_index_files();
    struct rlimit stack;
    if (__real_getrlimit(RLIMIT_STACK, &stack) != 0) setup_failed();
    arta_stack_limit = stack.rlim_cur;
    arta_seal();
    /* After sealing: the minimal runtime and the fixed initializers, on this thread alone. */
    lean_initialize();
    lean_set_panic_messages(false);
    lean_object *r = initialize_ArtaWorker_Main(1);
    if (!lean_io_result_is_ok(r)) setup_failed();
    lean_dec_ref(r);
    lean_io_mark_end_initialization();
    /* One worker, never started. R-2 §3 asks for lean_init_task_manager_using(0), but at Lean 4.36
     * zero workers means no task manager at all, and IO.Promise.new then ends the process with an
     * internal panic. Ordinary elaboration needs promises: every isDefEq on an application reaches
     * getFunInfo, which caches through Environment.realizeValue. A task manager creates its worker
     * thread only when a task is queued; promises, and tasks already finished, queue nothing. Any
     * queued task would need clone, which the filter denies, so the calling thread stays the sole
     * thread and a call that needs another ends with no verdict. */
    lean_init_task_manager_using(1);
    r = arta_worker_main(lean_io_mk_world());
    if (!lean_io_result_is_ok(r)) _exit(3);
    _exit((int)lean_unbox_uint32(lean_io_result_get_value(r)));
}

/* The worker's allocator (R-2 §3, "Worker runtime", R2b-F2 option b; R2c-F2).
 *
 * It replaces both the C library's malloc family, by interposition, and the runtime's mimalloc
 * translation unit, by defining the seven symbols the rest of the pinned runtime imports from it
 * (lean_alloc_small_object_core, lean_g_tls, lean_mi_theap_cache_init, mi_malloc, mi_free,
 * mi_free_size, mi_new_n), so the linker never pulls that member in. Pages come only from brk or
 * from the exact anonymous read/write mmap of the filter, with the fd passed as a sign-extended -1,
 * and are released only with munmap. There is no PROT_NONE reservation, no protection change, no
 * madvise and no random seeding.
 *
 * Layout: memory is carved into 64 KiB-aligned spans whose header records what they hold. A small
 * span is a slab of equal blocks of one size class; a large span holds one allocation. Any pointer
 * the allocator returned lies within the first 64 KiB of its span, so its header is found by
 * masking. The worker is single-threaded (clone is outside the filter), so there are no locks. */
#define _GNU_SOURCE
#include <errno.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>
#include <sys/syscall.h>
#include <unistd.h>

#include <lean/lean.h>

#define SPAN ((size_t)1 << 16)
#define SPAN_MASK (~(uintptr_t)(SPAN - 1))
#define HEADER 64 /* bytes reserved at the start of every span */
#define MAGIC_SLAB 0x41525441534c4142ULL  /* "ARTASLAB" */
#define MAGIC_LARGE 0x415254414c415247ULL /* "ARTALARG" */
#define BRK_CHUNK ((size_t)8 << 20)

struct span {
    uint64_t magic;
    uint32_t size_class; /* slab: index into g_sizes */
    uint32_t reserved;
    size_t mapping;      /* large: bytes mapped, including the header and alignment slack */
    unsigned char *base; /* large: start of the mapping */
};

/* Size classes: multiples of 16 up to 1 KiB, then quarter steps up to 16 KiB. */
static const uint32_t g_sizes[] = {
    16, 32, 48, 64, 80, 96, 112, 128, 144, 160, 176, 192, 208, 224, 240, 256,
    272, 288, 304, 320, 336, 352, 368, 384, 400, 416, 432, 448, 464, 480, 496, 512,
    528, 544, 560, 576, 592, 608, 624, 640, 656, 672, 688, 704, 720, 736, 752, 768,
    784, 800, 816, 832, 848, 864, 880, 896, 912, 928, 944, 960, 976, 992, 1008, 1024,
    1280, 1536, 1792, 2048, 2560, 3072, 3584, 4096, 5120, 6144, 7168, 8192, 10240, 12288, 14336, 16384};
#define CLASSES (sizeof g_sizes / sizeof g_sizes[0])
#define SMALL_MAX 16384

struct free_block { struct free_block *next; };
static struct free_block *g_free[CLASSES];

/* The current brk chunk being carved into spans. */
static unsigned char *g_chunk_next, *g_chunk_end;

static long sys_mmap_exact(size_t len) {
    /* Every argument as a full 64-bit value: hint 0, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS,
     * fd -1 sign-extended, offset 0. */
    return syscall(SYS_mmap, 0UL, (unsigned long)len, 0x3UL, 0x22UL, 0xffffffffffffffffUL, 0UL);
}

static int sys_munmap(void *p, size_t len) { return (int)syscall(SYS_munmap, (unsigned long)p, (unsigned long)len); }

/* An exact mapping of `len` bytes starting on a 64 KiB boundary; the slack is unmapped. */
static unsigned char *map_aligned(size_t len, unsigned char **mapping_base, size_t *mapping_len) {
    size_t total = len + SPAN;
    long r = sys_mmap_exact(total);
    if (r == -1 || r == 0) return NULL;
    unsigned char *raw = (unsigned char *)r;
    unsigned char *aligned = (unsigned char *)(((uintptr_t)raw + SPAN - 1) & SPAN_MASK);
    size_t head = (size_t)(aligned - raw), tail = total - head - len;
    if (head && sys_munmap(raw, head) != 0) return NULL;
    if (tail && sys_munmap(aligned + len, tail) != 0) return NULL;
    if (mapping_base) *mapping_base = aligned;
    if (mapping_len) *mapping_len = len;
    return aligned;
}

/* A fresh slab-sized span: from brk while it grows, otherwise from an exact mapping. */
static unsigned char *new_span(void) {
    if (g_chunk_next == NULL || g_chunk_next + SPAN > g_chunk_end) {
        unsigned char *top = (unsigned char *)syscall(SYS_brk, 0UL);
        unsigned char *start = (unsigned char *)(((uintptr_t)top + SPAN - 1) & SPAN_MASK);
        unsigned char *want = start + BRK_CHUNK;
        if (top != NULL && (unsigned char *)syscall(SYS_brk, (unsigned long)want) == want) {
            g_chunk_next = start;
            g_chunk_end = want;
        } else {
            return map_aligned(SPAN, NULL, NULL);
        }
    }
    unsigned char *s = g_chunk_next;
    g_chunk_next += SPAN;
    return s;
}

/* Map request size `n` to an index in `g_sizes`, or `-1` when `n > SMALL_MAX` (16 KiB). */
static int class_of(size_t n) {
    if (n == 0) n = 1;
    if (n <= 1024) return (int)((n + 15) / 16) - 1;
    for (size_t i = 64; i < CLASSES; i++)
        if (n <= g_sizes[i]) return (int)i;
    return -1;
}

/* Pop a free block from size class `c`, carving a fresh 64 KiB slab span when empty. */
static void *small_alloc(int c) {
    struct free_block *b = g_free[c];
    if (!b) {
        unsigned char *s = new_span();
        if (!s) return NULL;
        struct span *h = (struct span *)s;
        memset(h, 0, sizeof *h);
        h->magic = MAGIC_SLAB;
        h->size_class = (uint32_t)c;
        size_t size = g_sizes[c];
        /* Blocks start at HEADER, rounded so that a power-of-two class stays aligned to its size
         * (up to 4 KiB), which aligned allocation relies on. */
        size_t first = HEADER;
        if ((size & (size - 1)) == 0 && size <= 4096 && size > first) first = size;
        for (size_t off = first; off + size <= SPAN; off += size) {
            struct free_block *f = (struct free_block *)(s + off);
            f->next = b;
            b = f;
        }
        if (!b) return NULL;
    }
    g_free[c] = b->next;
    return b;
}

/* Allocate a dedicated 64 KiB-aligned anonymous mapping; keeping `offset < SPAN` guarantees
 * `span_of` always finds the `struct span` header at byte 0 of the mapping. */
static void *large_alloc(size_t n, size_t align) {
    size_t offset = HEADER;
    if (align > offset) offset = align;
    if (offset >= SPAN || n > SIZE_MAX - offset - SPAN) return NULL;
    size_t len = (offset + n + 4095) & ~(size_t)4095;
    unsigned char *base;
    size_t mapping;
    unsigned char *s = map_aligned(len, &base, &mapping);
    if (!s) return NULL;
    struct span *h = (struct span *)s;
    h->magic = MAGIC_LARGE;
    h->size_class = 0;
    h->mapping = mapping;
    h->base = base;
    return s + offset;
}

/* Mask `p` down to its 64 KiB span boundary to locate the `struct span` header. */
static struct span *span_of(void *p) { return (struct span *)((uintptr_t)p & SPAN_MASK); }

static void *alloc_aligned(size_t n, size_t align) {
    if (align <= 16) {
        int c = class_of(n);
        return c >= 0 ? small_alloc(c) : large_alloc(n, 16);
    }
    if (align & (align - 1)) { errno = EINVAL; return NULL; }
    /* A power-of-two class of at least `align` bytes, up to 4 KiB, is aligned to its size. */
    size_t want = n < align ? align : n;
    if (align <= 4096 && want <= 4096) {
        size_t pow = 16;
        while (pow < want) pow <<= 1;
        int c = class_of(pow);
        if (c >= 0 && g_sizes[c] == pow) return small_alloc(c);
    }
    return large_alloc(n, align);
}

void *malloc(size_t n) {
    void *p = alloc_aligned(n, 16);
    if (!p) errno = ENOMEM;
    return p;
}

void free(void *p) {
    if (!p) return;
    struct span *h = span_of(p);
    if (h->magic == MAGIC_SLAB) {
        struct free_block *b = p;
        b->next = g_free[h->size_class];
        g_free[h->size_class] = b;
    } else if (h->magic == MAGIC_LARGE) {
        sys_munmap(h->base, h->mapping);
    } else {
        __builtin_trap(); /* not ours: no recovery in a sealed worker */
    }
}

void free_sized(void *p, size_t n) { (void)n; free(p); }
void free_aligned_sized(void *p, size_t a, size_t n) { (void)a; (void)n; free(p); }

void *calloc(size_t count, size_t size) {
    if (size && count > SIZE_MAX / size) { errno = ENOMEM; return NULL; }
    void *p = malloc(count * size);
    if (p) memset(p, 0, count * size);
    return p;
}

size_t malloc_usable_size(void *p) {
    if (!p) return 0;
    struct span *h = span_of(p);
    if (h->magic == MAGIC_SLAB) return g_sizes[h->size_class];
    return (size_t)(h->base + h->mapping - (unsigned char *)p);
}

void *realloc(void *p, size_t n) {
    if (!p) return malloc(n);
    if (n == 0) { free(p); return NULL; }
    size_t old = malloc_usable_size(p);
    if (n <= old && (span_of(p)->magic == MAGIC_LARGE || n > old / 2)) return p;
    void *q = malloc(n);
    if (!q) return NULL;
    memcpy(q, p, old < n ? old : n);
    free(p);
    return q;
}

void *reallocarray(void *p, size_t count, size_t size) {
    if (size && count > SIZE_MAX / size) { errno = ENOMEM; return NULL; }
    return realloc(p, count * size);
}

int posix_memalign(void **out, size_t align, size_t n) {
    if (align < sizeof(void *) || (align & (align - 1))) return EINVAL;
    void *p = alloc_aligned(n, align);
    if (!p) return ENOMEM;
    *out = p;
    return 0;
}

void *aligned_alloc(size_t align, size_t n) {
    void *p = alloc_aligned(n, align);
    if (!p) errno = ENOMEM;
    return p;
}

void *memalign(size_t align, size_t n) { return aligned_alloc(align, n); }
void *valloc(size_t n) { return aligned_alloc(4096, n); }
void *pvalloc(size_t n) { return aligned_alloc(4096, (n + 4095) & ~(size_t)4095); }

/* ---------- the runtime's allocator entry points ---------- */

struct mi_theap_s;
typedef struct lean_runtime_tls {
    uint64_t heartbeat;
    struct mi_theap_s *mi_theap_default;
} lean_runtime_tls;

__thread lean_runtime_tls lean_g_tls = {0, NULL};

void lean_mi_theap_cache_init(void) {}

void *mi_malloc(size_t n) { return malloc(n); }
void mi_free(void *p) { free(p); }
void mi_free_size(void *p, size_t n) { (void)n; free(p); }

LEAN_EXPORT lean_object *lean_alloc_small_object_core(unsigned sz) {
    lean_g_tls.heartbeat++;
    lean_object *o = (lean_object *)malloc(sz);
    if (!o) lean_internal_panic_out_of_memory();
    o->m_cs_sz = (uint16_t)sz;
    return o;
}

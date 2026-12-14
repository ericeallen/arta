/* The seven-syscall cBPF program of R-2 §3 and its installation.
 *
 * Only `read` (fd 3), `write` (fd 4), anonymous read/write `mmap(NULL, len > 0, PROT_RW,
 * MAP_PRIVATE|MAP_ANONYMOUS, -1, 0)`, `brk`, `munmap`, `exit`, and `exit_group` are permitted,
 * after checking the native `AUDIT_ARCH_*` (and rejecting x32 syscalls on x86-64). Every other
 * path ends in `SECCOMP_RET_KILL_PROCESS`.
 *
 * Every scalar argument the program tests is compared as two 32-bit words of the 64-bit
 * `seccomp_data.args` entry. Both supported ABIs are little-endian, so the low word is at the
 * entry's offset and the high word four bytes later. Instructions are emitted with symbolic
 * forward labels (`struct builder`) and resolved in one pass (`resolve`) so jump offsets are
 * never hand-counted and backward or out-of-range jumps fail safe with length 0. */
#define _GNU_SOURCE
#include "filter.h"

#if defined(ARTA_TEST_OMIT_TSYNC) && defined(ARTA_PRODUCTION_FILTER)
#error "a production filter build must install the filter with SECCOMP_FILTER_FLAG_TSYNC"
#endif

#include <linux/audit.h>
#include <linux/seccomp.h>
#include <stddef.h>
#include <sys/prctl.h>
#include <sys/syscall.h>
#include <unistd.h>

#ifndef SECCOMP_RET_KILL_PROCESS
#define SECCOMP_RET_KILL_PROCESS 0x80000000U
#endif
#define X32_SYSCALL_BIT 0x40000000U
#define ARTA_PROT_RW 0x3U          /* PROT_READ | PROT_WRITE */
#define ARTA_MAP_PRIVATE_ANON 0x22U /* MAP_PRIVATE | MAP_ANONYMOUS on both ABIs */

struct arta_abi_numbers {
    uint32_t audit_arch;
    int x32_check;
    uint32_t read, write, brk, mmap, munmap, exit, exit_group;
};

/* The table in R-2 §3. */
static const struct arta_abi_numbers g_numbers[] = {
    [ARTA_ABI_X86_64] = {AUDIT_ARCH_X86_64, 1, 0, 1, 12, 9, 11, 60, 231},
    [ARTA_ABI_AARCH64] = {AUDIT_ARCH_AARCH64, 0, 63, 64, 214, 222, 215, 93, 94},
};

enum label { NEXT, KILL, ALLOW, READ, WRITE, MMAP, LEN_HIGH, LEN_OK, LABEL_COUNT };

struct pending {
    uint16_t code;
    uint32_t k;
    enum label jt, jf;
    enum label defines; /* NEXT when this instruction defines no label */
};

struct builder {
    struct pending code[ARTA_FILTER_MAX];
    size_t len;
    int overflow;
    enum label next_label;
};

static void at(struct builder *b, enum label l) { b->next_label = l; }

static void emit(struct builder *b, uint16_t code, uint32_t k, enum label jt, enum label jf) {
    if (b->len >= ARTA_FILTER_MAX) { b->overflow = 1; return; }
    b->code[b->len++] = (struct pending){code, k, jt, jf, b->next_label};
    b->next_label = NEXT;
}

static void load(struct builder *b, uint32_t offset) { emit(b, BPF_LD | BPF_W | BPF_ABS, offset, NEXT, NEXT); }
static void jeq(struct builder *b, uint32_t k, enum label t, enum label f) { emit(b, BPF_JMP | BPF_JEQ | BPF_K, k, t, f); }
static void ret(struct builder *b, uint32_t k) { emit(b, BPF_RET | BPF_K, k, NEXT, NEXT); }

static uint32_t low(int arg) { return (uint32_t)(offsetof(struct seccomp_data, args) + 8 * arg); }
static uint32_t high(int arg) { return low(arg) + 4; }

/* A 64-bit argument equal to `value`, else KILL; `then` is where equality continues. */
static void arg_equals(struct builder *b, int arg, uint64_t value, enum label then) {
    load(b, high(arg));
    jeq(b, (uint32_t)(value >> 32), NEXT, KILL);
    load(b, low(arg));
    jeq(b, (uint32_t)value, then, KILL);
}

/* Patch symbolic forward labels into relative cBPF 8-bit jump offsets; fail safe (return 0) on
 * buffer overflow, undefined label, backward jump, or offset exceeding 255. */
static size_t resolve(const struct builder *b, struct sock_filter out[ARTA_FILTER_MAX]) {
    if (b->overflow) return 0;
    size_t where[LABEL_COUNT];
    for (int l = 0; l < LABEL_COUNT; l++) where[l] = (size_t)-1;
    for (size_t i = 0; i < b->len; i++)
        if (b->code[i].defines != NEXT) where[b->code[i].defines] = i;
    for (size_t i = 0; i < b->len; i++) {
        const struct pending *p = &b->code[i];
        uint8_t jump[2] = {0, 0};
        enum label targets[2] = {p->jt, p->jf};
        for (int j = 0; j < 2; j++) {
            if (targets[j] == NEXT) continue;
            size_t target = where[targets[j]];
            if (target == (size_t)-1 || target <= i || target - i - 1 > 255) return 0;
            jump[j] = (uint8_t)(target - i - 1);
        }
        out[i] = (struct sock_filter){p->code, jump[0], jump[1], p->k};
    }
    return b->len;
}

size_t arta_filter_program(enum arta_abi abi, struct sock_filter out[ARTA_FILTER_MAX]) {
    if (abi != ARTA_ABI_X86_64 && abi != ARTA_ABI_AARCH64) return 0;
    const struct arta_abi_numbers *n = &g_numbers[abi];
    struct builder b = {.len = 0, .overflow = 0, .next_label = NEXT};

    load(&b, offsetof(struct seccomp_data, arch));
    jeq(&b, n->audit_arch, NEXT, KILL);
    load(&b, offsetof(struct seccomp_data, nr));
    if (n->x32_check) emit(&b, BPF_JMP | BPF_JSET | BPF_K, X32_SYSCALL_BIT, KILL, NEXT);
    jeq(&b, n->read, READ, NEXT);
    jeq(&b, n->write, WRITE, NEXT);
    jeq(&b, n->mmap, MMAP, NEXT);
    jeq(&b, n->brk, ALLOW, NEXT);
    jeq(&b, n->munmap, ALLOW, NEXT);
    jeq(&b, n->exit, ALLOW, NEXT);
    jeq(&b, n->exit_group, ALLOW, KILL);

    at(&b, READ);  /* read: only the request descriptor */
    arg_equals(&b, 0, ARTA_REQUEST_FD, ALLOW);
    at(&b, WRITE); /* write: only the reply descriptor */
    arg_equals(&b, 0, ARTA_REPLY_FD, ALLOW);

    at(&b, MMAP);  /* mmap(NULL, len > 0, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0) */
    arg_equals(&b, 0, 0, NEXT);
    load(&b, low(1));
    jeq(&b, 0, LEN_HIGH, LEN_OK);
    at(&b, LEN_HIGH);
    load(&b, high(1));
    jeq(&b, 0, KILL, LEN_OK);
    at(&b, LEN_OK);
    arg_equals(&b, 2, ARTA_PROT_RW, NEXT);
    arg_equals(&b, 3, ARTA_MAP_PRIVATE_ANON, NEXT);
    arg_equals(&b, 4, UINT64_C(0xffffffffffffffff), NEXT);
    arg_equals(&b, 5, 0, ALLOW);

    at(&b, KILL);
    ret(&b, SECCOMP_RET_KILL_PROCESS);
    at(&b, ALLOW);
    ret(&b, SECCOMP_RET_ALLOW);
    return resolve(&b, out);
}

enum arta_abi arta_native_abi(void) {
#if defined(__x86_64__) && !defined(__ILP32__)
    return ARTA_ABI_X86_64;
#elif defined(__aarch64__) && defined(__AARCH64EL__) && !defined(__ILP32__)
    return ARTA_ABI_AARCH64;
#else
#error "the closer worker supports only the native x86-64 and little-endian arm64 ABIs"
#endif
}

int arta_filter_install(void) {
    struct sock_filter code[ARTA_FILTER_MAX];
    size_t len = arta_filter_program(arta_native_abi(), code);
    if (len == 0) return -1;
    struct sock_fprog prog = {.len = (unsigned short)len, .filter = code};
    if (prctl(PR_SET_NO_NEW_PRIVS, 1L, 0L, 0L, 0L) != 0) return -1;
    /* With TSYNC the kernel returns 0 only if every thread of the process now runs the filter. */
#ifdef ARTA_TEST_OMIT_TSYNC
    /* Test builds only (the Makefile's arta-probe-no-tsync): the R-2 §6 sensitivity control needs
     * a probe whose tsync scenario must then fail. Never in a worker or a production probe. */
    long r = syscall(SYS_seccomp, (long)SECCOMP_SET_MODE_FILTER, 0L, &prog);
#else
    long r = syscall(SYS_seccomp, (long)SECCOMP_SET_MODE_FILTER, (long)SECCOMP_FILTER_FLAG_TSYNC, &prog);
#endif
    return r == 0 ? 0 : -1;
}

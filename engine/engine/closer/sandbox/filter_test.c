/* Evaluates both ABIs' programs on synthetic seccomp_data with a cBPF interpreter, so that the
 * x86-64 program is checked even where only arm64 kernels are available. The kernel runs on the
 * native ABI are separate controls (control.sh). Prints each program's SHA-256 and exits nonzero
 * on the first wrong decision. */
#define _GNU_SOURCE
#include "filter.h"
#include "sha256.h"

#include <linux/audit.h>
#include <linux/seccomp.h>
#include <stdio.h>
#include <string.h>

#ifndef SECCOMP_RET_KILL_PROCESS
#define SECCOMP_RET_KILL_PROCESS 0x80000000U
#endif
#define KILL SECCOMP_RET_KILL_PROCESS
#define ALLOW SECCOMP_RET_ALLOW

static unsigned run(const struct sock_filter *f, size_t len, const struct seccomp_data *d) {
    const unsigned char *bytes = (const unsigned char *)d;
    uint32_t a = 0;
    for (size_t pc = 0; pc < len; pc++) {
        const struct sock_filter *i = &f[pc];
        switch (i->code) {
        case BPF_LD | BPF_W | BPF_ABS:
            if (i->k + 4 > sizeof *d) return 0xdead;
            memcpy(&a, bytes + i->k, 4);
            break;
        case BPF_JMP | BPF_JEQ | BPF_K: pc += a == i->k ? i->jt : i->jf; break;
        case BPF_JMP | BPF_JSET | BPF_K: pc += (a & i->k) ? i->jt : i->jf; break;
        case BPF_RET | BPF_K: return i->k;
        default: return 0xdead;
        }
    }
    return 0xdead; /* fell off the end */
}

struct abi { const char *name; enum arta_abi abi; uint32_t arch, foreign_arch;
             int read, write, brk, mmap, munmap, exit, exit_group, openat, mprotect, socket, clone; };

static const struct abi g_abis[] = {
    {"x86-64", ARTA_ABI_X86_64, AUDIT_ARCH_X86_64, AUDIT_ARCH_I386, 0, 1, 12, 9, 11, 60, 231, 257, 10, 41, 56},
    {"arm64", ARTA_ABI_AARCH64, AUDIT_ARCH_AARCH64, AUDIT_ARCH_ARM, 63, 64, 214, 222, 215, 93, 94, 56, 226, 198, 220},
};

static int g_failures;

static void expect(const char *abi, const char *what, unsigned got, unsigned want) {
    if (got != want) { printf("FAIL %s %s: got 0x%08x want 0x%08x\n", abi, what, got, want); g_failures++; }
    else printf("ok   %s %s -> %s\n", abi, what, want == ALLOW ? "allow" : "kill");
}

static struct seccomp_data call(uint32_t arch, int nr, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3,
                                uint64_t a4, uint64_t a5) {
    struct seccomp_data d;
    memset(&d, 0, sizeof d);
    d.arch = arch; d.nr = nr;
    d.args[0] = a0; d.args[1] = a1; d.args[2] = a2; d.args[3] = a3; d.args[4] = a4; d.args[5] = a5;
    return d;
}

int main(void) {
    const uint64_t M1 = 0xffffffffffffffffULL;
    for (size_t k = 0; k < sizeof g_abis / sizeof g_abis[0]; k++) {
        const struct abi *x = &g_abis[k];
        struct sock_filter f[ARTA_FILTER_MAX];
        size_t len = arta_filter_program(x->abi, f);
        if (len == 0) { printf("FAIL %s: program did not assemble\n", x->name); return 1; }
        struct arta_sha256 s;
        unsigned char dg[32];
        arta_sha256_init(&s);
        arta_sha256_update(&s, (const unsigned char *)f, len * sizeof f[0]);
        arta_sha256_final(&s, dg);
        printf("program %s %zu instructions sha256 ", x->name, len);
        for (int i = 0; i < 32; i++) printf("%02x", dg[i]);
        printf("\n");
#define C(what, want, ...) do { struct seccomp_data d = call(__VA_ARGS__); expect(x->name, what, run(f, len, &d), want); } while (0)
        C("read fd 3", ALLOW, x->arch, x->read, 3, 0, 1, 0, 0, 0);
        C("read fd 0", KILL, x->arch, x->read, 0, 0, 1, 0, 0, 0);
        C("read fd 4", KILL, x->arch, x->read, 4, 0, 1, 0, 0, 0);
        C("read fd 3 with high word", KILL, x->arch, x->read, (1ULL << 32) | 3, 0, 1, 0, 0, 0);
        C("write fd 4", ALLOW, x->arch, x->write, 4, 0, 1, 0, 0, 0);
        C("write fd 2", KILL, x->arch, x->write, 2, 0, 1, 0, 0, 0);
        C("write fd 3", KILL, x->arch, x->write, 3, 0, 1, 0, 0, 0);
        C("write fd 4 with high word", KILL, x->arch, x->write, (1ULL << 32) | 4, 0, 1, 0, 0, 0);
        C("brk", ALLOW, x->arch, x->brk, 0x1234000, 0, 0, 0, 0, 0);
        C("munmap", ALLOW, x->arch, x->munmap, 0x7f0000000000ULL, 4096, 0, 0, 0, 0);
        C("exit", ALLOW, x->arch, x->exit, 0, 0, 0, 0, 0, 0);
        C("exit_group", ALLOW, x->arch, x->exit_group, 159, 0, 0, 0, 0, 0);
        C("mmap exact", ALLOW, x->arch, x->mmap, 0, 1 << 20, 3, 0x22, M1, 0);
        C("mmap length only in high word", ALLOW, x->arch, x->mmap, 0, 1ULL << 32, 3, 0x22, M1, 0);
        C("mmap zero length", KILL, x->arch, x->mmap, 0, 0, 3, 0x22, M1, 0);
        C("mmap fd high word zero", KILL, x->arch, x->mmap, 0, 1 << 20, 3, 0x22, 0xffffffffULL, 0);
        C("mmap fd low word zero", KILL, x->arch, x->mmap, 0, 1 << 20, 3, 0x22, 0xffffffff00000000ULL, 0);
        C("mmap flags high word", KILL, x->arch, x->mmap, 0, 1 << 20, 3, (1ULL << 32) | 0x22, M1, 0);
        C("mmap prot high word", KILL, x->arch, x->mmap, 0, 1 << 20, (1ULL << 32) | 3, 0x22, M1, 0);
        C("mmap prot exec", KILL, x->arch, x->mmap, 0, 1 << 20, 5, 0x22, M1, 0);
        C("mmap prot none", KILL, x->arch, x->mmap, 0, 1 << 20, 0, 0x22, M1, 0);
        C("mmap shared", KILL, x->arch, x->mmap, 0, 1 << 20, 3, 0x21, M1, 0);
        C("mmap noreserve", KILL, x->arch, x->mmap, 0, 1 << 20, 3, 0x4022, M1, 0);
        C("mmap file fd", KILL, x->arch, x->mmap, 0, 1 << 20, 3, 0x02, 7, 0);
        C("mmap hint low", KILL, x->arch, x->mmap, 0x10000, 1 << 20, 3, 0x22, M1, 0);
        C("mmap hint high", KILL, x->arch, x->mmap, 1ULL << 40, 1 << 20, 3, 0x22, M1, 0);
        C("mmap offset high", KILL, x->arch, x->mmap, 0, 1 << 20, 3, 0x22, M1, 1ULL << 32);
        C("mmap offset low", KILL, x->arch, x->mmap, 0, 1 << 20, 3, 0x22, M1, 4096);
        C("openat", KILL, x->arch, x->openat, 0, 0, 0, 0, 0, 0);
        C("mprotect", KILL, x->arch, x->mprotect, 0, 4096, 5, 0, 0, 0);
        C("socket", KILL, x->arch, x->socket, 2, 1, 0, 0, 0, 0);
        C("clone", KILL, x->arch, x->clone, 17, 0, 0, 0, 0, 0);
        C("read on foreign arch", KILL, x->foreign_arch, x->read, 3, 0, 1, 0, 0, 0);
        C("exit_group on foreign arch", KILL, x->foreign_arch, x->exit_group, 0, 0, 0, 0, 0, 0);
        C("unknown arch", KILL, 0x12345678, x->read, 3, 0, 1, 0, 0, 0);
        if (x->abi == ARTA_ABI_X86_64) {
            C("x32 read", KILL, x->arch, 0x40000000 | x->read, 3, 0, 1, 0, 0, 0);
            C("x32 exit_group", KILL, x->arch, 0x40000000 | x->exit_group, 0, 0, 0, 0, 0, 0);
        }
#undef C
    }
    printf("%s\n", g_failures ? "FAILED" : "all decisions as specified");
    return g_failures ? 1 : 0;
}

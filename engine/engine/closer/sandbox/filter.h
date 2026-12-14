/* The seven-syscall seccomp profile of R-2 §3 ("Linux syscall allowlist").
 *
 * One installed profile selects one native 64-bit ABI. The program is a pure function of that
 * choice: the bootstrap installs the program for the ABI it was built for, and the launcher, the
 * userspace filter test and the evidence all compute the same bytes from this one definition. */
#ifndef ARTA_CLOSER_FILTER_H
#define ARTA_CLOSER_FILTER_H

#include <stddef.h>
#include <stdint.h>
#include <linux/filter.h>

#include "protocol.h"

/* Native 64-bit little-endian Linux ABIs supported by the closer worker. */
enum arta_abi { ARTA_ABI_X86_64, ARTA_ABI_AARCH64 };

/* Upper bound on the program length; the generator fails rather than truncate. */
#define ARTA_FILTER_MAX 96

/* Writes the program for `abi` into `out` and returns its length, or 0 if it does not fit. */
size_t arta_filter_program(enum arta_abi abi, struct sock_filter out[ARTA_FILTER_MAX]);

/* The ABI this translation unit was compiled for. */
enum arta_abi arta_native_abi(void);

/* Installs the native program with SECCOMP_FILTER_FLAG_TSYNC after setting no_new_privs.
 * Returns 0 only when the kernel returned zero for the whole process. */
int arta_filter_install(void);

#endif

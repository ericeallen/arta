/* The bootstrap's last steps before the filter (R-2 §3, "Before a request"), shared by the Lean
 * worker and the sandbox probe so that the controls exercise the production sealing code. */
#ifndef ARTA_CLOSER_SEAL_H
#define ARTA_CLOSER_SEAL_H

#include <stddef.h>
#include <stdint.h>

/* Exit status of a worker whose setup failed before readiness. */
#define ARTA_SETUP_FAILED 125

/* Checks fds 3 and 4, discards every other descriptor and the current directory reference, marks
 * the process nondumpable, clears READ_IMPLIES_EXEC and installs the seven-syscall filter for the
 * whole process. Exits with ARTA_SETUP_FAILED on any failure; returns only when sealed. */
void arta_seal(void);

/* After sealing: the readiness message, the request frame and the reply frame. Each uses only
 * read(3), write(4) and memory. `arta_read_request` returns a buffer from `alloc` holding the
 * payload, or NULL on a malformed or oversized request. */
int arta_write_all(const void *p, size_t n);
int arta_send_ready(void);
void *arta_read_request(size_t *len, void *(*alloc)(size_t));
int arta_send_reply(const void *payload, size_t len);

#endif

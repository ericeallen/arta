/* Byte-level protocol between the launcher, the wait supervisor and the worker (R-2 §3, §5.4).
 *
 *   worker -> launcher, fd 4:  READY (8 bytes), then exactly one reply frame, then EOF.
 *   launcher -> worker, fd 3:  exactly one request frame after READY, then EOF.
 *   wait supervisor -> launcher, fd 5:  exactly one wait record, then EOF.
 *
 * A frame is an 8-byte magic, a little-endian u64 payload length and the payload. The payload
 * grammar belongs to the Lean side (ArtaEngine/Closer/Wire.lean); the C layer only frames bytes. */
#ifndef ARTA_CLOSER_PROTOCOL_H
#define ARTA_CLOSER_PROTOCOL_H

#include <stdint.h>

#define ARTA_READY "ARTA-RDY"
#define ARTA_REQUEST_MAGIC "ARTA-REQ"
#define ARTA_REPLY_MAGIC "ARTA-REP"
#define ARTA_MAGIC_LEN 8
#define ARTA_FRAME_HEADER 16

/* The bounds on a frame's payload, ARTA_MAX_REQUEST and ARTA_MAX_REPLY, which the supervisor
 * enforces from outside: their one table. */
#include "frame_limits.h"

#define ARTA_REQUEST_FD 3 /* worker side: read end of the request pipe */
#define ARTA_REPLY_FD 4   /* worker side: write end of the reply pipe */
#define ARTA_RECORD_FD 5  /* wait supervisor side: write end of the record pipe */
/* Wait record: "AWR1", tag 'E' (Exited(WEXITSTATUS)) or 'S' (Signaled(WTERMSIG)), value, 0, 0. */
#define ARTA_RECORD_MAGIC "AWR1"
#define ARTA_RECORD_LEN 8

/* Write a 64-bit unsigned length in little-endian byte order without alignment assumptions. */
static inline void arta_put_u64(unsigned char *p, uint64_t v) {
    for (int i = 0; i < 8; i++) p[i] = (unsigned char)(v >> (8 * i));
}

/* Read a little-endian 64-bit unsigned length without alignment assumptions. */
static inline uint64_t arta_get_u64(const unsigned char *p) {
    uint64_t v = 0;
    for (int i = 0; i < 8; i++) v |= (uint64_t)p[i] << (8 * i);
    return v;
}

#endif

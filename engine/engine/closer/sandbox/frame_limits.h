/* The closer frame limits: the largest payload, in bytes, of a request frame and of a reply frame
 * (R-2 §3, §5.4). This is their one table. C includes it through protocol.h, the macOS launcher
 * reads it through engine/closer/limits.py, and Lean reads ArtaEngine/Closer/FrameLimits.lean, the
 * rendering of it that the trusted build and the worker's build require to be current. To change a
 * limit, edit its number here, then run `python3 -m engine.closer.limits write`; any other edit is
 * refused (limits.py). */
#ifndef ARTA_CLOSER_FRAME_LIMITS_H
#define ARTA_CLOSER_FRAME_LIMITS_H

#include <stdint.h>

#define ARTA_MAX_REQUEST UINT64_C(67108864)
#define ARTA_MAX_REPLY UINT64_C(67108864)

#endif

/* The slot supervisor and the checker launcher use the same kernel identity and
   group record format. Expose those operations to the supervisor in-process so
   its child can inherit the caller's environment across exec. */
#include "kernel/exec.c"

/* Exported ctypes wrappers loaded by `engine/gate.py` (`GroupIdentity`). Each returns 0 on
   success or an errno value on failure (e.g., ESRCH when `pid` no longer exists). */
int arta_slot_start(pid_t pid, char stamp[80]) { return group_start(pid, stamp); }
int arta_slot_record(const char *directory) { return record_group(directory); }
int arta_slot_reap(const char *pid, const char *stamp) { return reap_group(pid, stamp); }

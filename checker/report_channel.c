/* What gives a command's report standard output to itself, whatever the checked file's code prints
 * and from whichever thread or process, and what stands in the report's place when the process ends
 * before the command does. `ArtaMain` uses these functions.
 * Lean's own `IO.withStdout` redirects the thread that calls it, and nothing that thread starts. */
#include <lean/lean.h>

/* Lean's compiler comes without the system's headers. These are POSIX's, on macOS and Linux. */
extern int atexit(void (*action)(void));
extern int dup2(int from, int to);
extern LEAN_NORETURN void _exit(int status);
extern int fcntl(int descriptor, int command, ...);
extern int getpid(void);
extern int pause(void);
extern int setenv(const char *name, const char *value, int replace);
extern void (*signal(int number, void (*action)(int)))(int);
extern intptr_t write(int descriptor, const void *bytes, size_t count);
#define SIGABRT 6

#ifdef __APPLE__
#define F_DUPFD_CLOEXEC 67
#else
#define F_DUPFD_CLOEXEC 1030
#endif

/* Whether the run owes a report. The change from OWED decides who writes to its place, once for all: the run,
 * or the thread that ends the process before the run has begun its report. */
enum { SETTLED, OWED, BEGUN, REPLACED };
static int state = SETTLED;
static int owner, place, status;
static lean_object *replacement;

static bool change(int from, int to) {
    return __atomic_compare_exchange_n(&state, &from, to, false, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
}

/* Another thread writes the replacement and ends the process. */
static void leave_it_to_the_other(void) {
    while (__atomic_load_n(&state, __ATOMIC_SEQ_CST) == REPLACED) pause();
}

static bool write_all(int descriptor, b_lean_obj_arg bytes) {
    const uint8_t *next = lean_sarray_cptr(bytes);
    size_t left = lean_sarray_size(bytes);
    while (left > 0) {
        intptr_t written = write(descriptor, next, left);
        if (written <= 0) return false;
        next += written;
        left -= (size_t)written;
    }
    return true;
}

/* The process ends at a panic of Lean's, which aborts, at a stack that ran out, or where the checked file's
 * code calls `exit`. A child that could not start its program ends here too, and owes nothing. */
static void end_early(void) {
    if (getpid() != owner) return;
    if (change(OWED, REPLACED)) write_all(place, replacement);
    else leave_it_to_the_other();
    if (__atomic_load_n(&state, __ATOMIC_SEQ_CST) != SETTLED) _exit(status);
}

static void at_abort(int number) { (void)number; end_early(); }

/* Make standard output a copy of standard error. Return a descriptor of what it was, which no
 * process started from here on inherits, or 0 if there is none. */
LEAN_EXPORT uint32_t arta_take_stdout(void) {
    int report = fcntl(1, F_DUPFD_CLOEXEC, 3);
    if (report < 0 || dup2(2, 1) < 0) return 0;
    return (uint32_t)report;
}

/* Until `arta_settle_report`, a process that ends does so with `code`, and writes `instead` to `descriptor`
 * unless the run has written there. */
LEAN_EXPORT lean_obj_res arta_owe_report(uint32_t descriptor, uint32_t code, lean_obj_arg instead) {
    owner = getpid();
    place = (int)descriptor;
    status = (int)code;
    replacement = instead;
    change(SETTLED, OWED);
    signal(SIGABRT, at_abort);
    atexit(end_early);
    return lean_box(0);
}

LEAN_EXPORT lean_obj_res arta_settle_report(void) {
    if (!change(OWED, SETTLED) && !change(BEGUN, SETTLED)) leave_it_to_the_other();
    return lean_box(0);
}

/* Write all of `bytes` as part of the run's report, and say whether that succeeded. */
LEAN_EXPORT uint8_t arta_write_report(uint32_t descriptor, b_lean_obj_arg bytes) {
    if ((int)descriptor == place && !change(OWED, BEGUN)) leave_it_to_the_other();
    return write_all((int)descriptor, bytes);
}

/* Lean goes on after a panic with a default value, which can mean that no fault was found. */
LEAN_EXPORT lean_obj_res arta_abort_at_panics(void) {
    setenv("LEAN_ABORT_ON_PANIC", "1", 1);
    return lean_box(0);
}

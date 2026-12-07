# Builds the confinement layer inside the pinned Linux guest. The wait supervisor and the probe are
# static, so the sandbox needs no loader for them; the Lean worker brings its own (../worker).
CC = clang-19
CFLAGS ?= -O2 -g0 -std=c11 -Wall -Wextra -Werror -fno-common -D_FORTIFY_SOURCE=2
LDFLAGS_STATIC = -static -Wl,-z,noexecstack -Wl,-z,relro -Wl,-z,now
OUT ?= build

all: $(OUT)/arta-launch $(OUT)/arta-wait $(OUT)/arta-probe $(OUT)/filter-test

$(OUT):
	mkdir -p $(OUT)

$(OUT)/arta-launch: launch.c protocol.h frame_limits.h sha256.h | $(OUT)
	$(CC) $(CFLAGS) -Wl,-z,noexecstack -o $@ launch.c

$(OUT)/arta-wait: wait.c protocol.h frame_limits.h | $(OUT)
	$(CC) $(CFLAGS) $(LDFLAGS_STATIC) -o $@ wait.c

$(OUT)/arta-probe: probe.c seal.c filter.c seal.h filter.h protocol.h frame_limits.h | $(OUT)
	$(CC) $(CFLAGS) -DARTA_PRODUCTION_FILTER $(LDFLAGS_STATIC) -o $@ probe.c seal.c filter.c

# Test only, outside `all`: the TSYNC sensitivity control (validation/.../tsync-sensitivity.sh) needs a
# probe built without SECCOMP_FILTER_FLAG_TSYNC, whose tsync scenario must then reply. No worker or
# production probe is built from this rule; filter.c refuses the flag together with
# ARTA_PRODUCTION_FILTER, which the production rules and the worker's build.sh set.
$(OUT)/arta-probe-no-tsync: probe.c seal.c filter.c seal.h filter.h protocol.h frame_limits.h | $(OUT)
	$(CC) $(CFLAGS) -DARTA_TEST_OMIT_TSYNC $(LDFLAGS_STATIC) -o $@ probe.c seal.c filter.c

$(OUT)/filter-test: filter_test.c filter.c filter.h sha256.h | $(OUT)
	$(CC) $(CFLAGS) -DARTA_PRODUCTION_FILTER -o $@ filter_test.c filter.c

test-probes: $(OUT)/arta-probe-no-tsync

.PHONY: all test-probes

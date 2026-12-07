#!/usr/bin/env bash
# Link an existing generated Lean main with the validation-only stack runner.
set -euo pipefail
out=$1 main=$2 stack=$3 peak=$4
shift 4
leanc -O2 -Dmain=lean_program_main -c "$main" -o "$out.main.o"
cc -O2 -Wall -Wextra -Werror "-DSTACK_BYTES=$stack" "-DPEAK_BYTES=$peak" -c \
  "$(dirname "$0")/StackRunner.c" -o "$out.stack.o"
leanc "$out.main.o" "$out.stack.o" "$@" -linitialize_minimal -o "$out"

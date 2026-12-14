#!/usr/bin/env bash
# The rows reply path at its bounds (ReplyBounds.lean) on guarded stacks. Each run fails when its
# stack's page-rounded high-water mark exceeds a quarter of the stack (StackRunner.c). The rows path
# is budgeted for 8 MiB stacks (Codec.depthLimit): every row runs on 8,372,224 bytes, and on 1 MiB
# only the rows a bound refuses before any deep traversal. The known defect ReplyBounds.lean
# describes is pinned at its current output: a row at the arena's row bound runs on 8 MiB with no
# ceiling below the stack, and its high-water mark must exceed the quarter. Flip the pin once
# readJson's scan runs in constant stack.
# Run under `lake -d engine/runtime env`, through the gate, after ArtaEngine:static is built.
set -euo pipefail
cd "$(dirname "$0")/../../../.."
"$(dirname "$0")/../../../../engine/gate.py" --require-slot
here=validation/arta-engine/closer-launcher/reply-bounds
out="$PWD/.cache/reply-bounds"
mkdir -p "$out"
lib="$PWD/engine/runtime/.lake/build/lib/libartaRuntime_ArtaEngine.a"
export LEAN_PATH="$out:$LEAN_PATH"
bash validation/arta-engine/closer-launcher/compile-fixture-view.sh "$out"
lean -DwarningAsError=true -c "$out/ReplyBounds.c" "$here/ReplyBounds.lean"
bash ArtaEngine/Core/controls/link-stack.sh "$out/ReplyBounds-8m" "$out/ReplyBounds.c" 8372224 2093056 "$out/FixtureView.o" "$lib"
bash ArtaEngine/Core/controls/link-stack.sh "$out/ReplyBounds-1m" "$out/ReplyBounds.c" 1048576 262144 "$out/FixtureView.o" "$lib"
bash ArtaEngine/Core/controls/link-stack.sh "$out/ReplyBounds-8m-whole" "$out/ReplyBounds.c" 8372224 8372224 "$out/FixtureView.o" "$lib"
"$out/ReplyBounds-8m" all
"$out/ReplyBounds-1m" refused
"$out/ReplyBounds-8m-whole" pinned 2> "$out/pinned.stack"
cat "$out/pinned.stack" >&2
rounded=$(sed -n 's/^stack: [0-9]* bytes, \([0-9]*\) page-rounded,.*/\1/p' "$out/pinned.stack")
if (( ${rounded:-0} > 2093056 )); then
  echo "PASS pinned: a row at the row bound still exceeds a quarter of 8 MiB (known defect)"
else
  echo "FAIL pinned: the row-bound row's stack (${rounded:-unread}) no longer exceeds 2,093,056; flip the pin"
  exit 1
fi

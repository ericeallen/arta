#!/usr/bin/env bash
# Exercise the driver's own entry point, including both independent checkers, on Ch6A.
set -euo pipefail
out=$1
shift
root=$(cd "$(dirname "$0")/../../.." && pwd -P)
control="$out/controls"
mkdir -p "$control"
bash "$root/ArtaEngine/Core/controls/link-stack.sh" "$control/arta-kernel" "$out/obj/Main.c" 1048576 1048576 "$@"
# Beside its own driver, the control has the rest of the installation as build.sh installed it: the
# checkers, the foundation and arta-exec.
for input in "$out"/bin/*; do
  name=${input##*/}
  [[ $name == arta-kernel ]] && continue
  [[ "$input" -ef "$control/$name" ]] || ln -f "$input" "$control/$name"
done
chapter="$root/validation/arta-engine/modules/parallelogram"
for kind in challenge solution; do
  { xz -dc "$chapter/golden-prefix.ndjson.xz"; cat "$chapter/$kind-tail.ndjson"; } > "$control/ch6a-$kind.ndjson"
done
"$control/arta-kernel" "$chapter/headings.json" "$control/ch6a-challenge.ndjson" "$control/ch6a-solution.ndjson" \
  > "$control/ch6a-verdict"
printf 'accepted\n' | cmp - "$control/ch6a-verdict"
echo "Ch6A Theorem 6.21 accepted end to end on a 1 MiB stack"
# The worklist control reads native cells using the same comparator objects as the driver.
regression="$root/validation/arta-engine/regression"
LEAN_PATH="$out/obj" lean -R "$regression" -DwarningAsError=true -c "$control/ScaledWorklist.c" \
  "$regression/ScaledWorklist.lean"
bash "$root/ArtaEngine/Core/controls/link-stack.sh" "$control/ScaledWorklist" "$control/ScaledWorklist.c" 1048576 1048576 "$@"

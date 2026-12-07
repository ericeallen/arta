#!/bin/bash
# Build the standalone verdict driver and audit its native link.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd -P)
"$root/engine/gate.py" --require-slot
src="$root/engine/kernel"
out="$root/.cache/arta-kernel"
agua=${CON_AGUA:-"$out/bin/con-agua"}
if [[ -z ${CON_AGUA:-} && ! -x "$agua" && $(uname -s) = Linux ]]; then agua=/opt/con-agua/checker; fi
if [[ ! -f "$agua" || ! -x "$agua" ]]; then
  echo "Missing executable con-agua checker: $agua" >&2
  echo "Stage the pinned host build at $out/bin/con-agua or set CON_AGUA to its executable." >&2
  exit 1
fi
[[ "$agua" = /* ]] || agua="$PWD/$agua"
sysroot=$(lean --print-prefix)
test "$(lean --githash)" = c9afcddf514a6772bd4d649f7cfc04eff0b9f15e
mkdir -p "$out/bin" "$out/obj"
python3 "$src/build_checkers.py" --verify
export LEAN_PATH="$out/obj"
cd "$src"
if grep -En '\b(implemented_by|csimp|extern|unsafe|withPtrEq|sorry|admit|importModules|loadDynlib|evalConst)\b' -- *.lean; then exit 1; fi
# The comparator needs only the arena, the metered source reader and the sealed foundation,
# which Core/Interface defines.
core=()
while IFS= read -r module; do core+=("$module"); done < "$src/comparator-modules.txt"
objects=()
for module in Verdict "${core[@]}" Main; do
  base="$src"
  if [[ "$module" == ArtaEngine/* ]]; then
    base="$root"
  fi
  dest="$out/obj/$module"
  objects+=("$dest.o")
  mkdir -p "$(dirname "$dest")"
  deps=$("$sysroot/bin/lean" --deps "$base/$module.lean")
  while IFS= read -r dep; do
    case "$module:$dep" in
      *:"$sysroot/lib/lean/Init.olean"|Main:"$sysroot/lib/lean/Init/System/Platform.olean"|Main:"$out/obj/Verdict.olean"|Main:"$sysroot/lib/lean/Std/Async/Signal.olean"|Main:"$sysroot/lib/lean/Std/Async/System.olean") ;;
      ArtaEngine/GeneratedName:"$sysroot/lib/lean/Lean/Data/NameMap.olean"|ArtaEngine/InputName:"$sysroot/lib/lean/Lean/Data/NameMap.olean") ;;
      ArtaEngine/Core/Types:"$out/obj/ArtaEngine/GeneratedName.olean") ;;
      ArtaEngine/Core/Term:"$out/obj/ArtaEngine/Core/Types.olean"|ArtaEngine/Core/Digest:"$out/obj/ArtaEngine/Core/Types.olean") ;;
      ArtaEngine/Core/Source:"$out/obj/ArtaEngine/Core/Digest.olean") ;;
      ArtaEngine/Core/Arena:"$out/obj/ArtaEngine/InputLimits.olean") ;;
      ArtaEngine/Core/Arena:"$out/obj/ArtaEngine/InputName.olean"|ArtaEngine/Core/Arena:"$out/obj/ArtaEngine/Core/Term.olean") ;;
      ArtaEngine/Core/Arena:"$sysroot/lib/lean/Lean/Data/Json/FromToJson.olean"|ArtaEngine/Core/Arena:"$sysroot/lib/lean/Lean/Data/Json/Parser.olean") ;;
      ArtaEngine/Core/Compare:"$out/obj/ArtaEngine/Core/Arena.olean"|ArtaEngine/Kernel/Comparator:"$out/obj/ArtaEngine/Core/Interface.olean") ;;
      ArtaEngine/Core/Interface:"$out/obj/ArtaEngine/Core/Compare.olean"|ArtaEngine/Core/Interface:"$out/obj/ArtaEngine/Core/Source.olean") ;;
      ArtaEngine/Core/Interface:"$out/obj/ArtaEngine/Core/Arena.olean"|ArtaEngine/Core/Interface:"$out/obj/ArtaEngine/Core/Types.olean") ;;
      Main:"$out/obj/ArtaEngine/Kernel/Comparator.olean"|Main:"$out/obj/ArtaEngine/Core/Source.olean") ;;
      *) echo "Unexpected $module dependency: $dep" >&2; exit 1 ;;
    esac
  done <<< "$deps"
  echo "Building $module"
  "$sysroot/bin/lean" -R "$base" -DwarningAsError=true -o "$dest.olean" -c "$dest.c" "$base/$module.lean"
  "$sysroot/bin/leanc" -O2 -c "$dest.c" -o "$dest.o"
done
if [[ $(uname -s) = Darwin ]]; then map="-Wl,-map,"; else map="-Wl,-Map,"; fi
"$sysroot/bin/leanc" "${objects[@]}" -linitialize_minimal \
  "${map}$out/obj/kernel.map" -o "$out/obj/arta-kernel"
python3 "$src/check_link.py" "$out/obj" "$sysroot"
cross=${ARTA_CROSS_CHECK:-con-ron}
case "$cross" in con-ron|con-leche) ;; *) echo "Unknown cross-check: $cross" >&2; exit 1;; esac
install -m 755 "$agua" "$out/obj/con-agua"
python3 "$src/check_link.py" --agua "$out/obj/con-agua"
foundation=()
while IFS= read -r name; do foundation+=("$name"); done < "$src/foundation.txt"
"$sysroot/bin/leanexport" Init -- "${foundation[@]}" > "$out/obj/foundation.ndjson"
python3 "$src/check_link.py" --foundation "$out/obj/foundation.ndjson"
checker=("$out/obj/con-agua")
if [[ $(uname -sm) = 'Linux aarch64' ]]; then checker=(/usr/bin/qemu-x86_64 "${checker[@]}"); fi
"${checker[@]}" "$out/obj/foundation.ndjson" > "$out/obj/foundation-verdict"
printf 'accept\n' | cmp - "$out/obj/foundation-verdict"
ln -sfn "$sysroot" "$out/toolchain"
install -m 755 "$out/obj/arta-kernel" "$out/obj/con-agua" \
  "$out/verified/con-ron" "$out/verified/con-leche" "$out/bin"
install -m 444 "$out/obj/foundation.ndjson" "$out/bin/foundation.ndjson"
if [[ $(uname -s) = Darwin ]]; then
  # The driver runs each checker through arta-exec, a separate program outside the audited link.
  cc -O2 -std=c11 -Wall -Wextra -Werror -o "$out/obj/arta-exec" "$src/exec.c"
  install -m 755 "$out/obj/arta-exec" "$out/bin"
fi
for obsolete in "$out/bin/arta-compare" "$out/obj/arta-compare"; do
  if [[ -f "$obsolete" ]]; then unlink "$obsolete"; fi
done
printf '%s\n' "$cross" > "$out/obj/cross-check"
mv "$out/obj/cross-check" "$out/cross-check"
echo "Built $out/bin/arta-kernel"
if [[ ${1:-} == --stack-control ]]; then
  # Relink the same generated main and objects in the validation directory.
  bash "$root/validation/arta-engine/kernel/check-stack.sh" "$out" "${objects[@]:0:${#objects[@]}-1}"
fi

#!/usr/bin/env bash
# Called by check-controls under lake env.
set -euo pipefail
project=$PWD
work=$(mktemp -d "${TMPDIR:-/tmp}/arta-heading-input.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
# The outer project's compiled modules must remain on the search path when the
# test moves into the fixture's directory.
libs=$(python3 -c 'import os; print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep)))')
cp lean-toolchain "$work/"
cd "$work"
cat > lakefile.toml <<'TOML'
name = "heading_input"
[[lean_lib]]
name = "HeadingInput"
roots = ["HeadingInput", "HeadingBridge", "HeadingLeaf"]
TOML
cat > HeadingLeaf.lean <<'LEAN'
import Lean
def leafNumber : Nat := 0
LEAN
cat > HeadingBridge.lean <<'LEAN'
import HeadingLeaf
LEAN
cat > HeadingInput.lean <<'LEAN'
import HeadingBridge

namespace HeadingInput
theorem checked : (0 : Nat) = 0 := rfl
namespace Scoped
scoped notation "prefixNumber" => (1 : Nat)
def number : Nat := 1
end Scoped

open scoped Scoped in
theorem scopedHeading : prefixNumber = 1 := rfl
open Scoped in
theorem openedName : number = 1 := rfl
open scoped Scoped in
set_option pp.universes true in
theorem localOption : prefixNumber = 1 := rfl
theorem afterward : (1 : Nat) = 1 := rfl
end HeadingInput
LEAN
lake build --wfail HeadingInput
# Exercise native replay of the benign fixture directly. The release gate refuses the
# external module before its configuration or frontend can supply a public heading.
export LEAN_PATH="$work/.lake/build/lib/lean:$libs"
lean -DwarningAsError=true --run "$project/ArtaCore/Input/ModuleReplayControls.lean" \
  "$work/HeadingInput.lean" .lake/build/ir/HeadingInput.setup.json \
  .lake/build/lib/lean/HeadingInput.olean HeadingInput.checked HeadingInput.afterward
lean -DwarningAsError=true --run "$project/ArtaCore/Input/CorpusGate.lean" \
  HeadingInput HeadingBridge HeadingLeaf

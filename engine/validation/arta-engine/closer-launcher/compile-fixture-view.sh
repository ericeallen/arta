#!/usr/bin/env bash
# Compile the identity view used by the independent Core, reading and wire controls.
set -euo pipefail
out=${1:?expected the control build directory}
src=validation/arta-engine/closer-launcher
lean -R "$src" -DwarningAsError=true -o "$out/FixtureView.olean" -c "$out/FixtureView.c" "$src/FixtureView.lean"
leanc -O2 -c "$out/FixtureView.c" -o "$out/FixtureView.o"

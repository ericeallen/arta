#!/usr/bin/env bash
# Run with lake env bash ArtaCore/Input/check-forge.sh.
# Book text cannot forge the checker's exit status (ForgeControl.lean): the forged heading must be
# refused with the kind screen's message, the process must exit 1, the plain heading must pass,
# and the program must leave no marker. Run after building the parser.
set -uo pipefail
cd "$(dirname "$0")/../.."
marker=.cache/forge-control-marker
mkdir -p .cache
[ -e "$marker" ] && { echo "check-forge: stale marker $marker" >&2; exit 1; }
output=$(lean -DautoImplicit=false -DwarningAsError=true -DmaxHeartbeats=1000000 \
  ArtaCore/Input/ForgeControl.lean 2>&1)
status=$?
printf '%s\n' "$output"
failed=0
if [ "$status" -ne 1 ]; then echo "check-forge: lean exited $status, expected 1 (the refusal)" >&2; failed=1; fi
grep -q 'FORGE_CONTROL_ACCEPTED' <<<"$output" || { echo 'check-forge: the plain heading was not accepted' >&2; failed=1; }
grep -q 'syntax kind not declared' <<<"$output" || { echo 'check-forge: no kind-screen refusal' >&2; failed=1; }
if grep -q 'FORGE_CONTROL_FORGED' <<<"$output"; then echo 'check-forge: the forged heading passed' >&2; failed=1; fi
if [ -e "$marker" ]; then
  echo "check-forge: CODE-RAN: $marker holds $(cat "$marker")" >&2
  rm -f "$marker"  # the program's own scratch file, written by this run
  failed=1
fi
[ "$failed" -eq 0 ] && echo 'check-forge: refused with status 1, no code ran; plain heading accepted'
exit "$failed"

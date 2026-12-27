#!/usr/bin/env bash
# Check accepted manuscripts, excluded theorems and a changed heading.
set -euo pipefail
cd "$(dirname "$0")/../.."
work=$(mktemp -d "${TMPDIR:-/tmp}/arta-manuscript-test.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
proof=manuscripts/worked-6.28.arta.lean
checker=("$@" ./arta-check)
expect_refusal() {
  local diagnostic=$1
  shift
  if "${checker[@]}" "$@" >"$work/refusal.log" 2>&1; then
    echo "unexpectedly accepted $*" >&2
    return 1
  fi
  if ! grep -F "$diagnostic" "$work/refusal.log"; then
    cat "$work/refusal.log" >&2
    return 1
  fi
}
# The gate must reject these names even before opening any manuscript.
for name in ExternalBook.example Corpus.Axler.norm_coe_ne_zero; do
  expect_refusal 'This release checks new proofs of its indexed theorems' "$work/absent" "$name"
done
"${checker[@]}" "$proof" Corpus.Axler.orthonormal_length_dim
"${checker[@]}" manuscripts/scalar_neg_smul/proof.arta.lean Corpus.Axler.scalar_neg_smul
python3 - "$proof" "$work/wrong.arta.lean" <<'PY'
from pathlib import Path
import sys
source = Path(sys.argv[1]).read_text()
conclusion = "  Then IsOrthonormalBasis V e\n"
assert source.count(conclusion) == 1
Path(sys.argv[2]).write_text(source.replace(conclusion, "  Then ¬ IsOrthonormalBasis V e\n"))
PY
expect_refusal 'parsed heading differs' "$work/wrong.arta.lean" Corpus.Axler.orthonormal_length_dim

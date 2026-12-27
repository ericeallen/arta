"""Count `Lean.choiceKind` nodes inside rendered formulas across all shipped books."""
from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys
import time
from typing import Final, cast

CHECKER_DIR: Final = Path(__file__).resolve().parents[1]
PROBE_LEAN: Final = CHECKER_DIR / "scripts" / "count_formula_choices.lean"

if str(CHECKER_DIR) not in sys.path:
    sys.path.insert(0, str(CHECKER_DIR))
from ArtaCore.processes import command_pool, run
from scripts.compare_render_document import discover_shipped_books

JsonObj = dict[str, object]


def _as_obj(v: object) -> JsonObj:
    if not isinstance(v, dict):
        raise ValueError(f"expected object, got {type(v).__name__}")
    return cast(JsonObj, v)


def _as_list(v: object) -> list[object]:
    if not isinstance(v, list):
        raise ValueError(f"expected list, got {type(v).__name__}")
    return cast(list[object], v)


def _as_int(v: object) -> int:
    if isinstance(v, bool) or not isinstance(v, int):
        raise ValueError(f"expected int, got {v!r}")
    return v


def _as_str(v: object) -> str:
    if not isinstance(v, str):
        raise ValueError(f"expected str, got {v!r}")
    return v


def run_one_book(book: Path, *, timeout: int = 300) -> JsonObj:
    rel = book.relative_to(CHECKER_DIR).as_posix()
    t0 = time.monotonic()
    try:
        proc = run(
            ["lake", "env", "lean", "--run", str(PROBE_LEAN), rel],
            cwd=CHECKER_DIR,
            capture_output=True,
            text=True,
            timeout=timeout,
        )
    except subprocess.TimeoutExpired:
        return {"file": rel, "error": f"timeout after {timeout}s", "elapsed_s": round(time.monotonic() - t0, 2)}
    elapsed = round(time.monotonic() - t0, 2)
    if proc.returncode != 0:
        return {
            "file": rel,
            "error": f"rc={proc.returncode}: {(proc.stdout + proc.stderr)[-400:]}",
            "elapsed_s": elapsed,
        }
    lines = [ln for ln in proc.stdout.splitlines() if ln.strip().startswith("{")]
    if not lines:
        return {
            "file": rel,
            "error": f"no JSON output: {(proc.stdout + proc.stderr)[-400:]}",
            "elapsed_s": elapsed,
        }
    obj = _as_obj(json.loads(lines[-1]))
    obj["elapsed_s"] = elapsed
    return obj


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--timeout", type=int, default=300)
    parser.add_argument("--json-out", type=Path, default=None)
    args = parser.parse_args(argv)

    runnable, unbuilt, aggregators = discover_shipped_books()
    t_all = time.monotonic()
    with command_pool(args.jobs) as pool:
        results = list(pool.map(lambda b: run_one_book(b, timeout=args.timeout), runnable))
    total_s = round(time.monotonic() - t_all, 2)

    errors: list[tuple[str, str]] = []
    total_formulas = 0
    total_raw_source = 0
    total_choices = 0
    in_formula_choices = 0
    conflicting_in_formula = 0
    by_sig_in_formula: Counter[tuple[str, ...]] = Counter()
    by_sig_outside: Counter[tuple[str, ...]] = Counter()
    per_book_hits: list[tuple[str, int, int, int, int]] = []

    for r in results:
        rel = _as_str(r["file"])
        if "error" in r:
            errors.append((rel, _as_str(r["error"])))
            continue
        fc = _as_int(r["formulaCount"])
        rs = _as_int(r["rawSourceFormulaCount"])
        tc = _as_int(r["totalChoiceCount"])
        ifc = _as_int(r["inFormulaChoiceCount"])
        cfc = _as_int(r["conflictingInFormulaChoiceCount"])
        total_formulas += fc
        total_raw_source += rs
        total_choices += tc
        in_formula_choices += ifc
        conflicting_in_formula += cfc
        if tc > 0 or rs > 0:
            per_book_hits.append((rel, fc, tc, ifc, cfc))
        for raw_c in _as_list(r["choices"]):
            c = _as_obj(raw_c)
            sig = tuple(_as_str(x) for x in _as_list(c["altKinds"]))
            if cast(bool, c["inFormula"]):
                by_sig_in_formula[sig] += 1
            else:
                by_sig_outside[sig] += 1

    print(
        f"Counted {len(runnable) - len(errors)}/{len(runnable) + len(unbuilt)} shipped books "
        f"(unbuilt={len(unbuilt)}, errors={len(errors)}, aggregators={len(aggregators)}) in {total_s}s"
    )
    print(f"  Rendered formulas: {total_formulas} (rawSource: {total_raw_source})")
    print(f"  Choice nodes inside rendered formulas: {in_formula_choices} (conflicting: {conflicting_in_formula})")
    print(f"  Choice nodes outside rendered formulas (otherDecl/justifications): {total_choices - in_formula_choices}")
    for rel, fc, tc, ifc, cfc in per_book_hits:
        print(f"    {rel}: formulas={fc}, totalChoices={tc}, inFormula={ifc}, conflicting={cfc}")
    for sig, cnt in by_sig_in_formula.most_common():
        print(f"  in-formula  {cnt:5d}: {sig}")
    for sig, cnt in by_sig_outside.most_common():
        print(f"  non-formula {cnt:5d}: {sig}")
    for f, e in errors:
        print(f"  ERROR {f}: {e}")

    if args.json_out is not None:
        payload: JsonObj = {
            "totalSeconds": total_s,
            "booksTotal": len(runnable) + len(unbuilt),
            "booksCounted": len(runnable) - len(errors),
            "booksUncountedUnbuilt": [p.relative_to(CHECKER_DIR).as_posix() for p in unbuilt],
            "booksErrored": [{"file": f, "error": e} for f, e in errors],
            "aggregatorsSkipped": [p.relative_to(CHECKER_DIR).as_posix() for p in aggregators],
            "totalRenderedFormulas": total_formulas,
            "rawSourceFormulas": total_raw_source,
            "totalChoiceNodes": total_choices,
            "inFormulaChoiceNodes": in_formula_choices,
            "conflictingInFormulaChoiceNodes": conflicting_in_formula,
            "inFormulaByAltKinds": {repr(list(k)): v for k, v in by_sig_in_formula.most_common()},
            "outsideFormulaByAltKinds": {repr(list(k)): v for k, v in by_sig_outside.most_common()},
            "results": results,
        }
        args.json_out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    return 1 if errors else 0


if __name__ == "__main__":
    raise SystemExit(main())

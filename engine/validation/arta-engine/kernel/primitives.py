"""Compare ordinary exports with single alternative definitions at the verified checkers."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import tempfile
from typing import Final, TypeAlias, TypedDict

ROOT = Path(__file__).resolve().parents[3]
sys.path.append(str(Path(__file__).resolve().parents[1]))  # validation/arta-engine, which holds refusal.py
from refusal import Refusal, RefusalMismatch, by_case, expect_all, no_verdict, read_expected, refused, write_expected  # noqa: E402

# Every altered primitive's decoded response, by case and checker, with its exact reason:
# 34 cases at three checkers. A run can rewrite the golden only if every verdict matches its case's intent.
RESPONSES: Final = 102
GOLDEN: Final = Path(__file__).with_name("primitive-responses.expected.jsonl")
# The verified checkers end a diagnostic with ` (--verified)`, then their run time, which varies between runs.
RUN_TIME: Final = re.compile(r" t=[0-9]+\.[0-9]+s")
Json: TypeAlias = "str | int | bool | list[Json] | dict[str, Json] | None"
Row: TypeAlias = dict[str, Json]


def obj(value: Json) -> Row:
    if not isinstance(value, dict):
        raise ValueError("expected an object in the test export")
    return value


def array(value: Json) -> list[Json]:
    if not isinstance(value, list):
        raise ValueError("expected an array in the test export")
    return value


def index(value: Json) -> int:
    if type(value) is not int:
        raise ValueError("expected a wire index")
    return value


@dataclass(frozen=True)
class Place:
    line: int
    kind: str
    decl: Row


class Export:
    """Only the small genuine test exports are held in memory."""
    def __init__(self, path: Path) -> None:
        self.lines = path.read_bytes().splitlines(keepends=True)
        names = [""]
        self.decls: dict[str, Place] = {}
        self.exprs: dict[int, Row] = {}
        for i, line in enumerate(self.lines):
            row = obj(json.loads(line))
            if "in" in row:
                key = "str" if "str" in row else "num"
                part = obj(row[key])
                parent = names[index(part["pre"])]
                component = part["str" if key == "str" else "i"]
                assert index(row["in"]) == len(names)
                names.append((parent + "." if parent else "") + str(component))
            elif "ie" in row:
                self.exprs[index(row["ie"])] = row
            elif "inductive" in row:
                group = obj(row["inductive"])
                for kind in ("types", "ctors"):
                    for member in array(group[kind]):
                        decl = obj(member)
                        self.decls[names[index(decl["name"])]] = Place(i, kind, decl)
            elif len(row) == 1 and next(iter(row)) in ("def", "thm", "opaque", "axiom"):
                kind, raw = next(iter(row.items()))
                decl = obj(raw)
                self.decls[names[index(decl["name"])]] = Place(i, kind, decl)

    def changed_body(self, name: str, control: str, through: str) -> list[bytes]:
        at, other = self.decls[name], self.decls[control]
        assert at.kind == "def" and other.line < at.line
        assert at.decl["value"] != other.decl["value"]
        lines = self.lines[:self.decls[through].line + 1]
        lines[at.line] = wire({at.kind: {**at.decl, "value": other.decl["value"]}})
        return lines

    def constant_function(self, name: str, sample: str) -> list[bytes]:
        # fun _ => original sample. Both arguments already have their original types.
        at = self.decls[name]
        sample_at = self.decls[sample]
        assert at.kind == "def" and sample_at.line < at.line
        lines = self.lines[:at.line]
        count = sum(b'"ie":' in line for line in lines)
        binder = obj(self.exprs[index(at.decl["type"])]["forallE"])
        lines.append(wire({"ie": count, "app": {"fn": at.decl["value"], "arg": sample_at.decl["value"]}}))
        lines.append(wire({"ie": count + 1, "lam": {**binder, "body": count}}))
        lines.append(wire({"def": {**at.decl, "value": count + 1}}))
        return lines

    def changed_shape(self, name: str) -> list[bytes]:
        at = self.decls[name]
        lines = self.lines[:at.line + 1]
        row = obj(json.loads(lines[-1]))
        # Preserve the telescope's arity so the frontend still decodes the same block.
        # An alternate binder domain or result sort changes one signature only.
        ty = index(at.decl["type"])
        prior = [obj(json.loads(raw)) for raw in lines[:-1]]
        count = sum("ie" in r for r in prior)
        binder = self.exprs[ty].get("forallE")
        if binder is not None:
            field = obj(binder)
            domain = index(field["type"])
            sort = 1 if self.exprs[domain].get("sort") == 0 else 0
            extra = [wire({"ie": count, "sort": sort}),
                     wire({"ie": count + 1, "forallE": {**field, "type": count}})]
        else:
            sort = 1 if self.exprs[ty].get("sort") == 0 else 0
            extra = [wire({"ie": count, "sort": sort})]
        lines[-1:-1] = extra
        d = {**at.decl, "type": count + len(extra) - 1}
        if at.kind in ("types", "ctors"):
            block = obj(row["inductive"])
            group = [d if obj(member)["name"] == d["name"] else member for member in array(block[at.kind])]
            lines[-1] = wire({"inductive": {**block, at.kind: group}})
        else:
            lines[-1] = wire({at.kind: d})
        return lines


def wire(row: Row) -> bytes:
    return (json.dumps(row, ensure_ascii=False, separators=(",", ":"), sort_keys=True) + "\n").encode()


def commands() -> list[tuple[str, list[str]]]:
    binary = ROOT / ".cache/arta-kernel/bin/con-agua"
    emulator = ["/usr/bin/qemu-x86_64"] if platform.system() == "Linux" and platform.machine() == "aarch64" else []
    return [("agua", [*emulator, str(binary)]),
            *((name, [str(binary.parent / f"con-{name}"), "--verified", "--jobs=1"]) for name in ("ron", "leche"))]


class Diagnostic(TypedDict):
    label: str
    checker: str
    accept: bool
    exit: int
    stdout: str
    stderr: str


def run_case(label: str, export: Export, through: str, altered: list[bytes], accept: bool, tmp: Path) -> list[Diagnostic]:
    base = tmp / "control.ndjson"
    change = tmp / "variant.ndjson"
    base.write_bytes(b"".join(export.lines[:export.decls[through].line + 1]))
    change.write_bytes(b"".join(altered))
    assert change.read_bytes() != base.read_bytes()
    results = []
    diagnostics: list[Diagnostic] = []
    for name, cmd in commands():
        for path, positive in ((base, True), (change, accept)):
            result = subprocess.run([*cmd, path], capture_output=True, timeout=120)
            message = (result.stdout + result.stderr).decode(errors="replace").strip()
            wanted = (0,) if positive else (1, 2)
            if result.returncode not in wanted:
                raise AssertionError(f"{label} / {name} / {path.name}: expected {wanted}, "
                                     f"got {result.returncode}: {message}")
            if positive and (b"accept" not in result.stdout or (name != "agua" and b"(--verified)" not in result.stdout)):
                raise AssertionError(f"{label} / {name}: no positive checker record: {message}")
            if path == change:
                results.append(f"{name}={result.returncode}")
                diagnostics.append({"label": label, "checker": name, "accept": accept, "exit": result.returncode,
                                    "stdout": result.stdout.decode(), "stderr": result.stderr.decode()})
    print(f"{label:35s} {' '.join(results)}", flush=True)
    return diagnostics


def kernel_refusal(verdict: object, reason: object) -> Refusal | None:
    """One decoded checker verdict as a refusal: None when accepted, otherwise its reason with the verified
    checkers' run time removed. The decoder accepts ` (--verified)` alone or followed by ` t=<seconds>s`
    (Verdict.lean's verifiedMessage), so anything else after it is a ValueError, never a refusal."""
    if verdict == "accepted":
        if reason is not None:
            raise ValueError(f"an acceptance with a reason: {reason!r}")
        return None
    if not isinstance(reason, str):
        raise ValueError(f"a {verdict!r} verdict without a reason")
    body, marker, after = reason.rpartition(" (--verified)")
    if marker:
        if after and not RUN_TIME.fullmatch(after):
            raise ValueError(f"unexpected text after (--verified): {reason!r}")
        reason = body + marker
    if verdict == "refused":
        return refused(reason)
    if verdict == "no verdict":
        return no_verdict(reason)
    raise ValueError(f"not a checker verdict: {verdict!r}")


def case_name(label: str, checker: str) -> str:
    return f"{label} / {checker}"


def decoded(line: str) -> tuple[str, list[Refusal]]:
    """One line PrimitiveResults.lean prints: its case, `{label} / {checker}`, and the refusal it reports."""
    row = json.loads(line)
    if not isinstance(row, dict) or set(row) != {"label", "checker", "verdict", "reason"}:
        raise ValueError(f"not a decoded verdict: {line!r}")
    found = kernel_refusal(row["verdict"], row["reason"])
    return case_name(row["label"], row["checker"]), [] if found is None else [found]


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--fixtures", required=True, type=Path)
    p.add_argument("--prepare", action="store_true")
    p.add_argument("--write-expected", action="store_true", help=f"rewrite {GOLDEN.name} from this run")
    args = p.parse_args()
    suite = args.fixtures
    if args.prepare:
        # Replace a value with its type, keeping the surrounding export intact.
        original = Export(suite / "valid.ndjson")
        for name, file in (("flag", "invalid.ndjson"), ("sentenceOne", "invalid-sentence.ndjson")):
            where = original.decls[f"KernelTest.{name}"]
            lines = original.lines.copy()
            lines[where.line] = wire({where.kind: {**where.decl, "value": where.decl["type"]}})
            (suite / file).write_bytes(b"".join(lines))
        return
    exports = Export(suite / "operations.ndjson")
    diagnostics: list[Diagnostic] = []
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = Path(tmpdir)
        for op in ("pred", "add", "sub", "mul", "beq", "ble", "pow", "div", "mod", "gcd", "land", "lor",
                   "xor", "shiftLeft", "shiftRight", "bitwise"):
            control = {"pred": "keep", "beq": "yes", "ble": "yes", "bitwise": "pick"}.get(op, "left")
            name = f"Nat.{op}"
            diagnostics.extend(run_case(name, exports, name, exports.changed_body(name, f"KernelTest.{control}", name),
                                        op == "bitwise", tmp))
        for op in ("land", "lor", "xor"):
            separate = Export(suite / f"{op}.ndjson")
            name = f"Nat.{op}"
            diagnostics.extend(run_case(f"Nat.bitwise used by {name}", separate, name,
                                        separate.changed_body("Nat.bitwise", "KernelTest.pick", name), False, tmp))
        for name, sample in (("String.ofList", "KernelTest.noChars"), ("Char.ofNat", "KernelTest.zero")):
            diagnostics.extend(run_case(f"{name} body", exports, name, exports.constant_function(name, sample), True, tmp))
        for name in ("Nat", "Nat.zero", "Nat.succ", "Bool", "Bool.true", "Bool.false", "String", "String.ofList", "List", "List.nil", "List.cons",
                     "Char", "Char.ofNat"):
            diagnostics.extend(run_case(f"{name} shape", exports, name, exports.changed_shape(name), False, tmp))
    out = ROOT / ".cache/arta-kernel"
    responses = "\n".join(map(json.dumps, diagnostics)) + "\n"
    (out / "verified-primitive-responses.jsonl").write_text(responses, encoding="utf-8")
    verdicts = subprocess.run([out / "toolchain/bin/lean", "-DwarningAsError=true", "--run",
                               Path(__file__).with_name("PrimitiveResults.lean")],
                              input=responses, text=True, check=True, timeout=60, stdout=subprocess.PIPE,
                              env={**os.environ, "LEAN_PATH": str(out / "obj")})
    observed = by_case(map(decoded, verdicts.stdout.splitlines()))
    if len(observed) != RESPONSES:
        sys.exit(f"altered primitives: expected {RESPONSES} decoded responses, got {len(observed)}")
    for diagnostic in diagnostics:
        case = case_name(diagnostic["label"], diagnostic["checker"])
        refusals = observed.get(case)
        if refusals is None:
            sys.exit(f"{case}: missing decoded response")
        actual = refusals[0].verdict if refusals else "accepted"
        wanted = "accepted" if diagnostic["accept"] else "refused"
        if actual != wanted:
            sys.exit(f"{case}: expected {wanted}, decoded {actual}")
    if args.write_expected:
        write_expected(GOLDEN, observed)
        return
    try:
        expected = read_expected(GOLDEN)
        if len(expected) != RESPONSES:
            raise RefusalMismatch(f"{GOLDEN.name} holds {len(expected)} responses, not {RESPONSES}")
        expect_all(expected, observed)
    except RefusalMismatch as mismatch:
        sys.exit(f"altered primitives: {mismatch}")
    print(f"Every altered primitive's {len(observed)} decoded responses are exactly those {GOLDEN.name} pins.",
          flush=True)


if __name__ == "__main__":
    main()

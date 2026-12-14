"""Exercise the installed verdict command, including the process boundary."""

from __future__ import annotations

import argparse
from collections.abc import Mapping, Sequence
import hashlib
import json
import shutil
from pathlib import Path
import subprocess
import sys
import tempfile
from primitives import Export, commands, wire
from reference import chapter_host, holes

ROOT = Path(__file__).resolve().parents[3]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
from engine.gate import RecordedGroups, Supervised, run_supervised  # noqa: E402


def checker_groups(binary: Path) -> RecordedGroups:
    """The kernel's registration variable and the arta-exec installation that starts its witnesses."""
    return RecordedGroups("ARTA_CHECKER_GROUP_DIR", binary.resolve().parent / "arta-exec")


def check(binary: Path, args: list[Path | str], status: int, label: str,
          reason: str = "", *, timeout: int = 600) -> bytes:
    print(f"Checking {label}", flush=True)
    proc = run_supervised([binary, *args], capture_output=True, timeout=timeout,
                          recorded_groups=checker_groups(binary))
    verdict = {0: b"accepted\n", 1: b"refused\n", 2: b"no verdict\n"}[status]
    if (proc.returncode, proc.stdout) != (status, verdict) or reason.encode() not in proc.stderr:
        raise AssertionError(f"{label}: exit {proc.returncode}, stdout={proc.stdout!r}, "
                             f"stderr={proc.stderr.decode(errors='replace')}")
    return proc.stderr


def installation(path: Path, binary: Path, profile: str) -> Path:
    package = path / "bin"
    package.mkdir(parents=True)
    tools = ("arta-kernel", "con-agua", "con-ron", "con-leche", "foundation.ndjson", "arta-exec")
    for tool in tools:
        shutil.copy2(binary.parent / tool, package / tool)
    (path / "toolchain").symlink_to((binary.parent.parent / "toolchain").resolve(), target_is_directory=True)
    (path / "cross-check").write_text(profile + "\n", encoding="utf-8")
    return package / "arta-kernel"


def export_form(binary: Path, headings: Path, solution: Path, path: Path) -> None:
    """A record is read only as the exporter writes it.

    The solution just accepted is in that form: sorted keys, no white space, one spelling of each
    number and string. Each row below says the same thing another way. Before the rule the
    comparator read all of them. Then con-agua's own parser failed on an escape or a numeral, so
    a defective submitted solution got no verdict; and both checkers accept unsorted keys and
    CR LF line endings, which stays a deliberate difference from the reference checkers on forms
    the exporter never writes. Now a submitted row out of form is refused before a checker runs,
    and the same row in the engine's own challenge is no verdict.
    """
    rows = solution.read_bytes().split(b"\n")

    def first(marker: bytes) -> int:
        return next(i for i, row in enumerate(rows) if marker in row)

    def with_row(i: int, row: bytes) -> bytes:
        return b"\n".join(rows[:i] + [row] + rows[i + 1:])

    constant = first(b'{"const":')
    value = json.loads(rows[constant])
    unsorted = json.dumps({"ie": value["ie"], "const": value["const"]}, separators=(",", ":"), ensure_ascii=False).encode()
    assert json.loads(unsorted) == value and unsorted != rows[constant]
    binder = first(b'"binderInfo":"default"')
    sort = first(b'"sort":0}')
    variants = {
        "unsorted keys": with_row(constant, unsorted),
        "CR LF line endings": solution.read_bytes().replace(b"\n", b"\r\n"),
        "an escaped letter in a key": with_row(constant, rows[constant].replace(b'"ie":', b'"\\u0069e":')),
        "an escaped letter in a visibility": with_row(binder, rows[binder].replace(b'"default"', b'"\\u0064efault"')),
        "a negative zero": with_row(sort, rows[sort].replace(b'"sort":0}', b'"sort":-0}')),
        "an exponent on an index": with_row(sort, rows[sort].replace(b',"sort":0}', b'e0,"sort":0}')),
    }
    reformed = path / "reformed.ndjson"
    for label, text in variants.items():
        assert text != solution.read_bytes(), label
        reformed.write_bytes(text)
        report = check(binary, [headings, solution, reformed], 1, f"submitted export with {label}",
                       "row is not in the exporter's form")
        assert b"Checking con-agua" not in report, label
    reformed.write_bytes(variants["unsorted keys"])
    check(binary, [headings, reformed, solution], 2, "challenge with unsorted keys",
          "row is not in the exporter's form")


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--bin", type=Path, default=ROOT / ".cache/arta-kernel/bin/arta-kernel")
    p.add_argument("--chapter", type=Path)
    p.add_argument("--fixtures", type=Path)
    args = p.parse_args()
    binary = args.bin.resolve()
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        headings = path / "reader-headings.json"
        def write_headings(rows: Sequence[Mapping[str, object]]) -> None:
            headings.write_text(json.dumps(rows), encoding="utf-8")

        check(binary, [], 2, "missing inputs")
        if args.fixtures:
            suite = args.fixtures.resolve()
            solution, other = suite / "valid.ndjson", suite / "other.ndjson"
            controls = [{"theorem": ["KernelTest", "first"]},
                        {"theorem": ["KernelTest", "second"]},
                        {"definition": ["KernelTest", "flag"]}]
            write_headings(controls)
            completed = check(binary, [headings, solution, solution], 0, "all three headings")
            assert b"Checking con-agua\n" in completed and b" declarations (--verified)" in completed, completed
            export_form(binary, headings, solution, path)
            original = Export(solution)
            write_headings([controls[0]])
            challenge = suite / "ref-first.ndjson"
            orphan = path / "orphan.ndjson"
            entries = [json.loads(line) for line in original.lines]
            new_name = 1 + max(r["in"] for r in entries if "in" in r)
            new_expr = 1 + max(original.exprs)
            orphan.write_bytes(solution.read_bytes() + wire({"in": new_name, "str": {"pre": 0, "str": "sorryAx"}})
                               + wire({"ie": new_expr, "const": {"name": new_name, "us": []}}))
            for inputs, code in (([orphan, solution], 2), ([challenge, solution, orphan], 2), ([solution, orphan], 1)):
                reason = check(binary, [headings, *inputs], code, "forbidden orphan cell", "forbidden expression")
                assert b"Checking con-agua" not in reason
            split = path / "split-unit.ndjson"
            split_rows = original.lines.copy()
            line = original.decls["Nat"].line
            group = entries[line]["inductive"]
            split_rows[line:line + 1] = [wire({"inductive": {**group, "ctors": [], "recs": []}}),
                                        wire({"inductive": {**group, "types": []}})]
            split.write_bytes(b"".join(split_rows))
            check(binary, [headings, challenge, solution, split], 2, "split trusted inductive unit", "inductive declaration unit")
            check(binary, [headings, solution, split], 1, "split submitted inductive unit", "inductive declaration unit")
            predicate = suite / "predicate-Fixture.ndjson"
            rebound = suite / "predicate-Other.ndjson"
            check(binary, [headings, challenge, predicate, predicate], 0, "proof-local predicate and claim")
            check(binary, [headings, challenge, rebound, predicate], 1,
                  "inventory predicate rebound to True", "KernelTest.AuxPred")
            check(binary, [headings, challenge, challenge, predicate], 1,
                  "missing proof-local records", "missing solution record")
            check(binary, [headings, predicate, predicate, challenge], 2,
                  "inventory omits part of the frozen challenge", "KernelTest.AuxPred")
            host_pin = {"hostSha256": hashlib.sha256(predicate.read_bytes()).hexdigest()}
            write_headings([controls[0], host_pin])
            check(binary, ["--host", predicate, headings, challenge, predicate], 0,
                  "host record outside the challenge")
            check(binary, ["--host", predicate, headings, challenge, rebound], 1,
                  "rebound host record outside the challenge", "KernelTest.AuxPred")
            check(binary, ["--host", rebound, headings, challenge, rebound], 2,
                  "supplied host differs from reader pin", "host SHA-256 differs")
            rule, leaf = ("KernelTest", "middle"), ("KernelTest", "first")
            outline = {"theorem": ["KernelTest", "outline"], "sentences": [{"rule": rule}, {"leaf": leaf}]}
            write_headings([outline])
            rule_inventory = path / "rule-inventory.ndjson"
            holes(suite / "outline-Fixture.ndjson", rule_inventory, {leaf})
            statement = suite / "outline-statement.ndjson"
            check(binary, [headings, statement, suite / "outline-Fixture.ndjson", rule_inventory], 0,
                  "structured intermediate rule")
            check(binary, [headings, rule_inventory, suite / "outline-Fixture.ndjson", rule_inventory], 0,
                  "a designated leaf hole carries from challenge to inventory")
            check(binary, [headings, statement, suite / "outline-Other.ndjson", rule_inventory], 1,
                  "different rule body with the same type and child", "KernelTest.middle")
            holes(suite / "outline-Fixture.ndjson", rule_inventory, {rule, leaf})
            check(binary, [headings, statement, suite / "outline-Fixture.ndjson", rule_inventory], 2,
                  "trusted rule erased to a leaf", "inventory lacks assembled rule")
            witness = ["KernelTest", "witness"]
            slot = {"slot": witness, "auxPrefix": ["KernelTest", "_aux", 1]}
            bound = [["ProofLibrary", "fact"], ["True"], ["True", "intro"]]
            write_headings([{"theorem": witness}, {**slot, "constants": bound}])
            slot_statement = suite / "slot-statement.ndjson"
            check(binary, ["--export", headings, slot_statement, suite / "auxiliaries.ndjson"], 0,
                  "reachable helper chain and fresh external theorem, definition and inductive")
            check(binary, ["--helper", headings, slot_statement, suite / "auxiliaries.ndjson"], 1,
                  "helper output cannot introduce an external library", "unallocated declaration in helper output")
            # Only a slot's witness and its other auxiliaries may use one of its auxiliaries.
            check(binary, [headings, slot_statement, suite / "unused-aux.ndjson"], 1,
                  "a library lemma re-exports a helper",
                  "ProofLibrary.unusedWrapper uses KernelTest.witness's auxiliary KernelTest._aux.1.unused")
            check(binary, [headings, slot_statement, suite / "reserved.ndjson"], 1,
                  "external declaration in a reserved namespace", "reserved solution name")
            write_headings([{"theorem": witness}, {**slot, "constants": bound[1:]}])
            check(binary, [headings, slot_statement, suite / "auxiliaries.ndjson"], 1,
                  "a library name used through a private helper counts against the bound", "ProofLibrary.fact")
            write_headings([{"theorem": witness}, {"theorem": ["KernelTest", "otherWitness"]}, slot])
            check(binary, [headings, suite / "two-slots.ndjson", suite / "cross-slot.ndjson"], 1,
                  "another witness uses the first slot's auxiliary", "uses KernelTest.witness's auxiliary")
            helper = ["KernelTest", "helperWitness"]
            write_headings([{"theorem": helper}, {"slot": helper, "auxPrefix": ["KernelTest", "_aux", 2]}])
            check(binary, ["--helper", headings, suite / "helper-statement.ndjson", suite / "helper-proof.ndjson"], 0,
                  "helper introduces its own reachable theorem")
            group = ["KernelTest", "groupWitness"]
            group_slot = {"slot": group, "auxPrefix": ["KernelTest", "_aux", 3]}
            group_bound = [["ProofLibrary", "groupLeft"], ["ProofLibrary", "groupRight"], *bound[1:]]
            for allowed, code in ((group_bound, 1), (group_bound + [["ProofLibrary", "unused"]], 0)):
                write_headings([{"theorem": group}, {**group_slot, "constants": allowed}])
                check(binary, [headings, suite / "group-statement.ndjson", suite / "group-proof.ndjson"],
                      code, "transitive bound on the sibling of a proof-library lemma", "ProofLibrary.unused" if code else "")
            write_headings(controls)
            at = original.decls["Nat.bitwise"]
            assert isinstance(at.decl["hints"], dict) and "regular" in at.decl["hints"]
            altered = original.lines.copy()
            altered[at.line] = wire({at.kind: {**at.decl, "hints": "abbrev"}})
            unpinned = path / "different-foundation.ndjson"
            unpinned.write_bytes(b"".join(altered))
            check(binary, [headings, unpinned, unpinned], 2, "identical inputs with a changed foundation",
                  "reader foundation differs from installation: Nat.bitwise")
            extra_hole = path / "undesignated.ndjson"
            holes(solution, extra_hole, {("KernelTest", "alternate")})
            check(binary, [headings, extra_hole, solution], 2, "undesignated reference axiom",
                  "unpermitted axiom KernelTest.alternate")
            submitted = path / "submitted.ndjson"
            changed = path / "replacement.ndjson"
            shutil.copyfile(solution, submitted)
            shutil.copyfile(other, changed)
            command = [binary, headings, solution, submitted]
            with Supervised(command, timeout=300, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            recorded_groups=checker_groups(binary)) as started:
                assert started.stderr is not None
                first = started.stderr.readline()
                assert first == b"Checking input records\n", first
                changed.replace(submitted)
                stdout, stderr = started.communicate()
                assert (started.returncode, stdout) == (0, b"accepted\n"), stderr
            check(binary, [headings, solution, submitted], 1, "replacement affects only the next run")
            sentences = [["KernelTest", "sentenceOne"], ["KernelTest", "sentenceTwo"]]
            write_headings([{"theorem": ["KernelTest", "assembled"], "sentences": sentences}])
            check(binary, [headings, solution, solution], 0, "two full-context sentence declarations")
            check(binary, [headings, suite / "ref-assembled.ndjson", other], 1, "unused context binder omitted", "sentenceOne")
            defect = check(binary, [headings, solution, suite / "invalid-sentence.ndjson"],
                           1, "ill-typed lifted justification", "con-agua:")
            assert b"Checking con-agua" in defect
            write_headings([{"theorem": ["KernelTest", "alternate"], "sentences": sentences}])
            check(binary, [headings, solution, solution], 1, "assembly omits lifted sentences", "omits lifted")
            stable = ["KernelTest", "stableAssembly"]
            write_headings([{"theorem": stable}])
            check(binary, [headings, suite / "ref-stableAssembly.ndjson", other], 0, "same bare theorem with a different proof")
            write_headings([{"theorem": stable, "sentences": [["KernelTest", "stableSentence"]]}])
            check(binary, [headings, suite / "ref-stableAssembly.ndjson", other], 1, "same lifted type but different assembly", "stableAssembly")
            frozen = path / "frozen-statement.ndjson"
            holes(suite / "ref-stableAssembly.ndjson", frozen, {tuple(stable)})
            check(binary, [headings, frozen, solution], 2, "frozen statement requires its proof inventory",
                  "inventory lacks assembled value")
            check(binary, [headings, frozen, solution, solution], 0, "independent statement and proof inventory")
            check(binary, [headings, frozen, solution, other], 1, "only the inventoried proof changed",
                  "proof inventory differs: KernelTest.stableAssembly")
            check(binary, [headings, frozen, solution, path / "absent"], 2, "missing proof inventory")
            write_headings(controls)
            leche = installation(path / "fallback", binary, "con-leche")
            check(leche, [headings, solution, solution], 0, "con-leche cross-check")
            installed = leche.parent / "foundation.ndjson"
            installed.chmod(0o644)
            installed.write_bytes(installed.read_bytes().replace(b"\n", b" \n", 1))
            check(leche, [headings, solution, solution], 2, "installed foundation bytes changed",
                  "installed foundation SHA-256 differs")
            shutil.copyfile(binary.parent / "foundation.ndjson", installed)
            check(binary, [headings, other, solution], 1, "second heading differs", "second")
            write_headings([controls[2]])
            check(binary, [headings, other, solution], 1, "definition body differs", "flag")
            write_headings([{"theorem": ["KernelTest", "mentionsFlag"]}])
            check(binary, [headings, suite / "ref-mentionsFlag.ndjson", other], 1, "definition behind a heading differs", "flag")
            write_headings([controls[0]])
            check(binary, [headings, solution, other], 1, "unreferenced interface differences")
            write_headings([{"theorem": ["KernelTest", name]}
                            for name in ("naturalLiterals", "comparisons", "unicodeLiteral")])
            check(binary, [headings, solution, solution], 0, "Nat and Unicode literal computations")
            write_headings([{"theorem": ["KernelTest", "naturalLiterals"]}])
            check(binary, [headings, suite / "ref-naturalLiterals.ndjson", other], 1, "heading missing from the solution", "naturalLiterals")
            write_headings([])
            check(binary, [headings, solution, solution], 2, "empty heading inventory")
            write_headings([controls[0], controls[0]])
            check(binary, [headings, solution, solution], 2, "duplicate reader heading", "duplicate")
            write_headings([{"theorem": ["Missing"]}])
            check(binary, [headings, solution, solution], 2, "incomplete reader challenge")
            write_headings([controls[0]])
            garbage = path / "unreadable.ndjson"
            garbage.write_text("not an export\n", encoding="utf-8")
            check(binary, [headings, solution, garbage], 1, "unparseable proof export", "malformed solution")
            check(binary, [headings, garbage, solution], 2, "unparseable challenge")
            bad_trust = check(binary, [headings, garbage, suite / "invalid.ndjson"], 2,
                              "a defective reference takes precedence over an invalid proof")
            assert b"Checking con-agua" not in bad_trust
            unknown_format = path / "unknown-format.ndjson"
            header, body = solution.read_bytes().split(b"\n", 1)
            version = b'"format":{"version":"3.1.0"}'
            assert header.count(version) == 1
            unknown_format.write_bytes(header.replace(version, b'"format":{"version":"9.0"}') + b"\n" + body)
            check(binary, [headings, unknown_format, solution], 2, "unsupported reader export format")
            check(binary, [headings, solution, path / "absent"], 2, "missing proof export")
            check(binary, [headings, solution, suite / "invalid.ndjson"], 1, "invalid declaration", "con-agua")
            raw = suite / "mutual.ndjson"
            raw_export = Export(raw)
            members = [raw_export.decls[f"MutualProbe.{name}"] for name in ("Tree", "Forest")]
            assert members[0].line == members[1].line
            for member in members:
                assert member.kind == "types" and member.decl["isReflexive"] is True
                assert member.decl["all"] == [m.decl["name"] for m in members]
            for name, cmd in commands():
                verdict = run_supervised([*cmd, raw], capture_output=True, timeout=60, check=True)
                expected = "accept" if name == "agua" else f"con-{name}: accepted 2 declarations (--verified)"
                assert verdict.stdout == (expected + "\n").encode(), verdict
                print(f"Mutual-reflexive Tree/Forest: {name}: {expected}", flush=True)
            write_headings([{"theorem": ["MutualProbe", "emptyExists"]}])
            mutual = suite / "mutual-target.ndjson"
            for profile in (binary, leche):
                check(profile, [headings, mutual, mutual], 0, "mutual-reflexive family under the installed profile")
        if args.chapter:
            chapter = args.chapter.resolve()
            target = ["Corpus", "Axler", "inner_definite"]
            host = path / "almanac.ndjson"
            host_pin = {"hostSha256": chapter_host(chapter / "chapter-a.ndjson", host)}
            write_headings([{"theorem": target}, host_pin])
            for file in ("match", "mismatch"):
                holes(chapter / (file + ".ndjson"), path / (file + "-hole.ndjson"), {tuple(target)})
            bare = check(binary, ["--host", host, headings, path / "match-hole.ndjson", chapter / "chapter-a.ndjson"], 0, "Ch6A heading")
            print(bare.decode().rstrip(), flush=True)
            check(binary, ["--host", host, headings, path / "mismatch-hole.ndjson", chapter / "chapter-a.ndjson"],
                  1, "changed Ch6A heading", "inner_definite")
            write_headings([{"theorem": target, "sentences": [[*target, "sentence1"]]}, host_pin])
            lift = Path(__file__).resolve().with_name("LiftChapter.lean")
            lean = binary.parent.parent / "toolchain/bin/lean"
            for file in ("match.ndjson", "chapter-a.ndjson"):
                print(f"Building single-sentence Ch6A control from {file}", flush=True)
                with (path / file).open("wb") as output:
                    run_supervised([lean, "-DwarningAsError=true", "--run", lift, chapter / file],
                                   stdout=output, check=True, timeout=300)
            holes(path / "match.ndjson", path / "sentence-hole.ndjson", {(*target, "sentence1")})
            timing = check(binary, ["--host", host, headings, path / "match-hole.ndjson", path / "chapter-a.ndjson",
                                    path / "sentence-hole.ndjson"],
                           0, "Ch6A full-context sentence and assembled heading")
            print(timing.decode().rstrip(), flush=True)
            check(binary, ["--host", host, headings, path / "mismatch-hole.ndjson", path / "chapter-a.ndjson",
                           path / "sentence-hole.ndjson"], 2, "inventory contradicts the independently frozen statement",
                  "inner_definite")
            check(binary, ["--host", host, headings, path / "sentence-hole.ndjson", chapter / "chapter-a.ndjson"],
                  1, "original chapter lacks the requested sentence", "sentence1")
    print("Kernel verdict controls passed.", flush=True)


if __name__ == "__main__":
    main()

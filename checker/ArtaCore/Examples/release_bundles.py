#!/usr/bin/env python3
"""Write the checked examples in the release's format.

The manuscript notes describe each proof and its two altered copies. Read all
counts, verdicts, source locations and justification edits from the replay.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import os
import re
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Final, Literal, TypedDict, cast

ROOT: Final = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from ArtaCore import processes
from ArtaCore.Input.justifications import erasure, justification_slots  # noqa: E402

PROTOTYPE: Final = ROOT / ".cache/prototype"
FILES: Final = ("original.lean", "proof.arta.lean", "rendered.html", "checker-record.txt",
                "checker-record.json", "closers.txt", "source-map.tsv", "README.md")

RecordKind = Literal["parser", "run"]


@dataclass(frozen=True)
class Example:
    name: str
    kind: RecordKind
    listing: str


# Listing order of the published index, then the three examples the parser extension admitted.
EXAMPLES: Final = (
    Example("zero_smul", "parser", "Theorem 1.30, the number 0 times a vector."),
    Example("scalar_neg_smul", "parser", "`(-a) • x = -(a • x)`; the listing gives no theorem number."),
    Example("linear_map_zero", "parser", "Theorem 3.10, linear maps take 0 to 0."),
    Example("ordered_degrees_independent", "parser",
            "functions of degrees 0 to n are linearly independent; the listing gives no theorem number."),
    Example("pythagoras", "parser", "Theorem 6.12, the Pythagorean theorem."),
    Example("norm_basic", "run", "Theorem 6.9, basic properties of the norm."),
    Example("orthogonality_zero", "run", "Theorem 6.11, orthogonality and zero."),
    Example("parallelogram", "run", "Theorem 6.21, the parallelogram equality."),
    Example("orthonormal_linIndep", "run", "Theorem 6.25, orthonormal lists are linearly independent."),
    Example("bessel_6_26", "parser", "Bessel's inequality, numbered 6.26 in the listing."),
    Example("orthonormal_length_dim", "run",
            "Theorem 6.28, orthonormal lists of the right length are orthonormal bases."),
)
PARSER_RECORD_NAMES: Final = tuple(example.name for example in EXAMPLES if example.kind == "parser")
PARSER_RECORD_EXAMPLES: Final = (", ".join(f"`{name}`" for name in PARSER_RECORD_NAMES[:-1]) +
                               f" and `{PARSER_RECORD_NAMES[-1]}`")
ORDINALS: Final = ("no", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine",
                   "ten", "eleven", "twelve")


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def grouped(number: int) -> str:
    return f"{number:,}"


def words(number: int) -> str:
    return ORDINALS[number] if number < len(ORDINALS) else str(number)


@dataclass(frozen=True)
class Run:
    """What one checked run wrote for one example."""
    original: str
    proof: str
    record_text: str
    record_json: bytes
    record: dict[str, object]
    rendered: str
    closers: str
    source_map: str


def load(example: Example, prototype: Path = PROTOTYPE) -> Run:
    folder = prototype / "examples" / example.name
    if example.kind == "parser":
        record_text = (prototype / "parser" / f"{example.name}.record.txt").read_text()
        json_path = prototype / "parser" / f"{example.name}.json"
    else:
        record_text = (folder / "checker-record.txt").read_text()
        json_path = folder / "checker-record.json"
    record_json = json_path.read_bytes()
    return Run(
        original=(folder / "before.arta.lean").read_text(),
        proof=(folder / "proof.arta.lean").read_text(),
        record_text=record_text,
        record_json=record_json,
        record=cast(dict[str, object], json.loads(record_json)),
        rendered=(folder / "rendered.html").read_text(),
        closers=(folder / "closers.txt").read_text(),
        source_map=(folder / "source-map.tsv").read_text())


def integer(record: dict[str, object], field: str) -> int:
    value = record.get(field)
    require(isinstance(value, int) and not isinstance(value, bool), f"record field {field} is not a count")
    return cast(int, value)


def text(record: dict[str, object], field: str) -> str:
    value = record.get(field)
    require(isinstance(value, str) and bool(value), f"record field {field} is not text")
    return cast(str, value)


def verify_universe_records(record_text: str, name: str) -> None:
    """Refuse records from a run that predates recorded universe verification."""
    header = re.search(r"^Recorded universe inputs: (\d+) rule constant records; "
                       r"(\d+) written readings\.$", record_text, re.M)
    require(header is not None, f"{name}: missing recorded universe inputs")
    counts = cast(re.Match[str], header).groups()
    for count, marker in zip(counts, ("RULE_CONSTANT ", "WRITTEN_READING ")):
        require(int(count) == len(re.findall(rf"^{marker}", record_text, re.M)),
                f"{name}: {marker.strip()} record count differs")
    for statement in (
            "Every rule constant record was consumed and every written reading was verified.",
            "Native reading completed defaults, instances, coercions, and postponed syntax before the checker "
            "applied recorded universe vectors.",
            "Witnesses carry universe vectors in Expr.const nodes; written readings record only vectors in "
            "constant-occurrence preorder."):
        require(statement in record_text, f"{name}: universe verification statement missing")


def verify_run(example: Example, run: Run, commit: str) -> None:
    """The records describe an accepted check of exactly these bytes at this commit."""
    name = example.name
    record = run.record
    for field in ("parsed", "headingChecked", "kernelChecked", "coreChecked", "surfaceChecked",
                  "mutationRejected", "headingMutationRejected"):
        require(record.get(field) is True, f"{name}: {field} is not true")
    require(record.get("stage") == "complete", f"{name}: the run did not complete")
    require(integer(record, "inputBytes") == len(run.proof.encode()), f"{name}: byte count differs")
    require(erasure(run.original) == erasure(run.proof), f"{name}: prose differs outside justifications")
    require(run.record_text.startswith("ACCEPTED\nArta core derivation."), f"{name}: no acceptance header")
    verify_universe_records(run.record_text, name)
    require(record.get("recordCommit") == commit, f"{name}: record commit differs")
    require(f"Implementation commit: {commit}\n" in run.record_text, f"{name}: record text commit differs")
    same_proof = (record.get("checkedSource") == run.proof if example.kind == "run" else
                  record.get("inputSha256") == hashlib.sha256(run.proof.encode()).hexdigest())
    require(same_proof, f"{name}: checked source differs")
    require(run.rendered.lstrip().lower().startswith("<!doctype html>"), f"{name}: rendering is not HTML")
    require("⊢" in run.rendered and "⊣" not in run.rendered, f"{name}: rendering has the old mark")
    rows = list(csv.reader(run.source_map.splitlines(), delimiter="\t"))
    require(rows[0] == ["core_path", "before_line", "source_sentence"], f"{name}: source map header")
    lines = run.original.splitlines()
    for path, line, sentence in rows[1:]:
        require(lines[int(line) - 1].strip() == sentence, f"{name}: source map row {path} differs")


def nodes(run: Run) -> int:
    return len(run.source_map.splitlines()) - 1


def changed_slots(run: Run) -> list[tuple[int, int, str, str, str]]:
    """(first line, last line, line before, original text, new text) of each rewritten justification."""
    before = justification_slots(run.original)
    after = justification_slots(run.proof)
    require(len(before) == len(after), "justification slot count differs")
    lines = run.original.splitlines()
    result = []
    for old, new in zip(before, after):
        if old.text != new.text:
            result.append((old.first + 1, old.end, lines[old.first - 1].strip(), old.text, new.text))
    return result


def differences_section(run: Run, closers: frozenset[str]) -> str:
    """The section `How proof.arta.lean differs from original.lean`, from the two files."""
    changes = changed_slots(run)
    if not changes:
        require(run.original == run.proof, "files differ outside the justification slots")
        return ("They do not differ: `proof.arta.lean` is `original.lean`, byte for byte, since none of "
                "its justifications holds a tactic script.")
    kinds = {("closer" if any(new.strip()[3:].startswith(c + " ") or new.strip()[3:] == c
                              for c in closers) else "term") for *_, new in changes}
    replacement = {frozenset({"closer"}): "a closer call", frozenset({"term"}): "a term"}.get(
        frozenset(kinds), "a closer call or a term")
    term_in_script = any("by" not in old.split(":=", 1)[1].split()[:1] for *_, old, _ in changes)
    script = "the tactic script, or the term containing one," if term_in_script else "the tactic script"
    parts = [f"In justifications only. In {words(len(changes))} justifications {script} is replaced by "
             f"{replacement}. No prose, formula, binder, citation or chain operator was edited. The "
             "changes, with leading spaces removed (`-` is `original.lean`, `+` is `proof.arta.lean`):"]
    for index, (first, last, previous, old, new) in enumerate(changes, 1):
        where = f"line {first}" if first == last else f"lines {first} to {last}"
        body = [f"   - {line.strip()}" for line in old.splitlines()] + \
            [f"   + {line.strip()}" for line in new.splitlines()]
        parts.append(f"{index}. The justification at {where} of `original.lean`, after the line "
                     f"`{previous}`:\n\n   ```\n" + "\n".join(body) + "\n   ```")
    return "\n\n".join(parts)


def contradiction_lines(run: Run) -> list[int]:
    return [index for index, line in enumerate(run.proof.splitlines(), 1)
            if line.strip().startswith(("Suppose for a contradiction", "Suppose, for a contradiction",
                                        "Suppose not"))]


def checker_paragraph(example: Example, run: Run, commit: str, semantics: str) -> str:
    paragraph = (f"Arta Lean checked the proof at commit `{commit}`. "
                 f"It implements the rules in [*The Core Semantics of Arta*]({semantics}), including "
                 "the ten proof constructs under their "
                 "printed names, each checked by its one rule, with no construct for proof by "
                 "contradiction. Written-reading records supply only universe-level vectors, one per constant "
                 "occurrence, including repeated occurrences. The checker completed native reading "
                 "with its defaults, instances, coercions and postponed syntax before applying vectors "
                 "to residual universe levels; already fixed levels had to agree after normalization. "
                 "The checker compared each written term with its own constant vectors. Its expected type "
                 "could depend on earlier arguments and their records. "
                 "It computed the shared levels of existential rules, definition equations and constructors "
                 "from their carrier or exposed type. "
                 "The independent artifact check refused missing or unused records. "
                 "These checks establish this derivation, not a proof of general completeness.")
    found = contradiction_lines(run)
    if found:
        # The sentence below describes this example's goals; another would need its own.
        require(example.name == "ordered_degrees_independent", f"{example.name}: undescribed contradiction")
        require(all("c i ≠ 0" in run.proof.splitlines()[line - 1] for line in found),
                f"{example.name}: the suppositions are not of c i ≠ 0")
        where = " and ".join(str(line) for line in found)
        times = {1: "once", 2: "twice"}.get(len(found), f"{words(len(found))} times")
        paragraph += (f" This proof argues by contradiction {times}, at lines {where} of "
                      "`proof.arta.lean`. As that document prescribes, each supposition for a "
                      "contradiction, at a goal `c i = 0`, became a `suffices` step to the double "
                      "negation of the goal, citing the library's classical result `of_not_not`, "
                      "followed by a plain `suppose` of `c i ≠ 0`; the surface check confirmed that the "
                      "goal after each supposition is `False` and that each supposition is used.")
    return paragraph


def parser_paragraph(run: Run) -> str:
    leaves = integer(run.record, "leaves")
    consumed = ("found no leaf records to consume" if leaves == 0 else
                f"consumed its {grouped(leaves)} leaf record{'s' if leaves != 1 else ''}")
    return ("The Arta Lean manuscript parser read `proof.arta.lean` as bytes, all "
            f"{grouped(integer(run.record, 'inputBytes'))} of them, and produced the core proof from them: "
            "every formula and justification that the file writes is read from its slice of the file, and "
            "what the elaboration adds, such as the links that close a chain, `False` as the goal at a "
            "contradiction, or the cited step of a proof by contradiction, is shown in "
            "`checker-record.txt`. The parser "
            "reads a bounded fragment of the language, the theorem and proof forms that these examples "
            "use, and refuses the forms it does not cover. It reads a theorem with its heading, not a "
            "whole book. The heading's name and statement were checked against the theorem in the "
            "imported interface. The checker then checked the tree, and Lean's kernel accepted the "
            f"complete closed term as a theorem. An independent check reread the tree, {consumed} and "
            "compared the type and value it reconstructed, structurally up to bound names, with that "
            "accepted declaration, and a surface check confirmed that each sentence's citations and its "
            "`Hence` are used where the sentence says. The run made "
            f"{grouped(integer(run.record, 'kernelCalls'))} kernel calls.")


def record_text_paragraph(example: Example, commit: str) -> str:
    if example.kind == "parser":
        return ("`checker-record.txt` is the readable derivation of the parsed tree that was checked: "
                "every proof node with its rule, telescope, goal and reason, every recorded witness, every "
                "closer call and its closer-witness type checks, the consumed rule constant universe "
                "records and written source strings with constant-occurrence universe vectors, with the input "
                "file's digest and a header "
                "that gives the kernel's verdict and its number of calls. "
                f"Arta Lean wrote it at commit `{commit}`, and the bundle preserves those bytes.")
    return ("`checker-record.txt` is the readable derivation of the parsed tree that was checked: every "
            "proof node with its rule and its written arguments, the line of each sentence in the library "
            "file from which the listing was taken, every successful judgment with its telescope and "
            "goal, the instance arguments that reading inserted, the consumed rule constant universe "
            "records and written source strings with constant-occurrence universe vectors, under a header "
            f"that identifies the checked commit `{commit}` and gives the kernel's verdict and number of calls. "
            f"The records for {PARSER_RECORD_EXAMPLES} give display summaries for judgments. "
            "This record includes the complete closed artifact and the universe vectors in every witness.")


def record_json_paragraph(example: Example, run: Run, notes: dict[str, str]) -> str:
    common = ("It records that the file was parsed (`parsed`), that its heading matched "
              "(`headingChecked`), that the kernel accepted the term (`kernelChecked`), that the "
              "independent check and the surface check passed (`coreChecked`, `surfaceChecked`), and "
              "that the altered copies were refused")
    location = "written by the checker and copied byte for byte"
    if example.kind == "run":
        return (f"`checker-record.json` is the run's record for this proof, {location}. {common} "
                "(`mutationRejected`, `headingMutationRejected`), with the checker's messages. Its field "
                "`checkedSource` holds the exact text that was checked, which is `proof.arta.lean`. Unlike "
                f"the records of {PARSER_RECORD_EXAMPLES}, it holds no comparison with a tree written by hand.")
    sorts = notes["treeDifferences"]
    count = integer(run.record, "differences")
    require(run.record.get("structurallyEqual") is False, f"{example.name}: trees unexpectedly equal")
    return (f"`checker-record.json` is the run's record for this proof, {location}. {common}, with the "
            "checker's messages. Its fields `structurallyEqual` and `differences` compare the parsed tree "
            "with the tree that an earlier check of this proof used, which was written by hand and has "
            "since been carried over to the current core's constructs: the two "
            f"differ literally in {count} places, {sorts} The earlier tree "
            "plays no part in this check.")


def source_map_paragraph(run: Run) -> str:
    count = nodes(run)
    noun = "node" if count == 1 else "nodes"
    return (f"`source-map.tsv` maps each of the core proof's {count} proof-judgment {noun} (the root, and "
            "the node that begins each continuation, part, arm and block) to its sentence, by the line of "
            "that sentence in `original.lean` (column `before_line`). It is a guide for the reader, not an "
            "input to the check. An obligation or justification node has no row of its own in the map: it "
            "belongs to the sentence of the nearest proof-judgment node above it. `proof.arta.lean` has the "
            "same sentences; where a justification of several lines became one line, the later line "
            "numbers differ.")


def closer_names(closers: str) -> frozenset[str]:
    return frozenset(match.strip("«»") for match in re.findall(r"^closer (.+?), theory size", closers, re.M))


def closers_paragraph(run: Run) -> str:
    calls = len(re.findall(r"J-Closer", run.record_text.split("Successful", 1)[0]))
    eliminators = re.findall(r"^eliminator (\S+)$", run.closers, re.M)
    lead = ("The proof makes no closer call. `closers.txt` lists the nine library closers, which were "
            "declared with fixed theories before the check" if calls == 0 else
            ("The closer call" if calls == 1 else "Each closer call") +
            " in the proof names one of nine library closers, which were declared with fixed theories "
            "before the check. `closers.txt` lists them and their theories")
    names = ", ".join(f"`{name}`" for name in eliminators)
    require(eliminators[:2] == ["Arta.Rule.cases", "Or.elim"], "unexpected case-analysis eliminators")
    tail = ("; the list is the same for every example. The file also lists the eliminators that the "
            f"check's interface declares, {names}, with their cases and argument positions.")
    induction = [name for name in eliminators if name.startswith("Nat.")]
    if induction:
        require(not any(f"via {name}" in run.record_text for name in induction), "an induction is used")
        tail += f" This proof does not use the {words(len(induction))} induction principles among them."
    return lead + tail + (" The closer `rw [rules, proof]` may rewrite the goal or the final bracketed "
                          "proof and then close by exact.")


def release_link(directory: Path, relative: str) -> str:
    return os.path.relpath(ROOT.parent / relative, directory)


class OptionalRevision(TypedDict, total=False):
    rev: str


class LakePackage(OptionalRevision):
    name: str
    type: str


class LakeManifest(TypedDict):
    packages: list[LakePackage]


def trusted_reader(commit: str, runs: dict[str, Run], checker_readme: str) -> str:
    """Describe the reader from the manifest of the run being packaged."""
    require(re.fullmatch(r"[0-9a-f]{40}", commit) is not None, "the reader requires the full checked commit")
    manifest: LakeManifest = json.loads(processes.output(
        ["git", "show", f"{commit}:./lake-manifest.json"], cwd=ROOT))
    pin = processes.output(["git", "show", f"{commit}:./lean-toolchain"], cwd=ROOT).strip()
    toolchains = {(text(run.record, "leanVersion"), text(run.record, "leanCommit"))
                  if "leanVersion" in run.record or "leanCommit" in run.record else (None, None)
                  for run in runs.values()}
    require(len(toolchains) == 1, "the examples record different Lean toolchains")
    version, compiler = toolchains.pop()
    if version is None and compiler is None:
        # Older records identify the checker revision and its toolchain pin.
        version = processes.output(["lean", "--short-version"], cwd=ROOT).strip()
        compiler = processes.output(["lean", "--githash"], cwd=ROOT).strip()
    require(isinstance(version, str) and pin == f"leanprover/lean4:v{version}",
            "the Lean version differs from the checked revision's toolchain")
    require(isinstance(compiler, str) and re.fullmatch(r"[0-9a-f]{40}", compiler) is not None,
            "the reader requires the Lean compiler commit")
    names = ("mathlib", "batteries", "aesop", "Qq", "proofwidgets", "plausible", "LeanSearchClient",
             "importGraph", "Cli")
    pins = {pkg["name"]: pkg.get("rev", "") for pkg in manifest["packages"] if pkg["type"] == "git"}
    require(set(pins) == set(names), "the manifest differs from the release's trusted reader packages")
    for name, revision in pins.items():
        require(re.fullmatch(r"[0-9a-f]{40}", revision) is not None, f"{name}: missing pinned revision")
    rows = "\n".join(f"| {name} | `{pins[name]}` |" for name in names)
    theorem_index = processes.output(
        ["git", "show", f"{commit}:./ArtaCore/Examples/release-theorems.tsv"], cwd=ROOT)
    theorem_rows = [line.split() for line in theorem_index.splitlines() if line and not line.startswith("#")]
    require([row[2] for row in theorem_rows] == [example.name for example in EXAMPLES],
            "the theorem index and published examples differ")
    theorems = ", ".join(f"`{target.rsplit('.', 1)[-1]}`" for target, _, _ in theorem_rows)
    return ("## Trusted reader\n\n"
            f"The Lean {version} toolchain and its kernel (commit `{compiler}`), Mathlib and the eight "
            "other libraries below supply the host for reading "
            "formulas. The release's own Arta library supplies its sentence elaborators, the Almanac and the "
            f"correspondence package (`artaSemantics` in `checker/correspondence/`) at the checked commit `{commit}`. The Arta checker verifies each derivation "
            "against this reader. A defect in the reader's elaborators, notation, instances or initialization "
            "code can change how a formula reads.\n\n"
            "From `checker/`, run `./arta-lean check FILE --theorem T` to check a new proof; "
            f"see [`{checker_readme}`]({checker_readme}) for build instructions, the per-theorem reviewed "
            "interfaces, and Arta Lean's sentence and closer rules. "
            "The checker takes the theorem and its interface from the committed index and verifies the "
            "corpus sources and their compiled imports before reading the proof. "
            f"The names in `Corpus.Axler` are {theorems}.\n\n"
            "The worked example gives a second proof of Theorem 6.28. From `checker/`, run "
            "`./arta-lean check manuscripts/worked-6.28.arta.lean --theorem orthonormal_length_dim`.\n\n"
            f"| Library | Pinned revision |\n| --- | --- |\n{rows}\n")


def readme(example: Example, run: Run, commit: str, notes: dict[str, str], folder: Path) -> str:
    name = example.name
    for filename, expected in (("original.lean", run.original), ("proof.arta.lean", run.proof)):
        require((ROOT / "manuscripts" / name / filename).read_text() == expected,
                f"{name}: checked and packaged {filename} differ")
    title, proof_section, mutations = notes["title"], notes["proof"], notes["mutations"]
    differences = differences_section(run, closer_names(run.closers))
    for field in ("mutationError", "headingMutationError", "unusedLeadingCitationError"):
        if field == "headingMutationError":
            require(text(run.record, field).startswith("parsed heading differs from the frozen theorem type"),
                    f"{name}: heading mutation refused for another reason")
            continue
        if field in run.record:
            require(f"`{text(run.record, field)}`" in mutations, f"{name}: {field} is not the one described")
    checked_section = "\n\n".join([
        checker_paragraph(example, run, commit, release_link(folder, "semantics/README.md")),
        parser_paragraph(run), mutations,
        record_text_paragraph(example, commit), record_json_paragraph(example, run, notes),
        source_map_paragraph(run), closers_paragraph(run)])
    files = ", ".join(f"[{filename}]({filename})" for filename in FILES if filename != "README.md")
    return (f"{title}\n\n{files}\n\nOpen [rendered.html](rendered.html) in a web browser to read the proof.\n\n## The proof\n\n{proof_section}\n\n## What was checked, and by what\n\n"
            f"{checked_section}\n\n## How proof.arta.lean differs from original.lean\n\n{differences}\n\n"
            "## Scope of the check\n\n"
            "The checker reads one theorem in the published fragment. Its trusted inputs include "
            "the imported declarations, notation, instances and closer theories. The kernel checks "
            "the resulting proof term. The HTML rendering is provided for reading.\n")


def index(runs: dict[str, Run], commit: str, directory: Path) -> str:
    semantics = release_link(directory, "semantics/README.md")
    metatheory = release_link(directory, "metatheory/README.md")
    holds = (
        "Each folder contains the original listing (`original.lean`), the checked manuscript "
        "(`proof.arta.lean`) and its rendering (`rendered.html`). The README lists every changed "
        "justification and the outcome of each control. `checker-record.txt` gives the derivation "
        "and `checker-record.json` records the verdicts. `source-map.tsv` identifies the sentence "
        "for each proof node. `closers.txt` lists the closers, their theories, and the eliminators."
    )
    require([name for name, run in runs.items() if contradiction_lines(run)] == ["ordered_degrees_independent"],
            "the index names the wrong examples as arguing by contradiction")
    total_bytes = sum(len(run.proof.encode()) for run in runs.values())
    total_edits = sum(len(changed_slots(run)) for run in runs.values())
    total_nodes = sum(nodes(run) for run in runs.values())
    listing = "\n".join(f"- [`{example.name}`]({example.name}/README.md): {example.listing}"
                        for example in EXAMPLES)
    return (
        "# Examples\n\n"
        "These are the published proofs: proofs written in Arta and checked by Arta Lean using the rules in "
        f"[*The Core Semantics of Arta*]({semantics}). Two theorems about the "
        f"calculus are proved in the [Lean metatheory]({metatheory}). "
        "Most are proofs from Axler, *Linear Algebra Done Right*, fourth edition, including Bessel's "
        "inequality (6.26). The two exceptions, `scalar_neg_smul` and `ordered_degrees_independent`, are "
        "auxiliary results from the transcription, written in the book's setting.\n\n"
        f"{listing}\n\n## What each folder holds\n\n{holds}\n\n"
        f"The examples {PARSER_RECORD_EXAMPLES} have the parser's detailed record, and a JSON "
        "comparison with an earlier hand-built tree. The others have the compact record and JSON of the "
        "driver that checked them. Both describe the tree parsed from the published bytes.\n\n"
        "To trace a sentence, find its line in `original.lean`, look up that number under `before_line` "
        "in `source-map.tsv`, and find the row's integer path in the judgment list of "
        "`checker-record.txt`. The skeleton names the same child edges "
        "by role. `root` is `#[]`, and each child appends its zero-based index.\n\n"
        "## How they were checked\n\n"
        f"Arta Lean checked every example at commit `{commit}`, and accepted each one. For each example:\n\n"
        "- The Arta Lean manuscript parser read `proof.arta.lean` as bytes and produced its core proof. "
        "Every formula and justification that the file writes is read from its slice of the file, and "
        "`checker-record.txt` shows what the elaboration adds. The files hold "
        f"{grouped(total_bytes)} bytes in all.\n"
        "- The heading's name and statement were checked against the theorem in the imported interface.\n"
        "- The checker checked the tree, and Lean's kernel accepted the complete closed term as a theorem.\n"
        "- An independent check reread the tree, and compared the type and value it reconstructed, "
        "structurally up to bound names, with that accepted declaration.\n"
        "- A surface check confirmed that each sentence's citations and its `Hence` are used where the "
        "sentence says.\n\n"
        "The parser reads a bounded fragment of the language, the theorem and proof forms that these "
        "examples use, and it reads a theorem with its heading, not a whole book.\n\n"
        f"[*The Core Semantics of Arta*]({semantics}) gives the rules for "
        "the ten proof constructs under their printed names, each checked by its one rule. The core has no "
        "construct for proof by contradiction. `ordered_degrees_independent`, the one example that argues "
        "by contradiction, was checked with each of its suppositions for a contradiction elaborated, as "
        "that document prescribes, into a `suffices` step that cites the library's classical result "
        "`of_not_not`, followed by a plain `suppose`.\n\n"
        "Written-reading records supply only universe-level vectors, "
        "one per constant occurrence, including repeated occurrences. The checker completed native reading "
        "with its defaults, instances, coercions and postponed syntax before applying vectors to residual "
        "universe levels; already fixed levels had to agree after normalization. It computed the shared levels "
        "of existential rules, definition equations and constructors from their carrier or exposed type. "
        "The independent artifact check refused "
        "missing or unused records. These checks establish these derivations, not a proof of general "
        "completeness.\n\n"
        "Altered copies of the files were refused. For each example, these two copies were refused:\n\n"
        "- a copy with its proof changed in one place: a formula, so that a sentence no longer states its "
        "goal, or a citation, so that it names a result outside the proof's signature or one the "
        "justification does not use;\n"
        "- a copy with a conclusion of its heading negated.\n\n"
        "For Bessel's inequality, a copy whose chain leads with a "
        "citation that the chain does not use was refused as well. Each example's README names its altered "
        "copies and the checker's messages.\n\n"
        f"Across the examples, {total_edits} justifications were rewritten, and no prose, formula, "
        "binder, citation or chain operator was edited. The source maps cover the "
        f"{total_nodes} proof-judgment nodes of the core proofs.\n\n"
        "## Scope of the check\n\n"
        "The Arta Lean manuscript parser and checker cover the fragment that these proofs use. The checker "
        "relies on the formula reader, on the libraries listed below and on the "
        "closer theories in each folder's `closers.txt`. A closer may search the environment. The checker confines "
        "the term it returns to the permitted declarations.\n")


def require_empty(output: Path) -> None:
    if output.exists() and any(output.iterdir()):
        raise ValueError(f"choose an empty bundle output directory: {output}")


def write(output: Path, commit: str, notes: dict[str, dict[str, str]], prototype: Path = PROTOTYPE,
          *, for_release: bool = False) -> None:
    require(set(notes) == {example.name for example in EXAMPLES}, "expected notes for every published proof")
    require_empty(output)
    runs: dict[str, Run] = {}
    closers: set[str] = set()
    for example in EXAMPLES:
        run = load(example, prototype)
        verify_run(example, run, commit)
        runs[example.name] = run
        closers.add(run.closers.split("\n\neliminator ", 1)[0])
    require(len(closers) == 1, "the closer declarations differ between examples")
    link_root = ROOT.parent / "examples" if for_release else output
    reader_example = trusted_reader(commit, runs, release_link(link_root / EXAMPLES[0].name, "checker/README.md"))
    reader_index = trusted_reader(commit, runs, release_link(link_root, "checker/README.md"))
    for example in EXAMPLES:
        run = runs[example.name]
        folder = output / example.name
        folder.mkdir(parents=True, exist_ok=True)
        (folder / "original.lean").write_text(run.original)
        (folder / "proof.arta.lean").write_text(run.proof)
        (folder / "rendered.html").write_text(run.rendered)
        (folder / "checker-record.txt").write_text(run.record_text)
        (folder / "checker-record.json").write_bytes(run.record_json)
        (folder / "closers.txt").write_text(run.closers)
        (folder / "source-map.tsv").write_text(run.source_map)
        (folder / "README.md").write_text(
            readme(example, run, commit, notes[example.name], link_root / example.name) + "\n" + reader_example)
        require(sorted(path.name for path in folder.iterdir()) == sorted(FILES), f"{example.name}: file set")
        print(f"wrote {example.name}: {nodes(run)} nodes, {integer(run.record, 'kernelCalls')} kernel calls",
              flush=True)
    (output / "README.md").write_text(index(runs, commit, link_root) + "\n" + reader_index)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--commit", required=True)
    parser.add_argument("--output", type=Path, default=ROOT / ".cache/examples")
    parser.add_argument("--notes", type=Path, default=Path(__file__).with_name("manuscript-notes.json"),
                        help="titles, manuscript descriptions and altered copies")
    args = parser.parse_args()
    write(args.output, args.commit, cast(dict[str, dict[str, str]], json.loads(args.notes.read_text())))


if __name__ == "__main__":
    main()

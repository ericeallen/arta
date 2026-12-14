"""Valid proofs whose sentences or slots share one library proof stay within the work allowance.

The comparator reads each declaration's references once. A slot's walk enters library declarations
only within its bound, so the comparator's work is charged per distinct cell, not once for each
slot or sentence that reaches the same proof.
"""

from __future__ import annotations

from collections.abc import Callable
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from extra_declarations import Name, Records, TRUE, TRUE_INTRO, wire_name
from primitives import Row
from test_verdict import ROOT, check

SHARED: Name = ("Helper", "sharedLemma")

Shape = Callable[[Records, Records], list[Row]]


def book(count: int) -> list[Name]:
    return [("Book", f"s{i}") for i in range(count)]


def shared_lemma(records: Records, cells: int) -> None:
    """A proof of `True` through `cells` distinct `have` cells."""
    true, intro = records.const(TRUE), records.const(TRUE_INTRO)
    body = intro
    for _ in range(cells):
        body = records.have(true, intro, body)
    records.theorem(SHARED, true, body)


def sentences(count: int, cells: int) -> Shape:
    """One heading assembled from `count` sentences, each proved by the shared lemma."""
    heading: Name = ("Book", "main")
    names = book(count)

    def assemble(records: Records) -> None:
        true, body = records.const(TRUE), records.const(TRUE_INTRO)
        for name in names:
            body = records.have(true, records.const(name), body)
        records.theorem(heading, true, body)

    def build(statement: Records, solution: Records) -> list[Row]:
        for name in names:
            statement.axiom(name, statement.const(TRUE))
        assemble(statement)
        shared_lemma(solution, cells)
        for name in names:
            solution.fact(name, SHARED)
        assemble(solution)
        return [{"sentences": [wire_name(n) for n in names], "theorem": wire_name(heading)}]
    return build


def slot_rows(names: list[Name]) -> list[Row]:
    rows: list[Row] = []
    for i, name in enumerate(names):
        rows += [{"theorem": wire_name(name)}, {"auxPrefix": wire_name(("Book", "_aux", i + 1)), "slot": wire_name(name)}]
    return rows


def slots(count: int, cells: int) -> Shape:
    """`count` slots, each witness proved by the shared lemma."""
    names = book(count)

    def build(statement: Records, solution: Records) -> list[Row]:
        for name in names:
            statement.axiom(name, statement.const(TRUE))
        shared_lemma(solution, cells)
        for name in names:
            solution.fact(name, SHARED)
        return slot_rows(names)
    return build


def chain(count: int, depth: int) -> Shape:
    """`count` slots, each witness proved by the last of `depth` library lemmas that cite in turn."""
    names = book(count)
    lemmas: list[Name] = [("ProofLibrary", f"step{i}") for i in range(depth)]

    def build(statement: Records, solution: Records) -> list[Row]:
        for name in names:
            statement.axiom(name, statement.const(TRUE))
        solution.fact(lemmas[0], TRUE_INTRO)
        for previous, lemma in zip(lemmas, lemmas[1:]):
            solution.fact(lemma, previous)
        for name in names:
            solution.fact(name, lemmas[-1])
        return slot_rows(names)
    return build


def copies(count: int, cells: int) -> Shape:
    """`count` library lemmas whose proofs are one shared cell of `cells` cells, beside a slot with a
    helper, so that the privacy rule reads every declaration."""
    witness: Name = ("Book", "thm1")
    helper: Name = ("Book", "_aux", 1, 0)

    def build(statement: Records, solution: Records) -> list[Row]:
        statement.axiom(witness, statement.const(TRUE))
        true, intro = solution.const(TRUE), solution.const(TRUE_INTRO)
        body = intro
        for _ in range(cells):
            body = solution.have(true, intro, body)
        for i in range(count):
            solution.theorem(("ProofLibrary", f"copy{i}"), true, body)
        solution.fact(helper, TRUE_INTRO)
        solution.fact(witness, helper)
        return slot_rows([witness])
    return build


SHAPES: list[tuple[str, Shape]] = [
    ("1000 sentences share one 10000-cell lemma", sentences(1000, 10_000)),
    ("1000 slots share one 10000-cell lemma", slots(1000, 10_000)),
    ("5000 slots share a chain of 5000 library lemmas", chain(5000, 5000)),
]


def judge(kernel: Path, directory: Path, build: Shape) -> list[str | Path]:
    """The kernel arguments for one shape's files, written into `directory`."""
    foundation = kernel.with_name("foundation.ndjson").read_bytes()
    statement, solution = Records(foundation), Records(foundation)
    rows = build(statement, solution)
    headings = directory / "headings.json"
    headings.write_text(json.dumps(rows), encoding="utf-8")
    return ["--export", headings, statement.write(directory / "challenge.ndjson"),
            solution.write(directory / "proof.ndjson")]


def main() -> None:
    kernel = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / ".cache/arta-kernel/bin/arta-kernel"
    for label, build in SHAPES:
        with TemporaryDirectory(dir=ROOT / ".cache") as temp:
            check(kernel, judge(kernel, Path(temp), build), 0, label)
    print("PASS shared library proofs are charged once", flush=True)
    # Known defect, pinned at its current output. Core reads a record's references with a seen set
    # per record, so the privacy rule reads a shared cell once for each record that reaches it, and
    # this valid proof exhausts the comparator's work allowance.
    with TemporaryDirectory(dir=ROOT / ".cache") as temp:
        check(kernel, judge(kernel, Path(temp), copies(2000, 10_000)), 2,
              "2000 library lemmas share one 10000-cell proof beside a helper (known defect)",
              "comparator work allowance exhausted")
    print("PASS the shared-cell privacy pass is pinned at no verdict", flush=True)


if __name__ == "__main__":
    main()

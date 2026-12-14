"""Judge what a solution declares beside the reader's records, through the installed kernel command.

A submitted name with a generated component inside the book is refused, as the reader refuses an
author one. A slot's witness reaches neither its own assembly's heading nor its other sentences,
so a sibling's free proof cannot carry constants past the slot's bound. Only a slot's witness and
its other auxiliaries refer to one of its auxiliaries. A contradiction slot owns its witness of
False as it owns its auxiliaries.
"""

from __future__ import annotations

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from primitives import Json, Row, index, obj, wire
from test_verdict import ROOT, check

Name = tuple[str | int, ...]

TRUE: Name = ("True",)
TRUE_INTRO: Name = ("True", "intro")
FALSE: Name = ("False",)
FALSE_ELIM: Name = ("False", "elim")


def dotted(name: Name) -> str:
    return ".".join(map(str, name))


def wire_name(name: Name) -> Json:
    return list(name)


class Records:
    """The foundation export followed by the rows that `axiom` and `theorem` append."""

    def __init__(self, foundation: bytes) -> None:
        self.lines = foundation.splitlines(keepends=True)
        self.ids: dict[Name, int] = {(): 0}
        names: dict[int, Name] = {0: ()}
        self.next_expr = 0
        for line in self.lines:
            row = obj(json.loads(line))
            if "in" in row:
                key, field = ("str", "str") if "str" in row else ("num", "i")
                part = obj(row[key])
                component = part[field]
                assert isinstance(component, (str, int))
                name = (*names[index(part["pre"])], component)
                names[index(row["in"])] = name
                self.ids[name] = index(row["in"])
            elif "ie" in row:
                self.next_expr = max(self.next_expr, index(row["ie"]) + 1)
        self.next_name = max(self.ids.values()) + 1

    def name(self, name: Name) -> int:
        if name not in self.ids:
            parent, last = self.name(name[:-1]), name[-1]
            component: Row = {"str": {"pre": parent, "str": last}} if isinstance(last, str) else \
                {"num": {"pre": parent, "i": last}}
            self.ids[name] = self.next_name
            self.lines.append(wire({"in": self.next_name, **component}))
            self.next_name += 1
        return self.ids[name]

    def _expr(self, body: Row) -> int:
        self.lines.append(wire({"ie": self.next_expr, **body}))
        self.next_expr += 1
        return self.next_expr - 1

    def const(self, name: Name, levels: tuple[int, ...] = ()) -> int:
        return self._expr({"const": {"name": self.name(name), "us": list(levels)}})

    def bvar(self, index: int) -> int:
        return self._expr({"bvar": index})

    def pi(self, domain: int, body: int) -> int:
        """`domain → body`, with an anonymous binder."""
        return self._expr({"forallE": {"name": 0, "type": domain, "body": body, "binderInfo": "default"}})

    def lam(self, domain: int, body: int) -> int:
        """`fun _ : domain => body`, with an anonymous binder."""
        return self._expr({"lam": {"name": 0, "type": domain, "body": body, "binderInfo": "default"}})

    def app(self, function: int, *arguments: int) -> int:
        for argument in arguments:
            function = self._expr({"app": {"fn": function, "arg": argument}})
        return function

    def have(self, statement: int, value: int, body: int) -> int:
        """`have : statement := value; body`, with an anonymous binder."""
        return self._expr({"letE": {"name": 0, "nondep": True, "type": statement, "value": value, "body": body}})

    def axiom(self, name: Name, statement: int) -> None:
        self.lines.append(wire({"axiom": {"name": self.name(name), "levelParams": [], "type": statement,
                                          "isUnsafe": False}}))

    def theorem(self, name: Name, statement: int, value: int) -> None:
        at = self.name(name)
        self.lines.append(wire({"thm": {"name": at, "levelParams": [], "type": statement, "value": value,
                                        "all": [at]}}))

    def fact(self, name: Name, proof: Name) -> None:
        """A theorem of `True` whose proof is the constant `proof`."""
        self.theorem(name, self.const(TRUE), self.const(proof))

    def write(self, path: Path) -> Path:
        path.write_bytes(b"".join(self.lines))
        return path


def main() -> None:
    kernel = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / ".cache/arta-kernel/bin/arta-kernel"
    host = kernel.with_name("foundation.ndjson")
    foundation = host.read_bytes()
    host_digest: Row = {"hostSha256": (ROOT / "engine/kernel/foundation.sha256").read_text().strip()}
    with TemporaryDirectory(dir=ROOT / ".cache") as temp:
        directory = Path(temp)
        headings = directory / "headings.json"

        def write_headings(rows: list[Row]) -> None:
            headings.write_text(json.dumps(rows), encoding="utf-8")

        # The book's root chapter keeps its generated names as the heading's own chapter does.
        section_theorem: Name = ("Book", "Section", "thm")
        write_headings([{"theorem": wire_name(section_theorem)}])
        statement = Records(foundation)
        statement.axiom(section_theorem, statement.const(TRUE))
        challenge = statement.write(directory / "section-challenge.ndjson")
        cited: list[tuple[Name, int, str]] = [
            (("Book", "_aux", 99, 0), 1, "an unallocated helper name in the book's root chapter"),
            (("Book", "_closer_1"), 1, "a closer name in the book's root chapter"),
            (("Book", "_domain_1"), 1, "a domain name in the book's root chapter"),
            (("Book", "_artaSentence", 1), 1, "a sentence name in the book's root chapter"),
            (("Book", "Section", "_aux", 99, 0), 1, "an unallocated helper name in the heading's chapter"),
            (("Book", "Section", "lemma", "_proof_1"), 1, "a generated auxiliary of a lemma in the book"),
            (("ProofLibrary", "lemma", "_proof_1"), 0, "a generated auxiliary of a lemma outside the book"),
        ]
        for name, status, label in cited:
            solution = Records(foundation)
            solution.fact(name, TRUE_INTRO)
            solution.fact(section_theorem, name)
            check(kernel, ["--export", headings, challenge, solution.write(directory / "cited.ndjson")], status,
                  label, f"reserved solution name {dotted(name)}" if status else "")
        print("PASS generated names are refused throughout the book and admitted outside it", flush=True)

        # A closer reaches no other part of its own assembly, even through a library lemma.
        heading: Name = ("Book", "thm1")
        premise: Name = (*heading, "_premise_1")
        closer: Name = (*heading, "_closer_1")
        forbidden: Name = ("Book", "forbiddenThm")
        wrapper: Name = ("ProofLibrary", "wrap")

        def assembly_headings(bound: list[Name]) -> None:
            write_headings([host_digest, {"theorem": wire_name(forbidden)},
                            {"sentences": [wire_name(premise), wire_name(closer)], "theorem": wire_name(heading)},
                            {"auxPrefix": ["Book", "_aux", 1], "constants": [wire_name(n) for n in bound],
                             "slot": wire_name(closer)}])

        def assemble(records: Records) -> None:
            true = records.const(TRUE)
            records.theorem(heading, records.app(records.const(("And",)), true, true),
                            records.app(records.const(("And", "intro")), true, true,
                                        records.const(premise), records.const(closer)))

        statement = Records(foundation)
        statement.fact(forbidden, TRUE_INTRO)
        statement.axiom(premise, statement.const(TRUE))
        statement.axiom(closer, statement.const(TRUE))
        assemble(statement)
        challenge = statement.write(directory / "assembly-challenge.ndjson")

        def assembly_solution(proofs: list[tuple[Name, Name]]) -> Path:
            solution = Records(foundation)
            solution.fact(forbidden, TRUE_INTRO)
            for name, proof in proofs:
                solution.fact(name, proof)
            assemble(solution)
            return solution.write(directory / "assembly-solution.ndjson")

        inputs: list[str | Path] = ["--host", host, headings, challenge]
        own_assembly = f"{dotted(closer)} uses {dotted(premise)} of its own assembly"
        assembly_headings([TRUE, TRUE_INTRO, premise])
        check(kernel, ["--helper", *inputs, assembly_solution([(premise, TRUE_INTRO), (closer, TRUE_INTRO)])], 0,
              "a closer proved within its bound")
        check(kernel, ["--helper", *inputs, assembly_solution([(premise, TRUE_INTRO), (closer, forbidden)])], 1,
              "a closer cites a constant outside its bound", f"uses a constant outside its bound: {dotted(forbidden)}")
        check(kernel, ["--helper", *inputs, assembly_solution([(premise, forbidden), (closer, premise)])], 1,
              "a closer cites its sibling sentence, which the bound lists", own_assembly)
        assembly_headings([TRUE, TRUE_INTRO, wrapper, premise])
        check(kernel, ["--export", *inputs,
                       assembly_solution([(premise, forbidden), (wrapper, premise), (closer, wrapper)])], 1,
              "a closer reaches its sibling sentence through a library lemma", own_assembly)
        print("PASS a slot reaches no other part of its own assembly", flush=True)

        # Only a slot's witness and its other auxiliaries refer to one of its auxiliaries.
        witness: Name = ("Book", "thm1")
        helper: Name = ("Book", "_aux", 1, 0)
        unused: Name = ("Book", "_aux", 1, 1)
        write_headings([{"theorem": wire_name(witness)}, {"auxPrefix": ["Book", "_aux", 1], "slot": wire_name(witness)}])
        statement = Records(foundation)
        statement.axiom(witness, statement.const(TRUE))
        challenge = statement.write(directory / "slot-challenge.ndjson")

        def slot_solution(proofs: list[tuple[Name, Name]]) -> Path:
            solution = Records(foundation)
            for name, proof in proofs:
                solution.fact(name, proof)
            return solution.write(directory / "slot-solution.ndjson")

        check(kernel, ["--export", headings, challenge, slot_solution([(helper, TRUE_INTRO), (witness, helper)])], 0,
              "a witness uses its own helper")
        check(kernel, ["--export", headings, challenge,
                       slot_solution([(helper, TRUE_INTRO), (witness, helper), (("MyLib", "leak"), helper)])], 1,
              "a library lemma re-exports the slot's helper",
              f"MyLib.leak uses {dotted(witness)}'s auxiliary {dotted(helper)}")
        check(kernel, ["--export", headings, challenge,
                       slot_solution([(helper, TRUE_INTRO), (unused, TRUE_INTRO), (witness, helper)])], 1,
              "an unused helper under the slot's prefix", f"unused helper auxiliary {dotted(unused)} of {dotted(witness)}")
        print("PASS a slot's helpers are private to it", flush=True)

        # A contradiction slot owns its witness of False, as it owns its helpers.
        contradiction: Name = ("Book", "thm1", "_closer_1")
        refutation: Name = (*contradiction, "_false")
        aux: Name = ("Book", "_aux", 1, 0)

        def contradiction_headings(bound: list[Name] | None) -> None:
            slot: Row = {"auxPrefix": ["Book", "_aux", 1], "slot": wire_name(contradiction)}
            if bound is not None:
                slot["constants"] = [wire_name(n) for n in bound]
            write_headings([host_digest, {"theorem": wire_name(forbidden)}, {"theorem": wire_name(contradiction)}, slot])

        statement = Records(foundation)
        statement.fact(forbidden, TRUE_INTRO)
        statement.axiom(contradiction, statement.pi(statement.const(FALSE), statement.const(TRUE)))
        challenge = statement.write(directory / "contradiction-challenge.ndjson")

        def contradiction_solution(cited: Name, called: bool = True) -> Path:
            """The closer's records: a refutation that cites `cited`, and the slot's witness, which calls
            the refutation if `called`. The slot's helper is present when it is the cited constant."""
            solution = Records(foundation)
            solution.fact(forbidden, TRUE_INTRO)
            if cited == aux:
                solution.fact(aux, TRUE_INTRO)
            false, true = solution.const(FALSE), solution.const(TRUE)
            solution.theorem(refutation, solution.pi(false, false),
                             solution.lam(false, solution.have(true, solution.const(cited), solution.bvar(1))))
            if called:
                proof = solution.app(solution.const(FALSE_ELIM, (0,)), true,
                                     solution.app(solution.const(refutation), solution.bvar(0)))
            else:
                proof = solution.const(TRUE_INTRO)
            solution.theorem(contradiction, solution.pi(false, true), solution.lam(false, proof))
            return solution.write(directory / "contradiction-solution.ndjson")

        helper_inputs: list[str | Path] = ["--helper", "--host", host, headings, challenge]
        contradiction_headings(None)
        check(kernel, [*helper_inputs, contradiction_solution(aux)], 0,
              "a contradiction's witness of False uses the slot's helper")
        cited_solution = contradiction_solution(aux)
        check(kernel, [*helper_inputs, cited_solution, cited_solution], 0,
              "the same records with their inventory")
        check(kernel, [*helper_inputs, contradiction_solution(TRUE_INTRO, called=False)], 1,
              "a witness of False that the slot's witness never calls",
              f"unused helper auxiliary {dotted(refutation)} of {dotted(contradiction)}")
        contradiction_headings([FALSE, FALSE_ELIM, TRUE, TRUE_INTRO])
        check(kernel, [*helper_inputs, contradiction_solution(TRUE_INTRO)], 0,
              "a witness of False within its slot's bound")
        check(kernel, [*helper_inputs, contradiction_solution(forbidden)], 1,
              "a witness of False cites a constant outside its slot's bound",
              f"uses a constant outside its bound: {dotted(forbidden)}")
        print("PASS a contradiction slot owns its witness of False", flush=True)


if __name__ == "__main__":
    main()

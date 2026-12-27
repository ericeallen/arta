"""Tests of a site's pages: `render()`, what a page says of its check, links, security, and what a failure leaves."""
from __future__ import annotations

from collections.abc import Sequence
import dataclasses
import json
import os
from pathlib import Path, PurePosixPath
import re
import sys
import tempfile
import unittest
from typing import TYPE_CHECKING, Final, Literal, cast
from unittest.mock import patch

CHECKER_ROOT = Path(__file__).resolve().parents[1]
REPO_ROOT = CHECKER_ROOT.parent
SCRIPTS_DIR = CHECKER_ROOT / "scripts"
if str(CHECKER_ROOT) not in sys.path:
    sys.path.insert(0, str(CHECKER_ROOT))
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))
if TYPE_CHECKING:
    from render.document import Document
from ArtaCore.Input.check_corpus import git_environment
from ArtaCore.processes import run
from render.markup import HtmlMarkup  # noqa: E402
from render.provenance import (  # noqa: E402
    ArtaLeanCheckedClaim, Assumed, BookPage, CheckClaim, Conjecture, Contents, DraftClaim, EngineCheckedClaim, Head,
    Line, Link, Quoted, Supposed, TextOnlyClaim, TrustedChunks, VerbatimCheckJson, book_head, head_of, row_of,
)


FIXTURES = SCRIPTS_DIR / "render_document_fixtures"


def _document(name: str) -> "Document":
    """The checker's document for fixture `name`."""
    from render.document import parse_document
    return parse_document((FIXTURES / f"{name}.json").read_bytes())


def _sample_verbatim_check(target: str = "/Users/alice/mybook/Ch1.lean", status: str = "accepted") -> str:
    return json.dumps(
        {
            "mode": "F",
            "qualifications": [],
            "reasons": [],
            "schemaVersion": 1,
            "scope": "book",
            "stages": {"frontend": "passed", "scope": "passed", "validation": "passed"},
            "status": status,
            "summary": "2 results checked",
            "target": target,
            "track": "arta-lean",
            "trust": "cooperative",
        },
        sort_keys=True,
        separators=(",", ":"),
    )


CHUNK_WARNING: Final = "Arta did not check whether these chunks reused external proofs. Inspect them."
TEXT_ONLY: Final = TextOnlyClaim("arta-lean", "0.4.3", "the 2026 edition")


def checked_claim(assumes: Sequence[tuple[str, str, str]] = (), supposes: Sequence[tuple[str, str]] = (), *,
                  chunks: Sequence[str] = (), status: str = "accepted",
                  project_opt_outs: Sequence[str] = ()) -> ArtaLeanCheckedClaim:
    """Arta Lean's claim for a file whose declarations ASSUME a source's item, and SUPPOSE a conjecture, and whose check
    took CHUNKS on trust."""
    return ArtaLeanCheckedClaim(
        producer="arta-lean", checker_version="0.4.3", edition="the 2026 edition", lean_version="4.36.0", commit=None,
        mode_label="author file", scope="book", imports_scope="installed-imports", prose_strict=False,
        junk_mode="fail", assumes=tuple(Assumed(*row) for row in assumes),
        supposes=tuple(Supposed(*row) for row in supposes), project_opt_outs=tuple(project_opt_outs),
        trusted_chunks=TrustedChunks(tuple(chunks), CHUNK_WARNING) if chunks else None,
        check=VerbatimCheckJson.from_raw_json(_sample_verbatim_check(status=status)))


ENGINE_CLAIM: Final = EngineCheckedClaim(
    producer="arta-engine", engine_version="0.5.0", edition="engine-1", scope_kind="selected-statement",
    selected_target="Groups.ord_dvd", book_kind="book", proof_kind="written", statement_sha256="a" * 64,
    proof_sha256="b" * 64, verdict="accepted", requested_tier="full", achieved_tier="full",
    qualification="unconditional", assumptions=(), statement_html_sha256=None, statement_plain_sha256=None)
ENGINE_PAGE: Final = dataclasses.replace(ENGINE_CLAIM, scope_kind="whole-page", selected_target=None)


def contents(proofs: int = 0, *quoted: Quoted, conjectures: Sequence[Conjecture] = (), definitions: int = 0,
             code: bool = False, opt_outs: Sequence[Link] = (), hidden: Sequence[str] = ()) -> Contents:
    return Contents(proofs, quoted, tuple(conjectures), definitions, code, tuple(opt_outs), frozenset(hidden))


def quoted(label: str, source: str = "BookX", item: str | None = None, kind: str = "theorem") -> Quoted:
    return Quoted(label, kind, source, item or f"Theorem {label}", f"#r{label}")


def said(line: Line) -> str:
    """LINE as a text, each link as `[words](its target)`."""
    return "".join(piece if isinstance(piece, str) else f"[{piece.text}]({piece.href})" for piece in line)


def page_head(claim: CheckClaim, shown: Contents) -> Head:
    return head_of(claim, shown, source_label="Ch1.lean", source_sha256="bfd0172f183e" + "0" * 52)


class HeadTests(unittest.TestCase):
    """What a page says of its own check, whole, since each sentence is a claim to a reader: under what the page
    says stands the check's record, and a page never seems to prove what it cites."""

    maxDiff = None

    PROVED: Final = "Arta checked every step of the proof on this page."
    GUESS: Final = Conjecture("4.1", "Zeta.Guess", "#guess")
    AXLER: Final = ("Ch3.rests", "Axler2024", "Theorem 4.8")
    # What each explanation is made of.
    STEPS: Final = ("Arta, a program that reads proofs written in words, went through every step. Each step follows from "
                    "what the statement supposes, the definitions, the steps before it, and other results. Lean, the proof "
                    "checker on which Arta is built, has checked a proof of each step and of each of those results")
    READ: Final = "Arta, a program that reads mathematics written in words, read this page and accepted it."
    CODE: Final = "Lean, the proof checker on which Arta is built, checked its Lean code."
    JUDGE: Final = ("No program can tell whether a definition or a theorem says what it should: that is for you to judge. "
                    "The author’s comments were not checked.")
    ELSEWHERE: Final = "What this page uses from other files was checked by Lean with those files, and not again here."
    CONJECTURE: Final = "Whether a conjecture is true. A result that rests on one supposes it in its statement."
    LAKEFILE: Final = ("arta.names = \"off\"", "arta.prose.strict = false")

    def test_line_says_what_is_proved_and_what_is_not(self) -> None:
        axler, guess = self.AXLER, self.GUESS
        rows: list[tuple[str, CheckClaim, Contents, str, str]] = [
            ("five proofs", checked_claim(), contents(5), "checked",
             "Arta checked every step of the five proofs on this page."),
            ("thirteen proofs", checked_claim(), contents(13, definitions=2, code=True), "checked",
             "Arta checked every step of the 13 proofs on this page. Lean checked its Lean code."),
            ("one proved, one quoted, and Lean code", checked_claim(), contents(1, quoted("2.1"), code=True), "checked",
             f"{self.PROVED} Lean checked its Lean code. One result is quoted without proof: [2.1](#r2.1)."),
            ("one quoted, one proved", checked_claim([("Ch2.recalled", "BookX", "Theorem 2.1")]),
             contents(1, quoted("2.1")), "checked",
             f"{self.PROVED} One result is quoted without proof: [2.1](#r2.1)."),
            ("six quoted", checked_claim(), contents(5, *map(quoted, ("2.4", "2.6", "2.8", "2.9", "2.10", "2.11"))),
             "checked", "Arta checked every step of the five proofs on this page. Six results are quoted "
             "without proof: [2.4](#r2.4), [2.6](#r2.6), [2.8](#r2.8), [2.9](#r2.9), [2.10](#r2.10) and [2.11](#r2.11)."),
            ("only quoted", checked_claim(), contents(0, quoted("1"), quoted("2", "BookY"), definitions=1), "partly",
             "Nothing is proved on this page. Its two theorems are quoted from BookX and BookY."),
            ("one theorem, quoted", checked_claim(), contents(0, quoted("1")), "partly",
             "Nothing is proved on this page. Its one theorem is quoted from BookX."),
            ("two corollaries, quoted", checked_claim(),
             contents(0, quoted("1", kind="corollary"), quoted("2", kind="corollary")), "partly",
             "Nothing is proved on this page. Its two corollaries are quoted from BookX."),
            ("a theorem and a lemma, quoted", checked_claim(), contents(0, quoted("1"), quoted("2", kind="lemma")),
             "partly", "Nothing is proved on this page. Its two results are quoted from BookX."),
            ("only quoted, with Lean code", checked_claim(), contents(0, quoted("1"), code=True), "partly",
             "Lean checked its Lean code. One result is quoted without proof: [1](#r1)."),
            # The Lean code may have a theorem of its own, so "its two theorems" would be a count of too few.
            ("two quoted, with a definition and Lean code", checked_claim(),
             contents(0, quoted("1"), quoted("2"), definitions=1, code=True), "partly",
             "Arta checked its definition, and Lean checked its Lean code. Two results are quoted without proof: [1](#r1) "
             "and [2](#r2)."),
            ("a definition", checked_claim(), contents(definitions=1), "checked",
             "Nothing is proved on this page. Arta checked its definition."),
            ("definitions", checked_claim(), contents(definitions=2), "checked",
             "Nothing is proved on this page. Arta checked its definitions."),
            # The proof after `:= by` may be in Arta's words, and the checker's document gives it as code. So the page does
            # not say that it has no proof in words.
            ("Lean code", checked_claim(), contents(code=True), "checked", "Lean checked its Lean code."),
            ("a definition and Lean code", checked_claim(), contents(definitions=1, code=True), "checked",
             "Arta checked its definition, and Lean checked its Lean code."),
            ("comments alone", checked_claim(), contents(), "partly", "Nothing is proved on this page."),
            ("a conjecture", checked_claim(), contents(definitions=1, conjectures=[guess]), "partly",
             "Nothing is proved on this page. Arta checked its definition. One conjecture is stated without "
             "proof: [4.1](#guess)."),
            ("a conjecture, supposed", checked_claim(supposes=[("Zeta.then", "Zeta.Guess")]),
             contents(1, conjectures=[guess]), "checked",
             f"{self.PROVED} One conjecture is stated without proof: [4.1](#guess). One statement supposes a "
             "conjecture: [4.1](#guess)."),
            ("a conjecture of another file, supposed",
             checked_claim(supposes=[("A.x", "Zeta.RH"), ("A.y", "Zeta.RH")]), contents(2), "checked",
             "Arta checked every step of the two proofs on this page. Two statements suppose a "
             "conjecture: RH."),
            ("two conjectures, supposed", checked_claim(supposes=[("A.x", "Zeta.RH"), ("A.x", "Zeta.GRH")]),
             contents(1), "checked", f"{self.PROVED} One statement supposes conjectures: RH and GRH."),
            ("a proof that rests on another file's quoted theorem",
             checked_claim([axler, ("Ch3.also", *axler[1:])]), contents(1), "checked",
             f"{self.PROVED} One result that this page does not state is taken as given, without proof: "
             "Axler2024, Theorem 4.8."),
            ("two of them", checked_claim([axler, ("Ch3.rests", "BookX", "Lemma 1")]), contents(1), "checked",
             f"{self.PROVED} Two results that this page does not state are taken as given, without proof: "
             "Axler2024, Theorem 4.8; BookX, Lemma 1."),
            ("what --only leaves out", checked_claim([axler, ("Ch3.other", "BookX", "Lemma 1")],
                                                     [("Ch3.other", "Zeta.RH")]),
             contents(1, hidden=["Ch3.other"]), "checked",
             f"{self.PROVED} One result that this page does not state is taken as given, without proof: "
             "Axler2024, Theorem 4.8."),
            ("changed settings", checked_claim(), contents(1, opt_outs=[Link("line 12", "#L12"), Link("line 40", "#L40")]),
             "partly", f"{self.PROVED} The author changed the check’s settings at [line 12](#L12) and [line 40](#L40)."),
            ("settings that the project changes", checked_claim(project_opt_outs=self.LAKEFILE), contents(1), "partly",
             f"{self.PROVED} The project changes the check’s settings for every file: arta.names = \"off\"; "
             "arta.prose.strict = false."),
            ("settings that both change", checked_claim(project_opt_outs=self.LAKEFILE[1:]),
             contents(1, opt_outs=[Link("line 12", "#L12")]), "partly",
             f"{self.PROVED} The author changed the check’s settings at [line 12](#L12). The project changes the check’s "
             "settings for every file: arta.prose.strict = false."),
            ("all of it", checked_claim([axler], [("Ch3.rests", "Zeta.RH")]),
             contents(1, quoted("2.1"), conjectures=[guess], definitions=1, opt_outs=[Link("line 12", "#L12")]), "partly",
             f"{self.PROVED} One result is quoted without proof: [2.1](#r2.1). One conjecture is stated without proof: "
             "[4.1](#guess). One result that this page does not state is taken as given, without proof: Axler2024, "
             "Theorem 4.8. One statement supposes a conjecture: RH. The author changed the check’s settings at "
             "[line 12](#L12)."),
            ("a draft", DraftClaim("arta-lean", None, None, "unchecked-flag"),
             contents(5, quoted("2.1"), opt_outs=[Link("line 12", "#L12")]), "draft",
             "A draft. Nothing on this page has been checked."),
            ("the engine, a page", ENGINE_PAGE, contents(5), "checked",
             "Arta’s engine gave this page the verdict “accepted”."),
            ("the engine, a page that quotes and has changed settings", ENGINE_PAGE,
             contents(5, quoted("2.1"), conjectures=[guess], opt_outs=[Link("line 12", "#L12")]), "partly",
             "Arta’s engine gave this page the verdict “accepted”. One result is quoted without proof: [2.1](#r2.1). One "
             "conjecture is stated without proof: [4.1](#guess). The author changed the check’s settings at "
             "[line 12](#L12)."),
            ("the engine, a page that only quotes",
             dataclasses.replace(ENGINE_PAGE, verdict="accepted (statement book)", qualification="statementBook"),
             contents(0, quoted("1")), "partly", "Arta’s engine gave this page the verdict “accepted (statement book)”. Its "
             "one theorem is quoted from BookX."),
            ("the engine, a check that is not finished",
             dataclasses.replace(ENGINE_PAGE, verdict="accepted (modular), pending replay", qualification="modular"),
             contents(5), "partly", "Arta’s engine gave this page the verdict “accepted (modular), pending replay”."),
            ("the engine, a page that rests on others",
             dataclasses.replace(ENGINE_PAGE, assumptions=("Zorn",)), contents(5), "partly",
             "Arta’s engine gave this page the verdict “accepted”. It takes as given, without proof: Zorn."),
            ("the engine, a statement", dataclasses.replace(ENGINE_CLAIM, assumptions=("Finding: Theorem 1", "Zorn")),
             contents(5, quoted("2.1")), "partly",
             "Arta’s engine gave the statement Groups.ord_dvd on this page the verdict “accepted”. That says nothing of "
             "the rest of the page. It takes as given, without proof: Finding: Theorem 1; Zorn."),
            ("a chunk on trust", checked_claim([axler], chunks=["MyBook.Notation"]), contents(1, quoted("2.1")), "partly",
             f"{self.PROVED} One result is quoted without proof: [2.1](#r2.1). One result that this page does not state is "
             "taken as given, without proof: Axler2024, Theorem 4.8. The check took on trust one file that this page may "
             "use: MyBook.Notation."),
            ("two chunks on trust", checked_claim(chunks=["MyBook.Notation", "MyBook.Sums"]), contents(1), "partly",
             f"{self.PROVED} The check took on trust two files that this page may use: MyBook.Notation and MyBook.Sums."),
            ("text only", TEXT_ONLY, contents(opt_outs=[Link("line 12", "#L12")]), "partly",
             "This chapter is text only. Arta checked nothing in it."),
        ]
        for name, claim, shown, tone, line in rows:
            with self.subTest(name):
                head = page_head(claim, shown)
                self.assertEqual((head.tone, said(head.line)), (tone, line))

    def test_meaning_says_what_lean_did_and_what_no_program_can(self) -> None:
        assumed = f"{self.STEPS}, except of those that the line above names."
        relies = "Whether what is quoted or taken as given is true: for that, this page relies on "
        nothing, nothing_else = (f"{word} is assumed without proof, beyond the usual axioms of mathematics."
                                 for word in ("Nothing", "Nothing else"))
        rows: list[tuple[str, CheckClaim, Contents, str, str, str]] = [
            ("proofs", checked_claim(), contents(5),
             f"{self.STEPS}.", self.JUDGE, nothing),
            ("one quoted, one proved", checked_claim(), contents(1, quoted("2.1")), assumed,
             f"{relies}BookX. {self.JUDGE}", nothing_else),
            ("only quoted", checked_claim(), contents(0, quoted("1"), quoted("2", "BookY"), definitions=1),
             f"{self.READ[:-1]}, and took what is quoted as given.", f"{relies}BookX and BookY. {self.JUDGE}",
             nothing_else),
            ("definitions", checked_claim(), contents(definitions=2), self.READ, self.JUDGE, nothing),
            ("Lean code", checked_claim(), contents(code=True),
             "Lean, a program that mathematicians use to check proofs, read this page and accepted it.", self.JUDGE, nothing),
            ("a definition and Lean code", checked_claim(), contents(definitions=1, code=True), f"{self.READ} {self.CODE}",
             self.JUDGE, nothing),
            ("a conjecture and Lean code", checked_claim(), contents(conjectures=[self.GUESS], code=True),
             f"{self.READ} {self.CODE}", f"{self.CONJECTURE} {self.JUDGE}", nothing),
            ("only quoted, with Lean code", checked_claim(), contents(0, quoted("1"), code=True),
             f"{self.READ[:-1]}, and took what is quoted as given. {self.CODE}", f"{relies}BookX. {self.JUDGE}", nothing_else),
            ("a proof that rests on another file's quoted theorem", checked_claim([self.AXLER]),
             contents(1, quoted("2.1")), assumed, f"{relies}BookX and Axler2024. {self.JUDGE}", nothing_else),
            ("a conjecture", checked_claim(), contents(definitions=1, conjectures=[self.GUESS]), self.READ,
             f"{self.CONJECTURE} {self.JUDGE}", nothing),
            ("a conjecture of another file, supposed", checked_claim(supposes=[("A.x", "Zeta.RH")]), contents(1),
             f"{self.STEPS}.", f"{self.CONJECTURE} {self.JUDGE}",
             nothing_else),
            ("a chunk on trust", checked_claim(chunks=["MyBook.Notation"]), contents(1),
             f"{self.STEPS}.",
             "Whether what was taken on trust brings in proofs that this book should not use, or changes which steps the "
             f"check accepts. The check says of it: “{CHUNK_WARNING}” {self.JUDGE}", nothing_else),
        ]
        for name, claim, shown, checked, unchecked, elsewhere in rows:
            with self.subTest(name):
                self.assertEqual([(heading, said(line)) for heading, line in page_head(claim, shown).explained], [
                    ("What was checked.", checked), ("What was not.", unchecked),
                    ("What is taken from elsewhere.", f"{self.ELSEWHERE} {elsewhere}")])
        for reason, checked in (
                ("unchecked-flag", "Nothing. The page was made with the check switched off, to show how the text looks."),
                ("text-preview", "Nothing. The page was made from the text alone, and Arta did not check it.")):
            with self.subTest(reason):
                draft = DraftClaim("arta-lean", None, None, cast(Literal["unchecked-flag", "text-preview"], reason))
                self.assertEqual(page_head(draft, contents(5, quoted("2.1"))).explained, (("What was checked.", (checked,)),))
        self.assertEqual(page_head(ENGINE_CLAIM, contents(5)).explained, ())
        self.assertEqual(page_head(TEXT_ONLY, contents()).explained, ())

    def test_a_page_counts_as_read_only_if_its_whole_text_was(self) -> None:
        """Then a line stands beside the text. The engine's claim may be of one statement alone."""
        for claim, read in ((checked_claim(), True), (checked_claim([self.AXLER], chunks=["MyBook.Notation"]), True),
                            (ENGINE_PAGE, True), (ENGINE_CLAIM, False),
                            (DraftClaim("arta-lean", None, None, "unchecked-flag"), False), (TEXT_ONLY, False)):
            with self.subTest(claim):
                head = page_head(claim, contents() if isinstance(claim, TextOnlyClaim) else contents(1))
                self.assertEqual(head.read, read)
                self.assertEqual(f'class="check {head.tone} read"' in HtmlMarkup().page_head(head), read)

    def test_record_names_the_check_and_leaves_out_what_the_claim_does_not_state(self) -> None:
        file = "Ch1.lean, SHA-256 bfd0172f183e"
        check = "Lean 4.36.0 · author file · book · checked against installed imports · --junk=fail"
        found = "“2 results checked”"
        versionless = dataclasses.replace(checked_claim(), checker_version=None, edition=None)
        rows: list[tuple[CheckClaim, str]] = [
            (checked_claim(), f"Record: Arta Lean 0.4.3 · the 2026 edition · {check} · {file} · {found}"),
            (dataclasses.replace(checked_claim(), commit="232b864", prose_strict=True, junk_mode="report"),
             "Record: Arta Lean 0.4.3 · the 2026 edition · Lean 4.36.0 · 232b864 · author file · book · checked against "
             f"installed imports · --junk=report · --prose-strict · {file} · {found}"),
            (versionless, f"Record: Arta Lean · {check} · {file} · {found}"),
            (DraftClaim("arta-lean", None, None, "unchecked-flag"), f"Record: Arta Lean · {file}"),
            (DraftClaim("arta-engine", "0.5.0", "engine-1", "text-preview"),
             f"Record: Arta Engine 0.5.0 · engine-1 · {file}"),
            (TEXT_ONLY, f"Record: Arta Lean 0.4.3 · the 2026 edition · {file}"),
            (ENGINE_CLAIM, "Record: Arta Engine 0.5.0 · engine-1 · book · proof: written · verdict: accepted · tier: full "
             f"(requested full) · qualification: unconditional · {file} · statement aaaaaaaaaaaa · proof bbbbbbbbbbbb"),
        ]
        for claim, record in rows:
            with self.subTest(record):
                shown = contents() if isinstance(claim, TextOnlyClaim) else contents(1)
                self.assertEqual(page_head(claim, shown).record, record)

    def test_book_says_what_its_pages_say_together(self) -> None:
        def page(title: str, claim: CheckClaim, shown: Contents) -> BookPage:
            return BookPage(title, f"{title}.html", claim, shown)
        cited = [("Ch2.rests", "BookX", "Theorem 2.1"), self.AXLER]
        draft = DraftClaim("arta-lean", "0.4.3", "the 2026 edition", "unchecked-flag")
        listed = "[Cited Premises](#cited-premises), below, lists"
        named = "with the result that this book names as its proof, where it names one."
        rows: list[tuple[str, list[BookPage], str, str]] = [
            ("proved", [page("Ch1", checked_claim(), contents(5)), page("Ch2", checked_claim(), contents(1000))], "checked",
             "Arta checked every step of the 1,005 proofs in this book."),
            # The same result quoted on two pages is one; what one page quotes, another may rest on.
            ("quoted", [page("Ch1", checked_claim(), contents(1, quoted("2.1"))),
                        page("Ch2", checked_claim(cited), contents(1, quoted("2.1")))], "checked",
             f"Arta checked every step of the two proofs in this book. One result is quoted without proof, on two "
             f"pages. {listed} it, {named} One result that no page of this book states is taken as given, without proof: "
             "Axler2024, Theorem 4.8."),
            ("only quoted", [page("Ch1", checked_claim(), contents(0, quoted("1"))),
                             page("Ch2", checked_claim(), contents(0, quoted("2")))], "partly",
             "Nothing is proved in this book. Two results are quoted without proof, on two pages. "
             f"{listed} them, {named}"),
            ("definitions", [page("Ch1", checked_claim(), contents(definitions=1)),
                             page("Ch2", checked_claim(), contents(definitions=1, code=True))], "checked",
             "Arta checked its definitions, and Lean checked its Lean code."),
            ("only quoted, with Lean code on another page",
             [page("Ch1", checked_claim(), contents(0, quoted("1"))), page("Ch2", checked_claim(), contents(code=True))],
             "partly", f"Lean checked its Lean code. One result is quoted without proof, on one page. {listed} it, {named}"),
            ("proofs, and Lean code on another page",
             [page("Ch1", checked_claim(), contents(5)), page("Ch2", checked_claim(), contents(code=True))], "checked",
             "Arta checked every step of the five proofs in this book. Lean checked its Lean code."),
            ("a conjecture, supposed on another page",
             [page("Ch1", checked_claim(), contents(definitions=1, conjectures=[self.GUESS])),
              page("Ch2", checked_claim(supposes=[("Ch2.then", "Zeta.Guess")]), contents(1))], "checked",
             "Arta checked every step of the proof in this book. One conjecture is stated without proof, on "
             "one page. One statement supposes a conjecture: [4.1](Ch1.html#guess)."),
            ("changed settings", [page("Ch1", checked_claim(), contents(1, opt_outs=[Link("line 12", "#L12")])),
                                  page("Ch2", checked_claim(), contents(1)),
                                  page("Ch3", checked_claim(), contents(1, opt_outs=[Link("line 9", "#L9")]))], "partly",
             "Arta checked every step of the three proofs in this book. The author changed the check’s settings "
             "on two pages: [Ch1](Ch1.html) and [Ch3](Ch3.html)."),
            ("settings that the project changes",
             [page(name, checked_claim(project_opt_outs=self.LAKEFILE), contents(1)) for name in ("Ch1", "Ch2")], "partly",
             "Arta checked every step of the two proofs in this book. The project changes the check’s settings "
             "for every file: arta.names = \"off\"; arta.prose.strict = false."),
            ("a draft page", [page("Ch1", checked_claim(), contents(5)), page("Ch2", draft, contents(5))], "draft",
             "A draft. One of the two pages of this book has not been checked."),
            ("two draft pages", [*(page(f"Ch{n}", checked_claim(), contents(5)) for n in range(10)),
                                 page("Ch10", draft, contents(5)), page("Ch11", draft, contents(5))], "draft",
             "A draft. Two of the twelve pages of this book have not been checked."),
            ("drafts alone", [page("Ch1", draft, contents(5)), page("Ch2", draft, contents(5))], "draft",
             "A draft. No page of this book has been checked."),
            ("a page of the engine's", [page("Ch1", checked_claim(), contents(5)), page("Ch2", ENGINE_CLAIM, contents(5))],
             "partly", "The head of each page says what was checked."),
            ("chunks on trust", [page("Ch1", checked_claim(chunks=["MyBook.Notation", "MyBook.Sums"]), contents(1)),
                                 page("Ch2", checked_claim(), contents(1)),
                                 page("Ch3", checked_claim(chunks=["MyBook.Sums", "MyBook.Words"]), contents(1))], "partly",
             "Arta checked every step of the three proofs in this book. The check took on trust three files that "
             "this book may use: MyBook.Notation, MyBook.Sums and MyBook.Words."),
            ("a text-only chapter", [page("Preface", TEXT_ONLY, contents()), page("Ch1", checked_claim(), contents(5))],
             "checked", "Arta checked every step of the five proofs in this book."),
            ("text alone", [page("Preface", TEXT_ONLY, contents())], "partly", "Nothing is proved in this book."),
        ]
        for name, pages, tone, line in rows:
            with self.subTest(name):
                head = book_head(pages)
                self.assertEqual((head.tone, said(head.line), head.explained), (tone, line, ()))
        records: list[tuple[list[CheckClaim], str]] = [
            ([checked_claim(), checked_claim()],
             "Record: Arta Lean 0.4.3 · the 2026 edition · Lean 4.36.0 · checked against installed imports · 2 pages"),
            ([checked_claim(), draft, ENGINE_CLAIM], "Record: Arta Lean 0.4.3 · the 2026 edition · Lean 4.36.0 · checked "
             "against installed imports · Arta Engine 0.5.0 · engine-1 · 3 pages"),
            ([draft], "Record: Arta Lean 0.4.3 · the 2026 edition · 1 page"),
            ([TEXT_ONLY, checked_claim()],
             "Record: Arta Lean 0.4.3 · the 2026 edition · Lean 4.36.0 · checked against installed imports · 2 pages"),
        ]
        for claims, record in records:
            with self.subTest(record):
                self.assertEqual(book_head([page("Ch1", claim, contents(1)) for claim in claims]).record, record)

    def test_row_of_a_book_says_what_its_page_holds(self) -> None:
        draft = DraftClaim("arta-lean", None, None, "unchecked-flag")
        rows: list[tuple[CheckClaim, Contents, str]] = [
            (checked_claim(), contents(5, *map(quoted, "123456")), "5 proofs checked, 6 results quoted"),
            (checked_claim(), contents(1, quoted("1")), "1 proof checked, 1 result quoted"),
            (checked_claim(), contents(0, quoted("1"), quoted("2"), definitions=3), "no proof, 2 results quoted"),
            (checked_claim(), contents(0, quoted("1"), code=True), "Lean code checked, 1 result quoted"),
            (checked_claim(), contents(definitions=2, code=True), "definitions and Lean code checked"),
            (checked_claim(), contents(definitions=1), "definition checked"),
            (checked_claim(), contents(code=True), "Lean code checked"),
            (checked_claim(), contents(), "no proof"),
            (checked_claim(), contents(definitions=1, conjectures=[self.GUESS], opt_outs=[Link("line 12", "#L12")]),
             "definition checked, 1 conjecture, settings changed"),
            (checked_claim(project_opt_outs=self.LAKEFILE), contents(1), "1 proof checked, settings changed"),
            (checked_claim(chunks=["MyBook.Notation"]), contents(1, quoted("1")),
             "1 proof checked, 1 result quoted, 1 file taken on trust"),
            (checked_claim(chunks=["MyBook.Notation", "MyBook.Sums"]), contents(1, opt_outs=[Link("line 12", "#L12")]),
             "1 proof checked, 2 files taken on trust, settings changed"),
            (TEXT_ONLY, contents(), "text only"),
            (draft, contents(5), "nothing checked: a draft"),
            (ENGINE_CLAIM, contents(5), "only Groups.ord_dvd checked"),
            (ENGINE_PAGE, contents(5), "checked by Arta’s engine"),
        ]
        for claim, shown, row in rows:
            with self.subTest(row):
                self.assertEqual(row_of(claim, shown), row)


class ClaimTests(unittest.TestCase):
    """What the checker's envelope lets a page claim."""

    @staticmethod
    def claimed(**record: object) -> ArtaLeanCheckedClaim:
        envelope = {"leanVersion": "4.36.0", "assumes": [], "supposes": [],
                    "check": {**json.loads(_sample_verbatim_check()), "externalChunks": [], **record}}
        return ArtaLeanCheckedClaim.of_envelope(envelope, prose_strict=False, junk_mode="fail")

    def test_settings_that_the_project_changes_are_those_without_a_line(self) -> None:
        of_file = {"text": "set_option arta.names \"off\"", "span": {"line": 12, "column": 1}}
        of_project = {"text": "arta.prose.strict = false", "span": None}
        self.assertEqual(self.claimed(optOuts=[of_project, of_file]).project_opt_outs, (of_project["text"],))
        self.assertEqual(self.claimed(optOuts=[]).project_opt_outs, ())

    def test_envelope_that_does_not_say_what_was_switched_off_is_refused(self) -> None:
        wrong: list[tuple[str, dict[str, object]]] = [
            ("no list", {}), ("a check that did not come so far", {"optOuts": None}),
            ("no text", {"optOuts": [{"span": None}]}), ("no place", {"optOuts": [{"text": "arta.names = \"off\""}]})]
        for name, record in wrong:
            with self.subTest(name), self.assertRaisesRegex(ValueError, "optOuts"):
                self.claimed(**record)


class TestDataOnlyEngineCompatibility(unittest.TestCase):
    def test_data_only_render_works_without_checker_scripts_lean_or_mathlib(self) -> None:
        """`render(pages, options)` formats checker-written documents with
        checker/scripts, Lean, Lake and Mathlib absent, so the package moves unchanged to `engine/`."""
        from render import mathml

        # Temml is vendored: nothing beside it was installed by npm.
        self.assertEqual({path.name for path in mathml.BRIDGE.iterdir()}, {"tex_to_mathml.mjs", "vendor"})
        node_bin = mathml.check_node()[0]
        with tempfile.TemporaryDirectory(prefix="arta-site-isolated-") as tmp:
            root = Path(tmp)
            # Symlink ONLY the `render` package into an isolated root (no checker/scripts on sys.path!).
            iso_pkg_parent = root / "isolated_pkg"
            iso_pkg_parent.mkdir()
            os.symlink(SCRIPTS_DIR / "render", iso_pkg_parent / "render")
            # PATH contains ONLY `node` (no `lean`, no `lake`, no `npm`).
            bin_dir = root / "bin"
            bin_dir.mkdir()
            os.symlink(node_bin, bin_dir / "node")
            documents = {name: (FIXTURES / f"{name}.json").read_text(encoding="utf-8")
                         for name in ("citations", "pilot_constructs", "lookalikes", "trailing_space")}

            probe = f"""
import builtins, importlib.abc, io, json, sys
from pathlib import PurePosixPath

FORBIDDEN = ("lean_headers", "arta_render", "scripts")
READERS = ("render.source_comments",)
# Python 3.10 has no TOML reader of its own, and only a table of one's own needs one.
TOML = ("tomllib", "tomli")

class BlockCheckerModules(importlib.abc.MetaPathFinder):
    def find_spec(self, fullname, path, target=None):
        if fullname.split(".")[0] in FORBIDDEN + TOML or fullname in READERS:
            raise ModuleNotFoundError(f"forbidden checker import: {{fullname}}")
        return None

sys.meta_path.insert(0, BlockCheckerModules())
sys.path = [{str(iso_pkg_parent)!r}] + [p for p in sys.path if "checker" not in p]

def audit(event, args):
    if event == "open" and isinstance(args[0], str) and args[0].endswith(".lean"):
        raise RuntimeError(f"opened a Lean source: {{args[0]}}")
sys.addaudithook(audit)

from render.document import parse_document
from render.links import verify_site
from render.notation import TRADITIONAL_TABLE, load_table
from render.provenance import ArtaLeanCheckedClaim, Assumed, DraftClaim, EngineCheckedClaim, VerbatimCheckJson
from render.site import PageInput, PresentationOptions, render

try:
    load_table("B", TRADITIONAL_TABLE)
except ModuleNotFoundError as error:
    assert any(name in str(error) for name in TOML), error
else:
    raise AssertionError("a table was read with every TOML reader blocked")

documents = {{name: parse_document(text) for name, text in {documents!r}.items()}}
verbatim = VerbatimCheckJson.from_raw_json({_sample_verbatim_check()!r})
arta_claim = ArtaLeanCheckedClaim(
    producer="arta-lean", checker_version="v0.4.3", edition="arta-lean-v0.4.2-period-free",
    lean_version="4.36.0", commit="a2ccdfc", mode_label="author file", scope="book",
    imports_scope="installed-imports", prose_strict=True, junk_mode="fail",
    assumes=(Assumed("Citations.base", "Axler2024", "Theorem 1.45"),), supposes=(), project_opt_outs=(),
    trusted_chunks=None, check=verbatim)
engine_stmt_claim = EngineCheckedClaim(
    producer="arta-engine", engine_version="v0.5.0-dev", edition="arta-engine-1",
    scope_kind="selected-statement", selected_target="PilotConstructs.floorPower", book_kind="book",
    proof_kind="written", statement_sha256="a" * 64, proof_sha256="b" * 64, verdict="accepted",
    requested_tier="full", achieved_tier="full", qualification="unconditional",
    assumptions=("Mathlib.Data.Nat.Find: Theorem 1",), statement_html_sha256="c" * 64,
    statement_plain_sha256="d" * 64)
engine_page_claim = EngineCheckedClaim(
    producer="arta-engine", engine_version="v0.5.0-dev", edition="arta-engine-1", scope_kind="whole-page",
    selected_target=None, book_kind="book", proof_kind="exported", statement_sha256="e" * 64,
    proof_sha256="f" * 64, verdict="accepted", requested_tier="full", achieved_tier="full",
    qualification="unconditional", assumptions=(), statement_html_sha256=None, statement_plain_sha256=None)
draft_claim = DraftClaim(producer="arta-lean", tool_version="v0.4.3",
                         edition="arta-lean-v0.4.2-period-free", reason="unchecked-flag")
pages = [
    PageInput(documents["citations"], PurePosixPath("Ch1.html"), "Chapter 1", arta_claim),
    PageInput(documents["pilot_constructs"], PurePosixPath("Ch2.html"), "Chapter 2", engine_stmt_claim),
    PageInput(documents["lookalikes"], PurePosixPath("Ch3.html"), "Chapter 3", engine_page_claim),
    PageInput(documents["trailing_space"], PurePosixPath("Draft.html"), "Draft", draft_claim),
]
out = render(pages, PresentationOptions(book_mode=True, book_title="Isolated Test Book"))
assert out.status == "rendered", f"unexpected status: {{out.status}}, errors={{out.errors}}"
assert not out.errors
for name in ("index.html", "Ch1.html", "Ch2.html", "Ch3.html", "Draft.html"):
    assert PurePosixPath(name) in out.files, name

ch1 = out.files[PurePosixPath("Ch1.html")]
assert "Arta checked every step of the three proofs on this page." in ch1
assert "is taken as given, without proof: Axler2024, Theorem 1.45." in ch1
assert "checked against installed imports" in ch1
assert "arta-lean-v0.4.2-period-free" in ch1
assert "/Users/alice" not in ch1
assert arta_claim.check.target == "/Users/alice/mybook/Ch1.lean"
assert 'href="#Citations-base"' in ch1, "a citation of a result on the page links to it"
assert 'class="cite-ext"' in ch1, "a citation of a result outside the book is marked external"
assert "@media print" in ch1

ch2 = out.files[PurePosixPath("Ch2.html")]
assert "gave the statement PilotConstructs.floorPower on this page the verdict" in ch2
assert "gave this page the verdict" not in ch2
assert "gave this page the verdict" in out.files[PurePosixPath("Ch3.html")]
assert "A draft. Nothing on this page has been checked." in out.files[PurePosixPath("Draft.html")]
assert verify_site(out.files) == ()
print("ISOLATED_OK")
"""
            env = {k: v for k, v in git_environment().items() if k != "PATH"}
            env["PATH"] = str(bin_dir)
            res = run(
                [sys.executable, "-I", "-c", probe],
                cwd=root,
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(res.returncode, 0, res.stderr + res.stdout)
            self.assertIn("ISOLATED_OK", res.stdout)


class TestProvenanceLinksSecurityAndPublish(unittest.TestCase):
    def test_claim_invariants_enforced_by_construction(self) -> None:
        # Selected-statement EngineCheckedClaim MUST require selected_target.
        with self.assertRaises(ValueError):
            dataclasses.replace(ENGINE_CLAIM, selected_target=None)

        # No page may say that the engine checked it unless the engine accepted it, or that it accepted outright what it
        # accepted with a qualification.
        for verdict, qualification in (("refused", "unconditional"), ("accepted", "modular"), ("accepted", "none"),
                                       ("accepted (statement book)", "unconditional")):
            with self.subTest(verdict, qualification=qualification), self.assertRaises(ValueError):
                dataclasses.replace(ENGINE_PAGE, verdict=verdict, qualification=qualification)

        # ArtaLeanCheckedClaim refuses non-accepted check verdicts and fake imports_scope.
        with self.assertRaises(ValueError):
            checked_claim(status="defective")
        with self.assertRaises(ValueError):
            dataclasses.replace(checked_claim(), imports_scope=cast(Literal["installed-imports"], "book-oleans-verified"))

        # What was taken on trust has a name, and the check says what it did not look at.
        for names, warning in ((), CHUNK_WARNING), (("MyBook.Notation", ""), CHUNK_WARNING), (("MyBook.Notation",), ""):
            with self.subTest(names, warning=warning), self.assertRaises(ValueError):
                TrustedChunks(names, warning)

        # No page that shows something of Lean's may say that it is text only.
        for shown in (contents(1), contents(0, quoted("2.1")), contents(definitions=1), contents(code=True),
                      contents(conjectures=[HeadTests.GUESS])):
            with self.subTest(shown), self.assertRaises(ValueError):
                page_head(TEXT_ONLY, shown)

    def test_front_page_of_a_book_says_what_its_pages_say(self) -> None:
        """Its head and its table speak of what the pages show, `--only` and all."""
        from render.site import PageInput, PresentationOptions, render
        pages = [PageInput(_document(name), PurePosixPath(f"Ch{n}.html"), f"Chapter {n}", checked_claim(), only)
                 for n, (name, only) in enumerate((("quoted_only", frozenset[str]()), ("proved_citation", frozenset({"9.1"})),
                                                   ("quoted_and_proved", frozenset({"2.2"}))), 1)]
        out = render(pages, PresentationOptions(book_mode=True, book_title="B"))
        self.assertEqual(out.status, "rendered", out.errors)
        front = re.sub(r"\s+", " ", re.sub(r"<[^>]+>", " ", out.files[PurePosixPath("index.html")].partition("<main>")[2]))
        self.assertIn(" Arta checked every step of the proof in this book. Three results are quoted without proof, "
                      "on two pages. Cited Premises , below, lists them,", front)
        self.assertIn(" Record: Arta Lean 0.4.3 ", front)
        for row in ("no proof, 2 results quoted", "no proof, 1 result quoted", "1 proof checked"):
            self.assertIn(f" {row} ", front)

    def test_page_shows_the_statement_that_the_engine_checked(self) -> None:
        from render.site import PageInput, PresentationOptions, render
        shown = "QuotedAndProved.rests"
        for target, only, status in ((shown, frozenset[str](), "rendered"), (shown, frozenset({"2.2"}), "rendered"),
                                     ("Nowhere.at_all", frozenset[str](), "error"), (shown, frozenset({"2.1"}), "error")):
            with self.subTest(target, only=only):
                claim = dataclasses.replace(ENGINE_CLAIM, selected_target=target)
                out = render([PageInput(_document("quoted_and_proved"), PurePosixPath("p.html"), "t", claim, only)],
                             PresentationOptions())
                self.assertEqual(out.status, status, out.errors)
                if status == "error":
                    self.assertIn(target, out.errors[0])

    def test_hidden_character_in_what_a_claim_names_is_refused(self) -> None:
        """A result that a page takes as given may stand in another file, whose text no one has looked at here."""
        from render.site import PageInput, PresentationOptions, render
        for claim in (checked_claim([("A.x", "Book\u202eX", "Theorem 1")]), checked_claim([("A.x", "BookX", "Theorem\u200b 1")]),
                      dataclasses.replace(ENGINE_PAGE, assumptions=("Zorn\u2066",)), checked_claim(chunks=["My\u202eBook"])):
            out = render([PageInput(_document("quoted_only"), PurePosixPath("p.html"), "t", claim)], PresentationOptions())
            self.assertEqual((out.status, dict(out.files)), ("error", {}))
            self.assertRegex(out.errors[0], "U[+]20")

    def test_single_batched_node_call_across_multi_page_book(self) -> None:
        """All pages' formulas in `site.render()` must batch into ONE `to_mathml` call."""
        from render import mathml as mathml_mod
        from render.provenance import DraftClaim
        from render.site import PageInput, PresentationOptions, render
        import render.site as site_mod

        claim = DraftClaim("arta-lean", "v0.4.3", "ed", "unchecked-flag")
        pages = [PageInput(_document(name), PurePosixPath(f"Ch{i}.html"), f"Chapter {i}", claim)
                 for i, name in enumerate(("citations", "pilot_constructs", "findings_proofs", "formula_kinds"), 1)]

        call_count = 0
        orig = mathml_mod.to_mathml

        def counting_to_mathml(
            requests: Sequence[mathml_mod.Request], *, timeout: int | float = 120
        ) -> list[mathml_mod.Converted]:
            nonlocal call_count
            call_count += 1
            return orig(requests, timeout=timeout)

        with patch.object(site_mod, "to_mathml", side_effect=counting_to_mathml):
            out = render(pages, PresentationOptions(book_mode=True, book_title="Batched Book"))

        self.assertEqual(out.status, "rendered", out.errors)
        self.assertEqual(call_count, 1, f"expected exactly 1 batched Node/Temml call, got {call_count}")

    def test_security_xss_dos_bidi_path_escape_and_exit1_preserves_prior_output(self) -> None:
        """XSS, a formula Temml refuses, bidi U+202E, ../ escape,
        /Users/ leak, and exit-1 preservation of prior output on fallbacks."""
        import dataclasses
        from render import mathml as mathml_mod
        from render.provenance import DraftClaim
        from render.publish import publish_presentation
        from render.site import PageInput, PresentationOptions, render
        import render.site as site_mod

        claim = DraftClaim("arta-lean", "v0.4.3", "ed", "unchecked-flag")
        hostile = _document("hostile")

        # 1. HTML in the title, a module doc and a comment is escaped (zero <script>, zero handlers).
        out_xss = render([PageInput(hostile, PurePosixPath("Xss.html"), '<script>alert("t")</script>', claim)],
                         PresentationOptions(book_mode=False))
        self.assertEqual(out_xss.status, "rendered", out_xss.errors)
        html_xss = out_xss.files[PurePosixPath("Xss.html")]
        self.assertNotIn("<script>", html_xss)
        self.assertNotIn("<img", html_xss)
        self.assertIn("&lt;script&gt;alert(1)&lt;/script&gt;", html_xss)
        self.assertIn("<strong>bold</strong>", html_xss)

        # 2. A formula Temml refuses is a fallback: status="incomplete", files={}.
        def refusing(requests: Sequence[mathml_mod.Request], *, timeout: int | float = 120) -> list[mathml_mod.Converted]:
            return [mathml_mod.Converted(None, "refused") for _ in requests]
        with patch.object(site_mod, "to_mathml", side_effect=refusing):
            out_atk = render([PageInput(hostile, PurePosixPath("TexAttack.html"), "Attack", claim)],
                             PresentationOptions(book_mode=False))
        self.assertEqual(out_atk.status, "incomplete")
        self.assertEqual(dict(out_atk.files), {}, "incomplete render must not emit publishable files")
        self.assertTrue(out_atk.page_results[0].fallbacks)
        self.assertTrue(all(fb.stage == "mathml" for fb in out_atk.page_results[0].fallbacks))

        # Publishing an incomplete PresentationOutput returns exit 1 and leaves prior valid output untouched!
        with tempfile.TemporaryDirectory(prefix="arta-site-preserve-") as tmp:
            prior = Path(tmp) / "TexAttack.html"
            prior.write_text("<html>prior valid page</html>", encoding="utf-8")
            rc = publish_presentation(out_atk, prior, book_mode=False)
            self.assertEqual(rc, 1)
            self.assertEqual(prior.read_text(encoding="utf-8"), "<html>prior valid page</html>")

        # 3. Bidi control (U+202E) refused with status="error", files={}. (The checker refuses one in
        #    the source; the title is the page's other text.)
        out_bidi = render([PageInput(hostile, PurePosixPath("Bidi.html"), "ok \u202e hidden", claim)],
                          PresentationOptions(book_mode=False))
        self.assertEqual(out_bidi.status, "error")
        self.assertEqual(dict(out_bidi.files), {})
        self.assertTrue(any("202E" in e for e in out_bidi.errors), out_bidi.errors)

        # 4. Path escape (`../escape.html`) refused with status="error".
        out_esc = render([PageInput(hostile, PurePosixPath("../escape.html"), "Escape", claim)],
                         PresentationOptions(book_mode=False))
        self.assertEqual(out_esc.status, "error")
        self.assertEqual(dict(out_esc.files), {})

        # 5. An absolute /Users/ home path as the source label refused with status="error".
        leaked = dataclasses.replace(hostile, source_label="/Users/alice/secret/Leak.lean")
        out_leak = render([PageInput(leaked, PurePosixPath("Leak.html"), "Leak", claim)],
                          PresentationOptions(book_mode=False))
        self.assertEqual(out_leak.status, "error")
        self.assertEqual(dict(out_leak.files), {})

    def test_a_node_that_hangs_is_an_error_of_the_page(self) -> None:
        from render.site import PageInput, PresentationOptions, render
        with tempfile.TemporaryDirectory() as scratch:
            node = Path(scratch) / "node"
            node.write_text('#!/bin/sh\nif [ "$1" = --version ]; then echo v24.10.0; else exec sleep 60; fi\n', encoding="utf-8")
            node.chmod(0o755)
            with patch.dict(os.environ, {"PATH": f"{scratch}{os.pathsep}/usr/bin{os.pathsep}/bin"}):
                out = render([PageInput(_document("citations"), PurePosixPath("p.html"), "t", checked_claim())],
                             PresentationOptions(mathml_timeout_s=1))
        self.assertEqual((out.status, dict(out.files), out.errors), (
            "error", {}, ("Node.js did not set the formulas in 1 s",)))

    def test_one_formula_changes_no_other(self) -> None:
        r"""Each formula has its own macros, so `\gdef\in{\notin}` in one changes no other in any order;
        a script in a link, a picture and a macro without end are refused, and the formulas after
        them are set."""
        from render.mathml import Request, to_mathml

        redefine_in = Request(r"\gdef\in{\notin} x", False)
        member = Request(r"n \in \mathbb{N}", False)
        formulas = [redefine_in,
                    Request(r"\gdef\artanobreak{\text{POISON}} y", False),
                    Request(r"\global\def\mathbb#1{\text{HACK}} z", False),
                    member, Request(r"0 < n", False), Request(r"a\artanobreak + b", False)]
        alone = [to_mathml([formula])[0] for formula in formulas]
        self.assertEqual(to_mathml(formulas), alone)
        self.assertEqual(to_mathml(formulas[::-1]), alone[::-1])
        self.assertEqual(to_mathml(formulas * 2), alone * 2)
        self.assertEqual("".join(re.findall(r">([^<]+)<", alone[3].mathml or "")), "n∈ℕ")

        refused = [Request(tex, False) for tex in
                   (r"\href{javascript:alert(1)}{click}", r"\includegraphics{https://example.org/x.png}", r"\def\a{\a\a}\a")]
        answers = to_mathml([*refused, redefine_in, member])
        for request, answer in zip(refused, answers):
            with self.subTest(request.tex):
                self.assertIsNone(answer.mathml)
                self.assertTrue(answer.error)
        self.assertEqual(answers[len(refused):], [alone[0], alone[3]])

    def test_fallback_needs_the_ledgers_token_and_the_page_shows_as_many_as_it_records(self) -> None:
        from render.fallbacks import FallbackAccountingError, FallbackLedger, assert_fallback_parity
        from render.markup import HtmlMarkup

        markup = HtmlMarkup()
        with self.assertRaises(TypeError):
            markup.fallback("unaccounted", object())  # type: ignore[arg-type]
        ledger = FallbackLedger()
        span = markup.fallback("x +", ledger.record(7, "x +", "parse", "unexpected end"))
        self.assertIn('class="lean-fallback"', span)
        assert_fallback_parity(span, ledger)
        for page in (span + '<span class="lean-fallback">rogue</span>', ""):
            with self.subTest(page), self.assertRaises(FallbackAccountingError):
                assert_fallback_parity(page, ledger)

    def test_engine_trusted_manifests_remain_zero_packages(self) -> None:
        """The trusted engine's `arta check` manifests stay untouched with zero packages."""
        for rel in ("engine/engine/runtime/lake-manifest.json", "engine/engine/kernel/lake-manifest.json"):
            manifest = json.loads((REPO_ROOT / rel).read_text(encoding="utf-8"))
            self.assertEqual(manifest.get("packages"), [], f"{rel} must keep zero packages")

    def test_verify_site_and_directory_publish_guards(self) -> None:
        """verify_site catches broken links/anchors/scripts/leaks/fallback drift; directory publish requires fresh/empty dir."""
        from render.links import verify_site
        from render.provenance import DraftClaim
        from render.publish import OutputPathError, publish_presentation
        from render.site import PageInput, PresentationOptions, render

        # Direct verify_site negative checks.
        bad_cases = [
            ({PurePosixPath("a.html"): '<a href="missing.html">x</a>'}, "broken internal href"),
            ({PurePosixPath("a.html"): '<a href="#missing">x</a>'}, "broken internal anchor"),
            ({PurePosixPath("a.html"): '<a href="../escape.html">x</a>'}, "escapes site root"),
            ({PurePosixPath("a.html"): '<script>alert(1)</script>'}, "<script>"),
            ({PurePosixPath("a.html"): '<a href="javascript:alert(1)">x</a>'}, "forbidden href scheme"),
            ({PurePosixPath("a.html"): '<p onclick="bad()">x</p>'}, "event handler"),
            ({PurePosixPath("a.html"): '<p>from /Users/alice/a.lean</p>'}, "local user home path"),
        ]
        for files_map, needle in bad_cases:
            with self.subTest(needle=needle):
                errs = verify_site(files_map)
                self.assertTrue(any(needle in e for e in errs), f"expected {needle!r} in {errs}")

        # Fallback count mismatch caught by verify_site.
        errs_fb = verify_site(
            {PurePosixPath("a.html"): '<span class="lean-fallback">x</span>'},
            expected_fallbacks={PurePosixPath("a.html"): 0},
        )
        self.assertTrue(any("fallback count mismatch" in e for e in errs_fb), errs_fb)

        # A citation of a result on the same page links to its anchor and counts as a link.
        claim = DraftClaim("arta-lean", "v0.4.3", "ed", "unchecked-flag")
        cited = PageInput(_document("citations"), PurePosixPath("M.html"), "M", claim)
        multi_out = render([cited], PresentationOptions(book_mode=True, book_title="Multi"))
        self.assertEqual(multi_out.status, "rendered", multi_out.errors)
        self.assertEqual(multi_out.page_results[0].link_count, 1)
        self.assertIn('href="#Citations-base"', multi_out.files[PurePosixPath("M.html")])

        # Directory and single-file publication are create-only: fresh target OK;
        # existing empty dir, existing populated dir, symlinked dir, and existing file are all refused.
        with tempfile.TemporaryDirectory(prefix="arta-site-dirpub-") as tmp:
            root = Path(tmp)
            fresh_dir = root / "fresh"
            self.assertEqual(publish_presentation(multi_out, fresh_dir, book_mode=True), 0)
            self.assertTrue((fresh_dir / "index.html").is_file())
            self.assertTrue((fresh_dir / "M.html").is_file())
            with self.assertRaises(OutputPathError):
                publish_presentation(multi_out, fresh_dir, book_mode=True)

            empty_dir = root / "empty"
            empty_dir.mkdir()
            with self.assertRaises(OutputPathError):
                publish_presentation(multi_out, empty_dir, book_mode=True)
            self.assertEqual(list(empty_dir.iterdir()), [])

            sym_dir = root / "sym_empty"
            os.symlink(empty_dir, sym_dir)
            with self.assertRaises(OutputPathError):
                publish_presentation(multi_out, sym_dir, book_mode=True)
            self.assertTrue(sym_dir.is_symlink())
            self.assertEqual(list(empty_dir.iterdir()), [])

            populated_dir = root / "populated"
            populated_dir.mkdir()
            sentinel = populated_dir / "keep.txt"
            sentinel.write_text("do not erase", encoding="utf-8")
            with self.assertRaises(OutputPathError):
                publish_presentation(multi_out, populated_dir, book_mode=True)
            self.assertEqual(sentinel.read_text(encoding="utf-8"), "do not erase")

            single_out = render([cited], PresentationOptions(book_mode=False))
            self.assertEqual(single_out.status, "rendered", single_out.errors)
            single_file = root / "M.html"
            self.assertEqual(publish_presentation(single_out, single_file, book_mode=False), 0)
            prior_single = single_file.read_bytes()
            with self.assertRaises(OutputPathError):
                publish_presentation(single_out, single_file, book_mode=False)
            self.assertEqual(single_file.read_bytes(), prior_single)

            # Rejected output returns exit 1 without touching populated_dir.
            rejected = render([PageInput(_document("citations"), PurePosixPath("../M.html"), "M", claim)],
                              PresentationOptions(book_mode=True, book_title="Multi"))
            self.assertEqual(publish_presentation(rejected, populated_dir, book_mode=True), 1)
            self.assertEqual(sentinel.read_text(encoding="utf-8"), "do not erase")


if __name__ == "__main__":
    unittest.main()

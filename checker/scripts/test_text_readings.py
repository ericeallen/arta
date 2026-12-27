"""Standing checks: one function reads the book text that a construct keeps as written, and the
reader's own words mean the same in every book.

A sentence's tree is asked about its spelling and about numbers with a bare point, `1.`. Some
constructs keep a stretch of the book's text as one token of that tree and parse it later, as a
structure's axioms, a `with` clause or a proof's heading do, so those walks never see what the
text holds. `Arta.ReadText` (`ArtaReader/ReadText.lean`) reads every such stretch and asks both
questions of it.

This check counts the direct calls of Lean's parser in each file of the reader and the engine. A
file may have some only for the reason `PARSER_CALLS` gives: what they parse is not a stretch of
book text that no walk has seen. A new call fails here until its text is read by `Arta.ReadText`, or
its reason is written down.

In `Let A ⊆ ℕ` the reader writes the type of A itself, with the library's `Set`. A bare name would
mean the book's own `Set` where it has one, since Lean looks in the book's namespace first. So the
name of a constant is written with `mkCIdent`, in a quotation, or with `DeclarationNames.fixedTo`
where a citation reads it, and never with `mkIdent`. Each call of `mkIdent` in the reader makes some
other name, which `BARE_NAMES` tells.
"""
from __future__ import annotations

from collections import Counter
from pathlib import Path
import re
import sys
import unittest

CHECKER = Path(__file__).resolve().parents[1]
if str(CHECKER) not in sys.path:
    sys.path.insert(0, str(CHECKER))

from scripts.lean_headers import code_text  # noqa: E402

READ_TEXT = "ArtaReader/ReadText.lean"
# What starts a parse of a text: `mkParserState` begins every run of a `ParserFn`, and the rest are
# Lean's own entry points.
PARSER_CALL = re.compile(
    r"\b(?:runParserCategory|mkParserState|parseCommand|parseHeader|testParseModule|testParseFile)\b"
)
# Files whose texts are a control's or a test's own.
OWN_TEXTS = re.compile(r"(?:Controls|Tests|Sweep|CheckHeadingBuild|ForgeControl)\.lean$|/Examples/")

GENERATED = "text the checker writes, not the book"
PLACEHOLDERS = "one operator between two placeholder names, to see how Lean reads it"
WHOLE = "a whole module or command, whose sentences are read by their own readers"
READ_BEFORE = "a formula cut from a sentence that its own reader has read"

# file -> (how many direct calls it has, what they parse)
PARSER_CALLS: dict[str, tuple[int, str]] = {
    READ_TEXT: (1, "the one function that reads the book text a construct keeps as written"),
    "ArtaReader/Blocks.lean": (2, "whitespace; and a block's sentences, by their own readers"),
    "ArtaReader/Certify/Discharge.lean": (1, GENERATED),
    "ArtaReader/Certify/Quote.lean": (1, "an antiquoted name in a quotation of the checker's own"),
    "ArtaReader/Claims.lean": (4, PLACEHOLDERS),
    "ArtaReader/Clashes.lean": (1, "a combinator, run on `x` and `y` to see what it reads"),
    "ArtaReader/Definitions.lean": (
        6, f"{GENERATED}: notation commands; {PLACEHOLDERS}; and a definition's left side, for its page "
        "only, since the sentence that writes it has refused a number with a bare point in it"),
    "ArtaReader/Discharge.lean": (1, f"{GENERATED}: a closing tactic"),
    "ArtaReader/Hygiene.lean": (1, "a name, to see whether a citation reads it as a word"),
    "ArtaReader/Identifications.lean": (
        4, "the words of a command whose own tree holds each of them as a token"),
    "ArtaReader/Oracle.lean": (1, f"{GENERATED}: a closing tactic"),
    "ArtaReader/Pattern.lean": (
        3, "a pattern's tokens, and the notation that owns it; the sentence that writes the pattern "
        "has refused a number with a bare point in it"),
    "ArtaReader/Properties.lean": (1, "one identifier"),
    "ArtaReader/ProsePhrases.lean": (2, f"{GENERATED}: a phrase with placeholder names"),
    "ArtaReader/Scopes.lean": (1, "layout only: where lines begin"),
    "ArtaReader/Statements.lean": (
        3, f"{GENERATED}: witnesses and conditions, in the library's words, and closing tactics"),
    "ArtaReader/Structure.lean": (
        3, f"{GENERATED}: a suggested term, a formula denied, and a suggested case split, each read "
        "back before the author is told to write it"),
    "ArtaReader/Structures.lean": (2, f"{GENERATED}: a notation command; and a declared pattern"),
    "ArtaReader/Words.lean": (1, f"{GENERATED}: a syntax command"),
    "ArtaCore/Checker.lean": (1, READ_BEFORE),
    "ArtaCore/NativeOracle.lean": (1, READ_BEFORE),
    "ArtaCore/Raw.lean": (1, READ_BEFORE),
    "ArtaCore/Input/BinderOracle.lean": (1, READ_BEFORE),
    "ArtaCore/Input/Manifest.lean": (1, WHOLE),
    "ArtaCore/Input/ModuleReplay.lean": (3, WHOLE),
    "ArtaCore/Input/NativeHeading.lean": (1, "a name in the scope that declares it"),
    "ArtaCore/Input/NativeParts.lean": (
        2, "a labelled item of the statement, which its own reader has read; and labels, `(a) "
        "implies (b)`"),
    "ArtaCore/Input/NativeStatement.lean": (1, "a theorem's heading, by its own reader"),
    "ArtaCore/Input/Parser.lean": (
        4, f"{WHOLE}; {GENERATED}; and a part heading's formula after `Arta.ReadText` has read it"),
}


BARE_NAME = re.compile(r"\bmkIdent(?:From)?\b")
# `mkIdent `this`, `mkIdentFrom stx `this`, `mkIdent (`_root_ ++ name)`.
LITERAL_NAME = re.compile(r"\bmkIdent(?:From [\w.\[\]!?]+)? \(?`([\w.]+)")
# The names among them that the reader writes out: a fact's or a variable's in a proof, a field's, and
# the root, which begins the full name of a constant.
WRITTEN_NAMES = frozenset({"this", "ih", "x", "holds", "_root_"})

LOCAL = "a variable or a fact in the context"
MADE = "a name made for a new fact, variable or declaration"
AUTHORED = "a name that the book's text writes"
SYNTAX_KIND = "a syntax kind of the reader's own, as its module is compiled"
FROM_THE_ROOT = "a constant's full name, from the root"

# file -> (how many calls of `mkIdent` and `mkIdentFrom` it has, what they name)
BARE_NAMES: dict[str, tuple[int, str]] = {
    "ArtaReader/Cases.lean": (2, MADE),
    "ArtaReader/Certify/Certify.lean": (1, f"{LOCAL}, in a check of how its hypothesis is named"),
    "ArtaReader/Certify/Discharge.lean": (2, LOCAL),
    "ArtaReader/Certify/Slots.lean": (3, LOCAL),
    "ArtaReader/Claims.lean": (1, f"{LOCAL}: `this`"),
    "ArtaReader/Collect.lean": (1, SYNTAX_KIND),
    "ArtaReader/Completion.lean": (2, SYNTAX_KIND),
    "ArtaReader/Definitions.lean": (
        9, f"{MADE}; and in an inductive declaration the predicate that it declares"),
    "ArtaReader/DesiredResult.lean": (1, SYNTAX_KIND),
    "ArtaReader/Hygiene.lean": (1, MADE),
    "ArtaReader/JustificationNames.lean": (1, LOCAL),
    "ArtaReader/Labels.lean": (1, f"{LOCAL}: a label written as one, `(hx)`"),
    "ArtaReader/Numbering.lean": (8, f"{LOCAL}; and {AUTHORED}, in a citation"),
    "ArtaReader/Operations.lean": (1, MADE),
    "ArtaReader/Pattern.lean": (1, "a parameter, as an application names it"),
    "ArtaReader/Preamble.lean": (4, MADE),
    "ArtaReader/Properties.lean": (4, f"{AUTHORED}; and {MADE}"),
    "ArtaReader/ProseReason.lean": (3, LOCAL),
    "ArtaReader/RealizeCases.lean": (3, FROM_THE_ROOT),
    "ArtaReader/ReservedNames.lean": (1, SYNTAX_KIND),
    "ArtaReader/Scopes.lean": (1, SYNTAX_KIND),
    "ArtaReader/Standing.lean": (7, f"{LOCAL}; and {MADE}"),
    "ArtaReader/Structure.lean": (17, f"{LOCAL}; and {MADE}"),
    "ArtaReader/Structures.lean": (
        8, f"{AUTHORED}, for the carrier, an operation or an axiom; and {FROM_THE_ROOT}"),
    "ArtaReader/Theorems.lean": (2, f"{LOCAL}, which a theorem takes or leaves out"),
    "ArtaReader/Theories.lean": (10, f"{FROM_THE_ROOT}; {LOCAL}; and {MADE}"),
    "ArtaReader/Unreported.lean": (1, SYNTAX_KIND),
    "ArtaReader/Validate.lean": (
        2, f"a display's own name; and {LOCAL}, whose equation gets its name from it"),
    "ArtaReader/Words.lean": (9, f"{LOCAL}; and {AUTHORED}, in a reason"),
}


def reader_files(checker: Path = CHECKER) -> tuple[Path, ...]:
    return tuple(path for directory in ("ArtaReader", "ArtaCore")
                 for path in sorted((checker / directory).rglob("*.lean"))
                 if not OWN_TEXTS.search(path.relative_to(checker).as_posix()))


def parser_calls(source: str) -> int:
    return len(PARSER_CALL.findall(code_text(source)))


class TextReadings(unittest.TestCase):
    def test_every_direct_parser_call_has_its_reason(self) -> None:
        found = Counter({path.relative_to(CHECKER).as_posix(): count for path in reader_files()
                         if (count := parser_calls(path.read_text(encoding="utf-8")))})
        listed = Counter({file: count for file, (count, _) in PARSER_CALLS.items()})
        differing = sorted(file for file in found.keys() | listed.keys() if found[file] != listed[file])
        self.assertEqual([], [f"{file}: {found[file]} direct calls of Lean's parser, "
                              f"{listed[file]} listed" for file in differing],
                         f"read a book's text with Arta.ReadText ({READ_TEXT}), or give the reason here")

    def test_a_call_is_counted_and_a_comment_or_string_is_not(self) -> None:
        self.assertEqual(2, parser_calls(
            'match Parser.runParserCategory env `term text with -- runParserCategory\n'
            '/- mkParserState -/ | s => p.fn.run ictx c t (Lean.Parser.mkParserState "parseCommand")\n'))


class NameWritings(unittest.TestCase):
    def test_every_bare_name_has_its_reason(self) -> None:
        found = Counter({file: count for path in reader_files()
                         if (file := path.relative_to(CHECKER).as_posix()).startswith("ArtaReader/")
                         and (count := len(BARE_NAME.findall(code_text(path.read_text(encoding="utf-8")))))})
        listed = Counter({file: count for file, (count, _) in BARE_NAMES.items()})
        differing = sorted(file for file in found.keys() | listed.keys() if found[file] != listed[file])
        self.assertEqual([], [f"{file}: {found[file]} calls of mkIdent, {listed[file]} listed"
                              for file in differing],
                         "write a constant's name with mkCIdent, or give the reason here")

    def test_no_bare_name_is_a_constant_of_the_library(self) -> None:
        self.assertEqual([], [
            f"{path.relative_to(CHECKER).as_posix()}: {name}" for path in reader_files()
            if path.is_relative_to(CHECKER / "ArtaReader")
            for name in LITERAL_NAME.findall(code_text(path.read_text(encoding="utf-8")))
            if name not in WRITTEN_NAMES])

    def test_a_name_is_seen_in_each_way_of_writing_it(self) -> None:
        self.assertEqual(["Set", "Set.univ", "this", "_root_"], LITERAL_NAME.findall(
            "`(∀ $x : $(mkIdent `Set) $t, p) mkIdentFrom stx[0] `Set.univ (mkIdent `this) "
            "mkIdent (`_root_ ++ name) mkIdent name mkCIdent `Nat"))


if __name__ == "__main__":
    unittest.main()

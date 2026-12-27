"""Unit and live-gate tests for the RenderDocument writer lint control."""
from __future__ import annotations

import unittest

from scripts.lint_render_document_writer import (
    DEFAULT_CENSUS,
    DEFAULT_TARGET,
    SENTENCE_PARTS_TARGET,
    format_report,
    lint_file,
    lint_sentence_parts,
    lint_source,
    load_exemptions,
)


class TestRenderDocumentLint(unittest.TestCase):
    """Self-tests and live gate for lint_render_document_writer."""

    def test_lint_catches_unexempt_reads_and_parsers(self) -> None:
        exemptions = load_exemptions(DEFAULT_CENSUS)
        sample = "\n".join(
            [
                "private def badReader (stx : Syntax) : Syntax := stx[0]",
                "private def badDyn (stx : Syntax) : Syntax := stx[stx.getNumArgs - 1]!",
                "private def badExtract (stx : Syntax) := stx.getArgs.extract 0 8",
                "private def badGetArg (stx : Syntax) := stx.getArg 2",
                "private def badPatNode (stx : Syntax) := match stx with | .node _ _ #[a, b] => a | _ => stx",
                "private def badPatArgs (stx : Syntax) := match stx.getArgs with | #[a, b] => a | _ => stx",
                "private def badPatLet (stx : Syntax) := let #[a, b] := stx.getArgs | stx; a",
                "private def badPatList (stx : Syntax) := stx.getArgs.toList",
                "private def badParser (env : Environment) := Parser.runParserCategory env `term \"x\"",
                "private def badHeader (ctx : InputContext) := Parser.parseHeader ctx",
                "private def badTokens (env : Environment) := Arta.Pattern.tokens env \"x\"",
                "private def okBytes (raw : ByteArray) (i : Nat) := raw[0]! -- stx[1] in comment",
                "private def okString : String := \"stx[2] Parser.runParserCategory\"",
                "/- stx[3] Parser.parseHeader -/",
            ]
        )
        report = lint_source(sample, exemptions)
        self.assertEqual(len(report.exempt), 0)
        cats = [(v.function, v.category) for v in report.violations]
        self.assertEqual(
            cats,
            [
                ("badReader", "numeric-child-read"),
                ("badDyn", "dynamic-child-read"),
                ("badExtract", "dynamic-child-read"),
                ("badGetArg", "dynamic-child-read"),
                ("badPatNode", "pattern-child-read"),
                ("badPatArgs", "pattern-child-read"),
                ("badPatLet", "pattern-child-read"),
                ("badPatList", "pattern-child-read"),
                ("badParser", "parser-call"),
                ("badHeader", "parser-call"),
                ("badTokens", "parser-call"),
            ],
        )

    def test_lint_exempts_only_pinned_operations_of_named_functions(self) -> None:
        exemptions = load_exemptions(DEFAULT_CENSUS)
        self.assertEqual(set(exemptions.keys()), {"tryParseCommentFormula", "origBounds?", "lowerFormula"})
        for fn, ex in exemptions.items():
            with self.subTest(function=fn):
                header = f"private def {fn} (stx : Syntax) : Option Syntax :="
                pinned = "\n".join([header] + [f"  {line}" for line in ex.pinned_operations])
                ok = lint_source(pinned, exemptions)
                self.assertEqual(ok.violations, ())
                self.assertEqual(len({f.line for f in ok.exempt}), len(ex.pinned_operations))
                # A pinned line used twice, or the same lines in another function, is a violation.
                twice = pinned + f"\n  {ex.pinned_operations[0]}"
                self.assertEqual(len({f.line for f in lint_source(twice, exemptions).violations}), 1)
                moved = pinned.replace(f"def {fn} ", "def elsewhere ")
                self.assertEqual(
                    len({f.line for f in lint_source(moved, exemptions).violations}), len(ex.pinned_operations)
                )

    def test_exempt_lines_are_pinned_and_variable_indices_caught(self) -> None:
        """An exemption allows only its pinned operations wherever the lines move, and a
        variable index into syntax is never exempt."""
        exemptions = load_exemptions(DEFAULT_CENSUS)
        source = DEFAULT_TARGET.read_text(encoding="utf-8")
        self.assertEqual(lint_source(source, exemptions).violations, ())

        # Moving every line (file and function boundaries shift) keeps the pinned operations allowed.
        shifted = "-- shifted\n-- by three\n-- lines\n" + source
        self.assertEqual(lint_source(shifted, exemptions).violations, ())

        # A first mutation: choose the second branch of a choice node on an exempt line.
        choice_line = "lowerFormula env raw comments mapPos inTactic forceSlashInfix parentKind args[0]! (checkChoices := false)"
        self.assertEqual(source.count(choice_line), 1)
        branch_swap = source.replace(
            choice_line,
            choice_line.replace("args[0]!", "(if kind == choiceKind then args[1]! else args[0]!)"),
        )
        swap_report = lint_source(branch_swap, exemptions)
        self.assertEqual(
            [(v.function, v.category) for v in swap_report.violations],
            [("lowerFormula", "numeric-child-read")],
            format_report(swap_report, DEFAULT_TARGET, verbose=True),
        )

        # A second mutation: a variable index, in an exempt function and outside one.
        for fn_header in ("partial def lowerFormula ", "private def joinReaderPieces "):
            with self.subTest(function=fn_header):
                at = source.index(fn_header)
                body_at = source.index("\n", at) + 1
                mutated = source[:body_at] + "  let i := 1; let bad := stx[i]!\n" + source[body_at:]
                report = lint_source(mutated, exemptions)
                self.assertEqual(
                    [v.category for v in report.violations],
                    ["dynamic-child-read"],
                    format_report(report, DEFAULT_TARGET, verbose=True),
                )

    def test_complete_subscript_and_parenthesized_base_caught(self) -> None:
        """Complete subscript expressions (such as `args[0 + i]!`) and parenthesized bases
        (`(stx)[i]!`, `(stx)[0]!`) are classified as a whole and never pass lint."""
        exemptions = load_exemptions(DEFAULT_CENSUS)
        source = DEFAULT_TARGET.read_text(encoding="utf-8")

        # An attack: rebind `args` immediately before the pinned `args[0]!` in `lowerFormula`.
        choice_line = "          lowerFormula env raw comments mapPos inTactic forceSlashInfix parentKind args[0]! (checkChoices := false)"
        self.assertEqual(source.count(choice_line), 1)
        attack = source.replace(
            choice_line,
            "          let i := 1\n          let args := #[args[0 + i]!]\n" + choice_line,
        )
        attack_report = lint_source(attack, exemptions)
        self.assertEqual(
            [(v.function, v.category) for v in attack_report.violations],
            [("lowerFormula", "dynamic-child-read")],
            format_report(attack_report, DEFAULT_TARGET, verbose=True),
        )

        # Arithmetic-with-leading-digit subscripts and parenthesized bases inside and outside exempt functions.
        cases = [
            ("let i := 1; let bad := args[0 + i]!", "dynamic-child-read"),
            ("let i := 1; let bad := (stx)[i]!", "dynamic-child-read"),
            ("let i := 1; let bad := (args)[0 + i]!", "dynamic-child-read"),
            ("let bad := (stx)[0]!", "numeric-child-read"),
        ]
        for fn_header in ("partial def lowerFormula ", "private def joinReaderPieces "):
            at = source.index(fn_header)
            body_at = source.index("\n", at) + 1
            for snippet, expected_cat in cases:
                with self.subTest(function=fn_header.strip(), snippet=snippet):
                    mutated = source[:body_at] + f"  {snippet}\n" + source[body_at:]
                    report = lint_source(mutated, exemptions)
                    self.assertEqual(
                        [v.category for v in report.violations],
                        [expected_cat],
                        format_report(report, DEFAULT_TARGET, verbose=True),
                    )

    def test_proof_sentences_and_justifications_have_zero_violations(self) -> None:
        """The functions that write proof sentences and justifications have zero violations."""
        report = lint_file(DEFAULT_TARGET, DEFAULT_CENSUS)
        proof_fns = {
            "isProseStructuredTerm",
            "collectTermInlinesCore",
            "lowerDefineTerm",
            "lowerSubstitutionPair",
            "findNestedBlock?",
            "splitSentenceSteps",
            "buildProofSteps",
            "justificationOfSyntax",
            "extractedToInlines",
            "renderBlockItems",
        }
        hits = [v for v in report.violations if v.function in proof_fns]
        # Also verify no proof-sentence cases remain in collectSentenceInlinesCore.
        src_lines = DEFAULT_TARGET.read_text(encoding="utf-8").splitlines()
        proof_only_markers = (
            "``Arta.claimHead",
            "``Arta.chainStep",
            "``Arta.supposeContradiction",
            "``Arta.statedMotive",
            "``Arta.definePropertiesSentence",
            "``Arta.chooseSentence",
            "``Arta.inductionSentence",
            "``Arta.ranging",
            "``Arta.letDefinition",
        )
        remaining_proof_cases = [
            f"L{i}: {ln.strip()}"
            for i, ln in enumerate(src_lines, 1)
            if any(m in ln for m in proof_only_markers)
        ]
        self.assertEqual(
            hits,
            [],
            f"Proof sentences and justifications still have {len(hits)} lint violation lines:\n"
            + "\n".join(f"  L{v.line} [{v.category}] ({v.function}): {v.source_line}" for v in hits),
        )
        self.assertEqual(
            remaining_proof_cases,
            [],
            f"Proof-sentence syntax cases still present in RenderDocument.lean: {remaining_proof_cases!r}",
        )

    def test_statements_definitions_and_binders_have_zero_violations(self) -> None:
        """The functions that write statements, definitions, binders and carriers have zero violations."""
        report = lint_file(DEFAULT_TARGET, DEFAULT_CENSUS)
        statement_fns = {
            "declaredOp?",
            "lowerUnfencedPattern",
            "patternTokensWithSpans",
            "lowerPatternHoles",
            "lowerCarrier",
            "lowerBinderGroup",
            "collectSentenceInlinesCore",
            "extractAttrMeta",
            "splitCommandIn",
            "extractResultHeader",
            "preambleBinderNames",
            "buildResultElement",
            "buildOtherDeclElement",
        }
        hits = [v for v in report.violations if v.function in statement_fns]
        # Also verify buildDocument has no positional reads of a `namespace`.
        ns_hits = [
            v
            for v in report.violations
            if v.function == "buildDocument" and ("firstNamespace" in v.source_line or "inner[1].isIdent" in v.source_line)
        ]
        pat_hits = [v for v in report.violations if v.category == "pattern-child-read"]
        self.assertEqual(
            hits + ns_hits,
            [],
            f"Statements, definitions and binders still have {len(hits) + len(ns_hits)} lint violation lines:\n"
            + "\n".join(
                f"  L{v.line} [{v.category}] ({v.function}): {v.source_line}"
                for v in (hits + ns_hits)
            ),
        )
        self.assertEqual(
            pat_hits,
            [],
            "Pattern-match respellings of child reads:\n"
            + "\n".join(f"  L{v.line} ({v.function}): {v.source_line}" for v in pat_hits),
        )

    def test_commands_and_header_have_zero_violations(self) -> None:
        """The functions that write a file's header and commands have zero violations, and no unexempt lines remain."""
        report = lint_file(DEFAULT_TARGET, DEFAULT_CENSUS)
        command_fns = {
            "classifySnapshot",
            "buildDocument",
        }
        hits = [v for v in report.violations if v.function in command_fns]
        pat_hits = [v for v in report.violations if v.category == "pattern-child-read"]
        parser_hits = [v for v in report.violations if v.category == "parser-call"]
        self.assertEqual(
            hits,
            [],
            f"The header and commands still have {len(hits)} lint violation lines:\n"
            + "\n".join(f"  L{v.line} [{v.category}] ({v.function}): {v.source_line}" for v in hits),
        )
        self.assertEqual(
            parser_hits,
            [],
            f"Unexempt parser calls remain in RenderDocument.lean:\n"
            + "\n".join(f"  L{v.line} ({v.function}): {v.source_line}" for v in parser_hits),
        )
        self.assertEqual(
            pat_hits,
            [],
            "Pattern-match respellings of child reads:\n"
            + "\n".join(f"  L{v.line} ({v.function}): {v.source_line}" for v in pat_hits),
        )
        self.assertEqual(
            report.violations,
            (),
            format_report(report, DEFAULT_TARGET, verbose=True),
        )

    def test_sentence_parts_has_no_unexempt_positional_reads(self) -> None:
        """SentenceParts.lean has zero unexempt positional syntax reads or parser calls."""
        report = lint_sentence_parts(SENTENCE_PARTS_TARGET, DEFAULT_CENSUS)
        self.assertEqual(
            report.violations,
            (),
            format_report(report, SENTENCE_PARTS_TARGET, verbose=True),
        )

    def test_render_document_writer_has_no_unexempt_reads_or_parser_calls(self) -> None:
        """The lint passes on the writer with only tryParseCommentFormula, origBounds?, and lowerFormula exempt."""
        report = lint_file(DEFAULT_TARGET, DEFAULT_CENSUS)
        exempt_by_fn: dict[str, int] = {}
        for e in report.exempt:
            exempt_by_fn[e.function] = exempt_by_fn.get(e.function, 0) + 1
        self.assertEqual(
            exempt_by_fn,
            {"tryParseCommentFormula": 13, "origBounds?": 1, "lowerFormula": 4},
            f"expected only tryParseCommentFormula (13), origBounds? (1), and lowerFormula (4: three lowering calls and the read of a field's kind) exempt, got {exempt_by_fn!r}",
        )
        self.assertEqual(
            report.violations,
            (),
            format_report(report, DEFAULT_TARGET, verbose=True),
        )

    def test_formatter_sensitive_kinds_assigned_only_by_exact_syntax_kind(self) -> None:
        """Formatter-sensitive FormulaNodeKinds must be assigned only by exact Lean syntax kinds (no `last ==` / `.startsWith` / `.contains` / `.str _ s` heuristics). `bigOperator` alone is decided by the tokens of the parsed notation, outside `classifyCompoundKind`."""
        src = DEFAULT_TARGET.read_text(encoding="utf-8")
        lines = src.splitlines()
        in_classify = False
        bad_lines: list[str] = []
        for i, ln in enumerate(lines, 1):
            if ln.startswith("private def classifyCompoundKind") or ln.startswith("def classifyCompoundKind"):
                in_classify = True
            elif in_classify and (ln.startswith("private def ") or ln.startswith("def ") or ln.startswith("partial def ")):
                in_classify = False
            if in_classify:
                if any(tok in ln for tok in ("let last :=", "last ==", "last.startsWith", "last.contains", "last.endsWith", ".str _ s")):
                    bad_lines.append(f"L{i}: {ln.strip()}")
            if "def isNonCoreSlashKind" in ln:
                bad_lines.append(f"L{i}: {ln.strip()}")
        self.assertEqual(
            bad_lines,
            [],
            "Formatter-sensitive FormulaNodeKinds are assigned by last-component/substring heuristics:\n"
            + "\n".join(bad_lines),
        )


if __name__ == "__main__":
    unittest.main()

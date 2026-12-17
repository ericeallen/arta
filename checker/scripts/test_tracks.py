"""The two-track block, its rendering and its copies. Run from checker/; no build is needed."""
from __future__ import annotations

import contextlib
import io
from pathlib import Path, PurePosixPath
import random
import re
import tempfile
import unittest
from unittest import mock

from scripts import tracks
from scripts.tracks import BEGIN, END, Command, EngineCommand, MainWarning, Paragraph, Prose, Target

WARNING = "Arta Lean is for cooperative authors. Checking an author file runs its Lean code. Use only files you trust."
MAIN = ('def usages : List (String × String) :=\n  [("check", "check FILE [--theorem T | --not-a-book] [--json]")]\n\n'
        'def warning : String :=\n  "Arta Lean is for cooperative authors. Checking an author file runs its Lean code. " ++\n'
        '  "Use only files you trust."\n\n'
        'def usage : String := "For its supported statements use arta check PAGE --theorem T --export FILE."\n')
HELP = ("usage: arta-lean check FILE [--not-a-book] [--json] [--junk=report|fail] [--prose-strict]\n"
        "       arta-lean check FILE --theorem T [--json]\n"
        "       arta-lean new FILE [--theorem T]\n"
        "Use -- before a path beginning with '-'. See checker/README.md.\n\n" + WARNING + "\n"
        "For its supported statements use arta check PAGE --theorem T --export FILE.\n")
NESTED = Target(PurePosixPath("checker/README.md"), True)
SHIPPED = Target(PurePosixPath("plugins/arta/skills/arta-lean/SKILL.md"), False)


def readme_block() -> str:
    """The block as the repository's README holds it."""
    readme = tracks.read(tracks.SOURCE)
    start, stop = tracks.region(readme, str(tracks.SOURCE))
    return readme[start:stop]


def document(inner: str = "") -> str:
    return f"# Title\n\n{BEGIN}\n{inner}{END}\n\nAfter.\n"


class Segments(unittest.TestCase):
    def test_a_command_word_outside_the_set_is_refused(self) -> None:
        Command(("check", "FILE", "--junk=report", "a_b.c/d:e,f+g@h%i"))
        for word in ('"FILE"', "'FILE'", "FI LE", "$FILE", "a`b", "", "FILE x", "FILE x", "a;b", "a&b",
                     "a|b", "a>b", "~/x", "a*", "a\\b", "café", "a#b", "(a)"):
            with self.subTest(word=word), self.assertRaises(ValueError):
                Command(("check", word))
        with self.assertRaises(ValueError):
            Command(())

    def test_prose_with_a_forbidden_character_is_refused(self) -> None:
        Prose("Arta has two tracks, it's **bold**; (yes)? no! a-b: c.\nNext line.\n   Three spaces.")
        for text in ("a ` b", "a & b", "a &#45; b", "a < b", "a > b", "a ~ b", "café", "a b", "a b",
                     "a\rb", "a\tb", "x\n    code", "x\n\tcode", "    code", "run arta-lean now", "run ./ARTA-LEAN now",
                     "a # b", "[x](y)", "a \\ b", "a $ b", "a | b", "a _b_", 'a "b"', "a = b", "a\x00b"):
            with self.subTest(text=text), self.assertRaises(ValueError):
                Prose(text)

    def test_adjacent_prose_cannot_spell_what_each_alone_may_not(self) -> None:
        for paragraph, warning in ((Paragraph("", (Prose("run arta"), Prose("-lean"))), WARNING),
                                   (Paragraph("", (MainWarning(), Prose("lean now."))), "Use arta-"),
                                   (Paragraph("", (Prose("Note: "), MainWarning())), "Use a &#45; b.")):
            with self.subTest(paragraph=paragraph, warning=warning), self.assertRaises(ValueError):
                tracks.render((paragraph,), warning)

    def test_a_word_that_could_start_a_block_is_refused(self) -> None:
        for text in ("a - b", "a ** b", "a * b", "see 1. here", "see 2) here", "a --- b", "a ... b"):
            with self.subTest(text=text), self.assertRaises(ValueError):
                tracks.render((Paragraph("", (Prose(text),)),), WARNING)

    def test_two_code_spans_need_prose_between_them(self) -> None:
        with self.assertRaises(ValueError):
            tracks.render((Paragraph("", (Command(("check", "FILE")), EngineCommand())),), WARNING)
        tracks.render((Paragraph("", (Command(("check", "FILE")), Prose(" or "), EngineCommand())),), WARNING)

    def test_paragraphs_and_list_items_are_separated_as_markdown_reads_them(self) -> None:
        block = (Paragraph("", (Prose("One."),)), Paragraph("- ", (Prose("Two."),)), Paragraph("- ", (Prose("Three."),)),
                 Paragraph("", (Prose("Four."),)))
        self.assertEqual(tracks.render(block, WARNING), "One.\n\n- Two.\n- Three.\n\nFour.\n")

    def test_filling_keeps_every_word_and_breaks_no_code_span(self) -> None:
        generator = random.Random(629)
        vocabulary = ("a", "proof", "theorem,", "Axler.", "**Arta", "Lean**", "it's", "(see", "below)", "x" * 130)
        for _ in range(300):
            segments: list[tracks.Segment] = []
            for index in range(generator.randint(1, 8)):
                if index % 2:
                    segments.append(generator.choice((EngineCommand(), Command(tuple(
                        generator.choice(("check", "FILE", "--theorem", "T", "--json", "y" * 120))
                        for _ in range(generator.randint(1, 5)))))))
                else:
                    words = [generator.choice(vocabulary) for _ in range(generator.randint(1, 40))]
                    segments.append(generator.choice((Prose(" " + " ".join(words) + " "), MainWarning())))
            paragraph = generator.choice((Paragraph("", tuple(segments)), Paragraph("- ", tuple(segments))))
            lead = paragraph.lead
            with self.subTest(paragraph=paragraph):
                lines = tracks.render((paragraph,), WARNING).removesuffix("\n").split("\n")
                spans = [" ".join(segment.words if isinstance(segment, Command) else tracks.ENGINE_WORDS)
                         for segment in segments if not isinstance(segment, (Prose, MainWarning))]
                expected = "".join(segment.text if isinstance(segment, Prose) else WARNING
                                   if isinstance(segment, MainWarning) else f"`{spans.pop(0)}`" for segment in segments)
                self.assertTrue(lines[0].startswith(lead))
                self.assertTrue(all(line.startswith(" " * len(lead)) for line in lines[1:]))
                self.assertEqual(" ".join(" ".join(lines)[len(lead):].split()), " ".join(expected.split()))
                self.assertTrue(all(line.count("`") % 2 == 0 for line in lines), lines)
                # A line runs past the width only when it holds one word or span that alone does.
                self.assertTrue(all(len(line) <= tracks.WIDTH or len(re.findall(r"(?:`[^`]*`|[^\s`])+", line[len(lead):])) == 1
                                    for line in lines), lines)


class CommandWording(unittest.TestCase):
    def test_the_warning_is_read_from_its_string_literals(self) -> None:
        self.assertEqual(tracks.lean_string(MAIN, "warning"), WARNING)
        with self.assertRaises(ValueError):
            tracks.lean_string(MAIN, "absent")

    # Lean skips the comment after ++ and reads the whole warning. The old reader stopped
    # at that comment. The reader must refuse each unsupported body below.
    NOT_LITERALS: tuple[tuple[str, str], ...] = (
        ('authors. Checking an author file runs its Lean code. " ++\n',
         'authors. Checking an author file runs its Lean code. " ++ -- note\n'),
        ('runs its Lean code. " ++\n', 'runs its Lean code. " ++ /- note -/\n'),
        ('runs its Lean code. " ++\n', 'runs its Lean code. "\n'),
        ('  "Use only files you trust."\n', '  "Use only files you trust." ++\n'),
        ('  "Use only files you trust."\n', '  "Use only files you trust." ++ suffix\n'),
        ('  "Use only files you trust."\n', '  "Use only files you trust.\\n"\n'),
        ('def warning : String :=\n', 'def warning : String := -- the warning\n'),
    )

    def test_a_body_that_is_not_only_string_literals_is_refused(self) -> None:
        for old, new in self.NOT_LITERALS:
            self.assertIn(old, MAIN)
            with self.subTest(new=new), self.assertRaises(ValueError):
                tracks.lean_string(MAIN.replace(old, new, 1), "warning")

    def test_the_body_ends_at_the_first_line_that_is_not_indented(self) -> None:
        source = MAIN.replace('trust."\n\n', 'trust."\n-- after the definition\n', 1)
        self.assertEqual(tracks.lean_string(source, "warning"), WARNING)
        twice = MAIN + 'def warning : String :=\n  "Another."\n'
        with self.assertRaises(ValueError):
            tracks.lean_string(twice, "warning")

    def test_the_help_must_print_the_warning_and_the_engine_command(self) -> None:
        self.assertEqual(tracks.command_problems(tracks.BLOCK, MAIN, HELP), [])
        self.assertEqual(len(tracks.command_problems(tracks.BLOCK, MAIN.replace("Use only", "Run only"), HELP)), 1)
        self.assertEqual(len(tracks.command_problems(tracks.BLOCK, MAIN, HELP.replace("--export", "--proof"))), 1)
        self.assertEqual(len(tracks.command_problems(tracks.BLOCK, MAIN, HELP.replace("Use only", "Run only"))), 1)

    def test_the_block_must_show_the_warning_and_the_engine_command(self) -> None:
        bare = (Paragraph("", (Command(("check", "FILE")), Prose("."))),)
        self.assertEqual(len(tracks.command_problems(bare, MAIN, HELP)), 2)

    def test_a_command_no_usage_line_admits_is_a_problem(self) -> None:
        for arguments in (("verify", "FILE", "--theorem", "T"), ("check", "FILE", "--theorem", "T", "--junk=report"),
                          ("check", "FILE", "--json", "--theorem", "T"), ("check",)):
            block = (*tracks.BLOCK, Paragraph("", (Prose("Or "), Command(arguments), Prose("."))))
            with self.subTest(arguments=arguments):
                problems = tracks.command_problems(block, MAIN, HELP)
                self.assertEqual(len(problems), 1)
                self.assertIn(" ".join(("arta-lean", *arguments)), problems[0])


class Usage(unittest.TestCase):
    CHECK = "arta-lean check FILE [--not-a-book] [--json] [--junk=report|fail] [--prose-strict]"
    INDEXED = "arta-lean check FILE --theorem T [--json]"

    def admitted(self, command: str) -> bool:
        return any(tracks.instance_of(command.split(), form) for form in (self.CHECK, self.INDEXED))

    def test_a_command_is_an_instance_of_a_usage_line(self) -> None:
        for command in ("arta-lean check FILE", "arta-lean check FILE --theorem T", "arta-lean check FILE --json",
                        "arta-lean check FILE --theorem T --json",
                        "arta-lean check FILE --not-a-book --junk=fail --prose-strict"):
            with self.subTest(command=command):
                self.assertTrue(self.admitted(command))
        for command in ("arta-lean check", "arta-lean check FILE --theorem", "arta-lean check FILE --theorem T --not-a-book",
                        "arta-lean check FILE --theorem T --junk=report", "arta-lean check FILE --theorem T --prose-strict",
                        "arta-lean check FILE --json --theorem T", "arta-lean check FILE --junk=report|fail",
                        "arta-lean verify FILE"):
            with self.subTest(command=command):
                self.assertFalse(self.admitted(command))

    def test_top_level_alternatives(self) -> None:
        form = "arta-lean dev scope [--json] MODULE | arta-lean dev scope --core"
        self.assertTrue(tracks.instance_of("arta-lean dev scope --core".split(), form))
        self.assertTrue(tracks.instance_of("arta-lean dev scope --json MODULE".split(), form))
        self.assertFalse(tracks.instance_of("arta-lean dev scope --core MODULE".split(), form))

    def test_malformed_usage_is_refused(self) -> None:
        for form in ("arta-lean check [FILE", "arta-lean check FILE]"):
            with self.subTest(form=form), self.assertRaises(ValueError):
                tracks.usage_pattern(form)

    def test_usage_lines_are_read_from_the_help(self) -> None:
        self.assertEqual(tracks.usage_forms(HELP), [self.CHECK, self.INDEXED, "arta-lean new FILE [--theorem T]"])
        with self.assertRaises(ValueError):
            tracks.usage_forms("Arta Lean\n")


class Splicing(unittest.TestCase):
    def test_malformed_markers_are_refused(self) -> None:
        for text in (document("x\n") + BEGIN + "\n", "no markers\n", f"{END}\n{BEGIN}\n", f"text {BEGIN}\nx\n{END}\n"):
            with self.subTest(text=text), self.assertRaises(ValueError):
                tracks.region(text, "test")

    def test_copy_links_back_relative_to_its_own_directory(self) -> None:
        copy = tracks.copy_for(NESTED, "Block.\n")
        self.assertTrue(copy.startswith("Block.\n"))
        self.assertIn("(../README.md#arta-lean-and-the-arta-engine)", copy)
        root = Target(PurePosixPath("CONTRIBUTING.md"), True)
        self.assertIn("(README.md#arta-lean-and-the-arta-engine)", tracks.copy_for(root, "Block.\n"))
        self.assertEqual(tracks.copy_for(SHIPPED, "Block.\n"), "Block.\n")

    def test_splicing_replaces_only_the_copy_and_is_idempotent(self) -> None:
        once = tracks.spliced(document("old words\n"), NESTED, "Block.\n")
        self.assertTrue(once.startswith(f"# Title\n\n{BEGIN}\nBlock.\n"))
        self.assertTrue(once.endswith(f"{END}\n\nAfter.\n"))
        self.assertEqual(tracks.spliced(once, NESTED, "Block.\n"), once)


class Repository(unittest.TestCase):
    """The rendering needs no build; `python3 -m scripts.tracks` also compares the built command's help."""

    def test_the_readme_and_every_copy_hold_the_rendering(self) -> None:
        rendering = tracks.render(tracks.BLOCK, tracks.lean_string(tracks.read(tracks.COMMAND), "warning"))
        for target in tracks.HOLDERS:
            with self.subTest(target=str(target.path)):
                current = tracks.read(target.path)
                self.assertEqual(tracks.spliced(current, target, rendering), current)

    def test_the_block_commands_are_admitted_by_the_usage_lines_of_the_source(self) -> None:
        # The usage lines as ArtaMain.lean writes them, so this holds without a build.
        source = tracks.read(tracks.COMMAND)
        forms = ["arta-lean " + form for form in re.findall(r'\("(?:check|new)", "([^"]*)"\)', source)]
        for command in tracks.commands(tracks.BLOCK):
            with self.subTest(command=command):
                self.assertTrue(any(tracks.instance_of(command.words, form) for form in forms))


class Tree(unittest.TestCase):
    """A whole repository in a temporary directory, checked as `python3 -m scripts.tracks` checks
    the real one, with a stand-in for the built command that prints `help`. Its README holds the
    real README's block, so each edit below is a hand edit to the block as readers see it."""

    def setUp(self) -> None:
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        block = readme_block()
        self.write(tracks.SOURCE, f"# Arta\n\n{BEGIN}\n{block}{END}\n")
        self.write(tracks.COMMAND, MAIN)
        for target in tracks.TARGETS:
            self.write(target.path, f"# Copy\n\n{BEGIN}\n{tracks.copy_for(target, block)}{END}\n")
        self.help(HELP)

    def write(self, path: PurePosixPath, text: str) -> None:
        file = self.root / path
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_bytes(text.encode("utf-8"))

    def text(self, path: PurePosixPath) -> str:
        return (self.root / path).read_bytes().decode("utf-8")

    def help(self, text: str, status: int = 0) -> None:
        self.write(PurePosixPath("checker/help.txt"), text)
        self.write(PurePosixPath("checker/arta-lean"),
                   f'#!/bin/sh\n[ "$1" = --help ] || exit 9\ncat "$(dirname "$0")/help.txt"\nexit {status}\n')
        (self.root / "checker/arta-lean").chmod(0o755)

    def run_main(self, *argv: str) -> tuple[int, str]:
        errors = io.StringIO()
        with mock.patch.object(tracks, "ROOT", self.root), contextlib.redirect_stderr(errors), \
                contextlib.redirect_stdout(io.StringIO()):
            status = tracks.main(list(argv))
        return status, errors.getvalue()

    def edit(self, path: PurePosixPath, old: str, new: str) -> None:
        text = self.text(path)
        self.assertIn(old, text)
        self.write(path, text.replace(old, new, 1))

    def edit_everywhere(self, old: str, new: str) -> None:
        """The same hand edit to the README's block and to every copy, so the copies agree."""
        for path in (tracks.SOURCE, *(target.path for target in tracks.TARGETS)):
            self.edit(path, old, new)

    def test_a_faithful_tree_passes(self) -> None:
        self.assertEqual(self.run_main(), (0, ""))

    INDEXED = "`arta-lean check FILE --theorem T`"
    END_OF_BLOCK = "It does not read written proofs yet.\n"
    # These hand edits are made identically to the block in every copy.
    # An earlier version of the check passed each case.
    HAND_EDITS: tuple[tuple[str, str], ...] = (
        # A triple-backtick inline span wrapped across a line, hiding --junk=report.
        (INDEXED, "```arta-lean check FILE --theorem T\n  --junk=report```"),
        # Indented code inside a block quote.
        (END_OF_BLOCK, END_OF_BLOCK + '\n>     arta"-lean" verify FILE\n'),
        # The program named in prose through a character entity.
        ("`arta-lean check FILE`.", "`arta-lean check FILE` (or arta&#45;lean verify FILE)."),
        # A no-break space, which the shell keeps inside a word.
        (INDEXED, "`arta-lean check FILE --theorem T`"),
        # A line separator, which the shell keeps inside a word, in a fenced block.
        (END_OF_BLOCK, END_OF_BLOCK + "\n```sh\narta-lean check FILE --theorem T --junk=report\n```\n"),
        (INDEXED, '`"./arta-lean" verify FILE --theorem T`'),
        (INDEXED, '`"./arta-lean" check FILE --theorem T --junk=report`'),
        (INDEXED, "`true&&arta-lean verify FILE --theorem T`"),
        (INDEXED, '`arta-lean "check"FILE --theorem T`'),
        (INDEXED, "`arta-lean check FILE --theorem T >/dev/null --junk=report`"),
        (INDEXED, "\n\n  ```sh\n  ./arta-\\\n  lean verify FILE\n  ```\n\n  "),
        (INDEXED, "`$(printf '%s-%s' arta lean) verify FILE`"),
        (INDEXED, "`arta-lean check FILE &&`"),
        (INDEXED, "`X=1 arta-lean verify FILE`"),
        (INDEXED, "`sh -c 'arta-lean verify FILE'`"),
        (INDEXED, "\n\n      $(printf '%s-%s' arta lean) verify FILE\n\n  "),
        (INDEXED, "<code>$(printf '%s-%s' arta lean) verify FILE</code>"),
        (INDEXED, '`arta-lean check "FILE" --theorem T`'),
        ("been reviewed,", "been reviewed &amp; kept,"),
        ("been reviewed,", "been reviewed ~ kept,"),
        ("been reviewed,", "been reviewed, "),
    )

    def test_a_hand_edit_to_the_block_fails_even_in_every_copy(self) -> None:
        for old, new in self.HAND_EDITS:
            with self.subTest(new=new):
                self.setUp()
                self.edit_everywhere(old, new)
                status, errors = self.run_main()
                self.assertEqual(status, 1)
                self.assertIn(str(tracks.SOURCE), errors)

    def test_a_changed_byte_in_any_copy_fails(self) -> None:
        for target in tracks.TARGETS:
            with self.subTest(target=str(target.path)):
                self.setUp()
                self.edit(target.path, "reviewed", "reviewex")
                status, errors = self.run_main()
                self.assertEqual(status, 1)
                self.assertIn(str(target.path), errors)
                self.assertEqual(errors.count("differs"), 1)

    def test_crlf_in_one_copy_is_a_difference(self) -> None:
        target = tracks.TARGETS[1].path
        self.write(target, self.text(target).replace("\n", "\r\n"))
        status, errors = self.run_main()
        self.assertEqual(status, 1)
        self.assertIn(str(target), errors)

    def test_write_writes_the_readme_and_every_copy(self) -> None:
        for path in (tracks.SOURCE, *(target.path for target in tracks.TARGETS)):
            self.edit(path, "reviewed", "kept")
        self.assertEqual(self.run_main("--write")[0], 0)
        self.assertEqual(self.run_main(), (0, ""))
        self.assertIn(f"{BEGIN}\n{readme_block()}{END}", self.text(tracks.SOURCE))

    def test_write_refuses_a_warning_it_cannot_read_whole(self) -> None:
        # Lean skips the comment after ++ and reads the whole warning. The old reader stopped
        # at the comment, so --write dropped "Use only files you trust." from all six blocks.
        before = {path: self.text(path) for path in (tracks.SOURCE, *(target.path for target in tracks.TARGETS))}
        self.edit(tracks.COMMAND, 'code. " ++\n', 'code. " ++ -- note\n')
        status, errors = self.run_main("--write")
        self.assertEqual(status, 1)
        self.assertIn(str(tracks.COMMAND), errors)
        self.assertEqual({path: self.text(path) for path in before}, before)

    def test_a_command_no_usage_line_admits_fails(self) -> None:
        block = (*tracks.BLOCK, Paragraph("", (Prose("Or "), Command(("verify", "FILE", "--theorem", "T")), Prose("."))))
        with mock.patch.object(tracks, "BLOCK", block):
            self.assertEqual(self.run_main("--write")[0], 0)
            status, errors = self.run_main()
        self.assertEqual(status, 1)
        self.assertIn("arta-lean verify FILE --theorem T", errors)

    def test_an_engine_command_left_only_in_a_comment_fails(self) -> None:
        self.write(tracks.COMMAND, MAIN.replace("--export FILE.", "--proof FILE.")
                   + "-- formerly: arta check PAGE --theorem T --export FILE\n")
        self.help(HELP.replace("--export FILE.", "--proof FILE."))
        status, errors = self.run_main()
        self.assertEqual(status, 1)
        self.assertIn("arta check PAGE --theorem T --export FILE", errors)

    def test_a_command_that_cannot_print_its_help_fails(self) -> None:
        self.help("", status=3)
        status, errors = self.run_main()
        self.assertEqual(status, 1)
        self.assertIn("--help", errors)


if __name__ == "__main__":
    unittest.main()

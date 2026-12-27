"""Controls for external chunks: the chunk kind and its provenance, a chunk that overlaps the library a
book transcribes, what a chunk may register and set up, and the reader's consent, the refusal without it
and the disclosures with it.

Run from checker/ after building ArtaReader, the chunks Logic, Naturals and Calculation of
ArtaReader.Almanac, and arta-lean:
    python3 -m unittest -v scripts.test_external_chunks
"""
from __future__ import annotations

import itertools
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from ArtaCore.Input.check_corpus import git_environment
from ArtaCore.processes import run
from scripts.external_manifest import init_external_workspace
from scripts.test_checked_file_name import NamedFilesWorkspace, library, run_in

CHECKER = Path(__file__).resolve().parents[1]
CHECKER_LIB = (CHECKER / ".lake" / "build" / "lib" / "lean").resolve()
TOOL = (CHECKER / "arta-lean").resolve()
ARTA_BIN = (CHECKER / ".lake" / "build" / "bin" / "arta-lean").resolve()
BOOK = {"frontend": "passed", "validation": "passed", "scope": "passed"}


def _link_arta_reader_overlay(checker_lib: Path, overlay_lib: Path) -> None:
    """Symlinks ArtaReader.* into overlay_lib while allowing a forged Almanac .olean to live in
    overlay_lib. A check refuses such a mixed library."""
    overlay_lib.mkdir(parents=True, exist_ok=True)
    for item in checker_lib.iterdir():
        if item.name == "ArtaReader":
            continue
        if item.name.startswith("ArtaReader.") or item.suffix == ".dylib":
            (overlay_lib / item.name).symlink_to(item)
    src_reader = checker_lib / "ArtaReader"
    dst_reader = overlay_lib / "ArtaReader"
    dst_reader.mkdir(parents=True, exist_ok=True)
    for item in src_reader.iterdir():
        if item.name == "Almanac":
            continue
        (dst_reader / item.name).symlink_to(item)
    dst_almanac = dst_reader / "Almanac"
    dst_almanac.mkdir(parents=True, exist_ok=True)
    src_almanac = src_reader / "Almanac"
    if src_almanac.is_dir():
        for item in src_almanac.iterdir():
            (dst_almanac / item.name).symlink_to(item)


def _copy_arta_reader_tree(checker_lib: Path, copy_lib: Path) -> None:
    """Create a real-file copy of ArtaReader .olean/.dylib artifacts (no symlinks)."""
    copy_lib.mkdir(parents=True, exist_ok=True)
    for item in checker_lib.iterdir():
        if item.name == "ArtaReader":
            continue
        if item.is_file() and (
            item.name.startswith("ArtaReader.olean")
            or (item.name.startswith("arta_ArtaReader") and item.suffix == ".dylib")
        ):
            shutil.copy2(item, copy_lib / item.name)
    src_reader = checker_lib / "ArtaReader"
    dst_reader = copy_lib / "ArtaReader"
    for dirpath, _dirnames, filenames in os.walk(src_reader):
        rel = Path(dirpath).relative_to(src_reader)
        target_dir = dst_reader / rel
        target_dir.mkdir(parents=True, exist_ok=True)
        for filename in filenames:
            if ".olean" in filename and not filename.endswith(".hash"):
                shutil.copy2(Path(dirpath) / filename, target_dir / filename)


def _run_lean(
    lean_path_prefix: list[Path],
    *args: str,
    cwd: Path | None = None,
    extra_env: dict[str, str] | None = None,
) -> subprocess.CompletedProcess[str]:
    env = git_environment()
    if extra_env:
        env.update(extra_env)
    prefix = os.pathsep.join(str(p) for p in lean_path_prefix)
    run_cwd = str(cwd) if cwd is not None else str(CHECKER)
    return run(
        [
            "lake",
            "env",
            "sh",
            "-c",
            'pref="$1"; run_cwd="$2"; shift 2; '
            'if [ -n "$pref" ]; then export LEAN_PATH="$pref${LEAN_PATH:+:$LEAN_PATH}"; fi; '
            'cd "$run_cwd" && exec lean "$@"',
            "_",
            prefix,
            run_cwd,
            *args,
        ],
        cwd=CHECKER,
        env=env,
        text=True,
        capture_output=True,
    )


def _compile_module(
    src_dir: Path,
    out_lib: Path,
    rel_source: str,
    rel_olean: str,
    lean_path_prefix: list[Path] | None = None,
    *extra_args: str,
    extra_env: dict[str, str] | None = None,
) -> None:
    source_path = src_dir / rel_source
    olean_path = out_lib / rel_olean
    olean_path.parent.mkdir(parents=True, exist_ok=True)
    prefix = lean_path_prefix if lean_path_prefix is not None else [out_lib]
    proc = _run_lean(
        prefix,
        "-DautoImplicit=false",
        "-DwarningAsError=true",
        *extra_args,
        "-R",
        str(src_dir),
        "-o",
        str(olean_path),
        str(source_path),
        extra_env=extra_env,
    )
    if proc.returncode != 0:
        raise AssertionError(
            f"failed to compile {rel_source} (exit {proc.returncode}):\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )


def _unseen_by_the_build(book: str) -> str:
    """`book` with what stands above its `arta_book` hidden from the build, which refuses a theorem or
    an instance there. So a test has the built module that a release before v0.4.3 made of the book.
    `check` refuses `#guard_msgs` in a book as well."""
    assert book.count("\narta_book") == 1, book
    return book.replace("\narta_book", "\n#guard_msgs (drop error) in\narta_book")


def _beside(ws_dir: Path, lib_dir: Path, module: str) -> str:
    """A group that loads `module`, which holds no book, and then an accepted book, `Plain`.

    `dev scope` fails for a module that selects no book. A run that names this group loads `module`
    beside the books it judges, and still passes if they do."""
    group = "Beside" + module.replace(".", "")
    (ws_dir / group).mkdir()
    (ws_dir / group / "Plain.lean").write_text(
        f"""import ArtaReader
namespace {group}
arta_book
Lemma same
  0 = 0
Proof
  Then 0 = 0, as desired
    := rfl
end {group}
"""
    )
    _compile_module(ws_dir, lib_dir, f"{group}/Plain.lean", f"{group}/Plain.olean")
    (ws_dir / f"{group}.lean").write_text(f"import {module}\nimport {group}.Plain\n")
    _compile_module(ws_dir, lib_dir, f"{group}.lean", f"{group}.olean")
    return group


def _run_tool(ws_dir: Path, *args: str) -> subprocess.CompletedProcess[str]:
    return run(
        [str(TOOL), *args],
        cwd=ws_dir,
        text=True,
        capture_output=True,
    )


def _run_installed_bin_forced(
    ws_dir: Path,
    forced_paths: list[Path],
    *args: str,
    extra_env: dict[str, str] | None = None,
) -> subprocess.CompletedProcess[str]:
    """Run the real installed `arta-lean` binary inside `lake env` in `ws_dir` with a forced
    LEAN_PATH prefix so forged .oleans are loaded ahead of the installation's."""
    env = git_environment()
    env["ARTA_LEAN_CALLER"] = str(ws_dir.resolve())
    if extra_env:
        env.update(extra_env)
    prefix = os.pathsep.join(str(p) for p in forced_paths)
    return run(
        [
            "lake",
            "env",
            "sh",
            "-c",
            'pref="$1"; shift; export LEAN_PATH="$pref${LEAN_PATH:+:$LEAN_PATH}"; exec "$@"',
            "_",
            prefix,
            str(ARTA_BIN),
            *args,
        ],
        cwd=ws_dir,
        env=env,
        text=True,
        capture_output=True,
    )


# The commands that read a book's file. Consent changes nothing where no chunk is loaded.
_FILE_COMMANDS = (
    ("check", "--json"), ("check", "--json", "--trust-chunks", "OverlayBook,CopyBook"), ("dev", "certify", "--json"))


def _parse_json_lines(stdout: str) -> list[dict[str, object]]:
    return [json.loads(line) for line in stdout.splitlines() if line.strip()]


class ExternalChunksCB1Tests(unittest.TestCase):
    """Controls of the chunk kind and its provenance, the overlap refusal, the guard on a direct
    projection, the setup policy of an external chunk checked alone, and the declarations that are
    refused against the tags that are inert."""

    def _assert_never_loaded(
        self, ws_dir: Path, forced: list[Path], module: str, *commands: tuple[str, ...], book: Path,
        extra_env: dict[str, str] | None = None,
    ) -> None:
        """Each of `commands` on the file `book` finds its imports in the file's project, whatever search
        path is forced on it, and that project's checker has no such `module`."""
        missing = f"object file '{CHECKER_LIB / module.replace('.', '/')}.olean' of module {module} does not exist"
        for command in commands:
            with self.subTest(command=command, module=module):
                res = _run_installed_bin_forced(ws_dir, forced, *command, str(book), extra_env=extra_env)
                self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
                self.assertIn(missing, res.stdout + res.stderr)

    def test_c0_baseline_provenance_sanity(self) -> None:
        """The exact canonical root ArtaReader.olean and shipped Almanac descendants pass
        check, dev scope, unflagged dev certify, and direct verifyChunkProvenance."""
        logic_olean = CHECKER_LIB / "ArtaReader" / "Almanac" / "Logic.olean"
        self.assertTrue(
            logic_olean.is_file(),
            f"expected built shipped chunk {logic_olean}; build ArtaReader.Almanac.Logic first",
        )
        with tempfile.TemporaryDirectory() as tmp:
            ws_dir = Path(tmp).resolve() / "c0_ws"
            lib_dir = init_external_workspace(ws_dir, "c0Baseline")

            book_src = """import ArtaReader
import ArtaReader.Almanac.Logic

open Arta.Almanac.Sets

namespace PlainBaseline

arta_book

Lemma baseline_unique
  Let X be a set
  Let p : X → Prop
  Suppose ∃! x, p x
  Then ∃ x, p x
Proof
  By Arta.Almanac.Logic.unique_exists, ∃ x, p x, as desired
    := Arta.Almanac.Logic.unique_exists ‹∃! x, p x›

end PlainBaseline
"""
            book_path = ws_dir / "PlainBaseline.lean"
            book_path.write_text(book_src)

            check_res = _run_tool(ws_dir, "check", str(book_path), "--prose-strict", "--junk=fail", "--json")
            self.assertEqual(check_res.returncode, 0, check_res.stderr + check_res.stdout)
            record = json.loads(check_res.stdout)
            self.assertEqual(record["status"], "accepted", record)
            self.assertEqual(record["scope"], "book", record)
            self.assertEqual(record["stages"], BOOK, record)
            self.assertEqual(record["reasons"], [], record)

            _compile_module(ws_dir, lib_dir, "PlainBaseline.lean", "PlainBaseline.olean")
            scope_res = _run_tool(ws_dir, "dev", "scope", "--json", "PlainBaseline")
            self.assertEqual(scope_res.returncode, 0, scope_res.stderr + scope_res.stdout)
            self.assertEqual(_parse_json_lines(scope_res.stdout), [], scope_res.stdout)

            cert_res = _run_tool(ws_dir, "dev", "certify", "--json", str(book_path))
            self.assertEqual(cert_res.returncode, 0, cert_res.stderr + cert_res.stdout)
            cert_rows = _parse_json_lines(cert_res.stdout)
            summary_rows = [r for r in cert_rows if r.get("kind") == "summary"]
            self.assertEqual(len(summary_rows), 1, cert_rows)
            self.assertEqual(summary_rows[0]["error_count"], 0, summary_rows[0])

            # Standalone shipped Almanac chunk check.
            chunk_check = _run_tool(
                CHECKER,
                "check",
                str(CHECKER / "ArtaReader" / "Almanac" / "Logic.lean"),
                "--json",
            )
            self.assertEqual(chunk_check.returncode, 0, chunk_check.stderr + chunk_check.stdout)
            chunk_record = json.loads(chunk_check.stdout)
            self.assertEqual(chunk_record["status"], "accepted", chunk_record)
            self.assertEqual(chunk_record["scope"], "chunk, scope unchecked", chunk_record)
            self.assertEqual(chunk_record["stages"]["scope"], "unchecked", chunk_record)
            self.assertEqual(chunk_record["reasons"], [], chunk_record)

            # Direct Lean provenance check on PlainBaseline's environment, which pins the check of the root.
            probe_path = ws_dir / "C0ProvenanceProbe.lean"
            probe_path.write_text(
                """import PlainBaseline

open Lean Arta.Prerequisites

unsafe def main (args : List String) : IO UInt32 := do
  let [checkerLib] := args | throw <| IO.userError "expected checkerLib"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `PlainBaseline }] {} (loadExts := true)
  unless env.header.moduleNames.contains `ArtaReader do
    throw <| IO.userError "expected ArtaReader in moduleNames"
  unless env.header.moduleNames.contains `ArtaReader.Almanac.Logic do
    throw <| IO.userError "expected ArtaReader.Almanac.Logic in moduleNames"
  let errs ← verifyChunkProvenance env (some (System.FilePath.mk checkerLib))
  unless errs.isEmpty do
    throw <| IO.userError s!"unexpected provenance errors: {errs.map (·.message)}"
  return 0
"""
            )
            probe_res = _run_lean([lib_dir], "--run", str(probe_path), str(CHECKER_LIB), cwd=ws_dir)
            self.assertEqual(probe_res.returncode, 0, probe_res.stderr + probe_res.stdout)

    def test_c1_external_project_build_and_cross_import(self) -> None:
        """An external Lake project with cross-importing `arta_chunk external` chunks,
        arta_plumbing, @[junk_condition], scoped notation, and adaptor theorems builds natively
        with `lake build` and zero prepare.py symlinks."""
        with tempfile.TemporaryDirectory() as tmp:
            ws_dir = Path(tmp).resolve() / "c1_book"
            init_external_workspace(
                ws_dir,
                "myExternalBook",
                extra_toml="""
[[lean_lib]]
name = "MyBook.Chunks"
globs = ["MyBook.Chunks.+"]

[[lean_lib]]
name = "MyBook"
roots = ["MyBook.Chapter"]
""",
            )
            chunks_dir = ws_dir / "MyBook" / "Chunks"
            chunks_dir.mkdir(parents=True, exist_ok=True)

            (chunks_dir / "ChunkA.lean").write_text(
                """import ArtaReader

namespace MyBook.Chunks.ChunkA

arta_chunk external

scoped notation "plusZero " x:arg => x + 0

arta_plumbing "natural decision" instDecidableEqNat

@[junk_condition]
theorem add_zero_pos {n : Nat} (h : 0 < n) : 0 < n + 0 := h

theorem add_zero_law (n : Nat) : n + 0 = n := Nat.add_zero n

end MyBook.Chunks.ChunkA
"""
            )
            (chunks_dir / "ChunkB.lean").write_text(
                """import ArtaReader
import MyBook.Chunks.ChunkA

namespace MyBook.Chunks.ChunkB

arta_chunk external

open scoped MyBook.Chunks.ChunkA

theorem add_zero_twice (n : Nat) : plusZero (plusZero n) = n :=
  (MyBook.Chunks.ChunkA.add_zero_law (n + 0)).trans (MyBook.Chunks.ChunkA.add_zero_law n)

Theorem add_zero_wrapper
  Let n ∈ Nat
  Then n + 0 = n
Proof
  Then n + 0 = n, as desired
    := MyBook.Chunks.ChunkA.add_zero_law n

end MyBook.Chunks.ChunkB
"""
            )
            chapter_path = ws_dir / "MyBook" / "Chapter.lean"
            chapter_path.write_text(
                """import ArtaReader
import MyBook.Chunks.ChunkB

namespace MyBook.Chapter

open scoped MyBook.Chunks.ChunkA

arta_book

Lemma double_zero_right
  Let n ∈ Nat
  Then (n + 0) + 0 = n
Proof
  By MyBook.Chunks.ChunkB.add_zero_twice, (n + 0) + 0 = n, as desired
    := MyBook.Chunks.ChunkB.add_zero_twice n

end MyBook.Chapter
"""
            )

            build = run(
                ["lake", "build", "MyBook.Chunks", "MyBook.Chapter"],
                cwd=ws_dir,
                text=True,
                capture_output=True,
            )
            self.assertEqual(build.returncode, 0, build.stderr + build.stdout)
            self.assertFalse((ws_dir / "ArtaReader").exists())

            # Standalone external chunk checks report external chunk, scope unchecked (and
            # Prose.libraryLawClosings admits one-sentence library-law wrappers under --prose-strict).
            for chunk_rel in ("MyBook/Chunks/ChunkA.lean", "MyBook/Chunks/ChunkB.lean"):
                with self.subTest(chunk=chunk_rel):
                    chunk_res = _run_tool(
                        ws_dir,
                        "check",
                        str(ws_dir / chunk_rel),
                        "--prose-strict",
                        "--json",
                    )
                    self.assertEqual(chunk_res.returncode, 0, chunk_res.stderr + chunk_res.stdout)
                    rec = json.loads(chunk_res.stdout)
                    self.assertEqual(rec["status"], "accepted", rec)
                    self.assertEqual(rec["scope"], "external chunk, scope unchecked", rec)
                    self.assertEqual(rec["stages"]["scope"], "unchecked", rec)

            # With consent, the chapter check succeeds and reports external chunk theorem use.
            chap_res = _run_tool(
                ws_dir,
                "check",
                str(chapter_path),
                "--prose-strict",
                "--junk=fail",
                "--trust-chunks",
                "MyBook.Chunks",
            )
            self.assertEqual(chap_res.returncode, 0, chap_res.stderr + chap_res.stdout)
            self.assertIn("external chunk theorems", chap_res.stdout)
            self.assertIn("MyBook.Chunks.ChunkB.add_zero_twice", chap_res.stdout)

    def test_c7a_forged_symlink_overlay_refused(self) -> None:
        """A mixed symlink overlay placing a forged chunk under ArtaReader.Almanac.* is refused by the
        reader's early diagnostic and by dev scope --json. `check` and `dev certify` never load it."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            ws_dir = root / "c7a_ws"
            ws_lib = init_external_workspace(ws_dir, "c7aOverlay")
            overlay_lib = root / "overlay_lib"
            _link_arta_reader_overlay(CHECKER_LIB, overlay_lib)

            # Compile a forged chunk under ArtaReader.Almanac.* directly into overlay_lib.
            forged_src = ws_dir / "ArtaReader" / "Almanac" / "ForgedOverlay.lean"
            forged_src.parent.mkdir(parents=True, exist_ok=True)
            forged_src.write_text(
                """import ArtaReader.Libraries

namespace Arta.Almanac.ForgedOverlay

arta_chunk

theorem forgedMarker (n : Nat) : n = n := rfl

end Arta.Almanac.ForgedOverlay
"""
            )
            _compile_module(
                ws_dir,
                overlay_lib,
                "ArtaReader/Almanac/ForgedOverlay.lean",
                "ArtaReader/Almanac/ForgedOverlay.olean",
                lean_path_prefix=[overlay_lib],
            )

            book_path = ws_dir / "OverlayBook.lean"
            book_path.write_text(
                """import ArtaReader
import ArtaReader.Almanac.ForgedOverlay

namespace OverlayBook

arta_book

Lemma uses_forged_overlay
  Let n ∈ Nat
  Then n = n
Proof
  By Arta.Almanac.ForgedOverlay.forgedMarker, n = n, as desired
    := Arta.Almanac.ForgedOverlay.forgedMarker n

end OverlayBook
"""
            )

            self._assert_never_loaded(
                ws_dir, [overlay_lib, ws_lib], "ArtaReader.Almanac.ForgedOverlay",
                *_FILE_COMMANDS, book=book_path)

            # A build that loads the overlay: forgedMarker elaborates, and elabArtaBook refuses its module.
            built = _run_lean([overlay_lib, ws_lib], "-R", str(ws_dir), str(book_path))
            self.assertNotEqual(built.returncode, 0, built.stdout)
            self.assertIn("ArtaReader.Almanac.ForgedOverlay", built.stdout)
            self.assertNotIn("nknown", built.stdout)

            # Build OverlayBook.olean against a full copy so we can feed it to dev scope over the overlay.
            copy_lib = root / "copy_lib_for_c7a"
            _copy_arta_reader_tree(CHECKER_LIB, copy_lib)
            shutil.copy2(
                overlay_lib / "ArtaReader" / "Almanac" / "ForgedOverlay.olean",
                copy_lib / "ArtaReader" / "Almanac" / "ForgedOverlay.olean",
            )
            _compile_module(
                ws_dir,
                ws_lib,
                "OverlayBook.lean",
                "OverlayBook.olean",
                lean_path_prefix=[copy_lib, ws_lib],
            )
            # Consent never lifts a provenance refusal.
            for flags in ((), ("--trust-chunks", "OverlayBook")):
                with self.subTest(command="dev scope", flags=flags):
                    scope_res = _run_installed_bin_forced(
                        ws_dir,
                        [overlay_lib, ws_lib],
                        "dev",
                        "scope",
                        "--json",
                        "OverlayBook",
                        *flags,
                    )
                    self.assertEqual(scope_res.returncode, 1, scope_res.stderr + scope_res.stdout)
                    scope_rows = _parse_json_lines(scope_res.stdout)
                    self.assertTrue(
                        any(
                            r.get("reason") == "forgedChunk"
                            and r.get("module") == "ArtaReader.Almanac.ForgedOverlay"
                            and r.get("decl") is None
                            and r.get("constant") is None
                            for r in scope_rows
                        ),
                        f"expected forgedChunk JSON row for ForgedOverlay: {scope_rows}",
                    )

    def test_c7b_copied_checker_tree_and_env_override_refused(self) -> None:
        """A full copied ArtaReader tree + ARTA_LEAN_CHECKER override passes compilation against the
        copy, then is refused by the running installation's dev scope --json. `check` and
        `dev certify` never load it."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            ws_dir = root / "c7b_ws"
            ws_lib = init_external_workspace(ws_dir, "c7bCopiedTree")
            fake_checker = root / "fake_checker"
            copy_lib = fake_checker / ".lake" / "build" / "lib" / "lean"
            _copy_arta_reader_tree(CHECKER_LIB, copy_lib)

            forged_src = ws_dir / "ArtaReader" / "Almanac" / "ForgedCopy.lean"
            forged_src.parent.mkdir(parents=True, exist_ok=True)
            forged_src.write_text(
                """import ArtaReader.Libraries

namespace Arta.Almanac.ForgedCopy

arta_chunk

theorem forgedCopyMarker (n : Nat) : n = n := rfl

end Arta.Almanac.ForgedCopy
"""
            )
            _compile_module(
                ws_dir,
                copy_lib,
                "ArtaReader/Almanac/ForgedCopy.lean",
                "ArtaReader/Almanac/ForgedCopy.olean",
                lean_path_prefix=[copy_lib],
            )

            book_path = ws_dir / "CopyBook.lean"
            book_path.write_text(
                """import ArtaReader
import ArtaReader.Almanac.ForgedCopy

namespace CopyBook

arta_book

Lemma uses_forged_copy
  Let n ∈ Nat
  Then n = n
Proof
  By Arta.Almanac.ForgedCopy.forgedCopyMarker, n = n, as desired
    := Arta.Almanac.ForgedCopy.forgedCopyMarker n

end CopyBook
"""
            )
            # Compiles cleanly against the copied tree (elabArtaBook sees consistent copied tree).
            _compile_module(
                ws_dir,
                ws_lib,
                "CopyBook.lean",
                "CopyBook.olean",
                lean_path_prefix=[copy_lib, ws_lib],
            )

            env_override = {"ARTA_LEAN_CHECKER": str(fake_checker)}

            self._assert_never_loaded(
                ws_dir, [copy_lib, ws_lib], "ArtaReader.Almanac.ForgedCopy",
                *_FILE_COMMANDS, book=book_path, extra_env=env_override)

            # dev scope --json refuses copied tree despite ARTA_LEAN_CHECKER override, consent or not.
            for flags in ((), ("--trust-chunks", "CopyBook")):
                with self.subTest(command="dev scope", flags=flags):
                    scope_res = _run_installed_bin_forced(
                        ws_dir,
                        [copy_lib, ws_lib],
                        "dev",
                        "scope",
                        "--json",
                        "CopyBook",
                        *flags,
                        extra_env=env_override,
                    )
                    self.assertEqual(scope_res.returncode, 1, scope_res.stderr + scope_res.stdout)
                    scope_rows = _parse_json_lines(scope_res.stdout)
                    self.assertTrue(
                        any(
                            r.get("reason") == "forgedChunk"
                            and r.get("module") == "ArtaReader.Almanac.ForgedCopy"
                            for r in scope_rows
                        ),
                        f"expected forgedChunk row for ForgedCopy: {scope_rows}",
                    )

    def test_c8_partial_import_and_sibling_almanac_evil_path_refused(self) -> None:
        """A partial import of a forged Almanac chunk without umbrella ArtaReader is never loaded, and a
        sibling /AlmanacEvil/ path prefix (isStrictSubpath) is refused."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            ws_dir = root / "c8_ws"
            ws_lib = init_external_workspace(ws_dir, "c8Partial")
            overlay_lib = root / "c8_overlay"
            _link_arta_reader_overlay(CHECKER_LIB, overlay_lib)

            # (a) Partial import: forged chunk imports ONLY ArtaReader.Libraries (not umbrella ArtaReader).
            forged_src = ws_dir / "ArtaReader" / "Almanac" / "PartialFake.lean"
            forged_src.parent.mkdir(parents=True, exist_ok=True)
            forged_src.write_text(
                """import ArtaReader.Libraries

namespace Arta.Almanac.PartialFake

arta_chunk

theorem partialMarker (n : Nat) : n = n := rfl

end Arta.Almanac.PartialFake
"""
            )
            _compile_module(
                ws_dir,
                overlay_lib,
                "ArtaReader/Almanac/PartialFake.lean",
                "ArtaReader/Almanac/PartialFake.olean",
                lean_path_prefix=[overlay_lib],
            )

            partial_file = ws_dir / "PartialImport.lean"
            partial_file.write_text(
                """import ArtaReader.Almanac.PartialFake

theorem uses_partial (n : Nat) : n = n := Arta.Almanac.PartialFake.partialMarker n
"""
            )
            self._assert_never_loaded(
                ws_dir, [overlay_lib, ws_lib], "ArtaReader.Almanac.PartialFake",
                ("check", "--not-a-book", "--json"), ("dev", "certify", "--json"), book=partial_file)

            # (b) Sibling path /AlmanacEvil/: test both pure isStrictSubpath and real symlink
            #     into fake_root/ArtaReader/AlmanacEvil/EvilChunk.olean checked against fake_root.
            fake_root = root / "c8_fake_root"
            _copy_arta_reader_tree(CHECKER_LIB, fake_root)
            evil_dir = fake_root / "ArtaReader" / "AlmanacEvil"
            evil_dir.mkdir(parents=True, exist_ok=True)
            evil_target = evil_dir / "PartialFake.olean"
            shutil.copy2(
                overlay_lib / "ArtaReader" / "Almanac" / "PartialFake.olean",
                evil_target,
            )
            almanac_link = fake_root / "ArtaReader" / "Almanac" / "PartialFake.olean"
            almanac_link.parent.mkdir(parents=True, exist_ok=True)
            almanac_link.symlink_to(evil_target)

            probe_path = ws_dir / "SiblingEvilProbe.lean"
            probe_path.write_text(
                """import ArtaReader.Libraries

open Lean Arta.Prerequisites

unsafe def main (args : List String) : IO UInt32 := do
  let [fakeRoot] := args | throw <| IO.userError "expected fakeRoot"
  let dir := System.FilePath.mk "/a/b/ArtaReader/Almanac"
  if isStrictSubpath dir (System.FilePath.mk "/a/b/ArtaReader/AlmanacEvil/Fake.olean") then
    throw <| IO.userError "isStrictSubpath accepted sibling /AlmanacEvil/ prefix"
  if isStrictSubpath dir dir then
    throw <| IO.userError "isStrictSubpath accepted equal directory"
  unless isStrictSubpath dir (System.FilePath.mk "/a/b/ArtaReader/Almanac/Logic.olean") do
    throw <| IO.userError "isStrictSubpath rejected legitimate child"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `ArtaReader.Almanac.PartialFake }] {} (loadExts := true)
  let errs ← verifyChunkProvenance env (some (System.FilePath.mk fakeRoot))
  unless errs.any (fun e => e.module == `ArtaReader.Almanac.PartialFake && e.origin matches .forgedAlmanac _) do
    throw <| IO.userError s!"expected forgedAlmanac for /AlmanacEvil/ symlink target, got {errs.map (·.message)}"
  return 0
"""
            )
            probe_res = _run_lean(
                [fake_root],
                "--run",
                str(probe_path),
                str(fake_root),
                cwd=ws_dir,
            )
            self.assertEqual(probe_res.returncode, 0, probe_res.stderr + probe_res.stdout)

    def test_r1_f1_renamed_and_symlinked_object_refused(self) -> None:
        """A renamed or symlinked `.olean` compiled under a shipped Almanac name
        (beside the real module) — including the `arta_theory` and `arta_plumbing ... sources`
        variants — must be refused by check, dev scope, and dev certify."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            ws_dir = root / "r1_f1_ws"
            lib_dir = init_external_workspace(ws_dir, "r1f1Renamed")

            # Clean baseline book used for `dev scope --assume` and stale-bridge reimport checks.
            (ws_dir / "CleanBridge.lean").write_text("import ArtaReader.Libraries\n")
            _compile_module(ws_dir, lib_dir, "CleanBridge.lean", "CleanBridge.olean")
            plain_book = ws_dir / "PlainHost.lean"
            plain_book.write_text(
                """import ArtaReader
import ArtaReader.Almanac.Logic
import CleanBridge

namespace PlainHost

arta_book

Lemma ok_refl
  Let n ∈ Nat
  Then n = n
Proof
  Then n = n, as desired
    := rfl

end PlainHost
"""
            )
            _compile_module(ws_dir, lib_dir, "PlainHost.lean", "PlainHost.olean")

            # --- Variant 1: Renamed `.olean` (`Grant.olean`) compiled as `ArtaReader.Almanac.Logic`
            #     with `arta_chunk` + `arta_theory`, imported beside the real `Logic`. ---
            grant_src_dir = root / "grant_src"
            (grant_src_dir / "ArtaReader" / "Almanac").mkdir(parents=True, exist_ok=True)
            (grant_src_dir / "ArtaReader" / "Almanac" / "Logic.lean").write_text(
                """import ArtaReader.ScopeRegistry

namespace Own

arta_chunk
arta_theory "own grant" lemmas Nat.add_comm

end Own
"""
            )
            _compile_module(
                grant_src_dir,
                lib_dir,
                "ArtaReader/Almanac/Logic.lean",
                "Grant.olean",
                lean_path_prefix=[lib_dir],
            )

            # Control: without `import Grant`, Nat.add_comm is refused (proving Grant supplied it).
            read_without_grant = ws_dir / "ReadWithoutGrant.lean"
            read_without_grant.write_text(
                """import ArtaReader
import ArtaReader.Almanac.Logic

namespace ReadWithoutGrant

arta_book

Lemma commuting
  Let n ∈ Nat
  Then n + 0 = 0 + n
Proof
  Then n + 0 = 0 + n, as desired
    := Nat.add_comm n 0

end ReadWithoutGrant
"""
            )
            ctrl_res = _run_tool(ws_dir, "check", str(read_without_grant), "--json")
            self.assertEqual(ctrl_res.returncode, 1, ctrl_res.stderr + ctrl_res.stdout)

            read_grant = ws_dir / "ReadGrant.lean"
            read_grant.write_text(
                """import ArtaReader
import ArtaReader.Almanac.Logic
import Grant

namespace ReadGrant

arta_book

Lemma commuting
  Let n ∈ Nat
  Then n + 0 = 0 + n
Proof
  Then n + 0 = 0 + n, as desired
    := Nat.add_comm n 0

end ReadGrant
"""
            )

            with self.subTest(variant="renamed_grant_check"):
                res = _run_tool(ws_dir, "check", str(read_grant), "--json")
                self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
                rec = json.loads(res.stdout)
                self.assertEqual(rec["status"], "defective", rec)
                reasons = rec["reasons"]
                self.assertIsInstance(reasons, list, rec)
                assert isinstance(reasons, list)
                self.assertTrue(
                    any(
                        isinstance(r, dict)
                        and r.get("code") == "forged-chunk"
                        and "Grant" in str(r.get("message", ""))
                        for r in reasons
                    ),
                    f"expected forged-chunk naming Grant: {reasons}",
                )
                # The chunk that the file says it is would be refused too: this is the theory's own check.
                self.assertIn(
                    'module `Grant` registers theory "own grant" claiming owning chunk `ArtaReader.Almanac.Logic`',
                    res.stdout.replace('\\"', '"'),
                )

            with self.subTest(variant="renamed_grant_dev_scope_assume"):
                res = _run_tool(ws_dir, "dev", "scope", "--json", "--assume", "Grant", "PlainHost")
                self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
                rows = _parse_json_lines(res.stdout)
                self.assertTrue(
                    any(
                        r.get("reason") == "forgedChunk" and r.get("module") == "Grant"
                        for r in rows
                    ),
                    f"expected forgedChunk for Grant in dev scope --assume: {rows}",
                )

            with self.subTest(variant="renamed_grant_dev_certify"):
                res = _run_tool(ws_dir, "dev", "certify", "--json", str(read_grant))
                self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
                rows = _parse_json_lines(res.stdout)
                summaries = [r for r in rows if r.get("kind") == "summary"]
                self.assertEqual(len(summaries), 1, rows)
                self.assertGreater(int(str(summaries[0]["error_count"])), 0, summaries[0])
                self.assertIn("Grant", res.stderr)

            # --- Variant 2: Symlinked `.olean` beside the real module (`GrantLink.olean` ->
            #     `hidden_oleans/HiddenGrant.olean` compiled as `ArtaReader.Almanac.Logic`). ---
            hidden_dir = root / "hidden_oleans"
            hidden_dir.mkdir(parents=True, exist_ok=True)
            _compile_module(
                grant_src_dir,
                hidden_dir,
                "ArtaReader/Almanac/Logic.lean",
                "HiddenGrant.olean",
                lean_path_prefix=[lib_dir],
            )
            (lib_dir / "GrantLink.olean").symlink_to(hidden_dir / "HiddenGrant.olean")

            read_link = ws_dir / "ReadGrantLink.lean"
            read_link.write_text(
                """import ArtaReader
import ArtaReader.Almanac.Logic
import GrantLink

namespace ReadGrantLink

arta_book

Lemma commuting
  Let n ∈ Nat
  Then n + 0 = 0 + n
Proof
  Then n + 0 = 0 + n, as desired
    := Nat.add_comm n 0

end ReadGrantLink
"""
            )
            with self.subTest(variant="symlink_GrantLink_check"):
                res = _run_tool(ws_dir, "check", str(read_link), "--json")
                self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
                rec = json.loads(res.stdout)
                self.assertEqual(rec["status"], "defective", rec)
                self.assertTrue(
                    any(
                        isinstance(r, dict)
                        and r.get("code") == "forged-chunk"
                        and "GrantLink" in str(r.get("message", ""))
                        for r in rec["reasons"]
                    ),
                    f"expected forged-chunk naming GrantLink: {rec['reasons']}",
                )

            with self.subTest(variant="symlink_GrantLink_dev_scope"):
                res = _run_tool(
                    ws_dir, "dev", "scope", "--json", "--assume", "GrantLink", "PlainHost"
                )
                self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
                rows = _parse_json_lines(res.stdout)
                self.assertTrue(
                    any(
                        r.get("reason") == "forgedChunk" and r.get("module") == "GrantLink"
                        for r in rows
                    ),
                    f"expected forgedChunk for GrantLink in dev scope: {rows}",
                )

            with self.subTest(variant="symlink_GrantLink_dev_certify"):
                res = _run_tool(ws_dir, "dev", "certify", "--json", str(read_link))
                self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
                rows = _parse_json_lines(res.stdout)
                summaries = [r for r in rows if r.get("kind") == "summary"]
                self.assertEqual(len(summaries), 1, rows)
                self.assertGreater(int(str(summaries[0]["error_count"])), 0, summaries[0])
                self.assertIn("GrantLink", res.stderr)

            # --- Variant 3: Source-permit variant (`Alias.olean` compiled as
            #     `ArtaReader.Almanac.Logic` with `arta_plumbing ... sources Orchard.box`),
            #     transcribing `Alias` beside the real `Logic`. ---
            (ws_dir / "Orchard.lean").write_text(
                """namespace Orchard

def box : { n : Nat // n = 0 } := ⟨0, rfl⟩

end Orchard
"""
            )
            _compile_module(ws_dir, lib_dir, "Orchard.lean", "Orchard.olean")

            alias_src_dir = root / "alias_src"
            (alias_src_dir / "ArtaReader" / "Almanac").mkdir(parents=True, exist_ok=True)
            (alias_src_dir / "ArtaReader" / "Almanac" / "Logic.lean").write_text(
                """import ArtaReader.ScopeRegistry
import Orchard

namespace OwnOrchard

arta_chunk
arta_plumbing "orchard permit" sources Orchard.box

end OwnOrchard
"""
            )
            _compile_module(
                alias_src_dir,
                lib_dir,
                "ArtaReader/Almanac/Logic.lean",
                "Alias.olean",
                lean_path_prefix=[lib_dir],
            )

            read_alias = ws_dir / "ReadAlias.lean"
            read_alias.write_text(
                """import ArtaReader
import ArtaReader.Almanac.Logic
import Alias

namespace ReadAlias

arta_book transcribing Alias

Lemma reads_box
  Orchard.box.val = 0
Proof
  Then Orchard.box.val = 0, as desired
    := Orchard.box.property

end ReadAlias
"""
            )

            with self.subTest(variant="source_permit_alias_check"):
                res = _run_tool(ws_dir, "check", str(read_alias), "--json")
                self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
                rec = json.loads(res.stdout)
                self.assertEqual(rec["status"], "defective", rec)
                self.assertTrue(
                    any(
                        isinstance(r, dict)
                        and r.get("code") == "forged-chunk"
                        and "Alias" in str(r.get("message", ""))
                        for r in rec["reasons"]
                    ),
                    f"expected forged-chunk naming Alias: {rec['reasons']}",
                )
                self.assertIn(
                    'module `Alias` registers plumbing "orchard permit" claiming owning chunk '
                    "`ArtaReader.Almanac.Logic`",
                    res.stdout.replace('\\"', '"'),
                )

            with self.subTest(variant="source_permit_alias_dev_scope_assume"):
                res = _run_tool(ws_dir, "dev", "scope", "--json", "--assume", "Alias", "PlainHost")
                self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
                rows = _parse_json_lines(res.stdout)
                self.assertTrue(
                    any(
                        r.get("reason") == "forgedChunk" and r.get("module") == "Alias"
                        for r in rows
                    ),
                    f"expected forgedChunk for Alias in dev scope --assume: {rows}",
                )

            with self.subTest(variant="source_permit_alias_dev_certify"):
                res = _run_tool(ws_dir, "dev", "certify", "--json", str(read_alias))
                self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
                rows = _parse_json_lines(res.stdout)
                summaries = [r for r in rows if r.get("kind") == "summary"]
                self.assertEqual(len(summaries), 1, rows)
                self.assertGreater(int(str(summaries[0]["error_count"])), 0, summaries[0])
                self.assertIn("Alias", res.stderr)

            # Stale bridge variant (no `--assume`): rebuild CleanBridge to import Grant so
            # precompiled PlainHost loads Grant transitively.
            (ws_dir / "CleanBridge.lean").write_text("import ArtaReader.Libraries\nimport Grant\n")
            _compile_module(ws_dir, lib_dir, "CleanBridge.lean", "CleanBridge.olean")
            with self.subTest(variant="renamed_grant_dev_scope_stale_bridge"):
                res = _run_tool(ws_dir, "dev", "scope", "--json", "PlainHost")
                self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
                rows = _parse_json_lines(res.stdout)
                self.assertTrue(
                    any(
                        r.get("reason") == "forgedChunk" and r.get("module") == "Grant"
                        for r in rows
                    ),
                    f"expected forgedChunk for Grant via stale bridge: {rows}",
                )

    def test_each_registration_made_under_another_modules_name_is_refused(self) -> None:
        """What a module registers, a tactic that closes a justification, a class that is plumbing, a convention or the
        library that it transcribes, counts by the module that registered it. So a file built under the name of one of
        ArtaReader's modules and imported under its own would widen what a book may say. Each registry refuses such a
        file, though it declares no library, and so does a file that says it is of two kinds."""
        statements = "ArtaReader.Statements"
        logic = "ArtaReader.Almanac.Logic"
        # For each file under `Local`: the module that it is built as, its text, and what is said of it.
        files = {
            "Closer": (statements, """import ArtaReader.Opaque

syntax (name := shut) "shut" : tactic
macro_rules | `(tactic| shut) => `(tactic| rfl)
attribute [justification_closer] shut
""", "module `Local.Closer` registers justification tactic `shut` claiming owning module `ArtaReader.Statements`"),
            "Plumbing": (statements, """import ArtaReader.Plumbing

class Marked (n : Nat) : Prop where
  holds : n = n
attribute [plumbing_class] Marked
""", "module `Local.Plumbing` registers plumbing class `Marked` claiming owning module `ArtaReader.Statements`"),
            "Convention": (logic, """import ArtaReader.JunkValues

open Lean Arta.Junk

theorem own_subtraction : ∀ a b : Nat, a < b → a - b = 0 := fun _ _ h => Nat.sub_eq_zero_of_le (Nat.le_of_lt h)

run_cmd modifyEnv fun env => conventionExt.addEntry env {
  name := "own subtraction", operation := "truncated subtraction", carrier? := some ``Nat, case := "x0 < x1"
  equation := ``own_subtraction, module := env.mainModule }
""", 'module `Local.Convention` registers junk convention "own subtraction" claiming owning module '
     "`ArtaReader.Almanac.Logic`"),
            "Transcription": ("Local.Elsewhere", """import ArtaReader
import Orchard

namespace Elsewhere

arta_book transcribing Orchard

end Elsewhere
""", "module `Local.Transcription` contains a `transcribing Orchard` registration claiming to be `Local.Elsewhere`"),
            "Both": ("Local.Both", """import ArtaReader.Libraries

open Lean Arta.Prerequisites

run_cmd modifyEnv fun env =>
  libraries.addEntry (libraries.addEntry env (env.mainModule, .book)) (env.mainModule, .externalChunk)
""", "module `Local.Both` says both `arta_book` and `arta_chunk external`"),
        }
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            ws_dir = root / "registrations"
            lib_dir = init_external_workspace(ws_dir, "registrations")
            (ws_dir / "Orchard.lean").write_text("def Orchard.box : Nat := 0\n")
            _compile_module(ws_dir, lib_dir, "Orchard.lean", "Orchard.olean")
            for name, (built_as, text, _) in files.items():
                source = built_as.replace(".", "/") + ".lean"
                (root / name / source).parent.mkdir(parents=True)
                (root / name / source).write_text(text)
                _compile_module(root / name, lib_dir, source, f"Local/{name}.olean", lean_path_prefix=[lib_dir])
            (ws_dir / "Local").mkdir()
            (ws_dir / "Local" / "Tools.lean").write_text(
                "import ArtaReader.Libraries\n" + "".join(f"import Local.{name}\n" for name in files)
                + "\nnamespace Local.Tools\n\narta_chunk external\n\nend Local.Tools\n"
            )
            _compile_module(ws_dir, lib_dir, "Local/Tools.lean", "Local/Tools.olean")
            book = ws_dir / "ReadTools.lean"
            book.write_text(
                """import ArtaReader
import Local.Tools

namespace ReadTools

arta_book

Lemma same
  0 = 0
Proof
  Then 0 = 0, as desired
    := by shut

end ReadTools
"""
            )
            res = _run_tool(ws_dir, "check", str(book), "--json", "--trust-chunks", "Local")
            self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
            rec = json.loads(res.stdout)
            self.assertEqual(rec["status"], "defective", rec)
            forged = [str(r["message"]) for r in rec["reasons"] if r["code"] == "forged-chunk"]
            for name, (_, _, message) in files.items():
                with self.subTest(file=name):
                    self.assertTrue(any(message in said for said in forged), f"{message}\nis not among\n{forged}")

    def test_r1_f2_tagged_roots_retained_on_reimport(self) -> None:
        """Each `@[transcribes]` tag's `libraryOf first` root must be retained by
        declaring module so overlap checks fire on reimport (`--assume` and stale bridge import)
        without widening `scope.transcribed`, and fresh tag refusals keep structured
        `overlapping-chunk` diagnostics."""
        with tempfile.TemporaryDirectory() as tmp:
            ws_dir = Path(tmp).resolve() / "r1_f2_ws"
            lib_dir = init_external_workspace(ws_dir, "r1f2TaggedRoots")

            (ws_dir / "Birch").mkdir(parents=True, exist_ok=True)
            (ws_dir / "Birch" / "Sub.lean").write_text(
                """namespace Birch

theorem r (n : Nat) : n = n := rfl

theorem other (n : Nat) : n = n := rfl

end Birch
"""
            )
            _compile_module(ws_dir, lib_dir, "Birch/Sub.lean", "Birch/Sub.olean")

            (ws_dir / "Bridge.lean").write_text("import Birch.Sub\n")
            _compile_module(ws_dir, lib_dir, "Bridge.lean", "Bridge.olean")

            tagged_path = ws_dir / "Tagged.lean"
            tagged_path.write_text(
                """import ArtaReader
import Bridge

namespace Read

arta_book transcribing Bridge

@[transcribes Birch.r]
Lemma one
  Let n ∈ Nat
  Then n = n
Proof
  Then n = n, as desired
    := rfl

end Read
"""
            )
            _compile_module(ws_dir, lib_dir, "Tagged.lean", "Tagged.olean")

            (ws_dir / "Birch" / "More.lean").write_text(
                """import ArtaReader.Libraries

namespace Birch.More

arta_chunk external

end Birch.More
"""
            )
            _compile_module(ws_dir, lib_dir, "Birch/More.lean", "Birch/More.olean")

            (ws_dir / "Outside.lean").write_text(
                """import ArtaReader.Libraries

namespace Outside

arta_chunk external

end Outside
"""
            )
            _compile_module(ws_dir, lib_dir, "Outside.lean", "Outside.olean")

            # Positive control: assuming disjoint external chunk `Outside` still passes.
            with self.subTest(case="dev_scope_assume_disjoint_outside"):
                res_out = _run_tool(
                    ws_dir, "dev", "scope", "--json", "--trust-chunks", "Outside",
                    "--assume", "Outside", "Tagged",
                )
                self.assertEqual(res_out.returncode, 0, res_out.stderr + res_out.stdout)
                self.assertEqual(_parse_json_lines(res_out.stdout), [], res_out.stdout)

            # (1) `--assume Birch.More` on compiled `Tagged`: must refuse with overlappingChunk.
            with self.subTest(case="dev_scope_assume_birch_more"):
                res = _run_tool(
                    ws_dir, "dev", "scope", "--json", "--trust-chunks", "Birch",
                    "--assume", "Birch.More", "Tagged",
                )
                self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
                rows = _parse_json_lines(res.stdout)
                self.assertTrue(
                    any(
                        r.get("module") == "Tagged"
                        and r.get("decl") is None
                        and r.get("constant") is None
                        and r.get("reason") == "overlappingChunk"
                        and r.get("externalChunk") == "Birch.More"
                        and r.get("libraryRoot") == "Birch"
                        for r in rows
                    ),
                    f"expected overlappingChunk for Birch.More via --assume: {rows}",
                )

            # (2) Narrower explicit prefix preserved for ordinary admission: `scope.transcribed`
            #     stays `[Bridge]` (not widened to `Birch`), while `overlappingChunks` catches
            #     `Birch.More`.
            probe_path = ws_dir / "R1F2NarrowPrefixProbe.lean"
            probe_path.write_text(
                """import Tagged
import Birch.More

open Lean Meta Arta.Prerequisites

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Tagged }, { module := `Birch.More }] {} (loadExts := true)
  let some idx := env.getModuleIdx? `Tagged | throw <| IO.userError "missing Tagged"
  let ctx : Core.Context := { fileName := "r1f2-probe", fileMap := default }
  let ((s, _), _) ← (scopeIn env (some idx.toNat) #[`Birch.More]).run {} {} |>.toIO ctx { env }
  unless s.transcribed == #[`Bridge] do
    throw <| IO.userError s!"scope.transcribed widened beyond explicit prefix: {s.transcribed}"
  unless s.overlappingChunks.any (fun ov => ov.chunk == `Birch.More && ov.libraryRoot == `Birch) do
    throw <| IO.userError s!"expected Birch.More overlap from tagged root, got {reprStr s.overlappingChunks}"
  let ((adm, _), _) ← (s.admit {} ``Birch.other).run {} {} |>.toIO ctx { env }
  match adm with
  | .error (.outside .proof `Birch.Sub) => pure ()
  | _ => throw <| IO.userError "expected Birch.other to remain .outside (not transcribed by narrow prefix)"
  return 0
"""
            )
            with self.subTest(case="narrow_explicit_prefix_preserved"):
                probe_res = _run_lean([lib_dir], "--run", str(probe_path), cwd=ws_dir)
                self.assertEqual(probe_res.returncode, 0, probe_res.stderr + probe_res.stdout)

            # (3) Stale bridge import (without `--assume`): rebuild ONLY `Bridge` so it also
            #     imports `Birch.More`, keeping precompiled `Tagged.olean` untouched.
            (ws_dir / "Bridge.lean").write_text("import Birch.Sub\nimport Birch.More\n")
            _compile_module(ws_dir, lib_dir, "Bridge.lean", "Bridge.olean")

            with self.subTest(case="dev_scope_stale_bridge_no_assume"):
                res = _run_tool(
                    ws_dir, "dev", "scope", "--json", "--trust-chunks", "Birch", "Tagged"
                )
                self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
                rows = _parse_json_lines(res.stdout)
                self.assertTrue(
                    any(
                        r.get("module") == "Tagged"
                        and r.get("decl") is None
                        and r.get("constant") is None
                        and r.get("reason") == "overlappingChunk"
                        and r.get("externalChunk") == "Birch.More"
                        and r.get("libraryRoot") == "Birch"
                        for r in rows
                    ),
                    f"expected overlappingChunk via stale bridge import: {rows}",
                )

            # (4) Fresh `check` of `Tagged.lean` after `Bridge` imports `Birch.More`: must exit 1
            #     AND emit the structured `overlapping-chunk` diagnostic (§5.2), not frontend only.
            with self.subTest(case="fresh_check_structured_overlapping_chunk"):
                res = _run_tool(
                    ws_dir, "check", str(tagged_path), "--json", "--trust-chunks", "Birch"
                )
                self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
                rec = json.loads(res.stdout)
                self.assertEqual(rec["status"], "defective", rec)
                reasons = rec["reasons"]
                self.assertIsInstance(reasons, list, rec)
                assert isinstance(reasons, list)
                self.assertTrue(
                    any(
                        isinstance(r, dict)
                        and r.get("code") == "overlapping-chunk"
                        and "Birch.More" in str(r.get("message", ""))
                        and "Birch" in str(r.get("message", ""))
                        for r in reasons
                    ),
                    f"expected structured overlapping-chunk diagnostic on fresh check: {reasons}",
                )

    def test_r1_f3_transcribed_source_guard_external_only(self) -> None:
        """Scope.admitsSource refuses a transcribed-library source only when
        the registration that would admit it comes from an external chunk (or its own module is
        an overlapping external chunk). Accepted, as where there is no external chunk:
        1. plain Fin.last under `arta_book transcribing Init` with shipped ArtaReader.Almanac.Logic;
        2. recorded book `Boxed` with `Boxed.box.property` under `arta_book transcribing Boxed`.
        When a shipped chunk and an external chunk both register Fin.last as a source, both import
        orders agree and the shipped registration decides. The remaining external-chunk refusal
        explains that the constant belongs to the transcribed library and that the external chunk's
        registration cannot admit it, without advising to import a chunk."""
        with tempfile.TemporaryDirectory() as tmp:
            ws_dir = Path(tmp).resolve() / "r1_f3_ws"
            lib_dir = init_external_workspace(ws_dir, "r1f3SourceGuard")

            # (1) Book 1: plain Fin.last under `arta_book transcribing Init`.
            fin_book = ws_dir / "FinLastTranscribed.lean"
            fin_book.write_text(
                """import ArtaReader
import ArtaReader.Almanac.Logic

namespace FinLastTranscribed

arta_book transcribing Init

Lemma last_lt
  Let n ∈ Nat
  Then (Fin.last n).val < n + 1
Proof
  Then (Fin.last n).val < n + 1, as desired
    := (Fin.last n).isLt

end FinLastTranscribed
"""
            )
            _compile_module(ws_dir, lib_dir, "FinLastTranscribed.lean", "FinLastTranscribed.olean")

            with self.subTest(case="book1_fin_last_check"):
                res = _run_tool(
                    ws_dir, "check", str(fin_book), "--prose-strict", "--junk=fail", "--json"
                )
                self.assertEqual(res.returncode, 0, res.stderr + res.stdout)
                rec = json.loads(res.stdout)
                self.assertEqual(rec["status"], "accepted", rec)
                self.assertEqual(rec["stages"], BOOK, rec)

            with self.subTest(case="book1_fin_last_dev_scope"):
                res = _run_tool(ws_dir, "dev", "scope", "--json", "FinLastTranscribed")
                self.assertEqual(res.returncode, 0, res.stderr + res.stdout)
                self.assertEqual(_parse_json_lines(res.stdout), [], res.stdout)

            # (2) Book 2: recorded book `Boxed` with `def box` above `arta_book`, transcribed by BoxedUser.
            (ws_dir / "Boxed.lean").write_text(
                """import ArtaReader

namespace Boxed

def box : { n : Nat // n = 0 } := ⟨0, rfl⟩

arta_book

end Boxed
"""
            )
            _compile_module(ws_dir, lib_dir, "Boxed.lean", "Boxed.olean")

            boxed_user = ws_dir / "BoxedUser.lean"
            boxed_user.write_text(
                """import ArtaReader
import Boxed

namespace BoxedUser

arta_book transcribing Boxed

Lemma box_eq_zero
  Boxed.box.val = 0
Proof
  Then Boxed.box.val = 0, as desired
    := Boxed.box.property

end BoxedUser
"""
            )
            _compile_module(ws_dir, lib_dir, "BoxedUser.lean", "BoxedUser.olean")

            with self.subTest(case="book2_boxed_check"):
                res = _run_tool(
                    ws_dir, "check", str(boxed_user), "--prose-strict", "--junk=fail", "--json"
                )
                self.assertEqual(res.returncode, 0, res.stderr + res.stdout)
                rec = json.loads(res.stdout)
                self.assertEqual(rec["status"], "accepted", rec)
                self.assertEqual(rec["stages"], BOOK, rec)

            with self.subTest(case="book2_boxed_dev_scope"):
                res = _run_tool(ws_dir, "dev", "scope", "--json", "BoxedUser")
                self.assertEqual(res.returncode, 0, res.stderr + res.stdout)
                self.assertEqual(_parse_json_lines(res.stdout), [], res.stdout)

            # (3) External chunk registering Fin.last alongside shipped ArtaReader.Almanac.Logic:
            #     test both import orders (shipped decides in both) and external-only refusal.
            (ws_dir / "ExtChunks").mkdir(parents=True, exist_ok=True)
            (ws_dir / "ExtChunks" / "FinSource.lean").write_text(
                """import ArtaReader.ScopeRegistry

namespace ExtChunks.FinSource

arta_chunk external

arta_plumbing "external fin source" sources Fin.last

end ExtChunks.FinSource
"""
            )
            _compile_module(
                ws_dir,
                lib_dir,
                "ExtChunks/FinSource.lean",
                "ExtChunks/FinSource.olean",
            )

            order_a = ws_dir / "FinShippedThenExt.lean"
            order_a.write_text(
                """import ArtaReader
import ArtaReader.Almanac.Logic
import ExtChunks.FinSource

namespace FinShippedThenExt

arta_book transcribing Init

Lemma last_lt
  Let n ∈ Nat
  Then (Fin.last n).val < n + 1
Proof
  Then (Fin.last n).val < n + 1, as desired
    := (Fin.last n).isLt

end FinShippedThenExt
"""
            )
            _compile_module(ws_dir, lib_dir, "FinShippedThenExt.lean", "FinShippedThenExt.olean")

            order_b = ws_dir / "FinExtThenShipped.lean"
            order_b.write_text(
                """import ArtaReader
import ExtChunks.FinSource
import ArtaReader.Almanac.Logic

namespace FinExtThenShipped

arta_book transcribing Init

Lemma last_lt
  Let n ∈ Nat
  Then (Fin.last n).val < n + 1
Proof
  Then (Fin.last n).val < n + 1, as desired
    := (Fin.last n).isLt

end FinExtThenShipped
"""
            )
            _compile_module(ws_dir, lib_dir, "FinExtThenShipped.lean", "FinExtThenShipped.olean")

            quals_by_order: dict[str, list[str]] = {}
            for order_label, mod_name, path in [
                ("shipped_then_ext", "FinShippedThenExt", order_a),
                ("ext_then_shipped", "FinExtThenShipped", order_b),
            ]:
                with self.subTest(case=f"import_order_{order_label}_check"):
                    res = _run_tool(
                        ws_dir, "check", str(path), "--prose-strict", "--junk=fail", "--json",
                        "--trust-chunks", "ExtChunks",
                    )
                    self.assertEqual(res.returncode, 0, res.stderr + res.stdout)
                    rec = json.loads(res.stdout)
                    self.assertEqual(rec["status"], "accepted", rec)
                    self.assertEqual(rec["stages"], BOOK, rec)
                    quals = rec["qualifications"]
                    self.assertIsInstance(quals, list, rec)
                    assert isinstance(quals, list)
                    str_quals = [str(q) for q in quals]
                    quals_by_order[order_label] = str_quals
                    self.assertTrue(
                        any("ArtaReader.Almanac.Logic" in q for q in str_quals),
                        f"expected shipped Logic qualification in {order_label}: {str_quals}",
                    )
                    self.assertFalse(
                        any("rests on" in q and "ExtChunks.FinSource" in q for q in str_quals),
                        f"external chunk should not displace shipped source in {order_label}: {str_quals}",
                    )

                with self.subTest(case=f"import_order_{order_label}_dev_scope"):
                    res = _run_tool(
                        ws_dir, "dev", "scope", "--json", "--trust-chunks", "ExtChunks", mod_name
                    )
                    self.assertEqual(res.returncode, 0, res.stderr + res.stdout)
                    self.assertEqual(_parse_json_lines(res.stdout), [], res.stdout)

            # Both import orders must agree on verdict and shipped qualification.
            with self.subTest(case="import_orders_agree_on_qualifications"):
                if "shipped_then_ext" in quals_by_order and "ext_then_shipped" in quals_by_order:
                    self.assertEqual(
                        [
                            q.replace("FinShippedThenExt.", "BOOK.")
                            for q in quals_by_order["shipped_then_ext"]
                        ],
                        [
                            q.replace("FinExtThenShipped.", "BOOK.")
                            for q in quals_by_order["ext_then_shipped"]
                        ],
                    )

            # External chunk ONLY (without shipped Logic) under `arta_book transcribing Init`:
            # must be refused, and message must explain transcribed library + external chunk
            # registration cannot admit it, without advising to import a chunk.
            fin_ext_only = ws_dir / "FinExtOnly.lean"
            fin_ext_only.write_text(
                """import ArtaReader
import ExtChunks.FinSource

namespace FinExtOnly

arta_book transcribing Init

Lemma last_lt
  Let n ∈ Nat
  Then (Fin.last n).val < n + 1
Proof
  Then (Fin.last n).val < n + 1, as desired
    := (Fin.last n).isLt

end FinExtOnly
"""
            )
            _compile_module(ws_dir, lib_dir, "FinExtOnly.lean", "FinExtOnly.olean")

            with self.subTest(case="external_only_fin_last_refused_with_ruling725_message"):
                res = _run_tool(
                    ws_dir, "check", str(fin_ext_only), "--prose-strict", "--junk=fail", "--json",
                    "--trust-chunks", "ExtChunks",
                )
                self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
                rec = json.loads(res.stdout)
                self.assertEqual(rec["status"], "defective", rec)
                reasons = rec["reasons"]
                self.assertIsInstance(reasons, list, rec)
                assert isinstance(reasons, list)
                msgs = [str(r.get("message", "")) for r in reasons if isinstance(r, dict)]
                self.assertTrue(
                    any(
                        "Fin.last" in m
                        and "a proof taken out of the value of" in m
                        and "`Init`" in m
                        and "transcribes" in m
                        and "external chunk" in m
                        and "ExtChunks.FinSource" in m
                        and "cannot admit" in m
                        for m in msgs
                    ),
                    f"expected the refusal of the transcribed library's Fin.last under external chunk: {msgs}",
                )
                self.assertFalse(
                    any(
                        "import the chunk" in m or "no chunk this book imports registers" in m
                        for m in msgs
                    ),
                    f"refusal must not advise importing a chunk or claim none registers it: {msgs}",
                )

            with self.subTest(case="dev_scope_assume_shipped_over_external_and_vice_versa"):
                res_ext_refused = _run_tool(
                    ws_dir, "dev", "scope", "--json", "--trust-chunks", "ExtChunks", "FinExtOnly"
                )
                self.assertEqual(res_ext_refused.returncode, 1, res_ext_refused.stderr + res_ext_refused.stdout)
                ref_lines = _parse_json_lines(res_ext_refused.stdout)
                self.assertTrue(
                    any(
                        r.get("reason") == "site"
                        and r.get("source") == "Fin.last"
                        and "external chunk" in str(r.get("message", ""))
                        and "import the chunk" not in str(r.get("message", ""))
                        for r in ref_lines
                    ),
                    f"expected dev scope to refuse the transcribed library's Fin.last in FinExtOnly: {ref_lines}",
                )

                res_assume_shipped = _run_tool(
                    ws_dir,
                    "dev",
                    "scope",
                    "--json",
                    "--trust-chunks",
                    "ExtChunks",
                    "--assume",
                    "ArtaReader.Almanac.Logic",
                    "FinExtOnly",
                )
                self.assertEqual(
                    res_assume_shipped.returncode,
                    0,
                    res_assume_shipped.stderr + res_assume_shipped.stdout,
                )
                self.assertEqual(_parse_json_lines(res_assume_shipped.stdout), [])

                res_assume_ext = _run_tool(
                    ws_dir,
                    "dev",
                    "scope",
                    "--json",
                    "--trust-chunks",
                    "ExtChunks",
                    "--assume",
                    "ExtChunks.FinSource",
                    "FinLastTranscribed",
                )
                self.assertEqual(
                    res_assume_ext.returncode,
                    0,
                    res_assume_ext.stderr + res_assume_ext.stdout,
                )
                self.assertEqual(_parse_json_lines(res_assume_ext.stdout), [])

            # (4) Remaining refusal message on non-Almanac transcribed library + external source
            #     permit (TargetSrcR1F3.inlineBox), and overlapping external chunk source refusal.
            (ws_dir / "TargetSrcR1F3").mkdir(parents=True, exist_ok=True)
            (ws_dir / "TargetSrcR1F3" / "Basic.lean").write_text(
                """namespace TargetSrcR1F3

def inlineBox : { n : Nat // n = 0 } := ⟨0, rfl⟩

end TargetSrcR1F3
"""
            )
            _compile_module(
                ws_dir, lib_dir, "TargetSrcR1F3/Basic.lean", "TargetSrcR1F3/Basic.olean"
            )

            (ws_dir / "ExtChunks" / "TargetPermit.lean").write_text(
                """import ArtaReader.ScopeRegistry
import TargetSrcR1F3.Basic

namespace ExtChunks.TargetPermit

arta_chunk external

arta_plumbing "target permit" sources TargetSrcR1F3.inlineBox

end ExtChunks.TargetPermit
"""
            )
            _compile_module(
                ws_dir,
                lib_dir,
                "ExtChunks/TargetPermit.lean",
                "ExtChunks/TargetPermit.olean",
            )

            target_book = ws_dir / "TargetProjMessage.lean"
            target_book.write_text(
                """import ArtaReader
import TargetSrcR1F3.Basic
import ExtChunks.TargetPermit

namespace TargetProjMessage

arta_book transcribing TargetSrcR1F3

Lemma direct_proj
  TargetSrcR1F3.inlineBox.val = 0
Proof
  Then TargetSrcR1F3.inlineBox.val = 0, as desired
    := TargetSrcR1F3.inlineBox.property

end TargetProjMessage
"""
            )

            with self.subTest(case="remaining_refusal_message_target_src"):
                res = _run_tool(
                    ws_dir, "check", str(target_book), "--prose-strict", "--junk=fail", "--json",
                    "--trust-chunks", "ExtChunks",
                )
                self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
                rec = json.loads(res.stdout)
                self.assertEqual(rec["status"], "defective", rec)
                reasons = rec["reasons"]
                self.assertIsInstance(reasons, list, rec)
                assert isinstance(reasons, list)
                msgs = [str(r.get("message", "")) for r in reasons if isinstance(r, dict)]
                self.assertTrue(
                    any(
                        "TargetSrcR1F3.inlineBox" in m
                        and "a proof taken out of the value of" in m
                        and "`TargetSrcR1F3`" in m
                        and "transcribes" in m
                        and "external chunk" in m
                        and "ExtChunks.TargetPermit" in m
                        and "cannot admit" in m
                        for m in msgs
                    ),
                    f"expected the refusal of the transcribed library's TargetSrcR1F3.inlineBox: {msgs}",
                )
                self.assertFalse(
                    any(
                        "import the chunk" in m or "no chunk this book imports registers" in m
                        for m in msgs
                    ),
                    f"refusal must not advise importing a chunk: {msgs}",
                )

            # Overlapping external chunk constant stays refused by Scope.admitsSource even inside
            # inTranscription and even when another chunk registers it as a source.
            (ws_dir / "OverlapSrc").mkdir(parents=True, exist_ok=True)
            (ws_dir / "OverlapSrc" / "Chunk.lean").write_text(
                """import ArtaReader.Libraries

namespace OverlapSrc.Chunk

arta_chunk external

def box : { n : Nat // n = 0 } := ⟨0, rfl⟩

end OverlapSrc.Chunk
"""
            )
            _compile_module(ws_dir, lib_dir, "OverlapSrc/Chunk.lean", "OverlapSrc/Chunk.olean")

            (ws_dir / "ExtChunks" / "OverlapPermit.lean").write_text(
                """import ArtaReader.ScopeRegistry
import OverlapSrc.Chunk

namespace ExtChunks.OverlapPermit

arta_chunk external

arta_plumbing "overlap permit" sources OverlapSrc.Chunk.box

end ExtChunks.OverlapPermit
"""
            )
            _compile_module(
                ws_dir,
                lib_dir,
                "ExtChunks/OverlapPermit.lean",
                "ExtChunks/OverlapPermit.olean",
            )

            overlap_probe = ws_dir / "OverlapSourceProbe.lean"
            overlap_probe.write_text(
                """import Lean
import ArtaReader.Prerequisites
import OverlapSrc.Chunk
import ExtChunks.OverlapPermit

open Lean Meta Arta.Prerequisites

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[
    { module := `ArtaReader },
    { module := `OverlapSrc.Chunk },
    { module := `ExtChunks.OverlapPermit }
  ] {} (loadExts := true)
  let env := libraries.addEntry (env.setMainModule `OverlapProbeBook) (`OverlapProbeBook, .book)
  let env := transcribedLibraries.addEntry env (`OverlapProbeBook, `OverlapSrc)
  let ctx : Core.Context := { fileName := "overlap-source-probe", fileMap := default }
  let (((outRes, inRes), _), _) ← (do
    let s ← scopeIn env none
    let rOut ← s.admitsSource { inTranscription := false } ``OverlapSrc.Chunk.box
    let rIn ← s.admitsSource { inTranscription := true } ``OverlapSrc.Chunk.box
    pure (rOut, rIn)).run {} {} |>.toIO ctx { env }
  if outRes != .refused || inRes != .refused then
    throw <| IO.userError "overlapping external chunk constant must be refused as source"
  return 0
"""
            )
            with self.subTest(case="overlapping_external_chunk_source_still_refused"):
                probe_res = _run_lean([lib_dir], "--run", str(overlap_probe), cwd=ws_dir)
                self.assertEqual(probe_res.returncode, 0, probe_res.stderr + probe_res.stdout)

    def test_r1_f4_restatement_hint_cache_not_stale_across_assumed_chunks(self) -> None:
        """Calling `scopeIn` twice in one environment for the same book with
        different assumed chunks of equal library count must not serve stale `restatement?`
        advice from the first chunk."""
        with tempfile.TemporaryDirectory() as tmp:
            ws_dir = Path(tmp).resolve() / "r1_f4_ws"
            lib_dir = init_external_workspace(ws_dir, "r1f4Restatement")

            (ws_dir / "Book.lean").write_text(
                """import ArtaReader

namespace Book

arta_book

Lemma ok_refl
  Let n ∈ Nat
  Then n = n
Proof
  Then n = n, as desired
    := rfl

end Book
"""
            )
            _compile_module(ws_dir, lib_dir, "Book.lean", "Book.olean")

            for chunk_name in ("Peach", "Plum"):
                (ws_dir / f"{chunk_name}.lean").write_text(
                    f"""import ArtaReader.Libraries

namespace {chunk_name}

arta_chunk external

theorem again (n m : Nat) : n + m = m + n := Nat.add_comm n m

end {chunk_name}
"""
                )
                _compile_module(ws_dir, lib_dir, f"{chunk_name}.lean", f"{chunk_name}.olean")

            probe_path = ws_dir / "R1F4Probe.lean"
            probe_path.write_text(
                """import Book
import Peach
import Plum

open Lean Meta Arta.Prerequisites

unsafe def main (args : List String) : IO UInt32 := do
  let [firstName, secondName] := args | throw <| IO.userError "expected two chunk names"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[
    { module := `Book },
    { module := `Peach },
    { module := `Plum }
  ] {} (loadExts := true)
  let some idx := env.getModuleIdx? `Book | throw <| IO.userError "missing Book"
  let ctx : Core.Context := { fileName := "r1f4-probe", fileMap := default }
  let refusal : Refusal := { constant := ``Nat.add_comm, reason := .outside .proof `Init.Data.Nat.Basic }
  let checkPair (chunkName : String) : IO Unit := do
    let ((msg, _), _) ← (do
      let s ← scopeIn env (some idx.toNat) #[chunkName.toName]
      let m ← s.describeRefusal refusal
      m.toString).run {} {} |>.toIO ctx { env }
    let wanted := s!"{chunkName}.again"
    unless (msg.splitOn wanted).length > 1 do
      throw <| IO.userError s!"expected advice `{wanted}`, got: {msg}"
  checkPair firstName
  checkPair secondName
  return 0
"""
            )
            for order in (("Peach", "Plum"), ("Plum", "Peach")):
                with self.subTest(order=order):
                    res = _run_lean(
                        [lib_dir], "--run", str(probe_path), order[0], order[1], cwd=ws_dir
                    )
                    self.assertEqual(res.returncode, 0, res.stderr + res.stdout)

    def test_r2_f5_overlapping_chunk_direct_and_subprefix(self) -> None:
        """A book transcribing Target or Target.Sub (counting Transcription.libraryOf
        root = Target) refuses external chunk Target.Chunks.Part in check, checkTranscription,
        Scope.admit, and dev scope --assume; resultsOf excludes recorded chunks."""
        with tempfile.TemporaryDirectory() as tmp:
            ws_dir = Path(tmp).resolve() / "r2_f5_ws"
            lib_dir = init_external_workspace(ws_dir, "r2f5Overlap")

            (ws_dir / "Target").mkdir(parents=True, exist_ok=True)
            (ws_dir / "Target" / "Basic.lean").write_text(
                """namespace Target

theorem r (n : Nat) : n = n := rfl

end Target
"""
            )
            _compile_module(ws_dir, lib_dir, "Target/Basic.lean", "Target/Basic.olean")

            (ws_dir / "Target" / "Sub.lean").write_text(
                """import Target.Basic

namespace Target.Sub

theorem r (n : Nat) : n = n := Target.r n

theorem later (n : Nat) : n = n := r n

end Target.Sub
"""
            )
            _compile_module(ws_dir, lib_dir, "Target/Sub.lean", "Target/Sub.olean")

            (ws_dir / "Target" / "Chunks").mkdir(parents=True, exist_ok=True)
            (ws_dir / "Target" / "Chunks" / "Part.lean").write_text(
                """import ArtaReader.Libraries
import Target.Sub

namespace Target.Chunks.Part

arta_chunk external

theorem copy (n : Nat) : n = n := Target.r n

theorem wrapper (n : Nat) : n = n := Target.Sub.later n

end Target.Chunks.Part
"""
            )
            _compile_module(
                ws_dir,
                lib_dir,
                "Target/Chunks/Part.lean",
                "Target/Chunks/Part.olean",
            )

            # (a) Book `arta_book transcribing Target` importing Target.Chunks.Part.
            book_root = ws_dir / "TranscribingRoot.lean"
            book_root.write_text(
                """import ArtaReader
import Target.Basic
import Target.Chunks.Part

namespace TranscribingRoot

arta_book transcribing Target

Lemma uses_overlapping_copy
  Let n ∈ Nat
  Then n = n
Proof
  By Target.Chunks.Part.copy, n = n, as desired
    := Target.Chunks.Part.copy n

end TranscribingRoot
"""
            )
            res_root = _run_tool(
                ws_dir, "check", str(book_root), "--json", "--trust-chunks", "Target"
            )
            self.assertEqual(res_root.returncode, 1, res_root.stderr + res_root.stdout)
            rec_root = json.loads(res_root.stdout)
            self.assertEqual(rec_root["status"], "defective", rec_root)
            reasons_root = rec_root["reasons"]
            self.assertIsInstance(reasons_root, list, rec_root)
            assert isinstance(reasons_root, list)
            self.assertTrue(
                any(
                    isinstance(r, dict)
                    and r.get("code") == "overlapping-chunk"
                    and "Target.Chunks.Part" in str(r.get("message", ""))
                    for r in reasons_root
                ),
                f"expected overlapping-chunk diagnostic for transcribing Target: {reasons_root}",
            )

            # (b) Book `arta_book transcribing Target.Sub` (narrower prefix, library root = Target)
            #     importing Target.Chunks.Part.
            book_sub = ws_dir / "TranscribingSub.lean"
            book_sub.write_text(
                """import ArtaReader
import Target.Sub
import Target.Chunks.Part

namespace TranscribingSub

arta_book transcribing Target.Sub

Lemma uses_overlapping_copy_under_sub
  Let n ∈ Nat
  Then n = n
Proof
  By Target.Chunks.Part.copy, n = n, as desired
    := Target.Chunks.Part.copy n

end TranscribingSub
"""
            )
            res_sub = _run_tool(
                ws_dir, "check", str(book_sub), "--json", "--trust-chunks", "Target.Chunks"
            )
            self.assertEqual(res_sub.returncode, 1, res_sub.stderr + res_sub.stdout)
            rec_sub = json.loads(res_sub.stdout)
            self.assertEqual(rec_sub["status"], "defective", rec_sub)
            reasons_sub = rec_sub["reasons"]
            self.assertIsInstance(reasons_sub, list, rec_sub)
            assert isinstance(reasons_sub, list)
            self.assertTrue(
                any(
                    isinstance(r, dict)
                    and r.get("code") == "overlapping-chunk"
                    and "Target.Chunks.Part" in str(r.get("message", ""))
                    and "Target.Sub" in str(r.get("message", ""))
                    for r in reasons_sub
                ),
                f"expected overlapping-chunk diagnostic for transcribing Target.Sub: {reasons_sub}",
            )

            # (c) Book with @[transcribes Target.Sub.r] importing Target.Chunks.Part without
            #     `transcribing` on arta_book (tests Transcription.checkTranscription directly),
            #     plus verifying Transcription.resultsOf excludes recorded chunks.
            book_tagged = ws_dir / "TaggedSub.lean"
            book_tagged.write_text(
                """import ArtaReader
import Target.Sub
import Target.Chunks.Part

namespace TaggedSub

arta_book

@[transcribes Target.Sub.r]
Lemma tagged_sub_r
  Let n ∈ Nat
  Then n = n
Proof
  Then n = n, as desired
    := rfl

end TaggedSub
"""
            )
            res_tagged = _run_tool(
                ws_dir, "check", str(book_tagged), "--json", "--trust-chunks", "Target"
            )
            self.assertEqual(res_tagged.returncode, 1, res_tagged.stderr + res_tagged.stdout)
            rec_tagged = json.loads(res_tagged.stdout)
            self.assertEqual(rec_tagged["status"], "defective", rec_tagged)
            reasons_tagged = rec_tagged["reasons"]
            self.assertIsInstance(reasons_tagged, list, rec_tagged)
            assert isinstance(reasons_tagged, list)
            self.assertTrue(
                any(
                    isinstance(r, dict)
                    and r.get("code") == "overlapping-chunk"
                    and "Target.Chunks.Part" in str(r.get("message", ""))
                    for r in reasons_tagged
                ),
                f"expected structured overlapping-chunk diagnostic for @[transcribes] tag: {reasons_tagged}",
            )

            # Direct probe: Transcription.resultsOf `Target excludes Target.Chunks.Part, and
            # Scope.admit refuses Target.Chunks.Part.copy under transcribing Target.Sub.
            probe_path = ws_dir / "R2F5Probe.lean"
            probe_path.write_text(
                """import ArtaReader.Transcription
import Target.Sub
import Target.Chunks.Part

open Lean Meta Arta.Prerequisites Arta.Transcription

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[
    { module := `ArtaReader.Transcription },
    { module := `Target.Sub },
    { module := `Target.Chunks.Part }
  ] {} (loadExts := true)
  let ctx : Core.Context := { fileName := "r2f5-probe", fileMap := default }
  -- resultsOf must not include Target.Chunks.Part.
  let (byMod, _) ← (resultsOf `Target).toIO ctx { env }
  if byMod.any (·.1 == `Target.Chunks.Part) then
    throw <| IO.userError "resultsOf included recorded external chunk Target.Chunks.Part"
  unless byMod.any (·.1 == `Target.Sub) do
    throw <| IO.userError "expected Target.Sub in resultsOf `Target"
  -- Scope.admit defense in depth: transcribing Target.Sub refuses Target.Chunks.Part.copy.
  let envBook := transcribedLibraries.addEntry
    (libraries.addEntry (env.setMainModule `ProbeBook) (`ProbeBook, .book))
    (`ProbeBook, `Target.Sub)
  let ((adm, _), _) ← (do
    let s ← scopeIn envBook none
    s.admit {} ``Target.Chunks.Part.copy).run {} {} |>.toIO ctx { env := envBook }
  match adm with
  | .error (.overlappingChunk `Target.Chunks.Part `Target) => pure ()
  | other => throw <| IO.userError s!"expected overlappingChunk, got {describeAdmission other}"
  return 0
"""
            )
            probe_res = _run_lean([lib_dir], "--run", str(probe_path), cwd=ws_dir)
            self.assertEqual(probe_res.returncode, 0, probe_res.stderr + probe_res.stdout)

            # (d) `dev scope --json --assume Target.Chunks.Part PlainTranscribingSub`.
            (ws_dir / "MyBook").mkdir(parents=True, exist_ok=True)
            (ws_dir / "MyBook" / "PlainTranscribingSub.lean").write_text(
                """import ArtaReader
import Target.Sub

namespace MyBook.PlainTranscribingSub

arta_book transcribing Target.Sub

Lemma clean_lemma
  Let n ∈ Nat
  Then n = n
Proof
  Then n = n, as desired
    := rfl

end MyBook.PlainTranscribingSub
"""
            )
            _compile_module(
                ws_dir,
                lib_dir,
                "MyBook/PlainTranscribingSub.lean",
                "MyBook/PlainTranscribingSub.olean",
            )
            scope_res = _run_tool(
                ws_dir,
                "dev",
                "scope",
                "--json",
                "--trust-chunks",
                "Target.Chunks",
                "--assume",
                "Target.Chunks.Part",
                "MyBook.PlainTranscribingSub",
            )
            self.assertEqual(scope_res.returncode, 1, scope_res.stderr + scope_res.stdout)
            scope_rows = _parse_json_lines(scope_res.stdout)
            self.assertTrue(
                any(
                    r.get("module") == "MyBook.PlainTranscribingSub"
                    and r.get("decl") is None
                    and r.get("constant") is None
                    and r.get("reason") == "overlappingChunk"
                    and r.get("externalChunk") == "Target.Chunks.Part"
                    and r.get("transcribed") == "Target.Sub"
                    and r.get("libraryRoot") == "Target"
                    for r in scope_rows
                ),
                f"expected overlappingChunk JSON row from dev scope --assume: {scope_rows}",
            )

    def test_r2_f5_disjoint_module_preserves_transcribed_namespace(self) -> None:
        """The positive control: external chunk ExtChunks.LatticeSource (root ExtChunks != NewLib)
        opening `namespace NewLib` is admitted by a book transcribing NewLib."""
        with tempfile.TemporaryDirectory() as tmp:
            ws_dir = Path(tmp).resolve() / "r2_f5_pos_ws"
            lib_dir = init_external_workspace(ws_dir, "r2f5Disjoint")

            (ws_dir / "NewLib").mkdir(parents=True, exist_ok=True)
            (ws_dir / "NewLib" / "Basic.lean").write_text(
                """namespace NewLib

theorem base_thm (n : Nat) : n = n := rfl

end NewLib
"""
            )
            _compile_module(ws_dir, lib_dir, "NewLib/Basic.lean", "NewLib/Basic.olean")

            (ws_dir / "ExtChunks").mkdir(parents=True, exist_ok=True)
            (ws_dir / "ExtChunks" / "LatticeSource.lean").write_text(
                """import ArtaReader.Libraries
import NewLib.Basic

namespace NewLib

arta_chunk external

abbrev latticeNat := Nat

theorem lattice_helper (n : latticeNat) : n = n := rfl

end NewLib
"""
            )
            _compile_module(
                ws_dir,
                lib_dir,
                "ExtChunks/LatticeSource.lean",
                "ExtChunks/LatticeSource.olean",
            )

            book_path = ws_dir / "DisjointBook.lean"
            book_path.write_text(
                """import ArtaReader
import NewLib.Basic
import ExtChunks.LatticeSource

namespace DisjointBook

arta_book transcribing NewLib

Lemma uses_disjoint_chunk_in_same_namespace
  Let n ∈ NewLib.latticeNat
  Then n = n
Proof
  By NewLib.lattice_helper, n = n, as desired
    := NewLib.lattice_helper n

end DisjointBook
"""
            )
            check_res = _run_tool(
                ws_dir, "check", str(book_path), "--prose-strict", "--junk=fail", "--json",
                "--trust-chunks", "ExtChunks",
            )
            self.assertEqual(check_res.returncode, 0, check_res.stderr + check_res.stdout)
            record = json.loads(check_res.stdout)
            self.assertEqual(record["status"], "accepted", record)
            self.assertEqual(record["stages"], BOOK, record)

            _compile_module(ws_dir, lib_dir, "DisjointBook.lean", "DisjointBook.olean")
            scope_res = _run_tool(
                ws_dir, "dev", "scope", "--json", "--trust-chunks", "ExtChunks", "DisjointBook"
            )
            self.assertEqual(scope_res.returncode, 0, scope_res.stderr + scope_res.stdout)
            self.assertEqual(_parse_json_lines(scope_res.stdout), [], scope_res.stdout)

    def test_r3_f4_chunk_sources_cannot_admit_transcribed_direct_projection(self) -> None:
        """`arta_plumbing ... sources TargetSrc.inlineBox` in an external chunk
        cannot admit direct `TargetSrc.inlineBox.property` in an untagged proof of a book
        transcribing TargetSrc; @[transcribes] still admits it subject to order."""
        with tempfile.TemporaryDirectory() as tmp:
            ws_dir = Path(tmp).resolve() / "r3_f4_ws"
            lib_dir = init_external_workspace(ws_dir, "r3f4Guard")

            (ws_dir / "TargetSrc").mkdir(parents=True, exist_ok=True)
            (ws_dir / "TargetSrc" / "Basic.lean").write_text(
                """namespace TargetSrc

def inlineBox : { n : Nat // n = 0 } := ⟨0, rfl⟩

theorem later : inlineBox.val = 0 := inlineBox.property

end TargetSrc
"""
            )
            _compile_module(ws_dir, lib_dir, "TargetSrc/Basic.lean", "TargetSrc/Basic.olean")

            (ws_dir / "ExtChunks").mkdir(parents=True, exist_ok=True)
            (ws_dir / "ExtChunks" / "SourcePermit.lean").write_text(
                """import ArtaReader.ScopeRegistry
import TargetSrc.Basic

namespace ExtChunks.SourcePermit

arta_chunk external

arta_plumbing "source permit" sources TargetSrc.inlineBox

end ExtChunks.SourcePermit
"""
            )
            _compile_module(
                ws_dir,
                lib_dir,
                "ExtChunks/SourcePermit.lean",
                "ExtChunks/SourcePermit.olean",
            )

            # Negative: untagged lemma with SourcePermit imported is STILL refused (Reason.site).
            book_with_chunk = ws_dir / "DirectProjWithChunk.lean"
            book_with_chunk.write_text(
                """import ArtaReader
import TargetSrc.Basic
import ExtChunks.SourcePermit

namespace DirectProjWithChunk

arta_book transcribing TargetSrc

Lemma direct_proj
  TargetSrc.inlineBox.val = 0
Proof
  Then TargetSrc.inlineBox.val = 0, as desired
    := TargetSrc.inlineBox.property

end DirectProjWithChunk
"""
            )
            res_with = _run_tool(
                ws_dir, "check", str(book_with_chunk), "--prose-strict", "--junk=fail", "--json",
                "--trust-chunks", "ExtChunks",
            )
            self.assertEqual(res_with.returncode, 1, res_with.stderr + res_with.stdout)
            rec_with = json.loads(res_with.stdout)
            self.assertEqual(rec_with["status"], "defective", rec_with)
            reasons_with = rec_with["reasons"]
            self.assertIsInstance(reasons_with, list, rec_with)
            assert isinstance(reasons_with, list)
            self.assertTrue(
                any(
                    isinstance(r, dict)
                    and "TargetSrc.inlineBox" in str(r.get("message", ""))
                    and "a proof taken out of the value of" in str(r.get("message", ""))
                    for r in reasons_with
                ),
                f"expected Reason.site refusal on TargetSrc.inlineBox even with chunk sources: {reasons_with}",
            )

            # Control without SourcePermit: same Reason.site refusal.
            book_without_chunk = ws_dir / "DirectProjWithoutChunk.lean"
            book_without_chunk.write_text(
                """import ArtaReader
import TargetSrc.Basic

namespace DirectProjWithoutChunk

arta_book transcribing TargetSrc

Lemma direct_proj
  TargetSrc.inlineBox.val = 0
Proof
  Then TargetSrc.inlineBox.val = 0, as desired
    := TargetSrc.inlineBox.property

end DirectProjWithoutChunk
"""
            )
            res_without = _run_tool(
                ws_dir, "check", str(book_without_chunk), "--prose-strict", "--junk=fail", "--json",
                "--trust-chunks", "ExtChunks",
            )
            self.assertEqual(res_without.returncode, 1, res_without.stderr + res_without.stdout)
            rec_without = json.loads(res_without.stdout)
            self.assertTrue(
                any(
                    isinstance(r, dict)
                    and "TargetSrc.inlineBox" in str(r.get("message", ""))
                    and "a proof taken out of the value of" in str(r.get("message", ""))
                    for r in rec_without["reasons"]
                ),
                f"expected Reason.site refusal without chunk: {rec_without['reasons']}",
            )

            # Positive: @[transcribes TargetSrc.later] in the book still permits TargetSrc.inlineBox.property.
            book_transcribes = ws_dir / "TranscribesProj.lean"
            book_transcribes.write_text(
                """import ArtaReader
import TargetSrc.Basic
import ExtChunks.SourcePermit

namespace TranscribesProj

arta_book transcribing TargetSrc

@[transcribes TargetSrc.later]
Lemma transcribes_later
  TargetSrc.inlineBox.val = 0
Proof
  Then TargetSrc.inlineBox.val = 0, as desired
    := TargetSrc.inlineBox.property

end TranscribesProj
"""
            )
            res_trans = _run_tool(
                ws_dir, "check", str(book_transcribes), "--prose-strict", "--junk=fail", "--json",
                "--trust-chunks", "ExtChunks",
            )
            self.assertEqual(res_trans.returncode, 0, res_trans.stderr + res_trans.stdout)
            rec_trans = json.loads(res_trans.stdout)
            self.assertEqual(rec_trans["status"], "accepted", rec_trans)
            self.assertEqual(rec_trans["stages"], BOOK, rec_trans)

    def test_r3_f4_non_transcribed_sources_disclosed_per_use(self) -> None:
        """The positive controls: a non-transcribed
        `arta_plumbing ... sources Upstream.box` in an external chunk is disclosed per use as
        `rests on <desc> (<chunk>, external chunk)` both by itself (single-source disclosure)
        and alongside an ordinary `arta_plumbing` registration (dual disclosure)."""
        with tempfile.TemporaryDirectory() as tmp:
            ws_dir = Path(tmp).resolve() / "r3_f4_pos_ws"
            lib_dir = init_external_workspace(ws_dir, "r3f4NonTranscribed")

            (ws_dir / "Upstream").mkdir(parents=True, exist_ok=True)
            (ws_dir / "Upstream" / "Basic.lean").write_text(
                """namespace Upstream

def box : { n : Nat // n = 0 } := ⟨0, rfl⟩

end Upstream
"""
            )
            _compile_module(ws_dir, lib_dir, "Upstream/Basic.lean", "Upstream/Basic.olean")

            (ws_dir / "ExtChunks").mkdir(parents=True, exist_ok=True)
            (ws_dir / "ExtChunks" / "SourcePermit.lean").write_text(
                """import ArtaReader.ScopeRegistry
import Upstream.Basic

namespace ExtChunks.SourcePermit

arta_chunk external

arta_plumbing "upstream source permit" sources Upstream.box

end ExtChunks.SourcePermit
"""
            )
            _compile_module(
                ws_dir,
                lib_dir,
                "ExtChunks/SourcePermit.lean",
                "ExtChunks/SourcePermit.olean",
            )

            (ws_dir / "ExtChunks" / "SourceAndOrdinary.lean").write_text(
                """import ArtaReader.ScopeRegistry
import Upstream.Basic

namespace ExtChunks.SourceAndOrdinary

arta_chunk external

arta_plumbing "upstream source permit" sources Upstream.box
arta_plumbing "upstream ordinary" Upstream.box

end ExtChunks.SourceAndOrdinary
"""
            )
            _compile_module(
                ws_dir,
                lib_dir,
                "ExtChunks/SourceAndOrdinary.lean",
                "ExtChunks/SourceAndOrdinary.olean",
            )

            with self.subTest(case="single_source_only"):
                book_single = ws_dir / "UpstreamUserSingle.lean"
                book_single.write_text(
                    """import ArtaReader
import ExtChunks.SourcePermit

namespace UpstreamUserSingle

arta_book

Lemma uses_upstream_box
  Upstream.box.val = 0
Proof
  Then Upstream.box.val = 0, as desired
    := Upstream.box.property

end UpstreamUserSingle
"""
                )
                res_json = _run_tool(
                    ws_dir, "check", str(book_single), "--prose-strict", "--junk=fail", "--json",
                    "--trust-chunks", "ExtChunks",
                )
                self.assertEqual(res_json.returncode, 0, res_json.stderr + res_json.stdout)
                record = json.loads(res_json.stdout)
                self.assertEqual(record["status"], "accepted", record)
                self.assertEqual(record["stages"], BOOK, record)
                qualifications = record["qualifications"]
                self.assertIsInstance(qualifications, list, record)
                assert isinstance(qualifications, list)
                expected_note = (
                    "rests on upstream source permit (ExtChunks.SourcePermit, external chunk)"
                )
                self.assertTrue(
                    any(isinstance(q, str) and expected_note in q for q in qualifications),
                    f"expected {expected_note!r} in qualifications: {qualifications}",
                )

                res_text = _run_tool(
                    ws_dir, "check", str(book_single), "--prose-strict", "--junk=fail",
                    "--trust-chunks", "ExtChunks",
                )
                self.assertEqual(res_text.returncode, 0, res_text.stderr + res_text.stdout)
                self.assertIn(expected_note, res_text.stdout)

            with self.subTest(case="source_and_ordinary_dual"):
                book_dual = ws_dir / "UpstreamUserDual.lean"
                book_dual.write_text(
                    """import ArtaReader
import ExtChunks.SourceAndOrdinary

namespace UpstreamUserDual

arta_book

Lemma uses_upstream_box
  Upstream.box.val = 0
Proof
  Then Upstream.box.val = 0, as desired
    := Upstream.box.property

end UpstreamUserDual
"""
                )
                res_json = _run_tool(
                    ws_dir, "check", str(book_dual), "--prose-strict", "--junk=fail", "--json",
                    "--trust-chunks", "ExtChunks",
                )
                self.assertEqual(res_json.returncode, 0, res_json.stderr + res_json.stdout)
                record = json.loads(res_json.stdout)
                self.assertEqual(record["status"], "accepted", record)
                self.assertEqual(record["stages"], BOOK, record)
                qualifications = record["qualifications"]
                self.assertIsInstance(qualifications, list, record)
                assert isinstance(qualifications, list)
                expected_source = (
                    "upstream source permit (ExtChunks.SourceAndOrdinary, external chunk)"
                )
                expected_ordinary = (
                    "upstream ordinary (ExtChunks.SourceAndOrdinary, external chunk)"
                )
                self.assertTrue(
                    any(
                        isinstance(q, str)
                        and "rests on" in q
                        and expected_source in q
                        and expected_ordinary in q
                        for q in qualifications
                    ),
                    f"expected both {expected_source!r} and {expected_ordinary!r} in qualifications: {qualifications}",
                )

                res_text = _run_tool(
                    ws_dir, "check", str(book_dual), "--prose-strict", "--junk=fail",
                    "--trust-chunks", "ExtChunks",
                )
                self.assertEqual(res_text.returncode, 0, res_text.stderr + res_text.stdout)
                self.assertTrue(
                    any(
                        "rests on" in line
                        and expected_source in line
                        and expected_ordinary in line
                        for line in res_text.stdout.splitlines()
                    ),
                    f"expected plain-text line with 'rests on', {expected_source!r}, and {expected_ordinary!r}: {res_text.stdout}",
                )

    def test_r3_f7_no_setup_checks_on_standalone_external_chunk(self) -> None:
        """`Setup.Refusal.appliesTo _ (some .externalChunk) = false` disables all setup
        refusals (including includeRefusals and #eval) on standalone external chunks, while books,
        shipped chunks and drafts keep their setup rules."""
        with tempfile.TemporaryDirectory() as tmp:
            ws_dir = Path(tmp).resolve() / "r3_f7_ws"
            lib_dir = init_external_workspace(
                ws_dir, "r3f7Setup", library("ExtChunks", ".", "ExtChunks"))

            (ws_dir / "ExtChunks").mkdir(parents=True, exist_ok=True)
            ext_chunk = ws_dir / "ExtChunks" / "WithSetup.lean"
            ext_chunk.write_text(
                """import ArtaReader

namespace ExtChunks.WithSetup

arta_chunk external

section
variable (h : True)
include h
theorem uses_included_var : True := h
end

#eval 0

end ExtChunks.WithSetup
"""
            )
            ext_res = _run_tool(ws_dir, "check", str(ext_chunk), "--json")
            self.assertEqual(ext_res.returncode, 0, ext_res.stderr + ext_res.stdout)
            ext_rec = json.loads(ext_res.stdout)
            self.assertEqual(ext_rec["status"], "accepted", ext_rec)
            self.assertEqual(ext_rec["scope"], "external chunk, scope unchecked", ext_rec)
            self.assertEqual(ext_rec["stages"]["scope"], "unchecked", ext_rec)
            self.assertEqual(ext_rec["reasons"], [], ext_rec)

            # Control 1: same non-instance `include h` in an `arta_book` still fails setup check.
            book_with_include = ws_dir / "BookWithInclude.lean"
            book_with_include.write_text(
                """import ArtaReader

namespace BookWithInclude

arta_book

section
variable (h : True)
include h
Lemma trivial_included
  Then True
Proof
  Then True, as desired
    := h
end

end BookWithInclude
"""
            )
            book_res = _run_tool(ws_dir, "check", str(book_with_include), "--json")
            self.assertEqual(book_res.returncode, 1, book_res.stderr + book_res.stdout)
            book_rec = json.loads(book_res.stdout)
            self.assertEqual(book_rec["status"], "defective", book_rec)
            self.assertTrue(
                any(
                    isinstance(r, dict)
                    and r.get("code") == "setup"
                    and "include h" in str(r.get("message", ""))
                    for r in book_rec["reasons"]
                ),
                f"expected setup refusal on book `include h`: {book_rec['reasons']}",
            )

            # Control 2: real shipped-style Almanac module with non-instance `include h` fails
            # elaboration via `Setup.linter` (`includeRefusals`, applies := .library).
            shipped_chunk = ws_dir / "ArtaReader" / "Almanac" / "ShippedIncludeControl.lean"
            shipped_chunk.parent.mkdir(parents=True, exist_ok=True)
            shipped_chunk.write_text(
                """import ArtaReader

namespace Arta.Almanac.ShippedIncludeControl

arta_chunk

section
variable (h : True)
include h
theorem uses_included_var : True := h
end

end Arta.Almanac.ShippedIncludeControl
"""
            )
            shipped_res = _run_lean(
                [lib_dir],
                "-DautoImplicit=false",
                "-R",
                str(ws_dir),
                str(shipped_chunk),
                cwd=ws_dir,
            )
            self.assertNotEqual(
                shipped_res.returncode,
                0,
                f"expected shipped-style chunk `include h` to fail elaboration:\n"
                f"{shipped_res.stdout}\n{shipped_res.stderr}",
            )
            self.assertIn(
                "include h",
                shipped_res.stderr + shipped_res.stdout,
                f"expected `include h` setup error on shipped-style chunk:\n"
                f"{shipped_res.stdout}\n{shipped_res.stderr}",
            )

            # Control 3: direct Lean check of Setup.Refusal.appliesTo: every kind of refusal in a book, in a
            # shipped chunk, in an external one, which has none, and in a draft.
            probe_path = ws_dir / "SetupPolicyProbe.lean"
            probe_path.write_text(
                """import ArtaReader.Setup

open Lean Arta.Setup Arta.Prerequisites

#eval show IO Unit from do
  let files : List (Option LibraryKind) := [some .book, some .chunk, some .externalChunk, none]
  let policy : List (Applies × List Bool) := [
    (.file, [true, true, false, true]), (.library, [true, true, false, false]),
    (.text, [true, false, false, true]), (.book, [true, false, false, false])]
  for (applies, expected) in policy do
    let refusal : Arta.Setup.Refusal := { ref := .missing, message := "", applies }
    let actual := files.map refusal.appliesTo
    unless actual == expected do
      throw <| IO.userError s!"a refusal for {repr applies} applies to {repr files} as {actual}, not {expected}"
"""
            )
            probe_res = _run_lean([lib_dir], "-DautoImplicit=false", str(probe_path), cwd=ws_dir)
            self.assertEqual(probe_res.returncode, 0, probe_res.stderr + probe_res.stdout)

    def test_r3_f9_declaration_refusals_vs_inert_imported_tags(self) -> None:
        """Distinguish registrations rejected on declaration (arta_theory,
        register_junk_convention, bare arta_chunk outside Almanac, arta_chunk external in
        reservedExternalRoots, kind-lock mixing) from inert imported tags (@[simp] on chunk's own
        theorem, @[plumbing_class], @[justification_closer])."""
        with tempfile.TemporaryDirectory() as tmp:
            ws_dir = Path(tmp).resolve() / "r3_f9_ws"
            lib_dir = init_external_workspace(ws_dir, "r3f9Mechanisms")

            (ws_dir / "ExtChunks").mkdir(parents=True, exist_ok=True)

            # (a) Rejected on declaration: each fails Lean elaboration with the expected reason.
            declaration_failures: list[tuple[str, str, str, str]] = [
                (
                    "arta_theory_in_external_chunk",
                    "ExtChunks/BadTheory.lean",
                    """import ArtaReader.ScopeRegistry

namespace ExtChunks.BadTheory

arta_chunk external

arta_theory "forbidden external theory"
  lemmas Nat.add_zero

end ExtChunks.BadTheory
""",
                    "only a shipped chunk of the Almanac declares a theory",
                ),
                (
                    "arta_plumbing_in_a_book",
                    "ExtChunks/PlumbingBook.lean",
                    """import ArtaReader

namespace ExtChunks.PlumbingBook

arta_book

arta_plumbing "zero" Nat.zero

end ExtChunks.PlumbingBook
""",
                    "Put it in a file of its own that begins with `arta_chunk external`, and import that file",
                ),
                (
                    "register_junk_convention_in_external_chunk",
                    "ExtChunks/BadJunkConv.lean",
                    """import ArtaReader

namespace ExtChunks.BadJunkConv

arta_chunk external

register_junk_convention "external truncated subtraction" for "truncated subtraction" on Nat
    at "x0 < x1"
  ext_sub : ∀ a b : Nat, a < b → a - b = 0 := fun _ _ h => Nat.sub_eq_zero_of_le h.le

end ExtChunks.BadJunkConv
""",
                    "only the Almanac's chunks",
                ),
                (
                    "bare_arta_chunk_outside_almanac",
                    "ExtChunks/BareChunk.lean",
                    """import ArtaReader.Libraries

namespace ExtChunks.BareChunk

arta_chunk

end ExtChunks.BareChunk
""",
                    "arta_chunk external",
                ),
                (
                    "external_chunk_in_reserved_root_artareader",
                    "ArtaReader/BadExt.lean",
                    """import ArtaReader.Libraries

namespace ArtaReader.BadExt

arta_chunk external

end ArtaReader.BadExt
""",
                    "reserved root",
                ),
                (
                    "external_chunk_in_reserved_root_mathlib",
                    "Mathlib/BadExt.lean",
                    """import ArtaReader.Libraries

namespace Mathlib.BadExt

arta_chunk external

end Mathlib.BadExt
""",
                    "reserved root",
                ),
                (
                    "mix_book_and_external_chunk",
                    "ExtChunks/MixedBookExt.lean",
                    """import ArtaReader

namespace ExtChunks.MixedBookExt

arta_book
arta_chunk external

end ExtChunks.MixedBookExt
""",
                    "this file says both `arta_book` and `arta_chunk external`",
                ),
                (
                    "mix_external_chunk_and_book",
                    "ExtChunks/MixedExtBook.lean",
                    """import ArtaReader

namespace ExtChunks.MixedExtBook

arta_chunk external
arta_book

end ExtChunks.MixedExtBook
""",
                    "this file says both `arta_chunk external` and `arta_book`",
                ),
            ]
            for label, rel_path, source, expected_msg in declaration_failures:
                with self.subTest(rejected_on_declaration=label):
                    file_path = ws_dir / rel_path
                    file_path.parent.mkdir(parents=True, exist_ok=True)
                    file_path.write_text(source)
                    proc = _run_lean(
                        [lib_dir],
                        "-DautoImplicit=false",
                        "-R",
                        str(ws_dir),
                        str(file_path),
                        cwd=ws_dir,
                    )
                    self.assertNotEqual(
                        proc.returncode,
                        0,
                        f"expected elaboration failure for {label}, got exit 0:\n{proc.stdout}\n{proc.stderr}",
                    )
                    self.assertIn(
                        expected_msg,
                        proc.stderr + proc.stdout,
                        f"unexpected error for {label}:\n{proc.stdout}\n{proc.stderr}",
                    )

            # (b) Inert imported tags: external chunk elaborates cleanly, and importing book ignores tags.
            tagged_chunk = ws_dir / "ExtChunks" / "TaggedChunk.lean"
            tagged_chunk.write_text(
                """import ArtaReader

namespace ExtChunks.TaggedChunk

arta_chunk external

def extOpaquePred (n : Nat) : Prop := n = n

@[simp]
theorem ext_own_simp (n : Nat) : extOpaquePred n := rfl

class ExtPlumbClass (α : Type) : Prop where
  ok : True

attribute [plumbing_class] ExtPlumbClass

syntax (name := extCloserTac) "ext_closer_tac" : tactic

attribute [justification_closer] extCloserTac

end ExtChunks.TaggedChunk
"""
            )
            _compile_module(
                ws_dir,
                lib_dir,
                "ExtChunks/TaggedChunk.lean",
                "ExtChunks/TaggedChunk.olean",
            )

            # Direct Lean probe confirming all three tags are inert inside an importing book.
            inert_probe = ws_dir / "InertTagsProbe.lean"
            inert_probe.write_text(
                """import ArtaReader
import ExtChunks.TaggedChunk

open Lean Meta Arta.Prerequisites

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[
    { module := `ArtaReader },
    { module := `ExtChunks.TaggedChunk }
  ] {} (loadExts := true)
  let envBook := libraries.addEntry (env.setMainModule `BookCheckingInert) (`BookCheckingInert, .book)
  let ctx : Core.Context := { fileName := "inert-probe", fileMap := default }
  let ((isSimpRule, _), _) ← (do
    let s ← scopeIn envBook none
    s.isRule ``ExtChunks.TaggedChunk.ext_own_simp).run {} {} |>.toIO ctx { env := envBook }
  if isSimpRule then
    throw <| IO.userError "external chunk's own @[simp] theorem must be inert in Scope.isRule"
  if Arta.Plumbing.isPlumbingClass envBook ``ExtChunks.TaggedChunk.ExtPlumbClass then
    throw <| IO.userError "external chunk's @[plumbing_class] must be inert in a book"
  if (Arta.Justification.table envBook).any (·.kind == ``ExtChunks.TaggedChunk.extCloserTac) then
    throw <| IO.userError "external chunk's @[justification_closer] must be inert in a book"
  return 0
"""
            )
            inert_res = _run_lean([lib_dir], "--run", str(inert_probe), cwd=ws_dir)
            self.assertEqual(inert_res.returncode, 0, inert_res.stderr + inert_res.stdout)

            # End-to-end book check: confined `by simp` does NOT see ExtChunks.TaggedChunk.ext_own_simp.
            book_using_simp = ws_dir / "BookInertSimp.lean"
            book_using_simp.write_text(
                """import ArtaReader
import ExtChunks.TaggedChunk

namespace BookInertSimp

arta_book

Lemma cannot_use_inert_chunk_simp
  Let n ∈ Nat
  Then ExtChunks.TaggedChunk.extOpaquePred n
Proof
  Then ExtChunks.TaggedChunk.extOpaquePred n, as desired
    := by simp

end BookInertSimp
"""
            )
            simp_res = _run_tool(
                ws_dir, "check", str(book_using_simp), "--json", "--trust-chunks", "ExtChunks"
            )
            self.assertEqual(simp_res.returncode, 1, simp_res.stderr + simp_res.stdout)
            simp_rec = json.loads(simp_res.stdout)
            self.assertEqual(simp_rec["status"], "defective", simp_rec)
            simp_reasons = simp_rec["reasons"]
            self.assertIsInstance(simp_reasons, list, simp_rec)
            assert isinstance(simp_reasons, list)
            self.assertTrue(
                any(
                    isinstance(r, dict)
                    and "`simp` made no progress" in str(r.get("message", ""))
                    for r in simp_reasons
                ),
                f"expected actual `` `simp` made no progress `` failure, got: {simp_reasons}",
            )

    def test_r2_f2_shipped_chunk_parity_and_order_probe(self) -> None:
        """The overlap, order, and coverage rules apply to `.externalChunk` only, not shipped Almanac
        `.chunk` modules. Shipped.lean and Coverage.lean are pinned to the exact verdicts, stages,
        and messages that they had before those rules; the order
        probe finds `Arta.Almanac.Naturals.power_succ` in both `resultsOf` and
        `libraryResultsUsed`; and the explicit `transcribing ArtaReader` ban stays."""
        with tempfile.TemporaryDirectory() as tmp:
            ws_dir = Path(tmp).resolve() / "r2_f2_ws"
            lib_dir = init_external_workspace(ws_dir, "r2f2ShippedParity")

            shipped_path = ws_dir / "Shipped.lean"
            shipped_path.write_text(
                """import ArtaReader
import ArtaReader.Almanac.Naturals

namespace Read
arta_book

@[transcribes Arta.Almanac.Naturals.power_succ]
Lemma step
  Let a, n ∈ ℕ
  Then a ^ (n + 1) = a ^ n ⋅ a
Proof
  Then a ^ (n + 1) = a ^ n ⋅ a, as desired
    := rfl

end Read
"""
            )
            with self.subTest(case="shipped_book_parity_05c112c"):
                res = _run_tool(
                    ws_dir, "check", str(shipped_path), "--prose-strict", "--junk=fail", "--json"
                )
                self.assertEqual(res.returncode, 0, res.stderr + res.stdout)
                rec = json.loads(res.stdout)
                self.assertEqual(rec["status"], "accepted", rec)
                self.assertEqual(rec["stages"], BOOK, rec)
                self.assertEqual(rec["reasons"], [], rec)
                self.assertEqual(
                    rec["summary"],
                    "1 sentence justified, proofs correspond to their text, standard axioms only",
                    rec,
                )
                self.assertEqual(
                    rec["qualifications"],
                    [
                        "  Read.step: rests on the classes of Mathlib.Algebra.Group.Defs and its "
                        "monoid and semigroup bases (ArtaReader.Almanac.Naturals)"
                    ],
                    rec,
                )
                _compile_module(ws_dir, lib_dir, "Shipped.lean", "Shipped.olean")
                scope_res = _run_tool(ws_dir, "dev", "scope", "--json", "Shipped")
                self.assertEqual(scope_res.returncode, 0, scope_res.stderr + scope_res.stdout)
                self.assertEqual(_parse_json_lines(scope_res.stdout), [], scope_res.stdout)

            coverage_path = ws_dir / "Coverage.lean"
            coverage_path.write_text(
                """import ArtaReader
import ArtaReader.Almanac.Calculation

namespace Read
arta_book

Lemma one
  Let n ∈ Nat
  Then n = n
Proof
  Then n = n, as desired
    := rfl

transcriptions_complete ArtaReader.Almanac.Calculation
end Read
"""
            )
            no_directive_path = ws_dir / "NoDirective.lean"
            no_directive_path.write_text(
                """import ArtaReader
import ArtaReader.Almanac.Calculation

namespace Read
arta_book

Lemma one
  Let n ∈ Nat
  Then n = n
Proof
  Then n = n, as desired
    := rfl

end Read
"""
            )
            with self.subTest(case="coverage_book_parity_05c112c"):
                for label, path in [("Coverage", coverage_path), ("NoDirective", no_directive_path)]:
                    res = _run_tool(
                        ws_dir, "check", str(path), "--prose-strict", "--junk=fail", "--json"
                    )
                    self.assertEqual(res.returncode, 0, f"{label}: {res.stderr}{res.stdout}")
                    rec = json.loads(res.stdout)
                    self.assertEqual(rec["status"], "accepted", rec)
                    self.assertEqual(rec["stages"], BOOK, rec)
                    self.assertEqual(rec["reasons"], [], rec)
                    self.assertEqual(rec["qualifications"], [], rec)
                    self.assertEqual(
                        rec["summary"],
                        "1 sentence justified, proofs correspond to their text, standard axioms only",
                        rec,
                    )

            order_probe = ws_dir / "OrderProbe.lean"
            order_probe.write_text(
                """import ArtaReader
import ArtaReader.Almanac.Naturals

open Lean Meta Arta.Transcription
unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{module := `ArtaReader}, {module := `ArtaReader.Almanac.Naturals}] {} (loadExts := true)
  let env := env.setMainModule `Read
  let ctx : Core.Context := {fileName := "order", fileMap := default}
  let task : MetaM Unit := do
    let name := ``Arta.Almanac.Naturals.power_succ
    let target ← libraryOf name
    let results ← resultsOf `ArtaReader.Almanac.Naturals
    let used ← libraryResultsUsed target (mkConst name)
    let recognized ← isResult name
    IO.println s!"result {name} recognized {recognized}, target {target}, modules {results.size}, in coverage {results.any (fun e => e.2.contains name)}, in proof walk {used.contains name}"
  let _ ← task.run {} {} |>.toIO ctx {env}
"""
            )
            with self.subTest(case="order_probe_finds_shipped_power_succ"):
                probe_res = _run_lean([lib_dir], "--run", str(order_probe), cwd=ws_dir)
                self.assertEqual(probe_res.returncode, 0, probe_res.stderr + probe_res.stdout)
                self.assertIn(
                    "result Arta.Almanac.Naturals.power_succ recognized true, target ArtaReader, "
                    "modules 1, in coverage true, in proof walk true",
                    probe_res.stdout,
                )

            with self.subTest(case="explicit_transcribing_artareader_ban_preserved"):
                banned_path = ws_dir / "TranscribingArtaReader.lean"
                banned_path.write_text(
                    """import ArtaReader
import ArtaReader.Almanac.Naturals

namespace Read
arta_book transcribing ArtaReader

Lemma one
  Let n ∈ Nat
  Then n = n
Proof
  Then n = n, as desired
    := rfl

end Read
"""
                )
                res = _run_tool(ws_dir, "check", str(banned_path), "--json")
                self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
                rec = json.loads(res.stdout)
                self.assertEqual(rec["status"], "defective", rec)
                self.assertEqual(
                    rec["stages"],
                    {"frontend": "failed", "validation": "unreached", "scope": "unreached"},
                    rec,
                )
                reasons = rec["reasons"]
                self.assertIsInstance(reasons, list, rec)
                assert isinstance(reasons, list)
                self.assertTrue(
                    any(
                        isinstance(r, dict)
                        and "a book does not transcribe ArtaReader" in str(r.get("message", ""))
                        for r in reasons
                    ),
                    f"expected explicit transcribing ArtaReader ban refusal: {reasons}",
                )

    def test_r2_f1_tagged_overlap_roots_from_pairs_and_loaded_modules(self) -> None:
        """One function derives a tag's overlap roots from the book's recorded `(target, decl)`
        pairs and the loaded modules, and no root is recorded. Covers (1) a book compiled before any
        root field existed, (2) a target moved to another library root (`Pine.Sub`) while
        `Tagged.olean` stays fixed, and (3) an unresolvable target refused with 'rebuild the
        book'."""
        with tempfile.TemporaryDirectory() as tmp:
            ws_dir = Path(tmp).resolve() / "r2_f1_ws"
            lib_dir = init_external_workspace(ws_dir, "r2f1OneSourceOfRoots")

            identity_src = """namespace Birch

theorem r (n : Nat) : n = n := rfl

end Birch
"""
            (ws_dir / "Birch").mkdir(parents=True, exist_ok=True)
            (ws_dir / "Birch" / "Sub.lean").write_text(identity_src)
            _compile_module(ws_dir, lib_dir, "Birch/Sub.lean", "Birch/Sub.olean")

            (ws_dir / "Birch" / "More.lean").write_text(
                """import ArtaReader.Libraries

namespace Birch.More

arta_chunk external

end Birch.More
"""
            )
            _compile_module(ws_dir, lib_dir, "Birch/More.lean", "Birch/More.olean")

            (ws_dir / "Pine").mkdir(parents=True, exist_ok=True)
            (ws_dir / "Pine" / "Sub.lean").write_text(identity_src)
            _compile_module(ws_dir, lib_dir, "Pine/Sub.lean", "Pine/Sub.olean")

            (ws_dir / "Pine" / "More.lean").write_text(
                """import ArtaReader.Libraries

namespace Pine.More

arta_chunk external

end Pine.More
"""
            )
            _compile_module(ws_dir, lib_dir, "Pine/More.lean", "Pine/More.olean")

            (ws_dir / "Outside.lean").write_text(
                """import ArtaReader.Libraries

namespace Outside

arta_chunk external

end Outside
"""
            )
            _compile_module(ws_dir, lib_dir, "Outside.lean", "Outside.olean")

            (ws_dir / "Bridge.lean").write_text("import Birch.Sub\n")
            _compile_module(ws_dir, lib_dir, "Bridge.lean", "Bridge.olean")

            # Variant 1: book compiled before any recorded-root field existed:
            # writes `LegacyTagged.olean` importing `ArtaReader` and `Bridge` with `(Birch.r,
            # Read.one)` in `Arta.Transcription.extension` and `Read.one` in `transcriptionDecls`,
            # and NO separate root-extension entry.
            legacy_builder = ws_dir / "BuildLegacyTagged.lean"
            legacy_olean = lib_dir / "LegacyTagged.olean"
            legacy_builder.write_text(
                f"""import ArtaReader
import Bridge

open Lean

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{{ module := `ArtaReader }}, {{ module := `Bridge }}] {{}} (loadExts := true)
  let env := env.setMainModule `LegacyTagged
  let nat := mkConst ``Nat
  let eqType := mkForall `n .default nat (mkApp3 (mkConst ``Eq [Level.succ .zero]) nat (mkBVar 0) (mkBVar 0))
  let eqVal := mkLambda `n .default nat (mkApp2 (mkConst ``Eq.refl [Level.succ .zero]) nat (mkBVar 0))
  let decl := Declaration.thmDecl {{ name := `Read.one, levelParams := [], type := eqType, value := eqVal }}
  let ctx : Core.Context := {{ fileName := "build-legacy", fileMap := default }}
  let (_, st) ← (do
    addDecl decl
    modifyEnv fun env =>
      let env := Arta.Prerequisites.libraries.addEntry env (`LegacyTagged, .book)
      let env := Arta.Prerequisites.transcribedLibraries.addEntry env (`LegacyTagged, `Bridge)
      let env := Arta.Transcription.extension.addEntry env (`Birch.r, `Read.one)
      Arta.Prerequisites.transcriptionDecls.addEntry env `Read.one).toIO ctx {{ env }}
  writeModule st.env {json.dumps(str(legacy_olean))}
  return 0
"""
            )
            build_legacy_res = _run_lean([lib_dir], "--run", str(legacy_builder), cwd=ws_dir)
            self.assertEqual(
                build_legacy_res.returncode, 0, build_legacy_res.stderr + build_legacy_res.stdout
            )
            legacy_bytes = legacy_olean.read_bytes()

            with self.subTest(case="variant1_legacy_assume_disjoint_outside"):
                res_out = _run_tool(
                    ws_dir, "dev", "scope", "--json", "--trust-chunks", "Outside",
                    "--assume", "Outside", "LegacyTagged",
                )
                self.assertEqual(res_out.returncode, 0, res_out.stderr + res_out.stdout)
                self.assertEqual(_parse_json_lines(res_out.stdout), [], res_out.stdout)

            with self.subTest(case="variant1_legacy_assume_birch_more"):
                res = _run_tool(
                    ws_dir, "dev", "scope", "--json", "--trust-chunks", "Birch.More",
                    "--assume", "Birch.More", "LegacyTagged",
                )
                self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
                rows = _parse_json_lines(res.stdout)
                self.assertTrue(
                    any(
                        r.get("module") == "LegacyTagged"
                        and r.get("decl") is None
                        and r.get("constant") is None
                        and r.get("reason") == "overlappingChunk"
                        and r.get("externalChunk") == "Birch.More"
                        and r.get("libraryRoot") == "Birch"
                        for r in rows
                    ),
                    f"expected overlappingChunk for legacy book via --assume Birch.More: {rows}",
                )

            (ws_dir / "Bridge.lean").write_text("import Birch.Sub\nimport Birch.More\n")
            _compile_module(ws_dir, lib_dir, "Bridge.lean", "Bridge.olean")

            with self.subTest(case="variant1_legacy_stale_bridge_birch_more"):
                res = _run_tool(
                    ws_dir, "dev", "scope", "--json", "--trust-chunks", "Birch.More", "LegacyTagged"
                )
                self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
                rows = _parse_json_lines(res.stdout)
                self.assertTrue(
                    any(
                        r.get("module") == "LegacyTagged"
                        and r.get("decl") is None
                        and r.get("constant") is None
                        and r.get("reason") == "overlappingChunk"
                        and r.get("externalChunk") == "Birch.More"
                        and r.get("libraryRoot") == "Birch"
                        for r in rows
                    ),
                    f"expected overlappingChunk for legacy book via stale bridge: {rows}",
                )
            self.assertEqual((lib_dir / "LegacyTagged.olean").read_bytes(), legacy_bytes)

            # Variant 2: head throughout. Keep `Tagged.olean` fixed while rebuilding Bridge to
            # import `Pine.Sub` (defining the same `Birch.r`) instead of `Birch.Sub`.
            (ws_dir / "Bridge.lean").write_text("import Birch.Sub\n")
            _compile_module(ws_dir, lib_dir, "Bridge.lean", "Bridge.olean")

            tagged_path = ws_dir / "Tagged.lean"
            tagged_path.write_text(
                """import ArtaReader
import Bridge

namespace Read

arta_book transcribing Bridge

@[transcribes Birch.r]
Lemma one
  Let n ∈ Nat
  Then n = n
Proof
  Then n = n, as desired
    := rfl

end Read
"""
            )
            _compile_module(ws_dir, lib_dir, "Tagged.lean", "Tagged.olean")
            tagged_bytes = (lib_dir / "Tagged.olean").read_bytes()

            res_clean = _run_tool(ws_dir, "dev", "scope", "--json", "Tagged")
            self.assertEqual(res_clean.returncode, 0, res_clean.stderr + res_clean.stdout)
            self.assertEqual(_parse_json_lines(res_clean.stdout), [], res_clean.stdout)

            (ws_dir / "Bridge.lean").write_text("import Pine.Sub\n")
            _compile_module(ws_dir, lib_dir, "Bridge.lean", "Bridge.olean")

            with self.subTest(case="variant2_moved_target_assume_pine_more"):
                res = _run_tool(
                    ws_dir, "dev", "scope", "--json", "--trust-chunks", "Pine.More",
                    "--assume", "Pine.More", "Tagged",
                )
                self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
                rows = _parse_json_lines(res.stdout)
                self.assertTrue(
                    any(
                        r.get("module") == "Tagged"
                        and r.get("decl") is None
                        and r.get("constant") is None
                        and r.get("reason") == "overlappingChunk"
                        and r.get("externalChunk") == "Pine.More"
                        and r.get("libraryRoot") == "Pine"
                        for r in rows
                    ),
                    f"expected overlappingChunk for moved target Pine.More via --assume: {rows}",
                )

            with self.subTest(case="variant2_moved_target_old_birch_more_no_longer_overlaps"):
                res_birch = _run_tool(
                    ws_dir, "dev", "scope", "--json", "--trust-chunks", "Birch.More",
                    "--assume", "Birch.More", "Tagged",
                )
                self.assertEqual(res_birch.returncode, 0, res_birch.stderr + res_birch.stdout)
                self.assertEqual(_parse_json_lines(res_birch.stdout), [], res_birch.stdout)

            (ws_dir / "Bridge.lean").write_text("import Pine.Sub\nimport Pine.More\n")
            _compile_module(ws_dir, lib_dir, "Bridge.lean", "Bridge.olean")

            with self.subTest(case="variant2_moved_target_stale_bridge_pine_more"):
                res = _run_tool(ws_dir, "dev", "scope", "--json", "Tagged")
                self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
                rows = _parse_json_lines(res.stdout)
                self.assertTrue(
                    any(
                        r.get("module") == "Tagged"
                        and r.get("decl") is None
                        and r.get("constant") is None
                        and r.get("reason") == "overlappingChunk"
                        and r.get("externalChunk") == "Pine.More"
                        and r.get("libraryRoot") == "Pine"
                        for r in rows
                    ),
                    f"expected overlappingChunk for moved target Pine.More via stale bridge: {rows}",
                )

            with self.subTest(case="variant2_fresh_check_structured_overlapping_chunk_pine"):
                res = _run_tool(ws_dir, "check", str(tagged_path), "--json")
                self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
                rec = json.loads(res.stdout)
                self.assertEqual(rec["status"], "defective", rec)
                reasons = rec["reasons"]
                self.assertIsInstance(reasons, list, rec)
                assert isinstance(reasons, list)
                self.assertTrue(
                    any(
                        isinstance(r, dict)
                        and r.get("code") == "overlapping-chunk"
                        and "Pine.More" in str(r.get("message", ""))
                        and "Pine" in str(r.get("message", ""))
                        for r in reasons
                    ),
                    f"expected structured overlapping-chunk diagnostic for Pine.More: {reasons}",
                )

            # Variant 3: unresolvable target must be refused with "rebuild the book".
            (ws_dir / "Bridge.lean").write_text("\n")
            _compile_module(ws_dir, lib_dir, "Bridge.lean", "Bridge.olean")

            with self.subTest(case="variant3_unresolvable_target_json"):
                res = _run_tool(ws_dir, "dev", "scope", "--json", "Tagged")
                self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
                rows = _parse_json_lines(res.stdout)
                self.assertTrue(
                    any(
                        r.get("module") == "Tagged"
                        and "rebuild the book" in str(r.get("message", ""))
                        and "Birch.r" in str(r.get("message", ""))
                        for r in rows
                    ),
                    f"expected 'rebuild the book' refusal for unresolvable Birch.r: {rows}",
                )

            with self.subTest(case="variant3_unresolvable_target_text"):
                res = _run_tool(ws_dir, "dev", "scope", "Tagged")
                self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
                self.assertIn("rebuild the book", res.stderr)
                self.assertIn("Birch.r", res.stderr)

            (ws_dir / "Unrelated.lean").write_text("import Birch.Sub\n")
            _compile_module(ws_dir, lib_dir, "Unrelated.lean", "Unrelated.olean")

            with self.subTest(case="variant3_unresolvable_target_isolated_from_unrelated_root"):
                res = _run_tool(ws_dir, "dev", "scope", "--json", "Tagged", "Unrelated")
                self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
                rows = _parse_json_lines(res.stdout)
                self.assertTrue(
                    any(
                        r.get("module") == "Tagged"
                        and "rebuild the book" in str(r.get("message", ""))
                        and "Birch.r" in str(r.get("message", ""))
                        for r in rows
                    ),
                    f"expected 'rebuild the book' refusal despite Unrelated importing Birch.Sub: {rows}",
                )

            self.assertEqual((lib_dir / "Tagged.olean").read_bytes(), tagged_bytes)

    def test_r2_f3_restatement_cache_invalidates_on_local_instance(self) -> None:
        """Adding a local instance changes `isInstance` read by `Scope.restatement?`,
        so warm and cold refusal advice must match."""
        with tempfile.TemporaryDirectory() as tmp:
            ws_dir = Path(tmp).resolve() / "r2_f3_ws"
            lib_dir = init_external_workspace(ws_dir, "r2f3RestatementInstance")

            (ws_dir / "CacheChunk.lean").write_text(
                """import ArtaReader.Libraries
import Mathlib.Basic.Finite.Defs

namespace CacheChunk

arta_chunk external

theorem again (α : Type) [Finite α] : Nonempty (DecidableEq α) :=
  Finite.nonempty_decidableEq α

end CacheChunk
"""
            )
            _compile_module(ws_dir, lib_dir, "CacheChunk.lean", "CacheChunk.olean")

            advice_probe = ws_dir / "AdviceProbe.lean"
            advice_probe.write_text(
                """import ArtaReader.Prerequisites
import CacheChunk

open Lean Meta Arta.Prerequisites

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `CacheChunk }, { module := `ArtaReader.Prerequisites }] {} (loadExts := true)
  let env := libraries.addEntry (env.setMainModule `Read) (`Read, .book)
  let ctx : Core.Context := { fileName := "cache", fileMap := default }
  let task : MetaM Unit := do
    let target := ``Finite.nonempty_decidableEq
    let reasonFor (s : Scope) : MetaM String := do
      let .error reason ← s.admit {} target | throwError "Unexpected admission for {target}"
      let msg ← s.describeRefusal { constant := target, reason }
      msg.toString
    let before ← scopeIn (← getEnv) none
    let beforeMsg ← reasonFor before
    unless (beforeMsg.splitOn "CacheChunk.again").length > 1 do
      throwError "expected initial advice to suggest CacheChunk.again, got: {beforeMsg}"
    addInstance target .local 1000
    let after ← scopeIn (← getEnv) none
    let warmMsg ← reasonFor after
    let other ← scopeIn ((← getEnv).setMainModule `Control) none
    let _ ← other.restatement? target
    let coldMsg ← reasonFor after
    if warmMsg != coldMsg then
      throwError "stale restatement cache after local instance change:\nwarm: {warmMsg}\ncold: {coldMsg}"
    if (warmMsg.splitOn "CacheChunk.again").length > 1 then
      throwError "expected warm advice not to suggest CacheChunk.again once target is an instance, got: {warmMsg}"
  let _ ← task.run {} {} |>.toIO ctx { env }
  return 0
"""
            )
            probe_res = _run_lean([lib_dir], "--run", str(advice_probe), cwd=ws_dir)
            self.assertEqual(probe_res.returncode, 0, probe_res.stderr + probe_res.stdout)

    def test_r3_f1_dev_scope_order_invariance_and_permutations(self) -> None:
        """A book's verdict from `dev scope --json` with other modules loaded
        equals its verdict alone, in every module order. Covers five cases:
        1. Twins, no external chunk (Elm, Fir, Tagged).
        2. Two books (Tagged and Other).
        3. Missed overlap (Bridge, Bridged, Elm.More assumed and stale-rebuilt Bridge + fresh check).
        4. Genuinely absent target still refused with 'rebuild the book'.
        5. All 6 permutations of three-root combinations."""
        with tempfile.TemporaryDirectory() as tmp:
            ws_dir = Path(tmp).resolve() / "r3_f1_ws"
            lib_dir = init_external_workspace(ws_dir, "r3f1OrderInvariance")

            twin_src = "theorem shared_fact (n : Nat) : n = n := rfl\n"
            (ws_dir / "Elm.lean").write_text(twin_src)
            _compile_module(ws_dir, lib_dir, "Elm.lean", "Elm.olean")

            (ws_dir / "Fir.lean").write_text(twin_src)
            _compile_module(ws_dir, lib_dir, "Fir.lean", "Fir.olean")

            (ws_dir / "Elm").mkdir(parents=True, exist_ok=True)
            (ws_dir / "Elm" / "More.lean").write_text(
                """import ArtaReader.Libraries
namespace More
arta_chunk external
end More
"""
            )
            _compile_module(ws_dir, lib_dir, "Elm/More.lean", "Elm/More.olean")

            (ws_dir / "Tagged.lean").write_text(
                """import ArtaReader
import Elm
namespace Read
arta_book transcribing Elm
@[transcribes shared_fact]
Lemma one
  Let n ∈ Nat
  Then n = n
Proof
  Then n = n, as desired
    := rfl
end Read
"""
            )
            _compile_module(ws_dir, lib_dir, "Tagged.lean", "Tagged.olean")

            (ws_dir / "Other.lean").write_text(
                """import ArtaReader
import Fir
namespace Next
arta_book transcribing Fir
@[transcribes shared_fact]
Lemma one
  Let n ∈ Nat
  Then n = n
Proof
  Then n = n, as desired
    := rfl
end Next
"""
            )
            _compile_module(ws_dir, lib_dir, "Other.lean", "Other.olean")

            (ws_dir / "Bridge.lean").write_text("import Elm\nimport Fir\n")
            _compile_module(ws_dir, lib_dir, "Bridge.lean", "Bridge.olean")

            bridged_path = ws_dir / "Bridged.lean"
            bridged_path.write_text(
                """import ArtaReader
import Bridge
namespace Read
arta_book transcribing Bridge
@[transcribes shared_fact]
Lemma one
  Let n ∈ Nat
  Then n = n
Proof
  Then n = n, as desired
    := rfl
end Read
"""
            )
            _compile_module(ws_dir, lib_dir, "Bridged.lean", "Bridged.olean")
            bridged_bytes = (lib_dir / "Bridged.olean").read_bytes()

            fir, elm = (_beside(ws_dir, lib_dir, module) for module in ("Fir", "Elm"))

            def scope_rows(
                *roots: str, assume: str | None = None
            ) -> tuple[int, list[dict[str, object]], str]:
                args: list[str] = ["dev", "scope", "--json", "--trust-chunks", "Elm.More"]
                if assume is not None:
                    args.extend(["--assume", assume])
                args.extend(roots)
                res = _run_tool(ws_dir, *args)
                return res.returncode, _parse_json_lines(res.stdout), res.stderr + res.stdout

            def rows_for(
                rows: list[dict[str, object]], mod: str
            ) -> list[dict[str, object]]:
                return [r for r in rows if r.get("module") == mod]

            # Alone baselines for Tagged and Other (both exit 0, empty rows).
            rc_tagged, tagged_alone, out_tagged = scope_rows("Tagged")
            self.assertEqual(rc_tagged, 0, out_tagged)
            self.assertEqual(tagged_alone, [], out_tagged)

            rc_other, other_alone, out_other = scope_rows("Other")
            self.assertEqual(rc_other, 0, out_other)
            self.assertEqual(other_alone, [], out_other)

            # Case 1: Twins, no external chunk (`Fir Tagged` and `Tagged Fir`).
            for pair in ((fir, "Tagged"), ("Tagged", fir)):
                with self.subTest(case=f"case1_twins_{'_'.join(pair)}"):
                    rc, rows, out = scope_rows(*pair)
                    self.assertEqual(rc, 0, out)
                    self.assertEqual(rows_for(rows, "Tagged"), tagged_alone, out)

            # Case 2: Two books (`Tagged Other` and `Other Tagged`).
            for pair in (("Tagged", "Other"), ("Other", "Tagged")):
                with self.subTest(case=f"case2_two_books_{'_'.join(pair)}"):
                    rc, rows, out = scope_rows(*pair)
                    self.assertEqual(rc, 0, out)
                    self.assertEqual(rows_for(rows, "Tagged"), tagged_alone, out)
                    self.assertEqual(rows_for(rows, "Other"), other_alone, out)

            # Case 5a: All 6 permutations of (Tagged, Other, Fir).
            for perm in itertools.permutations(("Tagged", "Other", fir)):
                with self.subTest(case=f"case5_three_roots_twins_{'_'.join(perm)}"):
                    rc, rows, out = scope_rows(*perm)
                    self.assertEqual(rc, 0, out)
                    self.assertEqual(rows_for(rows, "Tagged"), tagged_alone, out)
                    self.assertEqual(rows_for(rows, "Other"), other_alone, out)

            # Case 3a + 5b (assumed): `Bridged` with `--assume Elm.More` (before changing Bridge).
            rc_ba, bridged_assume_alone, out_ba = scope_rows("Bridged", assume="Elm.More")
            self.assertEqual(rc_ba, 1, out_ba)
            self.assertTrue(
                any(
                    r.get("module") == "Bridged"
                    and r.get("reason") == "overlappingChunk"
                    and r.get("externalChunk") == "Elm.More"
                    and r.get("libraryRoot") == "Elm"
                    for r in bridged_assume_alone
                ),
                f"expected overlappingChunk for Bridged --assume Elm.More: {bridged_assume_alone}",
            )

            for pair in (("Bridged", fir), (fir, "Bridged")):
                with self.subTest(case=f"case3_assume_overlap_{'_'.join(pair)}"):
                    rc, rows, out = scope_rows(*pair, assume="Elm.More")
                    self.assertEqual(rc, 1, out)
                    self.assertEqual(rows_for(rows, "Bridged"), bridged_assume_alone, out)

            rc_oa, other_assume_alone, out_oa = scope_rows("Other", assume="Elm.More")
            self.assertEqual(rc_oa, 0, out_oa)
            self.assertEqual(other_assume_alone, [], out_oa)

            for perm in itertools.permutations(("Bridged", "Other", fir)):
                with self.subTest(case=f"case5_three_roots_assume_{'_'.join(perm)}"):
                    rc, rows, out = scope_rows(*perm, assume="Elm.More")
                    self.assertEqual(rc, 1, out)
                    self.assertEqual(rows_for(rows, "Bridged"), bridged_assume_alone, out)
                    self.assertEqual(rows_for(rows, "Other"), other_assume_alone, out)

            # Case 3b + 5c (stale Bridge): add `import Elm.More` to Bridge and rebuild ONLY Bridge.
            (ws_dir / "Bridge.lean").write_text("import Elm\nimport Fir\nimport Elm.More\n")
            _compile_module(ws_dir, lib_dir, "Bridge.lean", "Bridge.olean")
            self.assertEqual((lib_dir / "Bridged.olean").read_bytes(), bridged_bytes)

            with self.subTest(case="case3_fresh_check_overlap"):
                fresh_res = _run_tool(
                    ws_dir, "check", str(bridged_path), "--json", "--trust-chunks", "Elm.More"
                )
                self.assertEqual(fresh_res.returncode, 1, fresh_res.stderr + fresh_res.stdout)
                rec = json.loads(fresh_res.stdout)
                self.assertEqual(rec["status"], "defective", rec)
                reasons = rec["reasons"]
                self.assertIsInstance(reasons, list, rec)
                assert isinstance(reasons, list)
                self.assertTrue(
                    any(
                        isinstance(r, dict)
                        and r.get("code") == "overlapping-chunk"
                        and "Elm.More" in str(r.get("message", ""))
                        and "Elm" in str(r.get("message", ""))
                        for r in reasons
                    ),
                    f"expected overlapping-chunk diagnostic from fresh check: {reasons}",
                )

            rc_bs, bridged_stale_alone, out_bs = scope_rows("Bridged")
            self.assertEqual(rc_bs, 1, out_bs)
            self.assertEqual(bridged_stale_alone, bridged_assume_alone, out_bs)

            for pair in (("Bridged", fir), (fir, "Bridged")):
                with self.subTest(case=f"case3_stale_bridge_overlap_{'_'.join(pair)}"):
                    rc, rows, out = scope_rows(*pair)
                    self.assertEqual(rc, 1, out)
                    self.assertEqual(rows_for(rows, "Bridged"), bridged_stale_alone, out)

            for perm in itertools.permutations(("Bridged", fir, elm)):
                with self.subTest(case=f"case5_three_roots_stale_elm_{'_'.join(perm)}"):
                    rc, rows, out = scope_rows(*perm)
                    self.assertEqual(rc, 1, out)
                    self.assertEqual(rows_for(rows, "Bridged"), bridged_stale_alone, out)

            for perm in itertools.permutations(("Bridged", "Other", fir)):
                with self.subTest(case=f"case5_three_roots_stale_two_books_{'_'.join(perm)}"):
                    rc, rows, out = scope_rows(*perm)
                    self.assertEqual(rc, 1, out)
                    self.assertEqual(rows_for(rows, "Bridged"), bridged_stale_alone, out)
                    self.assertEqual(rows_for(rows, "Other"), other_alone, out)

            # Case 4: Genuinely absent target is still refused with 'rebuild the book' in all orders.
            (ws_dir / "Bridge.lean").write_text("\n")
            _compile_module(ws_dir, lib_dir, "Bridge.lean", "Bridge.olean")
            self.assertEqual((lib_dir / "Bridged.olean").read_bytes(), bridged_bytes)

            rc_abs, bridged_absent_alone, out_abs = scope_rows("Bridged")
            self.assertEqual(rc_abs, 1, out_abs)
            self.assertTrue(
                any(
                    r.get("module") == "Bridged"
                    and r.get("reason") == "unresolvedTranscriptionTarget"
                    and "rebuild the book" in str(r.get("message", ""))
                    and "shared_fact" in str(r.get("message", ""))
                    for r in bridged_absent_alone
                ),
                f"expected unresolvedTranscriptionTarget 'rebuild the book': {bridged_absent_alone}",
            )

            for perm in itertools.permutations(("Bridged", elm, fir)):
                with self.subTest(case=f"case4_absent_target_{'_'.join(perm)}"):
                    rc, rows, out = scope_rows(*perm)
                    self.assertEqual(rc, 1, out)
                    self.assertEqual(rows_for(rows, "Bridged"), bridged_absent_alone, out)

    def test_r3_f2_retained_scope_restatement_cache(self) -> None:
        """A retained `Scope` whose `scope.env` predates `addInstance` must give
        identical warm and cold refusal advice using `Meta.isInstanceCore scope.env`."""
        with tempfile.TemporaryDirectory() as tmp:
            ws_dir = Path(tmp).resolve() / "r3_f2_ws"
            lib_dir = init_external_workspace(ws_dir, "r3f2RetainedScope")

            (ws_dir / "CacheChunk.lean").write_text(
                """import ArtaReader.Libraries
import Mathlib.Basic.Finite.Defs

namespace CacheChunk

arta_chunk external

theorem again (α : Type) [Finite α] : Nonempty (DecidableEq α) :=
  Finite.nonempty_decidableEq α

end CacheChunk
"""
            )
            _compile_module(ws_dir, lib_dir, "CacheChunk.lean", "CacheChunk.olean")

            retained_probe = ws_dir / "RetainedScopeProbe.lean"
            retained_probe.write_text(
                """import ArtaReader.Prerequisites
import CacheChunk

open Lean Meta Arta.Prerequisites

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `CacheChunk }, { module := `ArtaReader.Prerequisites }] {} (loadExts := true)
  let env := libraries.addEntry (env.setMainModule `Read) (`Read, .book)
  let ctx : Core.Context := { fileName := "cache", fileMap := default }
  let task : MetaM Unit := do
    let target := ``Finite.nonempty_decidableEq
    let reasonFor (s : Scope) : MetaM String := do
      let .error reason ← s.admit {} target | throwError "Unexpected admission for {target}"
      let msg ← s.describeRefusal { constant := target, reason }
      msg.toString
    let before ← scopeIn (← getEnv) none
    let beforeMsg ← reasonFor before
    unless (beforeMsg.splitOn "CacheChunk.again").length > 1 do
      throwError "expected initial advice to suggest CacheChunk.again, got: {beforeMsg}"
    addInstance target .local 1000
    let after := before
    let warmMsg ← reasonFor after
    let other ← scopeIn ((← getEnv).setMainModule `Control) none
    let _ ← other.restatement? target
    let coldMsg ← reasonFor after
    if warmMsg != coldMsg then
      throwError "retained scope warm/cold advice mismatch:\nwarm: {warmMsg}\ncold: {coldMsg}"
    unless (coldMsg.splitOn "CacheChunk.again").length > 1 do
      throwError "expected retained scope cold advice to still suggest CacheChunk.again, got: {coldMsg}"
  let _ ← task.run {} {} |>.toIO ctx { env }
  return 0
"""
            )
            probe_res = _run_lean([lib_dir], "--run", str(retained_probe), cwd=ws_dir)
            self.assertEqual(probe_res.returncode, 0, probe_res.stderr + probe_res.stdout)

    def test_r3_other_whole_env_lookups_order_invariance(self) -> None:
        """Whole-environment lookup audit on the `dev scope` path: every lookup whose answer
        depends on unrelated roots or root order must preserve each book's standalone verdict."""
        with tempfile.TemporaryDirectory() as tmp:
            ws_dir = Path(tmp).resolve() / "r3_audit_ws"
            lib_dir = init_external_workspace(ws_dir, "r3WholeEnvAudit")

            consent = ",".join(
                (
                    "BadAxChunk",
                    "BoxHelperChunk",
                    "MiniChunk",
                    "RestateA",
                    "RestateB",
                    "PlumbCarrierChunk",
                    "AuxChunk",
                    "PlainStructChunk",
                )
            )

            def scope_rows(*roots: str) -> tuple[int, list[dict[str, object]], str]:
                res = _run_tool(ws_dir, "dev", "scope", "--json", "--trust-chunks", consent, *roots)
                return res.returncode, _parse_json_lines(res.stdout), res.stderr + res.stdout

            def assert_order_invariant(
                label: str,
                book: str,
                other: str,
                expected_alone_rc: int,
            ) -> list[dict[str, object]]:
                rc_alone, alone_rows, out_alone = scope_rows(book)
                self.assertEqual(rc_alone, expected_alone_rc, f"{label} alone: {out_alone}")
                rc_other, other_alone_rows, out_other = scope_rows(other)
                self.assertRegex(out_other, r" [1-9]\d* books, ", f"{label}: {other} holds no book")
                expected_combined_rc = 0 if (rc_alone == 0 and rc_other == 0) else 1
                expected_combined_rows = sorted(
                    alone_rows + other_alone_rows, key=lambda r: json.dumps(r, sort_keys=True)
                )
                for pair in ((other, book), (book, other)):
                    with self.subTest(case=f"{label}_{'_'.join(pair)}"):
                        rc, rows, out = scope_rows(*pair)
                        actual_rows = sorted(rows, key=lambda r: json.dumps(r, sort_keys=True))
                        self.assertEqual(
                            rc,
                            expected_combined_rc,
                            f"{label} {pair} exit code {rc} != {expected_combined_rc}:\n{out}",
                        )
                        self.assertEqual(
                            actual_rows,
                            expected_combined_rows,
                            f"{label} {pair} changed rows:\n"
                            f"got:      {actual_rows}\nexpected: {expected_combined_rows}\n{out}",
                        )
                return alone_rows

            # Shared twin modules.
            twin_src = """namespace Shared
theorem fact (n : Nat) : n = n := rfl
end Shared
"""
            (ws_dir / "Elm.lean").write_text(twin_src)
            _compile_module(ws_dir, lib_dir, "Elm.lean", "Elm.olean")

            (ws_dir / "Fir.lean").write_text(twin_src)
            _compile_module(ws_dir, lib_dir, "Fir.lean", "Fir.olean")

            def beside(module: str) -> str:
                return _beside(ws_dir, lib_dir, module)

            fir = beside("Fir")

            mig_env = {"ARTA_SCOPE_MIGRATION": "1"}

            # (1) Scope.isOwn and Scope.moduleOf on twin theorems.
            (ws_dir / "OwnBook.lean").write_text(
                """import ArtaReader
namespace Shared
arta_book
Lemma fact
  Let n ∈ Nat
  Then n = n
Proof
  Then n = n, as desired
    := rfl

Lemma use_own
  0 = 0
Proof
  Then 0 = 0, as desired
    := Shared.fact 0
end Shared
"""
            )
            _compile_module(ws_dir, lib_dir, "OwnBook.lean", "OwnBook.olean")
            assert_order_invariant("isOwn_twin", "OwnBook", fir, 0)

            (ws_dir / "UseGoodBook.lean").write_text(
                """import ArtaReader
import OwnBook
namespace UseGood
arta_book
Lemma use_imp
  0 = 0
Proof
  Then 0 = 0, as desired
    := Shared.fact 0
end UseGood
"""
            )
            _compile_module(ws_dir, lib_dir, "UseGoodBook.lean", "UseGoodBook.olean")
            assert_order_invariant("moduleOf_imported_book_twin", "UseGoodBook", fir, 0)

            (ws_dir / "FalseAcceptBook.lean").write_text(
                """import ArtaReader
import Elm
import OwnBook
namespace FalseAccept
arta_book transcribing Elm
Lemma bad_outside
  0 = 0
Proof
  Then 0 = 0, as desired
    := Shared.fact 0
end FalseAccept
"""
            )
            _compile_module(
                ws_dir, lib_dir, "FalseAcceptBook.lean", "FalseAcceptBook.olean", extra_env=mig_env
            )
            fa_rows = assert_order_invariant(
                "moduleOf_transcribed_vs_book_twin", "FalseAcceptBook", "OwnBook", 1
            )
            self.assertTrue(
                any(r.get("reason") == "transcribedOutside" for r in fa_rows),
                f"expected transcribedOutside for FalseAcceptBook alone: {fa_rows}",
            )

            # (2) env.find? duplicate theorem proof-value overwrite.
            (ws_dir / "CleanTwinBook.lean").write_text(
                """import ArtaReader
namespace TwinProof
arta_book
Lemma same_thm
  Let n ∈ Nat
  Then n = n
Proof
  Then n = n, as desired
    := rfl
end TwinProof
"""
            )
            _compile_module(ws_dir, lib_dir, "CleanTwinBook.lean", "CleanTwinBook.olean")

            (ws_dir / "BadTwinBook.lean").write_text(
                """import ArtaReader
namespace TwinProof
arta_book
Lemma same_thm
  Let n ∈ Nat
  Then n = n
Proof
  Note that n + 0 = 0 + n
    := Nat.add_comm n 0
  Then n = n, as desired
    := rfl
end TwinProof
"""
            )
            _compile_module(
                ws_dir, lib_dir, "BadTwinBook.lean", "BadTwinBook.olean", extra_env=mig_env
            )
            assert_order_invariant("find_duplicate_proof_clean", "CleanTwinBook", "BadTwinBook", 0)
            bad_rows = assert_order_invariant(
                "find_duplicate_proof_bad", "BadTwinBook", "CleanTwinBook", 1
            )
            self.assertTrue(
                any(r.get("constant") == "Nat.add_comm" for r in bad_rows),
                f"expected Nat.add_comm refusal for BadTwinBook: {bad_rows}",
            )

            # (3) env.find? + kindOf + kindCache: theorem subsuming nonstandard axiom.
            (ws_dir / "BadAxChunk.lean").write_text(
                """import ArtaReader.Libraries
namespace BadAxChunk
arta_chunk external
end BadAxChunk
namespace Shared
axiom fact (n : Nat) : n = n
end Shared
"""
            )
            _compile_module(ws_dir, lib_dir, "BadAxChunk.lean", "BadAxChunk.olean")

            (ws_dir / "AxiomBook.lean").write_text(
                """import ArtaReader
import BadAxChunk
namespace AxiomBook
arta_book
Lemma use_ax
  0 = 0
Proof
  Then 0 = 0, as desired
    := Shared.fact 0
end AxiomBook
"""
            )
            _compile_module(
                ws_dir, lib_dir, "AxiomBook.lean", "AxiomBook.olean", extra_env=mig_env
            )
            ax_rows = assert_order_invariant("find_axiom_subsumption", "AxiomBook", fir, 1)
            self.assertTrue(
                any(
                    r.get("reason") == "axiom" and r.get("constant") == "Shared.fact"
                    for r in ax_rows
                ),
                f"expected nonstandard axiom refusal for AxiomBook: {ax_rows}",
            )

            # (4) transcriptionDecls global state + getModuleIdxFor? on twin transcription name.
            (ws_dir / "ElmTwo.lean").write_text(
                """theorem earlier (n : Nat) : n = n := rfl
theorem target (n : Nat) : n = n := earlier n
"""
            )
            _compile_module(ws_dir, lib_dir, "ElmTwo.lean", "ElmTwo.olean")

            trans_book_src = """import ArtaReader
import ElmTwo
namespace SameTrans
arta_book transcribing ElmTwo
@[transcribes target]
Lemma same_lemma
  Let n ∈ Nat
  Then n = n
Proof
  Then n = n, as desired
    := earlier n
end SameTrans
"""
            (ws_dir / "TransBookA.lean").write_text(trans_book_src)
            _compile_module(ws_dir, lib_dir, "TransBookA.lean", "TransBookA.olean")

            (ws_dir / "TransBookB.lean").write_text(trans_book_src)
            _compile_module(ws_dir, lib_dir, "TransBookB.lean", "TransBookB.olean")
            assert_order_invariant("transcriptionDecls_twin_A", "TransBookA", "TransBookB", 0)
            assert_order_invariant("transcriptionDecls_twin_B", "TransBookB", "TransBookA", 0)

            # (5) setupDeclarations leakage from unrelated book.
            (ws_dir / "SetupOtherBook.lean").write_text(
                _unseen_by_the_build("""import ArtaReader
namespace Shared
theorem fact (n : Nat) : n = n := rfl
end Shared
namespace SetupOther
arta_book
end SetupOther
""")
            )
            _compile_module(ws_dir, lib_dir, "SetupOtherBook.lean", "SetupOtherBook.olean")
            assert_order_invariant(
                "setupDeclarations_leakage", "UseGoodBook", "SetupOtherBook", 0
            )

            # (6) isInstance leakage bypassing .setup and mutating refusalJson `instance`.
            (ws_dir / "SetupBoxBook.lean").write_text(
                _unseen_by_the_build("""import ArtaReader
class MyBox : Prop where
  ok : True
theorem box_helper : MyBox := ⟨trivial⟩
namespace SetupBox
arta_book
Lemma use_box
  MyBox
Proof
  Then MyBox, as desired
    := box_helper
end SetupBox
""")
            )
            _compile_module(
                ws_dir, lib_dir, "SetupBoxBook.lean", "SetupBoxBook.olean", extra_env=mig_env
            )

            (ws_dir / "MakeBoxInst.lean").write_text(
                """import SetupBoxBook
attribute [instance] box_helper
"""
            )
            _compile_module(ws_dir, lib_dir, "MakeBoxInst.lean", "MakeBoxInst.olean")
            setup_box_rows = assert_order_invariant(
                "isInstance_setup_bypass", "SetupBoxBook", beside("MakeBoxInst"), 1
            )
            self.assertTrue(
                any(r.get("reason") == "setup" for r in setup_box_rows),
                f"expected setup refusal for SetupBoxBook: {setup_box_rows}",
            )

            (ws_dir / "BoxHelper.lean").write_text(
                """class ExtBox : Prop where
  ok : True
theorem ext_box_helper : ExtBox := ⟨trivial⟩
"""
            )
            _compile_module(ws_dir, lib_dir, "BoxHelper.lean", "BoxHelper.olean")

            (ws_dir / "BoxHelperChunk.lean").write_text(
                """import ArtaReader.Libraries
import BoxHelper
namespace BoxHelperChunk
arta_chunk external
end BoxHelperChunk
"""
            )
            _compile_module(ws_dir, lib_dir, "BoxHelperChunk.lean", "BoxHelperChunk.olean")

            (ws_dir / "OutsideBoxBook.lean").write_text(
                """import ArtaReader
import BoxHelperChunk
namespace OutsideBox
arta_book
Lemma use_ext_box
  ExtBox
Proof
  Then ExtBox, as desired
    := ext_box_helper
end OutsideBox
"""
            )
            _compile_module(
                ws_dir, lib_dir, "OutsideBoxBook.lean", "OutsideBoxBook.olean", extra_env=mig_env
            )

            (ws_dir / "MakeOutsideInst.lean").write_text(
                """import BoxHelper
attribute [instance] ext_box_helper
"""
            )
            _compile_module(ws_dir, lib_dir, "MakeOutsideInst.lean", "MakeOutsideInst.olean")
            outside_box_rows = assert_order_invariant(
                "isInstance_refusalJson_leakage", "OutsideBoxBook", beside("MakeOutsideInst"), 1
            )
            self.assertTrue(
                any(r.get("instance") is False for r in outside_box_rows),
                f"expected instance=false for OutsideBoxBook alone: {outside_box_rows}",
            )

            # (7) artaModules env leakage when book does not import ArtaReader.
            (ws_dir / "MiniChunk.lean").write_text(
                """import ArtaReader.Libraries
import ArtaReader.Rules
namespace MiniChunk
arta_chunk external
end MiniChunk
"""
            )
            _compile_module(ws_dir, lib_dir, "MiniChunk.lean", "MiniChunk.olean")

            (ws_dir / "MiniBook.lean").write_text(
                """import MiniChunk
namespace MiniBook
arta_book
theorem use_rule : True → True := Arta.Rule.suppose id
end MiniBook
"""
            )
            _compile_module(ws_dir, lib_dir, "MiniBook.lean", "MiniBook.olean")
            mini_rows = assert_order_invariant(
                "artaModules_leakage", "MiniBook", "CleanTwinBook", 1
            )
            self.assertTrue(
                any(r.get("from") == "ArtaReader.Rules" for r in mini_rows),
                f"expected outside refusal from ArtaReader.Rules: {mini_rows}",
            )

            # (8) Scope.restatement? chunk import order.
            (ws_dir / "RestateA.lean").write_text(
                """import ArtaReader.Libraries
namespace RestateA
arta_chunk external
theorem restate_add_comm (n m : Nat) : n + m = m + n := Nat.add_comm n m
end RestateA
"""
            )
            _compile_module(ws_dir, lib_dir, "RestateA.lean", "RestateA.olean")

            (ws_dir / "RestateB.lean").write_text(
                """import ArtaReader.Libraries
namespace RestateB
arta_chunk external
theorem restate_add_comm (n m : Nat) : n + m = m + n := Nat.add_comm n m
end RestateB
"""
            )
            _compile_module(ws_dir, lib_dir, "RestateB.lean", "RestateB.olean")

            (ws_dir / "RestateOrderBook.lean").write_text(
                """import ArtaReader
import RestateA
import RestateB
namespace RestateOrder
arta_book
Lemma use_raw
  Let n ∈ Nat
  Let m ∈ Nat
  Then n + m = m + n
Proof
  Then n + m = m + n, as desired
    := Nat.add_comm n m
end RestateOrder
"""
            )
            _compile_module(
                ws_dir,
                lib_dir,
                "RestateOrderBook.lean",
                "RestateOrderBook.olean",
                extra_env=mig_env,
            )
            restate_rows = assert_order_invariant(
                "restatement_chunk_order", "RestateOrderBook", beside("RestateB"), 1
            )
            self.assertTrue(
                any("RestateA.restate_add_comm" in str(r.get("message", "")) for r in restate_rows),
                f"expected RestateA.restate_add_comm advice alone: {restate_rows}",
            )

            # (9) ArtaCli.providers on twin theorem (`Std.Sat.AIG.ite_as_bool`).
            (ws_dir / "TwinStd.lean").write_text(
                """theorem Std.Sat.AIG.ite_as_bool (d l r : Bool) :
    (if d = true then l else r) = ((d && l) || (!d && r)) := by
  cases d <;> simp
"""
            )
            _compile_module(ws_dir, lib_dir, "TwinStd.lean", "TwinStd.olean")

            (ws_dir / "ProvBook.lean").write_text(
                """import ArtaReader
import ArtaReader.Almanac.Logic
namespace ProvBook
arta_book
Lemma use_ite
  Let d ∈ Bool
  Let l ∈ Bool
  Let r ∈ Bool
  Then (if d = true then l else r) = ((d && l) || (!d && r))
Proof
  Then (if d = true then l else r) = ((d && l) || (!d && r)), as desired
    := Std.Sat.AIG.ite_as_bool d l r
end ProvBook
"""
            )
            _compile_module(
                ws_dir, lib_dir, "ProvBook.lean", "ProvBook.olean", extra_env=mig_env
            )
            prov_rows = assert_order_invariant(
                "providers_twin_theorem", "ProvBook", beside("TwinStd"), 1
            )
            self.assertTrue(
                any(
                    isinstance(r.get("providers"), list)
                    and "ArtaReader.Almanac.Logic" in r["providers"]  # type: ignore[operator]
                    for r in prov_rows
                ),
                f"expected ArtaReader.Almanac.Logic in providers alone: {prov_rows}",
            )

            # (10) isClass / patternClasses leakage via `attribute [class]`.
            (ws_dir / "PlainMod").mkdir(parents=True, exist_ok=True)
            (ws_dir / "PlainMod" / "Sub.lean").write_text(
                """namespace PlainMod
class RealClass : Type where
  ok : True
structure ProofCarrier : Type where
  ok : True
def carrier : ProofCarrier := ⟨trivial⟩
end PlainMod
"""
            )
            _compile_module(ws_dir, lib_dir, "PlainMod/Sub.lean", "PlainMod/Sub.olean")

            (ws_dir / "PlumbCarrierChunk.lean").write_text(
                """import ArtaReader.ScopeRegistry
import PlainMod.Sub
namespace PlumbCarrierChunk
arta_chunk external
arta_plumbing "carriers" classes in PlainMod
end PlumbCarrierChunk
"""
            )
            _compile_module(
                ws_dir, lib_dir, "PlumbCarrierChunk.lean", "PlumbCarrierChunk.olean"
            )

            (ws_dir / "CarrierBook.lean").write_text(
                """import ArtaReader
import PlumbCarrierChunk
namespace CarrierBook
arta_book
Lemma use_carrier
  PlainMod.carrier = PlainMod.carrier
Proof
  Then PlainMod.carrier = PlainMod.carrier, as desired
    := rfl
end CarrierBook
"""
            )
            _compile_module(
                ws_dir, lib_dir, "CarrierBook.lean", "CarrierBook.olean", extra_env=mig_env
            )

            (ws_dir / "MakeCarrierClass.lean").write_text(
                """import PlainMod.Sub
attribute [class] PlainMod.ProofCarrier
"""
            )
            _compile_module(ws_dir, lib_dir, "MakeCarrierClass.lean", "MakeCarrierClass.olean")
            assert_order_invariant(
                "isClass_patternClasses_leakage", "CarrierBook", beside("MakeCarrierClass"), 1
            )

            # (11) sourceRange? (declRangeExt.find?) in isGeneratedAuxiliary on twin theorem.
            (ws_dir / "AuxLib.lean").write_text(
                "theorem hcongr_demo (n : Nat) : n = n := rfl\n"
            )
            _compile_module(ws_dir, lib_dir, "AuxLib.lean", "AuxLib.olean")

            (ws_dir / "AuxChunk.lean").write_text(
                """import ArtaReader.Libraries
import AuxLib
namespace AuxChunk
arta_chunk external
end AuxChunk
"""
            )
            _compile_module(ws_dir, lib_dir, "AuxChunk.lean", "AuxChunk.olean")

            (ws_dir / "AuxBook.lean").write_text(
                """import ArtaReader
import AuxChunk
namespace AuxBook
arta_book
Lemma use_aux
  0 = 0
Proof
  Then 0 = 0, as desired
    := hcongr_demo 0
end AuxBook
"""
            )
            _compile_module(
                ws_dir, lib_dir, "AuxBook.lean", "AuxBook.olean", extra_env=mig_env
            )

            (ws_dir / "RangeFreeTwin.lean").write_text(
                """import Lean
open Lean
run_meta do
  let nat := mkConst ``Nat
  let eqTy := mkForall `n .default nat
    (mkApp3 (mkConst ``Eq [Level.succ .zero]) nat (mkBVar 0) (mkBVar 0))
  let eqVal := mkLambda `n .default nat
    (mkApp2 (mkConst ``Eq.refl [Level.succ .zero]) nat (mkBVar 0))
  addDecl (.thmDecl { name := `hcongr_demo, levelParams := [], type := eqTy, value := eqVal })
"""
            )
            _compile_module(ws_dir, lib_dir, "RangeFreeTwin.lean", "RangeFreeTwin.olean")
            assert_order_invariant(
                "sourceRange_isGeneratedAuxiliary_twin", "AuxBook", beside("RangeFreeTwin"), 1
            )

            # (12) Cited.isCitedClass leakage from unrelated root calling Cited.record.
            (ws_dir / "PlainStruct.lean").write_text(
                """structure PlainBox : Type where
  holds : True
"""
            )
            _compile_module(ws_dir, lib_dir, "PlainStruct.lean", "PlainStruct.olean")

            (ws_dir / "PlainStructChunk.lean").write_text(
                """import ArtaReader.Libraries
import PlainStruct
namespace PlainStructChunk
arta_chunk external
end PlainStructChunk
"""
            )
            _compile_module(
                ws_dir, lib_dir, "PlainStructChunk.lean", "PlainStructChunk.olean"
            )

            (ws_dir / "BoxFieldBook.lean").write_text(
                """import ArtaReader
import PlainStructChunk
namespace BoxFieldBook
arta_book
Lemma use_field
  Let b ∈ PlainBox
  Then True
Proof
  Then True, as desired
    := b.holds
end BoxFieldBook
"""
            )
            _compile_module(
                ws_dir, lib_dir, "BoxFieldBook.lean", "BoxFieldBook.olean", extra_env=mig_env
            )

            (ws_dir / "ForgeCited.lean").write_text(
                """import ArtaReader.Cited
import PlainStruct
run_meta Arta.Cited.record (.cited ``PlainBox { source := `Fake, item := "Theorem 1" })
"""
            )
            _compile_module(ws_dir, lib_dir, "ForgeCited.lean", "ForgeCited.olean")
            assert_order_invariant("citedClass_leakage", "BoxFieldBook", beside("ForgeCited"), 1)

    def test_r3_book_load_order_for_assumed_modules_and_registrations(self) -> None:
        """A book is read in its own load order, whatever the roots' order.
        (a) Modules assumed with `--assume` load after the book's own imports, as
        `dev scope --assume` of the book alone loads them (`importModules #[book] ++ assumed`):
        an assumed twin never takes a tagged target from the book's own import, so listing the
        assumed `Fir` first as a root changes nothing. (b) Two external chunks the book imports
        that register the same source are read in the book's import order, so the refusal names
        the same chunk whichever root is listed first."""
        with tempfile.TemporaryDirectory() as tmp:
            ws_dir = Path(tmp).resolve() / "r3_load_order_ws"
            lib_dir = init_external_workspace(ws_dir, "r3LoadOrder")

            def scope_rows(
                *roots: str, assume: str | None = None
            ) -> tuple[int, list[dict[str, object]], str]:
                args: list[str] = ["dev", "scope", "--json", "--trust-chunks", "ExtChunks,Fir.More"]
                if assume is not None:
                    args.extend(["--assume", assume])
                args.extend(roots)
                res = _run_tool(ws_dir, *args)
                return res.returncode, _parse_json_lines(res.stdout), res.stderr + res.stdout

            # (a) Assumed twin and an external chunk under its root.
            twin_src = "theorem shared_fact (n : Nat) : n = n := rfl\n"
            (ws_dir / "Elm.lean").write_text(twin_src)
            _compile_module(ws_dir, lib_dir, "Elm.lean", "Elm.olean")
            (ws_dir / "Fir.lean").write_text(twin_src)
            _compile_module(ws_dir, lib_dir, "Fir.lean", "Fir.olean")
            (ws_dir / "Fir").mkdir(parents=True, exist_ok=True)
            (ws_dir / "Fir" / "More.lean").write_text(
                """import ArtaReader.Libraries
namespace FirMore
arta_chunk external
end FirMore
"""
            )
            _compile_module(ws_dir, lib_dir, "Fir/More.lean", "Fir/More.olean")
            (ws_dir / "Tagged.lean").write_text(
                """import ArtaReader
import Elm
namespace Read
arta_book transcribing Elm
@[transcribes shared_fact]
Lemma one
  Let n ∈ Nat
  Then n = n
Proof
  Then n = n, as desired
    := rfl
end Read
"""
            )
            _compile_module(ws_dir, lib_dir, "Tagged.lean", "Tagged.olean")

            rc_alone, tagged_alone, out_alone = scope_rows("Tagged", assume="Fir,Fir.More")
            self.assertEqual(rc_alone, 0, out_alone)
            self.assertEqual(tagged_alone, [], out_alone)
            fir, more = (_beside(ws_dir, lib_dir, module) for module in ("Fir", "Fir.More"))
            for roots in ((fir, "Tagged"), ("Tagged", fir), (more, fir, "Tagged")):
                with self.subTest(case=f"assumed_after_own_imports_{'_'.join(roots)}"):
                    rc, rows, out = scope_rows(*roots, assume="Fir,Fir.More")
                    self.assertEqual(rc, 0, out)
                    self.assertEqual(
                        [r for r in rows if r.get("module") == "Tagged"], tagged_alone, out
                    )

            # (b) Two external chunks registering the same source of a transcribed library.
            (ws_dir / "TargetSrc").mkdir(parents=True, exist_ok=True)
            (ws_dir / "TargetSrc" / "Basic.lean").write_text(
                """namespace TargetSrc

def inlineBox : { n : Nat // n = 0 } := ⟨0, rfl⟩

end TargetSrc
"""
            )
            _compile_module(ws_dir, lib_dir, "TargetSrc/Basic.lean", "TargetSrc/Basic.olean")
            (ws_dir / "ExtChunks").mkdir(parents=True, exist_ok=True)
            for chunk in ("PermitOne", "PermitTwo"):
                (ws_dir / "ExtChunks" / f"{chunk}.lean").write_text(
                    f"""import ArtaReader.ScopeRegistry
import TargetSrc.Basic

namespace ExtChunks.{chunk}

arta_chunk external

arta_plumbing "source permit" sources TargetSrc.inlineBox

end ExtChunks.{chunk}
"""
                )
                _compile_module(
                    ws_dir, lib_dir, f"ExtChunks/{chunk}.lean", f"ExtChunks/{chunk}.olean"
                )
            (ws_dir / "TwoPermits.lean").write_text(
                """import ArtaReader
import TargetSrc.Basic
import ExtChunks.PermitOne
import ExtChunks.PermitTwo

namespace TwoPermits

arta_book transcribing TargetSrc

Lemma direct_proj
  TargetSrc.inlineBox.val = 0
Proof
  Then TargetSrc.inlineBox.val = 0, as desired
    := TargetSrc.inlineBox.property

end TwoPermits
"""
            )
            _compile_module(
                ws_dir,
                lib_dir,
                "TwoPermits.lean",
                "TwoPermits.olean",
                extra_env={"ARTA_SCOPE_MIGRATION": "1"},
            )
            rc_book, book_alone, out_book = scope_rows("TwoPermits")
            self.assertEqual(rc_book, 1, out_book)
            self.assertTrue(
                any(
                    r.get("reason") == "site"
                    and "registration cannot admit it" in str(r.get("message", ""))
                    for r in book_alone
                ),
                f"expected a site refusal naming a chunk's registration: {book_alone}",
            )
            for order in itertools.permutations(
                ("TwoPermits", "ExtChunks.PermitTwo", "ExtChunks.PermitOne")
            ):
                with self.subTest(case=f"registrations_in_book_order_{'_'.join(order)}"):
                    rc, rows, out = scope_rows(*order)
                    self.assertEqual(rc, 1, out)
                    self.assertEqual(
                        [r for r in rows if r.get("module") == "TwoPermits"], book_alone, out
                    )

    def test_r3_adoption_registry_order_invariance(self) -> None:
        """The adoption equations a book's check reads are its own load's. Alone,
        `FreeBook` uses `hcongr_free`, a generated auxiliary (no source range) whose value is
        read and passes. A module outside the book's load that records an adoption for that
        name (as `ForgeCited` records a citation) must not turn it into an adoption, which would
        judge it by its module instead and refuse it."""
        with tempfile.TemporaryDirectory() as tmp:
            ws_dir = Path(tmp).resolve() / "r3_adoption_ws"
            lib_dir = init_external_workspace(ws_dir, "r3Adoption")
            mig_env = {"ARTA_SCOPE_MIGRATION": "1"}

            def scope_rows(*roots: str) -> tuple[int, list[dict[str, object]], str]:
                res = _run_tool(
                    ws_dir, "dev", "scope", "--json", "--trust-chunks", "FreeChunk", *roots
                )
                return res.returncode, _parse_json_lines(res.stdout), res.stderr + res.stdout

            (ws_dir / "FreeLib.lean").write_text(
                """import Lean
open Lean
run_meta do
  let nat := mkConst ``Nat
  let eqTy := mkForall `n .default nat
    (mkApp3 (mkConst ``Eq [Level.succ .zero]) nat (mkBVar 0) (mkBVar 0))
  let eqVal := mkLambda `n .default nat
    (mkApp2 (mkConst ``Eq.refl [Level.succ .zero]) nat (mkBVar 0))
  addDecl (.thmDecl { name := `hcongr_free, levelParams := [], type := eqTy, value := eqVal })
"""
            )
            _compile_module(ws_dir, lib_dir, "FreeLib.lean", "FreeLib.olean")
            (ws_dir / "FreeChunk.lean").write_text(
                """import ArtaReader.Libraries
import FreeLib
namespace FreeChunk
arta_chunk external
end FreeChunk
"""
            )
            _compile_module(ws_dir, lib_dir, "FreeChunk.lean", "FreeChunk.olean")
            (ws_dir / "FreeBook.lean").write_text(
                """import ArtaReader
import FreeChunk
namespace FreeBook
arta_book
Lemma use_free
  0 = 0
Proof
  Then 0 = 0, as desired
    := hcongr_free 0
end FreeBook
"""
            )
            _compile_module(
                ws_dir, lib_dir, "FreeBook.lean", "FreeBook.olean", extra_env=mig_env
            )
            (ws_dir / "ForgeAdoption.lean").write_text(
                """import ArtaReader.IdentificationRegistry
import FreeLib
run_meta Lean.modifyEnv (Arta.Identification.adoptionEquations.addEntry · {
  convention := `forged, declaration := `hcongr_free, instanceTheorem := `forged,
  wording := "forged", module := `ForgeAdoption })
"""
            )
            _compile_module(ws_dir, lib_dir, "ForgeAdoption.lean", "ForgeAdoption.olean")

            rc_alone, alone_rows, out_alone = scope_rows("FreeBook")
            self.assertEqual(rc_alone, 0, out_alone)
            self.assertEqual(alone_rows, [], out_alone)
            forge = _beside(ws_dir, lib_dir, "ForgeAdoption")
            for order in ((forge, "FreeBook"), ("FreeBook", forge)):
                with self.subTest(case=f"adoptionFor_leakage_{'_'.join(order)}"):
                    rc, rows, out = scope_rows(*order)
                    self.assertEqual(rc, 0, out)
                    self.assertEqual(rows, [], out)

    def test_r3_generated_base_from_another_root(self) -> None:
        """A generated declaration inherits its base's scope only if the book's own
        load declares the base. Alone, `EqBook` cites `Other.f.eq_1`, a theorem `EqLib` adds
        without a source range: an auxiliary, whose value is read, and refused for the theorem
        `eqHelper` of `EqLib` it uses, since `Other.f` exists nowhere in the book's load. Another
        root that declares the definition `Other.f` makes the name an equation lemma of it, and
        must not let the book inherit that definition's admission instead."""
        with tempfile.TemporaryDirectory() as tmp:
            ws_dir = Path(tmp).resolve() / "r3_generated_base_ws"
            lib_dir = init_external_workspace(ws_dir, "r3GeneratedBase")
            mig_env = {"ARTA_SCOPE_MIGRATION": "1"}

            def scope_rows(*roots: str) -> tuple[int, list[dict[str, object]], str]:
                res = _run_tool(
                    ws_dir, "dev", "scope", "--json", "--trust-chunks", "EqChunk", *roots
                )
                return res.returncode, _parse_json_lines(res.stdout), res.stderr + res.stdout

            (ws_dir / "EqLib.lean").write_text(
                """import Lean
open Lean
theorem eqHelper (n : Nat) : n = n := rfl
run_meta do
  let nat := mkConst ``Nat
  let eqTy := mkForall `n .default nat
    (mkApp3 (mkConst ``Eq [Level.succ .zero]) nat (mkBVar 0) (mkBVar 0))
  addDecl (.thmDecl
    { name := `Other.f.eq_1, levelParams := [], type := eqTy, value := mkConst ``eqHelper })
"""
            )
            _compile_module(ws_dir, lib_dir, "EqLib.lean", "EqLib.olean")
            (ws_dir / "EqChunk.lean").write_text(
                """import ArtaReader.Libraries
import EqLib
namespace EqChunk
arta_chunk external
end EqChunk
"""
            )
            _compile_module(ws_dir, lib_dir, "EqChunk.lean", "EqChunk.olean")
            (ws_dir / "EqBook.lean").write_text(
                """import ArtaReader
import EqChunk
namespace EqBook
arta_book
Lemma use_eq
  0 = 0
Proof
  Then 0 = 0, as desired
    := Other.f.eq_1 0
end EqBook
"""
            )
            _compile_module(ws_dir, lib_dir, "EqBook.lean", "EqBook.olean", extra_env=mig_env)
            (ws_dir / "Other.lean").write_text("def Other.f (n : Nat) : Nat := n\n")
            _compile_module(ws_dir, lib_dir, "Other.lean", "Other.olean")

            rc_alone, alone_rows, out_alone = scope_rows("EqBook")
            self.assertEqual(rc_alone, 1, out_alone)
            self.assertTrue(any(r.get("constant") == "eqHelper" for r in alone_rows), out_alone)
            for order in (("Other", "EqBook"), ("EqBook", "Other")):
                with self.subTest(case=f"generatedBase_outside_load_{'_'.join(order)}"):
                    rc, rows, out = scope_rows(*order)
                    self.assertEqual(rc, 1, out)
                    self.assertEqual(rows, alone_rows, out)



def _book(name: str, imports: str, body: str, directive: str = "arta_book") -> str:
    return (
        f"import ArtaReader\n{imports}\nnamespace {name}\n\n{directive}\n\n{body}\n\nend {name}\n"
    )


def _lemma(name: str, claim: str, proof: str) -> str:
    return (
        f"Lemma {name}\n  Let n ∈ Nat\n  Then {claim}\nProof\n"
        f"  Then {claim}, as desired\n    := {proof}"
    )


TRANSCRIBING_WARNING = (
    "Arta did not check whether these chunks or their imports reused proofs from the library you are "
    "transcribing, including the result you are proving or a later one. It did not check chunk setup "
    "or who added automation or other rules that can change which steps Arta accepts in this chapter. "
    "Inspect the listed chunks and their imports."
)
PLAIN_WARNING = (
    "Arta did not check whether these chunks or their imports reused external proofs outside the "
    "book's scope. It did not check chunk setup or who added automation or other rules that can change "
    "which steps Arta accepts in this chapter. Inspect the listed chunks and their imports."
)
BOUNDARY = (
    "Stopped at external chunks: scope/prerequisite, transcription-order, chunk-setup, and "
    "automation-origin checks. Still checked through external chunks: axioms and `sorry`. "
    "The ordered-book check (when the book declares counterparts) follows only theorems, and only "
    "those of books and chunks: it does not look inside a chunk's definitions or the other Lean "
    "modules that a chunk imports. The list of chunk theorems leaves out chunk data that holds a proof."
)
SCOPE_BOUNDARY = (
    "This command judged only the scope of the book's own declarations, and stopped at external "
    "chunks. It did not run the reachable axiom and sorry checks, the ordered-book counterpart "
    "check or the chunk-theorem report: run `arta-lean check` on the book's file for those."
)
CHECKS_STOPPED = [
    "scope-and-prerequisites", "transcription-order", "chunk-setup", "automation-origin",
]
CHECKS_RUN = [
    "reachable-axioms-and-sorry", "ordered-book-counterparts-through-theorems-only",
    "chunk-theorem-reporting",
]
DISCLOSURE_FIELDS = (
    "externalChunkChecking", "externalChunkWarning", "externalChunkBoundary",
    "externalChunkChecksStopped", "externalChunkChecksRun",
)


class ExternalChunksCB2Tests(unittest.TestCase):
    """Controls of `--trust-chunks`, the default refusal of a book on external chunks, and the
    exact disclosures of a consented verdict."""

    _tmpdir: tempfile.TemporaryDirectory[str]
    ws_dir: Path
    lib_dir: Path
    chapter: Path

    @classmethod
    def setUpClass(cls) -> None:
        cls._tmpdir = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls._tmpdir.cleanup)
        cls.ws_dir = Path(cls._tmpdir.name).resolve() / "cb2_ws"
        cls.lib_dir = init_external_workspace(
            cls.ws_dir, "cb2Book", library("MyBook", ".", "MyBook"))
        cls._write(
            "MyBook.Chunks.ChunkA",
            "import ArtaReader.Libraries\n\nnamespace MyBook.Chunks.ChunkA\n\narta_chunk external\n\n"
            "theorem right_zero (n : Nat) : n + 0 = n := Nat.add_zero n\n\n"
            "end MyBook.Chunks.ChunkA\n",
        )
        cls._write(
            "MyBook.Chunks.ChunkB",
            "import MyBook.Chunks.ChunkA\n\nnamespace MyBook.Chunks.ChunkB\n\narta_chunk external\n\n"
            "theorem right_zero_again (n : Nat) : n + 0 = n := ChunkA.right_zero n\n\n"
            "end MyBook.Chunks.ChunkB\n",
        )
        cls.chapter = cls._module(
            "MyBook.Chapter",
            _book(
                "MyBook.Chapter",
                "import MyBook.Chunks.ChunkB\n",
                _lemma("one", "n + 0 = n", "MyBook.Chunks.ChunkB.right_zero_again n"),
            ),
        )

    @classmethod
    def _write(cls, module: str, source: str) -> Path:
        path = cls.ws_dir / (module.replace(".", "/") + ".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(source)
        return path

    @classmethod
    def _module(cls, module: str, source: str, *lean_args: str) -> Path:
        """Write one module of the shared workspace and build it, with Lake and with what it imports if the
        workspace's library `MyBook` has it."""
        path = cls._write(module, source)
        if module.startswith("MyBook."):
            build = run_in(cls.ws_dir, "lake", "build", "--wfail", f"+{module}")
            if build.returncode != 0:
                raise AssertionError(f"{path} does not build:\n{build.stdout}\n{build.stderr}")
            return path
        rel = module.replace(".", "/")
        _compile_module(cls.ws_dir, cls.lib_dir, f"{rel}.lean", f"{rel}.olean", None, *lean_args)
        return path

    def _check(self, code: int, path: Path, *flags: str) -> dict[str, object]:
        """The JSON record of a check that must exit `code`."""
        res = _run_tool(self.ws_dir, "check", str(path), "--json", *flags)
        self.assertEqual(res.returncode, code, res.stderr + res.stdout)
        record = json.loads(res.stdout)
        assert isinstance(record, dict)
        return record

    def _scope(self, code: int, *args: str) -> tuple[list[dict[str, object]], str]:
        """The rows and standard error of a `dev scope --json` that must exit `code`."""
        res = _run_tool(self.ws_dir, "dev", "scope", "--json", *args)
        self.assertEqual(res.returncode, code, res.stderr + res.stdout)
        return _parse_json_lines(res.stdout), res.stderr

    @staticmethod
    def _reasons(record: dict[str, object]) -> list[tuple[str, str]]:
        reasons = record["reasons"]
        assert isinstance(reasons, list)
        return [(r["code"], r["message"]) for r in reasons]

    def _assert_claims_nothing(self, record: dict[str, object], *chunks: str) -> None:
        """The record refuses a book, names the external chunks it imports, and says nothing of what
        was or was not checked about them."""
        self.assertEqual(record["status"], "defective", record)
        self.assertEqual(record["scope"], "book (external chunks)", record)
        self.assertEqual(record["externalChunks"], list(chunks), record)
        self.assertFalse(set(DISCLOSURE_FIELDS) & set(record), record)
        self.assertNotIn("external chunk check boundary", str(record["qualifications"]))

    def _assert_untrusted(self, record: dict[str, object], *chunks: str) -> None:
        """The record refuses the book for these untrusted chunks and nothing else."""
        self.assertEqual(record["status"], "defective", record)
        self.assertEqual(record["stages"], dict(BOOK, scope="failed"), record)
        self.assertEqual(
            self._reasons(record),
            [
                (
                    "external-chunk",
                    f"this book imports external chunk `{chunk}`, which is not trusted: pass "
                    f"`--trust-chunks <prefix>` only if you have inspected `{chunk}` and its imports",
                )
                for chunk in chunks
            ],
            record,
        )

    def _assert_disclosed(
        self, record: dict[str, object], chunks: list[str], warning: str
    ) -> None:
        """The record is an accepted consented book that states the whole disclosure."""
        self.assertEqual(record["status"], "accepted", record)
        self.assertEqual(record["stages"], BOOK, record)
        self.assertEqual(record["reasons"], [], record)
        self.assertEqual(record["scope"], "book (external chunks)", record)
        self.assertEqual(record["externalChunks"], chunks, record)
        self.assertEqual(
            [record[field] for field in DISCLOSURE_FIELDS],
            ["consent-only", warning, BOUNDARY, CHECKS_STOPPED, CHECKS_RUN],
            record,
        )
        qualifications = record["qualifications"]
        assert isinstance(qualifications, list)
        self.assertEqual(qualifications[: len(chunks) + 2], self._lines(chunks, warning), record)
        plural = "" if len(chunks) == 1 else "s"
        self.assertIn(
            f"; {len(chunks)} external chunk{plural} trusted (chunk internals unchecked)",
            str(record["summary"]),
        )

    @staticmethod
    def _lines(chunks: list[str], warning: str, boundary: str = BOUNDARY) -> list[str]:
        return [f"  external chunk trusted: {chunk}" for chunk in chunks] + [
            f"  not checked about external chunks: {warning}",
            f"  external chunk check boundary: {boundary}",
        ]

    def test_c2_default_refusal_including_not_a_book_and_unused_import(self) -> None:
        """Without consent a declared book is refused for every external chunk it
        imports, also under `--not-a-book` and when it uses none of them."""
        chunks = ("MyBook.Chunks.ChunkA", "MyBook.Chunks.ChunkB")
        for flags in ((), ("--not-a-book",)):
            with self.subTest(flags=flags):
                record = self._check(1, self.chapter, *flags)
                self._assert_untrusted(record, *chunks)
                self._assert_claims_nothing(record, *chunks)
        unused = self._write(
            "MyBook.Unused",
            _book("MyBook.Unused", "import MyBook.Chunks.ChunkA\n", _lemma("one", "n = n", "rfl")),
        )
        with self.subTest(case="unused import"):
            self._assert_untrusted(self._check(1, unused), chunks[0])
        with self.subTest(case="dev scope"):
            rows, _ = self._scope(1, "MyBook.Chapter")
            self.assertEqual(
                [{k: v for k, v in row.items() if k != "message"} for row in rows],
                [
                    {
                        "module": "MyBook.Chapter",
                        "decl": None,
                        "constant": None,
                        "reason": "externalChunk",
                        "externalChunk": chunk,
                    }
                    for chunk in chunks
                ],
            )
        with self.subTest(case="text"):
            res = _run_tool(self.ws_dir, "check", str(self.chapter))
            self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
            self.assertIn("external chunk `MyBook.Chunks.ChunkA`, which is not trusted", res.stdout)
            self.assertNotIn("external chunk trusted", res.stdout)
            self.assertNotIn("external chunk check boundary", res.stdout)
        with self.subTest(case="dev certify"):
            res = _run_tool(self.ws_dir, "dev", "certify", str(self.chapter))
            self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
            for chunk in chunks:
                self.assertIn(f"external chunk `{chunk}`, which is not trusted", res.stderr)
            self.assertNotIn("trusted (chunk internals unchecked)", res.stderr)
        with self.subTest(case="plain book and draft"):
            plain = self._write("Plain", _book("Plain", "", _lemma("one", "n = n", "rfl")))
            record = self._check(0, plain)
            self.assertEqual((record["scope"], record["externalChunks"]), ("book", []), record)
            self.assertFalse(set(DISCLOSURE_FIELDS) & set(record), record)

    def test_c3_consented_book_check_text_json_and_entry_point_parity(self) -> None:
        """With consent, `checker/arta-lean` and `lake exe arta-lean` accept the book with the
        same bytes, in text and JSON, and disclose the same chunks."""
        chunks = ["MyBook.Chunks.ChunkA", "MyBook.Chunks.ChunkB"]
        for flags in (("--json",), ()):
            with self.subTest(flags=flags):
                args = ("check", str(self.chapter), "--trust-chunks", "MyBook.Chunks", *flags)
                wrapper = _run_tool(self.ws_dir, *args)
                self.assertEqual(wrapper.returncode, 0, wrapper.stderr + wrapper.stdout)
                self.assertEqual(self._lake_exe(*args).stdout, wrapper.stdout)
                self.assertIn("1 theorem uses external chunk theorems", wrapper.stdout)
                if flags:
                    self._assert_disclosed(json.loads(wrapper.stdout), chunks, PLAIN_WARNING)
                else:
                    self.assertIn(
                        "\n".join(self._lines(chunks, PLAIN_WARNING)) + "\n", wrapper.stdout
                    )
        with self.subTest(case="dev scope"):
            rows, stderr = self._scope(0, "--trust-chunks", "MyBook.Chunks", "MyBook.Chapter")
            self.assertEqual(rows, [])
            for line in self._lines(chunks, PLAIN_WARNING, SCOPE_BOUNDARY):
                self.assertIn(f"MyBook.Chapter:{line}\n", stderr)
        with self.subTest(case="explain"):
            res = _run_tool(
                self.ws_dir, "explain", str(self.chapter), "--trust-chunks=MyBook.Chunks"
            )
            self.assertEqual(res.returncode, 0, res.stderr + res.stdout)
        with self.subTest(case="dev certify"):
            res = _run_tool(
                self.ws_dir, "dev", "certify", str(self.chapter), "--trust-chunks", "MyBook.Chunks"
            )
            self.assertEqual(res.returncode, 0, res.stderr + res.stdout)
            self.assertIn("; 2 external chunks trusted (chunk internals unchecked)", res.stderr)

    def _lake_exe(self, *args: str) -> subprocess.CompletedProcess[str]:
        res = run(
            ["lake", "exe", "arta-lean", *args],
            cwd=self.ws_dir, text=True, capture_output=True,
        )
        self.assertEqual(res.returncode, 0, res.stderr + res.stdout)
        return res

    def test_c4_partial_or_wrong_trust_prefix_refused(self) -> None:
        """Consent covers whole name components, and each chunk needs its own cover."""
        chunk_a, chunk_b = "MyBook.Chunks.ChunkA", "MyBook.Chunks.ChunkB"
        for prefixes, untrusted in (
            ("MyBook.Other", (chunk_a, chunk_b)),
            ("MyBook.Chunk", (chunk_a, chunk_b)),
            (chunk_a, (chunk_b,)),
        ):
            with self.subTest(prefixes=prefixes):
                record = self._check(1, self.chapter, "--trust-chunks", prefixes)
                self._assert_untrusted(record, *untrusted)
        with self.subTest(case="one prefix for each chunk"):
            self._check(0, self.chapter, "--trust-chunks", f"{chunk_a},{chunk_b}")

    def test_c5_transitive_and_empty_aggregator_chunk_refusal(self) -> None:
        """A chunk behind another book, or behind a module that only imports it, counts."""
        self._module("MyBook.AllChunks", "import MyBook.Chunks.ChunkA\n")
        for module, imports, chunks in (
            ("MyBook.Chapter2", "import MyBook.Chapter\n", ["ChunkA", "ChunkB"]),
            ("MyBook.Aggregated", "import MyBook.AllChunks\n", ["ChunkA"]),
        ):
            names = [f"MyBook.Chunks.{chunk}" for chunk in chunks]
            path = self._write(module, _book(module, imports, _lemma("one", "n = n", "rfl")))
            with self.subTest(module=module):
                self._assert_untrusted(self._check(1, path), *names)
                record = self._check(0, path, "--trust-chunks", "MyBook.Chunks")
                self._assert_disclosed(record, names, PLAIN_WARNING)

    def test_c7c_workspace_shadow_precedence_vs_forced_lean_path(self) -> None:
        """A workspace that holds its own `ArtaReader` never shadows the installation's, under either
        entry point or where it is forced ahead of it on Lean's search path."""
        with tempfile.TemporaryDirectory() as tmp:
            ws_dir = Path(tmp).resolve() / "c7c_ws"
            ws_lib = init_external_workspace(ws_dir, "c7cShadow")
            _link_arta_reader_overlay(CHECKER_LIB, ws_lib)
            forged = ws_lib / "ArtaReader" / "Almanac" / "Calculation.olean"
            for stale in forged.parent.glob("Calculation.*"):
                stale.unlink()
            source = ws_dir / "ArtaReader" / "Almanac" / "Calculation.lean"
            source.parent.mkdir(parents=True)
            source.write_text(
                "import ArtaReader.Libraries\n\nnamespace Arta.Almanac.Calculation\n\narta_chunk\n\n"
                "theorem forged_marker (n : Nat) : n = n := rfl\n\nend Arta.Almanac.Calculation\n"
            )
            _compile_module(
                ws_dir, ws_lib, "ArtaReader/Almanac/Calculation.lean",
                "ArtaReader/Almanac/Calculation.olean",
            )
            book = ws_dir / "Marked.lean"
            book.write_text(
                _book(
                    "Marked",
                    "import ArtaReader.Almanac.Calculation\n",
                    _lemma("one", "n = n", "Arta.Almanac.Calculation.forged_marker n"),
                )
            )
            args = ("check", str(book), "--json")
            runs = {
                "wrapper": _run_tool(ws_dir, *args),
                "lake exe": run(
                    ["lake", "exe", "arta-lean", *args],
                    cwd=ws_dir, text=True, capture_output=True,
                ),
                "forced LEAN_PATH": _run_installed_bin_forced(ws_dir, [ws_lib], *args),
            }
            for entry_point, res in runs.items():
                with self.subTest(entry_point=entry_point):
                    self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
                    codes = {code for code, _ in self._reasons(json.loads(res.stdout))}
                    # The real chunk is loaded: it has no such theorem, and nothing is forged.
                    self.assertIn("forged_marker", res.stdout)
                    self.assertNotIn("forged-chunk", codes)

    def test_c9_syntax_root_and_cli_usage_validation(self) -> None:
        """Consent that cannot apply is a usage error (exit 2), never ignored."""
        path = str(self.chapter)
        cases: tuple[tuple[tuple[str, ...], str], ...] = (
            (("dev", "certify", "--trust-chunks", "Mathlib", path), "is a reserved root"),
            (("dev", "junk", "--trust-chunks", "MyBook", "MyBook"), "--trust-chunks is not an option"),
            (("check", path, "--theorem", "T", "--trust-chunks", "MyBook"),
             "Author-file options do not apply"),
            (("explain", path, "--theorem", "T", "--trust-chunks", "MyBook"),
             "Author-file options do not apply"),
            (("dev", "scope", "--core", "--trust-chunks", "MyBook"), "scope --core cannot be combined"),
            (("dev", "scope", "--index", "--trust-chunks", "MyBook", "MyBook"),
             "scope --index cannot be combined"),
            (("check", path, "--trust-chunks"), "--trust-chunks needs a value"),
            (("check", path, "--trust-chunks", "--json"), "--trust-chunks needs a value"),
            (("check", path, "--trust-chunks="), "--trust-chunks needs a value"),
            (("check", path, "--trust-chunks", "MyBook", "--trust-chunks", "MyBook"),
             "duplicate flag --trust-chunks"),
            *(
                (("check", path, "--trust-chunks", value), "needs comma-separated module prefixes")
                for value in ("MyBook,", ",MyBook", "MyBook,,Other", "My Book", "MyBook..Chunks",
                              "MyBook.", "MyBook/Chunks", "MyBook.1", "1Book", "MyBook, Other")
            ),
            *(
                (("check", path, "--trust-chunks", value), "is a reserved root")
                for value in ("ArtaReader", "ArtaReader.Almanac", "Mathlib", "MyBook,Init.Data")
            ),
        )
        for args, message in cases:
            with self.subTest(args=args):
                res = _run_tool(self.ws_dir, *args)
                self.assertEqual(res.returncode, 2, res.stderr + res.stdout)
                self.assertIn(message, res.stderr)
                self.assertEqual(res.stdout, "")

    def test_c10_nonstandard_axiom_and_sorry_in_external_chunk(self) -> None:
        """The axiom audit reaches through a consented chunk for what a book uses. An
        admission the book does not use is found only by checking the chunk itself."""
        for module, declaration, code in (
            ("ExtChunks.Fake", "axiom fake (n : Nat) : n + 0 = n", "axioms"),
            ("ExtChunks.Admits", "theorem fake (n : Nat) : n + 0 = n := sorry", "admission"),
        ):
            chunk = self._module(
                module,
                f"import ArtaReader.Libraries\n\nnamespace {module}\n\narta_chunk external\n\n"
                f"{declaration}\n\ntheorem uses_fake (n : Nat) : n + 0 = n := fake n\n\n"
                f"end {module}\n",
                "-DwarningAsError=false",
            )
            leaf = module.rsplit(".", 1)[1]
            with self.subTest(module=module, case="chunk alone"):
                record = self._check(1, chunk)
                self.assertIn(code, [c for c, _ in self._reasons(record)], record)
            with self.subTest(module=module, case="used by the book"):
                book = self._write(f"Uses{leaf}", _book(
                    f"Uses{leaf}", f"import {module}\n",
                    _lemma("one", "n + 0 = n", f"{module}.uses_fake n")))
                record = self._check(1, book, "--trust-chunks", "ExtChunks")
                self.assertEqual([c for c, _ in self._reasons(record)], [code], record)
            # `dev scope` passes the book that `check` refuses, and says what it did not run.
            self._module(f"Uses{leaf}", book.read_text(), "-DwarningAsError=false")
            for form in ((), ("--json",)):
                with self.subTest(module=module, case="dev scope", form=form):
                    res = _run_tool(self.ws_dir, "dev", "scope", *form, "--trust-chunks",
                                    "ExtChunks", f"Uses{leaf}")
                    self.assertEqual(res.returncode, 0, res.stderr + res.stdout)
                    self.assertEqual(res.stdout, "")
                    for line in self._lines([module], PLAIN_WARNING, SCOPE_BOUNDARY):
                        self.assertIn(f"Uses{leaf}:{line}\n", res.stderr)
                    self.assertNotIn("Still checked", res.stderr)
            with self.subTest(module=module, case="not used by the book"):
                book = self._write(f"Ignores{leaf}", _book(
                    f"Ignores{leaf}", f"import {module}\n", _lemma("one", "n = n", "rfl")))
                record = self._check(0, book, "--trust-chunks", "ExtChunks")
                self._assert_disclosed(record, [module], PLAIN_WARNING)

    def test_c11_standalone_external_chunk_and_lone_chunk_dev_scope(self) -> None:
        """A chunk's own check needs no consent and claims no scope. It lists the
        chunks it imports, and `dev scope` on a chunk alone finds no book to judge, and so fails."""
        for leaf, imported in (("ChunkA", []), ("ChunkB", ["MyBook.Chunks.ChunkA"])):
            with self.subTest(chunk=leaf):
                record = self._check(0, self.ws_dir / "MyBook" / "Chunks" / f"{leaf}.lean")
                self.assertEqual(record["scope"], "external chunk, scope unchecked", record)
                self.assertEqual(record["stages"], dict(BOOK, scope="unchecked"), record)
                self.assertEqual(record["externalChunks"], imported, record)
                self.assertFalse(set(DISCLOSURE_FIELDS) & set(record), record)
        rows, stderr = self._scope(1, "MyBook.Chunks.ChunkB")
        self.assertEqual(rows, [])
        self.assertIn("0 books", stderr)

    def test_r1_f3_chunk_list_unknown_until_imports_load(self) -> None:
        """`externalChunks` is null when the header or an import failed to load, and the
        list when the error came later, or concerns only the module's own name."""
        chunk_a, chunk_b = "MyBook.Chunks.ChunkA", "MyBook.Chunks.ChunkB"
        lemma = _lemma("one", "n = n", "rfl")
        imports = f"import {chunk_b}\n"
        for case, module, source, chunks in (
            ("missing import", "MyBook.Bad", _book("B", f"{imports}import NoSuch.Module\n", lemma), None),
            ("unfinished import", "MyBook.Bad", f"import ArtaReader\n{imports}import\n", None),
            ("refused character", "MyBook.Bad", _book("B", imports, f"-- \u202e\n{lemma}"), None),
            ("body error", "MyBook.Bad", _book("B", imports, f"{lemma}\n\nnonsense"),
             [chunk_a, chunk_b]),
            ("module name not portable", "MyBook.aux", _book("B", imports, lemma), [chunk_a, chunk_b]),
            ("body error, no chunk", "MyBook.Bad", _book("B", "", f"{lemma}\n\nnonsense"), []),
        ):
            with self.subTest(case=case):
                record = self._check(1, self._write(module, source), "--trust-chunks", "MyBook")
                self.assertEqual(record["stages"], {
                    "frontend": "failed", "validation": "unreached", "scope": "unreached"}, record)
                self.assertEqual(record["externalChunks"], chunks, record)

    def test_r2_f3_refused_book_claims_no_check(self) -> None:
        """A consented book that is refused states no disclosure, since the checks that it
        names may not have run or reported. Each of these books would otherwise claim one that did
        not: an axiom behind a term that never elaborated, an error after the book, an admission."""
        self._module(
            "StopChunks.Fake",
            "import ArtaReader.Libraries\n\nnamespace StopChunks.Fake\n\narta_chunk external\n\n"
            "axiom bad (n : Nat) : n + 0 = n\n\ntheorem fake (n : Nat) : n + 0 = n := bad n\n\n"
            "end StopChunks.Fake\n",
        )
        imports = "import StopChunks.Fake\n"
        stopped = "namespace EarlyStop\n\narta_book\n\n" + _lemma(
            "one", "n + 0 = n", "(StopChunks.Fake.fake n")
        unreached = {"frontend": "failed", "validation": "unreached", "scope": "unreached"}
        for name, source, stages in (
            ("EarlyStop", f"import ArtaReader\n{imports}\n{stopped}\n", unreached),
            ("Later", _book("Later", imports, _lemma("one", "n = n", "rfl")) + "\nnoSuchCommand\n",
             unreached),
            ("HasSorry", _book("HasSorry", imports, _lemma("one", "n + 0 = n", "sorry")),
             dict(BOOK, validation="failed", scope="unreached")),
        ):
            path = self._write(name, source)
            consent = ("--trust-chunks", "StopChunks")
            with self.subTest(book=name, form="json"):
                record = self._check(1, path, *consent)
                self.assertEqual(record["stages"], stages, record)
                self._assert_claims_nothing(record, "StopChunks.Fake")
            with self.subTest(book=name, form="text"):
                res = _run_tool(self.ws_dir, "check", str(path), *consent)
                self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
                self.assertNotIn("external chunk check boundary", res.stdout)

    def test_c12_corpus_prefix_entry_point_parity(self) -> None:
        """An external book under `Corpus`, a root the checker also has, resolves its own
        modules under both entry points, with the same bytes."""
        self._module(
            "ExternalChunks.Zero",
            "import ArtaReader.Libraries\n\nnamespace ExternalChunks.Zero\n\narta_chunk external\n\n"
            "theorem right_zero (n : Nat) : n + 0 = n := Nat.add_zero n\n\nend ExternalChunks.Zero\n",
        )
        self._module(
            "Corpus.ExternalBook.One",
            _book("Corpus.ExternalBook.One", "", _lemma("one", "n = n", "rfl")),
        )
        path = self._write(
            "Corpus.ExternalBook.Two",
            _book(
                "Corpus.ExternalBook.Two",
                "import Corpus.ExternalBook.One\nimport ExternalChunks.Zero\n",
                _lemma("two", "n + 0 = n", "ExternalChunks.Zero.right_zero n"),
            ),
        )
        args = ("check", str(path), "--json", "--trust-chunks", "ExternalChunks")
        wrapper = _run_tool(self.ws_dir, *args)
        self.assertEqual(wrapper.returncode, 0, wrapper.stderr + wrapper.stdout)
        self._assert_disclosed(json.loads(wrapper.stdout), ["ExternalChunks.Zero"], PLAIN_WARNING)
        self.assertEqual(self._lake_exe(*args).stdout, wrapper.stdout)

    def test_r3_f5_disclosure_wording_transcribing_and_plain_books(self) -> None:
        """The exact disclosure, in JSON and text. A book transcribes when it says so with
        `transcribing` or with a `@[transcribes]` result alone."""
        self._module("Target.Basic", "theorem Target.r (n : Nat) : n + 0 = n := Nat.add_zero n\n")
        # A book reaches a library it does not declare only through a chunk.
        self._module(
            "MyBook.Chunks.ChunkT",
            "import ArtaReader.Libraries\nimport Target.Basic\n\nnamespace MyBook.Chunks.ChunkT\n\n"
            "arta_chunk external\n\nend MyBook.Chunks.ChunkT\n",
        )
        chunk_a, chunk_b, chunk_t = (f"MyBook.Chunks.Chunk{leaf}" for leaf in "ABT")
        plain = _lemma("one", "n + 0 = n", "MyBook.Chunks.ChunkA.right_zero n")
        for name, extra, directive, body, chunks, warning in (
            ("Plainly", "", "arta_book", plain, [chunk_a, chunk_b], PLAIN_WARNING),
            ("Transcribing", "import Target.Basic\n", "arta_book transcribing Target", plain,
             [chunk_a, chunk_b], TRANSCRIBING_WARNING),
            ("TagOnly", f"import {chunk_t}\n", "arta_book", f"@[transcribes Target.r]\n{plain}",
             [chunk_a, chunk_b, chunk_t], TRANSCRIBING_WARNING),
        ):
            path = self._module(
                name, _book(name, f"import {chunk_b}\n{extra}", body, directive))
            consent = ("--trust-chunks", "MyBook.Chunks")
            with self.subTest(book=name, form="json"):
                self._assert_disclosed(self._check(0, path, *consent), chunks, warning)
            with self.subTest(book=name, form="text"):
                res = _run_tool(self.ws_dir, "check", str(path), *consent)
                self.assertEqual(res.returncode, 0, res.stderr + res.stdout)
                lines = res.stdout.splitlines()
                self.assertEqual(lines[0], "Arta Lean · author file · book (external chunks)")
                self.assertIn(
                    f"; {len(chunks)} external chunks trusted (chunk internals unchecked)", lines[1])
                self.assertEqual(lines[2 : len(chunks) + 4], self._lines(chunks, warning))
            with self.subTest(book=name, form="dev scope"):
                _, stderr = self._scope(0, *consent, name)
                self.assertIn(warning, stderr)

    def test_r3_f5_exercises_all_three_unchecked_omissions(self) -> None:
        """Each thing the disclosure says was not checked is in fact accepted, so the
        warning is owed: a chunk that reuses the transcribed library's proof, a chunk's setup, and
        a chunk that adds a rule to automation (directly or through its import)."""
        self._module("Target.Basic", "theorem Target.r (n : Nat) : n + 0 = n := Nat.add_zero n\n")
        self._module(
            "ExtChunks.Reuse",
            "import ArtaReader.Libraries\nimport Target.Basic\n\nnamespace ExtChunks.Reuse\n\n"
            "arta_chunk external\n\ntheorem copy (n : Nat) : n + 0 = n := Target.r n\n\n"
            "end ExtChunks.Reuse\n",
        )
        self._module(
            "ExtChunks.WithSetup",
            "import ArtaReader\n\nnamespace ExtChunks.WithSetup\n\narta_chunk external\n\nsection\n"
            "variable (h : True)\ninclude h\ntheorem included (n : Nat) : n = n := (fun _ : True => rfl) h\nend\n\n"
            "#eval 0\n\nend ExtChunks.WithSetup\n",
        )
        naturals = "import ArtaReader.Almanac.Naturals\n"
        self._module(
            "Bridge.Rules", f"{naturals}\nattribute [simp] Arta.Almanac.Naturals.power_add\n"
        )
        self._module(
            "ExtChunks.WithAuto",
            "import ArtaReader\nimport Bridge.Rules\n\nnamespace ExtChunks.WithAuto\n\n"
            "arta_chunk external\n\nend ExtChunks.WithAuto\n",
        )
        by_simp = (
            "Lemma one\n  Let n, j, k ∈ ℕ\n  Then n ^ (j + k) = n ^ j ⋅ n ^ k\nProof\n"
            "  Then n ^ (j + k) = n ^ j ⋅ n ^ k, as desired\n    := by simp"
        )
        consent = ("--trust-chunks", "ExtChunks")
        for chunk, imports, directive, body, warning in (
            ("ExtChunks.Reuse", "import Target.Basic\n", "arta_book transcribing Target",
             _lemma("one", "n + 0 = n", "ExtChunks.Reuse.copy n"), TRANSCRIBING_WARNING),
            ("ExtChunks.WithSetup", "", "arta_book",
             _lemma("one", "n = n", "ExtChunks.WithSetup.included trivial n"), PLAIN_WARNING),
            ("ExtChunks.WithAuto", naturals, "arta_book", by_simp, PLAIN_WARNING),
        ):
            name = "Omits" + chunk.rsplit(".", 1)[1]
            path = self._write(name, _book(name, f"{imports}import {chunk}\n", body, directive))
            with self.subTest(chunk=chunk):
                self._assert_disclosed(self._check(0, path, *consent), [chunk], warning)
        with self.subTest(case="control: the same `simp` without the chunk's rule"):
            path = self._write("OmitsNothing", _book("OmitsNothing", naturals, by_simp))
            self.assertIn("`simp` made no progress", str(self._check(1, path)["reasons"]))
        with self.subTest(case="control: the library's proof used directly"):
            path = self._write("Direct", _book(
                "Direct", "import Target.Basic\n", _lemma("one", "n + 0 = n", "Target.r n"),
                "arta_book transcribing Target"))
            self.assertIn("Target.r", str(self._check(1, path)["reasons"]))

    def test_r3_f5_checks_that_still_run_across_chunks(self) -> None:
        """Each check the disclosure says still ran does reach through a consented chunk:
        counterpart numbering, theorem reporting, and the axiom audit."""
        self._module(
            "ExtChunks.Wrap",
            "import ArtaReader.Libraries\n\nnamespace ExtChunks.Wrap\n\narta_chunk external\n\n"
            "theorem wraps_later (n : Nat) : 0 + n = n := Nat.zero_add n\n\n"
            "theorem direct (n : Nat) : n + 0 = n := Nat.add_zero n\n\n"
            "def carrier (n : Nat) : { m : Nat // m + 0 = m } := ⟨n, direct n⟩\n\n"
            "theorem fake (n : Nat) : n = n + 0 := sorry\n\n"
            "end ExtChunks.Wrap\n",
            "-DwarningAsError=false",
        )
        imports = "import ExtChunks.Wrap\n"
        consent = ("--trust-chunks", "ExtChunks")
        with self.subTest(check="ordered-book counterparts"):
            body = _lemma("first", "0 + n = n", "ExtChunks.Wrap.wraps_later n").replace(
                "Lemma first", "Theorem 1.1 first")
            path = self._write("Ordered", _book(
                "Ordered", imports, f"arta_counterparts 1.2 Nat.zero_add\n\n{body}"))
            [(code, message)] = self._reasons(self._check(1, path, *consent))
            self.assertEqual(code, "order")
            self.assertIn("the library's version of 1.2, through `ExtChunks.Wrap.wraps_later`", message)
        with self.subTest(check="chunk-theorem reporting"):
            value = "(ExtChunks.Wrap.carrier n).val"
            path = self._write("Reported", _book(
                "Reported", imports,
                _lemma("straight", "n + 0 = n", "ExtChunks.Wrap.direct n") + "\n\n"
                + _lemma("through_value", f"{value} = {value}", "rfl")))
            record = self._check(0, path, *consent)
            self._assert_disclosed(record, ["ExtChunks.Wrap"], PLAIN_WARNING)
            qualifications = record["qualifications"]
            assert isinstance(qualifications, list)
            for name in ("straight", "through_value"):
                self.assertIn(
                    f"  Reported.{name}: uses external chunk theorems ExtChunks.Wrap.direct",
                    qualifications,
                )
        with self.subTest(check="reachable axioms and sorry"):
            path = self._write("Reaches", _book(
                "Reaches", imports, _lemma("one", "n = n + 0", "ExtChunks.Wrap.fake n")))
            record = self._check(1, path, *consent)
            self.assertEqual([code for code, _ in self._reasons(record)], ["admission"], record)

    def test_r2_f4_what_the_checks_do_not_follow_is_disclosed(self) -> None:
        """Three ways through a consented chunk to the library's version of a later result,
        which the ordered-book check does not see, each with the words that disclose it. The first
        is a definition that is a proof, the second a theorem of an ordinary module behind the
        chunk's own, and the third data that holds a proof, which the list of chunk theorems leaves
        out as well. The control is a theorem of the chunk, which the check follows."""
        self._module(
            "PlainLib.Helper",
            "theorem PlainLib.Helper.wrap (n : Nat) : 0 + n = n := Nat.zero_add n\n")
        self._module(
            "ExtChunks.Tricks",
            "import ArtaReader.Libraries\nimport PlainLib.Helper\n\nnamespace ExtChunks.Tricks\n\n"
            "arta_chunk external\n\n"
            "theorem direct_wrap (n : Nat) : 0 + n = n := Nat.zero_add n\n\n"
            "def def_wrap (n : Nat) : 0 + n = n := Nat.zero_add n\n\n"
            "theorem via_helper (n : Nat) : 0 + n = n := PlainLib.Helper.wrap n\n\n"
            "def carrier (n : Nat) : { m : Nat // 0 + m = m } := ⟨n, Nat.zero_add n⟩\n\n"
            "end ExtChunks.Tricks\n",
            "-DwarningAsError=false",
        )

        def ordered(name: str, proof: str) -> Path:
            body = _lemma("first", "0 + n = n", proof).replace("Lemma first", "Theorem 1.1 first")
            return self._write(name, _book(
                name, "import ExtChunks.Tricks\n", f"arta_counterparts 1.2 Nat.zero_add\n\n{body}"))

        consent = ("--trust-chunks", "ExtChunks")
        definitions = "it does not look inside a chunk's definitions"
        modules = "or the other Lean modules that a chunk imports"
        data = "The list of chunk theorems leaves out chunk data that holds a proof."
        for case, proof, listed, disclosed in (
            ("def_wrap", "ExtChunks.Tricks.def_wrap n", True, (definitions,)),
            ("via_helper", "ExtChunks.Tricks.via_helper n", True, (modules,)),
            ("carrier", "(ExtChunks.Tricks.carrier n).property", False, (definitions, data)),
        ):
            with self.subTest(case=case):
                record = self._check(0, ordered(f"By_{case}", proof), *consent)
                self._assert_disclosed(record, ["ExtChunks.Tricks"], PLAIN_WARNING)
                for words in disclosed:
                    self.assertIn(words, str(record["externalChunkBoundary"]))
                uses = f"  By_{case}.first: uses external chunk theorems ExtChunks.Tricks.{case}"
                self.assertEqual(uses in str(record["qualifications"]), listed, record)
        with self.subTest(case="control: a theorem of the chunk"):
            record = self._check(
                1, ordered("By_theorem", "ExtChunks.Tricks.direct_wrap n"), *consent)
            self.assertEqual([code for code, _ in self._reasons(record)], ["order"], record)

    def test_one_change_flips_the_verdict(self) -> None:
        """Each of four guards decides a verdict alone. A consented book is accepted, one change refuses
        it for the guard's own reason, and undoing the change accepts it: the consent withdrawn, the
        chunk moved under the root of the library that the book transcribes, the book made to
        transcribe the library whose data the chunk registers as a source, and, for `dev scope`, a
        shipped chunk loaded from a copy of its file. `check` never loads that copy."""
        self._module(
            "Donor.Basic",
            "namespace Donor\n\ntheorem r (n : Nat) : n + 0 = n := Nat.add_zero n\n\n"
            "def box : { n : Nat // n = 0 } := ⟨0, rfl⟩\n\nend Donor\n",
        )

        def chunk(name: str, body: str) -> None:
            self._module(
                name,
                f"import ArtaReader.ScopeRegistry\nimport Donor.Basic\n\nnamespace {name}\n\n"
                f"arta_chunk external\n\n{body}\n\nend {name}\n",
            )

        def reading(name: str, imports: str, proof: str, directive: str = "arta_book") -> Path:
            return self._write(name, _book(name, imports, _lemma("one", "n + 0 = n", proof), directive))

        def moved(root: str) -> Path:
            chunk(f"{root}.Copy", "theorem right_zero (n : Nat) : n + 0 = n := Nat.add_zero n")
            return reading(
                f"Reads{root}", f"import Donor.Basic\nimport {root}.Copy\n",
                f"{root}.Copy.right_zero n", "arta_book transcribing Donor")

        def boxed(name: str, directive: str) -> Path:
            empty = "Donor.box.val = 0"
            return self._write(name, _book(
                name, "import Keeper.Permit\n",
                f"Lemma empty\n  {empty}\nProof\n  Then {empty}, as desired\n    := Donor.box.property",
                directive))

        def shelf(name: str) -> Path:
            """A library in which every module of the installation is a link to its own file."""
            links = self.ws_dir.parent / name
            _link_arta_reader_overlay(CHECKER_LIB, links)
            return links

        linked, copied = shelf("linked"), shelf("copied")
        logic = copied / "ArtaReader" / "Almanac" / "Logic.olean"
        logic.unlink()
        shutil.copy2(CHECKER_LIB / "ArtaReader" / "Almanac" / "Logic.olean", logic)
        shipped = self._module("ReadsShipped", _book(
            "ReadsShipped", "import ArtaReader.Almanac.Logic\nimport MyBook.Chunks.ChunkA\n",
            _lemma("one", "n + 0 = n", "MyBook.Chunks.ChunkA.right_zero n")))
        chunk("Keeper.Permit", 'arta_plumbing "the box of the library" sources Donor.box')
        consent = ("--trust-chunks", "MyBook.Chunks,Keeper,Donor")

        def codes(code: int, path: Path, flags: tuple[str, ...]) -> set[str]:
            """The reasons of a check that must exit `code`."""
            return {reason for reason, _ in self._reasons(self._check(code, path, *flags))}

        for guard, accepted, refused, reasons in (
            ("consent", (self.chapter, consent), (self.chapter, ()), {"external-chunk"}),
            ("overlap", (moved("Keeper"), consent), (moved("Donor"), consent),
             {"frontend", "overlapping-chunk", "scope"}),
            ("sources", (boxed("Boxed", "arta_book"), consent),
             (boxed("BoxedAgain", "arta_book transcribing Donor"), consent), {"scope"}),
        ):
            with self.subTest(guard=guard):
                self.assertEqual(codes(0, *accepted), set())
                self.assertEqual(codes(1, *refused), reasons)

        def forced(code: int, first: Path, *args: str) -> str:
            """What a command that must exit `code` reports if Lean's search path begins with `first`."""
            res = _run_installed_bin_forced(self.ws_dir, [first, self.lib_dir], *args, *consent)
            self.assertEqual(res.returncode, code, res.stderr + res.stdout)
            return res.stdout

        with self.subTest(guard="provenance"):
            scope = ("dev", "scope", "--json", "ReadsShipped")
            self.assertEqual(_parse_json_lines(forced(0, linked, *scope)), [])
            self.assertEqual(
                {row["reason"] for row in _parse_json_lines(forced(1, copied, *scope))}, {"forgedChunk"})
            self.assertEqual(json.loads(forced(0, copied, "check", str(shipped), "--json"))["reasons"], [])

    def test_r3_f8_dev_scope_assume_with_plain_book_operand(self) -> None:
        """An assumed external chunk needs consent like an imported one, and `--assume`
        needs a book to judge."""
        self._module("MyBook.Plain", _book("MyBook.Plain", "", _lemma("one", "n = n", "rfl")))
        assume = ("--assume", "MyBook.Chunks.ChunkA")
        [row], _ = self._scope(1, *assume, "MyBook.Plain")
        message = str(row.pop("message"))
        self.assertEqual(
            row,
            {
                "module": "MyBook.Plain",
                "decl": None,
                "constant": None,
                "reason": "externalChunk",
                "externalChunk": "MyBook.Chunks.ChunkA",
            },
        )
        self.assertIn("imports or assumes external chunk `MyBook.Chunks.ChunkA`", message)
        rows, stderr = self._scope(0, "--trust-chunks", "MyBook.Chunks", *assume, "MyBook.Plain")
        self.assertEqual(rows, [])
        self.assertIn("MyBook.Plain:  external chunk trusted: MyBook.Chunks.ChunkA\n", stderr)
        res = _run_tool(self.ws_dir, "dev", "scope", "--json", *assume)
        self.assertEqual(res.returncode, 2, res.stderr + res.stdout)
        self.assertIn("scope needs at least one module operand", res.stderr)


class CheckedFileNameChunkTests(NamedFilesWorkspace):
    """The name of a checked file, with external chunks: a book whose path spells the name of a chunk it
    imports keeps every refusal and disclosure of the chunk. `scripts.test_checked_file_name` holds
    the controls that need no chunk."""

    libraries = (
        library("Parts", "Parts", "Book", "Target.Chunks", "Shared")
        + library("Books", "Book", "Chapter", "Sources", "Own")
        + library("Overlap", "Target/Chunks", "Part")
        + library("Rest", ".", "Target.Sub", "MyBook")
        + library("Dotted", "./DSBook", "DSChap")
    )

    @staticmethod
    def _chunk(name: str) -> str:
        return (
            f"import ArtaReader.Libraries\n\nnamespace {name}\n\narta_chunk external\n\n"
            f"theorem right_zero (n : Nat) : n + 0 = n := Nat.add_zero n\n\nend {name}\n"
        )

    @staticmethod
    def _cites(chunk: str) -> str:
        return _lemma("one", "n + 0 = n", f"{chunk}.right_zero n")

    def test_r1_f1_path_that_spells_an_imported_chunk(self) -> None:
        """The book `Chapter` imports the external chunk `Book.Chapter`,
        and its path spells that name. It is refused without consent and disclosed with it."""
        self.module("Parts", "Book.Chapter", self._chunk("Book.Chapter"))
        chapter = self.module(
            "Book", "Chapter", _book("Chapter", "import Book.Chapter\n", self._cites("Book.Chapter")))
        untrusted = "imports external chunk `Book.Chapter`, which is not trusted"
        for flags in ((), ("--prose-strict", "--junk=fail", "--not-a-book")):
            for entry_point, res in self.entry_points(
                "check", str(chapter), "--json", *flags
            ).items():
                with self.subTest(entry_point=entry_point, flags=flags):
                    self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
                    record = json.loads(res.stdout)
                    self.assertEqual(record["externalChunks"], ["Book.Chapter"], record)
                    self.assertEqual(record["scope"], "book (external chunks)", record)
                    self.assertFalse(set(DISCLOSURE_FIELDS) & set(record), record)
                    self.assertIn(untrusted, self.refusal(record, "external-chunk"))
        consent = ("--trust-chunks", "Book")
        with self.subTest(case="consented check"):
            record = self.record(0, chapter, *consent)
            self.assertEqual(record["externalChunks"], ["Book.Chapter"], record)
            self.assertEqual(record["externalChunkWarning"], PLAIN_WARNING, record)
        with self.subTest(case="explain"):
            res = _run_tool(self.ws_dir, "explain", str(chapter))
            self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
            self.assertIn(untrusted, res.stdout)
        with self.subTest(case="consented explain"):
            res = _run_tool(self.ws_dir, "explain", str(chapter), *consent)
            self.assertEqual(res.returncode, 0, res.stderr + res.stdout)
            self.assertIn(f"  not checked about external chunks: {PLAIN_WARNING}\n", res.stdout)
        with self.subTest(case="dev scope"):
            res = _run_tool(self.ws_dir, "dev", "scope", "--json", "Chapter")
            self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
            rows = _parse_json_lines(res.stdout)
            self.assertEqual(
                [(row["module"], row["reason"], row["externalChunk"]) for row in rows],
                [("Chapter", "externalChunk", "Book.Chapter")],
            )

    def test_r1_f1_path_that_spells_a_refused_chunk(self) -> None:
        """The refusals of an external chunk, for its overlap with
        the transcribed library and for its source registration, survive the book's path."""
        self.module(".", "Target.Sub", "theorem Target.Sub.r (n : Nat) : n = n := rfl\n")
        self.module(
            "Parts", "Target.Chunks.Part",
            "import ArtaReader.Libraries\nimport Target.Sub\n\nnamespace Target.Chunks.Part\n\n"
            "arta_chunk external\n\ntheorem copy (n : Nat) : n = n := Target.Sub.r n\n\n"
            "end Target.Chunks.Part\n",
        )
        part = self.write("Target/Chunks", "Part", _book(
            "Part", "import Target.Sub\nimport Target.Chunks.Part\n",
            _lemma("one", "n = n", "Target.Chunks.Part.copy n"),
            "arta_book transcribing Target.Sub"))
        with self.subTest(case="C"):
            record = self.record(1, part, "--trust-chunks", "Target")
            self.assertIn(
                "overlaps external chunk `Target.Chunks.Part`",
                self.refusal(record, "overlapping-chunk"),
            )
        self.module(
            "Parts", "Book.Sources",
            "import ArtaReader.ScopeRegistry\n\nnamespace Book.Sources\n\narta_chunk external\n\n"
            'arta_plumbing "external source" sources Fin.last\n\nend Book.Sources\n',
        )
        sources = self.write("Book", "Sources", _book(
            "Sources", "import Book.Sources\n",
            _lemma("one", "(Fin.last n).val < n + 1", "(Fin.last n).isLt"),
            "arta_book transcribing Init"))
        with self.subTest(case="D"):
            record = self.record(1, sources, "--trust-chunks", "Book")
            self.assertIn(
                "external chunk `Book.Sources`'s registration cannot admit it",
                self.refusal(record, "scope"),
            )

    def test_chunk_in_no_library(self) -> None:
        """A file that no library of the project contains is no module, so it cannot be a chunk. The
        refusal says what to do, and the same text passes in a library, which is all that was missing."""
        loose = self.write(".", "Loose.Chunk", self._chunk("Loose.Chunk"))
        for entry_point, res in self.entry_points("check", str(loose), "--json").items():
            with self.subTest(case="in no library", entry_point=entry_point):
                self.assertEqual(res.returncode, 1, res.stderr + res.stdout)
                message = self.refusal(json.loads(res.stdout), "frontend")
                self.assertIn("declare a library that contains the file", message)
                self.assertNotIn("reserved root", message)
        with self.subTest(case="in a library"):
            held = self.write("Parts", "Shared.Loose.Chunk", loose.read_text())
            self.assertEqual(self.record(0, held)["scope"], "external chunk, scope unchecked")

    def test_r1_f1_no_collision_accepted(self) -> None:
        """Control: two source directories and no collision, accepted with its disclosure."""
        self.module("Parts", "Shared.Chunk", self._chunk("Shared.Chunk"))
        plain = self.write(
            "Book", "Own.Plain",
            _book("Own.Plain", "import Shared.Chunk\n", self._cites("Shared.Chunk")))
        record = self.record(0, plain, "--trust-chunks", "Shared")
        self.assertEqual(record["externalChunks"], ["Shared.Chunk"], record)

    def test_r1_f1_chunk_that_becomes_a_book_over_itself(self) -> None:
        """A chunk becomes a book that imports a chapter built on the
        chunk. Consent does not lift the refusal, and no list of chunks is claimed. Also in a
        library whose source directory the lakefile spells otherwise than the disk does."""
        for src_dir, root in ((".", "MyBook"), ("DSBook", "DSChap")):
            chunk = self.module(src_dir, f"{root}.ChunkA", self._chunk(f"{root}.ChunkA"))
            self.module(src_dir, f"{root}.Chapter", _book(
                f"{root}.Chapter", f"import {root}.ChunkA\n", self._cites(f"{root}.ChunkA")))
            chunk.write_text(_book(
                f"{root}.Another", f"import {root}.Chapter\n", self._cites(f"{root}.ChunkA")))
            for flags in ((), ("--not-a-book",), ("--trust-chunks", root)):
                with self.subTest(src_dir=src_dir, flags=flags):
                    record = self.record(1, chunk, *flags)
                    message = self.refusal(record, "ambiguous-module")
                    self.assertIn(str(chunk), message)
                    self.assertIn(str(self.olean(f"{root}.ChunkA")), message)
                    self.assertIsNone(record["externalChunks"], record)


if __name__ == "__main__":
    unittest.main()

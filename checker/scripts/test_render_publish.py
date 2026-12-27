"""Create-only publication, concurrency, containment, root binding, and permission controls."""
from __future__ import annotations

from collections.abc import Callable
import contextlib
import errno
import io
import itertools
import os
from pathlib import Path, PurePosixPath
import stat
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

CHECKER_ROOT = Path(__file__).resolve().parents[1]
SCRIPTS_DIR = CHECKER_ROOT / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

from ArtaCore.processes import run
from render.markup import HtmlMarkup  # noqa: E402

FIRST_STARTER = CHECKER_ROOT / "starters" / "First.lean"
DOCUMENT_FIXTURE = SCRIPTS_DIR / "render_document_fixtures" / "trailing_space.json"
ARTA_RENDER = SCRIPTS_DIR / "arta_render.py"


def _is_case_insensitive_dir(directory: Path) -> bool:
    """Probe whether `directory` sits on a case-folding volume."""
    probe = directory / "ArtaCaseProbe.tmp"
    probe.write_bytes(b"probe")
    try:
        alt = directory / "artacaseprobe.tmp"
        try:
            return os.path.samefile(probe, alt)
        except FileNotFoundError:
            return False
    finally:
        probe.unlink(missing_ok=True)


def _current_umask() -> int:
    mask = os.umask(0o022)
    os.umask(mask)
    return mask


def _sample_html(title: str = "Page", body: str = "<p>ok</p>") -> str:
    return HtmlMarkup().document(title, body, standalone=True)


def _sample_latex(body: str = "ok") -> str:
    return (
        "% Written by scripts/arta_render.py --latex; typeset with lualatex.\n"
        "\\documentclass[11pt,fleqn]{article}\n"
        "\\begin{document}\n"
        f"{body}\n"
        "\\end{document}\n"
    )


def _sample_pdf() -> bytes:
    return b"%PDF-1.7\n1 0 obj\n<< /ArtaLongSentenceDividesPage () >>\nendobj\n%%EOF\n"


class RenderPublishUnit(unittest.TestCase):
    """Direct controls on shared create-only publication and removal of replacement machinery."""

    def test_shared_publisher_adopted_and_replacement_code_deleted(self) -> None:
        """Render delegates to the shared create-only publisher with no marker, exchange, rollback, or replace code."""
        import publish as shared_publish
        from render import publish as render_publish

        self.assertIs(render_publish.OutputPathError, shared_publish.PublishError)

        deleted_symbols = (
            "HTML_GENERATOR_MARKER",
            "LATEX_MARKER",
            "PDF_MARKER",
            "has_renderer_marker",
            "has_renderer_marker_fd",
            "_atomic_swap_at",
            "atomic_publish_bytes",
            "atomic_publish_text",
            "atomic_publish_directory",
            "preflight_output_file",
            "check_output_disjoint",
            "check_fresh_or_empty_dir",
            "_rmtree_at",
        )
        for name in deleted_symbols:
            self.assertFalse(
                hasattr(render_publish, name),
                f"render.publish must delete obsolete marker/replacement symbol {name}",
            )

        render_publish_src = (SCRIPTS_DIR / "render" / "publish.py").read_text(encoding="utf-8")
        for forbidden in ("os.replace", "os.link", "os.unlink", "os.rmdir", "renameatx_np", "renameat2"):
            self.assertNotIn(
                forbidden,
                render_publish_src,
                f"render/publish.py must not retain {forbidden}",
            )

        # Standalone stdlib-only check under `python3 -IB`.
        res = run(
            [
                sys.executable,
                "-IB",
                "-c",
                (
                    f"import sys; sys.path.insert(0, {str(SCRIPTS_DIR)!r}); "
                    "import publish; "
                    "assert hasattr(publish, 'publish_new_file') and hasattr(publish, 'publish_new_tree')"
                ),
            ],
            cwd=CHECKER_ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(res.returncode, 0, res.stderr + res.stdout)

    def test_create_only_single_file_refuses_existing_and_concurrent_interleavings(self) -> None:
        """Single-file creation refuses any existing target, parent symlink switch, or concurrent arrival."""
        import publish as shared_publish

        original = FIRST_STARTER.read_bytes()
        expected_file_mode = 0o666 & ~_current_umask()

        with tempfile.TemporaryDirectory(prefix="arta-pub-file-") as tmp:
            root = Path(tmp)
            case_insensitive = _is_case_insensitive_dir(root)
            src = root / "Main.lean"
            src.write_bytes(original)

            # 1. Fresh single file creates with umask-masked 0666 (not 0600).
            out_html = root / "Page.html"
            html_v1 = _sample_html("V1").encode("utf-8")
            result = shared_publish.publish_new_file(out_html, html_v1, protected_sources=[src])
            self.assertEqual(result.out_path, out_html)
            self.assertEqual(out_html.read_bytes(), html_v1)
            self.assertEqual(stat.S_IMODE(out_html.stat().st_mode), expected_file_mode)

            # 2. Existing files are always refused (even previously rendered HTML, LaTeX, or PDF).
            out_tex = root / "Proof.tex"
            out_tex.write_text(_sample_latex("v1"), encoding="utf-8")
            out_pdf = root / "Proof.pdf"
            out_pdf.write_bytes(_sample_pdf())
            unmarked = root / "Notes.html"
            unmarked.write_text("<html>notes</html>", encoding="utf-8")
            empty_file = root / "Empty.html"
            empty_file.write_bytes(b"")
            existing_dir = root / "ExistingDir"
            existing_dir.mkdir()
            sym_leaf = root / "Sym.html"
            os.symlink(out_html, sym_leaf)
            loop_a = root / "loop_a"
            loop_b = root / "loop_b"
            os.symlink(loop_b, loop_a)
            os.symlink(loop_a, loop_b)

            for bad_target in (
                src,
                out_html,
                out_tex,
                out_pdf,
                unmarked,
                empty_file,
                existing_dir,
                sym_leaf,
                loop_a,
                src / "child.html",
                root / "missing_parent" / "out.html",
            ):
                with self.subTest(bad_target=bad_target):
                    with self.assertRaises(shared_publish.PublishError):
                        shared_publish.publish_new_file(
                            bad_target,
                            _sample_html("New").encode("utf-8"),
                            protected_sources=[src],
                        )

            self.assertEqual(src.read_bytes(), original)
            self.assertEqual(out_html.read_bytes(), html_v1)
            self.assertEqual(unmarked.read_text(encoding="utf-8"), "<html>notes</html>")
            self.assertFalse((root / "missing_parent").exists())

            # Volume-probed case-folding check.
            lower = root / "main.lean"
            if case_insensitive:
                with self.assertRaises(shared_publish.PublishError):
                    shared_publish.publish_new_file(
                        lower, _sample_html("Alias").encode("utf-8"), protected_sources=[src]
                    )
                self.assertEqual(src.read_bytes(), original)
            else:
                shared_publish.publish_new_file(
                    lower, _sample_html("Distinct").encode("utf-8"), protected_sources=[src]
                )
                self.assertEqual(src.read_bytes(), original)

            # 3. Parent symlink flip before create refuses and never touches src_dir/Main.lean.
            src_dir = root / "src_dir"
            pages_dir = root / "pages_dir"
            src_dir.mkdir()
            pages_dir.mkdir()
            guarded_src = src_dir / "Main.lean"
            guarded_src.write_bytes(original)
            current = root / "current"
            os.symlink(pages_dir, current)
            target = current / "Main.lean"

            real_open = os.open
            flipped = False

            def flip_on_create(path: object, flags: int, *args: object, **kwargs: object) -> int:
                nonlocal flipped
                if (
                    not flipped
                    and kwargs.get("dir_fd") is not None
                    and (flags & os.O_CREAT)
                    and (flags & os.O_EXCL)
                ):
                    flipped = True
                    next_link = root / "current.next"
                    os.symlink(src_dir, next_link)
                    os.replace(next_link, current)
                return real_open(path, flags, *args, **kwargs)  # type: ignore[arg-type]

            with patch("os.open", side_effect=flip_on_create):
                with self.assertRaises(shared_publish.PublishError):
                    shared_publish.publish_new_file(
                        target, _sample_html("Flip").encode("utf-8"), protected_sources=[guarded_src]
                    )
            self.assertTrue(flipped)
            self.assertEqual(guarded_src.read_bytes(), original)

            # 4. Concurrent creation of an absent destination (regular file or symlink) fails exclusively.
            for kind in ("regular", "symlink"):
                with self.subTest(concurrent_create=kind):
                    dest = root / f"race_{kind}.html"
                    real_open_race = os.open
                    injected = False

                    def inject_before_excl(path: object, flags: int, *args: object, **kwargs: object) -> int:
                        nonlocal injected
                        if (
                            not injected
                            and kwargs.get("dir_fd") is not None
                            and (flags & os.O_CREAT)
                            and (flags & os.O_EXCL)
                        ):
                            injected = True
                            if kind == "regular":
                                dest.write_bytes(b"concurrent user notes")
                            else:
                                os.symlink(src, dest)
                        return real_open_race(path, flags, *args, **kwargs)  # type: ignore[arg-type]

                    with patch("os.open", side_effect=inject_before_excl):
                        with self.assertRaises(shared_publish.PublishError):
                            shared_publish.publish_new_file(
                                dest, _sample_html("Race").encode("utf-8"), protected_sources=[src]
                            )
                    self.assertTrue(injected)
                    if kind == "regular":
                        self.assertEqual(dest.read_bytes(), b"concurrent user notes")
                    else:
                        self.assertTrue(dest.is_symlink())
                        self.assertEqual(Path(os.readlink(dest)), src)



_TREE = {Path("index.html"): b"front page", Path("One.html"): b"one", Path("part/Two.html"): b"two"}


def _tree_of(folder: Path) -> dict[Path, bytes]:
    return {path.relative_to(folder): path.read_bytes() for path in folder.rglob("*") if path.is_file()}


class _FailingDisk:
    """The module `os` as the publisher sees it, whose call number `turn` to the disk fails."""

    CALLS = ("mkdir", "open", "write", "fsync", "fchmod", "fstat", "stat", "listdir", "dup")

    def __init__(self, turn: int) -> None:
        self.turn = turn
        self.calls = 0

    def __getattr__(self, name: str) -> object:
        real = getattr(os, name)
        if name not in self.CALLS:
            return real

        def call(*args: object, **kwargs: object) -> object:
            self.calls += 1
            if self.calls == self.turn:
                raise OSError(errno.ENOSPC, "No space left on device")
            return real(*args, **kwargs)
        return call


class TreePublication(unittest.TestCase):
    """A new folder is whole or absent, and nothing that holds a file is replaced."""

    def publish(self, out: Path) -> str | None:
        """Publish `_TREE` as `out`; the error's words if it is refused."""
        import publish as shared_publish

        try:
            shared_publish.publish_new_tree(
                out, tuple(shared_publish.FilePayload(rel_path, data) for rel_path, data in _TREE.items()))
        except shared_publish.PublishError as error:
            return str(error)
        self.assertEqual(_tree_of(out), _TREE)
        return None

    def test_a_folder_is_published_whole(self) -> None:
        with tempfile.TemporaryDirectory(prefix="arta-pub-tree-") as tmp:
            out = Path(tmp) / "Book-html"
            self.assertIsNone(self.publish(out))
            self.assertEqual(stat.S_IMODE(out.stat().st_mode), 0o777 & ~_current_umask())
            self.assertEqual(stat.S_IMODE((out / "index.html").stat().st_mode), 0o666 & ~_current_umask())
            self.assertEqual([path.name for path in Path(tmp).iterdir()], [out.name], "nothing else is left")

    def test_a_failure_at_any_step_leaves_no_half_of_a_folder(self) -> None:
        """Each call to the disk fails in its turn. The folder is then absent or whole, and the error says what failed
        and where something was left."""
        import publish as shared_publish

        with tempfile.TemporaryDirectory(prefix="arta-pub-fault-") as tmp:
            for turn in itertools.count(1):
                out = Path(tmp) / str(turn) / "Book-html"
                out.parent.mkdir()
                disk = _FailingDisk(turn)
                with self.subTest(turn=turn):
                    with patch.object(shared_publish, "os", disk):
                        error = self.publish(out)
                    if disk.calls >= turn:
                        self.assertIn("No space left on device", str(error))
                        self.assertIn(_tree_of(out) if out.exists() else None, (None, _TREE), "half a folder")
                        self.assertEqual([left for left in out.parent.iterdir() if str(left) not in str(error)], [])
                if disk.calls < turn:
                    self.assertGreater(turn, 40, "the faults reached the publisher")
                    self.assertIsNone(error)
                    break

    def test_what_appears_at_the_destination_stays(self) -> None:
        """Something takes the name just before the folder would get it. With the rename that fails if the name exists,
        whatever it is stays. Where the system or the disk has no such rename, everything stays but an empty folder."""
        import publish as shared_publish

        def file(out: Path) -> None:
            out.write_bytes(b"notes")

        def folder(out: Path) -> None:
            out.mkdir()
            (out / "notes.txt").write_bytes(b"notes")

        def link(out: Path) -> None:
            (out.parent / "elsewhere").mkdir()
            out.symlink_to("elsewhere", target_is_directory=True)

        def dangling_link(out: Path) -> None:
            out.symlink_to("nowhere")

        def empty_folder(out: Path) -> None:
            out.mkdir()

        def unsupported(code: int) -> Callable[[int, str, str], None]:
            def rename(parent_fd: int, src: str, dst: str) -> None:
                raise OSError(code, os.strerror(code))
            return rename

        ways: dict[str, Callable[[int, str, str], None] | None] = {
            "this system has no exclusive rename": None,
            "this disk has none (ENOTSUP)": unsupported(errno.ENOTSUP),
            "this disk has none (EINVAL)": unsupported(errno.EINVAL),
        }
        exclusive = shared_publish._get_exclusive_rename()
        if exclusive is not None:
            ways["exclusive"] = exclusive

        for (way, rename), appears in itertools.product(
                ways.items(), (file, folder, link, dangling_link, empty_folder)):
            with self.subTest(way=way, appears=appears.__name__), \
                    tempfile.TemporaryDirectory(prefix="arta-pub-race-") as tmp:
                out = Path(tmp) / "Book-html"
                before: list[object] = []

                def seen() -> list[object]:
                    return [out.lstat().st_ino, _tree_of(out) if out.is_dir() else None]

                def folder_gets_its_mode(descriptor: int, mode: int) -> None:
                    """The publisher's last step before the rename: the folder is whole, and the name is still free."""
                    os.chmod(descriptor, mode)
                    if not before and any(_tree_of(path) == _TREE for path in Path(tmp).iterdir()):
                        self.assertFalse(os.path.lexists(out), "the name was taken before the folder was whole")
                        appears(out)
                        before.extend(seen())

                with patch.object(shared_publish, "_get_exclusive_rename", lambda: rename), \
                        patch("os.fchmod", folder_gets_its_mode):
                    error = self.publish(out)
                self.assertTrue(before, "nothing took the name")
                if appears is empty_folder and way != "exclusive":
                    self.assertIsNone(error)
                    continue
                self.assertEqual(seen(), before)
                left = [path for path in Path(tmp).iterdir() if path.name.startswith(".arta-publish-")]
                self.assertEqual([_tree_of(path) for path in left], [_TREE], "the tree was lost")
                self.assertIn(str(left[0]), str(error))


class RenderOutputIdentityCLI(unittest.TestCase):
    """CLI controls for create-only -o OUT, stdout refresh, symlink refusal, and containment."""

    def _run_render(
        self,
        *args: str | Path,
        input_text: str | None = None,
    ) -> subprocess.CompletedProcess[str]:
        cmd = [sys.executable, str(ARTA_RENDER), *(str(a) for a in args)]
        return run(
            cmd,
            cwd=CHECKER_ROOT,
            input=input_text,
            capture_output=True,
            text=True,
            check=False,
        )




    def test_single_file_create_only_aliases_and_stdout_refresh(self) -> None:
        """`-o OUT` refuses any existing path, the document itself included; stdout refreshes in place."""
        original = DOCUMENT_FIXTURE.read_bytes()
        with tempfile.TemporaryDirectory(prefix="arta-create-only-") as tmp:
            root = Path(tmp)
            case_insensitive = _is_case_insensitive_dir(root)
            src = root / "Main.json"
            src.write_bytes(original)

            other = root / "other"
            os.symlink(root, other)

            # 1. Direct identical path: Main.lean -> Main.lean
            res = self._run_render("--document", src, "--latex", "-o", src)
            self.assertEqual(src.read_bytes(), original)
            self.assertEqual(res.returncode, 2, res.stderr + res.stdout)

            # 2. Exact name via directory symlink: other/Main.lean
            res = self._run_render("--document", src, "--latex", "-o", other / "Main.json")
            self.assertEqual(src.read_bytes(), original)
            self.assertEqual(res.returncode, 2, res.stderr + res.stdout)

            # 3. Hard link to input
            hardlink = root / "hardlink.json"
            os.link(src, hardlink)
            res = self._run_render("--document", src, "--latex", "-o", hardlink)
            self.assertEqual(src.read_bytes(), original)
            self.assertEqual(res.returncode, 2, res.stderr + res.stdout)

            # 4. Symlink pointing directly to input
            direct_sym = root / "link_to_main.tex"
            os.symlink(src, direct_sym)
            res = self._run_render("--document", src, "--latex", "-o", direct_sym)
            self.assertEqual(src.read_bytes(), original)
            self.assertEqual(res.returncode, 2, res.stderr + res.stdout)

            # 5. Traversal through a non-existent sibling directory back to input
            dotdot_exact = root / "nonexistent" / ".." / "Main.json"
            res = self._run_render("--document", src, "--latex", "-o", dotdot_exact)
            self.assertEqual(src.read_bytes(), original)
            self.assertFalse((root / "nonexistent").exists())
            self.assertEqual(res.returncode, 2, res.stderr + res.stdout)

            # 6. Unconditional ENOTDIR (regular file Main.lean as directory)
            res = self._run_render("--document", src, "--latex", "-o", src / "out.tex")
            self.assertEqual(src.read_bytes(), original)
            self.assertEqual(res.returncode, 2, res.stderr + res.stdout)

            # 7. Volume-probed case-folding controls
            lower = root / "main.json"
            if case_insensitive:
                for bad_out in (
                    lower,
                    other / "mAIN.json",
                    root / "nonexistent_ci" / ".." / "main.json",
                    lower / "out.tex",
                ):
                    with self.subTest(ci_bad_out=bad_out):
                        res = self._run_render("--document", src, "--latex", "-o", bad_out)
                        self.assertEqual(src.read_bytes(), original)
                        self.assertEqual(res.returncode, 2, res.stderr + res.stdout)
                self.assertFalse((root / "nonexistent_ci").exists())
            else:
                res_cs = self._run_render("--document", src, "--latex", "-o", lower)
                self.assertEqual(res_cs.returncode, 0, res_cs.stderr + res_cs.stdout)
                self.assertEqual(src.read_bytes(), original)
                self.assertIn(r"\documentclass", lower.read_text(encoding="utf-8"))

            # 8. Existing unmarked sibling file is refused.
            unmarked_tex = root / "UserNotes.tex"
            unmarked_tex.write_text("stale content", encoding="utf-8")
            res = self._run_render("--document", src, "--latex", "-o", unmarked_tex)
            self.assertEqual(res.returncode, 2, res.stderr + res.stdout)
            self.assertEqual(unmarked_tex.read_text(encoding="utf-8"), "stale content")

            # 9. Fresh distinct sibling succeeds (non-0600 mode); repeating `-o` on it is refused.
            distinct = root / "Main.tex"
            res = self._run_render("--document", src, "--latex", "-o", distinct)
            self.assertEqual(res.returncode, 0, res.stderr + res.stdout)
            self.assertEqual(src.read_bytes(), original)
            first_tex = distinct.read_bytes()
            self.assertIn(b"\\documentclass", first_tex)
            self.assertEqual(stat.S_IMODE(distinct.stat().st_mode), 0o666 & ~_current_umask())

            os.chmod(distinct, 0o640)
            res2 = self._run_render("--document", src, "--latex", "-o", distinct)
            self.assertEqual(res2.returncode, 2, res2.stderr + res2.stdout)
            self.assertEqual(distinct.read_bytes(), first_tex)
            self.assertEqual(stat.S_IMODE(distinct.stat().st_mode), 0o640)

            # 10. Standard output (omitting `-o`) stays the way to refresh in place.
            res_stdout = self._run_render("--document", src, "--latex")
            self.assertEqual(res_stdout.returncode, 0, res_stdout.stderr)
            self.assertIn(r"\documentclass", res_stdout.stdout)



if __name__ == "__main__":
    unittest.main()

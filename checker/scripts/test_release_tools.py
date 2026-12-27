"""Controls for the distribution checks, independent of a Lean build."""
from __future__ import annotations

from collections.abc import Callable
import contextlib
import hashlib
import io
import json
import lzma
import os
from pathlib import Path
import re
import shutil
from subprocess import CompletedProcess
import sys
import tarfile
import tempfile
import unittest
from unittest.mock import patch

from ArtaCore import processes
from ArtaCore.Examples.release_bundles import EXAMPLES
from ArtaCore.Input.check_corpus import git_environment, manifest_entries, module_path
from ArtaCore.processes import output, run
from scripts import check_licenses, compare_bundles, corpus_manifest, installed, public_scan
from render import mathml  # `scripts.installed` puts this directory on the path.


class ReleaseTools(unittest.TestCase):
    def test_manifest_from_installed_graph(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            root = Path(work).resolve()
            library = root / ".lake/build/lib/lean"
            library.mkdir(parents=True)
            (root / "lake-manifest.json").write_text('{"packagesDir": ".lake/packages", "packages": []}')
            (root / "Chapter.lean").write_bytes(b"import ArtaReader\n")
            for name in ("Chapter", "ArtaReader"):
                (library / f"{name}.olean").touch()
            (library / "Chapter.trace").write_text(json.dumps({"inputs": [[str(root / "Chapter.lean"), ""]]}))
            setup = root / ".lake/build/ir/Chapter.setup.json"
            setup.parent.mkdir()
            setup.write_text(json.dumps({"name": "Chapter", "importArts": {
                "ArtaReader": [[str(library / "ArtaReader.olean")]]}}))
            source = hashlib.sha256(b"import ArtaReader\n").hexdigest()
            imports = hashlib.sha256(b"ArtaReader release\n").hexdigest()
            expected = f"# Modules\nChapter\t{source}\t{imports}\n"
            template = expected.replace(source, "0" * 64).replace(imports, "1" * 64)
            self.assertEqual(corpus_manifest.manifest(root, root / "host", template), expected)
            setup.write_text(setup.read_text().replace("lib/lean", "lib/other"))
            with self.assertRaisesRegex(ValueError, "origin"):
                corpus_manifest.manifest(root, root / "host", template)

    def test_scan_path_content_and_archive(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            root = Path(work) / "tree"
            root.mkdir()
            label = "planted-marker"
            policy = root.parent / "scan.regex"
            data = b"\xef\xbb\xbf# header\r\nplanted-\n  # continuation\n \t\n[a-z]+\n"
            policy.write_bytes(data)
            rules, digest = public_scan.load_policy(root, policy)
            self.assertEqual(digest, hashlib.sha256(data).hexdigest())
            (root / label).write_text("first\n" + label.upper())
            with tarfile.open(root / "copy.tar.gz", "w:gz") as archive:
                member = tarfile.TarInfo("chapter")
                member.size = len(label)
                archive.addfile(member, io.BytesIO(label.encode()))
            with self.assertRaisesRegex(ValueError, "3 internal references") as error:
                public_scan.check(root, [label, "copy.tar.gz"], rules)
            self.assertIn("copy.tar.gz:chapter:1", str(error.exception))
            self.assertIn(f"{label}:2", str(error.exception))

    def test_scan_reads_past_what_it_cannot_read_and_counts(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            root = Path(work) / "repo"
            root.mkdir()
            policy = root.parent / "scan.regex"
            policy.write_text("planted-stamp\n", encoding="utf-8")
            record = b'{"clean": true}\n{"made": "planted-stamp"}\n'
            with tarfile.open(root / "copy.tar.gz", "w:gz") as archive:
                archive.addfile(tarfile.TarInfo("inside.txt"), io.BytesIO())
            files = {"a-cut.ndjson.xz": lzma.compress(record)[:-20], "b-record.ndjson.xz": lzma.compress(record),
                     "c-cut.tar.gz": (root / "copy.tar.gz").read_bytes()[:20], "d-image.bin": b"\xff\xfe",
                     "e-page.md": b"planted-stamp\n", "copy.tar.gz": (root / "copy.tar.gz").read_bytes()}
            self._init_tracked_tree(root, files)
            stdout = io.StringIO()
            with self.assertRaises(ValueError) as error, contextlib.redirect_stdout(stdout):
                public_scan.check_release_tree(root, policy)
            self.assertRegex(stdout.getvalue(), r"\AScanned 6 tracked files \(whole release\) and 1 files in archives ")
            said = str(error.exception).splitlines()
            self.assertEqual(said[0], "5 internal references:")
            for line, start in zip(said[1:], ("a-cut.ndjson.xz: cannot be read", "b-record.ndjson.xz:2: 'planted-stamp'",
                                               "c-cut.tar.gz: cannot be read", "d-image.bin: non-UTF-8 content",
                                               "e-page.md:1: 'planted-stamp'"), strict=True):
                self.assertTrue(line.startswith(start), line)

            for name in ("a-cut.ndjson.xz", "c-cut.tar.gz", "d-image.bin", "e-page.md"):
                (root / name).unlink()
                run(["git", "update-index", "--remove", "--", name], cwd=root, env=git_environment(), check=True)
            (root / "b-record.ndjson.xz").write_bytes(lzma.compress(b"{}\n"))
            stdout = io.StringIO()
            with contextlib.redirect_stdout(stdout):
                public_scan.check_release_tree(root, policy)
            self.assertRegex(stdout.getvalue(), r"\AScanned 2 tracked files \(whole release\) and 1 files in archives ")

    def test_scan_exempts_exact_content_lines(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            root = Path(work) / "tree"
            root.mkdir()
            name = b"Open" b"AI"
            notice = b"No endorsement by " + name + b" is implied."
            policy = root.parent / "scan.regex"
            data = name + b"\r\n# exact-line: " + notice + b" \t\r\n"
            policy.write_bytes(data)
            rules, digest = public_scan.load_policy(root, policy)
            self.assertEqual(digest, hashlib.sha256(data).hexdigest())

            (root / "notice.txt").write_bytes(notice + b" \t\r\n")
            with tarfile.open(root / "copy.tar.gz", "w:gz") as archive:
                member = tarfile.TarInfo("chapter")
                member.size = len(notice)
                archive.addfile(member, io.BytesIO(notice))
            with self.subTest("listed lines are exempt in files and archive members"):
                public_scan.check(root, ["notice.txt", "copy.tar.gz"], rules)

            (root / "notice.txt").write_bytes(notice + b"\v\n\nOther mention of " + name + b"\n")
            with self.subTest("other mentions in the same file still count"):
                with self.assertRaisesRegex(ValueError, r"^1 internal references:\nnotice\.txt:4:"):
                    public_scan.check(root, ["notice.txt"], rules)

            for near_miss in (b" " + notice, notice + b"!", notice.lower(),
                              b"prefix\xe2\x80\xa8" + notice, b"\xef\xbb\xbf" + notice):
                with self.subTest(near_miss=near_miss):
                    (root / "notice.txt").write_bytes(notice + b"\n" + near_miss + b"\n")
                    with self.assertRaisesRegex(ValueError, r"^1 internal references:\nnotice\.txt:[23]:"):
                        public_scan.check(root, ["notice.txt"], rules)

            filename = notice.decode()
            (root / filename).write_bytes(notice)
            with self.assertRaisesRegex(ValueError, r"^1 internal references:\n.*: path contains"):
                public_scan.check(root, [filename], rules)

            with tarfile.open(root / "copy.tar.gz", "w:gz") as archive:
                for member_name, body in (
                    ("near-miss", notice + b"\n" + notice + b"!\n"),
                    ("other-mention", notice + b"\nOther mention of " + name + b"\n"),
                    (filename, notice),
                ):
                    member = tarfile.TarInfo(member_name)
                    member.size = len(body)
                    archive.addfile(member, io.BytesIO(body))
            with self.assertRaisesRegex(ValueError, r"^3 internal references:") as error:
                public_scan.check(root, ["copy.tar.gz"], rules)
            self.assertIn("copy.tar.gz:near-miss:2:", str(error.exception))
            self.assertIn("copy.tar.gz:other-mention:2:", str(error.exception))
            self.assertIn(f"copy.tar.gz:{filename}: path contains", str(error.exception))

    def test_scan_refuses_malformed_exemptions(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            root = Path(work) / "tree"
            root.mkdir()
            policy = root.parent / "scan.regex"
            for data, reason in (
                (b"planted-marker\n# exact-line:\n", "empty exact-line exemption"),
                (b"planted-marker\n# exact-line: \t \r\n", "empty exact-line exemption"),
                (b"planted-marker\n# exact-line: \xef\xbb\xbfplanted-marker\n", "byte-order mark"),
                (b"\xef\xbb\xbfplanted-marker\n# exact-line: planted-marker\n", "byte-order mark"),
                (b"\xef\xbb\xbf# exact-line: planted-marker\nplanted-marker\n", "byte-order mark"),
                (b"planted-marker\n# exact-line:planted-marker\n", "expected a space"),
                (b"planted-marker\n# exact-line: planted-marker\xe2\x80\xa8(?!)\n", "line break"),
                (b"planted-marker\n# exact-line: planted-marker\xe2\x80\xa8\n", "line break"),
            ):
                with self.subTest(data=data):
                    policy.write_bytes(data)
                    with self.assertRaisesRegex(ValueError, reason):
                        public_scan.load_policy(root, policy)

    def test_scan_includes_its_own_source(self) -> None:
        scanner = Path(public_scan.__file__).resolve()
        with tempfile.TemporaryDirectory() as work:
            policy = Path(work) / "scan.regex"
            policy.write_text("incomplete release tree", encoding="utf-8")
            release = scanner.parents[2]
            rules, _ = public_scan.load_policy(release, policy)
            with self.assertRaisesRegex(ValueError, r"checker/scripts/public_scan\.py:\d+:"):
                public_scan.check(release, [scanner.relative_to(release).as_posix()], rules)

    def test_scan_and_bundle_commands_require_a_policy(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            policy = Path(work) / "scan.regex"
            policy.write_bytes(b"# comment only\n")
            empty_exemptions = Path(work) / "empty-exemptions.regex"
            empty_exemptions.write_bytes(b"planted-marker\n# exact-line:\n")
            cases = ((None, "no policy"), (Path(work) / "missing.regex", "no policy"),
                     (Path(work), "expected a regular file"), (policy, "invalid policy"),
                     (empty_exemptions, "empty exact-line exemption"))
            for command in (["scripts.public_scan", "--arta-lean"], ["scripts.compare_bundles"]):
                for path, message in cases:
                    with self.subTest(command=command, path=path):
                        args = [] if path is None else ["--policy", str(path)]
                        # Both tools must refuse the policy before invoking Git or Lean.
                        result = run([sys.executable, "-m", *command, *args],
                                     cwd=Path(__file__).resolve().parents[1],
                                     env={**git_environment(), "PATH": work},
                                     capture_output=True, text=True)
                        self.assertEqual(result.returncode, 1)
                        self.assertIn(message, result.stderr)
                        self.assertEqual(result.stdout, "")

    def test_scan_rejects_unreadable_policy(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            policy = Path(work) / "scan.regex"
            policy.write_bytes(b"planted-marker")
            # A privileged test runner can still read files with mode 000.
            for operation in ("stat", "read_bytes"):
                with self.subTest(operation=operation), patch.object(Path, operation, side_effect=PermissionError):
                    with self.assertRaisesRegex(ValueError, "no policy: cannot read"):
                        public_scan.load_policy(Path(work) / "tree", policy)

    def test_scan_rejects_unusable_policy(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            root = Path(work) / "tree"
            root.mkdir()
            policy = root.parent / "scan.regex"
            for data in (b"", b"\n", b" \t\r\n", b"[", b"\xff", b"\xef\xbb\xbf", b"\xef\xbb\xbf\n",
                         b"# comment\n", b"  # one\n\n\t# two\n", b"(?# comment)", b"(?x)# comment",
                         b"(?x)planted-marker", b"(?i)", b"|", b"planted-marker|", b"a*"):
                policy.write_bytes(data)
                with self.subTest(data=data), self.assertRaisesRegex(ValueError, "invalid policy"):
                    public_scan.load_policy(root, policy)
            for data, reason in (
                (b"# heading\n\xef\xbb\xbfplant one|plant two\n", "byte-order mark"),
                (b"\xef\xbb\xbf\xef\xbb\xbfplant one", "byte-order mark"),
                (b"(?x:plant one)|plant two", "verbose mode"),
                (b"(?ix-m:plant one)|plant two", "verbose mode"),
                (b"[()](?x:plant one)|plant two", "verbose mode"),
            ):
                policy.write_bytes(data)
                with self.subTest(data=data), self.assertRaisesRegex(ValueError, reason):
                    public_scan.load_policy(root, policy)
            inside = root / policy.name
            with self.assertRaisesRegex(ValueError, "no policy"):
                public_scan.load_policy(root, inside)
            inside.write_text("planted-marker", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "outside the release tree"):
                public_scan.load_policy(root, inside)
            alias = root.parent / "alias.regex"
            alias.symlink_to(inside)
            with self.assertRaisesRegex(ValueError, "outside the release tree"):
                public_scan.load_policy(root, alias)

    def test_scan_allows_literal_verbose_group_spelling(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            root = Path(work) / "tree"
            root.mkdir()
            policy = root.parent / "scan.regex"
            for data, match in (
                (b"[(?x:]planted-marker", "xplanted-marker"),
                (b"[](?x:]planted-marker", "]planted-marker"),
                (b"(?#(?x:)planted-marker", "planted-marker"),
            ):
                with self.subTest(data=data):
                    policy.write_bytes(data)
                    rules, _ = public_scan.load_policy(root, policy)
                    self.assertIsNotNone(rules.forbidden.fullmatch(match))

    def test_bundle_comparison(self) -> None:
        old, new = "1" * 40, "2" * 40
        name = "norm_basic/checker-record.json"
        def record(commit: str, elapsed: str) -> bytes:
            return f'{{"recordCommit": "{commit}", "elapsedMs": {elapsed}, "parsed": true}}'.encode()
        expected = record(old, "10")
        fresh = record(new, "12")
        compare_bundles.compare_file(name, expected, fresh, old, new)
        for changed in (fresh.replace(b"true", b"false"), record(old, "12"), record(new, "-1"),
                        record(new, '12, "elapsedMs": 12')):
            with self.subTest(changed=changed), self.assertRaises(ValueError):
                compare_bundles.compare_file(name, expected, changed, old, new)
        with self.assertRaises(ValueError):
            compare_bundles.compare_file("norm_basic/original.lean", old.encode(), new.encode(), old, new)

    def test_missing_license_assignment(self) -> None:
        release = Path(__file__).resolve().parents[2]
        with self.assertRaisesRegex(ValueError, "zero_smul|bessel_6_26"):
            check_licenses.check_assignments(release, "")
        report = check_licenses.spdx_report(release)
        check_licenses.check_assignments(release, report)
        for name in ("Temml-Local.css", "temml.mjs"):
            path = f"checker/scripts/render/mathml/vendor/temml/{name}"
            without = [block for block in report.split("\n\n") if not block.startswith(f"FileName: ./{path}\n")]
            with self.subTest(name), self.assertRaisesRegex(ValueError, re.escape(path)):
                check_licenses.check_assignments(release, "\n\n".join(without))

    @staticmethod
    def _init_tracked_tree(root: Path, files: dict[str, bytes]) -> None:
        git_env = {**git_environment(), "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1"}
        run(["git", "init", "-q"], cwd=root, env=git_env, check=True)
        for relative, body in files.items():
            target = root / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(body)
        run(["git", "add", "--", *sorted(files)], cwd=root, env=git_env, check=True)

    def test_scan_arta_lean_split_and_new_inputs(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            root = Path(work) / "repo"
            root.mkdir()
            attribution = b"No endorsement by planted-vendor is implied.\n"
            manifest_line = b'  "tool": "planted-vendor"\n'
            index_line = b"Read ROOT_INDEX.md for the skill list.\n"
            files: dict[str, bytes] = {
                "checker/a.lean": attribution,
                "examples/a.txt": b"example text\n",
                "semantics/a.md": b"semantics text\n",
                "metatheory/a.lean": b"metatheory text\n",
                "plugins/arta/skills/arta-lean/SKILL.md": b"# Clean skill\n",
                "plugins/arta/.planted-vendor-dir/manifest.json": b"{\n" + manifest_line + b"}\n",
                ".planted-vendor-dir/catalog.json": b"{\n" + manifest_line + b"}\n",
                "ROOT_INDEX.md": index_line,
                "engine/scripts/doc_examples.py": b'"""Clean shared helper."""\n',
                "engine/scripts/public_status.py": b"# covered by engine publication scan: planted-vendor\n",
                "engine/records/compressed.ndjson.xz": b"\xfd7zXZ\x00\xff\xfe",
            }
            self._init_tracked_tree(root, files)
            policy = root.parent / "scan.regex"
            policy_bytes = (
                b"planted-vendor|ROOT_INDEX\\.md|planted-stamp|fleet-gate\n"
                b"# exact-line: No endorsement by planted-vendor is implied.\n"
                b"# scan-path: .planted-vendor-dir\n"
                b"# scan-path: ROOT_INDEX.md\n"
                b"# scan-path: engine/scripts/doc_examples.py\n"
                b"# allow-path: .planted-vendor-dir/catalog.json\n"
                b"# allow-path: plugins/arta/.planted-vendor-dir/manifest.json\n"
                b"# allow-path: ROOT_INDEX.md\n"
                b'# path-exact-line: .planted-vendor-dir/catalog.json:   "tool": "planted-vendor"\n'
                b'# path-exact-line: plugins/arta/.planted-vendor-dir/manifest.json:   "tool": "planted-vendor"\n'
                b"# path-exact-line: ROOT_INDEX.md: Read ROOT_INDEX.md for the skill list.\n"
            )
            policy.write_bytes(policy_bytes)

            with self.subTest("split scan covers Arta Lean plus new inputs without failing on engine files"):
                stdout = io.StringIO()
                with contextlib.redirect_stdout(stdout):
                    public_scan.check_release_tree(root, policy, arta_lean=True)
                self.assertIn("Scanned 9 tracked files", stdout.getvalue())
                self.assertIn("plugins", stdout.getvalue())
                self.assertIn("ROOT_INDEX.md", stdout.getvalue())
                self.assertIn("engine/scripts/doc_examples.py", stdout.getvalue())

            with self.subTest("path-specific exemptions never leak into plugins skills"):
                skill = root / "plugins/arta/skills/arta-lean/SKILL.md"
                original = skill.read_bytes()
                try:
                    skill.write_bytes(original + index_line)
                    with self.assertRaisesRegex(ValueError, r"plugins/arta/skills/arta-lean/SKILL\.md:2:"):
                        public_scan.check_release_tree(root, policy, arta_lean=True)
                finally:
                    skill.write_bytes(original)

            with self.subTest("shared example helper under engine/scripts is strictly scanned"):
                helper = root / "engine/scripts/doc_examples.py"
                original = helper.read_bytes()
                try:
                    helper.write_bytes(original + b"# planted-vendor\n")
                    with self.assertRaisesRegex(ValueError, r"engine/scripts/doc_examples\.py:2:"):
                        public_scan.check_release_tree(root, policy, arta_lean=True)
                finally:
                    helper.write_bytes(original)

            with self.subTest("allowed paths still reject unexempted content lines"):
                index_file = root / "ROOT_INDEX.md"
                original = index_file.read_bytes()
                try:
                    index_file.write_bytes(original + b"fleet-gate planted-stamp\n")
                    with self.assertRaisesRegex(ValueError, r"ROOT_INDEX\.md:2:"):
                        public_scan.check_release_tree(root, policy, arta_lean=True)
                finally:
                    index_file.write_bytes(original)

            with self.subTest("allow-path never widens to sibling files in the same directory"):
                sibling = root / ".planted-vendor-dir/extra.json"
                sibling.write_bytes(b"{}\n")
                git_env = {**git_environment(), "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1"}
                run(["git", "add", "--", ".planted-vendor-dir/extra.json"], cwd=root, env=git_env, check=True)
                try:
                    with self.assertRaisesRegex(ValueError, r"\.planted-vendor-dir/extra\.json: path contains"):
                        public_scan.check_release_tree(root, policy, arta_lean=True)
                finally:
                    run(["git", "rm", "-qf", "--", ".planted-vendor-dir/extra.json"],
                        cwd=root, env=git_env, check=True)

            with self.subTest("missing scan-path fails closed"):
                missing_policy = root.parent / "missing-path.regex"
                missing_policy.write_bytes(policy_bytes + b"# scan-path: engine/scripts/missing.py\n")
                with self.assertRaisesRegex(ValueError, r"incomplete release tree.*engine/scripts/missing\.py"):
                    public_scan.check_release_tree(root, missing_policy, arta_lean=True)

            with self.subTest("extra_paths works with --arta-lean and fails without --arta-lean"):
                base_policy = root.parent / "base.regex"
                base_policy.write_bytes(
                    b"planted-vendor|ROOT_INDEX\\.md|planted-stamp|fleet-gate\n"
                    b"# exact-line: No endorsement by planted-vendor is implied.\n"
                    b"# allow-path: plugins/arta/.planted-vendor-dir/manifest.json\n"
                    b'# path-exact-line: plugins/arta/.planted-vendor-dir/manifest.json:   "tool": "planted-vendor"\n'
                )
                stdout = io.StringIO()
                with contextlib.redirect_stdout(stdout):
                    public_scan.check_release_tree(
                        root, base_policy, arta_lean=True, extra_paths=("engine/scripts/doc_examples.py",),
                    )
                self.assertIn("Scanned 7 tracked files", stdout.getvalue())
                with self.assertRaisesRegex(ValueError, "--include-path requires --arta-lean"):
                    public_scan.check_release_tree(
                        root, base_policy, arta_lean=False, extra_paths=("engine/scripts/doc_examples.py",),
                    )

            with self.subTest("whole-tree mode fails on engine script and compressed record while split passes"):
                with self.assertRaisesRegex(ValueError, "internal references") as error:
                    public_scan.check_release_tree(root, policy, arta_lean=False)
                self.assertIn("engine/scripts/public_status.py:1:", str(error.exception))
                self.assertIn("engine/records/compressed.ndjson.xz: cannot be read", str(error.exception))

            with self.subTest("files that cannot be read fail closed with their filename"):
                rules, _ = public_scan.load_policy(root, policy)
                with self.assertRaisesRegex(ValueError, r"engine/records/compressed\.ndjson\.xz: cannot be read"):
                    public_scan.check(root, ["engine/records/compressed.ndjson.xz", "engine/scripts/public_status.py"], rules)

    def test_scan_path_specific_exemptions_and_isolation(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            root = Path(work) / "tree"
            root.mkdir()
            indented = b'  "tool": "Planted-Vendor"'
            policy = root.parent / "scan.regex"
            policy.write_bytes(
                b"planted-vendor|ROOT_INDEX\\.md\n"
                b"# allow-path: ROOT_INDEX.md\n"
                b"# allow-path: .planted-vendor-dir\n"
                b"# path-exact-line: ROOT_INDEX.md: " + indented + b" \t\r\n"
            )
            rules, _ = public_scan.load_policy(root, policy)

            (root / "ROOT_INDEX.md").write_bytes(indented + b" \t\r\n")
            with self.subTest("indented path-exact-line matches only its exact file"):
                public_scan.check(root, ["ROOT_INDEX.md"], rules)

            (root / "other.md").write_bytes(indented + b"\n")
            with self.subTest("other files do not inherit path-exact-line"):
                with self.assertRaisesRegex(ValueError, r"other\.md:1:"):
                    public_scan.check(root, ["other.md"], rules)

            for near_miss in (b" " + indented, indented + b"!", indented.lower(),
                              b"prefix\xe2\x80\xa8" + indented, b"\xef\xbb\xbf" + indented):
                with self.subTest(near_miss=near_miss):
                    (root / "ROOT_INDEX.md").write_bytes(indented + b"\n" + near_miss + b"\n")
                    with self.assertRaisesRegex(ValueError, r"ROOT_INDEX\.md:[23]:"):
                        public_scan.check(root, ["ROOT_INDEX.md"], rules)

            (root / ".planted-vendor-dir").mkdir()
            (root / ".planted-vendor-dir/catalog.json").write_bytes(b"{}\n")
            with self.subTest("directory name in allow-path never exempts files inside it"):
                with self.assertRaisesRegex(ValueError, r"\.planted-vendor-dir/catalog\.json: path contains"):
                    public_scan.check(root, [".planted-vendor-dir/catalog.json"], rules)

            with tarfile.open(root / "copy.tar.gz", "w:gz") as archive:
                member = tarfile.TarInfo("ROOT_INDEX.md")
                member.size = len(indented)
                archive.addfile(member, io.BytesIO(indented))
            with self.subTest("archive members never inherit allow-path or path-exact-line"):
                with self.assertRaisesRegex(ValueError, r"^2 internal references:") as error:
                    public_scan.check(root, ["copy.tar.gz"], rules)
                self.assertIn("copy.tar.gz:ROOT_INDEX.md: path contains", str(error.exception))
                self.assertIn("copy.tar.gz:ROOT_INDEX.md:1:", str(error.exception))

            link = root / "ROOT_INDEX.md"
            link.unlink()
            link.symlink_to(root / "other.md")
            with self.subTest("symlink at allow-path target still fails"):
                with self.assertRaisesRegex(ValueError, r"ROOT_INDEX\.md: symbolic link"):
                    public_scan.check(root, ["ROOT_INDEX.md"], rules)

    def test_scan_and_license_cli_reject_invalid_path_flags_before_git(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            policy = Path(work) / "scan.regex"
            policy.write_bytes(b"planted-marker\n")
            cases = (
                (["scripts.public_scan", "--include-path", "engine/scripts/doc_examples.py",
                  "--policy", str(policy)], "--include-path requires --arta-lean"),
                (["scripts.public_scan", "--arta-lean", "--include-path", "../outside",
                  "--policy", str(policy)], "invalid --include-path"),
                (["scripts.check_licenses", "--require-apache", "../outside"], "invalid --require-apache"),
            )
            for command, message in cases:
                with self.subTest(command=command):
                    result = run([sys.executable, "-m", *command],
                                 cwd=Path(__file__).resolve().parents[1],
                                 env={**git_environment(), "PATH": work},
                                 capture_output=True, text=True)
                    self.assertEqual(result.returncode, 1)
                    self.assertIn(message, result.stderr)
                    self.assertEqual(result.stdout, "")

    def test_scan_refuses_malformed_path_directives(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            root = Path(work) / "tree"
            root.mkdir()
            policy = root.parent / "scan.regex"
            bad_policies = (
                (b"planted-marker\n# scan-path:\n", "empty"),
                (b"planted-marker\n# scan-path: \t\n", "empty"),
                (b"planted-marker\n# scan-path:plugins\n", "expected a space"),
                (b"\xef\xbb\xbfplanted-marker\n# scan-path: plugins\n", "byte-order mark"),
                (b"planted-marker\n# scan-path: plugins\xe2\x80\xa8extra\n", "line break"),
                (b"planted-marker\n# scan-path: /etc/passwd\n", "invalid"),
                (b"planted-marker\n# scan-path: ../outside\n", "invalid"),
                (b"planted-marker\n# scan-path: a/../b\n", "invalid"),
                (b"planted-marker\n# scan-path: ./plugins\n", "invalid"),
                (b"planted-marker\n# scan-path: plugins/\n", "invalid"),
                (b"planted-marker\n# scan-path: a//b\n", "invalid"),
                (b"planted-marker\n# scan-path: a\\b\n", "invalid"),
                (b"planted-marker\n# scan-path: :(exclude)checker\n", "invalid"),
                (b"planted-marker\n# scan-path: plugins/*\n", "invalid"),
                (b"planted-marker\n# scan-path: plugins/?\n", "invalid"),
                (b"planted-marker\n# scan-path: plugins/[a]\n", "invalid"),
                (b"planted-marker\n# scan-path: has space.md\n", "invalid"),
                (b"planted-marker\n# allow-path:\n", "empty"),
                (b"planted-marker\n# allow-path:ROOT.md\n", "expected a space"),
                (b"\xef\xbb\xbfplanted-marker\n# allow-path: ROOT.md\n", "byte-order mark"),
                (b"planted-marker\n# allow-path: ROOT.md\xe2\x80\xa8x\n", "line break"),
                (b"planted-marker\n# allow-path: plugins/\n", "invalid"),
                (b"planted-marker\n# path-exact-line:\n", "empty"),
                (b"planted-marker\n# path-exact-line:ROOT.md: x\n", "expected a space"),
                (b"\xef\xbb\xbfplanted-marker\n# path-exact-line: ROOT.md: x\n", "byte-order mark"),
                (b"planted-marker\n# path-exact-line: ROOT.md: x\xe2\x80\xa8y\n", "line break"),
                (b"planted-marker\n# path-exact-line: ROOT.md\n", "expected ': '"),
                (b"planted-marker\n# path-exact-line: ROOT.md: \t \r\n", "empty"),
                (b"planted-marker\n# path-exact-line: ../ROOT.md: x\n", "invalid"),
            )
            for data, reason in bad_policies:
                with self.subTest(data=data):
                    policy.write_bytes(data)
                    with self.assertRaisesRegex(ValueError, reason):
                        public_scan.load_policy(root, policy)

    def test_check_licenses_corpus_plugins_and_extra_apache(self) -> None:
        release = Path(__file__).resolve().parents[2]
        auxiliaries = {"scalar_neg_smul", "ordered_degrees_independent"}
        authors = {"Apache-2.0": "2026 Eric Allen", "CC-BY-4.0": "2026 Eric Allen",
                   "CC-BY-NC-4.0": "2024 Sheldon Axler", "MIT": "2020 Ron Kok"}
        temml = "checker/scripts/render/mathml/vendor/temml"
        temml_authors = {"2020 Ron Kok", "2011-2015 The MathJax Consortium", "2015-2018 Martin Hensel",
                         "2015-2016 Kolen Cheung"}

        def credits(path: str, licenses: set[str]) -> set[str]:
            if path == f"{temml}/temml.mjs":
                return temml_authors
            names = {authors[lic] for lic in licenses}
            if path.startswith("checker/Corpus/"):
                names.add("2026 Eric Allen")
                if "/OpenAIMath/" in path or path.endswith("/ComparisonSequences.lean"):
                    names.add("OpenAI")
            if path.startswith("checker/ArtaReader/Almanac/"):
                names.add("2026 Anthropic, PBC")
            return names

        def block(path: str, licenses: set[str]) -> str:
            lines = [f"FileName: ./{path}", "LicenseConcluded: " + " AND ".join(sorted(licenses))]
            lines.extend(f"LicenseInfoInFile: {lic}" for lic in sorted(licenses))
            text = "\n".join(f"SPDX-FileCopyrightText: {name}" for name in sorted(credits(path, licenses)))
            lines.append(f"FileCopyrightText: <text>{text}</text>")
            return "\n".join(lines)

        entries: dict[str, set[str]] = {}
        for example in EXAMPLES:
            proof = {"Apache-2.0"} if example.name in auxiliaries else {"Apache-2.0", "CC-BY-NC-4.0"}
            for leaf in ("README.md", "original.lean", "proof.arta.lean", "source-map.tsv"):
                entries[f"examples/{example.name}/{leaf}"] = proof
            entries[f"examples/{example.name}/rendered.html"] = proof | {"MIT"}
            for leaf in ("checker-record.txt", "checker-record.json", "closers.txt"):
                entries[f"examples/{example.name}/{leaf}"] = {"Apache-2.0"}
            for leaf in ("original.lean", "proof.arta.lean"):
                entries[f"checker/manuscripts/{example.name}/{leaf}"] = proof
        for path in ("checker/manuscripts/worked-6.28.arta.lean", "checker/starters/zero_smul.arta",
                     "checker/fixtures/ChangedHeading.arta", "README.md", "ARCHITECTURE.md", "semantics/README.md"):
            entries[path] = {"Apache-2.0", "CC-BY-NC-4.0"}
        overrides = (
            "engine/Corpus/Axler/Ch6A.lean", "checker/ArtaCore/Input/Texts.lean",
            "checker/ArtaCore/Input/Bessel.lean", "checker/ArtaCore/Examples/Run.lean",
            "checker/ArtaCore/Examples/ExtensionRun.lean", "checker/ArtaCore/Examples/manuscript-notes.json",
            "checker/conformance/fixtures/native/inputs/zero_smul-changed-heading.arta.lean.txt",
            "checker/conformance/fixtures/native/inputs/zero_smul-wrong-step.arta.lean.txt",
        )
        for path in overrides:
            entries[path] = {"Apache-2.0", "CC-BY-NC-4.0"}
        for chapter in ("2-concrete-syntax", "E-planned-language"):
            entries[f"docs/definition/{chapter}.md"] = {"CC-BY-4.0", "CC-BY-NC-4.0"}
        for name in ("GRHSource", "DirichletZeros", "PrimeWeights", "PrimeEstimates",
                     "PrimeCounting", "PrimeTransforms"):
            entries[f"checker/ArtaReader/Almanac/{name}.lean"] = {"Apache-2.0"}
        tracked = output(["git", "ls-files", "-z", "--", "checker/Corpus"], cwd=release).split("\0")[:-1]
        for path in tracked:
            openai = "/OpenAIMath/" in path or path.endswith("/ComparisonSequences.lean")
            entries[path] = {"Apache-2.0" if openai else "CC-BY-NC-4.0"}
        entries["checker/Corpus/README.md"] = {"CC-BY-4.0"}
        for name in ("ch5e", "ch7b"):
            entries[f"checker/Corpus/test_{name}.py"] = {"Apache-2.0"}
        entries["checker/Corpus/Axler/new.arta"] = {"CC-BY-NC-4.0"}
        entries["checker/Corpus/OpenAIMath/new.md"] = {"Apache-2.0"}
        entries["plugins/arta/skills/arta-lean/SKILL.md"] = {"Apache-2.0"}
        entries["ROOT_INDEX.md"] = {"Apache-2.0"}
        entries["checker/fixtures/diagnostics.json"] = {"Apache-2.0"}
        entries["engine/scripts/doc_examples.py"] = {"Apache-2.0"}
        entries[f"{temml}/Temml-Local.css"] = {"MIT"}
        entries[f"{temml}/temml.mjs"] = {"MIT", "Apache-2.0"}
        entries[".planted-vendor-dir/catalog.json"] = {"Apache-2.0"}

        def render_report(mapping: dict[str, set[str]]) -> str:
            return "\n\n".join(block(path, lics) for path, lics in sorted(mapping.items()))

        report = render_report(entries)
        with self.subTest("valid corpus, plugins and extra paths pass"):
            check_licenses.check_assignments(
                release,
                report,
                extra_apache=("ROOT_INDEX.md", "engine/scripts/doc_examples.py", ".planted-vendor-dir"),
            )

        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            manifest = "checker/ArtaCore/Input/release-corpus.tsv"
            self._init_tracked_tree(root, {
                manifest: (release / manifest).read_bytes(), "LICENSES/Apache-2.0.txt": b"license",
                "checker/.gitignore": b".cache/\n",
                "checker/Corpus/Axler/new.arta.license": b"sidecar",
                "checker/Corpus/Axler/new.arta": b"proof",
                "checker/Corpus/OpenAIMath/F049.lean": b"theorem",
                f"{temml}/LICENSE": (release / temml / "LICENSE").read_bytes(),
            })
            for example in EXAMPLES:
                (root / "examples" / example.name).mkdir(parents=True)
            axler = root / "checker/Corpus/Axler"
            with self.subTest("missing new tracked file"), self.assertRaisesRegex(ValueError, "new.arta"):
                check_licenses.check_assignments(root, render_report(
                    {k: v for k, v in entries.items() if k != "checker/Corpus/Axler/new.arta"}))
            (axler / ".cache").mkdir()
            (axler / ".cache/Ignored.lean").write_text("scratch")
            (axler / "Empty.lean").touch()
            (axler / "Link.lean").symlink_to("new.arta")
            run(["git", "add", "checker/Corpus/Axler/Link.lean", "checker/Corpus/Axler/Empty.lean"], cwd=root, check=True)
            with self.subTest("excluded local files and metadata"):
                check_licenses.check_assignments(root, report)

        for path in ("checker/Corpus/Other.md", "checker/Corpus/LinearAlgebraAndSequences/New.lean"):
            with self.subTest(unclassified=path), self.assertRaisesRegex(ValueError, re.escape(path)):
                check_licenses.check_assignments(release, render_report({**entries, path: {"Apache-2.0"}}))

        for path, licenses in entries.items():
            if path not in overrides and not path.startswith(("checker/Corpus/", "checker/ArtaReader/Almanac/",
                                                              "docs/definition/")):
                continue
            original = block(path, licenses)
            wrong = {"CC-BY-NC-4.0"} if licenses == {"Apache-2.0"} else {"Apache-2.0"}
            with self.subTest(wrong_license=path), self.assertRaisesRegex(ValueError, re.escape(path)):
                check_licenses.check_assignments(release, report.replace(original, block(path, wrong)), tracked=tracked)
            if path in tracked or not path.startswith("checker/Corpus/"):
                with self.subTest(missing=path), self.assertRaisesRegex(ValueError, re.escape(path)):
                    check_licenses.check_assignments(release, report.replace(original, ""), tracked=tracked)
            for credit in credits(path, licenses):
                with self.subTest(missing_credit=credit, path=path), self.assertRaisesRegex(ValueError, re.escape(path)):
                    changed = original.replace(f"SPDX-FileCopyrightText: {credit}", "")
                    check_licenses.check_assignments(release, report.replace(original, changed), tracked=tracked)

        with self.subTest("credit outside copyright text"), self.assertRaisesRegex(ValueError, "Corpus/Axler.lean"):
            original = block("checker/Corpus/Axler.lean", {"CC-BY-NC-4.0"})
            changed = original.replace("Eric Allen", "") + "\nFileComment: Eric Allen"
            check_licenses.check_assignments(release, report.replace(original, changed))

        for path in ("README.md", "examples/zero_smul/rendered.html"):
            original = block(path, entries[path])
            with self.subTest(disjunction=path), self.assertRaisesRegex(ValueError, re.escape(path)):
                check_licenses.check_assignments(release, report.replace(original, original.replace(" AND ", " OR ")))
        with self.subTest("extra corpus license"), self.assertRaisesRegex(ValueError, "Corpus/Axler.lean"):
            check_licenses.check_assignments(release, render_report({
                **entries, "checker/Corpus/Axler.lean": {"Apache-2.0", "CC-BY-NC-4.0"}}))

        with self.subTest("CC-BY-NC taint in plugins fails"):
            tainted = dict(entries)
            tainted["plugins/arta/skills/arta-lean/SKILL.md"] = {"Apache-2.0", "CC-BY-NC-4.0"}
            with self.assertRaisesRegex(ValueError, r"plugins/arta/skills/arta-lean/SKILL\.md"):
                check_licenses.check_assignments(release, render_report(tainted))

        with self.subTest("missing plugins entries fails"):
            no_plugins = {k: v for k, v in entries.items() if not k.startswith("plugins/")}
            with self.assertRaisesRegex(ValueError, "plugins"):
                check_licenses.check_assignments(release, render_report(no_plugins))

        with self.subTest("Temml without an author of one of its parts fails"):
            unnamed = render_report(entries).replace("SPDX-FileCopyrightText: 2015-2018 Martin Hensel", "")
            with self.assertRaisesRegex(ValueError, r"temml\.mjs"):
                check_licenses.check_assignments(release, unnamed)

        with self.subTest("missing extra_apache path fails closed"):
            with self.assertRaisesRegex(ValueError, "missing\\.json"):
                check_licenses.check_assignments(release, render_report(entries), extra_apache=("missing.json",))

        with self.subTest("tainted extra_apache directory entry fails"):
            tainted_extra = dict(entries)
            tainted_extra[".planted-vendor-dir/catalog.json"] = {"CC-BY-NC-4.0"}
            with self.assertRaisesRegex(ValueError, r"\.planted-vendor-dir/catalog\.json"):
                check_licenses.check_assignments(
                    release, render_report(tainted_extra), extra_apache=(".planted-vendor-dir",),
                )

        with self.subTest("malformed extra_apache path fails"):
            with self.assertRaisesRegex(ValueError, "invalid"):
                check_licenses.check_assignments(release, render_report(entries), extra_apache=("../outside",))

    def test_scan_preserves_verbatim_git_filenames(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            root = Path(work) / "repo"
            root.mkdir()
            cr_name = "plugins/arta/skills/one\rtwo.md"
            crlf_name = "plugins/arta/skills/one\r\ntwo.md"
            lf_name = "plugins/arta/skills/one\ntwo.md"
            files: dict[str, bytes] = {
                "checker/a.lean": b"clean\n",
                "examples/a.txt": b"clean\n",
                "semantics/a.md": b"clean\n",
                "metatheory/a.lean": b"clean\n",
                cr_name: b"clean\n",
                crlf_name: b"clean\n",
                lf_name: b"clean\n",
            }
            self._init_tracked_tree(root, files)
            policy = Path(work) / "scan.regex"
            policy.write_bytes(b"planted-marker\n")

            for arta_lean in (True, False):
                with self.subTest(case="clean count", arta_lean=arta_lean):
                    stdout = io.StringIO()
                    with contextlib.redirect_stdout(stdout):
                        public_scan.check_release_tree(root, policy, arta_lean=arta_lean)
                    self.assertIn("Scanned 7 tracked files", stdout.getvalue())

            for target in (cr_name, crlf_name, lf_name):
                path = root / target
                path.write_bytes(b"planted-marker\n")
                try:
                    for arta_lean in (True, False):
                        with self.subTest(target=target, arta_lean=arta_lean):
                            with self.assertRaises(ValueError) as error:
                                public_scan.check_release_tree(root, policy, arta_lean=arta_lean)
                            self.assertEqual(
                                str(error.exception),
                                f"1 internal references:\n{target}:1: 'planted-marker'",
                            )
                finally:
                    path.write_bytes(b"clean\n")

            solo = Path(work) / "solo"
            solo.mkdir()
            solo_cr = "plugins/arta/skills/only\rcr.md"
            self._init_tracked_tree(solo, {
                "checker/a.lean": b"clean\n",
                "examples/a.txt": b"clean\n",
                "semantics/a.md": b"clean\n",
                "metatheory/a.lean": b"clean\n",
                solo_cr: b"clean\n",
            })
            with self.subTest("standalone CR-named file scans cleanly"):
                stdout = io.StringIO()
                with contextlib.redirect_stdout(stdout):
                    public_scan.check_release_tree(solo, policy, arta_lean=True)
                self.assertIn("Scanned 5 tracked files", stdout.getvalue())

            (solo / solo_cr).write_bytes(b"planted-marker\n")
            with self.subTest("standalone CR-named file reports hit verbatim"):
                with self.assertRaises(ValueError) as error:
                    public_scan.check_release_tree(solo, policy, arta_lean=True)
                self.assertEqual(
                    str(error.exception),
                    f"1 internal references:\n{solo_cr}:1: 'planted-marker'",
                )

    def test_bundle_comparison_keys_exemptions_to_release_paths(self) -> None:
        release = Path(__file__).resolve().parents[2]
        installed = release / "examples"
        old_raw: object = json.loads((installed / EXAMPLES[0].name / "checker-record.json").read_bytes())["recordCommit"]
        assert isinstance(old_raw, str)
        old = old_raw

        with tempfile.TemporaryDirectory() as work:
            work_path = Path(work)
            output = work_path / "output"
            shutil.copytree(installed, output)
            mini = work_path / "mini"
            for relative, body in (
                ("README.md", b"# Examples\n"),
                ("examples/README.md", b"# Examples\n"),
                ("zero_smul/closers.txt", b"clean\n"),
                ("examples/zero_smul/closers.txt", b"clean\n"),
            ):
                target = mini / relative
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(body)
            policy = work_path / "scan.regex"

            with self.subTest("root README path-exact-line never exempts examples/README.md"):
                policy.write_bytes(b"^# Examples$\n# path-exact-line: README.md: # Examples\n")
                rules, _ = public_scan.load_policy(release, policy)
                expected = r"^1 internal references:\nexamples/README\.md:1: '# Examples'$"
                with self.assertRaisesRegex(ValueError, expected):
                    compare_bundles.compare(installed, output, old, rules)
                with self.assertRaisesRegex(ValueError, expected):
                    public_scan.check(release, ["examples/README.md"], rules)
                public_scan.check(mini, ["README.md"], rules)
                with self.assertRaisesRegex(ValueError, expected):
                    public_scan.check(mini, ["README.md", "examples/README.md"], rules)

            with self.subTest("examples/README.md path-exact-line applies in bundle comparison and release scan"):
                policy.write_bytes(b"^# Examples$\n# path-exact-line: examples/README.md: # Examples\n")
                rules, _ = public_scan.load_policy(release, policy)
                stdout = io.StringIO()
                with contextlib.redirect_stdout(stdout):
                    compare_bundles.compare(installed, output, old, rules)
                self.assertIn("Verified 89 files", stdout.getvalue())
                public_scan.check(release, ["examples/README.md"], rules)
                with self.assertRaisesRegex(ValueError, r"^1 internal references:\nREADME\.md:1: '# Examples'$"):
                    public_scan.check(mini, ["README.md", "examples/README.md"], rules)

            with self.subTest("unprefixed allow-path never exempts examples/ bundle paths"):
                policy.write_bytes(b"zero_smul/closers\\.txt\n# allow-path: zero_smul/closers.txt\n")
                rules, _ = public_scan.load_policy(release, policy)
                expected = r"^1 internal references:\nexamples/zero_smul/closers\.txt: path contains 'zero_smul/closers\.txt'$"
                with self.assertRaisesRegex(ValueError, expected):
                    compare_bundles.compare(installed, output, old, rules)
                with self.assertRaisesRegex(ValueError, expected):
                    public_scan.check(release, ["examples/zero_smul/closers.txt"], rules)
                public_scan.check(mini, ["zero_smul/closers.txt"], rules)

            with self.subTest("release-relative allow-path applies in bundle comparison and release scan"):
                policy.write_bytes(b"zero_smul/closers\\.txt\n# allow-path: examples/zero_smul/closers.txt\n")
                rules, _ = public_scan.load_policy(release, policy)
                stdout = io.StringIO()
                with contextlib.redirect_stdout(stdout):
                    compare_bundles.compare(installed, output, old, rules)
                self.assertIn("Verified 89 files", stdout.getvalue())
                public_scan.check(release, ["examples/zero_smul/closers.txt"], rules)
                with self.assertRaisesRegex(
                    ValueError,
                    r"^1 internal references:\nzero_smul/closers\.txt: path contains 'zero_smul/closers\.txt'$",
                ):
                    public_scan.check(mini, ["zero_smul/closers.txt", "examples/zero_smul/closers.txt"], rules)


class Doctor(unittest.TestCase):
    """`doctor` on an installation that lacks nothing else: Node.js is advice, as only HTML needs
    it, and the vendored Temml is required."""

    def doctor(self, node: str | None, version: str = "v24.10.0", temml: Callable[[], None] = lambda: None
               ) -> tuple[int, str, str]:
        def version_of(command: list[str], **_: object) -> str:
            return version if command[0] == node else f"{command[0]} version 4.36.0"

        def built(command: list[str], **_: object) -> CompletedProcess[bytes]:
            self.assertEqual(command, ["lake", "build", "--no-build"])
            return CompletedProcess(command, 0)
        out, err = io.StringIO(), io.StringIO()
        with (patch.object(processes, "output", version_of), patch.object(processes, "run", built),
              patch("render.mathml.subprocess.check_output", version_of),
              patch("render.mathml.shutil.which", lambda _: node),
              patch.object(Path, "is_file", return_value=True), patch.object(installed, "after_corpus_check"),
              patch.object(installed, "release_index", return_value=((), ())),
              patch.object(installed, "indexed_theorems"), patch.object(mathml, "verify_vendored_temml", temml),
              contextlib.redirect_stdout(out), contextlib.redirect_stderr(err)):
            return installed.doctor(), out.getvalue(), err.getvalue()

    def test_node_is_advice_and_temml_is_required(self) -> None:
        def corrupt() -> None:
            raise mathml.BridgeMissing("temml.mjs digest mismatch")
        ready, missing = self.doctor("/bin/node"), self.doctor(None)
        old, broken = self.doctor("/bin/node", "v16.20.0"), self.doctor("/bin/node", temml=corrupt)
        self.assertEqual([code for code, _, _ in (ready, missing, old, broken)], [0, 0, 0, 1])
        self.assertIn("ready for HTML rendering", ready[1])
        for _, advice, _ in (missing, old):
            self.assertIn("Node.js >= 18.13.0", advice)
            self.assertIn("Checking works without Node.js", advice)
        self.assertIn("temml.mjs digest mismatch", broken[2])

    def test_changed_temml_is_refused(self) -> None:
        mathml.verify_vendored_temml()
        for name in mathml.VENDOR_DIGESTS:
            with self.subTest(name), tempfile.TemporaryDirectory() as tmp:
                for file in mathml.VENDOR_DIGESTS:
                    data = (mathml.VENDOR_TEMML / file).read_bytes()
                    (Path(tmp) / file).write_bytes(data + b"\n" if file == name else data)
                with patch.object(mathml, "VENDOR_TEMML", Path(tmp)):
                    with self.assertRaisesRegex(mathml.BridgeMissing, f"digest mismatch.*{re.escape(name)}"):
                        mathml.verify_vendored_temml()
                    (Path(tmp) / name).unlink()
                    with self.assertRaisesRegex(mathml.BridgeMissing, f"is missing.*{re.escape(name)}"):
                        mathml.verify_vendored_temml()

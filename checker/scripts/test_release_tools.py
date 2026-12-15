"""Controls for the distribution checks, independent of a Lean build."""
from __future__ import annotations

import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
import unittest
from unittest.mock import patch

from scripts import check_licenses, compare_bundles, corpus_manifest, public_scan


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
                        result = subprocess.run([sys.executable, "-m", *command, *args],
                                                cwd=Path(__file__).resolve().parents[1],
                                                env={**os.environ, "PATH": work},
                                                capture_output=True, text=True, timeout=30)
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
        with self.assertRaisesRegex(ValueError, "zero_smul|bessel_6_26"):
            check_licenses.check_assignments(Path(__file__).resolve().parents[2], "")

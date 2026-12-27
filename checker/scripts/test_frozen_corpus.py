"""Exercise publication coverage on the real index plus small independent book and starter files."""
from __future__ import annotations

import hashlib
import json
import os
import re
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

from ArtaCore.Examples.release_bundles import EXAMPLES, ROOT
from ArtaCore.processes import output, run
from scripts import frozen_corpus
from scripts.corpus_manifest import MANIFEST
from scripts.frozen_corpus import (EMBEDDED, EditionChange, EditionFile, digest, freeze, interface_hashes,
                                   read_edition_change, sources, verify_edition_change)
from scripts.lean_headers import code_text

EXTRAS = {
    "starters/indexed.arta.lean": b"Theorem 1.30 zero_smul\nProof\n",
    "starters/book.lean": b"import ArtaReader\nnamespace New\narta_book source New\nend New\n",
    "fixtures/bad.arta.lean": b"Proof\n",
    "fixtures/ok.lean": b"import ArtaReader\n",
    "Corpus/Additional/Part.lean": b"/- import Ignore -/\nimport Extra.A\npublic import Extra.B\n",
}
INDEX = b"""starter\tM\tCorpus.Axler.zero_smul\tstarters/indexed.arta.lean
starter\tF\t-\tstarters/book.lean
fixture\tM\tCorpus.Axler.zero_smul\tfixtures/bad.arta.lean
fixture\tF\t-\tfixtures/ok.lean
"""
EDITION = "test-edition"
BASELINE = "1" * 40


class FrozenCorpus(unittest.TestCase):
    def setUp(self) -> None:
        # Synthetic coverage tests deliberately replace the supplemental inventory.
        base = {name: data for name, data in sources(ROOT).items()
                if not name.startswith(("starters/", "fixtures/"))}
        self.files = {**base, **EXTRAS, "published-texts.tsv": INDEX}

    def test_published_inventory(self) -> None:
        files = sources(ROOT)
        rows = json.loads(freeze(files, "test"))["entries"]
        paths = {row["path"] for row in rows}
        for name in files:
            if name.startswith(("starters/", "fixtures/")):
                self.assertIn(name, paths)

    def test_committed_edition_uses_its_git_baseline(self) -> None:
        installed = (ROOT / frozen_corpus.OUTPUT).read_bytes()
        record = json.loads(installed)["editionChange"]
        previous = sources(ROOT, commit=record["baselineCommit"])
        for row in record["files"]:
            with self.subTest(path=row["path"]):
                if row["previousSha256"] is not None:
                    self.assertEqual(digest(previous[row["path"]]), row["previousSha256"])
        with patch.object(sys, "argv", ["frozen_corpus", "--edition", record["languageEdition"], "--check"]):
            frozen_corpus.main()

    def test_release_documents_name_the_manifest_edition_and_the_definition_pin(self) -> None:
        record = json.loads((ROOT / frozen_corpus.OUTPUT).read_bytes())["editionChange"]
        pin = frozen_corpus.DEFINITION_COMMIT
        notice = (ROOT / "EDITION-v0.4.3.md").read_text()
        self.assertIn(f"The language edition is `{record['languageEdition']}`. Its Definition pin is `{pin}`.",
                      notice)
        self.assertIn(f"uses the Definition at `{pin}`", (ROOT / "RELEASE-RECORD-v0.4.3.md").read_text())

    def test_check_with_only_public_history(self) -> None:
        # Fetch the tree alone so the release cannot borrow its development history.
        record = json.loads((ROOT / frozen_corpus.OUTPUT).read_bytes())["editionChange"]
        public, edition = record["baselineCommit"], record["languageEdition"]
        with tempfile.TemporaryDirectory() as directory:
            repo = Path(directory).resolve()

            def git(*args: str, cwd: Path = repo) -> str:
                return output(["git", *args], cwd=cwd).strip()

            tree = git("rev-parse", "HEAD^{tree}", cwd=ROOT)
            git("init", "-q")
            git("fetch", "-q", "--no-tags", str(ROOT.parent), public, tree)
            release = git("-c", "user.name=Test", "-c", "user.email=test@example.org",
                          "commit-tree", tree, "-p", public, "-m", "Release")
            git("checkout", "-q", "--detach", release)
            run([sys.executable, "-B", "-m", "scripts.frozen_corpus", "--edition", edition, "--check"],
                cwd=repo / "checker", check=True)

    def test_first_publication_of_starters_and_fixtures(self) -> None:
        additions = sorted(path for path in EXTRAS if path.startswith(("starters/", "fixtures/")))
        previous = {path: data for path, data in self.files.items()
                    if path != frozen_corpus.PUBLICATION and path not in additions}
        record = EditionChange(baselineCommit=BASELINE, languageEdition=EDITION, files=[
            {"path": path, "previousSha256": None, "sourceSha256": digest(self.files[path]),
             "reason": "Publish the first starters and fixtures."} for path in additions
        ])
        verify_edition_change(previous, self.files, record)
        with self.assertRaisesRegex(ValueError, "register starters and fixtures"):
            freeze(previous, EDITION)
        with self.assertRaisesRegex(ValueError, "register starters and fixtures"):
            verify_edition_change(previous, previous, record)
        with self.assertRaisesRegex(ValueError, "unregistered text"):
            verify_edition_change({**previous, "fixtures/extra.lean": b"import ArtaReader\n"}, self.files, record)
        with self.assertRaisesRegex(ValueError, "missing published texts"):
            verify_edition_change({**previous, frozen_corpus.PUBLICATION: b""}, self.files, record)

    def test_new_published_text_requires_edition_evidence(self) -> None:
        path = "fixtures/new.lean"
        content = b"import ArtaReader\n"
        changed = {**self.files, path: content, "published-texts.tsv": INDEX + f"fixture\tF\t-\t{path}\n".encode()}
        record = EditionChange(baselineCommit=BASELINE, languageEdition=EDITION, files=[])
        with self.assertRaisesRegex(ValueError, "missing.*fixtures/new.lean"):
            verify_edition_change(self.files, changed, record)
        recorded: EditionChange = {**record, "files": [
            {"path": path, "previousSha256": None, "sourceSha256": digest(content),
             "reason": "Publish the additional author-file fixture."},
        ]}
        verify_edition_change(self.files, changed, read_edition_change(recorded, EDITION))
        with self.assertRaisesRegex(ValueError, "removed.*fixtures/new.lean"):
            verify_edition_change(changed, self.files, record)

    def updated_manifest(self, path: str, edited: bytes) -> bytes:
        return self.files[MANIFEST].replace(hashlib.sha256(self.files[path]).hexdigest().encode(),
                                            hashlib.sha256(edited).hexdigest().encode())

    def test_relative_root(self) -> None:
        self.assertEqual(sources(Path(os.path.relpath(ROOT))), sources(ROOT))

    def test_inventory_and_context(self) -> None:
        data = freeze(self.files, "test")
        self.assertEqual(data, freeze(dict(reversed(self.files.items())), "test"))
        self.assertEqual(json.loads(data)["schemaVersion"], 1)
        rows = json.loads(data)["entries"]
        by_path = {row["path"]: row for row in rows}
        self.assertEqual(len(rows), len(by_path))
        for example in EXAMPLES:
            name = f"manuscripts/{example.name}/proof.arta.lean"
            self.assertEqual(by_path[name]["mode"], "M")
        self.assertEqual(by_path["manuscripts/bessel_6_26/proof.arta.lean"]["target"], "Corpus.Axler.bessel")
        chapter = "Corpus/Axler/Ch1B.lean"
        starter = by_path["starters/indexed.arta.lean"]
        self.assertEqual(starter["standingContext"]["path"], chapter)
        self.assertEqual(starter["imports"], by_path[chapter]["imports"])
        self.assertEqual(by_path["Corpus/Additional/Part.lean"]["imports"], ["Extra.A", "Extra.B"])
        self.assertEqual(by_path["fixtures/bad.arta.lean"]["interfaceSha256"], starter["interfaceSha256"])
        for name, row in by_path.items():
            self.assertEqual(row["sourceSha256"], hashlib.sha256(self.files[name]).hexdigest())
            self.assertEqual(row["dEdition"],
                             {"definitionCommit": frozen_corpus.DEFINITION_COMMIT, "languageEdition": "test"})
            self.assertEqual(row["leanToolchain"], self.files["lean-toolchain"].decode().strip())
            self.assertEqual(row["lakeManifestSha256"], hashlib.sha256(self.files["lake-manifest.json"]).hexdigest())
            self.assertEqual("target" in row, row["mode"] == "M")

    def test_pins_detect_drift(self) -> None:
        original = freeze(self.files, "test")
        for name in ("lake-manifest.json", *EXTRAS):
            with self.subTest(path=name):
                changed = {**self.files, name: self.files[name] + b"\n"}
                self.assertNotEqual(original, freeze(changed, "test"))
        self.assertNotEqual(original, freeze(self.files, "next"))

    def test_checker_refuses_a_regenerated_manifest_without_edition_evidence(self) -> None:
        path = "Corpus/Axler/Counterparts.lean"
        edited = {**self.files, path: self.files[path] + b"\n"}
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            (root / frozen_corpus.OUTPUT).write_bytes(freeze(edited, EDITION))
            with (
                patch.object(frozen_corpus, "ROOT", root),
                patch.object(frozen_corpus, "sources", return_value=edited),
                patch.object(sys, "argv", ["frozen_corpus", "--edition", EDITION, "--check"]),
                self.assertRaisesRegex(SystemExit, "missing the edition change"),
            ):
                frozen_corpus.main()

    def test_edition_change_covers_text_and_release_inventory(self) -> None:
        paths = sorted((MANIFEST, "Corpus/Axler/Counterparts.lean", "starters/book.lean"))
        edited = {**self.files, **{path: self.files[path] + b"\n" for path in paths}}
        record: EditionChange = {
            "baselineCommit": BASELINE,
            "languageEdition": EDITION,
            "files": [
                {"path": path, "previousSha256": digest(self.files[path]), "sourceSha256": digest(edited[path]),
                 "reason": "The new host requires a justification change."}
                for path in paths
            ],
        }
        approved = read_edition_change(record, EDITION)
        verify_edition_change(self.files, edited, approved)
        document = json.loads(freeze(edited, EDITION, edition_change=approved))
        self.assertEqual(document["editionChange"], record)
        for index, path in enumerate(paths):
            incomplete: EditionChange = {**record, "files": [
                row for row_index, row in enumerate(record["files"]) if row_index != index
            ]}
            with self.subTest(omitted=path), tempfile.TemporaryDirectory() as directory:
                root = Path(directory).resolve()
                (root / frozen_corpus.OUTPUT).write_bytes(freeze(edited, EDITION, edition_change=incomplete))
                for flags in ([], ["--check"]):
                    with (
                        self.subTest(flags=flags),
                        patch.object(frozen_corpus, "ROOT", root),
                        patch.object(frozen_corpus, "sources", side_effect=[edited, self.files]),
                        patch.object(sys, "argv", ["frozen_corpus", "--edition", EDITION, *flags]),
                        self.assertRaisesRegex(SystemExit, re.escape(path)),
                    ):
                        frozen_corpus.main()
        with self.assertRaisesRegex(ValueError, "extra"):
            verify_edition_change(self.files, self.files, approved)
        with self.assertRaisesRegex(ValueError, "baseline"):
            read_edition_change({**record, "baselineCommit": "--help"}, EDITION)
        with self.assertRaisesRegex(ValueError, "edition change for"):
            read_edition_change(record, "different")
        wrong_digest: list[EditionFile] = [
            {**record["files"][0], "sourceSha256": "0" * 64}, *record["files"][1:],
        ]
        with self.assertRaisesRegex(ValueError, "measured file digests"):
            verify_edition_change(self.files, edited, {**approved, "files": wrong_digest})

    def test_interface_dependencies(self) -> None:
        def interfaces(files: dict[str, bytes]) -> list[str]:
            return [r["interfaceSha256"] for r in json.loads(freeze(files, "test"))["entries"] if r["mode"] == "M"]

        original = interfaces(self.files)
        required = ("ArtaCore/Input/Frozen.lean", "ArtaCore/Input/Grammar.lean", "ArtaCore/Raw.lean",
                     "ArtaCore/Input/PhraseGrammar.lean", "ArtaCore/Input/Induction.lean",
                     "ArtaCore/Input/ParserRun.lean", "ArtaCore/Examples/Run.lean",
                     "ArtaCore/Input/FrozenParts.lean", "ArtaCore/Input/FrozenReadings.lean",
                     "ArtaCore/Input/ImportedRegistrations.lean", "ArtaCore/Input/check_corpus.py",
                     "ArtaCore/Input/HeadingWorker.lean", "ArtaCore/Input/StatementWorker.lean",
                     "ArtaCore/Input/StandingWorker.lean", "ArtaCore/Input/NativeHeading.lean",
                     "ArtaCore/Input/NativeStatement.lean", "ArtaCore/Input/ModuleReplay.lean",
                     "ArtaCore/Input/ModuleExports.lean", "ArtaCore/Input/CommandProvenance.lean",
                     "ArtaCore/Input/HeadingOwners.lean", "ArtaCore/Input/SectionOrigins.lean",
                     "ArtaReader/Standing.lean", "ArtaReader.lean", "ArtaCli.lean",
                     "correspondence/ArtaSemantics/Certificate.lean", "correspondence/ArtaSemantics.lean",
                     "lakefile.lean", "correspondence/lakefile.lean")
        hashes = interface_hashes(self.files)
        modules = set(hashes) - set(EMBEDDED)
        for name in sorted(modules.union(required)):
            with self.subTest(path=name):
                self.assertEqual(hashes[name], hashlib.sha256(self.files[name]).hexdigest())
                changed = {**self.files, name: self.files[name] + b"\n"}
                if name.startswith("Corpus/"):
                    changed[MANIFEST] = self.updated_manifest(name, changed[name])
                self.assertTrue(all(a != b for a, b in zip(original, interfaces(changed), strict=True)))

    def test_local_library_coverage(self) -> None:
        extra = {"ArtaReader/New/Plugin.lean": b"import Lean\n",
                 "ArtaCli/New.lean": b"import Lean\n",
                 "ArtaRender/New.lean": b"import Lean\n",
                 "correspondence/ArtaSemantics/New.lean": b"import Lean\n",
                 "ArtaCore/New.lean": b"import Lean\n",
                 "ArtaReader/New/Plugin.olean": b"compiled"}
        hashes = interface_hashes({**self.files, **extra})
        for name, data in extra.items():
            if name.endswith(".lean"):
                self.assertEqual(hashes.get(name), hashlib.sha256(data).hexdigest(), name)
            else:
                self.assertNotIn(name, hashes)

    def test_independent_worker_roots(self) -> None:
        # No worker should rely on being imported by a different worker.
        files = dict(self.files)
        workers = {f"ArtaCore/Input/{name}.lean" for name in ("StandingWorker", "StatementWorker", "HeadingWorker")}
        files.update(dict.fromkeys(workers, b"import Lean\n"))
        self.assertTrue(workers.issubset(interface_hashes(files)))

    def test_worker_selection_changes(self) -> None:
        source = "ArtaCore/Input/DeclarationContext.lean"
        table = self.files[source].replace(b'"StandingWorker"', b'"AnotherWorker"')
        other = "ArtaCore/Input/AnotherWorker.lean"
        changed = {**self.files, source: table, other: b"import Lean\n"}
        self.assertIn(other, interface_hashes(changed))
        with self.assertRaises(KeyError):
            interface_hashes({**self.files, source: table})
        with self.assertRaisesRegex(ValueError, "worker selection"):
            interface_hashes({**changed, source: table.replace(b'"AnotherWorker"', b'computedName')})

    def test_unrecognized_worker_programs(self) -> None:
        source = "ArtaCore/Input/DeclarationContext.lean"
        for old, new in ((b"{reader}", b"{reader}V2"),
                         (b"{reader}", br"{reader}\nimport ArtaCore.Input.Extra"),
                         (b"handle.flush", br'handle.putStr "import Extra\n"' + b"\n    handle.flush"),
                         (b"let shared :=", b'let reader := "Other"\n  let shared :=')):
            changed = self.files[source].replace(old, new)
            with self.subTest(edit=new), self.assertRaisesRegex(ValueError, "worker selection"):
                interface_hashes({**self.files, source: changed})

    def test_embedded_inputs(self) -> None:
        inputs = set()
        for name in set(interface_hashes(self.files)) - set(EMBEDDED):
            code = code_text(self.files[name].decode(), mask_strings=False)
            for path in re.findall(r'\binclude_str\s+"([^"]+)"', code):
                inputs.add(os.path.normpath(Path(name).parent / path))
        self.assertEqual(inputs, set(EMBEDDED))

        # A clean build can pass even when changing an embedded file leaves ArtaCore stale.
        lake = code_text(self.files["lakefile.lean"].decode(), mask_strings=False)
        declarations = re.findall(r'^input_file\s+(\w+)\s+where\s+path\s*:=\s*"([^"\n]+)"[ \t]*$', lake, re.M)
        needs = re.findall(r"^lean_lib\s+ArtaCore\s+where\s+needs\s*:=\s*#\[([^]]*)\][ \t]*$", lake, re.M)
        self.assertEqual(len(needs), 1, "expected ArtaCore.needs in lakefile.lean")
        targets = {name.strip() for name in needs[0].split(",")}
        dependencies = {path for name, path in declarations if name in targets}
        self.assertFalse(set(EMBEDDED) - dependencies, "missing embedded input in ArtaCore.needs")

    def test_chapter_and_compiled_inventory_must_agree(self) -> None:
        name = "Corpus/Axler/Ch1B.lean"
        edited = self.files[name] + b"\n"
        changed = {**self.files, name: edited}
        with self.assertRaisesRegex(ValueError, "source hash differs"):
            freeze(changed, "test")
        changed[MANIFEST] = self.updated_manifest(name, edited)

        def indexed(files: dict[str, bytes]) -> tuple[str, str]:
            row = next(r for r in json.loads(freeze(files, "test"))["entries"]
                       if r["path"] == "manuscripts/zero_smul/proof.arta.lean")
            return row["standingContext"]["sourceSha256"], row["interfaceSha256"]

        before, after = indexed(self.files), indexed(changed)
        self.assertNotEqual(before[0], after[0])
        self.assertNotEqual(before[1], after[1])

    def test_broken_dependencies(self) -> None:
        with self.assertRaises(ValueError):
            freeze({**self.files, "lake-manifest.json": b"invalid"}, "test")

    def test_incomplete_or_ambiguous_selection(self) -> None:
        for invalid in (INDEX + INDEX, INDEX.replace(b"zero_smul", b"unknown"),
                        INDEX.replace(b"starter", b"fixture", 1), INDEX.replace(b"\tF\t", b"\tX\t"),
                        INDEX.replace(b"fixtures/", b"../"), INDEX.splitlines(keepends=True)[0]):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                freeze({**self.files, "published-texts.tsv": invalid}, "test")
        for name in ("manuscripts/zero_smul/proof.arta.lean", "Corpus/Axler/Ch1B.lean", "starters/book.lean"):
            with self.subTest(missing=name), self.assertRaises(ValueError):
                freeze({key: value for key, value in self.files.items() if key != name}, "test")
        for name in ("fixtures/unlisted.lean", "Books/Unlisted.lean"):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "unregistered"):
                freeze({**self.files, name: b"import ArtaReader\narta_book source New"}, "test")
        for invalid_path in (b"lean-toolchain", b"published-texts.tsv"):
            with self.subTest(invalid_path=invalid_path), self.assertRaises(ValueError):
                freeze({**self.files, "published-texts.tsv": INDEX + b"book\tF\t-\t" + invalid_path}, "test")

    def test_input_of_the_renderers_tests_is_no_published_text(self) -> None:
        book = {"scripts/render_document_fixtures/sources/one.lean": b"import ArtaReader\narta_book source New"}
        self.assertEqual(freeze({**self.files, **book}, "test"), freeze(self.files, "test"))

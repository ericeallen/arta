"""The corpus gate checks source bytes and the complete import set without loading a book."""

from __future__ import annotations

import hashlib
import json
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

from ArtaCore.Input.check_corpus import after_corpus_check, verify


class CorpusGateTests(unittest.TestCase):
    def test_changed_grammar_prerequisite_stops_startup(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            release = Path(__file__).resolve().parents[2]
            manifest = Path("ArtaCore/Input/release-corpus.tsv")
            (root / manifest).parent.mkdir(parents=True)
            shutil.copyfile(release / manifest, root / manifest)
            for line in (root / manifest).read_text().splitlines():
                if not line or line.startswith("#"):
                    continue
                module, _, _ = line.split()
                relative = Path(*module.split(".")).with_suffix(".lean")
                (root / relative).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(release / relative, root / relative)
            for file in ["lean-toolchain", "lake-manifest.json"]:
                shutil.copyfile(release / file, root / file)
            source = root / "Corpus/Axler/Ch6B.lean"
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            subprocess.run(["git", "add", "Corpus/Axler/Ch6B.lean", "ArtaCore/Input/release-corpus.tsv",
                            "lake-manifest.json", "lean-toolchain"], cwd=root, check=True)
            subprocess.run(["git", "-c", "user.email=test@example.invalid", "-c", "user.name=Arta test",
                            "commit", "-q", "-m", "Fix the source for the startup control"], cwd=root, check=True)
            source.write_text("theorem changed : 1 = 1 := rfl\n")
            started: list[Path] = []
            with self.assertRaisesRegex(ValueError, "outside this release's checked corpus: source hash differs for Corpus.Axler.Ch6B"):
                after_corpus_check(root, started.append)
            self.assertEqual(started, [])

    def test_manifest_source_and_imports(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            build = root / ".lake/build"
            library = build / "lib/lean"
            library.mkdir(parents=True)
            setup = build / "ir/Chapter.setup.json"
            setup.parent.mkdir()
            pins = '{"packagesDir": ".lake/packages", "packages": []}'
            (root / "lake-manifest.json").write_text(pins)
            entries = []
            for name, import_owners in [("Chapter", "Premise release\n"), ("Premise", "")]:
                source = root / f"{name}.lean"
                source.write_text("import Premise\n" if import_owners else "theorem premise : 0 = 0 := rfl\n")
                (library / f"{name}.olean").touch()
                (library / f"{name}.trace").write_text(json.dumps({"inputs": [[str(source), ""]]}))
                entries.append(" ".join([name, hashlib.sha256(source.read_bytes()).hexdigest(),
                                         hashlib.sha256(import_owners.encode()).hexdigest()]))
            manifest = "\n".join(entries)

            def check() -> None:
                verify(root, root / "toolchain", "Chapter", library / "Chapter.olean", manifest, pins)

            imports = {"Premise": [[str(library / "Premise.olean")]]}
            setup.write_text(json.dumps({"name": "Chapter", "importArts": imports}))
            check()
            for name in ["Chapter", "Premise"]:
                source = root / f"{name}.lean"
                original = source.read_bytes()
                source.write_bytes(original + b"-- changed\n")
                with self.assertRaisesRegex(ValueError, f"source hash differs for {name}"):
                    check()
                source.write_bytes(original)
            setup.write_text(json.dumps({"name": "Chapter", "importArts": {}}))
            with self.assertRaisesRegex(ValueError, "import closure"):
                check()
            imports["ExternalBook.Extra"] = [[str(library / "ExternalBook/Extra.olean")]]
            setup.write_text(json.dumps({"name": "Chapter", "importArts": imports}))
            with self.assertRaisesRegex(ValueError, "unlisted import ExternalBook.Extra"):
                check()
            with self.assertRaisesRegex(ValueError, "unlisted declaring module ExternalBook"):
                verify(root, root, "ExternalBook", root / "absent", manifest, pins)


if __name__ == "__main__":
    unittest.main()

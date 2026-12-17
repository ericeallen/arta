"""The public theorem name selects one of the existing reviewed interfaces."""

from contextlib import redirect_stdout
from io import StringIO
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from ArtaCore.Examples.check_release import ROOT, release_environment, select_theorem
from ArtaCore.Examples import check_release
from ArtaCore.Examples.release_bundles import EXAMPLES
from ArtaCore.Input import check_corpus
from scripts import installed


class ReleaseEnvironment(unittest.TestCase):
    def test_lean_panics_are_fatal_independently_of_the_caller(self) -> None:
        inherited = {key: value for key, value in os.environ.items() if key != "LEAN_ABORT_ON_PANIC"}
        for caller in (inherited, {**inherited, "LEAN_ABORT_ON_PANIC": "0"}):
            with self.subTest(caller=caller.get("LEAN_ABORT_ON_PANIC")), patch.dict(os.environ, caller, clear=True):
                self.assertEqual(release_environment().get("LEAN_ABORT_ON_PANIC"), "1")


class ReleaseTheoremIndex(unittest.TestCase):
    index = Path(__file__).with_name("release-theorems.tsv").read_text()
    modules = (ROOT / "ArtaCore/Input/release-corpus.tsv").read_text()

    def test_one_reviewed_interface_per_published_theorem(self) -> None:
        rows = [line.split() for line in self.index.splitlines() if line and not line.startswith("#")]
        self.assertEqual([row[2] for row in rows], [example.name for example in EXAMPLES])
        self.assertEqual(len({row[0] for row in rows}), 11)
        for qualified, module, key in rows:
            with self.subTest(target=qualified):
                entry = select_theorem(qualified, self.index, self.modules)
                self.assertEqual((entry.module, entry.example.name), (module, key))
                self.assertEqual(entry, select_theorem(qualified.rsplit(".", 1)[1], self.index, self.modules))

    def test_external_and_nonexample_theorems_have_no_interface(self) -> None:
        for name in ("ExternalBook.example", "Corpus.Axler.norm_coe_ne_zero"):
            with self.subTest(name=name), self.assertRaisesRegex(
                    ValueError, "new proofs of its indexed theorems, which `arta-lean theorems` lists"):
                select_theorem(name, self.index, self.modules)

    def test_timed_out_driver_preserves_its_checkpoint(self) -> None:
        entry = select_theorem("zero_smul", self.index, self.modules)
        for stage in (None, "startup", "parse", "heading", "kernel", "complete"):
            with self.subTest(stage=stage), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                proof = root / "Proof.arta"
                proof.write_bytes((ROOT / "manuscripts/zero_smul/proof.arta.lean").read_bytes())

                def expire(_sysroot: Path, run: Path, _driver: Path) -> None:
                    if stage is not None:
                        record = run / ".cache/prototype/parser/zero_smul.json"
                        record.write_text(json.dumps({"stage": stage}))
                    raise subprocess.TimeoutExpired(["lean"], 1)

                with patch.object(check_release, "ROOT", root), patch.object(check_release, "run_driver", expire):
                    result = check_release.check_manuscript(root, proof, entry)
                self.assertEqual(result["stage"], stage or "startup")
                self.assertEqual(result["resourceLimit"], "timeout")
                self.assertFalse(result["unsupported"])
                self.assertTrue(result["error"])

    def test_installed_check_reports_timeout_before_parsing(self) -> None:
        entry = select_theorem("zero_smul", self.index, self.modules)
        proof = ROOT / "manuscripts/zero_smul/proof.arta.lean"
        for boundary, stage in (("selection", "selection"), ("corpus", "startup")):
            with self.subTest(boundary=boundary):
                out = StringIO()
                with (patch.object(installed, "theorem_entry", return_value=entry) as select,
                      patch.object(check_corpus, "tracked_text", side_effect=TimeoutError("corpus deadline")),
                      redirect_stdout(out)):
                    if boundary == "selection":
                        select.side_effect = TimeoutError("selection deadline")
                    self.assertEqual(installed.main(["check", str(proof), "zero_smul"]), 0)
                result = json.loads(out.getvalue())
                self.assertEqual(result["stage"], stage)
                self.assertEqual(result["target"], "zero_smul" if stage == "selection" else entry.target)
                self.assertEqual(result["resourceLimit"], "timeout")
                self.assertFalse(result["unsupported"])

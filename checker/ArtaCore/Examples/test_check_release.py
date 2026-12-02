"""The public theorem name selects one of the existing reviewed interfaces."""

from pathlib import Path
import unittest

from ArtaCore.Examples.check_release import ROOT, select_theorem
from ArtaCore.Examples.release_bundles import EXAMPLES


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
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "eleven published theorems"):
                select_theorem(name, self.index, self.modules)

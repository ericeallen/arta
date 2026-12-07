"""The closer frame limits' one table (engine/closer/limits.py): its reader accepts the table only in
its own form, and Lean's rendering of it must be current."""
import random
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from engine.closer import limits as L

# Limits the table can state: 1 through 18 digits, with the ends of the range among them.
EDGES = (1, 9, 10, 10**17, 10**18 - 1)


def generated(rng: random.Random, count: int) -> list[L.Limits]:
    values = [*EDGES, *(rng.randrange(1, 10 ** rng.randint(1, 18)) for _ in range(count))]
    return [L.Limits(request=rng.choice(values), reply=rng.choice(values)) for _ in range(count)]


class Table(unittest.TestCase):
    def test_parse_reads_back_what_render_wrote(self) -> None:
        for limits in generated(random.Random(16), 500):
            with self.subTest(limits=limits):
                self.assertEqual(L.parse(L.render_c(limits)), limits)

    def test_any_other_edit_is_refused(self) -> None:
        canonical = L.render_c(L.Limits(request=2000, reply=1000))
        request = "#define ARTA_MAX_REQUEST UINT64_C(2000)\n"
        reply = "#define ARTA_MAX_REPLY UINT64_C(1000)\n"
        variants = {
            "a leading zero": canonical.replace("(2000)", "(02000)"),
            "zero": canonical.replace("(1000)", "(0)"),
            "nineteen digits": canonical.replace("(2000)", f"({10**18})"),
            "a shifted constant": canonical.replace("UINT64_C(2000)", "(UINT64_C(64) << 20)"),
            "no request limit": canonical.replace(request, ""),
            "a second reply limit": canonical.replace(reply, reply + reply),
            "a request limit in a reply's place": canonical.replace(reply, request),
            "a later redefinition": canonical.replace("#endif\n", f"#undef ARTA_MAX_REPLY\n{reply}#endif\n"),
            "a conditional": canonical.replace(reply, f"#if 0\n{reply}#endif\n"),
            "an edited comment": canonical.replace("their one table", "a table"),
            "no final newline": canonical.rstrip("\n"),
            "a carriage return": canonical.replace("\n", "\r\n"),
            "empty": "",
        }
        for name, text in variants.items():
            with self.subTest(name), self.assertRaises(ValueError):
                L.parse(text)

    def test_the_repository_rendering_is_current(self) -> None:
        self.assertIsNone(L.check(L.ROOT / L.TABLE, L.ROOT / L.LEAN))

    def test_a_stale_rendering_is_named_and_write_renews_it(self) -> None:
        for limits in generated(random.Random(17), 20):
            with self.subTest(limits=limits), tempfile.TemporaryDirectory() as d:
                root = Path(d)
                (root / L.TABLE).parent.mkdir(parents=True)
                (root / L.LEAN).parent.mkdir(parents=True)
                (root / L.TABLE).write_text(L.render_c(limits), encoding="utf-8")
                stale = L.Limits(request=limits.request + 1, reply=limits.reply)
                (root / L.LEAN).write_text(L.render_lean(stale), encoding="utf-8")
                problem = L.check(root / L.TABLE, root / L.LEAN)
                self.assertIsNotNone(problem)
                self.assertIn(str(L.LEAN), problem or "")
                L.write(root)
                self.assertIsNone(L.check(root / L.TABLE, root / L.LEAN))
                self.assertIn(f"def requestLimit : Nat := {limits.request}\n",
                              (root / L.LEAN).read_text(encoding="utf-8"))
                self.assertEqual(sorted(p.name for p in (root / L.LEAN).parent.iterdir()), [L.LEAN.name])

    def test_crlf_on_disk_is_refused(self) -> None:
        limits = L.Limits(request=2000, reply=1000)
        for changed in (L.TABLE, L.LEAN):
            with self.subTest(changed=changed), tempfile.TemporaryDirectory() as d:
                root = Path(d)
                for path, rendered in ((L.TABLE, L.render_c(limits)), (L.LEAN, L.render_lean(limits))):
                    (root / path).parent.mkdir(parents=True)
                    content = rendered.replace("\n", "\r\n") if path == changed else rendered
                    (root / path).write_bytes(content.encode("utf-8"))
                if changed == L.TABLE:
                    with self.assertRaises(ValueError):
                        L.read(root)
                self.assertIn(str(changed), L.check(root / L.TABLE, root / L.LEAN) or "")

    def test_an_unreadable_table_is_named(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            self.assertIsNotNone(L.check(root / L.TABLE, root / L.LEAN))
            with self.assertRaises(OSError):
                L.read(root)


if __name__ == "__main__":
    unittest.main()

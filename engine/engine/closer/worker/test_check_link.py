"""The confined worker's link checks (engine/closer/worker/check_link.py): the wrapper flags come from
the required calls, the members check reads the trace's loaded members against the replaced
ones, the wrapped check finds a wrapper that takes no call, and the references check finds every
resolved reference to the stack-overflow initializer, from small ELF images built here and from
objdump's lines."""
import contextlib
import io
import os
import random
import struct
import sys
import tempfile
import unittest
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from engine.closer.worker import check_link as C

RT = "/opt/lean/lib/lean/libleanrt.a"


def nm_line(file: str, kind: str, name: str) -> str:
    return f"{file}:0000000000000040 {kind} {name}"


class Nm(unittest.TestCase):
    def test_objects_and_archive_members(self) -> None:
        text = "\n".join([nm_line("/w/o/alloc.o", "T", "mi_malloc"), nm_line(f"{RT}:object.cpp.o", "W", "free_sized"),
                          nm_line(f"{RT}:mimalloc.cpp.o", "D", "_mi_theap_empty"), ""])
        self.assertEqual(C.parse_nm(text), [C.Definition("/w/o/alloc.o", "mi_malloc", False),
                                            C.Definition(f"{RT}:object.cpp.o", "free_sized", True),
                                            C.Definition(f"{RT}:mimalloc.cpp.o", "_mi_theap_empty", False)])

    def test_unrecognized_lines_are_refused(self) -> None:
        for line in ("/w/o/alloc.o: U mi_malloc", "/w/o/alloc.o:0040 T", "no address T name", "/w/o/a.o:zz T n",
                     "/w/o/a.o:0040 TT name", ":0040 T name"):
            with self.subTest(line=line), self.assertRaises(C.Refusal):
                C.parse_nm(line)


# A model of the pinned runtime: which members define what, and how strongly.
ARCHIVE = {
    "mimalloc.cpp.o": [("T", "mi_malloc"), ("T", "mi_free"), ("T", "mi_new_n"), ("T", "mi_process_init"),
                       ("W", "mi_theap_malloc_small"), ("D", "_mi_theap_empty")],
    "init_module.cpp.o": [("T", "lean_initialize_runtime_module"), ("T", "_ZN4lean25initialize_runtime_moduleEv")],
    "object.cpp.o": [("T", "lean_alloc_object"), ("W", "free_sized")],
    "stack_overflow.cpp.o": [("T", "_ZN4lean11stack_guardC1Ev"), ("T", C.STACK_INIT)],
    "mpn.cpp.o": [("T", "mpn_add")],
}
OBJECTS = {
    "/w/o/alloc.o": [("T", "mi_malloc"), ("T", "mi_free"), ("T", "free_sized"), ("T", "aligned_alloc")],
    "/w/o/runtime.o": [("T", "lean_initialize_runtime_module"), ("T", "mi_new_n"), ("T", "__wrap_open")],
    "/w/o/Main.o": [("T", "main"), ("T", "l_main")],
}
LOADED = ["object.cpp.o", "stack_overflow.cpp.o"]


def run_members(objects: dict[str, list[tuple[str, str]]], loaded: list[str], *, traced: list[str] | None = None) -> str:
    trace = "\n".join(["/opt/lean/lib/Scrt1.o", *(traced if traced is not None else objects),
                       *(f"{RT}({m})" for m in loaded), "/opt/lean/lib/glibc/libc.so", ""])
    archive = [C.Definition(f"{RT}:{m}", name, kind == "W") for m, rows in ARCHIVE.items() for kind, name in rows]
    own = [C.Definition(path, name, kind == "W") for path, rows in objects.items() for kind, name in rows]
    return C.check_members(trace, RT, archive, list(objects), own)


class Members(unittest.TestCase):
    def test_the_worker_link_passes(self) -> None:
        self.assertIn("weak runtime definitions under the worker's: object.cpp.o free_sized", run_members(OBJECTS, LOADED))

    def test_the_allocator_member_linked_without_alloc_o_is_refused(self) -> None:
        objects = {k: v for k, v in OBJECTS.items() if k != "/w/o/alloc.o"}
        with self.assertRaisesRegex(C.Refusal, r"libleanrt\.a\(mimalloc\.cpp\.o\) is linked, though the worker replaces it"):
            run_members(objects, [*LOADED, "mimalloc.cpp.o"])

    def test_a_replaced_member_in_the_trace_is_refused(self) -> None:
        for member in sorted(C.REPLACED):
            with self.subTest(member=member), self.assertRaisesRegex(C.Refusal, rf"\({member}\) is linked"):
                run_members(OBJECTS, [*LOADED, member])

    def test_an_undeclared_or_lost_replacement_is_refused(self) -> None:
        extra = {**OBJECTS, "/w/o/bootstrap.o": [("T", "mpn_add")]}
        with self.assertRaisesRegex(C.Refusal, r"replace \['init_module.cpp.o', 'mimalloc.cpp.o', 'mpn.cpp.o'\]"):
            run_members(extra, LOADED)
        lost = {**OBJECTS, "/w/o/runtime.o": [("T", "mi_new_n"), ("T", "__wrap_open")]}
        with self.assertRaisesRegex(C.Refusal, r"replace \['mimalloc.cpp.o'\]"):
            run_members(lost, LOADED)

    def test_a_weak_worker_definition_over_a_loaded_member_is_refused(self) -> None:
        weak = {**OBJECTS, "/w/o/alloc.o": [("W" if name == "free_sized" else kind, name) for kind, name in OBJECTS["/w/o/alloc.o"]]}
        with self.assertRaisesRegex(C.Refusal, r"defines free_sized weakly, and the objects define it weakly"):
            run_members(weak, LOADED)

    def test_an_object_missing_from_the_trace_is_refused(self) -> None:
        with self.assertRaisesRegex(C.Refusal, r"the trace does not load /w/o/Main\.o"):
            run_members(OBJECTS, LOADED, traced=["/w/o/alloc.o", "/w/o/runtime.o"])

    def test_no_member_of_the_archive_is_refused(self) -> None:
        with self.assertRaisesRegex(C.Refusal, r"loads no member"):
            run_members(OBJECTS, [])


# --- Small ELF64 images ---

@dataclass(frozen=True)
class Sec:
    name: str
    type: int
    flags: int
    addr: int
    data: bytes
    link: str = ""
    info: str = ""
    entsize: int = 0


Phdr = tuple[int, int, int, int, int, int, int, int]
LOAD: Phdr = (1, 5, 0, 0, 0, 0x3000, 0x3000, 0x1000)


def image(sections: list[Sec], phdrs: Sequence[Phdr] = (LOAD,)) -> bytes:
    """An ELF64 little-endian image holding `sections` (after the null one) and .shstrtab. An
    allocated section's file offset is its address, inside LOAD's mapping of the first 0x3000
    bytes; the other sections follow."""
    names = b"\0"
    offsets: list[int] = []
    all_sections = [*sections, Sec(".shstrtab", 3, 0, 0, b"")]
    name_at = []
    for s in all_sections:
        name_at.append(len(names))
        names += s.name.encode() + b"\0"
    all_sections[-1] = Sec(".shstrtab", 3, 0, 0, names)
    body = bytearray(0x3000)
    for s in all_sections:
        if s.flags & C.SHF_ALLOC:
            assert 64 + 56 * len(phdrs) <= s.addr and s.addr + len(s.data) <= 0x3000 and not any(body[s.addr:s.addr + len(s.data)])
            offsets.append(s.addr)
            body[s.addr:s.addr + len(s.data)] = s.data
        else:
            offsets.append(len(body))
            body += s.data + b"\0" * (-len(s.data) % 8)
    shoff = len(body)
    index = {s.name: i + 1 for i, s in enumerate(all_sections)}
    headers = b"\0" * 64
    for s, at, off in zip(all_sections, name_at, offsets):
        size = len(s.data) if s.type != C.SHT_NOBITS else 0x100
        headers += struct.pack("<IIQQQQIIQQ", at, s.type, s.flags, s.addr, off, size, index.get(s.link, 0),
                               index.get(s.info, 0), 8, s.entsize)
    ehdr = struct.pack("<16sHHIQQQIHHHHHH", b"\x7fELF\x02\x01\x01" + b"\0" * 9, 3, 183, 1, 0x1000, 64, shoff, 0,
                       64, 56, len(phdrs), 64, len(all_sections) + 1, len(all_sections))
    table = b"".join(struct.pack("<IIQQQQQQ", *h) for h in phdrs)
    return ehdr + table + bytes(body[len(ehdr) + len(table):]) + headers


def symbols(entries: list[tuple[str, int, int, int, int]]) -> tuple[bytes, bytes]:
    """(.symtab, .strtab) for (name, kind, section index, value, size) entries after the null one."""
    table, strings = b"\0" * 24, b"\0"
    for name, kind, shndx, value, size in entries:
        table += struct.pack("<IBBHQQ", len(strings), (1 << 4) | kind, 0, shndx, value, size)
        strings += name.encode() + b"\0"
    return table, strings


def relas(entries: Sequence[tuple[int, int, int]]) -> bytes:
    return b"".join(struct.pack("<QQq", offset, (symbol << 32) | 257, addend) for offset, symbol, addend in entries)


TEXT, INIT_LO, INIT_HI, DATA, EH = 0x1000, 0x1400, 0x1500, 0x2000, 0x2800
# Symbol indices: 1 the initializer, 2 a caller, 3 .text's section symbol, 4 a data object.
SYMS = [(C.STACK_INIT, C.STT_FUNC, 1, INIT_LO, INIT_HI - INIT_LO), ("caller", C.STT_FUNC, 1, TEXT, 0x400),
        ("", C.STT_SECTION, 1, TEXT, 0), ("table", 1, 2, DATA, 0x100)]


Relocations = dict[str, list[tuple[int, int, int]]]  # by kind: text, data, eh, debug, dynamic


def sections(kinds: Relocations | None = None, *, audit: bool = True, exported: str = "caller",
             code: bytes = b"\x1f\x20\x03\xd5" * 0x400, eh_at: int = EH, phdrs: Sequence[Phdr] = (LOAD,),
             data_entsize: int = 0) -> bytes:
    """The image: (offset, symbol, addend) relocations of each kind, in the audit's emitted sections or,
    for `dynamic`, in .rela.dyn."""
    kinds = kinds or {}
    text, data, eh, debug, dynamic = (kinds.get(k, []) for k in ("text", "data", "eh", "debug", "dynamic"))
    symtab, strtab = symbols(SYMS)
    dynsym, dynstr = symbols([(exported, C.STT_FUNC, 1, TEXT if exported == "caller" else INIT_LO, 4)])
    loaded = [Sec(".text", 1, 0x6, TEXT, code), Sec(".data", 1, 0x3, DATA, b"\0" * 0x800, entsize=data_entsize),
              Sec(".eh_frame", 1, 0x2, eh_at, b"\0" * 0x100 if eh_at == EH else b"\1" * 0x100), Sec(".dynsym", C.SHT_DYNSYM, 0x2, 0x2900, dynsym, ".dynstr", "", 24),
              Sec(".dynstr", 3, 0x2, 0x2a00, dynstr), Sec(".rela.dyn", C.SHT_RELA, 0x2, 0x2b00, relas(dynamic), ".dynsym", "", 24)]
    unloaded = [Sec(".debug_info", 1, 0, 0, b"\0" * 0x40), Sec(".symtab", C.SHT_SYMTAB, 0, 0, symtab, ".strtab", "", 24),
                Sec(".strtab", 3, 0, 0, strtab)]
    emitted = [Sec(".rela.text", C.SHT_RELA, 0x40, 0, relas(text), ".symtab", ".text", 24),
               Sec(".rela.data", C.SHT_RELA, 0x40, 0, relas(data), ".symtab", ".data", 24),
               Sec(".rela.eh_frame", C.SHT_RELA, 0x40, 0, relas(eh), ".symtab", ".eh_frame", 24),
               Sec(".rela.debug_info", C.SHT_RELA, 0x40, 0, relas(debug), ".symtab", ".debug_info", 24)]
    return image(loaded + unloaded + (emitted if audit else []), phdrs)


def references(kinds: Relocations) -> list[C.Reference]:
    elf = C.Elf(sections(kinds), "audit")
    return C.relocation_references(elf, *C.initializer_range(elf))[2]


def outside(rng: random.Random, lo: int, hi: int) -> int:
    """An address in [lo, hi) outside the initializer."""
    while True:
        a = rng.randrange(lo, hi)
        if not INIT_LO <= a < INIT_HI:
            return a


def harmless(rng: random.Random) -> tuple[int, int, int]:
    """A relocation from outside the initializer whose symbol and referenced address both lie outside it."""
    symbol = rng.choice([0, 2, 3, 4])
    value = {0: 0, 2: TEXT, 3: TEXT, 4: DATA}[symbol]
    return outside(rng, TEXT, TEXT + 0x1000), symbol, outside(rng, TEXT, DATA + 0x800) - value


class References(unittest.TestCase):
    def test_the_initializer_is_placed_from_the_symbol_table(self) -> None:
        self.assertEqual(C.initializer_range(C.Elf(sections(), "audit")), (INIT_LO, INIT_HI))

    def test_any_reference_from_outside_is_refused_and_no_other(self) -> None:
        rng = random.Random(9)
        for trial in range(300):
            kinds: Relocations = {
                "text": [harmless(rng) for _ in range(rng.randint(0, 20))],
                "data": [(outside(rng, DATA, DATA + 0x800), s, a) for _, s, a in (harmless(rng) for _ in range(5))],
                # Explained: the initializer's own code, its unwind entry and debugging data.
                "eh": [(rng.randrange(EH, EH + 0x100), rng.choice([1, 3]), rng.randrange(INIT_LO, INIT_HI) - TEXT)
                       for _ in range(rng.randint(0, 2))],
                "debug": [(rng.randrange(0, 0x40), 3, rng.randrange(INIT_LO, INIT_HI) - TEXT) for _ in range(2)],
                "dynamic": [(outside(rng, DATA, DATA + 0x800), 0, outside(rng, TEXT, DATA))],
            }
            kinds["text"] += [(rng.randrange(INIT_LO, INIT_HI), rng.choice([1, 3]), rng.randrange(INIT_LO, INIT_HI) - TEXT)]
            planted = None
            if trial % 2:
                kind = rng.choice(["call by name", "section and offset", "data pointer", "dynamic pointer", "name plus addend",
                                   "the initializer's name, an address outside it"])
                if kind == "call by name":
                    planted = ("text", (outside(rng, TEXT, TEXT + 0x1000), 1, 0))
                elif kind == "section and offset":
                    planted = ("text", (outside(rng, TEXT, TEXT + 0x1000), 3, rng.randrange(INIT_LO, INIT_HI) - TEXT))
                elif kind == "data pointer":
                    planted = ("data", (rng.randrange(DATA, DATA + 0x800), 1, rng.randrange(0, INIT_HI - INIT_LO)))
                elif kind == "dynamic pointer":
                    planted = ("dynamic", (rng.randrange(DATA, DATA + 0x800), 0, rng.randrange(INIT_LO, INIT_HI)))
                elif kind == "name plus addend":  # an address computed from another symbol
                    planted = ("data", (rng.randrange(DATA, DATA + 0x800), 2, rng.randrange(INIT_LO, INIT_HI) - TEXT))
                else:  # resolved against the initializer, whatever the addend
                    planted = ("data", (rng.randrange(DATA, DATA + 0x800), 1,
                                        rng.choice([-rng.randrange(1, 0x100), INIT_HI - INIT_LO + rng.randrange(0, 0x100)])))
                kinds[planted[0]].append(planted[1])
                rng.shuffle(kinds[planted[0]])
            with self.subTest(trial=trial, planted=planted):
                found = references(kinds)
                if planted is None:
                    self.assertEqual(found, [])
                else:
                    self.assertEqual([r.location for r in found], [planted[1][0]])

    def test_a_refusal_names_the_symbol_that_holds_the_reference(self) -> None:
        found = references({"text": [(TEXT + 4, 1, 0)], "data": [(DATA + 8, 1, 0)], "dynamic": [(DATA + 0x200, 0, INIT_LO)]})
        self.assertEqual([r.what for r in found], [".rela.dyn relocation type 257 from no symbol",
                                                   ".rela.text relocation type 257 from caller",
                                                   ".rela.data relocation type 257 from table"])

    def test_a_dynamic_symbol_in_the_initializer_is_refused(self) -> None:
        elf = C.Elf(sections(exported=C.STACK_INIT), "audit")
        self.assertEqual([r.what for r in C.exported(elf, INIT_LO, INIT_HI)], [f"dynamic symbol {C.STACK_INIT}"])
        self.assertEqual(C.exported(C.Elf(sections(), "audit"), INIT_LO, INIT_HI), [])

    def test_the_audit_must_match_the_production_image(self) -> None:
        production = C.Elf(sections(audit=False), "binary")

        def differences(audit: bytes) -> list[str]:
            return C.differing_image(production, C.Elf(audit, "audit"))

        # The audit has more sections, so its section-table fields differ; an entsize is no part of the image.
        self.assertEqual(differences(sections({"text": [(TEXT, 1, 0)]}, data_entsize=8)), [])
        changed = b"\x1f\x20\x03\xd5" * 0x10 + b"\x00\x00\x00\x94" + b"\x1f\x20\x03\xd5" * 0x3ef
        self.assertEqual(differences(sections(code=changed)), ["the segment at 0x0, from file offset 0x1040 (.text)"])
        self.assertEqual(differences(sections({"dynamic": [(DATA, 0, TEXT)]})),
                         ["the segment at 0x0, from file offset 0x2b01 (.rela.dyn)", "the allocated sections"])
        # Call-frame data is part of the image too: the audit must be the worker's own link.
        self.assertEqual(differences(sections(eh_at=0x2c00)),
                         ["the segment at 0x0, from file offset 0x2c00 (.eh_frame)", "the allocated sections"])
        entry = bytearray(sections())
        entry[0x18] += 4
        self.assertEqual(differences(bytes(entry)), ["ELF header"])
        bigger: Phdr = (1, 5, 0, 0, 0, 0x3100, 0x3100, 0x1000)
        self.assertEqual(differences(sections(phdrs=(bigger,))), ["program headers"])
        beyond: Phdr = (1, 5, 0, 0, 0, 0x100000, 0x100000, 0x1000)
        self.assertEqual(C.differing_image(C.Elf(sections(audit=False, phdrs=(beyond,)), "binary"),
                                           C.Elf(sections(phdrs=(beyond,)), "audit")),
                         ["the segment at 0x0 lies outside the file"])
        # Padding between sections is mapped too.
        padded = bytearray(sections())
        padded[0x2f00] = 1
        self.assertEqual(differences(bytes(padded)), ["the segment at 0x0, from file offset 0x2f00 (no section)"])

    def test_rel_sections_and_unplaced_initializers_are_refused(self) -> None:
        rel = image([Sec(".text", 1, 0x6, TEXT, b"\0" * 16), Sec(".rel.text", C.SHT_REL, 0, 0, b"\0" * 16, "", ".text", 16)])
        with self.assertRaisesRegex(C.Refusal, "REL relocations"):
            C.relocation_references(C.Elf(rel, "audit"), INIT_LO, INIT_HI)
        symtab, strtab = symbols([("caller", C.STT_FUNC, 1, TEXT, 4)])
        unplaced = image([Sec(".text", 1, 0x6, TEXT, b"\0" * 16), Sec(".symtab", C.SHT_SYMTAB, 0, 0, symtab, ".strtab", "", 24),
                          Sec(".strtab", 3, 0, 0, strtab)])
        with self.assertRaisesRegex(C.Refusal, "cannot place"):
            C.initializer_range(C.Elf(unplaced, "audit"))
        symtab, strtab = symbols([(C.STACK_INIT, C.STT_FUNC, 1, INIT_LO, 0)])
        sizeless = image([Sec(".text", 1, 0x6, TEXT, b"\0" * 16), Sec(".symtab", C.SHT_SYMTAB, 0, 0, symtab, ".strtab", "", 24),
                          Sec(".strtab", 3, 0, 0, strtab)])
        with self.assertRaisesRegex(C.Refusal, "cannot place"):
            C.initializer_range(C.Elf(sizeless, "audit"))


# objdump's lines for the images: seven instructions, none from outside the initializer into it.
LINES = [
    "Disassembly of section .text:\n",
    "0000000000001000 <caller>:\n",
    "    1000:\tstp\tx29, x30, [sp, #-16]!\n",
    "    1004:\tbl\t1200 <helper>\n",
    "    1008:\tadrp\tx0, 2000 <table>\n",
    "    100c:\tcall   1300 <helper+0x100>\n",
    "    1010:\tlea    0x2f(%rip),%rax        # 1600 <after>\n",
    "    1014:\tb.ne\t1020 <caller+0x20>  // b.any\n",
    "0000000000001400 <_ZN4lean25initialize_stack_overflowEv>:\n",
    "    1400:\tb\t1410 <_ZN4lean25initialize_stack_overflowEv+0x10>\n",
]


class Disassembly(unittest.TestCase):
    def test_targets_in_the_initializer_from_outside_are_refused(self) -> None:
        count, found = C.branch_references(LINES, INIT_LO, INIT_HI)
        self.assertEqual((count, found), (7, []))
        rng = random.Random(4)
        forms = ["bl\t{:x} <{}>", "b\t{:x} <{}+0x8>", "adr\tx1, {:x} <{}>", "cbz\tx0, {:x} <{}>",
                 "call   {:x} <{}>", "lea    0x10(%rip),%rdi        # {:x} <{}>", "tbnz\tw0, #3, {:x} <{}>"]
        for form in forms:
            target = rng.randrange(INIT_LO, INIT_HI)
            line = f"    1018:\t{form.format(target, C.STACK_INIT)}\n"
            with self.subTest(line=line):
                self.assertEqual([r.location for r in C.branch_references([*LINES, line], INIT_LO, INIT_HI)[1]], [0x1018])
                inside = line.replace("1018:", "1404:")
                self.assertEqual(C.branch_references([*LINES, inside], INIT_LO, INIT_HI)[1], [])


class Disassembler(unittest.TestCase):
    def test_deadline_covers_partial_lines_and_wait_after_eof(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tool = Path(tmp) / "objdump"
            # Both stand-ins end on their own, so a broken timeout cannot hang the suite.
            tool.write_text("#!/bin/sh\nprintf partial\nif [ \"$3\" = eof ]; then exec >&-; fi\nexec /bin/sleep 1\n")
            tool.chmod(0o755)
            with patch.dict(os.environ, PATH=tmp), patch.object(C, "OBJDUMP_SECONDS", 0.2, create=True):
                for binary in ("open", "eof"):
                    with self.subTest(binary=binary), self.assertRaisesRegex(C.Refusal, "objdump timed out"):
                        list(C.objdump_lines(binary))


class CheckReferences(unittest.TestCase):
    """The whole references argument: the worker's own link passes, and each guard refuses one red
    that every other guard passes, so deleting any guard lets its red through."""
    # The audit link: its only relocation is the initializer's call to itself.
    AUDIT = sections({"text": [(INIT_LO + 8, 1, 0)]})

    def check(self, audit: bytes = AUDIT, *, worker: bytes | None = None, disassembly: Sequence[str] = LINES) -> str:
        production = sections(audit=False) if worker is None else worker
        return C.check_references(C.Elf(production, "worker"), C.Elf(audit, "audit"), disassembly)

    def test_the_worker_s_own_link_passes(self) -> None:
        self.assertEqual(self.check(), f"references: 1 relocations (4 static sections) and 7 instructions read; {C.STACK_INIT} "
                                       "at 0x1400 (256 bytes) is referred to only by its own code, its call-frame data and "
                                       "debugging data (1 relocations)")

    def test_a_worker_that_is_not_the_audited_link_is_refused(self) -> None:
        changed = b"\x00\x00\x00\x94" + b"\x1f\x20\x03\xd5" * 0x3ff
        with self.assertRaisesRegex(C.Refusal, r"^the audit link's image differs from the worker's: the segment at 0x0, "
                                               r"from file offset 0x1000 \(\.text\)$"):
            self.check(worker=sections(audit=False, code=changed))

    def test_an_audit_without_static_relocations_is_refused(self) -> None:
        with self.assertRaisesRegex(C.Refusal, r"^audit holds no static relocations: link it with --emit-relocs$"):
            self.check(sections(audit=False))

    def test_a_relocation_into_the_initializer_is_refused(self) -> None:
        with self.assertRaisesRegex(C.Refusal, rf"^1 references to {C.STACK_INIT} \(0x1400, 256 bytes\): "
                                               r"\.rela\.data relocation type 257 from table at 0x2008 in \.data$"):
            self.check(sections({"data": [(DATA + 8, 1, 0)]}))

    def test_an_exported_initializer_is_refused(self) -> None:
        with self.assertRaisesRegex(C.Refusal, rf"^1 references to .*: dynamic symbol {C.STACK_INIT} at 0x1400 in \.dynsym$"):
            self.check(sections({"text": [(INIT_LO + 8, 1, 0)]}, exported=C.STACK_INIT),
                       worker=sections(audit=False, exported=C.STACK_INIT))

    def test_a_branch_into_the_initializer_without_a_relocation_is_refused(self) -> None:
        branch = f"    1018:\tbl\t1400 <{C.STACK_INIT}>\n"
        with self.assertRaisesRegex(C.Refusal, rf"^1 references to .*: instruction `1018:\tbl\t1400 <{C.STACK_INIT}>` "
                                               r"at 0x1018 in \.text$"):
            self.check(disassembly=[*LINES, branch])

    def test_a_disassembly_without_instructions_is_refused(self) -> None:
        with self.assertRaisesRegex(C.Refusal, r"^the disassembly of worker holds no instruction$"):
            self.check(disassembly=LINES[:2])


Symbol = tuple[str, int, int, int, int]
# For the wrapped check: 1 and 2 wrappers, 3 the real function, 4 a wrapper referred to but not
# defined, 5 an ordinary function.
WRAPPERS: list[Symbol] = [("__wrap_open", C.STT_FUNC, 1, TEXT, 0x10), ("__wrap_signal", C.STT_FUNC, 1, TEXT + 0x10, 0x10),
                          ("__real_open", C.STT_FUNC, 0, 0, 0), ("__wrap_read", 0, 0, 0, 0),
                          ("caller", C.STT_FUNC, 1, TEXT + 0x20, 0x10)]


def wrapped_audit(text: Sequence[int], *, debug: Sequence[int] = (), eh: Sequence[int] = (),
                  wrappers: list[Symbol] = WRAPPERS, table: Sec | None = None) -> bytes:
    """An audit link whose code, debugging data and call-frame data each hold one relocation per
    listed symbol index, or whose code's relocations are `table`."""
    symtab, strtab = symbols(wrappers)

    def naming(at: int, indices: Sequence[int]) -> bytes:
        return relas([(at + 8 * i, symbol, 0) for i, symbol in enumerate(indices)])

    return image([Sec(".text", 1, 0x6, TEXT, b"\0" * 0x100), Sec(".eh_frame", 1, 0x2, EH, b"\0" * 0x40),
                  Sec(".rela.dyn", C.SHT_RELA, 0x2, 0x2b00, b"", entsize=24),
                  Sec(".debug_info", 1, 0, 0, b"\0" * 0x40), Sec(".symtab", C.SHT_SYMTAB, 0, 0, symtab, ".strtab", "", 24),
                  Sec(".strtab", 3, 0, 0, strtab),
                  table or Sec(".rela.text", C.SHT_RELA, 0x40, 0, naming(TEXT, text), ".symtab", ".text", 24),
                  Sec(".rela.debug_info", C.SHT_RELA, 0x40, 0, naming(0, debug), ".symtab", ".debug_info", 24),
                  Sec(".rela.eh_frame", C.SHT_RELA, 0x40, 0, naming(EH, eh), ".symtab", ".eh_frame", 24)])


def wrapped(text: Sequence[int], debug: Sequence[int] = (), eh: Sequence[int] = ()) -> str:
    return C.check_wrapped(C.Elf(wrapped_audit(text, debug=debug, eh=eh), "audit"), frozenset({"open", "signal"}))


class Wrapped(unittest.TestCase):
    def test_wrappers_named_from_code_pass(self) -> None:
        self.assertEqual(wrapped([1, 2, 1, 5, 3]),
                         "wrapped: each of the 2 wrappers takes calls (__wrap_open 2, __wrap_signal 1 relocations)")

    def test_an_undeclared_wrapper_is_refused_even_if_it_takes_calls(self) -> None:
        audit = C.Elf(wrapped_audit([1, 2]), "audit")
        with self.assertRaisesRegex(C.Refusal, r"missing wrappers \[\], unexpected wrappers \['__wrap_signal'\]"):
            C.check_wrapped(audit, frozenset({"open"}))

    def test_a_wrapper_no_code_names_is_refused(self) -> None:
        unnamed = r"^no relocation in the program's code or data names __wrap_signal, so its --wrap flag takes no call"
        for text, debug, eh in (([1, 5, 3], [], []), ([1], [2], []), ([1], [], [2])):
            with self.subTest(text=text, debug=debug, eh=eh), self.assertRaisesRegex(C.Refusal, unnamed):
                wrapped(text, debug, eh)
        with self.assertRaisesRegex(C.Refusal, r"names __wrap_open, __wrap_signal, so"):
            wrapped([5])

    def test_required_flags_and_final_elf_agree(self) -> None:
        for mode, required in (([], C.WORKER_CALLS), (["diag"], C.DIAG_CALLS)):
            with contextlib.redirect_stdout(io.StringIO()) as flags:
                self.assertEqual(C.main(["wraps", *mode]), 0)
            self.assertEqual(flags.getvalue().splitlines(), [f"-Wl,--wrap={n}" for n in sorted(required)])
            names = sorted(required)
            wrappers = [(f"__wrap_{n}", C.STT_FUNC, 1, TEXT + 4 * i, 4) for i, n in enumerate(names)]
            refs = list(range(1, len(names) + 1))
            def audit(entries: list[Symbol]) -> C.Elf:
                return C.Elf(wrapped_audit(refs, wrappers=entries), "audit")
            C.check_wrapped(audit(wrappers), required)
            for i, name in enumerate(names):
                # The ordinary function takes the call. All surviving wrappers have references.
                for replacement in (name, "__wrap_misspelled"):
                    entries = wrappers.copy()
                    entries[i] = (replacement, *wrappers[i][1:])
                    with self.subTest(mode=mode, name=name, replacement=replacement), self.assertRaisesRegex(
                            C.Refusal, f"missing wrappers .*__wrap_{name}"):
                        C.check_wrapped(audit(entries), required)

    def test_a_link_without_wrappers_is_refused(self) -> None:
        with self.assertRaisesRegex(C.Refusal, r"^audit defines no __wrap_ symbol$"):
            C.check_wrapped(C.Elf(wrapped_audit([1], wrappers=[("open_file", C.STT_FUNC, 1, TEXT, 0x10)]), "audit"))

    def test_a_malformed_relocation_table_is_refused(self) -> None:
        one = relas([(TEXT, 1, 0)])
        for table in (Sec(".rela.text", C.SHT_RELA, 0x40, 0, one, ".symtab", ".text", 16),
                      Sec(".rela.text", C.SHT_RELA, 0x40, 0, one, ".strtab", ".text", 24),
                      Sec(".rela.text", C.SHT_RELA, 0x40, 0, one, ".symtab", "", 24)):
            with self.subTest(table=table), \
                    self.assertRaisesRegex(C.Refusal, r"\.rela\.text is not a table of 24-byte relocations"):
                C.check_wrapped(C.Elf(wrapped_audit([], table=table), "audit"))


if __name__ == "__main__":
    unittest.main()

#!/usr/bin/env python3
"""The confined worker's link checks (build.sh), each read from what the linker resolved.

    check_link.py wraps [diag]
        One linker flag for each call that the worker (or diagnostic) must intercept.
    check_link.py members TRACE ARCHIVE OBJECT...
        The members of the runtime ARCHIVE that the link loaded, from lld's --trace output, against
        the objects' own definitions. The members the objects replace (a member that defines one of
        their symbols strongly) must be exactly REPLACED, the trace must load none of them, and a
        loaded member may define one of the objects' symbols only weakly, under the objects' strong
        definition.
    check_link.py wrapped AUDIT [diag]
        The link defines exactly the required wrappers. A relocation in its code or data names each.
    check_link.py references BINARY AUDIT
        Every resolved reference to the stock stack-overflow initializer. AUDIT is the worker's
        link with --emit-relocs, and BINARY that link with its static relocations removed, so
        every byte their loadable segments map must be identical, but for the ELF header's
        section-table fields, which the loader does not read. A reference is a
        relocation whose symbol or referenced address lies in the initializer, a dynamic symbol
        there, or an instruction whose disassembled target lies there (a branch or address the
        assembler resolved without a relocation). Only the initializer's own code, its call-frame
        data and debugging sections may refer to it. AUDIT must hold static relocations, and the
        disassembly of BINARY at least one instruction, so that neither reading passes empty.

Each refusal names what it found and exits 1.
"""

from __future__ import annotations

import mmap
import os
import re
import selectors
import struct
import subprocess
import sys
import time
from array import array
from collections.abc import Iterable, Iterator, Sequence
from contextlib import contextmanager
from dataclasses import dataclass
from pathlib import Path

# The runtime members whose symbols the worker's C defines instead, so that the linker never loads
# them: mimalloc's translation unit (alloc.c, with runtime.c's mi_new_n) and the runtime module's
# initializer, which would set up stack-overflow signals and libuv (runtime.c).
REPLACED = frozenset({"init_module.cpp.o", "mimalloc.cpp.o"})
# Linked for `stack_guard`, which thread.cpp needs; its sigaltstack and sigaction are outside the
# filter, so nothing may refer to it.
STACK_INIT = "_ZN4lean25initialize_stack_overflowEv"
# Call-frame data: the unwind table, its index and the exception tables it points to. The unwinder
# reads an entry only for a frame of the function it describes, so a reference from here is not a
# call.
CALL_FRAME = frozenset({".eh_frame", ".eh_frame_hdr", ".gcc_except_table"})
SHOWN = 20
# The ELF header's section-table fields, as byte ranges: e_shoff, and e_shentsize, e_shnum and
# e_shstrndx. The loader reads none of them, and removing the static relocations changes them.
SECTION_TABLE_FIELDS = ((0x28, 0x30), (0x3A, 0x40))
CHUNK = 1 << 24

SHF_ALLOC = 0x2
PT_LOAD = 1
SHT_SYMTAB, SHT_RELA, SHT_NOBITS, SHT_REL, SHT_DYNSYM = 2, 4, 8, 9, 11
STT_OBJECT, STT_FUNC, STT_SECTION = 1, 2, 3
EHDR = struct.Struct("<16sHHIQQQIHHHHHH")
PHDR = struct.Struct("<IIQQQQQQ")
SHDR = struct.Struct("<IIQQQQIIQQ")
SYM = struct.Struct("<IBBHQQ")
RELA = struct.Struct("<QQq")


class Refusal(Exception):
    """A link the checks refuse; the message names what was found."""


def run(argv: Sequence[str]) -> str:
    """Run a subprocess (`nm`, etc.) with a 30-min timeout.

    Return stdout on success, raise Refusal on nonzero exit, and propagate TimeoutExpired on timeout.
    """
    result = subprocess.run(list(argv), capture_output=True, text=True, timeout=1800)
    if result.returncode:
        raise Refusal(f"{argv[0]} exited {result.returncode}: {result.stderr.strip()[:500]}")
    return result.stdout


# --- Symbol definitions (nm -A -g --defined-only) ---

@dataclass(frozen=True)
class Definition:
    file: str  # an object's path, or `ARCHIVE:MEMBER`
    name: str
    weak: bool


def parse_nm(text: str) -> list[Definition]:
    """GNU nm's `-A -g --defined-only` lines: `FILE:ADDRESS KIND NAME`, FILE being `ARCHIVE:MEMBER`
    for an archive's member."""
    definitions = []
    for line in text.splitlines():
        if not line.strip():
            continue
        fields = line.rsplit(None, 2)
        if len(fields) != 3:
            raise Refusal(f"unrecognized nm line: {line!r}")
        prefix, kind, name = fields
        file, colon, address = prefix.rpartition(":")
        if not colon or not file or not re.fullmatch(r"[0-9a-f]+", address) or len(kind) != 1 or kind in "Uwv":
            raise Refusal(f"unrecognized nm line: {line!r}")
        definitions.append(Definition(file, name, kind in "WV"))
    return definitions


def definitions_of(paths: Sequence[str]) -> list[Definition]:
    """Run `nm -A -g --defined-only` over `paths` and parse the resulting definitions."""
    return parse_nm(run(["nm", "-A", "-g", "--defined-only", *paths]))


# Calls that must resolve to the worker's implementations. The diagnostic link additionally
# intercepts filter installation and records task and thread creation.
WORKER_CALLS = frozenset({"getrlimit", "signal", "sysconf", "lean_io_get_random_bytes", "open",
                          "__fxstat", "read", "lseek", "mmap", "munmap", "close"})
DIAG_CALLS = WORKER_CALLS | {"arta_seal", "lean_task_map_core", "lean_task_bind_core",
                             "lean_task_spawn_core", "pthread_create"}


# --- Archive members (lld --trace) ---

def traced_inputs(trace: str) -> tuple[set[str], dict[str, set[str]]]:
    """The files and the archive members, by archive, that lld's --trace output lists, with every
    path made real."""
    files: set[str] = set()
    members: dict[str, set[str]] = {}
    for line in trace.splitlines():
        if not line.strip():
            continue
        member = re.fullmatch(r"(.+\.a)\(([^()]+)\)", line)
        if member:
            members.setdefault(os.path.realpath(member[1]), set()).add(member[2])
        else:
            files.add(os.path.realpath(line))
    return files, members


def check_members(trace: str, archive: str, archive_definitions: Iterable[Definition],
                  objects: Sequence[str], object_definitions: Iterable[Definition]) -> str:
    """Verify `lld --trace` loaded every object, dropped `REPLACED`, and kept no strong clashes."""
    files, members = traced_inputs(trace)
    problems = [f"the trace does not load {path}" for path in objects if os.path.realpath(path) not in files]
    loaded = members.get(os.path.realpath(archive), set())
    if not loaded:
        problems.append(f"the trace loads no member of {archive}")
    own: dict[str, bool] = {}  # name -> weak, over every object
    for d in object_definitions:
        own[d.name] = own.get(d.name, True) and d.weak
    by_member: dict[str, dict[str, bool]] = {}
    for d in archive_definitions:
        _, colon, member = d.file.rpartition(":")
        if not colon:
            raise Refusal(f"an archive definition without a member: {d}")
        by_member.setdefault(member, {})[d.name] = d.weak
    replaced = {m for m, names in by_member.items() if any(n in own and not weak for n, weak in names.items())}
    if replaced != REPLACED:
        problems.append(f"the objects replace {sorted(replaced)}, not {sorted(REPLACED)}")
    name = os.path.basename(archive)
    problems += [f"{name}({m}) is linked, though the worker replaces it" for m in sorted(REPLACED & loaded)]
    overridden = []
    for m in sorted(loaded):
        for symbol, weak in sorted(by_member.get(m, {}).items()):
            if symbol not in own:
                continue
            if weak and not own[symbol]:
                overridden.append(f"{m} {symbol}")
            else:
                problems.append(f"{name}({m}) defines {symbol} {'weakly' if weak else 'strongly'}, and the "
                                f"objects define it {'weakly' if own[symbol] else 'strongly'}")
    if problems:
        raise Refusal("; ".join(problems))
    return (f"members: {len(loaded)} of {name}'s members linked; replaced and absent: "
            f"{', '.join(sorted(REPLACED))}; weak runtime definitions under the worker's: "
            f"{', '.join(overridden) or 'none'}")


# --- ELF (references) ---

@dataclass(frozen=True)
class Section:
    index: int
    name: str
    type: int
    flags: int
    addr: int
    offset: int
    size: int
    link: int
    info: int
    align: int
    entsize: int

    @property
    def allocated(self) -> bool:
        return bool(self.flags & SHF_ALLOC)


@dataclass(frozen=True)
class SymbolTable:
    """One symbol table, column by column: entry i is names[i] (the name's file offset), kinds[i]
    (STT_*), sections[i], values[i] and sizes[i]."""
    names: array[int]
    kinds: bytes
    sections: array[int]
    values: array[int]
    sizes: array[int]


class Elf:
    """A little-endian ELF64 file's header, section table and symbol tables, read in place."""

    def __init__(self, data: bytes | mmap.mmap, label: str) -> None:
        if len(data) < EHDR.size or data[:6] != b"\x7fELF\x02\x01":
            raise Refusal(f"{label}: not a little-endian ELF64 file")
        (_, _, _, _, _, self.phoff, shoff, _, _, self.phentsize, self.phnum,
         shentsize, shnum, shstrndx) = EHDR.unpack_from(data, 0)
        if shentsize != SHDR.size or not 0 < shnum < 0xff00 or shstrndx >= shnum:
            raise Refusal(f"{label}: unsupported section header table")
        self.data, self.label = data, label
        self.tables: dict[int, SymbolTable] = {}  # by section index, filled as they are read
        rows = [SHDR.unpack_from(data, shoff + i * SHDR.size) for i in range(shnum)]
        names = rows[shstrndx][4]
        self.sections = [Section(i, self.string(names + row[0]), *row[1:]) for i, row in enumerate(rows)]
        for section in self.sections:
            if section.type != SHT_NOBITS and section.offset + section.size > len(data):
                raise Refusal(f"{label}: {section.name} lies outside the file")

    def string(self, at: int) -> str:
        end = self.data.find(b"\0", at)
        if end < 0:
            raise Refusal(f"{self.label}: unterminated string at {at:#x}")
        return bytes(self.data[at:end]).decode("utf-8", "replace")

    def contents(self, section: Section) -> bytes:
        return b"" if section.type == SHT_NOBITS else bytes(self.data[section.offset:section.offset + section.size])

    def program_headers(self) -> list[tuple[int, ...]]:
        if self.phnum and self.phentsize != PHDR.size:
            raise Refusal(f"{self.label}: program headers of {self.phentsize} bytes")
        return [PHDR.unpack_from(self.data, self.phoff + i * PHDR.size) for i in range(self.phnum)]

    def symbols(self, table: Section) -> SymbolTable:
        if table.index not in self.tables:
            if table.type not in (SHT_SYMTAB, SHT_DYNSYM) or table.entsize != SYM.size:
                raise Refusal(f"{self.label}: {table.name} is not a symbol table of {SYM.size}-byte entries")
            strings = self.sections[table.link].offset
            names, kinds, sections, values, sizes = array("Q"), bytearray(), array("H"), array("Q"), array("Q")
            for name, info, _, index, value, size in SYM.iter_unpack(self.contents(table)):
                names.append(strings + name)
                kinds.append(info & 0xf)
                sections.append(index)
                values.append(value)
                sizes.append(size)
            self.tables[table.index] = SymbolTable(names, bytes(kinds), sections, values, sizes)
        return self.tables[table.index]

    def named(self, table: Section, name: str) -> list[int]:
        """The indices of the entries called `name`."""
        wanted = name.encode() + b"\0"
        names = self.symbols(table).names
        return [i for i, at in enumerate(names) if self.data[at:at + len(wanted)] == wanted]

    def section(self, name: str) -> Section:
        found = [s for s in self.sections if s.name == name]
        if len(found) != 1:
            raise Refusal(f"{self.label}: {len(found)} sections named {name}")
        return found[0]

    def containing(self, address: int) -> Section | None:
        for section in self.sections:
            if section.allocated and section.addr <= address < section.addr + section.size:
                return section
        return None

    def symbol_at(self, address: int) -> str:
        """The name of the function or data object whose bytes hold `address`, for a refusal's message."""
        for table in self.sections:
            if table.type in (SHT_SYMTAB, SHT_DYNSYM):
                t = self.symbols(table)
                for i, value in enumerate(t.values):
                    if t.kinds[i] in (STT_OBJECT, STT_FUNC) and t.sections[i] and value <= address < value + t.sizes[i]:
                        return self.string(t.names[i])
        return "no symbol"


def header_without_section_table(elf: Elf) -> bytes:
    """Return the 64-byte ELF header with section-table fields zeroed for image comparison."""
    header = bytearray(elf.data[:EHDR.size])
    for lo, hi in SECTION_TABLE_FIELDS:
        header[lo:hi] = bytes(hi - lo)
    return bytes(header)


def first_difference(a: bytes | mmap.mmap, b: bytes | mmap.mmap, lo: int, hi: int) -> int | None:
    """The first offset in [lo, hi) at which a and b differ, if any."""
    for at in range(lo, hi, CHUNK):
        end = min(hi, at + CHUNK)
        if a[at:end] != b[at:end]:
            while end - at > 1:
                middle = (at + end) // 2
                if a[at:middle] != b[at:middle]:
                    end = middle
                else:
                    at = middle
            return at
    return None


def placement(elf: Elf) -> list[tuple[str, int, int, int, int]]:
    """Return `(name, type, flags, addr, size)` for all `SHF_ALLOC` sections in order."""
    return [(s.name, s.type, s.flags, s.addr, s.size) for s in elf.sections if s.allocated]


def differing_image(production: Elf, audit: Elf) -> list[str]:
    """Where the audit link's loaded image differs from the production binary's: the ELF header
    but for its section-table fields, the program headers, and every other byte a PT_LOAD segment
    maps; and the allocated sections' names, order, types, flags, addresses and sizes, which place
    what the audit's relocations describe. A section's entsize is no part of the image: GNU objcopy
    sets the init and fini arrays' to 8, where lld writes 0."""
    differences = [] if header_without_section_table(production) == header_without_section_table(audit) else ["ELF header"]
    headers = production.program_headers()
    if headers != audit.program_headers():
        return differences + ["program headers"]
    for p_type, _, offset, vaddr, _, filesz, _, _ in headers:
        if p_type != PT_LOAD:
            continue
        if offset + filesz > min(len(production.data), len(audit.data)):
            differences.append(f"the segment at {vaddr:#x} lies outside the file")
            continue
        first = first_difference(production.data, audit.data, max(offset, EHDR.size), offset + filesz)
        if first is not None:
            address = vaddr + first - offset
            section = production.containing(address) or audit.containing(address)
            differences.append(f"the segment at {vaddr:#x}, from file offset {first:#x} "
                               f"({section.name if section else 'no section'})")
    if placement(production) != placement(audit):
        differences.append("the allocated sections")
    return differences


def initializer_range(elf: Elf) -> tuple[int, int]:
    """Return the `[lo, hi)` virtual address range of `STACK_INIT` from `.symtab`."""
    table = elf.section(".symtab")
    t = elf.symbols(table)
    entries = {(t.values[i], t.sizes[i]) for i in elf.named(table, STACK_INIT) if t.sections[i]}
    if len(entries) != 1 or next(iter(entries))[1] == 0:
        raise Refusal(f"{elf.label}: cannot place {STACK_INIT} (symbol entries {sorted(entries)})")
    value, size = entries.pop()
    return value, value + size


@dataclass(frozen=True)
class Reference:
    section: str
    location: int
    what: str

    def __str__(self) -> str:
        return f"{self.what} at {self.location:#x} in {self.section}"


def relocation_references(elf: Elf, lo: int, hi: int) -> tuple[int, int, list[Reference]]:
    """(relocations read, references explained, unexplained references): every RELA entry whose
    symbol, or referenced address (symbol plus addend), lies in [lo, hi)."""
    read, explained, unexplained = 0, 0, []
    for rela in elf.sections:
        if rela.type == SHT_REL:
            raise Refusal(f"{elf.label}: {rela.name} holds REL relocations, whose addends this check does not read")
        if rela.type != SHT_RELA:
            continue
        if rela.entsize != RELA.size:
            raise Refusal(f"{elf.label}: {rela.name} has entries of {rela.entsize} bytes")
        table = elf.symbols(elf.sections[rela.link]) if rela.link else None
        count = len(table.values) if table else 0
        target = elf.sections[rela.info] if rela.info else None
        for offset, info, addend in RELA.iter_unpack(elf.contents(rela)):
            read += 1
            index = info >> 32
            if index and (table is None or index >= count):
                raise Refusal(f"{elf.label}: {rela.name} names symbol {index} of {count}")
            value, kind = (table.values[index], table.kinds[index]) if index and table else (0, 0)
            if not (lo <= value + addend < hi or (index and kind != STT_SECTION and lo <= value < hi)):
                continue
            # A static relocation applies to its section; a dynamic one to whatever section holds it.
            where = target if target is not None else elf.containing(offset)
            if where is None:
                unexplained.append(Reference("no section", offset, f"{rela.name} relocation type {info & 0xffffffff}"))
            elif not where.allocated or where.name in CALL_FRAME or lo <= offset < hi:
                explained += 1
            else:
                unexplained.append(Reference(where.name, offset, f"{rela.name} relocation type {info & 0xffffffff}"
                                             f" from {elf.symbol_at(offset)}"))
    return read, explained, unexplained


def exported(elf: Elf, lo: int, hi: int) -> list[Reference]:
    """Dynamic symbols defined in [lo, hi): names a dynamic lookup would resolve to it."""
    found = []
    for table in elf.sections:
        if table.type == SHT_DYNSYM:
            t = elf.symbols(table)
            found += [Reference(table.name, value, f"dynamic symbol {elf.string(t.names[i])}")
                      for i, value in enumerate(t.values) if t.sections[i] and lo <= value < hi]
    return found


INSTRUCTION = re.compile(r"\s+([0-9a-f]+):\t")
TARGET = re.compile(r"\b([0-9a-f]+) <")


def branch_references(lines: Iterable[str], lo: int, hi: int) -> tuple[int, list[Reference]]:
    """(instructions read, instructions outside [lo, hi) whose disassembled target lies in it), from
    `objdump -d --no-show-raw-insn` lines: objdump names the target of each direct branch and
    PC-relative address, whether or not a relocation made it."""
    count, found = 0, []
    for line in lines:
        instruction = INSTRUCTION.match(line)
        if not instruction:
            continue
        count += 1
        if " <" not in line:
            continue
        address = int(instruction[1], 16)
        if lo <= address < hi:
            continue
        for target in TARGET.finditer(line, instruction.end()):
            if lo <= int(target[1], 16) < hi:
                found.append(Reference(".text", address, f"instruction `{line.strip()}`"))
    return count, found


OBJDUMP_SECONDS = 1800


def objdump_lines(binary: str) -> Iterator[str]:
    """Stream complete lines with one deadline for both output and exit."""
    deadline = time.monotonic() + OBJDUMP_SECONDS
    with subprocess.Popen(["objdump", "-d", "--no-show-raw-insn", binary], stdout=subprocess.PIPE) as process:
        assert process.stdout is not None
        try:
            with selectors.DefaultSelector() as selector:
                selector.register(process.stdout, selectors.EVENT_READ)
                pending = bytearray()
                while True:
                    left = deadline - time.monotonic()
                    if left <= 0 or not selector.select(left):
                        raise subprocess.TimeoutExpired(process.args, OBJDUMP_SECONDS)
                    # A readable pipe may contain only part of a line. Read once, then poll again.
                    block = os.read(process.stdout.fileno(), 64 * 1024)
                    if not block:
                        break
                    lines = block.split(b"\n")
                    pending.extend(lines[0])
                    if len(lines) > 1:
                        yield pending.decode() + "\n"
                        for line in lines[1:-1]:
                            yield line.decode() + "\n"
                        pending = bytearray(lines[-1])
                if pending:
                    yield pending.decode()
            code = process.wait(timeout=max(0, deadline - time.monotonic()))
        except subprocess.TimeoutExpired:
            raise Refusal(f"objdump timed out on {binary}") from None
        finally:
            if process.poll() is None:
                process.kill()  # Popen's context manager reaps it, including on early iterator close.
    if code:
        raise Refusal(f"objdump exited {code} on {binary}")


def check_references(production: Elf, audited: Elf, disassembly: Iterable[str]) -> str:
    """The references argument, from the worker's image, its audit link and the worker's
    disassembly (objdump's lines)."""
    differences = differing_image(production, audited)
    if differences:
        raise Refusal(f"the audit link's image differs from the worker's: {', '.join(differences)}")
    lo, hi = initializer_range(audited)
    read, explained, unexplained = relocation_references(audited, lo, hi)
    static = sum(1 for s in audited.sections if s.type == SHT_RELA and not s.allocated)
    if not static:
        raise Refusal(f"{audited.label} holds no static relocations: link it with --emit-relocs")
    unexplained += exported(audited, lo, hi)
    instructions, branches = branch_references(disassembly, lo, hi)
    if not instructions:
        raise Refusal(f"the disassembly of {production.label} holds no instruction")
    problems = unexplained + branches
    if problems:
        shown = "; ".join(map(str, problems[:SHOWN]))
        more = f"; and {len(problems) - SHOWN} more" if len(problems) > SHOWN else ""
        raise Refusal(f"{len(problems)} references to {STACK_INIT} ({lo:#x}, {hi - lo} bytes): {shown}{more}")
    return (f"references: {read} relocations ({static} static sections) and {instructions} instructions read; "
            f"{STACK_INIT} at {lo:#x} ({hi - lo} bytes) is referred to only by its own code, "
            f"its call-frame data and debugging data ({explained} relocations)")


# --- Wrappers (the audit link) ---

WRAP = b"__wrap_"


def wrapper_references(elf: Elf) -> dict[str, int]:
    """Each `__wrap_` symbol the link defines, of any kind, with the number of
    static relocations that name it and apply to the program's code or data, not to its call-frame
    or debugging data."""
    table = elf.section(".symtab")
    t = elf.symbols(table)
    wrappers = {i: elf.string(at) for i, at in enumerate(t.names) if t.sections[i] and elf.data[at:at + len(WRAP)] == WRAP}
    counts = dict.fromkeys(wrappers.values(), 0)
    for rela in elf.sections:
        if rela.type != SHT_RELA or rela.allocated:
            continue
        if rela.entsize != RELA.size or rela.link != table.index or not 0 < rela.info < len(elf.sections):
            raise Refusal(f"{elf.label}: {rela.name} is not a table of {RELA.size}-byte relocations against "
                          f"{table.name} for one of its sections")
        target = elf.sections[rela.info]
        if not target.allocated or target.name in CALL_FRAME:
            continue
        for _, info, _ in RELA.iter_unpack(elf.contents(rela)):
            name = wrappers.get(info >> 32)
            if name is not None:
                counts[name] += 1
    return counts


def check_wrapped(elf: Elf, calls: frozenset[str] = WORKER_CALLS) -> str:
    """Confirm `elf` defines `__wrap_<call>` for `calls`, each referenced by at least one reloc."""
    counts = wrapper_references(elf)
    if not counts:
        raise Refusal(f"{elf.label} defines no __wrap_ symbol")
    required = {f"__wrap_{name}" for name in calls}
    if required != counts.keys():
        raise Refusal(f"{elf.label}: missing wrappers {sorted(required - counts.keys())}, "
                      f"unexpected wrappers {sorted(counts.keys() - required)}")
    unnamed = sorted(name for name, n in counts.items() if not n)
    if unnamed:
        raise Refusal(f"no relocation in the program's code or data names {', '.join(unnamed)}, so its --wrap "
                      f"flag takes no call: is the wrapper misspelled?")
    return (f"wrapped: each of the {len(counts)} wrappers takes calls ("
            + ", ".join(f"{name} {n}" for name, n in sorted(counts.items())) + " relocations)")


@contextmanager
def mapped(path: str) -> Iterator[mmap.mmap]:
    """Memory-map `path` read-only for in-place ELF inspection."""
    with open(path, "rb") as f, mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as data:
        yield data


def main(argv: Sequence[str]) -> int:
    """CLI dispatcher for `wraps`, `members`, `wrapped`, and `references` link checks."""
    try:
        match list(argv):
            case ["wraps", *mode] if mode in ([], ["diag"]):
                for name in sorted(DIAG_CALLS if mode else WORKER_CALLS):
                    print(f"-Wl,--wrap={name}")
            case ["members", trace, archive, *objects] if objects:
                print(check_members(Path(trace).read_text(encoding="utf-8"), archive, definitions_of([archive]),
                                    objects, definitions_of(objects)))
            case ["wrapped", audit, *mode] if mode in ([], ["diag"]):
                with mapped(audit) as data:
                    print(check_wrapped(Elf(data, audit), DIAG_CALLS if mode else WORKER_CALLS))
            case ["references", binary, audit]:
                with mapped(binary) as worker, mapped(audit) as audited:
                    print(check_references(Elf(worker, binary), Elf(audited, audit), objdump_lines(binary)))
            case _:
                sys.stderr.write(__doc__ or "")
                return 64
    except Refusal as refusal:
        print(f"check_link.py: {refusal}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

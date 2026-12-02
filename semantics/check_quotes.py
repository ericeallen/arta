#!/usr/bin/env python3
"""Check the quotations and Lean declaration links in the semantics README.

A section body starts immediately after its heading line and ends immediately
before the next heading (or at EOF). This includes the separating blank lines.
The README supplies its own headings so that they can link to declarations.
"""

from __future__ import annotations

import argparse
import re
import sys
from dataclasses import dataclass
from pathlib import Path
from urllib.parse import urlsplit

PRINTED_PAGES = ("rules.md", "host.md", "syntax.md", "definitions.md")
REFERENCE_FOOTER = b"<!-- Links used in the printed quotations -->"
REFERENCE_DEFINITION = re.compile(r" {0,3}\[([^\[\]\s]+)\]:[ \t]+(\S+)[ \t]*")
REFERENCE_LINK = re.compile(rb"\[[^\[\]\r\n]+\]\[([^\[\]\s]+)\]")
LEAN_LINK = re.compile(
    r"\[([^\[\]\n]+)\]\(\.\./metatheory/(Arta/[\w/]+\.lean)#([^)]*)\)"
)
LEAN_DECLARATION = re.compile(
    r"^\s*(?:structure |inductive |def |theorem |\|\s*)(\w+)\b|^\s+(\w+)\s*:"
)


@dataclass(frozen=True)
class Quotation:
    section: str
    start: int  # First body line, zero-based.
    end: int  # End marker, excluded from the body.
    body: bytes


@dataclass(frozen=True)
class ReferenceDefinitions:
    start: int
    actual: dict[str, str]
    expected: dict[str, str]


def read_definitions(path: Path, content: bytes) -> dict[str, str]:
    definitions: dict[str, str] = {}
    for line in content.decode("utf-8").splitlines():
        if not line.strip():
            continue
        match = REFERENCE_DEFINITION.fullmatch(line)
        if match is None:
            raise ValueError(f"{path}: expected a reference definition, found {line!r}")
        label, target = match.groups()
        label = label.casefold()
        if label in definitions:
            raise ValueError(f"{path}: duplicate reference definition [{label}]")
        definitions[label] = target
    return definitions


def source_sections(path: Path) -> tuple[dict[str, bytes], dict[str, str]]:
    parts = re.split(rb"^#{1,3} ([^\r\n]+)\r?\n", path.read_bytes(), flags=re.MULTILINE)
    if len(parts) == 1:
        raise ValueError(f"{path}: missing generated Markdown heading")
    references = read_definitions(path, parts[0])
    sections: dict[str, bytes] = {}
    for title, body in zip(parts[1::2], parts[2::2], strict=True):
        key = f"generated/{path.name}#{title.decode('utf-8')}"
        if key in sections:
            raise ValueError(f"{path}: repeated heading {key}")
        if body and not body.endswith(b"\n"):
            raise ValueError(
                f"{path}: {key} needs a final newline before its end marker"
            )
        # Only the prose between the printer's fenced listings contains navigation.
        for prose in re.split(rb"^```[^\r\n]*\r?$", body, flags=re.MULTILINE)[::2]:
            prose = re.sub(rb"(`+).*?\1", b"code", prose)
            for match in REFERENCE_LINK.finditer(prose):
                label = match[1].decode("utf-8")
                if label.casefold() not in references:
                    raise ValueError(f"{key}: undefined reference [{label}]")
        sections[key] = body
    return sections, references


def read_quotations(
    document: Path, generated: Path
) -> tuple[list[bytes], list[Quotation], ReferenceDefinitions]:
    """Locate every source section exactly once, leaving the document untouched."""
    sections: dict[str, bytes] = {}
    expected: dict[str, str] = {}
    for name in PRINTED_PAGES:
        page, definitions = source_sections(generated / name)
        sections.update(page)
        for label, target in definitions.items():
            if not (urlsplit(target).scheme or target.startswith("/")):
                if target.startswith("#"):
                    target = name + target
                target = "../metatheory/generated/" + target
            if label in expected and expected[label] != target:
                raise ValueError(
                    f"{generated / name}: conflicting targets for [{label}]"
                )
            expected[label] = target
    quotations: list[Quotation] = []
    seen: set[str] = set()
    current: str | None = None
    lines = document.read_bytes().splitlines(keepends=True)
    footer: int | None = None
    start = 0
    for index, line in enumerate(lines):
        if line.rstrip(b"\r\n") == REFERENCE_FOOTER:
            if current is not None or footer is not None:
                raise ValueError(
                    f"{document}:{index + 1}: misplaced reference definitions"
                )
            footer = index + 1
        elif line.startswith(b"<!-- BEGIN GENERATED"):
            match = re.fullmatch(rb"<!-- BEGIN GENERATED ([^<>\r\n]+) -->\r?\n", line)
            if current is not None or footer is not None or match is None:
                raise ValueError(
                    f"{document}:{index + 1}: nested or malformed start marker"
                )
            current = match[1].decode("utf-8")
            if current not in sections:
                raise ValueError(
                    f"{document}:{index + 1}: source has no section {current}"
                )
            if current in seen:
                raise ValueError(f"{document}:{index + 1}: repeated section {current}")
            start = index + 1
        elif line.startswith(b"<!-- END GENERATED"):
            if current is None or line.rstrip(b"\r\n") != b"<!-- END GENERATED -->":
                raise ValueError(
                    f"{document}:{index + 1}: unmatched or malformed end marker"
                )
            quotations.append(Quotation(current, start, index, sections[current]))
            seen.add(current)
            current = None
    if current is not None:
        raise ValueError(f"{document}:{start}: missing end marker for {current}")
    missing = sections.keys() - seen
    if missing:
        raise ValueError(
            f"{document}: missing {len(missing)} sections, including {min(missing)}"
        )
    if footer is None:
        if expected:
            raise ValueError(f"{document}: missing footer for printed references")
        footer = len(lines)
    for line in lines[:footer]:
        definition = REFERENCE_DEFINITION.fullmatch(line.decode("utf-8").rstrip("\r\n"))
        if definition and definition[1].casefold() in expected:
            raise ValueError(
                f"{document}: [{definition[1]}] is defined before the reference footer"
            )
    actual = read_definitions(document, b"".join(lines[footer:]))
    return lines, quotations, ReferenceDefinitions(footer, actual, expected)


def check_quotations(document: Path, generated: Path) -> int:
    lines, quotations, definitions = read_quotations(document, generated)
    for quote in quotations:
        if b"".join(lines[quote.start : quote.end]) != quote.body:
            raise ValueError(
                f"{document}:{quote.start + 1}: block differs from {quote.section}"
            )
    for label in sorted(definitions.expected.keys() | definitions.actual.keys()):
        expected = definitions.expected.get(label)
        actual = definitions.actual.get(label)
        if actual != expected:
            raise ValueError(
                f"{document}: [{label}] should target {expected!r}, found {actual!r}"
            )
    return len(quotations)


def check_lean_links(document: Path, metatheory: Path) -> int:
    links = LEAN_LINK.findall(document.read_text(encoding="utf-8"))
    if not links:
        raise ValueError(f"{document}: no Lean declaration links found")
    sources = {
        path: (metatheory / path).read_text(encoding="utf-8").splitlines()
        for path in {path for _, path, _ in links}
    }
    for label, path, anchor in links:
        line = re.fullmatch(r"L([1-9][0-9]*)", anchor)
        if line is None or int(line[1]) > len(sources[path]):
            raise ValueError(
                f"{document}: {label} links to an invalid line at {path}#{anchor}"
            )
        # The figures use O-Just for O_Just and Rd-written for Reading.written.
        name = label.strip("`").removeprefix("Rd-").replace("-", "_").split(".")[-1]
        target = sources[path][int(line[1]) - 1]
        declaration = LEAN_DECLARATION.match(target)
        if declaration is None or name not in declaration.groups():
            raise ValueError(
                f"{document}: {path}#{anchor} should declare {name}, found {target!r}"
            )
    return len(links)


def main() -> int:
    document = Path(__file__).resolve().with_name("README.md")
    parser = argparse.ArgumentParser(
        description="Check the printed quotations and Lean line links."
    )
    parser.add_argument(
        "--metatheory",
        type=Path,
        default=document.parent.parent / "metatheory",
        help="metatheory directory (default: ../metatheory beside semantics)",
    )
    metatheory: Path = parser.parse_args().metatheory
    try:
        count = check_quotations(document, metatheory / "generated")
        links = check_lean_links(document, metatheory)
    except (OSError, ValueError) as error:
        print(error, file=sys.stderr)
        return 1
    print(f"All {count} quotations match the printed sections byte for byte.")
    print(f"All {links} Lean line links land on their named declarations.")
    return 0


if __name__ == "__main__":
    sys.exit(main())

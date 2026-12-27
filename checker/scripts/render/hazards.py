"""The characters that no text may hold (Trojan source guard).

Pure Python standard library (zero Lean, Lake, Mathlib, or checker imports), matching
`displayHazard?` and `ignorableCodePoints` in `ArtaCli.lean` and shared by `arta_render.py`,
`render/site.py` and `render/provenance.py`.
"""
from __future__ import annotations

from typing import Final

BIDI_CONTROLS: Final = frozenset((0x061C, 0x200E, 0x200F, *range(0x202A, 0x202F),
                                  *range(0x2066, 0x206A)))
# The default-ignorable code points of Unicode 16.0.0, which no display shows, as the first and the last
# of each range. Python's `unicodedata` does not have this property.
IGNORABLE: Final = (
    (0x00AD, 0x00AD), (0x034F, 0x034F), (0x061C, 0x061C), (0x115F, 0x1160), (0x17B4, 0x17B5),
    (0x180B, 0x180F), (0x200B, 0x200F), (0x202A, 0x202E), (0x2060, 0x206F), (0x3164, 0x3164),
    (0xFE00, 0xFE0F), (0xFEFF, 0xFEFF), (0xFFA0, 0xFFA0), (0xFFF0, 0xFFF8), (0x1BCA0, 0x1BCA3),
    (0x1D173, 0x1D17A), (0xE0000, 0xE0FFF))


class HiddenText(ValueError):
    """A text holds characters that can make its page display otherwise than Lean reads it."""


def hazard_kind(char: str) -> str | None:
    """What `char` is, if no text may hold it, since it can make a page display otherwise than Lean reads
    its source."""
    code = ord(char)
    if code in BIDI_CONTROLS:
        return "a bidirectional control"
    if code in (0x2028, 0x2029):
        return "a line or paragraph separator"
    if char == "\r":
        return "a carriage return that stands alone"
    if (code < 0x20 and char not in "\t\n") or 0x7F <= code <= 0x9F:
        return "a control character"
    if any(first <= code <= last for first, last in IGNORABLE):
        return "an invisible character"
    return None


def display_hazards(text: str) -> list[str]:
    """Each character of `text` that no text may hold, where `arta check` names it: `line 4: U+202E, a
    bidirectional control, at column 41`. A carriage return before a line feed is one with it, and a byte
    order mark that begins the text is not part of it."""
    found: list[str] = []
    for number, line in enumerate(text.replace("\r\n", "\n").split("\n"), 1):
        for column, char in enumerate(line, 1):
            kind = hazard_kind(char)
            if kind is not None and (number, column, char) != (1, 1, "\ufeff"):
                found.append(f"line {number}: U+{ord(char):04X}, {kind}, at column {column}")
    return found

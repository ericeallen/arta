"""Read justification slots and erase them for the bundle comparison."""
from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class Slot:
    first: int
    end: int
    text: str
    indentation: str


def justification_slots(text: str) -> tuple[Slot, ...]:
    """The documented line layout; these six inputs have no inline slots/comments."""
    lines = text.splitlines(keepends=True)
    result: list[Slot] = []
    position = 0
    while position < len(lines):
        line = lines[position]
        if not line.lstrip().startswith(":="):
            position += 1
            continue
        first = position
        indentation = line[:len(line) - len(line.lstrip())]
        position += 1
        while position < len(lines):
            following = lines[position]
            if following.strip() and len(following) - len(following.lstrip()) <= len(indentation):
                break
            position += 1
        result.append(Slot(first, position, "".join(lines[first:position]), indentation))
    return tuple(result)


def erasure(text: str) -> str:
    """Retain every byte outside a justification slot, including the heading."""
    lines = text.splitlines(keepends=True)
    excluded = frozenset(index for slot in justification_slots(text)
                         for index in range(slot.first, slot.end))
    return "".join(line for index, line in enumerate(lines) if index not in excluded)

"""Public X-2 inventory and result formats shared with the private regression suite."""

from __future__ import annotations

import csv
from dataclasses import dataclass
from enum import StrEnum
from io import StringIO
from pathlib import Path
import re
from typing import TextIO


class Verdict(StrEnum):
    PASSED = "passed"
    PARTIAL = "partial"
    PENDING = "pending"
    FAILED = "failed"


VERDICTS = tuple(Verdict)


def rows(path: Path) -> list[dict[str, str]]:
    with path.open(encoding="utf-8", newline="") as stream:
        return read_rows(stream, path)


def read_rows(stream: TextIO, path: Path) -> list[dict[str, str]]:
    reader = csv.DictReader(stream, delimiter="\t", strict=True)
    result = list(reader)
    if not result or not reader.fieldnames or len(set(reader.fieldnames)) != len(reader.fieldnames):
        raise ValueError(f"{path}: empty or duplicate column")
    if any(None in r or None in r.values() for r in result):
        raise ValueError(f"{path}: row differs from its column count")
    return result


@dataclass(frozen=True)
class Coverage:
    named: bool
    submissions: int


INVENTORY_COLUMNS = ("id", "named", "standalone submissions")


def inventory_bytes(inventory: dict[str, Coverage]) -> bytes:
    output = StringIO(newline="")
    writer = csv.writer(output, delimiter="\t", lineterminator="\n")
    writer.writerow(INVENTORY_COLUMNS)
    for key, case in sorted(inventory.items()):
        writer.writerow((key, "yes" if case.named else "no", case.submissions))
    return output.getvalue().encode()


def read_inventory(path: Path) -> dict[str, Coverage]:
    records = rows(path)
    if tuple(records[0]) != INVENTORY_COLUMNS:
        raise ValueError(f"{path}: expected {', '.join(INVENTORY_COLUMNS)}")
    inventory: dict[str, Coverage] = {}
    for row in records:
        key, named, count = (row[column] for column in INVENTORY_COLUMNS)
        if not key or any(c.isspace() for c in key) or key in inventory:
            raise ValueError(f"{path}: empty, malformed or duplicate case {key!r}")
        if named not in {"yes", "no"}:
            raise ValueError(f"{path}: invalid named membership for {key}")
        if not re.fullmatch(r"0|[1-9][0-9]*", count):
            raise ValueError(f"{path}: invalid standalone submissions for {key}")
        inventory[key] = Coverage(named == "yes", int(count))
    return inventory

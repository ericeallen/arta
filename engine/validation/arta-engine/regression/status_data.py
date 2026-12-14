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
    # Outside the release's public check, with the reason the X-2 run records; never a failure.
    OUT_OF_SCOPE = "out of scope"


VERDICTS = tuple(Verdict)
VERSION = r"v(?:0|[1-9][0-9]*)\.(?:0|[1-9][0-9]*)\.(?:0|[1-9][0-9]*)"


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
class Feature:
    name: str
    milestone: str
    witnesses: tuple[str, ...]


def read_features(path: Path) -> list[Feature]:
    records = rows(path)
    if tuple(records[0]) != ("feature", "milestone", "witnesses"):
        raise ValueError(f"{path}: expected feature, milestone and witnesses")
    features: list[Feature] = []
    seen: set[str] = set()
    for row in records:
        name, tag = row["feature"], row["milestone"]
        witnesses = tuple(row["witnesses"].split())
        if not name.strip() or name in seen or len(name.splitlines()) != 1 or not witnesses or not re.fullmatch(VERSION, tag):
            raise ValueError(f"{path}: incomplete, duplicate or unplanned feature {name!r} ({tag})")
        seen.add(name)
        features.append(Feature(name, tag, witnesses))
    return features


def release_witnesses(path: Path, through: tuple[int, int, int]) -> frozenset[str]:
    """Every witness promised up to and including the release under test."""
    return frozenset(key for feature in read_features(path)
                     if tuple(map(int, feature.milestone[1:].split("."))) <= through
                     for key in feature.witnesses)


def incomplete_public_cases(verdicts: dict[str, tuple[Verdict, Verdict]], witnesses: frozenset[str]) -> list[str]:
    """Name unfinished public cases and release witnesses missing a pass in either layer."""
    incomplete = {key for key, (_, public) in verdicts.items() if public in (Verdict.PENDING, Verdict.PARTIAL)}
    incomplete.update(key for key in witnesses if verdicts.get(key) != (Verdict.PASSED, Verdict.PASSED))
    return sorted(incomplete)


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

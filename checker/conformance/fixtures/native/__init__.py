# SPDX-FileCopyrightText: 2026 Eric Allen
# SPDX-License-Identifier: Apache-2.0
"""Native records captured from real runs of each side, one NDJSON file per side.

artaLean.ndjson comes from capture.py. engine.ndjson holds runs of the installed v0.3.0
engine; a record whose capture paths were rewritten says so in its `rewritten` field.
The first line of each file names what ran."""
from __future__ import annotations

from dataclasses import dataclass
import json
from pathlib import Path
from typing import Final, Literal

from conformance.codec import JSON

HERE: Final = Path(__file__).resolve().parent


@dataclass(frozen=True)
class Capture:
    name: str
    argv: tuple[str, ...]
    exit: int
    record: dict[str, JSON]
    rewritten: str | None  # what was rewritten in the captured record, if anything
    input_sha256: str | None  # Arta Lean's exact input bytes


def captures(side: Literal["artaLean", "engine"]) -> tuple[Capture, ...]:
    lines = (HERE / f"{side}.ndjson").read_text(encoding="utf-8").splitlines()
    return tuple(Capture(entry["name"], tuple(entry["argv"]), entry["exit"], entry["record"],
                         entry.get("rewritten"), entry.get("inputSha256"))
                 for entry in map(json.loads, lines[1:]))


def captured_run(side: Literal["artaLean", "engine"], name: str) -> Capture:
    [found] = [entry for entry in captures(side) if entry.name == name]
    return found

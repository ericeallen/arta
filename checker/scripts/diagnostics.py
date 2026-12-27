"""The table of diagnostics: for each code that a check can give, what causes it and how to repair it.

A person writes a row of ``fixtures/diagnostics.json``: its code, its cause and fix, and a small edit of
a published file that shows it. What the check then says is recorded from the checker, so that the
table holds the message that an author sees. A code that no edit of a file can cause has no example,
and its cause says where it comes from.

    python3 -m scripts.diagnostics          # from checker/, after the build: fail on any difference
    python3 -m scripts.diagnostics --write  # check every edit again and record what the check says
"""
from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass, fields, replace
import json
from pathlib import Path, PurePosixPath
import subprocess
import tempfile
from typing import Final

from ArtaCore import processes

ROOT: Final = Path(__file__).resolve().parents[1]
TABLE: Final = ROOT / "fixtures/diagnostics.json"
# The published files that carry only the Apache-2.0 license, as the table does, which quotes them.
BASES: Final = ("starters/First.lean", "fixtures/Draft.lean", "fixtures/Forms.lean", "fixtures/Wlog.lean",
                "manuscripts/scalar_neg_smul/proof.arta.lean",
                "manuscripts/ordered_degrees_independent/proof.arta.lean")
# The codes that no edit of one published file gives, as the causes of their rows say. Nothing here compares what
# the check says of them, so a code enters this list by hand, and leaves it with its first example.
WITHOUT_EXAMPLE: Final = frozenset({
    "ambiguous-module", "check-unavailable", "external-chunk", "forged-chunk", "manuscript-heading",
    "manuscript-interface", "manuscript-kernel", "manuscript-surface-check", "memory-limit", "misspelled-import",
    "overlapping-chunk", "stale-imports", "timeout"})
# Each check loads the library, so only two run side by side.
WORKERS: Final = 2


@dataclass(frozen=True)
class Reason:
    code: str
    line: int | None
    message: str


@dataclass(frozen=True)
class Recorded:
    """What ``check --json`` says of an edited file: its status and its reasons. The first is the row's
    own. One mistake can cause others, which go away with it."""
    status: str
    reasons: tuple[Reason, ...]


@dataclass(frozen=True)
class Example:
    """The published file ``base`` with the one occurrence of ``old`` made ``new``, checked with ``flags``.
    ``recorded`` is null in a row that a person has just written."""
    base: str
    old: str
    new: str
    flags: tuple[str, ...]
    recorded: Recorded | None

    def edited(self) -> str:
        source = (ROOT / self.base).read_text(encoding="utf-8")
        if source.count(self.old) != 1:
            raise ValueError(f"{self.base} has {source.count(self.old)} occurrences of {self.old!r}, not one")
        return source.replace(self.old, self.new)


@dataclass(frozen=True)
class Row:
    code: str
    cause: str
    fix: str
    example: Example | None


def entry(value: object, kind: type[Row | Example | Recorded | Reason], where: str) -> dict[str, object]:
    """``value``, an object with exactly the fields of ``kind``."""
    expected = {field.name for field in fields(kind)}
    if not isinstance(value, dict) or set(value) != expected:
        raise ValueError(f"{where}: expected an object with the fields {sorted(expected)}")
    return value


def text(value: object, where: str) -> str:
    if not isinstance(value, str) or not value.strip():
        raise ValueError(f"{where}: expected a text")
    return value


def read_reason(value: object, where: str) -> Reason:
    row = entry(value, Reason, where)
    line = row["line"]
    if line is not None and (not isinstance(line, int) or isinstance(line, bool) or line < 1):
        raise ValueError(f"{where}: expected a line number or null")
    return Reason(text(row["code"], where), line, text(row["message"], where))


def read_recorded(value: object, code: str, where: str) -> Recorded | None:
    """What was recorded for a row about ``code``."""
    if value is None:
        return None
    row = entry(value, Recorded, where)
    reasons = row["reasons"]
    if not isinstance(reasons, list) or not reasons:
        raise ValueError(f"{where}: expected a list of reasons")
    recorded = Recorded(text(row["status"], where), tuple(read_reason(reason, where) for reason in reasons))
    if recorded.reasons[0].code != code:
        raise ValueError(f"{where}: its first reason is {recorded.reasons[0].code}, not {code}")
    return recorded


def read_example(value: object, code: str, where: str) -> Example | None:
    if value is None:
        return None
    row = entry(value, Example, where)
    base, new, flags = text(row["base"], where), row["new"], row["flags"]
    if base not in BASES:
        raise ValueError(f"{where}: {base} is not one of {', '.join(BASES)}")
    if not isinstance(new, str) or not isinstance(flags, list):
        raise ValueError(f"{where}: expected a text `new` and a list `flags`")
    return Example(base, text(row["old"], where), new, tuple(text(flag, where) for flag in flags),
                   read_recorded(row["recorded"], code, where))


def read(source: str) -> tuple[Row, ...]:
    """The rows of a table. Raises ``ValueError`` for anything else."""
    value: object = json.loads(source)
    if not isinstance(value, list):
        raise ValueError("expected a list of rows")
    rows = []
    for number, item in enumerate(value, 1):
        where = f"row {number}"
        row = entry(item, Row, where)
        code = text(row["code"], where)
        rows.append(Row(code, text(row["cause"], where), text(row["fix"], where),
                        read_example(row["example"], code, where)))
    without = {row.code for row in rows if row.example is None}
    if without != WITHOUT_EXAMPLE:
        raise ValueError("; ".join(
            [f"{code} has no example, and WITHOUT_EXAMPLE does not list it"
             for code in sorted(without - WITHOUT_EXAMPLE)]
            + [f"WITHOUT_EXAMPLE lists {code}, which has an example or no row"
               for code in sorted(WITHOUT_EXAMPLE - without)]))
    return tuple(rows)


def write(rows: tuple[Row, ...]) -> str:
    return json.dumps([asdict(row) for row in rows], ensure_ascii=False, indent=2) + "\n"


def observed(code: str, example: Example) -> Recorded:
    """What the built checker says of ``example``, whose first reason must be ``code``: if it is another, a
    person has to look, since the row's cause and fix are about the old one."""
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / f"Changed{PurePosixPath(example.base).suffix}"
        path.write_text(example.edited(), encoding="utf-8")
        run = processes.run([ROOT / "arta-lean", "check", path, "--json", *example.flags], cwd=ROOT,
                            capture_output=True, text=True)
    if not run.stdout:
        raise ValueError(f"{code}: the check exited {run.returncode} without a record:\n{run.stderr}")
    record = json.loads(run.stdout)
    reasons = tuple(Reason(reason["code"], reason["span"] and reason["span"]["line"], reason["message"])
                    for reason in record["reasons"])
    if not reasons or reasons[0].code != code:
        raise ValueError(f"{code}: the edit of {example.base} is {record['status']}: "
                         f"{'; '.join(f'{reason.code}: {reason.message}' for reason in reasons)}")
    return Recorded(record["status"], reasons)


def again(row: Row) -> Row:
    """``row`` with what the built checker says of its edit now."""
    if row.example is None:
        return row
    return replace(row, example=replace(row.example, recorded=observed(row.code, row.example)))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--write", action="store_true", help="record what the check says of each edit")
    args = parser.parse_args()
    try:
        rows = read(TABLE.read_text(encoding="utf-8"))
    except ValueError as error:
        parser.exit(1, f"{TABLE.name}: {error}\n")
    fresh, wrong = [], 0
    with processes.command_pool(WORKERS) as pool:
        for number, check in enumerate([pool.submit(again, row) for row in rows], 1):
            try:
                fresh.append(check.result())
                print(f"{number}/{len(rows)} {fresh[-1].code}", flush=True)
            except (ValueError, subprocess.TimeoutExpired) as error:
                wrong += 1
                print(f"{number}/{len(rows)} {error}", flush=True)
    if wrong:
        parser.exit(1, f"Rows that no longer give their reason: {wrong}. Nothing was recorded.\n")
    changed = [new.code for old, new in zip(rows, fresh) if old != new]
    if args.write:
        TABLE.write_text(write(tuple(fresh)), encoding="utf-8")
        print(f"Recorded {len(rows)} rows, {len(changed)} of them changed: {', '.join(changed) or 'none'}.")
    elif changed:
        parser.exit(1, f"The check no longer says what these rows record: {', '.join(changed)}. "
                       "Run python3 -m scripts.diagnostics --write and read the difference.\n")
    else:
        print(f"Verified {sum(row.example is not None for row in rows)} rows. No example shows these codes: "
              f"{', '.join(sorted(WITHOUT_EXAMPLE))}.")


if __name__ == "__main__":
    main()

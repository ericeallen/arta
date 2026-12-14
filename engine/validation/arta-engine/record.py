"""Read the single final record emitted by arta check, against the installed wire contract."""

from dataclasses import dataclass
import hashlib
import json
import math
import os
from pathlib import Path
import stat
from typing import Never, TypedDict, cast

from jsonschema import Draft202012Validator, ValidationError


_SCHEMA = json.loads((Path(__file__).resolve().parents[2] / "engine/runtime/final-record.schema.json").read_bytes())
Draft202012Validator.check_schema(_SCHEMA)
_VALIDATOR = Draft202012Validator(_SCHEMA)
VERDICT_EXITS: dict[str, int] = _SCHEMA["x-arta-verdict-exits"]


class Audit(TypedDict):
    result: str
    reason: str | None


@dataclass(frozen=True)
class InputPosition:
    input: str
    line: int
    column: int


@dataclass(frozen=True)
class FinalRecord:
    fields: dict[str, object]

    @property
    def audit(self) -> Audit:
        return cast(Audit, self.fields["Arta rules"])

    @property
    def occurrence(self) -> InputPosition | str | None:
        value = self.fields["occurrence"]
        if value is None:
            return None
        position = cast(dict[str, object], value)
        if "declaration" in position:
            return cast(str, position["declaration"])
        return InputPosition(cast(str, position["input"]), cast(int, position["line"]), cast(int, position["column"]))


def _unique_fields(pairs: list[tuple[str, object]]) -> dict[str, object]:
    fields = dict(pairs)
    if len(fields) != len(pairs):
        raise ValueError("duplicate final-record field")
    return fields


def _invalid_number(spelling: str) -> Never:
    raise ValueError(f"invalid JSON number {spelling}")


def _finite_float(spelling: str) -> float:
    number = float(spelling)
    if not math.isfinite(number):
        _invalid_number(spelling)
    return number


def parse_record(raw: bytes) -> FinalRecord:
    """Validate a wire record, including examples emitted without a child process."""
    if not raw.endswith(b"\n") or raw.count(b"\n") != 1:
        raise ValueError("expected exactly one newline-terminated final record")
    value: object = json.loads(raw.decode("utf-8"), object_pairs_hook=_unique_fields,
                               parse_constant=_invalid_number, parse_float=_finite_float)
    try:
        _VALIDATOR.validate(value)
    except ValidationError as error:
        raise ValueError(f"invalid final record: {error.message}") from error
    return FinalRecord(cast(dict[str, object], value))


def read_record(raw: bytes, process_exit: int) -> FinalRecord:
    """A public command observation includes its independently observed process status."""
    record = parse_record(raw)
    if record.fields["exitCode"] != process_exit:
        raise ValueError("final record and process exit disagree")
    return record


def _unopened(part: str, parent: int, last: bool) -> str | None:
    """Why a component of a retained solution's path could not be opened without following links,
    or None when the failure is none of the refusals this module names (permissions, say)."""
    try:
        mode = os.stat(part, dir_fd=parent, follow_symlinks=False).st_mode
    except FileNotFoundError:
        return "retained solution is missing"
    if stat.S_ISLNK(mode):
        return "retained solution path passes through a symlink"
    if not last and not stat.S_ISDIR(mode):
        return "retained solution is missing"
    return None


def _read_without_links(root: Path, relative: Path) -> bytes:
    """The bytes of the regular file root/relative, opening each component relative to its parent's
    descriptor with O_NOFOLLOW, so a symlink at any component is refused even if one is swapped in
    after a check by path; O_NONBLOCK keeps a FIFO from blocking the open. The standard library has
    no whole-path no-follow open (O_NOFOLLOW_ANY is macOS-only, openat2 Linux-only)."""
    descriptors = [os.open(root, os.O_RDONLY | os.O_DIRECTORY)]
    try:
        for index, part in enumerate(relative.parts):
            last = index == len(relative.parts) - 1
            flags = os.O_RDONLY | os.O_NOFOLLOW | (os.O_NONBLOCK if last else os.O_DIRECTORY)
            try:
                descriptors.append(os.open(part, flags, dir_fd=descriptors[-1]))
            except OSError as error:
                # The errno for a refused link differs (ELOOP on Linux, ENOTDIR with O_DIRECTORY on
                # macOS), so the component itself says why the open failed.
                reason = _unopened(part, descriptors[-1], last)
                if reason is None:
                    raise
                raise ValueError(f"{reason}: {relative}") from error
        if not stat.S_ISREG(os.fstat(descriptors[-1]).st_mode):
            raise ValueError(f"retained solution is not a regular file: {relative}")
        with os.fdopen(descriptors.pop(), "rb") as retained:
            return retained.read()
    finally:
        for descriptor in descriptors:
            os.close(descriptor)


def retained_solution(record: FinalRecord, run: Path) -> bytes:
    """The solution bytes the record says the kernel replayed, read from the run's directory and
    checked against the record's digest. A record that names no solution, a path
    that resolves outside the run, a symlink at any component of the path, a missing or irregular
    file, or bytes with another digest is refused."""
    bound = record.fields["solution_export"]
    if not isinstance(bound, dict):
        raise ValueError("the record binds no replayed solution")
    relative = Path(cast(str, bound["file"]))
    root = run.resolve(strict=True)
    if relative.is_absolute() or not relative.parts or ".." in relative.parts \
            or not (root / relative).resolve().is_relative_to(root):
        raise ValueError(f"retained solution path is not inside the run: {relative}")
    data = _read_without_links(root, relative)
    if hashlib.sha256(data).hexdigest() != bound["observedSha256"]:
        raise ValueError(f"retained solution differs from the record's digest: {relative}")
    return data

#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Eric Allen
# SPDX-License-Identifier: Apache-2.0
"""Stage one unchanged source and observe one theorem in a bounded native check."""
from __future__ import annotations

import argparse
from hashlib import file_digest, sha256
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory

CHECKER = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(CHECKER / "scripts"))
sys.path.insert(0, str(CHECKER / "conformance"))

RUN_SECONDS = 840
STOP_SECONDS = 15

import lean_headers
from conformance.cases import Case, ExecutableRole, Pin, parse_case, parse_pin
from conformance.codec import (
    JSON, JSON_OBJECT, NAT, STRING, FormatError, Refusal, fields_of, parse_json,
)
from conformance.record import (
    PROOF_BODY, SCHEMA, STATEMENT, Diagnostic, Input, InputRole, Invocation,
    InvocationKind, Mode, Outcome, Record, Side, Span, SpanSource, StageStatus, parse_record,
    read_arta_lean_native, render_record,
)


def source_proof_region(text: bytes, theorem: str) -> Span:
    """Derive the outer UTF-8 byte span of `theorem`'s proof strictly from authored source bytes."""
    short = theorem.rsplit(".", 1)[-1]
    heading_re = re.compile(
        rf"^(?:Theorem|Lemma|Proposition|Corollary)[ \t]+(?:[0-9]+(?:\.[0-9]+)*[ \t]+)?{re.escape(short)}(?:[ \t(]|$)"
    )
    proof_re = re.compile(r"^Proof[ \t]*$")
    part_re = re.compile(r"^Proof[ \t]+of[ \t]+")

    decoded = text.decode("utf-8")
    masked = lean_headers.code_text(decoded, mask_strings=False)

    lines: list[tuple[int, int, str]] = []
    char_offset = 0
    for raw_line, masked_line in zip(decoded.split("\n"), masked.split("\n"), strict=True):
        line_no_cr = masked_line[:-1] if raw_line.endswith("\r") else masked_line
        lines.append((char_offset, char_offset + len(line_no_cr), line_no_cr))
        char_offset += len(raw_line) + 1

    heading_index: int | None = None
    for index, (_, _, line) in enumerate(lines):
        if heading_re.match(line) is not None:
            if heading_index is not None:
                raise ValueError(f"multiple headings match theorem {theorem!r}")
            heading_index = index
    if heading_index is None:
        raise ValueError(f"no heading found for theorem {theorem!r}")

    start_char: int | None = None
    body_index: int | None = None
    for index in range(heading_index + 1, len(lines)):
        line_start, _, line = lines[index]
        if proof_re.fullmatch(line) is not None:
            body_index = index + 1
            start_char = lines[body_index][0] if body_index < len(lines) else len(decoded)
            break
        if part_re.match(line) is not None:
            body_index = index + 1
            start_char = line_start
            break
        if line and not line[0].isspace():
            raise ValueError(f"theorem {theorem!r} has no Proof section before next declaration")
    if start_char is None or body_index is None:
        raise ValueError(f"no Proof section found for theorem {theorem!r}")

    end_char = len(decoded)
    for index in range(body_index, len(lines)):
        line_start, _, line = lines[index]
        if not line.strip() or line[0].isspace() or part_re.match(line) is not None:
            continue
        end_char = line_start
        break
    while end_char > start_char and masked[end_char - 1] in (" ", "\t", "\r", "\n"):
        end_char -= 1
    while start_char < end_char and masked[start_char] in (" ", "\t", "\r", "\n"):
        start_char += 1
    if start_char >= end_char:
        raise ValueError(f"empty proof region for theorem {theorem!r}")
    start = len(decoded[:start_char].encode("utf-8"))
    end = len(decoded[:end_char].encode("utf-8"))
    return Span(start, end)


def diagnostics(native: dict[str, JSON], text: bytes) -> tuple[Diagnostic, ...]:
    """A native range names whole lines, inclusive. Keep unlocated errors unlocated."""
    lines = text.split(b"\n")
    starts = [0]
    for line in lines:
        starts.append(starts[-1] + len(line) + 1)
    reasons = native["reasons"]
    assert isinstance(reasons, list)  # read_arta_lean_native has recognized the entire message.
    result = []
    for entry in reasons:
        reason = JSON_OBJECT.parse(entry, "reason")
        location = reason["span"]
        span = None
        if location is not None:
            bounds = JSON_OBJECT.parse(location, "span")
            first = NAT.parse(bounds["line"], "line")
            last = NAT.parse(bounds["endLine"], "endLine")
            if not 1 <= first <= last <= len(lines):
                raise Refusal("span", "native line outside the staged source")
            span = Span(starts[first - 1], starts[last - 1] + len(lines[last - 1].removesuffix(b"\r")))
        result.append(Diagnostic(None, STRING.parse(reason["code"], "code"), span,
                                 SpanSource.NATIVE if span is not None else None))
    return tuple(result)


def operands(invocation: Invocation, theorem: str) -> tuple[InputRole, list[str]]:
    match invocation.kind:
        case InvocationKind.INDEXED:
            return InputRole.MANUSCRIPT, ["--theorem", theorem]
        case InvocationKind.BOOK | InvocationKind.DRAFT:
            assert invocation.junk is not None and invocation.prose_strict is not None
            options = [f"--junk={invocation.junk.value}"]
            if invocation.prose_strict:
                options.append("--prose-strict")
            if invocation.kind is InvocationKind.DRAFT:
                options.append("--not-a-book")
            return InputRole.SOURCE, options
        case _:
            raise Refusal("invocation", "expected an Arta Lean run")


def run_checker(argv: list[str | Path], cwd: Path, env: dict[str, str],
                *, timeout: int | None = None) -> subprocess.CompletedProcess[bytes]:
    """Run the native checker in its own session and kill its process group on timeout."""
    bound = RUN_SECONDS if timeout is None else timeout
    command = [str(part) for part in argv]
    with subprocess.Popen(command, cwd=cwd, env=env, start_new_session=True,
                          stdin=subprocess.DEVNULL, stdout=subprocess.PIPE) as process:
        try:
            stdout, _ = process.communicate(timeout=bound)
        except (subprocess.TimeoutExpired, KeyboardInterrupt):
            try:
                os.killpg(process.pid, signal.SIGTERM)
            except ProcessLookupError:
                pass
            try:
                process.communicate(timeout=STOP_SECONDS)
            except subprocess.TimeoutExpired:
                try:
                    os.killpg(process.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                process.communicate(timeout=5)
            raise
        return subprocess.CompletedProcess(command, process.returncode, stdout, b"")


def observe(case: Case, index: int, pin: Pin, digest: str, work: Path) -> Record:
    if not 0 <= index < len(case.runs) or case.runs[index].side is not Side.ARTA_LEAN:
        raise Refusal("--run", "expected the index of an Arta Lean run")
    if (pin.side is not Side.ARTA_LEAN or pin.checker_directory != str(CHECKER)
            or pin.edition != case.edition or pin.record_schema != SCHEMA):
        raise Refusal("--pin", "wrong checker, edition or schema")
    binaries = {e.role: Path(e.path) for e in pin.executables}
    if binaries[ExecutableRole.ADAPTER].resolve() != Path(__file__).resolve():
        raise Refusal("--pin", "wrong adapter")
    for e in pin.executables:
        with Path(e.path).open("rb") as stream:
            if file_digest(stream, "sha256").hexdigest() != e.sha256:
                raise Refusal(e.path, "executable digest differs")
    for pinned_file in pin.adapter_files:
        with Path(pinned_file.path).open("rb") as stream:
            if file_digest(stream, "sha256").hexdigest() != pinned_file.sha256:
                raise Refusal(pinned_file.path, "adapter file digest differs")
    source = (CHECKER / case.text).resolve(strict=True)
    if not source.is_relative_to(CHECKER):
        raise Refusal(case.text, "source outside the checker")
    text = source.read_bytes()
    if sha256(text).hexdigest() != case.text_sha256:
        raise Refusal(case.text, "source digest differs")
    invocation = case.runs[index].invocation
    role, options = operands(invocation, case.theorem)
    staged = work / ("manuscript.arta.lean" if role is InputRole.MANUSCRIPT else "source.lean")
    with staged.open("xb") as stream:
        stream.write(text)
    with TemporaryDirectory(dir=work) as tmp:
        env = dict(os.environ)
        for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "ELAN_TOOLCHAIN"):
            env.pop(key, None)
        env.update(LEAN_NUM_THREADS="2", ARTA_LEAN_CALLER=str(CHECKER),
                   ARTA_READING_DIR=tmp, ARTA_READING_THEOREM=case.theorem)
        result = run_checker(["lake", "env", binaries[ExecutableRole.ARTA_LEAN],
                              "check", staged, *options, "--json"],
                             cwd=CHECKER, env=env)
        native = read_arta_lean_native(JSON_OBJECT.parse(parse_json(result.stdout), "$"), result.returncode)
        if invocation.mode is Mode.F and native.record["target"] != str(staged):
            raise Refusal("target", "author check read another file")
        error = Path(tmp) / "reading-error.txt"
        if error.exists():
            raise Refusal("reading", error.read_text())
        evidence = Path(tmp) / "reading.json"
        statement = None
        proof = None
        if evidence.exists():
            if invocation.mode is Mode.F and native.stages[0].status is not StageStatus.COMPLETED:
                raise Refusal("reading", "author observation without a completed frontend")
            payload = fields_of(parse_json(evidence.read_bytes()), "$", ["theorem", "statement", "proof"])
            if payload["theorem"] != case.theorem:
                raise Refusal("theorem", "observation of a different declaration")
            statement = STATEMENT.parse(payload["statement"], "$.statement")
            proof = PROOF_BODY.parse(payload["proof"], "$.proof")
            # Unprojected credits stay with the run for inspection, outside the shared record.
            (Path(tmp) / "native-uses.json").replace(work / "native-uses.json")
        elif native.outcome is Outcome.ACCEPTED:
            raise Refusal("reading", "no observation of the selected theorem")
    actual = staged.read_bytes()
    if actual != text:
        raise Refusal("source", "staged bytes changed during check")
    item = Input(role, staged.name, sha256(actual).hexdigest(), None)
    return Record(SCHEMA, Side.ARTA_LEAN, invocation, digest, case.id, case.theorem, (item,),
                  diagnostics(native.record, text), statement, proof, native, None)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name in ("--case", "--pin", "--work", "--out"):
        parser.add_argument(name, type=Path, required=True)
    parser.add_argument("--run", type=int, required=True)
    args = parser.parse_args()
    try:
        raw_pin = args.pin.read_bytes()
        pin = parse_pin(raw_pin)
        case = parse_case(args.case.read_bytes())
        if isinstance(case, FormatError):
            raise Refusal("--case", str(case))
        if isinstance(pin, FormatError):
            raise Refusal("--pin", str(pin))
        work = args.work.resolve(strict=True)
        record = observe(case, args.run, pin, sha256(raw_pin).hexdigest(), work)
        raw = render_record(record)
        checked = parse_record(raw)
        if isinstance(checked, FormatError):
            raise Refusal("reading", str(checked))
        with TemporaryDirectory(dir=args.out.parent) as folder:
            output = Path(folder) / "record.json"
            output.write_bytes(raw)
            output.replace(args.out)
        return 0
    except (Refusal, OSError, subprocess.SubprocessError) as error:
        print(error, file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())

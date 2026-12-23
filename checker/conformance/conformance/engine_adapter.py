# SPDX-FileCopyrightText: 2026 Eric Allen
# SPDX-License-Identifier: Apache-2.0
"""Run the public v0.3.0 engine and its test reader on the same staged inputs."""

import argparse
from dataclasses import dataclass
import hashlib
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
from typing import Final

from conformance.cases import (
    COMMIT, Case, Executable, ExecutableRole, PageForm, Pin, PinnedFile, parse_case, parse_pin,
)
from conformance.codec import BOOL, JSON_OBJECT, SHA256, STRING, FormatError, Refusal, fields_of, parse_json
from conformance import engine_observation
from conformance.engine_observation import AuthoredCopy, Observation, read_observation
from conformance.periods import PROOF_START, case_texts
from conformance.record import (
    SCHEMA, Diagnostic, EngineNative, Input, InputRole, InvocationKind, ObserverEvidence,
    Outcome, Record, Side, SpanSource, parse_record, read_engine_native, render_record,
)

CHECKER: Final = Path(__file__).resolve().parents[2]
BOOK_ASSET: Final = Path(__file__).with_name("engine-v030-book.json")
RUN_SECONDS: Final = 300
STOP_SECONDS: Final = 15
BOOK: Final = "Corpus.Axler"


@dataclass(frozen=True)
class Operand:
    role: InputRole
    path: Path
    sha256: str

    def input(self, work: Path, native: EngineNative) -> Input:
        return Input(self.role, self.path.relative_to(work).as_posix(), self.sha256,
                     native.observed_inputs.get(self.role))


def _digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _file_digest(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def _verify_executable(executable: Executable) -> None:
    path = Path(executable.path)
    if not path.is_file() or not os.access(path, os.X_OK):
        raise Refusal(str(path), "expected an executable file")
    if _file_digest(path) != executable.sha256:
        raise Refusal(str(path), "executable SHA-256 differs from the pin")


def _verify_adapter_files(adapter_files: tuple[PinnedFile, ...]) -> None:
    pinned_paths: set[Path] = set()
    for item in adapter_files:
        path = Path(item.path)
        if not path.is_file():
            raise Refusal(str(path), "expected a regular adapter file")
        if _file_digest(path) != item.sha256:
            raise Refusal(str(path), "adapter file SHA-256 differs from the pin")
        pinned_paths.add(path.resolve())
    required = {
        Path(__file__).resolve(),
        Path(engine_observation.__file__).resolve(),
        BOOK_ASSET.resolve(),
    }
    if not required <= pinned_paths:
        raise Refusal("adapterFiles", "pin does not cover the running adapter sources and book asset")


def _installation(executable: Executable, revision: str, pin: Pin) -> Path:
    bin_dir = Path(executable.path).parent
    stamp_path = bin_dir / "reader-build.json"
    stamp = fields_of(parse_json(stamp_path.read_bytes()), str(stamp_path),
                      ("revision", "modifiedSources", "executionProfile", "sha256"))
    if (STRING.parse(stamp["revision"], f"{stamp_path}.revision") != revision
            or BOOL.parse(stamp["modifiedSources"], f"{stamp_path}.modifiedSources")
            or SHA256.parse(stamp["sha256"], f"{stamp_path}.sha256") != executable.sha256):
        raise Refusal(str(stamp_path), "reader build differs from the pinned revision or executable")
    manifest = bin_dir / "book.json"
    if _file_digest(manifest) != pin.book_data_sha256:
        raise Refusal(str(manifest), "book manifest SHA-256 differs from the pin")
    return bin_dir.parent / "public-check-book"


def read_published(book: Path, entry: str, filename: str, expected: str) -> bytes:
    """Read the exact context or solution bytes pinned from the published book asset."""
    path = book / entry / filename
    data = path.read_bytes()
    if _digest(data) != expected:
        raise Refusal(str(path), "published file SHA-256 differs from the frozen v0.3.0 asset")
    return data


def _stage(directory: Path, role: InputRole, filename: str, data: bytes) -> Operand:
    path = directory / filename
    with path.open("xb") as stream:
        stream.write(data)
    return Operand(role, path, _digest(data))


def _guard_staged(operands: tuple[Operand, ...]) -> None:
    for operand in operands:
        if _file_digest(operand.path) != operand.sha256:
            raise Refusal(str(operand.path), f"staged {operand.role.value} changed during the paired run")


def run_engine(argv: list[str], cwd: Path) -> subprocess.CompletedProcess[bytes]:
    """Capture raw outputs even when a deadline interrupts the native kernel supervisor."""
    stdout, stderr = cwd / "stdout.json", cwd / "stderr.txt"
    with stdout.open("xb") as out, stderr.open("xb") as err:
        # Popen's context manager waits without a deadline on exit.
        process = subprocess.Popen(
            argv, cwd=cwd, env={"PATH": "/usr/bin:/bin", "LEAN_ABORT_ON_PANIC": "1", "LEAN_NUM_THREADS": "2"},
            start_new_session=True, stdin=subprocess.DEVNULL, stdout=out, stderr=err,
        )
        try:
            exit_code = process.wait(timeout=RUN_SECONDS)
        except (subprocess.TimeoutExpired, KeyboardInterrupt):
            # The native driver forwards SIGTERM to its separately supervised kernel.
            try:
                process.send_signal(signal.SIGTERM)
            except ProcessLookupError:
                pass
            try:
                process.wait(timeout=STOP_SECONDS)
            except subprocess.TimeoutExpired:
                try:
                    os.killpg(process.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                process.wait(timeout=STOP_SECONDS)
            raise
    return subprocess.CompletedProcess(argv, exit_code, stdout.read_bytes(), stderr.read_bytes())


def _native(result: subprocess.CompletedProcess[bytes], path: str) -> EngineNative:
    return read_engine_native(JSON_OBJECT.parse(parse_json(result.stdout), f"{path}.record"),
                              result.returncode, path)


def _diagnostics(native: EngineNative, observation: Observation) -> tuple[Diagnostic, ...]:
    if native.outcome is Outcome.ACCEPTED:
        return ()
    stage = native.stages[0].name
    assert native.cause_code is not None
    span = observation.diagnosis if stage == "statement shaping" else None
    return (Diagnostic(stage, native.cause_code,
                       span, SpanSource.OBSERVER if span is not None else None),)


def _authored(case: Case) -> bytes:
    path = (CHECKER / case.text).resolve(strict=True)
    if not path.is_relative_to(CHECKER):
        raise Refusal(case.text, "authored text is outside the checker directory")
    data = path.read_bytes()
    if _digest(data) != case.text_sha256:
        raise Refusal(case.text, "authored text SHA-256 differs from the case")
    data.decode("utf-8")
    return data


def _reading(case: Case, case_file: Path, index: int, pin: Pin, pin_digest: str, work: Path) -> bytes:
    if not 0 <= index < len(case.runs):
        raise Refusal("--run", "no run at that index")
    run = case.runs[index]
    if run.side is not Side.ENGINE or pin.side is not Side.ENGINE:
        raise Refusal("--run", "the engine adapter requires an engine run and pin")
    asset = fields_of(parse_json(BOOK_ASSET.read_bytes()), str(BOOK_ASSET),
                      ("engineRevision", "observerRevision", "archiveSha256", "entries"))
    engine_revision = COMMIT.parse(asset["engineRevision"], f"{BOOK_ASSET}.engineRevision")
    observer_revision = COMMIT.parse(asset["observerRevision"], f"{BOOK_ASSET}.observerRevision")
    if (not engine_revision.startswith(pin.source_commit)
            or pin.record_schema != SCHEMA or pin.edition != case.edition):
        raise Refusal("--pin", "expected the v0.3.0 engine and the case's reading schema and edition")
    executables = {exe.role: exe for exe in pin.executables}
    untouched = executables[ExecutableRole.ENGINE]
    observer = executables[ExecutableRole.ENGINE_READER]
    for exe in (untouched, observer):
        _verify_executable(exe)
    _verify_adapter_files(pin.adapter_files)
    if Path(untouched.path).parent.resolve() == Path(observer.path).parent.resolve():
        raise Refusal("--pin", "the test reader needs its own installation")
    book = _installation(untouched, engine_revision, pin)
    _installation(observer, observer_revision, pin)
    name_prefix = BOOK + "."
    if case.book != BOOK or not case.theorem.startswith(name_prefix):
        raise Refusal("theorem", "expected a registered theorem in the pinned Axler book")
    entry = case.theorem.removeprefix(name_prefix)
    entries = JSON_OBJECT.parse(asset["entries"], f"{BOOK_ASSET}.entries")
    registered = fields_of(entries.get(entry), f"{BOOK_ASSET}.entries.{entry}",
                           ("context.arta", "solution.ndjson"))
    context_digest = SHA256.parse(registered["context.arta"], f"{BOOK_ASSET}.entries.{entry}.context.arta")
    export_digest = SHA256.parse(registered["solution.ndjson"], f"{BOOK_ASSET}.entries.{entry}.solution.ndjson")
    texts = case_texts(case, case_file, _authored(case))
    pair = Path(tempfile.mkdtemp(dir=work, prefix="engine-"))
    native_dir, observer_dir = pair / "untouched", pair / "observer"
    native_dir.mkdir()
    observer_dir.mkdir()
    kind = run.invocation.kind
    early = run.page_form is PageForm.EARLY_PROOF_REJECTION
    if (kind is InvocationKind.PROOF_TEXT) != early:
        raise Refusal("pageForm", "the v0.3.0 proof invocation requires earlyProofRejection")

    prefix, suffix, copied = b"", b"", texts.engine_page
    if run.page_form is PageForm.BOOK_ENTRY_HEADING:
        stop = PROOF_START.search(copied)
        if stop is not None:
            copied = copied[:stop.start()]
        prefix = read_published(book, entry, "context.arta", context_digest)
        suffix = (b"" if copied.endswith(b"\n") else b"\n") + f"end {BOOK}\n".encode()
    authored = AuthoredCopy(len(prefix), copied)
    page = _stage(pair, InputRole.PAGE, "page.arta", prefix + copied + suffix)
    if early:
        role, filename, operand_bytes = InputRole.PROOF, "proof.arta", texts.authored
    else:
        role, filename = InputRole.EXPORT, "solution.ndjson"
        operand_bytes = read_published(book, entry, filename, export_digest)
    operand = _stage(pair, role, filename, operand_bytes)
    operands = (page, operand)
    arguments = ["check", str(page.path), "--theorem", case.theorem, f"--{role.value}", str(operand.path)]
    native_run = run_engine([untouched.path, *arguments], native_dir)
    _guard_staged(operands)
    observed_run = run_engine([observer.path, *arguments], observer_dir)
    _guard_staged(operands)
    for exe in (untouched, observer):
        _verify_executable(exe)
    _verify_adapter_files(pin.adapter_files)

    native = _native(native_run, "$.native.engine")
    instrumented = _native(observed_run, "$.observerEvidence")
    evidence = read_observation(observer_dir, page.sha256, authored, case.theorem)
    diagnostics = _diagnostics(native, evidence)
    record = Record(SCHEMA, Side.ENGINE, run.invocation, pin_digest, case.id, case.theorem,
                    tuple(item.input(work, native) for item in operands), diagnostics,
                    evidence.statement, None, native,
                    ObserverEvidence(instrumented, {item.role: item.sha256 for item in operands}))
    raw = render_record(record)
    checked = parse_record(raw)
    if isinstance(checked, FormatError):
        raise Refusal(checked.path, checked.message)
    if native.outcome is Outcome.ACCEPTED or native.record["target"] is not None:
        if evidence.statement is None:
            raise Refusal("observation", "the selected statement requires a complete heading observation")
    elif evidence.statement is not None:
        raise Refusal("observation", "a heading observation requires a selected statement")
    if native.record["stage"] == "statement shaping":
        if evidence.diagnosis is None:
            raise Refusal("observation", "statement shaping requires a diagnosis span")
    elif evidence.diagnosis is not None:
        raise Refusal("observation", "a diagnosis span requires statement shaping to stop")
    return raw


def _publish(path: Path, data: bytes) -> None:
    with tempfile.NamedTemporaryFile(dir=path.parent, prefix=f".{path.name}-", delete=False) as stream:
        temporary = Path(stream.name)
        try:
            stream.write(data)
            stream.close()
            os.replace(temporary, path)
        finally:
            temporary.unlink(missing_ok=True)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", type=Path, required=True)
    parser.add_argument("--run", type=int, required=True)
    parser.add_argument("--pin", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        case = parse_case(args.case.read_bytes())
        if isinstance(case, FormatError):
            raise Refusal(str(args.case), str(case))
        raw_pin = args.pin.read_bytes()
        pin = parse_pin(raw_pin)
        if isinstance(pin, FormatError):
            raise Refusal(str(args.pin), str(pin))
        data = _reading(case, args.case, args.run, pin, _digest(raw_pin), args.work.resolve(strict=True))
        _publish(args.out, data)
    except subprocess.TimeoutExpired as error:
        print(f"Engine adapter: process exceeded its {error.timeout}s deadline", file=sys.stderr)
        return 1
    except (OSError, Refusal, UnicodeError, RecursionError) as error:
        print(f"Engine adapter: {error}", file=sys.stderr)
        return 1
    return 0

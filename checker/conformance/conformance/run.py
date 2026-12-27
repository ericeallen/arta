# SPDX-FileCopyrightText: 2026 Eric Allen
# SPDX-License-Identifier: Apache-2.0
"""Run the declared cases against independently verified pinned readers."""
from __future__ import annotations

import argparse
import fcntl
import gzip
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import zlib
from collections.abc import Iterator, Mapping, Sequence
from contextlib import contextmanager
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Final

from conformance.cases import (
    CASE_LIST, COMMIT, Case, ExecutableRole, ExpectedReading, FrozenReference, PageForm, Pin, Run,
    parse_case, parse_case_list, parse_pin,
)
from conformance.codec import (
    JSON, JSON_OBJECT, NAME, NAT, RELATIVE_PATH, FormatError, Refusal, fields_of, list_of, parse_json,
)
from conformance.compare import DIFFERENCE, Difference
from conformance.judge import (
    ALLOWANCE, RELEASE, Allowance, CaseResult, Decision, Inconclusive, Observation, Observed, Release,
    RunKey, judge, parse_allowances, parse_footnote, resolve_footnote_text, run_key,
)
from conformance.periods import CaseTexts, case_texts
from conformance.record import (
    KNOWN_ENGINE_CODES, NATIVE, OBSERVER_EVIDENCE, EngineNative, InputRole, InvocationKind, Mode,
    Native, Outcome, Record, Side, Span, check_engine_input_digests, parse_record,
    read_arta_lean_native, read_engine_native,
)
from ArtaCore import processes  # conformance.periods puts checker/ on the path
from ArtaCore.Input.check_corpus import git_environment
from scripts.frozen_corpus import DEFINITION_COMMIT, INDEX, OUTPUT

CONFORMANCE: Final = Path(__file__).resolve().parents[1]
CHECKER: Final = CONFORMANCE.parent
DEFINITION: Final = CHECKER.parent / "docs/definition"
ARTIFACT_CHECK: Final = Path(__file__).with_name("CheckArtifacts.lean")
RUN_SECONDS = processes.HANG_SECONDS + 60  # an adapter's own limit ends first, and names the command that hangs


@dataclass(frozen=True)
class Pinned:
    pin: Pin
    file: Path
    digest: str

    def executable(self, role: ExecutableRole) -> str:
        return next(executable.path for executable in self.pin.executables
                    if executable.role is role)


@dataclass(frozen=True)
class Pair:
    pins: Mapping[Side, Pinned]
    allowances: tuple[Allowance, ...]
    renamed_constants: Mapping[str, str]


def _command(argv: Sequence[str], cwd: Path) -> subprocess.CompletedProcess[bytes]:
    env = git_environment()
    for key in ("ELAN_TOOLCHAIN", "LEAN_SYSROOT", "LEAN_PATH", "LEAN_SRC_PATH"):
        env.pop(key, None)
    env.update(LEAN_NUM_THREADS="2", ARTA_LEAN_CALLER=str(cwd))
    return processes.run(argv, cwd=cwd, env=env, capture_output=True, timeout=RUN_SECONDS)


def _require_success(result: subprocess.CompletedProcess[bytes], name: str) -> bytes:
    if result.returncode != 0:
        details = (result.stderr + b"\n" + result.stdout).decode("utf-8", errors="replace").strip()
        raise Refusal(name, f"exit {result.returncode}: {details[-2000:]}")
    return result.stdout


def _sha256(path: Path) -> str:
    if not path.is_file():
        raise Refusal(str(path), "expected a regular file")
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def _inside(root: Path, relative: str) -> Path:
    path = (root / relative).resolve()
    if not path.is_relative_to(root.resolve()):
        raise Refusal(relative, f"resolves outside {root}")
    return path


def _git_bytes(cwd: Path, *args: str) -> bytes:
    return _require_success(_command(["git", *args], cwd), "git")


def _git(cwd: Path, *args: str) -> str:
    return _git_bytes(cwd, *args).decode("utf-8").strip()


def _require_clean(cwd: Path, paths: Sequence[str]) -> None:
    status = _git(cwd, "status", "--porcelain", "--untracked-files=all", "--", *paths)
    if status:
        raise Refusal(str(cwd), f"uncommitted files in the pinned source: {status[:500]}")


def _require_revision(cwd: Path, actual: str, commit: str) -> None:
    if not actual or not actual.startswith(commit):
        raise Refusal(str(cwd), f"expected source commit {commit}, found {actual}")


@dataclass(frozen=True)
class _DefinitionTree:
    repo: Path
    revision: str
    blobs: Mapping[str, str]


def _git_tree_blobs(repo: Path, revision: str, tree_prefix: str) -> dict[str, str] | None:
    spec = f"{revision}:{tree_prefix}" if tree_prefix else f"{revision}^{{tree}}"
    kind_result = _command(["git", "cat-file", "-t", spec], repo)
    if kind_result.returncode != 0 or kind_result.stdout.strip() != b"tree":
        return None
    raw = _git_bytes(repo, "ls-tree", "-z", "--full-tree", spec)
    blobs: dict[str, str] = {}
    for entry in raw.split(b"\0"):
        if not entry:
            continue
        header, sep, name_bytes = entry.partition(b"\t")
        if not sep:
            continue
        parts = header.decode("ascii").split(" ")
        if len(parts) != 3:
            continue
        mode, kind, sha = parts
        if kind == "blob" and mode in ("100644", "100755"):
            try:
                name = name_bytes.decode("utf-8")
            except UnicodeDecodeError:
                continue
            blobs[name] = sha
    return blobs


def _definition_for_edition(definition_commit: str, definition: Path | None, path: str) -> _DefinitionTree:
    if definition is not None:
        if not definition.is_dir():
            raise Refusal(path, f"Definition directory {definition} does not exist")
        _require_clean(definition, (".",))
        head = _git(definition, "rev-parse", "HEAD")
        _require_revision(definition, head, definition_commit)
        prefix = _git(definition, "rev-parse", "--show-prefix").rstrip("/")
        if prefix:
            blobs = _git_tree_blobs(definition, head, prefix)
            if blobs is None:
                raise Refusal(path, f"Definition directory {definition} is not a tracked tree at {head}")
            return _DefinitionTree(definition, head, blobs)
        root_blobs = _git_tree_blobs(definition, head, "")
        if root_blobs is None:
            raise Refusal(path, f"cannot read Definition tree at {head}")
        if "1-introduction.md" in root_blobs:
            return _DefinitionTree(definition, head, root_blobs)
        for subdir in ("docs/definition", "definition"):
            nested = _git_tree_blobs(definition, head, subdir)
            if nested is not None and "1-introduction.md" in nested:
                return _DefinitionTree(definition, head, nested)
        return _DefinitionTree(definition, head, root_blobs)
    _require_revision(DEFINITION, DEFINITION_COMMIT, definition_commit)
    if not DEFINITION.is_dir():
        raise Refusal(path, f"bundled Definition directory {DEFINITION} is missing")
    _require_clean(DEFINITION, (".",))
    head = _git(DEFINITION, "rev-parse", "HEAD")
    prefix = _git(DEFINITION, "rev-parse", "--show-prefix").rstrip("/")
    blobs = _git_tree_blobs(DEFINITION, head, prefix)
    if blobs is None:
        raise Refusal(path, f"bundled Definition directory {DEFINITION} is not a tracked tree at {head}")
    return _DefinitionTree(DEFINITION, head, blobs)


def _check_allowance_footnotes(pins: Mapping[Side, Pinned], allowances: Sequence[Allowance],
                               definition: Path | None) -> None:
    resolved: dict[str, _DefinitionTree] = {}
    chapters: dict[tuple[Path, str], str] = {}
    for index, allowance in enumerate(allowances):
        here = f"$.allowances[{index}].footnote"
        pinned = pins.get(allowance.side)
        if pinned is not None:
            edition_commit = pinned.pin.edition.definition_commit
        else:
            commits = {item.pin.edition.definition_commit for item in pins.values()}
            if len(commits) != 1:
                raise Refusal(here, f"no pin for {allowance.side.value} to identify its Definition edition")
            (edition_commit,) = commits
        tree = resolved.get(edition_commit)
        if tree is None:
            tree = _definition_for_edition(edition_commit, definition, here)
            resolved[edition_commit] = tree
        chapter, _ = parse_footnote(allowance.footnote, here)
        blob = tree.blobs.get(chapter)
        if blob is None:
            raise Refusal(here, f"Definition chapter {chapter!r} not found at {tree.revision}")
        cache_key = (tree.repo, blob)
        text = chapters.get(cache_key)
        if text is None:
            raw = _git_bytes(tree.repo, "cat-file", "blob", blob)
            try:
                text = raw.decode("utf-8")
            except UnicodeDecodeError as error:
                raise Refusal(here, f"cannot read Definition chapter {chapter!r}: {error}") from error
            chapters[cache_key] = text
        resolve_footnote_text(allowance.footnote, text, here)


def _load_pair(path: Path, definition: Path | None = None) -> Pair:
    document = fields_of(parse_json(path.read_bytes()), "$", (
        "schema", "comparatorCommit", "pins", "allowances", "renamedConstants"))
    if document["schema"] != "arta-pair/1":
        raise Refusal("$.schema", "expected arta-pair/1")
    commit = COMMIT.parse(document["comparatorCommit"], "$.comparatorCommit")
    # conformance/periods.py runs the migrator in scripts, and the commands start in ArtaCore/processes.py.
    _require_clean(CONFORMANCE, (".", "../scripts", "../ArtaCore"))
    _require_revision(CONFORMANCE, _git(CONFORMANCE, "rev-parse", "HEAD"), commit)
    pins: dict[Side, Pinned] = {}
    for relative in list_of(RELATIVE_PATH).parse(document["pins"], "$.pins"):
        file = _inside(path.parent, relative)
        data = file.read_bytes()
        pin = parse_pin(data)
        if isinstance(pin, FormatError):
            raise Refusal(str(file), str(pin))
        if pin.side in pins:
            raise Refusal("$.pins", f"multiple pins for {pin.side.value}")
        pins[pin.side] = Pinned(pin, file, hashlib.sha256(data).hexdigest())
    if not pins:
        raise Refusal("$.pins", "expected at least one side's pin")
    allowances = parse_allowances(document["allowances"], "$.allowances")
    _check_allowance_footnotes(pins, allowances, definition)
    aliases = JSON_OBJECT.parse(document["renamedConstants"], "$.renamedConstants")
    return Pair(pins, allowances,
                {NAME.parse(old, "$.renamedConstants"): NAME.parse(new, f"$.renamedConstants.{old}")
                 for old, new in aliases.items()})


def _verify_executables(pinned: Pinned) -> None:
    for executable in pinned.pin.executables:
        path = Path(executable.path)
        if not os.access(path, os.X_OK) or _sha256(path) != executable.sha256:
            raise Refusal(executable.role.value, "executable differs from its pin")
    for item in pinned.pin.adapter_files:
        if _sha256(Path(item.path)) != item.sha256:
            raise Refusal("adapterFiles", f"adapter file {item.path} differs from its pin")


def _verify_checker(pinned: Pinned) -> None:
    directory = pinned.pin.checker_directory
    if directory is None:
        return
    checker = Path(directory)
    paths = (".", ":(exclude)conformance")
    _require_clean(checker, paths)
    _require_revision(checker, _git(checker, "log", "-1", "--format=%H", "--", *paths),
                      pinned.pin.source_commit)
    if (checker / "lean-toolchain").read_text().strip() != pinned.pin.lean_toolchain:
        raise Refusal("lean-toolchain", "toolchain differs from the pin")
    for file, digest in (("lake-manifest.json", pinned.pin.lake_manifest_sha256),
                         (OUTPUT, pinned.pin.book_data_sha256), (INDEX, pinned.pin.signature_sha256)):
        if _sha256(checker / file) != digest:
            raise Refusal(file, "file differs from the pin")
    _require_success(_command(["lake", "build", "--no-build"], checker),
                     "Lake build freshness")
    checked = _require_success(_command(["lake", "env", "lean", "--run", str(ARTIFACT_CHECK)],
                                        checker), "Lake artifact hashes")
    if NAT.parse(parse_json(checked), "Lake artifact hashes") == 0:
        raise Refusal("Lake artifact hashes", "no modules checked")


def _check_engine_run(native: EngineNative, pin: Pin, theorem: str, path: str,
                      *, instrumented: bool = False) -> None:
    target = native.record["target"]
    if target is not None and target != theorem:
        raise Refusal(f"{path}.target", "engine target differs from the case theorem")
    if native.record["stage"] == "arguments":
        return
    installation = f"{path}.installation"
    data = JSON_OBJECT.parse(native.record["installation"], installation)
    if not instrumented:
        reader = JSON_OBJECT.parse(data.get("reader"), f"{installation}.reader")
        revision = reader.get("revision")
        if not isinstance(revision, str) or not revision.startswith(pin.source_commit):
            raise Refusal(f"{installation}.reader.revision", "engine source differs from the pin")
        # The profile starts with the tag of the engine's toolchain: v4.36.0-rc1-Darwin-arm64-O2-minimal.
        profile = reader.get("executionProfile")
        tag = pin.lean_toolchain.rpartition(":")[2]
        if not isinstance(profile, str) or not profile.startswith(f"{tag}-"):
            raise Refusal(f"{installation}.reader.executionProfile", "engine toolchain differs from the pin")
    if data.get("bookManifestSha256") != pin.book_data_sha256:
        raise Refusal(f"{installation}.bookManifestSha256", "engine book data differs from the pin")


@dataclass(frozen=True)
class Staged:
    files: Mapping[InputRole, Path]
    digests: Mapping[InputRole, str]

    def filename(self, role: InputRole) -> str:
        if role not in self.files:
            raise Refusal(role.value, "required staged input is missing")
        return str(self.files[role])


def _stage(record: Record, work: Path) -> Staged:
    paths: dict[InputRole, Path] = {}
    digests: dict[InputRole, str] = {}
    for entry in record.inputs:
        if entry.role in paths:
            raise Refusal(entry.path, f"duplicate staged {entry.role.value}")
        file = _inside(work, entry.path)
        digest = _sha256(file)
        if digest != entry.sha256 or (entry.observed is not None and digest != entry.observed):
            raise Refusal(entry.path, "staged bytes differ from the reported digest")
        paths[entry.role], digests[entry.role] = file, digest
    return Staged(paths, digests)


def _check_authored(case: Case, run: Run, staged: Staged, texts: CaseTexts,
                    reference: Record | None = None) -> None:
    def check(role: InputRole, span: Span | None = None, text: bytes = texts.authored) -> None:
        if span is not None and not 0 <= span.start < span.end <= len(text):
            raise Refusal(role.value, "case span exceeds the authored file or is empty")
        authored = text if span is None else text[span.start:span.end]
        if authored not in Path(staged.filename(role)).read_bytes():
            raise Refusal(role.value, "staged input does not contain the authored bytes")

    match run.invocation.kind:
        case InvocationKind.INDEXED:
            check(InputRole.MANUSCRIPT)
        case InvocationKind.BOOK | InvocationKind.DRAFT:
            check(InputRole.SOURCE)
        case InvocationKind.EXPORT | InvocationKind.PROOF_TEXT:
            if run.invocation.kind is InvocationKind.PROOF_TEXT:
                check(InputRole.PROOF, case.proof_region)
            if run.page_form is PageForm.EARLY_PROOF_REJECTION:
                return
            if texts.removed:
                check(InputRole.PAGE, text=texts.engine_page)
            else:
                reading = case.expected if isinstance(case.expected, ExpectedReading) else reference
                statement = reading.statement if reading is not None else None
                heading = statement.span if (statement is not None
                                             and run.page_form is PageForm.BOOK_ENTRY_HEADING) else None
                check(InputRole.PAGE, heading)


def _replay(pinned: Pinned, run: Run, case: Case, staged: Staged, work: Path) -> Native:
    kind = run.invocation.kind
    theorem = ["--theorem", case.theorem]
    if run.side is Side.ENGINE:
        executable = pinned.executable(ExecutableRole.ENGINE)
        page = staged.filename(InputRole.PAGE)
        match kind:
            case InvocationKind.EXPORT:
                operand = ["--export", staged.filename(InputRole.EXPORT)]
            case InvocationKind.PROOF_TEXT:
                operand = ["--proof", staged.filename(InputRole.PROOF)]
            case _:
                raise AssertionError(f"unexpected engine invocation {kind}")
        result = _command([executable, "check", page, *theorem, *operand], work)
        return read_engine_native(JSON_OBJECT.parse(parse_json(result.stdout), "$"), result.returncode)

    checker = pinned.pin.checker_directory
    assert checker is not None
    executable = pinned.executable(ExecutableRole.ARTA_LEAN)
    match kind:
        case InvocationKind.INDEXED:
            operands = [staged.filename(InputRole.MANUSCRIPT), *theorem]
        case InvocationKind.BOOK | InvocationKind.DRAFT:
            junk = run.invocation.junk
            assert junk is not None
            operands = [staged.filename(InputRole.SOURCE), f"--junk={junk.value}"]
            if run.invocation.prose_strict:
                operands.append("--prose-strict")
            if kind is InvocationKind.DRAFT:
                operands.append("--not-a-book")
        case _:
            raise AssertionError(f"unexpected Arta Lean invocation {kind}")
    result = _command(["lake", "env", executable, "check", *operands, "--json"],
                      Path(checker))
    replay = read_arta_lean_native(JSON_OBJECT.parse(parse_json(result.stdout), "$"), result.returncode)
    if replay.record["mode"] != run.invocation.mode.value or (
            kind is InvocationKind.INDEXED and replay.record["target"] != case.theorem):
        raise Refusal("replay", "the untouched reader reported a different mode or indexed theorem")
    return replay


def _native_differences(record: Record, replay: Native, work: Path) -> tuple[Difference, ...]:
    supplied = dict(record.native.record)
    actual = dict(replay.record)
    if record.invocation.mode is Mode.F:
        for fields in (supplied, actual):
            target = fields.get("target")
            if isinstance(target, str):
                file = Path(target)
                if file.is_absolute() and file.is_relative_to(work):
                    fields["target"] = file.relative_to(work).as_posix()
    return tuple(Difference("$.native", field, None, supplied.get(field), actual.get(field))
                 for field in sorted(supplied.keys() | actual.keys())
                 if supplied.get(field) != actual.get(field))


def _observe(pinned: Pinned, case: Case, run: Run, index: int, case_file: Path,
             texts: CaseTexts, work: Path, reference: Record | None = None) -> Observation:
    evidence: Observed | None = None
    try:
        if pinned.pin.edition != case.edition:
            raise Refusal("edition", "case differs from the pinned edition")
        if _sha256(pinned.file) != pinned.digest:
            raise Refusal("pin", "pin file changed after loading")
        _verify_executables(pinned)
        output = work / "record.json"
        adapter = pinned.executable(ExecutableRole.ADAPTER)
        result = _command([adapter, "--case", str(case_file), "--run", str(index),
                           "--pin", str(pinned.file), "--work", str(work), "--out", str(output)],
                          work)
        _require_success(result, "adapter")
        record = parse_record(_inside(work, output.name).read_bytes())
        if isinstance(record, FormatError):
            raise Refusal("record", str(record))
        if (record.side, record.case, record.theorem, record.invocation, record.pin, record.schema) != (
                run.side, case.id, case.theorem, run.invocation, pinned.digest, pinned.pin.record_schema):
            raise Refusal("record", "reported identity differs from the selected case, run, or pin")
        if isinstance(record.native, EngineNative):
            observer = record.observer_evidence
            assert observer is not None
            _check_engine_run(record.native, pinned.pin, case.theorem, "$.native.engine.record")
            # The adapter's paired-run agreement was already checked by parse_record.
            _check_engine_run(observer.run, pinned.pin, case.theorem, "$.observerEvidence.record",
                              instrumented=True)
        staged = _stage(record, work)
        _check_authored(case, run, staged, texts, reference)
        _verify_executables(pinned)
        replay = _replay(pinned, run, case, staged, work)
        staged = _stage(record, work)
        compared = texts.record_in_authored_text(record) if run.side is Side.ENGINE else record
        evidence = Observed(compared, replay, staged.digests, _native_differences(record, replay, work))
        if (replay.outcome, replay.stages) != (record.outcome, record.stages):
            return Inconclusive("replay: the untouched reader's outcome or stages differ", evidence)
        if isinstance(replay, EngineNative):
            assert isinstance(record.native, EngineNative)
            _check_engine_run(replay, pinned.pin, case.theorem, "replay")
            check_engine_input_digests(replay, staged.digests, "replay.inputs")
            for field in ("verdict", "stage", "target"):
                if replay.record[field] != record.native.record[field]:
                    raise Refusal(f"replay.{field}", "differs from the reported untouched run")
            if (replay.cause_code != record.native.cause_code or
                    (replay.cause_code in KNOWN_ENGINE_CODES
                     and replay.record["cause"] != record.native.record["cause"])):
                raise Refusal("replay.cause", "differs from the reported untouched run")
            if any(replay.observed_inputs.get(item.role) != item.observed for item in record.inputs):
                raise Refusal("replay.inputs", "observed input digests differ from the reported untouched run")
        return evidence
    except (Refusal, OSError, UnicodeDecodeError, subprocess.TimeoutExpired) as error:
        return Inconclusive(str(error), evidence)


def _render_result(result: CaseResult, observations: Mapping[RunKey, Observation]) -> JSON:
    runs: list[JSON] = []
    for run in result.runs:
        observation = observations.get(run_key(run.run))
        observed = observation.evidence if isinstance(observation, Inconclusive) else observation
        evidence: JSON = None
        if observed is not None:
            record = observed.record
            evidence = {
                "inputSha256": {role.value: digest for role, digest in observed.input_sha256.items()},
                "native": NATIVE.render(record.native),
                "observerEvidence": OBSERVER_EVIDENCE.render(record.observer_evidence)
                if record.observer_evidence is not None else None,
                "untouched": NATIVE.render(observed.untouched),
                "nativeDifferences": [DIFFERENCE.render(diff) for diff in observed.native_differences],
            }
        runs.append({"side": run.run.side.value, "invocation": run.run.invocation.kind.value,
                     "decision": run.decision.value, "cause": run.cause,
                     "differences": [DIFFERENCE.render(diff) for diff in run.differences],
                     "allowance": ALLOWANCE.render(run.allowance) if run.allowance is not None else None,
                     "evidence": evidence})
    return {"case": result.case, "decision": result.decision.value, "runs": runs}


@contextmanager
def _scratch(keep: bool) -> Iterator[Path]:
    parent = CHECKER / ".cache/arta-conformance"
    parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    fd = os.open(parent, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as error:
            raise Refusal("scratch", "another conformance runner owns the scratch directory") from error
        for path in parent.iterdir():
            if path.name.startswith("run-") and path.is_dir() and not path.is_symlink():
                shutil.rmtree(path)
        scratch = Path(tempfile.mkdtemp(prefix="kept-" if keep else "run-", dir=parent))
        try:
            yield scratch
        finally:
            if keep:
                print(f"Kept {scratch}", file=sys.stderr)
            else:
                shutil.rmtree(scratch)
    finally:
        os.close(fd)


def _reference(case: Case, pins: Mapping[Side, Pinned]) -> Record | None:
    if not isinstance(case.expected, FrozenReference):
        return None
    path = _inside(CONFORMANCE, case.expected.path)
    try:
        raw = gzip.decompress(path.read_bytes())
    except (OSError, EOFError, zlib.error) as error:
        raise Refusal(case.expected.path, f"cannot read frozen reference: {error}") from error
    record = parse_record(raw)
    if isinstance(record, FormatError) or (record.case, record.theorem) != (case.id, case.theorem):
        raise Refusal(case.expected.path, "frozen reading is malformed or has a different identity")
    if record.outcome is Outcome.INCONCLUSIVE:
        raise Refusal(case.expected.path, "frozen reference is inconclusive")
    if record.invocation.mode is not Mode.F or [item.sha256 for item in record.inputs
                                               if item.role is InputRole.SOURCE] != [case.text_sha256]:
        raise Refusal(case.expected.path, "frozen reference has no matching F source digest")
    reference_pin = pins.get(record.side)
    if reference_pin is None or record.pin != reference_pin.digest:
        raise Refusal(case.expected.path, "frozen reference differs from the pin for its side")
    return record


def listed_cases(directory: Path) -> tuple[Path, ...]:
    """The case files that the folder's list names. Each of them is there, and the folder holds no other,
    so a case that is lost, misplaced or not listed is a refusal and not a run with one case fewer."""
    index = directory / CASE_LIST
    names = parse_case_list(index.read_bytes())
    if isinstance(names, FormatError):
        raise Refusal(str(index), str(names))
    case_files = tuple(directory / name / "case.json" for name in names)
    listed = {*case_files, *(file.parent for file in case_files)}
    present = {*directory.rglob("case.json"), *(entry for entry in directory.iterdir() if entry.is_dir())}
    for what, paths in (("absent", set(case_files) - present), ("not listed", present - listed)):
        if paths:
            raise Refusal(str(index), f"{what}: " + ", ".join(
                path.relative_to(directory).as_posix() for path in sorted(paths)))
    return case_files


def _run_cases(pair: Pair, directory: Path, release: Release, mode: Mode | None, work: Path) -> int:
    verified: dict[Side, Inconclusive | None] = {}

    def verify(installation: Pinned) -> Inconclusive | None:
        side = installation.pin.side
        if side in verified:
            return verified[side]
        try:
            _verify_executables(installation)
            _verify_checker(installation)
        except (Refusal, OSError, UnicodeDecodeError, subprocess.TimeoutExpired) as error:
            verified[side] = Inconclusive(str(error))
        else:
            verified[side] = None
        return verified[side]

    arta_lean = pair.pins.get(Side.ARTA_LEAN)
    checker = Path(arta_lean.pin.checker_directory or CHECKER) if arta_lean else CHECKER
    case_files = listed_cases(directory)
    unknown = {allowance.case for allowance in pair.allowances} - {file.parent.name for file in case_files}
    if unknown:
        raise Refusal("$.allowances", f"no such case: {', '.join(sorted(unknown))}")
    ran = False
    qualified = True
    for case_file in case_files:
        try:
            parsed = parse_case(case_file.read_bytes())
            if isinstance(parsed, FormatError):
                raise Refusal(str(case_file), str(parsed))
            if parsed.id != case_file.parent.name:
                raise Refusal(str(case_file), f"expected the case of its folder, found {parsed.id}")
            selected = [(i, run) for i, run in enumerate(parsed.runs)
                        if mode is None or mode is run.invocation.mode]
            if not selected:
                continue
            ran = True
            print(f"Checking {parsed.id}", file=sys.stderr, flush=True)
            text = _inside(checker, parsed.text).read_bytes()
            if hashlib.sha256(text).hexdigest() != parsed.text_sha256:
                raise Refusal(parsed.text, "authored bytes differ from the case digest")
            texts = case_texts(parsed, case_file, text)
            reference = _reference(parsed, pair.pins)
            observations: dict[RunKey, Observation] = {}
            for i, run in selected:
                pinned = pair.pins.get(run.side)
                if pinned is None:
                    observation: Observation = Inconclusive(f"no pin for {run.side.value}")
                elif (failure := verify(pinned)) is not None:
                    observation = failure
                else:
                    scratch = Path(tempfile.mkdtemp(prefix=f"{parsed.id}-{i}-", dir=work))
                    try:
                        observation = _observe(pinned, parsed, run, i, case_file, texts, scratch, reference)
                    finally:
                        if work.name.startswith("run-"):
                            shutil.rmtree(scratch)
                observations[run_key(run)] = observation
            case = replace(parsed, runs=tuple(run for _, run in selected),
                           shared_context=parsed.shared_context and len(selected) > 1)
            result = judge(case, observations, pair.allowances, release, text=text,
                           reference=reference, renamed_constants=pair.renamed_constants)
            print(json.dumps(_render_result(result, observations), ensure_ascii=False), flush=True)
            qualified &= result.decision in (Decision.PASS, Decision.ALLOWED)
        except (Refusal, OSError, UnicodeDecodeError) as error:
            print(json.dumps({"case": case_file.parent.name,
                              "decision": Decision.INCONCLUSIVE.value, "cause": str(error)}),
                  flush=True)
            qualified = False
    if not ran and qualified:
        raise Refusal(str(directory), "no cases match the selected mode")
    return 0 if qualified else 1


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pair", required=True, type=Path)
    parser.add_argument("--cases", required=True, type=Path)
    parser.add_argument("--release", required=True)
    parser.add_argument("--mode", choices=[mode.value for mode in Mode])
    parser.add_argument("--definition", type=Path, help="Definition checkout matching the pinned edition")
    parser.add_argument("--keep", action="store_true", help="retain the staged evidence for inspection")
    args = parser.parse_args()
    try:
        definition = args.definition.resolve() if args.definition is not None else None
        pair = _load_pair(args.pair.resolve(), definition)
        release = RELEASE.parse(args.release, "--release")
        mode = Mode(args.mode) if args.mode else None
        with _scratch(args.keep) as work:
            return _run_cases(pair, args.cases.resolve(), release, mode, work)
    except (Refusal, OSError, UnicodeDecodeError, subprocess.TimeoutExpired) as error:
        print(json.dumps({"case": None, "decision": Decision.INCONCLUSIVE.value, "cause": str(error)}),
              flush=True)
        return 1


if __name__ == "__main__":
    sys.exit(main())

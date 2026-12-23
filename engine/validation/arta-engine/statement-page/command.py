"""Check the public executable against the registered standalone book and the real verified kernels.

These are the cases that need of the registered book only what this checkout publishes: the
parallelogram entry's statement, challenge and exported proof, and the other entries' pinned
metadata. The cases that need the other ten entries' statements and exports are not published.

Every case's exit status and record, without the installation and without file paths, is compared
with answers.ndjson beside this file: a change to a public answer shows as a changed row.
`--write-answers` rewrites that file instead.
"""
import hashlib
import json
import os
from pathlib import Path
from shlex import quote
from shutil import copy2
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory, TemporaryFile
from time import monotonic, sleep

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE.parent / "modules/parallelogram"))
sys.path.insert(0, str(ROOT))
from engine.gate import Compiler, build_compiler, in_slot
from record import VERDICT_EXITS, parse_record, read_record, retained_solution
from stage_book import exported

ANSWERS = HERE / "answers.ndjson"
# The registered book the installation reads, one directory per entry of engine/runtime/book.json.
BOOK = ROOT / ".cache/public-check-book"
# The launcher fixes this environment before Lean starts; the hostile runs try to override it.
HOSTILE = {"LEAN_ABORT_ON_PANIC": "0", "LEAN_NUM_THREADS": "64"}
# The native pair each has a five-minute kernel allowance. The outer bound must also
# cover hashing and comparing both 61 MB streams before those checkers start.
REPLAY_TIMEOUT_SECONDS = 20 * 60


def check_environment(work: Path, **settings: str) -> dict[str, str]:
    """Keep temporary files in the control's scratch directory even with a fixed environment."""
    return {**settings, "TMPDIR": str(work)}


def check_transport(record: dict[str, object], code: int) -> None:
    def line(value: object) -> bytes:
        return json.dumps(value).encode() + b"\n"

    packet = line(record)
    del_cause = dict(record)
    del del_cause["cause"]
    for raw, status in [(packet + packet, code), (packet[:-1], code), (packet, -1),
                        (line({**record, "extra": True}), code), (line({**record, "verdict": "unknown"}), code),
                        (line(del_cause), code), (line({**record, "stage": None}), code),
                        (line({**record, "exitCode": -1}), -1), (b'{"cause":"second",' + packet[1:], code)]:
        try:
            read_record(raw, status)
        except ValueError:
            continue
        raise ValueError(f"accepted a malformed public result: {raw!r}, status={status}")


def check_statement_limit(reader: Path, work: Path, source: Path, target: str) -> None:
    """Only the page at the limit should reach the deliberately missing proof."""
    limit = 65536
    page = source.read_bytes().ljust(limit, b" ")
    statement = work / "padded.arta"
    missing = work / "missing.ndjson"
    statement.write_bytes(page)
    exact = run(reader, work, [str(statement), "--export", str(missing)], 2)
    inputs = exact["inputs"]
    if (exact["stage"] != "proof input" or not isinstance(inputs, list)
            or inputs[0]["observedSha256"] != hashlib.sha256(page).hexdigest()):
        raise ValueError(f"the complete {limit}-byte page did not reach proof input: {exact}")

    for name, data, selector in [
        ("one byte over", page + b" ", []),
        ("invalid UTF-8 past the limit", page + b"\xc3", []),
        ("split UTF-8", page[:-1] + "é".encode(), ["--theorem", target]),
    ]:
        statement.write_bytes(data)
        completed = subprocess.run([reader, "check", statement, *selector, "--export", missing],
                                   cwd=work, capture_output=True, timeout=60)
        record = read_record(completed.stdout, completed.returncode).fields
        inputs = record["inputs"]
        if (completed.returncode != 1 or record["verdict"] != "refused" or record["stage"] != "statement input"
                or f"{limit} bytes" not in str(record["cause"]) or not isinstance(inputs, list)
                or any(item["observedSha256"] is not None for item in inputs) or record["kernel"] is not None):
            raise ValueError(f"{name} did not stop at statement input: {record}")

    # Opening this FIFO for reading would wait for a writer that never comes.
    fifo = work / "fifo.arta"
    os.mkfifo(fifo)
    for path, stdin in [(fifo, None), (Path("/dev/stdin"), page + b" ")]:
        completed = subprocess.run([reader, "check", path, "--export", missing],
                                   cwd=work, capture_output=True, timeout=10, input=stdin)
        record = read_record(completed.stdout, completed.returncode).fields
        if (completed.returncode != 2 or record["verdict"] != "no verdict" or record["stage"] != "statement input"
                or record["cause"] != f"expected a regular file: {path}" or record["kernel"] is not None
                or record["inputs"] != [{"file": str(path), "kind": "statement", "observedSha256": None},
                                        {"file": str(missing), "kind": "export", "observedSha256": None}]):
            raise ValueError(f"{path} did not stop unread at statement input: {record}")


def check_qualifications() -> None:
    example_file = ROOT / ".cache/arta-runtime/record-examples.ndjson"
    seen: set[str] = set()
    for packet in example_file.read_bytes().splitlines(keepends=True):
        fields = parse_record(packet).fields
        label = fields["verdict"]
        if not isinstance(label, str) or fields["exitCode"] != VERDICT_EXITS[label]:
            raise ValueError(f"example disagrees with the published verdict exits: {label!r}")
        seen.add(label)
    if seen != set(VERDICT_EXITS):
        raise ValueError("the checked record examples omit a public verdict")


def startup_header(work: Path) -> None:
    subprocess.run(["lake", "-d", "engine/runtime", "env", "lean", "-DwarningAsError=true", "--run",
                    "engine/runtime/FinalRecordSchema.lean", "--startup-header", work / "arta_startup_record.h"],
                   cwd=ROOT, check=True, timeout=300)


def check_startup_failure(work: Path, compiler: Compiler) -> dict[str, object]:
    """A launcher that cannot re-execute itself prints the installation record before Lean starts."""
    exe = work / "startup-failure"
    subprocess.run([compiler.path, "-Wall", "-Werror", "-Dexecve=arta_test_execve", "-I", work,
                    ROOT / "engine/runtime/launch.c", HERE / "StartupFailure.c", "-o", exe],
                   env={**os.environ, **compiler.settings}, check=True, timeout=120)
    halted = subprocess.run([exe], env=check_environment(work), cwd=work, capture_output=True, timeout=10)
    record = read_record(halted.stdout, halted.returncode).fields
    if record["stage"] != "installation" or record["verdict"] != "no verdict" or not halted.stderr:
        raise ValueError("failure before Lean startup lost its installation record or OS diagnostic")
    return record


def check_panic(work: Path, reader: Path, statement: Path, solution: Path, compiler: Compiler) -> None:
    """Panic after a real successful check, immediately before its record would be emitted."""
    print("Checking a panic in the public driver before it emits an acceptance", flush=True)
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True, timeout=60).strip())
    lib = ROOT / "engine/runtime/.lake/build/lib"
    main = (ROOT / "ArtaEngine/Main.lean").read_text()
    emit = "  try record.emit"
    if main.count(emit) != 1:
        raise ValueError("cannot locate the driver's record emission")
    source = work / "ArtaEngine/Main.lean"
    source.parent.mkdir()
    source.write_text(main.replace(emit, '  if record.verdict == .accepted then\n'
                                   '    IO.eprintln (panic! s!"panic before emitting acceptance: {record.verdict.word}" : String)\n' + emit))
    runtime = work / "arta-runtime"
    runtime.mkdir()
    exe = runtime / "arta"
    subprocess.run([prefix / "bin/lean", "-R", work, "-c", work / "Main.c", source],
                   env={**os.environ, "LEAN_PATH": str(lib / "lean")}, check=True, timeout=300)
    subprocess.run([prefix / "bin/leanc", "-O2", "-Dmain=arta_lean_main", "-c", work / "Main.c",
                    "-o", work / "Main.o"], check=True, timeout=300)
    subprocess.run([compiler.path, "-O2", "-Wall", "-Werror", "-I", work, "-c", ROOT / "engine/runtime/launch.c",
                    "-o", work / "launch.o"], env={**os.environ, **compiler.settings}, check=True, timeout=120)
    subprocess.run([prefix / "bin/leanc", work / "Main.o", work / "launch.o", lib / "libartaRuntime_ArtaEngine.a",
                    lib / "libartaRuntime_ArtaReader.a", "-linitialize_minimal", "-o", exe], check=True, timeout=300)
    stamp = json.loads((reader.parent / "reader-build.json").read_text())
    stamp["sha256"] = hashlib.sha256(exe.read_bytes()).hexdigest()
    (runtime / "reader-build.json").write_text(json.dumps(stamp))
    copy2(reader.parent / "book.json", runtime / "book.json")
    for folder in ("arta-kernel", "public-check-book"):
        (work / folder).symlink_to(reader.parent.parent / folder, target_is_directory=True)
    halted = subprocess.run([exe, "check", statement, "--export", solution], cwd=work,
                            env=check_environment(work, **HOSTILE), capture_output=True, timeout=REPLAY_TIMEOUT_SECONDS)
    if (halted.returncode in {0, 1} or b"accepted" in halted.stdout
            or b"Checking input records" not in halted.stderr or b"panic before emitting acceptance" not in halted.stderr):
        raise ValueError(f"panic control: exit {halted.returncode}, {halted.stdout!r}, {halted.stderr[-1000:]!r}")


def check_replayed(record: dict[str, object], work: Path, submitted: Path) -> None:
    """A record whose check reached the kernel binds the solution it replayed, kept in the run's
    directory, and an export is replayed exactly as submitted."""
    if record["kernel"] is None:
        return
    if retained_solution(parse_record(json.dumps(record).encode() + b"\n"), work) != submitted.read_bytes():
        raise ValueError(f"the retained solution differs from the submitted export {submitted}")


def run(binary: Path, work: Path, args: list[str], code: int,
        *, hostile: bool = False) -> dict[str, object]:
    settings = {**HOSTILE, "LEAN_PATH": str(work), "PATH": str(work)} if hostile else {}
    completed = subprocess.run([binary, "check", *args], cwd=work, env=check_environment(work, **settings),
                               capture_output=True, timeout=REPLAY_TIMEOUT_SECONDS)
    if completed.returncode != code:
        raise ValueError(f"expected exit {code}, got {completed.returncode}: {completed.stdout!r} {completed.stderr!r}")
    record = read_record(completed.stdout, completed.returncode).fields
    if "--export" in args:
        check_replayed(record, work, Path(args[args.index("--export") + 1]))
    return record


def check_one_byte_mutation(record: dict[str, object], work: Path) -> None:
    """Changing one byte of the retained solution makes the record's check fail, and restoring it
    makes the check pass again."""
    parsed = parse_record(json.dumps(record).encode() + b"\n")
    bound = record["solution_export"]
    if not isinstance(bound, dict):
        raise ValueError("an accepted record binds no replayed solution")
    # Reading through the record's check first confines the path the mutation then writes to.
    original = retained_solution(parsed, work)
    retained = work / str(bound["file"])
    middle = len(original) // 2
    retained.write_bytes(original[:middle] + bytes([original[middle] ^ 0x01]) + original[middle + 1:])
    try:
        retained_solution(parsed, work)
    except ValueError as refusal:
        if "differs from the record's digest" not in str(refusal):
            raise
    else:
        raise ValueError("a one-byte change to the retained solution passed the record's check")
    finally:
        retained.write_bytes(original)
    retained_solution(parsed, work)


def interrupt_replay(reader: Path, work: Path, source: Path, proof: Path,
                     interrupt: signal.Signals) -> dict[str, object]:
    with TemporaryFile() as diagnostic, subprocess.Popen(
        [reader, "check", source, "--export", proof], cwd=work, env=check_environment(work),
        stdout=subprocess.PIPE, stderr=diagnostic,
    ) as driver:
        try:
            deadline = monotonic() + 600
            while b"Checking input records\n" not in os.pread(diagnostic.fileno(), 8192, 0):
                if driver.poll() is not None or monotonic() >= deadline:
                    raise ValueError("the driver never reached the kernel supervisor")
                sleep(0.01)
            driver.send_signal(interrupt)
            output, _ = driver.communicate(timeout=15)
        finally:
            if driver.poll() is None:
                driver.terminate()
                try:
                    driver.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    driver.kill()
                    driver.wait()
        record = read_record(output, driver.returncode).fields
        check_replayed(record, work, proof)
        if (driver.returncode, record["verdict"], record["pages"]) != (2, "no verdict", None):
            raise ValueError(f"interruption licensed a verdict or page: {record}")
        if record["stage"] != "kernel" or "interrupt" not in str(record["cause"]):
            raise ValueError(f"unexpected interruption result: {record['cause']!r}, kernel={record['kernel']!r}")
        return record


def answer(case: str, code: int, record: dict[str, object], places: dict[str, Path]) -> str:
    """One answers row: the case, its exit and its record, without the installation or any file path."""
    # The launcher resolves its installation path. Both spellings denote the same fixture.
    spellings = ((str(path), name) for name, place in places.items() for path in (place, place.resolve()))
    spelled = sorted(spellings, key=lambda p: -len(p[0]))

    def scrub(value: object) -> object:
        if isinstance(value, str):
            for place, name in spelled:
                value = value.replace(place, name)
            return value
        if isinstance(value, list):
            return [scrub(item) for item in value]
        if isinstance(value, dict):
            return {key: scrub(item) for key, item in value.items() if key not in {"installation", "file"}}
        return value

    return json.dumps({"case": case, "exit": code, "record": scrub(record)}, ensure_ascii=False) + "\n"


def published_export(work: Path) -> Path:
    """Write the parallelogram's exported proof as this checkout publishes it, the golden prefix and
    then the solution tail, into `work`, and return its path. A registration producer may stage a
    proof that differs from it in a bound variable's name, and the answers record the digest of the
    proof each case submits."""
    proof = work / "published-solution.ndjson"
    with proof.open("wb") as stream:
        stream.writelines(exported("solution-tail.ndjson"))
    return proof


def private_installation(work: Path, reader: Path, fixture: Path) -> Path:
    """Copy the installation into work/installation and return its reader, so that a control can damage
    the copy while the real installation stays available to the other checks. The copy has the reader
    with its build stamp and book manifest, links to the installed kernel's tools, and the registered
    book: `fixture`'s entry has its metadata copied and no challenge, and every other entry is linked."""
    private = work / "installation"
    runtime = private / "arta-runtime"
    runtime.mkdir(parents=True)
    binary = runtime / "arta"
    copy2(reader, binary)
    for file in ("reader-build.json", "book.json"):
        copy2(reader.parent / file, runtime / file)
    real_kernel = ROOT / ".cache/arta-kernel"
    priv_kernel = private / "arta-kernel"
    priv_kbin = priv_kernel / "bin"
    priv_kbin.mkdir(parents=True)
    for item in (real_kernel / "bin").iterdir():
        (priv_kbin / item.name).symlink_to(item)
    for file in ("installed.json", "cross-check"):
        copy2(real_kernel / file, priv_kernel / file)
    (priv_kernel / "verified").symlink_to(real_kernel / "verified", target_is_directory=True)
    (priv_kernel / "toolchain").symlink_to(real_kernel / "toolchain", target_is_directory=True)
    book = private / "public-check-book" / fixture.name
    book.mkdir(parents=True)
    for file in ("signatures.ndjson", "headings.json", "interface.bin", "printed.arta"):
        copy2(fixture / file, book / file)
    for entry in json.loads((runtime / "book.json").read_text()):
        if entry["name"] != fixture.name:
            (book.parent / entry["name"]).symlink_to(BOOK / entry["name"], target_is_directory=True)
    return binary


def complete_installation(work: Path, reader: Path, fixture: Path) -> Path:
    """Give the private reader the challenge it needs to reach the kernel."""
    binary = private_installation(work, reader, fixture)
    book = binary.parent.parent / "public-check-book" / fixture.name
    (book / "challenge.ndjson").symlink_to(fixture / "challenge.ndjson")
    return binary


def check_installation_path(work: Path, reader: Path, fixture: Path, proof: Path) -> None:
    print("Checking replay with an equals sign in the installation path", flush=True)
    binary = complete_installation(work / "prefix=arta", reader, fixture)
    record = run(binary, work, [str(fixture / "statement.arta"), "--export", str(proof)], 0)
    if record["kernel"] != "accepted":
        raise ValueError(f"the relocated kernel did not accept the registered proof: {record}")


def check_work_recovery(work: Path, reader: Path, fixture: Path, proof: Path) -> None:
    """A second check preserves live work and reclaims it once its driver dies."""
    print("Checking temporary input recovery after a driver crash", flush=True)
    binary = complete_installation(work, reader, fixture)
    installation = binary.parent.parent
    kernel = installation / "arta-kernel/bin/arta-kernel"
    kernel.unlink()
    marker = work / "input-copied"
    pending = work / "input-copy-pending"
    try_write = work / "try-late-snapshot"
    attempted = work / "late-snapshot-result"
    kernel.write_text(
        '#!/bin/sh\nset -eu\nfor input do :; done\n'
        'copy=$(mktemp "$TMPDIR/replay-input.XXXXXX")\n'
        'cp "$input" "$copy"\n'
        f'printf \'%s\\n%s\\n\' "$$" "$copy" > {quote(str(pending))}\n'
        f'mv {quote(str(pending))} {quote(str(marker))}\n'
        f'i=0; while [ ! -f {quote(str(try_write))} ] && [ "$i" -lt 600 ]; do sleep .1; i=$((i+1)); done\n'
        'if (printf "late copy" > "$TMPDIR/later.ndjson") 2>/dev/null; then result=written; else result=blocked; fi\n'
        f'printf "%s" "$result" > {quote(str(pending))}\n'
        f'mv {quote(str(pending))} {quote(str(attempted))}\n'
    )
    kernel.chmod(0o700)
    manifest = kernel.parent.parent / "installed.json"
    recorded: dict[str, str] = json.loads(manifest.read_text())
    recorded[kernel.name] = hashlib.sha256(kernel.read_bytes()).hexdigest()
    manifest.write_text(json.dumps(recorded))
    tmp = work / "temp files"
    tmp.mkdir(mode=0o700)
    env = {"TMPDIR": tmp.name}
    root = tmp.resolve() / f"arta-check-{os.geteuid()}"

    def start_check(remaining: set[str]) -> None:
        """A check that stops at its arguments leaves only the runs named in `remaining`."""
        completed = subprocess.run([reader, "check"], cwd=work, env=env, capture_output=True, timeout=10)
        record = read_record(completed.stdout, completed.returncode).fields
        if (record["verdict"], record["stage"]) != ("refused", "arguments"):
            raise ValueError(f"the recovery check did not reach argument parsing: {record}, {completed.stderr!r}")
        left = {entry.name for entry in root.iterdir()}
        if left != remaining:
            raise ValueError(f"the check left {sorted(left)} where {sorted(remaining)} should remain")

    pid = None
    with TemporaryFile() as diagnostic, subprocess.Popen(
        [binary, "check", fixture / "statement.arta", "--export", proof],
        cwd=work, env=env, stdout=subprocess.DEVNULL, stderr=diagnostic,
    ) as driver:
        try:
            deadline = monotonic() + 120
            while not marker.is_file():
                if driver.poll() is not None or monotonic() >= deadline:
                    raise ValueError(f"the kernel did not copy an input: {os.pread(diagnostic.fileno(), 8192, 0)!r}")
                sleep(0.02)
            pid_text, path = marker.read_text().splitlines()
            pid, copied = int(pid_text), Path(path)
            run_dir = root / copied.relative_to(root).parts[0]
            if not (run_dir / ".owner").is_file() or copied.stat().st_size != proof.stat().st_size:
                raise ValueError("the input copy is missing from the owned run")
            outside = work / "outside"
            outside.mkdir()
            witness = outside / "keep"
            witness.write_text("outside the temporary tree")
            (run_dir / "link").symlink_to(outside, target_is_directory=True)
            orphan = root / "run-ORPHAN"
            orphan.mkdir()
            (orphan / "copy").write_text("interrupted before creating the owner file")
            retired = root / "dead-CRASH1"
            retired.mkdir()
            (retired / "copy").write_text("interrupted during removal")
            owned = root / "dead-CRASH2"
            owned.mkdir()
            (owned / ".owner").touch()
            (owned / "copy").write_text("interrupted after the rename, before the owner file went")
            # A run beside a retired tree of the same suffix: renaming the run fails until the
            # retired tree is gone. Several pairs, since readdir's order is the file system's.
            for suffix in ("PAIR01", "PAIR02", "PAIR03", "PAIR04", "PAIR05", "PAIR06"):
                for prefix in ("run-", "dead-"):
                    (root / (prefix + suffix)).mkdir()
                    (root / (prefix + suffix) / "copy").write_text("left by an earlier check")

            start_check({run_dir.name})
            if not copied.is_file():
                raise ValueError("startup removed live work")
            driver.kill()
            driver.wait(timeout=10)
            if not copied.is_file():
                raise ValueError("the crash did not leave a copy for startup recovery")
            os.kill(pid, 0)
            start_check(set())
            if run_dir.exists() or witness.read_text() != "outside the temporary tree":
                raise ValueError("startup did not reclaim the abandoned run without following its symlink")
            os.kill(pid, 0)
            try_write.touch()
            deadline = monotonic() + 5
            while not attempted.is_file():
                if monotonic() >= deadline:
                    raise ValueError("the orphan kernel did not attempt its next snapshot")
                sleep(0.02)
            if attempted.read_text() != "blocked":
                raise ValueError("the orphan kernel could still write to the reclaimed run")
        finally:
            if driver.poll() is None:
                driver.terminate()
                driver.wait(timeout=15)
            if pid is not None and not attempted.is_file():
                try:
                    os.kill(pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass


def check_work_locations(work: Path, reader: Path) -> None:
    """A check refuses temporary work that others could replace, and passes through directories it
    may only search: an execute-only TMPDIR ancestor or working directory."""
    print("Checking where temporary work may go", flush=True)
    owned = f"arta-check-{os.geteuid()}"

    def start_check(tmp: Path, cwd: Path, refused: bool) -> None:
        completed = subprocess.run([reader, "check"], cwd=cwd, env={"TMPDIR": str(tmp)}, capture_output=True,
                                   timeout=10)
        record = read_record(completed.stdout, completed.returncode).fields
        expected = ("no verdict", "installation") if refused else ("refused", "arguments")
        if (record["verdict"], record["stage"]) != expected:
            raise ValueError(f"TMPDIR {tmp} from {cwd}: expected {expected}, got {record}, {completed.stderr!r}")
        if refused and b"preparing temporary work" not in completed.stderr:
            raise ValueError(f"TMPDIR {tmp} was refused for another reason: {completed.stderr!r}")
        if not refused and any((tmp / owned).iterdir()):
            raise ValueError(f"the check left work in {tmp / owned}")

    shared = work / "shared"
    shared.mkdir()
    shared.chmod(0o775)
    start_check(shared, work, refused=True)
    shared.chmod(0o1777)
    start_check(shared, work, refused=False)
    readable = work / "readable"
    # With umask 0002, a group-writable TMPDIR would cause refusal before the work-root checks.
    readable.mkdir(mode=0o700)
    (readable / owned).mkdir()
    (readable / owned).chmod(0o755)
    start_check(readable, work, refused=True)
    linked = work / "linked"
    linked.mkdir(mode=0o700)
    elsewhere = work / "elsewhere"
    elsewhere.mkdir(mode=0o700)
    (linked / owned).symlink_to(elsewhere, target_is_directory=True)
    start_check(linked, work, refused=True)
    if any(elsewhere.iterdir()):
        raise ValueError("the check followed a symlinked work root")
    search_only = work / "search-only"
    (search_only / "tmp").mkdir(mode=0o700, parents=True)
    search_only.chmod(0o100)
    try:
        start_check(search_only / "tmp", work, refused=False)
        start_check(work / "shared", search_only, refused=False)
    finally:
        search_only.chmod(0o700)


def main(write_answers: bool) -> None:
    compiler = build_compiler(os.environ)
    fixture = BOOK / "parallelogram"
    reader = ROOT / ".cache/arta-runtime/arta"
    source = (fixture / "statement.arta").resolve()
    target = (fixture / "target.txt").read_text().strip()
    check_qualifications()
    answers: list[str] = []
    with TemporaryDirectory() as launcher_work:
        work = Path(launcher_work)
        startup_header(work)
        answers.append(answer("startup failure", 2, check_startup_failure(work, compiler), {}))
        proof = published_export(work)
        check_installation_path(work, reader, fixture, proof)
        check_panic(work, reader, source, proof, compiler)
        with TemporaryDirectory(dir=work) as recovery:
            check_work_recovery(Path(recovery), reader, fixture, proof)
        with TemporaryDirectory(dir=work) as locations:
            check_work_locations(Path(locations), reader)
    with TemporaryDirectory() as temporary:
        work = Path(temporary)
        proof = published_export(work)
        places = {"$WORK": work, "$FIXTURE": fixture, "$ROOT": ROOT}

        def case(name: str, args: list[str], code: int, *, hostile: bool = False,
                 binary: Path = reader) -> dict[str, object]:
            print(f"Checking {name}", flush=True)
            record = run(binary, work, args, code, hostile=hostile)
            answers.append(answer(name, code, record, places))
            return record

        missing = str(work / "missing.ndjson")
        unread_missing = {"file": missing, "kind": "export", "observedSha256": None}
        invalid = case("no arguments", [], 1)
        if (invalid.get("stage"), invalid.get("exitCode")) != ("arguments", 1) or not invalid.get("cause"):
            raise ValueError("argument refusal lacks the attributed stage, cause or matching exit code")
        check_transport(invalid, 1)
        check_statement_limit(reader, work, source, target)
        ch3 = case("missing linear map noun",
                   [str(HERE / "linear-map-zero.arta"), "--theorem", "Corpus.Axler.linear_map_zero", "--export", missing], 2)
        if ch3["stage"] != "statement shaping" or "unavailable standing noun: a linear map from V to W" not in str(ch3["cause"]):
            raise ValueError(f"Ch3A did not reach the missing noun: {ch3}")
        # A malformed heading is refused at statement shaping, before a target is selected or the
        # proof is opened.
        para_src = source.read_text(encoding="utf-8")
        malformed_anchor = "  Then ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 ⋅ (‖u‖ ^ 2 + ‖v‖ ^ 2)."
        if malformed_anchor not in para_src:
            raise ValueError("missing parallelogram malformed-heading anchor")
        malformed_src = work / "malformed.arta"
        malformed_src.write_text(para_src.replace(malformed_anchor, "  Then 1 + = 2.", 1), encoding="utf-8")
        malformed = case("malformed heading",
                         [str(malformed_src), "--theorem", target, "--export", missing], 1)
        malformed_inputs = malformed["inputs"]
        if (malformed["verdict"] != "refused" or malformed["stage"] != "statement shaping"
                or "no leading row" not in str(malformed["cause"])
                or malformed["target"] is not None or malformed["kernel"] is not None
                or malformed["pages"] is not None
                or not isinstance(malformed_inputs, list) or malformed_inputs[1] != unread_missing):
            raise ValueError(f"malformed heading was not refused at statement shaping: {malformed}")
        changed = work / "changed.arta"
        changed.write_text(source.read_text().replace("‖u + v‖", "‖v + v‖"))
        altered = case("changed heading", [str(changed), "--theorem", target, "--export", missing], 1)
        if altered["stage"] != "challenge" or "registered interface differs" not in str(altered["cause"]):
            raise ValueError(f"changed heading did not reach interface comparison: {altered}")
        # Retitling or removing a registered heading's title is refused at interface comparison
        # before reading the proof, naming both titles.
        changed.write_text(source.read_text().replace("(parallelogram equality)", "(0 = 1)"))
        retitled = case("retitled heading", [str(changed), "--theorem", target, "--export", missing], 1)
        if (retitled["stage"] != "challenge"
                or "(parallelogram equality)" not in str(retitled["cause"])
                or "(0 = 1)" not in str(retitled["cause"])):
            raise ValueError(f"retitled heading did not refuse naming both titles: {retitled}")
        retitled_inputs = retitled["inputs"]
        if not isinstance(retitled_inputs, list) or retitled_inputs[1] != unread_missing:
            raise ValueError("retitled heading opened the proof before refusing the title")
        changed.write_text(source.read_text().replace(" (parallelogram equality)", ""))
        untitled = case("untitled heading", [str(changed), "--theorem", target, "--export", missing], 1)
        if (untitled["stage"] != "challenge"
                or "(parallelogram equality)" not in str(untitled["cause"])
                or "<untitled>" not in str(untitled["cause"])):
            raise ValueError(f"untitled heading did not refuse naming both titles: {untitled}")
        absent = "Corpus.Axler.absent"
        changed.write_text(source.read_text().replace("6.21 parallelogram", "6.21 absent"))
        implicit = case("unregistered heading", [str(changed), "--export", missing], 1)
        if implicit["stage"] != "target" or absent not in str(implicit["cause"]):
            raise ValueError(f"implicitly selected unregistered theorem lost its name: {implicit}")
        early = case("unknown theorem", [str(source), "--theorem", absent, "--export", missing], 1)
        if absent not in str(early["cause"]):
            raise ValueError("unregistered heading was not refused by name")
        if early["stage"] != "target":
            raise ValueError("unknown heading was not attributed to target selection")
        early_inputs = early["inputs"]
        unread = {"file": missing, "kind": "export", "observedSha256": None}
        if not isinstance(early_inputs, list) or early_inputs[1] != unread or early["holes"] is not None:
            raise ValueError("target selection opened the proof or invented a missing hole list")
        incomplete = case("missing proof", [str(source), "--export", missing], 2)
        if incomplete["target"] != target or incomplete["holes"] != [] or incomplete["stage"] != "proof input":
            raise ValueError("losing the proof discarded the frozen statement")
        # An input that is not a regular file gives no verdict at its input stage, unread; a FIFO
        # would block a reader that opened it.
        folder = work / "folder.arta"
        folder.mkdir()
        fifo = work / "fifo.ndjson"
        os.mkfifo(fifo)
        for name, args, stage, position in (
                ("statement that is a directory", [str(folder), "--theorem", target, "--export", str(proof)],
                 "statement input", 0),
                ("export that is a FIFO", [str(source), "--theorem", target, "--export", str(fifo)], "proof input", 1)):
            irregular = case(name, args, 2)
            irregular_inputs = irregular["inputs"]
            if (irregular["stage"] != stage or not str(irregular["cause"]).startswith("expected a regular file: ")
                    or not isinstance(irregular_inputs, list) or irregular_inputs[position]["observedSha256"] is not None):
                raise ValueError(f"the {name} was not refused unread at {stage}: {irregular}")
        # The preview refuses --proof while parsing arguments, before it reads any input.
        written = case("written proof", [str(source), "--proof", str(proof)], 1)
        if (written["stage"] != "arguments" or written["inputs"] != [None, None]
                or written["cause"] != "proof text is not supported in this preview; use --export"):
            raise ValueError(f"--proof was not refused before any input was read: {written}")
        bad = case("axiom as proof", [str(source), "--export", str(fixture / "challenge.ndjson")], 1)
        if bad["kernel"] != "refused" or bad["pages"] is not None or bad["stage"] != "kernel":
            raise ValueError("the submitted axiom was accepted as a theorem")
        # Replace Type u at the carrier binder by Sort (max (u+1) (u+1)). These
        # cells are the registered native export's type spine. Its proof is untouched.
        original = proof.read_bytes()
        before = b'{"thm":{"all":[83977],"levelParams":[2],"name":83977,"type":1056868,"value":1058156}}\n'
        if not original.endswith(before):
            raise ValueError("the registered native theorem changed")
        respelled = work / "level-spelling.ndjson"
        cells = [
            {"il": 311, "max": [17, 17]}, {"ie": 1058157, "sort": 311},
            {"ie": 1058158, "forallE": {"binderInfo": "implicit", "body": 1056866, "name": 5301, "type": 1058157}},
            {"ie": 1058159, "forallE": {"binderInfo": "implicit", "body": 1058158, "name": 501, "type": 14915}},
        ]
        with respelled.open("wb") as stream:
            stream.write(original[:-len(before)])
            for cell in cells:
                stream.write(json.dumps(cell, separators=(",", ":"), sort_keys=True).encode() + b"\n")
            stream.write(before.replace(b'"type":1056868', b'"type":1058159'))
        spelling = case("re-spelled universe", [str(source), "--export", str(respelled)], 1)
        if spelling["stage"] != "kernel" or spelling["kernel"] != "refused" or target not in str(spelling["cause"]):
            raise ValueError("a re-spelled universe in the solution was not refused by the kernel")
        for hostile in [False, True]:
            good = case("hostile environment" if hostile else "registered proof",
                        [str(source), "--require-unconditional", "--export", str(proof)], 0, hostile=hostile)
            if (good["kernel"] != "accepted" or good["target"] != target or good["holes"] != []
                    or good["Arta rules"] != {"result": "not checked", "reason": "no proof text"}):
                raise ValueError(f"registered native proof did not pass replay: {good}")
            pages = good["pages"]
            if not isinstance(pages, dict) or set(pages) != {"html", "plain"}:
                raise ValueError("missing checked statement editions")
            for page in pages.values():
                if hashlib.sha256(Path(page["file"]).read_bytes()).hexdigest() != page["observedSha256"]:
                    raise ValueError("published edition differs from its reported digest")
                edition_text = Path(page["file"]).read_text(encoding="utf-8")
                if "Reworded heading" in edition_text or "Printed heading" in edition_text:
                    raise ValueError("printed-verbatim parallelogram edition unexpectedly marked reworded")
            expected = [{"file": str(file), "kind": kind, "observedSha256": hashlib.sha256(file.read_bytes()).hexdigest()}
                        for file, kind in [(source, "statement"), (proof, "export")]]
            if good["inputs"] != expected:
                raise ValueError("reported digests differ from the consumed fixture")
            check_one_byte_mutation(good, work)
        answers.append(answer("interrupted kernel", 2,
                              interrupt_replay(reader, work, source, proof, signal.SIGTERM), places))
        # SIGINT, as a terminal sends it, stops the kernel stage the same way.
        answers.append(answer("interrupted kernel (SIGINT)", 2,
                              interrupt_replay(reader, work, source, proof, signal.SIGINT), places))
        # A page whose preamble declares a published source other than the pinned one, its Theorem
        # block verbatim, is refused at statement shaping before the proof is opened.
        source_anchor = "compass_book source Axler2024\n"
        if source_anchor not in para_src:
            raise ValueError("missing parallelogram published-source preamble anchor")
        source_mutated = work / "altered-source-preamble.arta"
        source_mutated.write_text(para_src.replace(source_anchor, "compass_book source Other2024\n", 1), encoding="utf-8")
        bad_source = case(
            "altered source preamble",
            [str(source_mutated), "--theorem", target, "--export", missing],
            1,
        )
        bad_source_inputs = bad_source["inputs"]
        if (bad_source["verdict"] != "refused" or bad_source["stage"] != "statement shaping"
                or "published source differs from its pin" not in str(bad_source["cause"])
                or bad_source["target"] is not None or bad_source["kernel"] is not None or bad_source["pages"] is not None
                or not isinstance(bad_source_inputs, list) or bad_source_inputs[1] != unread_missing):
            raise ValueError(f"altered source preamble was not refused at statement shaping: {bad_source}")
        # Each accepted run publishes in a directory of its own: the registered proof and the hostile
        # environment above.
        if len(list(work.glob("arta-page-*"))) != 2:
            raise ValueError("only the accepted runs should have published pages")
        isolated_reader = work / "arta"
        copy2(reader, isolated_reader)
        absent_installation = case("absent installation", [str(source), "--export", str(proof)], 2,
                                   binary=isolated_reader)
        expected_inputs = [{"file": str(file), "kind": kind, "observedSha256": None}
                           for file, kind in [(source, "statement"), (proof, "export")]]
        if absent_installation["inputs"] != expected_inputs or absent_installation["stage"] != "installation":
            raise ValueError("installation failure discarded the designated input filenames")
        # Damage a private installation while the real one stays available to other checks.
        binary = private_installation(work, reader, fixture)
        book = work / "installation/public-check-book" / fixture.name
        for damage in ["missing", "altered"]:
            if damage == "altered":
                (book / "challenge.ndjson").write_bytes(b"{}\n")
            stopped = case(f"{damage} installed challenge", [str(source), "--export", missing], 2, binary=binary)
            if (stopped["stage"] != "installation" or "challenge.ndjson" not in str(stopped["cause"])
                    or stopped["kernel"] is not None):
                raise ValueError(f"{damage} challenge was not attributed to the installation: {stopped}")
    recorded = "".join(answers)
    if write_answers:
        ANSWERS.write_text(recorded)
    elif ANSWERS.read_text() != recorded:
        raise ValueError(f"public answers differ from {ANSWERS.relative_to(ROOT)}:\n{recorded}")
    print("Public schema, stage attribution, target selection, replay, interruption, panic, startup failure"
          " and recorded answers passed.", flush=True)


if __name__ == "__main__":
    if not in_slot():
        sys.exit("run through the Arta Lean gate")
    match sys.argv[1:]:
        case []:
            main(write_answers=False)
        case ["--write-answers"]:
            main(write_answers=True)
        case _:
            sys.exit("usage: command.py [--write-answers]")

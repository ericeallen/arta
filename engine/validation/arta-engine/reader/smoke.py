"""Check fixed name resolution and wire-pool refusals against a fresh inert export."""

import json
import lzma
import os
from pathlib import Path
import shutil
import subprocess
import sys
import threading
import time
from tempfile import TemporaryDirectory
from typing import cast

from book_controls import article_readings, boundaries, paint_request
from client import Answer, BookRow, Graph, Instance, Json, Local, ROOT, Request, execute
sys.path.append(str(Path(__file__).resolve().parents[1]))  # validation/arta-engine, which holds refusal.py
from refusal import Refusal, answer_refusal, expect_refusals, no_verdict, refused  # noqa: E402

if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
from engine.gate import Supervised, run_supervised  # noqa: E402

# Bounds on `main`'s own launches (the step, reader runs included, took 9 s at fa18756e5).
PREFIX_SECONDS = 60
LEAN_SECONDS = 60
EXPORT_ROOTS_SECONDS = 900
SAME_ERASURE_SECONDS = 300
EXPORT_SECONDS = 600
FRAME_SECONDS = 10


def reads_nat(answer: Answer) -> bool:
    return answer["status"] == "read" and answer["nodes"][answer["closed"]] == ["const", ["Nat"], []]


def stream_frames(exe: Path, export: Path, nat: Request) -> None:
    line = json.dumps(nat, ensure_ascii=False).encode()
    quoted = json.dumps({**nat, "scope": {**nat["scope"], "scoped": [['"[' * 18 + '9' * 257]]}}).encode()
    cap = 65536
    limit = "notation search budget exhausted"
    # Each malformed frame is followed immediately by the same valid request. The empty frame and the lone
    # brace end the JSON text early, at offsets 1 and 2.
    # A request lacking a key, or whose scope names neither or both of a module and captured
    # bindings, is the producer's defect, never a reading under a default.
    lacking = [json.dumps({k: v for k, v in nat.items() if k != key}).encode() for key in ("quotation", "bookRows")]
    unscoped = {k: v for k, v in nat["scope"].items() if k not in ("module", "bindings")}
    scopes = [json.dumps({**nat, "scope": scope}).encode()
              for scope in (unscoped, {**unscoped, "module": [], "bindings": []})]
    unknown = [json.dumps({**nat, "scope": {**unscoped, key: [], extra: []}}).encode()
               for key in ("module", "bindings") for extra in ("bindigns", "options")]
    malformed = [(b'{"unexpected_field":1}', "unexpected reader input fields"),
                 (b"", "offset 1: unexpected end of input"), (b"{", "offset 2: unexpected end of input"),
                 (b"\xff", "invalid UTF-8 in reader request"),
                 (b"[" * 17 + b"]" * 17, limit), (b"1" * 257, limit), (b"1e257", limit),
                 (line.ljust(cap + 1), limit),
                 *((frame, "unexpected reader input fields") for frame in lacking + unknown),
                 *((frame, "scope needs exactly one of bindings and module") for frame in scopes)]
    anonymous: Request = {
        **nat, "nodes": [["sort", ["zero"]]],
        "telescope": [{"name": [], "type": 0, "value": None, "binder": "explicit",
                       "kind": "default", "nondep": None}],
    }
    cases: list[tuple[bytes, Refusal]] = [(bad, no_verdict(reason)) for bad, reason in malformed]
    cases.append((json.dumps(anonymous).encode(), refused("visible local has an anonymous name")))
    frames = [frame for bad, _ in cases for frame in (bad, line)]
    frames.extend([line.ljust(cap), quoted, line + b"\r", line])
    proc = run_supervised([exe, export], input=b"\n".join(frames), capture_output=True, timeout=30)
    answers: list[Answer] = [json.loads(value) for value in proc.stdout.splitlines()]
    if proc.returncode or len(answers) != len(frames):
        raise ValueError(f"{len(answers)} replies for {len(frames)} frames, exit {proc.returncode}: {proc.stderr!r}")
    reference = answers[-1]
    if not reads_nat(reference):
        raise ValueError(f"expected Nat from the unterminated final request, got {reference}")
    for i, (_, expected) in enumerate(cases):
        bad, following = answers[2*i:2*i+2]
        got = answer_refusal(bad)
        expect_refusals(f"frame {i}", [] if got is None else [got], [expected])
        if following != reference:
            raise ValueError(f"frame {i}: {bad}, followed by {following}")
    if any(reply != reference for reply in answers[-4:]):
        raise ValueError("the byte boundary, quoted text, CRLF or final EOF changed the reading")
    # The producer can wait for the limit reply before sending the rest of the line.
    limit_reply = {"status": "no verdict", "reason": limit}
    with Supervised([exe, export], timeout=2 * FRAME_SECONDS, stdin=subprocess.PIPE,
                    stdout=subprocess.PIPE) as reader:
        assert reader.stdin is not None and reader.stdout is not None
        deadline = time.monotonic() + FRAME_SECONDS
        reader.stdin.write(b" " * (cap + 1), deadline)
        if json.loads(reader.stdout.readline(deadline)) != limit_reply:
            raise ValueError("expected a single limit reply before LF")
        rest, _ = reader.communicate(b"ignored\n" + line + b"\n" + b" " * (cap + 1),
                                     deadline=time.monotonic() + FRAME_SECONDS)
        if reader.returncode or [json.loads(s) for s in (rest or b"").splitlines()] != [reference, limit_reply]:
            raise ValueError("draining an oversized frame changed its successor or replied twice at EOF")


def peak_memory(exe: Path, export: Path, request: Request) -> tuple[Answer, int]:
    """The reply to one request, and the peak resident bytes of the reader that gave it."""
    reader = subprocess.Popen([exe, export], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    assert reader.stdin is not None and reader.stdout is not None
    deadline = threading.Timer(60, reader.kill)
    deadline.start()
    try:
        reader.stdin.write(json.dumps(request, ensure_ascii=False).encode() + b"\n")
        reader.stdin.close()
        reply = reader.stdout.read()
        # wait4 reports this child's own peak, unlike RUSAGE_CHILDREN's maximum over all children.
        _, status, usage = os.wait4(reader.pid, 0)
        reader.returncode = os.waitstatus_to_exitcode(status)
    finally:
        deadline.cancel()
        reader.stdout.close()
    if reader.returncode:
        raise ValueError(f"reader exited {reader.returncode} on a {len(request['source'])}-character formula")
    return json.loads(reply), usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024)


def bounded_memory(exe: Path, export: Path, request: Request) -> None:
    """At one depth each, deep negations, conjunctions and implications read within 48 MiB of the
    reader's peak for 5,000 nested parentheses."""
    _, control = peak_memory(exe, export, {**request, "source": "(" * 5000 + "ℕ" + ")" * 5000})
    deep = {"negations": "∀ x : ℕ, " + "¬ " * 5000 + "x = x",
            "conjunctions": "∀ x : ℕ, " + " ∧ ".join(["x = x"] * 2500),
            "implications": "(" * 2500 + "ℕ" + " → ℕ)" * 2500}
    for form, source in deep.items():
        answer, peak = peak_memory(exe, export, {**request, "source": source})
        if answer["status"] != "read" or peak > control + 48 * 2**20:
            raise ValueError(f"{form}: {answer['status']} at {peak / 2**20:.0f} MiB, "
                             f"against {control / 2**20:.0f} MiB for nested parentheses")
    print("Deep negations, conjunctions and implications read within 48 MiB of nested parentheses.", flush=True)


def bounded_answer(exe: Path, export: Path, request: Request) -> None:
    """Each pair's implicit type repeats the type of the pairs inside it, so a pair nested k deep
    has a tree that grows with k squared and a graph that grows with k. Answer encoding charges each
    subterm it visits, so 100 nested pairs read while 1,000 nested pairs exhaust the budget; the
    elaboration step before encoding is not charged for that tree."""
    def pairs(k: int) -> Request:
        x = "(x, " * k + "x" + ")" * k
        return {**request, "source": f"∀ x : ℕ, {x} = {x}"}
    small, _ = peak_memory(exe, export, pairs(100))
    if small["status"] != "read" or len(small["nodes"]) != 4 * 100 + 11:
        raise ValueError(f"100 nested pairs: expected a 411-node reading, got {small}")
    large, _ = peak_memory(exe, export, pairs(1000))
    if large != {"status": "no verdict", "reason": "notation search budget exhausted"}:
        raise ValueError(f"1,000 nested pairs: expected no verdict within the allowance, got {large['status']}")
    print("Nested pairs read at 100 and get no verdict within the allowance at 1,000.", flush=True)


_SUBSCRIPTS = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")


def read_within(seconds: float, exe: Path, export: Path, request: Request, label: str) -> tuple[Answer, float]:
    """Send one request to a fresh reader and require an answer strictly within `seconds`."""
    line = json.dumps(request, ensure_ascii=False).encode() + b"\n"
    started = time.monotonic()
    try:
        done = run_supervised([exe, export], input=line, capture_output=True, timeout=seconds, check=True)
    except subprocess.TimeoutExpired as error:
        raise ValueError(f"{label}: exceeded {seconds:.1f} s") from error
    elapsed = time.monotonic() - started
    if elapsed >= seconds:
        raise ValueError(f"{label}: took {elapsed:.3f} s (limit {seconds:.1f} s)")
    answers = [cast(Answer, json.loads(row)) for row in done.stdout.splitlines()]
    if len(answers) != 1:
        raise ValueError(f"{label}: expected 1 reply, got {len(answers)}")
    return answers[0], elapsed


def under_binders_request(request: Request, binders: int) -> Request:
    """`u : ∀ (A : Type) (x_1 … x_k : Nat), A`, `v : Nat`, source `u = u`: depth-1 lookup weakens
    `u`'s type across `binders + 1` binders, isolating `Term.underM`."""
    nodes: Graph = [["const", ["Nat"], []], ["sort", ["succ", ["zero"]]], ["bvar", binders]]
    for i in range(binders, 0, -1):
        nodes.append(["forall", [f"x_{i}"], "explicit", 0, len(nodes) - 1])
    nodes.append(["forall", ["A"], "explicit", 1, len(nodes) - 1])
    locals_: list[Local] = [
        {"name": ["u"], "type": len(nodes) - 1, "value": None, "nondep": None, "binder": "explicit", "kind": "default"},
        {"name": ["v"], "type": 0, "value": None, "nondep": None, "binder": "explicit", "kind": "default"},
    ]
    return {**request, "source": "u = u", "nodes": nodes, "telescope": locals_}


def alias_chain_request(request: Request, aliases: int, *, with_zero: bool) -> Request:
    """`alias_0 := Nat`, …, `T := alias_{L-1}`, optional active `Zero T`, source `(0 : T)`:
    `Context.localInstance` walks every telescope slot via `c.lookup`."""
    nodes: Graph = [["const", ["Nat"], []], ["sort", ["succ", ["zero"]]], ["const", ["Zero"], [["zero"]]]]
    locals_: list[Local] = [{
        "name": ["T"] if aliases == 0 else ["alias_0"],
        "type": 1, "value": 0, "nondep": False, "binder": "explicit", "kind": "default",
    }]
    for i in range(1, aliases + 1):
        nodes.append(["local", i - 1])
        locals_.append({
            "name": ["T"] if i == aliases else [f"alias_{i}"],
            "type": 1, "value": len(nodes) - 1, "nondep": False, "binder": "explicit", "kind": "default",
        })
    instances: list[Instance] = []
    if with_zero:
        nodes.append(["local", aliases])
        nodes.append(["app", 2, len(nodes) - 1])
        locals_.append({
            "name": ["instZero"], "type": len(nodes) - 1, "value": None, "nondep": None,
            "binder": "instance", "kind": "implementationDetail",
        })
        nodes.append(["local", aliases + 1])
        instances.append({"term": len(nodes) - 1, "class": ["Zero"]})
    return {**request, "source": "(0 : T)", "nodes": nodes, "telescope": locals_, "instances": instances}


def bounded_binders(exe: Path, export: Path, request: Request) -> None:
    """Eager `Fin.cases` in `Term.underM` and
    `Telescope.lookup` doubled reader time per binder / telescope slot (>120 s at 40)."""
    vars40 = " ".join(f"x{str(i).translate(_SUBSCRIPTS)}" for i in range(1, 41))
    cases: list[tuple[str, Request, str]] = [
        ("40-binder forall", {**request, "source": f"∀ {vars40} : ℕ, x₁ = x₁"}, "read"),
        ("40-binder for all", {**request, "source": f"for all {vars40} : ℕ, x₁ = x₁"}, "read"),
        ("40-binder weakening (underM)", under_binders_request(request, 40), "read"),
        ("40-alias (0 : T) with Zero T", alias_chain_request(request, 40, with_zero=True), "read"),
        ("40-alias (0 : T) without Zero T", alias_chain_request(request, 40, with_zero=False), "refused"),
    ]
    timings: list[str] = []
    for label, case, expected in cases:
        answer, elapsed = read_within(1.0, exe, export, case, label)
        if answer["status"] != expected:
            raise ValueError(f"{label}: expected {expected}, got {answer}")
        timings.append(f"{label}={elapsed:.3f}s")
    print(f"40-binder and 40-alias controls passed within 1 s ({', '.join(timings)}).", flush=True)


def linear_binders(exe: Path, export: Path, request: Request) -> None:
    """Written binders are checked against an index of the scope instead of rescanning it
    (40.8 s at 2,560 flat binders at 87f91a125). ScopeTests.lean counts the same growth in heartbeats."""
    vars2560 = " ".join(f"x{str(i).translate(_SUBSCRIPTS)}" for i in range(1, 2561))
    nested640 = "".join(f"∀ x{str(i).translate(_SUBSCRIPTS)} : ℕ, " for i in range(1, 641)) + "x₁ = x₁"
    cases: list[tuple[str, Request, str, str | None]] = [
        ("2560-binder forall", {**request, "source": f"∀ {vars2560} : ℕ, x₁ = x₁"}, "read", None),
        ("2560-binder forall-last", {**request, "source": f"∀ {vars2560} : ℕ, x₂₅₆₀ = x₁"}, "read", None),
        ("2560-binder for all", {**request, "source": f"for all {vars2560} : ℕ, x₁ = x₁"}, "read", None),
        ("2560-binder duplicate refusal", {**request, "source": f"∀ {vars2560} x₁ : ℕ, x₁ = x₁"},
         "refused", "formula binder already in scope: x₁"),
        ("640-binder nested forall", {**request, "source": nested640}, "read", None),
    ]
    timings: list[str] = []
    for label, case, expected, reason in cases:
        answer, elapsed = read_within(1.0, exe, export, case, label)
        if answer["status"] != expected or (reason is not None and answer.get("reason") != reason):
            raise ValueError(f"{label}: expected {expected} ({reason}), got {answer}")
        timings.append(f"{label}={elapsed:.3f}s")
    print(f"2,560-binder linear controls passed within 1 s ({', '.join(timings)}).", flush=True)


def export_roots(env: dict[str, str]) -> None:
    """Run ExportRoots.lean on the eleven registered headings' per-page exports, the shaped reference
    heading and the registered host, decompressed into a scratch file."""
    modules = ROOT / "validation/arta-engine/modules"
    pages = sorted(modules.glob("*/signatures.ndjson"))
    if len(pages) != 11:
        raise ValueError(f"expected the eleven registered headings' per-page exports, found {len(pages)}")
    with TemporaryDirectory() as directory:
        host = Path(directory) / "registered-host.ndjson"
        with lzma.open(modules / "parallelogram/registered-host.ndjson.xz") as packed, host.open("wb") as unpacked:
            shutil.copyfileobj(packed, unpacked)
        run_supervised(["lean", "-DwarningAsError=true", "--run", Path(__file__).with_name("ExportRoots.lean"),
                        *pages, modules / "parallelogram/reference-heading.ndjson", host],
                       env=env, check=True, timeout=EXPORT_ROOTS_SECONDS)


def kernel_levels(exe: Path, export: Path, request: Request) -> None:
    """A type is read at a sort whose level Lean's kernel identifies with its own, and refused at any
    other sort (TYPES-3-05). The pairs are SameTypeControls.lean's: `u` at `max u u`; `u` at `v`;
    `imax v (u+1)` at `max v (u+1)`, which Lean's `Level.isEquiv` identifies and the kernel does not;
    and `succ (imax vw vw)` at `max (succ (imax vw vw)) vw`, vw = `max v w`, which the kernel
    identifies and `Level.isEquiv` does not."""
    u: Json = ["param", ["u"]]
    v: Json = ["param", ["v"]]
    vw: Json = ["max", v, ["param", ["w"]]]
    top: Json = ["succ", ["imax", vw, vw]]
    cases: list[tuple[str, Json, Json, bool]] = [
        ("u at max u u", u, ["max", u, u], True),
        ("u at v", u, v, False),
        ("imax v (u+1) at max v (u+1)", ["imax", v, ["succ", u]], ["max", v, ["succ", u]], False),
        ("succ (imax vw vw) at max (succ (imax vw vw)) vw", top, ["max", top, vw], True),
    ]
    x: Local = {"name": ["x"], "type": 0, "value": None, "binder": "explicit", "kind": "default", "nondep": None}
    answers = execute(exe, export, [{**request, "source": "x", "nodes": [["sort", actual], ["sort", expected]],
                                     "telescope": [x], "expected": 1} for _, actual, expected, _ in cases])
    wrong = [f"{label}: {answer.get('status')} {answer.get('reason', '')}".rstrip()
             for (label, _, _, reads), answer in zip(cases, answers, strict=True)
             if answer.get("status") != ("read" if reads else "refused")
             or not (reads or answer.get("reason", "").startswith("no direct coercion"))]
    if wrong:
        raise ValueError(f"levels as the kernel compares them: {'; '.join(wrong)}")
    print("A type read at a sort the kernel identifies with its own reads, and at the others is refused.",
          flush=True)


def insertion_requests(request: Request) -> list[tuple[str, Request]]:
    """A prefix row makes the reader reparse each grouping of the same operands."""
    nodes: Graph = [["sort", ["zero"]], ["forall", ["p"], "explicit", 0, 0]]
    locals_: list[Local] = [{"name": [name], "type": i, "value": None, "nondep": None,
                             "binder": "explicit", "kind": "default"} for i, name in enumerate(("P", "f"))]
    pack: BookRow = {"owner": ["Book", "packing"], "target": 1, "nodes": nodes, "type": 1,
                     "group": "application", "groups": [], "tighter": [], "parameters": [0],
                     "pattern": {"written": "pack p", "symbols": [], "fields": [["p", "proposition"]]}}
    names = " ".join(f"x{str(i).translate(_SUBSCRIPTS)}" for i in range(100))
    cases = [
        ("binder", "∀ x" + "₀" * 5000 + " : ℕ, ¬ (pack P)"),
        ("numeral", "(" + "9" * 5000 + " = 9) ∧ (pack P)"),
        ("spaces", " " * 55000 + "¬ " * 5 + "(pack P)"),
        ("comment", "-- " + "a" * 55000 + "\n" + "¬ " * 5 + "(pack P)"),
        ("group", f"∀ {names} : ℕ, ¬ ¬ ¬ (pack P)"),
        ("long name", "∀ x" + "₁" * 20653 + ", (pack P)"),
        ("long name under negations", "∀ x" + "₁" * 20653 + ", " + "¬ " * 10 + "(pack P)"),
    ]
    return [(label, {**request, "nodes": nodes, "telescope": locals_, "bookRows": [pack], "source": source})
            for label, source in cases]


def bounded_insertions(exe: Path, export: Path, request: Request) -> None:
    for label, case in insertion_requests(request):
        # An oversized frame would give the same reply without reaching the parser.
        frame = json.dumps(case, ensure_ascii=False).encode()
        if len(frame) > 65536:
            raise ValueError(f"{label} exceeds the frame limit")
        start = time.monotonic()
        result = run_supervised([exe, export], input=frame + b"\n", capture_output=True, timeout=90, check=True)
        elapsed = time.monotonic() - start
        answer = json.loads(result.stdout, parse_int=str)
        print(f"Insertion {label} returned {answer['status']} in {elapsed:.3f} s", flush=True)
        if answer != {"status": "no verdict", "reason": "notation search budget exhausted"}:
            raise ValueError(f"{label} did not exhaust the shared search allowance")


_TWO_PAINTS = "\n  ".join([
    "ambiguous complete readings at bytes 29–41, rows [Book.paintOnce, Book.paint, Book.paintOnce, Book.paint] and "
    "[Book.paintOnce, Book.paint, Book.paint, Book.paintOnce]; parentheses required",
    "((((paint ((paint ((P)) once)))) ∧ ((paint ((paint ((P)) once))))))",
    "((((paint ((paint ((P)) once)))) ∧ ((paint ((paint ((P)))) once))))",
    "((((paint ((paint ((P)))) once)) ∧ ((paint ((paint ((P)) once))))))",
    "((((paint ((paint ((P)))) once)) ∧ ((paint ((paint ((P)))) once))))",
    "((paint ((((paint ((P)) once)) ∧ ((paint ((paint ((P)))))))) once))"])


def bounded_ambiguity(exe: Path, export: Path, request: Request) -> None:
    """Pin all five repairs at two conjuncts and exhaustion at eight with an admitted table."""
    two, _ = read_within(10.0, exe, export, paint_request(request, 2), "two ambiguous conjuncts")
    if two != {"status": "refused", "reason": _TWO_PAINTS}:
        raise ValueError(f"two ambiguous conjuncts changed their refusal: {two}")
    # BoundsTests.lean pins the search units. The timeout guards against hangs.
    eight, elapsed = read_within(45.0, exe, export, paint_request(request, 8), "eight ambiguous conjuncts")
    if eight != {"status": "no verdict", "reason": "notation search budget exhausted"}:
        raise ValueError(f"eight ambiguous conjuncts: expected search exhaustion, got {eight}")
    print(f"Eight ambiguous conjuncts answered {eight['status']} in {elapsed:.3f} s; two keep their refusal.", flush=True)


def check_equality_spend(log: Path) -> None:
    """A binder rename must leave the full request charge unchanged, even when both readings fit."""
    charges: list[int] = []
    for line in log.read_text().splitlines():
        _, units, status, _ = line.split("\t")
        if status != "read":
            raise ValueError(f"expected a measured reading for the 922-byte equality, got {line}")
        charges.append(int(units))
    different, same = charges
    if different != same:
        raise ValueError(f"922-byte equality spent {different} units with different names "
                         f"and {same} with the same name")
    print(f"Both 922-byte equality spellings spent {same} units.", flush=True)


def main() -> None:
    build = ROOT / ".cache/arta-reader"
    env = {**os.environ, "LEAN_PATH": str(build)}
    run_supervised(["lean", "-DwarningAsError=true", "--run", Path(__file__).with_name("InsertionTests.lean")],
                   env=env, check=True, timeout=LEAN_SECONDS)
    for source in ("TokenTests.lean", "BookInputTests.lean", "MeetTests.lean"):
        run_supervised(["lean", "-DwarningAsError=true", Path(__file__).with_name(source)],
                       env=env, check=True, timeout=LEAN_SECONDS)
    run_supervised(["lean", "-DwarningAsError=true", Path(__file__).with_name("ScopeTests.lean")],
                   env=env, check=True, timeout=LEAN_SECONDS)
    run_supervised(["lean", "-DwarningAsError=true", Path(__file__).with_name("ApplicationTests.lean")],
                   env=env, check=True, timeout=LEAN_SECONDS)
    export_roots(env)
    run_supervised(["lean", "-DwarningAsError=true", "--run", Path(__file__).with_name("SameErasure.lean")],
                   env=env, check=True, timeout=SAME_ERASURE_SECONDS)
    # 200 seeded random scopes, about 25 s interpreted, reach every binder refusal.
    run_supervised(["lean", "-DwarningAsError=true", "--run", Path(__file__).with_name("BinderIndexParity.lean"),
                    "200"], env=env, check=True, timeout=180)
    run_supervised(["lean", "-DwarningAsError=true", "--run", Path(__file__).with_name("SubstitutionTests.lean")],
                   env=env, check=True, timeout=300)
    run_supervised(["lean", "-DwarningAsError=true", Path(__file__).with_name("ChargedComparisons.lean")],
                   env=env, check=True, timeout=300)
    run_supervised(["lean", "-DwarningAsError=true", "--run", Path(__file__).with_name("ErasureCompare.lean")],
                   env=env, check=True, timeout=600)
    run_supervised(["lean", "-DwarningAsError=true", Path(__file__).with_name("BoundsTests.lean")],
                   env=env, check=True, timeout=180)
    request: Request = {
        "version": 1, "source": "ℕ", "start": 0, "generalize": False, "quotation": False, "bookRows": [],
        "nodes": [], "scope": {"module": [], "namespace": [], "opens": [],
                               "scoped": [], "moduleConstants": []},
        "telescope": [], "instances": [], "expected": None,
    }
    with TemporaryDirectory() as directory:
        export = Path(directory) / "nat.ndjson"
        prefix = Path(run_supervised(["lean", "--print-prefix"], timeout=PREFIX_SECONDS, stdout=subprocess.PIPE,
                                     text=True, check=True).stdout.strip())
        mixed_export = Path(directory) / "add.ndjson"
        init: list[Path | str] = [prefix / "bin/leanexport", "Init", "--", "Nat", "Not", "Eq", "And", "Prod"]
        with export.open("wb") as stream:
            run_supervised([*init, "Or", "Zero", "OfNat", "OfNat.ofNat", "Zero.toOfNat0", "instOfNatNat"],
                           timeout=EXPORT_SECONDS, stdout=stream, check=True)
        with mixed_export.open("wb") as stream:
            run_supervised([*init, "Add", "HAdd", "HAdd.hAdd", "instHAdd"], stdout=stream, check=True, timeout=EXPORT_SECONDS)
        # Preserve the compact wire inputs. The allowance includes the request bytes.
        cases = Path(__file__).with_name("equality-requests.jsonl").read_bytes().splitlines()
        if list(map(len, cases)) != [1143, 868, 922, 1185]:
            raise ValueError("changed universe or binder-name regression input")
        equality, renamed, pure, mixed = cases

        def twins(case: bytes) -> bytes:
            binder = b'["forall",["b"]'
            if case.count(binder) != 1 or case.count(b'["forall",["a"]') != 1:
                raise ValueError("expected one binder each named a and b")
            return case + b"\n" + case.replace(binder, b'["forall",["a"]') + b"\n"

        pure_twins = twins(pure)
        replies = run_supervised([build / "arta-reader", export], input=equality + b"\n" + twins(renamed) + pure_twins,
                                 timeout=60, check=True, stdout=subprocess.PIPE).stdout
        replies += run_supervised([build / "arta-reader", mixed_export], input=twins(mixed),
                                  timeout=60, check=True, stdout=subprocess.PIPE).stdout
        run_supervised(["lean", "-DwarningAsError=true", "--run", Path(__file__).with_name("SameTypeControls.lean"),
                        export, mixed_export], input=replies, env=env, check=True, timeout=300)
        log = Path(directory) / "equality.tsv"
        run_supervised(["lean", "-DwarningAsError=true", "--run", Path(__file__).with_name("Spend.lean"),
                        export, log], input=pure_twins, stdout=subprocess.DEVNULL, env=env, check=True, timeout=300)
        check_equality_spend(log)
        boundaries(build / "arta-reader", export, request)
        article_readings(build / "arta-reader", export, request)
        stream_frames(build / "arta-reader", export, request)
        bounded_memory(build / "arta-reader", export, request)
        bounded_answer(build / "arta-reader", export, request)
        bounded_binders(build / "arta-reader", export, request)
        linear_binders(build / "arta-reader", export, request)
        kernel_levels(build / "arta-reader", export, request)
        bounded_insertions(build / "arta-reader", export, request)
        bounded_ambiguity(build / "arta-reader", export, request)
        # Check the entire pool, including a metavariable outside any selected root.
        read, out_of_scope, level, term, following = execute(build / "arta-reader", export, [
            request, {**request, "source": "unlistedName"},
            {**request, "nodes": [["sort", ["succ", ["max", ["zero"], ["levelMVar", ["u"]]]]]]},
            {**request, "nodes": [["mvar", ["x"]]]}, request,
        ])
    if not reads_nat(read):
        raise ValueError(f"expected the closed term Nat, got {read}")
    unlisted = answer_refusal(out_of_scope)
    expect_refusals("the unlisted name", [] if unlisted is None else [unlisted],
                    [refused("name outside the fixed interface or scope: unlistedName")])
    for kind, answer in (("universe", level), ("term", term)):
        if answer != {"status": "refused", "reason": f"unresolved {kind} metavariable in input"}:
            raise ValueError(f"expected a {kind} metavariable refusal, got {answer}")
    if following != read:
        raise ValueError("a refused input changed the next reading")
    print("The reader refused the anonymous local, returned Nat for the next ℕ, "
          "and refused the unlisted name and both metavariables.", flush=True)


if __name__ == "__main__":
    main()

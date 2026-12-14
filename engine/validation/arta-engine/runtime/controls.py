"""Exercise the deployed Lake target and the independent native startup comparison."""

from collections.abc import Callable
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

if __name__ == "__main__" and not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from engine.gate import run_supervised
from engine.runtime.build import (CACHE_DIRS, INPUT_FREE, INPUTS, ROOT, compare_startup, compile_object, link,
                                  toolchain)
from validation.git_fixture import isolated_git_env, run_git
from validation.gated_controls import BUILD_SECONDS, run_groups

# One Lean compile or run of a control file, or the link-pin probe; each takes seconds.
LEAN_SECONDS = 600

# A private recursive transformer over expressions, a nonrecursive caller of native substitution, and a
# recursion that reads its expression only through the toolchain's splitters `isApp`, `appFn!` and
# `appArg!`, which the census passed while only a split in a definition's own code counted: the census
# must refuse each one in any module it reads.
TRAVERSALS = (
    "private def traversalControl (leaf : Lean.Expr → Lean.Expr) : Lean.Expr → Lean.Expr\n"
    "  | .app f a => .app (traversalControl leaf f) (traversalControl leaf a)\n  | term => leaf term",
    "private def traversalControl (body value : Lean.Expr) := body.instantiate1 value",
    "private partial def traversalControl (e : Lean.Expr) : Nat :=\n"
    "  if e.isApp then traversalControl e.appFn! + traversalControl e.appArg! + 1 else 0",
)
# A nonrecursive caller of each walker the census found only once it read the walkers from the
# toolchain's code instead of a list kept by hand: two natives, and two walks in Lean.
DERIVED_WALKS = (
    "private def walkControl (e : Lean.Expr) : Bool := e.hasLooseBVar 0",
    "private def walkControl (e : Lean.Expr) : Bool := e.equal e",
    "private def walkControl (e : Lean.Expr) : Bool := e.containsFVar ⟨.anonymous⟩",
)
LEVEL_WALK = "private def walkControl (e : Lean.Expr) : Lean.CollectLevelParams.State := Lean.collectLevelParams {} e"
# Registered mode's recovering combinator re-raises the reader's exhaustion reason, so a new producer of
# that reason could force a refusal that no reading recovers: the census holds its producers to a
# reviewed table. Each form here produces it outside the table: the reason, its text, and the conversion
# of a typed failure to text.
EXHAUSTION_PRODUCERS = (
    "private def producerControl : ArtaReader.Read Unit := throw ArtaReader.Search.exhaustedReason",
    'private def producerControl : ArtaReader.Read Unit := throw "notation search budget exhausted"',
    "private def producerControl (f : ArtaReader.Search.Failure) : String := toString f",
)

# The type belongs to the temporary owner. A client equality on casesOn
# would itself include the private constructors in the recursor's type.
CASES_ON_PREDICATE = ("\n@[expose] public def ArtaEngine.Rules.acceptsCasesOn "
                      "(_ : type_of% @ArtaEngine.Rules.Derivation.casesOn.{0}) : Prop := True\n")

# These propositions ask only whether an outside module may name the operation.
# Neither evaluates a rule nor supplies any choices to the verifier.
RULE_SEALS = (
    ("module\nimport ArtaEngine.Rules.Derivation\n"
     "private theorem derivationReference : ArtaEngine.Rules.acceptsCasesOn "
     "@ArtaEngine.Rules.Derivation.casesOn := True.intro\npublic def derivationMarker : Nat := 0\n",
     "derivationReference", "sealed reference ArtaEngine.Rules.Derivation.casesOn"),
    ("module\nimport all ArtaEngine.Closer.Choices\n"
     "private theorem choicesReference : @ArtaEngine.Closer.Choices.mk = @ArtaEngine.Closer.Choices.mk := rfl\n"
     "public def choicesMarker : Nat := 0\n",
     "ArtaEngine/NewModule", "private import of ArtaEngine.Closer.Choices"),
)


# A sealed check type's private constructor, with the module that owns it. Named by its mangled
# name, as an olean built around the source audit (which refuses `elab`) could name it, it passes
# every check but ownership, which refuses it only while the type has its registry row.
# check_seal_references deletes each row in turn to show that its case then goes red.
SEALED_CONSTRUCTORS = (
    ("ArtaEngine.StatementPage", "ArtaEngine.StatementPage.CheckedEditions.mk"),
    ("ArtaEngine.StatementPage.Publish", "ArtaEngine.StatementPage.Published.mk"),
    ("ArtaEngine.Check.FinalRecord", "ArtaEngine.Check.FinalRecord.mk"),
    ("ArtaEngine.Check.FinalRecord", "ArtaEngine.Check.Audit.failed"),
    ("ArtaEngine.Check.FinalRecord", "ArtaEngine.Check.Passed.mk"),
    ("ArtaEngine.Check.Kernel", "ArtaEngine.Check.Snapshot.mk"),
)
MANGLED = """open Lean in
elab "mangled% " owner:ident name:ident : term => return Lean.mkConst (mkPrivateNameCore owner.getId name.getId)
"""


def check_seal_references(work: Path, friend: Path, permitted: str) -> None:
    """Compile one inert declaration per case against the positive build's actual oleans."""
    _, prefix, env = toolchain()
    library = work / "engine/runtime/.lake/build/lib/lean"
    modules = sorted(".".join(p.relative_to(library).with_suffix("").parts)
                     for root in ("ArtaEngine", "ArtaReader") for p in (library / root).rglob("*.olean"))
    env["LEAN_PATH"] = str(library)
    lean = [str(prefix / "bin/lean"), "-DwarningAsError=true"]
    runtime = work / "engine/runtime"
    registry = runtime / "ArtaSealRegistry.lean"
    compile_registry: list[str | Path] = [*lean, "-R", runtime, "-o", library / "ArtaSealRegistry.olean", registry]
    run_supervised(compile_registry, timeout=LEAN_SECONDS, env=env, check=True)
    compile_friend: list[str | Path] = [*lean, "-R", work, "-o", library / "ArtaEngine/SealFriend.olean", friend]
    names = ("Other.marker", "checkOther", "forgeOther", "namedField.match_1", "rawField.match_1",
             "Other.flag.match_1", "outer.match_1")
    references = [(name, f": @{name} = @{name} := rfl") for name in names]
    for name, predicate in (("Tree.rec", "acceptsRec"), ("Tree.rec_1", "acceptsNestedRec"),
                            ("Tree.below_1", "acceptsBelow"), ("Tree.brecOn_1", "acceptsBRec"),
                            ("Tree.brecOn_1.go", "acceptsGo")):
        references.append((name, f": {predicate} @{name} := True.intro"))
    cases = [(f"private theorem SealFriend.reference {claim}", f"SealSample.{name} from ArtaEngine.SealSample")
             for name, claim in references]
    cases.append(("private theorem SealFriend.reference (b : Box) : tokenReflexive b := "
                  "by delta tokenReflexive Box.token; rfl", "private projection from SealSample.Box"))
    # Tm's restricted compiler names belong to its representation. The source audit refuses
    # `unsafe`, so only an olean built around it could name one; the ownership check must still
    # refuse it to a module outside Tm's row. A friend of Mark is not a friend of Tm.
    unsafe_rec = "ArtaEngine.Core.Tm.whnf._unsafe_rec"
    restricted = f"private unsafe def SealFriend.reference := @{unsafe_rec}"
    cases.append((restricted, f"sealed reference {unsafe_rec} from ArtaEngine.Core.Term"))
    term_client = permitted.replace("module\n", "module\nimport ArtaEngine.Core.Term\n", 1)
    owners = "".join(f"import {owner}\n" for owner in dict.fromkeys(owner for owner, _ in SEALED_CONSTRUCTORS))
    sealed_client = term_client.replace("module\n", f"module\n{owners}public meta import Lean.Elab.Term\n", 1) + MANGLED
    sealed_cases = [(sealed_client, f"private theorem SealFriend.reference : (mangled% {owner} {constructor}) = "
                     f"(mangled% {owner} {constructor}) := rfl",
                     f"sealed reference _private.{owner}.0.{constructor} from {owner}")
                    for owner, constructor in SEALED_CONSTRUCTORS]

    def ownership() -> subprocess.CompletedProcess[str]:
        return run_supervised([*lean, "--run", work / "ArtaEngine/Core/Ownership.lean.in", *modules],
                              timeout=LEAN_SECONDS, env=env, capture_output=True, text=True)
    failures = []
    for client, declaration, reason in [*((term_client, *case) for case in cases), *sealed_cases]:
        friend.write_text(client + f"\n{declaration}\n")
        run_supervised(compile_friend, timeout=LEAN_SECONDS, env=env, check=True)
        run = ownership()
        diagnostic = next((s for s in run.stderr.splitlines() if "SealFriend.reference:" in s and reason in s), None)
        if run.returncode != 1 or diagnostic is None:
            failures.append(f"expected ownership to reject {declaration} for {reason} (exit {run.returncode}):\n"
                            f"{run.stdout}{run.stderr}")
        else:
            print(f"Expected exit 1: {diagnostic}", flush=True)
    rows = registry.read_text()
    # Each sealed constructor's case goes red without its type's row: deleted from
    # this scratch copy's registry, the ownership audit admits the reference it refused above.
    try:
        for (owner, constructor), (client, declaration, _) in zip(SEALED_CONSTRUCTORS, sealed_cases, strict=True):
            row = f"⟨`{constructor.rsplit('.', 1)[0]}, `{owner}, []⟩"
            if rows.count(row) != 1:
                raise ValueError(f"expected one registry row {row}")
            registry.write_text(re.sub(re.escape(row) + ",?", "", rows, count=1))
            run_supervised(compile_registry, timeout=LEAN_SECONDS, env=env, check=True)
            friend.write_text(client + f"\n{declaration}\n")
            run_supervised(compile_friend, timeout=LEAN_SECONDS, env=env, check=True)
            run = ownership()
            if run.returncode != 0:
                failures.append(f"expected ownership without the row {row} to admit {constructor} "
                                f"(exit {run.returncode}):\n{run.stdout}{run.stderr}")
            else:
                print(f"Expected exit 0: without its registry row, ownership admits {constructor}", flush=True)
    finally:
        registry.write_text(rows)
        run_supervised(compile_registry, timeout=LEAN_SECONDS, env=env, check=True)
    # The same reference from a friend of Tm passes.
    tm_row = "coreType `Tm `Term [`Codec]"
    if rows.count(tm_row) != 1:
        raise ValueError(f"expected one registry row {tm_row}")
    registry.write_text(rows.replace(
        tm_row, f"{{ {tm_row} with friends := ({tm_row}).friends ++ [`ArtaEngine.SealFriend] }}"))
    try:
        run_supervised(compile_registry, timeout=LEAN_SECONDS, env=env, check=True)
        friend.write_text(term_client + f"\n{restricted}\n")
        run_supervised(compile_friend, timeout=LEAN_SECONDS, env=env, check=True)
        run = ownership()
        if run.returncode != 0:
            failures.append(f"expected ownership to accept {restricted} from a friend of Tm "
                            f"(exit {run.returncode}):\n{run.stdout}{run.stderr}")
        else:
            print(f"Expected exit 0: a friend of Tm may name {unsafe_rec}", flush=True)
    finally:
        registry.write_text(rows)
        run_supervised(compile_registry, timeout=LEAN_SECONDS, env=env, check=True)
    friend.write_text(permitted)
    run_supervised(compile_friend, timeout=LEAN_SECONDS, env=env, check=True)
    if failures:
        raise ValueError("\n".join(failures))


def registry_controls(work: Path, rejected: Callable[[str, str, str], None]) -> None:
    registry = work / "engine/runtime/ArtaSealRegistry.lean"
    declaration = "def entries : List Entry := ["
    registry.write_text(registry.read_text().replace(declaration, declaration + """
  ⟨`SealSample.Mark, `ArtaEngine.SealSample, [`ArtaEngine.SealFriend]⟩,
  ⟨`SealSample.Grove, `ArtaEngine.SealSample, []⟩,
  ⟨`SealSample.Box, `ArtaEngine.SealSample, []⟩,
  ⟨`SealSample.Other, `ArtaEngine.SealSample, []⟩,""", 1))
    sample = work / "ArtaEngine/SealSample.lean"
    shutil.copyfile(Path(__file__).with_name("SealSample.lean"), sample)
    client = sample.with_name("SealClient.lean")
    ordinary = """module
public import ArtaEngine.SealSample
open SealSample
public structure HoldsMark where
  mark : Mark
public def HoldsMark.read (h : HoldsMark) : Mark := h.mark
public theorem visibleField (b : Box) : b.visible = b.visible := by unfold Box.visible; rfl
public noncomputable def measureMark (m : Mark) : Nat := sizeOf m
public theorem markEquality {a b : Mark} (h : a = b) : Mark.noConfusionType (a = b) a b :=
  Mark.noConfusion h
"""
    friend = sample.with_name("SealFriend.lean")
    permitted = """module
public import ArtaEngine.SealSample
import all ArtaEngine.SealSample
open SealSample
public def SealFriend.observe (m : Mark) : Unit := Mark.casesOn m (fun _ => ()) ()
"""
    client.write_text(ordinary)
    friend.write_text(permitted)
    run_supervised(["lake", "-d", "engine/runtime", "build", "--wfail", "ArtaEngine"], timeout=BUILD_SECONDS,
                   cwd=work, check=True)
    # The trusted library forbids # commands. Check the public names against its built modules.
    checks = Path(__file__).resolve().with_name("SealClientChecks.lean.in")
    run_supervised(["lake", "-d", "engine/runtime", "env", "lean", "-DwarningAsError=true", checks],
                   cwd=work, check=True, timeout=120)
    check_seal_references(work, friend, permitted)
    public_import = "public import ArtaEngine.SealSample"
    client.write_text(ordinary.replace(public_import, public_import + "\nimport all ArtaEngine.SealSample"))
    # A refusal from SourceAudit only proves the ownership rule if Lean accepts the header.
    run_supervised(["lake", "-d", "engine/runtime", "env", "lean", "-DwarningAsError=true", client],
                   timeout=LEAN_SECONDS, cwd=work, check=True)
    rejected("trustedRuntime", "ArtaEngine/SealClient", "private import of ArtaEngine.SealSample")
    client.write_text(ordinary + "\npublic def SealClient.observe (m : Mark) : Unit := Mark.casesOn m (fun _ => ()) ()\n")
    rejected("trustedRuntime", "SealClient.observe", "sealed reference SealSample.Mark.casesOn")
    client.write_text(ordinary + "\npublic def SealClient.fresh : Mark := .empty\n")
    rejected("trustedRuntime", "SealClient.fresh", "sealed reference SealSample.Mark.empty")
    client.write_text(ordinary)
    friend.write_text(permitted + "\npublic def SealFriend.other (m : Other) : Unit := Other.casesOn m (fun _ => ()) ()\n")
    rejected("trustedRuntime", "SealFriend.other", "sealed reference SealSample.Other.casesOn")
    friend.write_text(permitted + """
private def SealFriend.matcher (m : Other) : Unit :=
  SealSample.present.match_1 (fun _ => Unit) m (fun _ => ()) (fun _ => ())
""")
    rejected("trustedRuntime", "SealFriend.matcher", "SealSample.present.match_1")
    friend.write_text(permitted)


def input_controls(work: Path) -> None:
    """Exercise the private checkout before the first compiler invocation on either host."""
    probe = work / "engine/runtime/input_probe.py"
    probe.write_text("marker = 1\n")
    pin = work / "lean-toolchain"
    other = work / "unlisted-toolchain"
    pin.rename(other)
    pin.symlink_to(other.name)
    for rel in (probe.relative_to(work), Path("lean-toolchain"), Path("ArtaEngine/../unlisted-toolchain")):
        try:
            INPUTS.at(work, rel).read_bytes()
        except ValueError as error:
            print(f"Expected {error}", flush=True)
        else:
            raise ValueError(f"read an undeclared input through {rel}")
    pin.unlink()
    other.rename(pin)

    def rejects_startup(program: str, reason: str) -> None:
        run = run_supervised([sys.executable, "-c", program], timeout=BUILD_SECONDS, cwd=work,
                             capture_output=True, text=True)
        if run.returncode != 1 or reason not in run.stderr:
            raise ValueError(f"expected startup to reject {reason}: {run.stdout}{run.stderr}")
        print(f"Expected exit 1: {reason}", flush=True)

    build = "from engine.runtime.build import build; build([])"
    rejects_startup("import engine.runtime.input_probe; " + build,
                    "undeclared runtime module: engine.runtime.input_probe")
    probe.unlink()
    # Exercise both architectures even on macOS, where the positive link uses neither.
    run_supervised([sys.executable, "-c",
                    "from engine.kernel.check_link import linux_pins\n"
                    "for machine in ('aarch64', 'x86_64'):\n"
                    "    if not linux_pins(machine): raise ValueError(f'empty Linux link pins for {machine}')"],
                   timeout=LEAN_SECONDS, cwd=work, check=True)
    rel = Path("engine/kernel/linux-x86_64.sha256")
    pin = work / rel
    content = pin.read_bytes()
    pin.unlink()
    rejects_startup(build, f"missing runtime input file: {rel}")
    pin.write_bytes(content)


def rejections_in(work: Path) -> Callable[[str, str, str], None]:
    pkg = Path("engine/runtime")

    def rejected(target: str, module: str, reason: str) -> None:
        run = run_supervised(["lake", "-d", pkg, "build", "--wfail", target], timeout=BUILD_SECONDS, cwd=work,
                             text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        diagnostic = next((s for s in run.stdout.splitlines() if module + ":" in s and reason in s), None)
        if run.returncode != 1 or diagnostic is None:
            raise ValueError(f"expected the trusted gate to reject {module} for {reason}:\n{run.stdout}")
        print(f"Expected exit {run.returncode}: {diagnostic}", flush=True)

    return rejected


def add_cases_on_predicate(work: Path) -> None:
    with (work / "ArtaEngine/Rules/Derivation.lean").open("a") as owner:
        owner.write(CASES_ON_PREDICATE)


def import_controls(work: Path) -> None:
    input_controls(work)
    verify = work / "ArtaEngine/Closer/Verify.lean"
    original = verify.read_text()
    rejected = rejections_in(work)
    verify.write_text(original.replace("module\n", "module\npublic import Mathlib\n", 1))
    rejected("trustedRuntime", "ArtaEngine/Closer/Verify", "Mathlib")
    verify.write_text(original + '\n@[extern "arta_unused_control"] opaque int2Control : Unit → UInt32\n')
    rejected("ArtaEngine", "ArtaEngine/Closer/Verify", "forbidden source token extern")
    verify.write_text(original)
    # Lean.Meta is available in the toolchain. Only the explicit allowlist rules it out.
    added = work / "ArtaEngine/NewModule.lean"
    added.write_text("import Lean.Meta\n")
    rejected("trustedRuntime", "ArtaEngine/NewModule", "unapproved dependencies")
    # The kernel's declarations and environment are the adapter's and the listed legacy
    # modules'. A new module may not import them, nor Lean.ReducibilityAttrs.
    for kernel in ("Lean.Declaration", "Lean.Environment", "Lean.ReducibilityAttrs"):
        added.write_text(f"import {kernel}\n")
        rejected("trustedRuntime", "ArtaEngine/NewModule", "unapproved dependencies")
    # Nor does it reach them through the adapter, which imports them privately: neither the
    # kernel's insertion without limits nor a raw expression is in scope for the adapter's importer.
    for use, missing in (("bypass (env : Environment) (d : Declaration) := env.addDeclCore 0 0 d none",
                          "Environment"),
                         ("rawBVar (n : Nat) : Expr := mkBVar n", "Expr")):
        added.write_text(f"module\npublic import ArtaEngine.Core.Adapter\nopen Lean\npublic def {use}\n")
        rejected("trustedRuntime", "ArtaEngine/NewModule.lean", f"Unknown identifier `{missing}`")
    added.write_text('macro "control" : term => `(True)\n')
    rejected("trustedRuntime", "ArtaEngine/NewModule", "forbidden source token macro")
    added.write_text("module\nimport all ArtaEngine.Rules.Reading\n")
    rejected("trustedRuntime", "ArtaEngine/NewModule", "private import of ArtaEngine.Rules.Reading")
    add_cases_on_predicate(work)
    for source, where, diagnostic in RULE_SEALS:
        added.write_text(source)
        rejected("trustedRuntime", where, diagnostic)
    added.write_text("module\nimport ArtaEngine.Closer.Choices\n"
                     "private def secondDecoder : ArtaEngine.Closer.WireChoices → Nat\n"
                     "  | .indices xs => xs.size\n")
    rejected("trustedRuntime", "ArtaEngine/NewModule", "inspects raw evident choices")
    added.write_text('def tokenControl := "a string about syntax"\n'
                     '/- documentation /- nested -/ about extern and notation -/\n'
                     '-- an axiom in a comment\n'
                     '@[init tokenControl] opaque initializedControl : String\n')
    rejected("trustedRuntime", "ArtaEngine/NewModule", "forbidden source token init")
    adapter = work / "ArtaEngine/Core/Adapter.lean"
    original = adapter.read_text()
    for injected in TRAVERSALS:
        added.write_text("module\npublic import Init\n")
        adapter.write_text(original + "\n" + injected + "\n")
        rejected("trustedRuntime", "ArtaEngine/Core/Adapter", "unreviewed expression traversal")
    adapter.write_text(original)
    # Only KernelQuery's levels has a review for this walk. The reader cannot import it.
    query = work / "ArtaEngine/Core/KernelQuery.lean"
    saved = query.read_text()
    query.write_text(saved + "\n" + LEVEL_WALK + "\n")
    rejected("trustedRuntime", "ArtaEngine/Core/KernelQuery", "unreviewed expression traversal")
    query.write_text(saved)
    # The census reads the reader's library too. While it read only the engine's modules,
    # the same walks in a reader module the command links, here the elaborator, escaped it.
    elaborator = work / "engine/reader/ArtaReader/Elaborate.lean"
    reading = elaborator.read_text()
    for injected in TRAVERSALS + DERIVED_WALKS:
        elaborator.write_text(reading + "\n" + injected + "\n")
        rejected("trustedRuntime", "ArtaReader/Elaborate", "unreviewed expression traversal")
    for injected in EXHAUSTION_PRODUCERS:
        elaborator.write_text(reading + "\n" + injected + "\n")
        rejected("trustedRuntime", "ArtaReader/Elaborate", "unreviewed producer of the exhaustion reason")
    elaborator.write_text(reading)
    # The eager-Fin check covers the engine's modules too: Selections.get split its
    # index with Fin.cases until v0.3.0, and the build accepted it.
    evident = work / "ArtaEngine/Rules/EvidentChoices.lean"
    lazy = evident.read_text()
    split = ("  | _ :: _, .cons head _, ⟨0, _⟩ => head\n"
             "  | _ :: _, .cons _ tail, ⟨j + 1, h⟩ => tail.get ⟨j, Nat.lt_of_succ_lt_succ h⟩\n")
    if lazy.count(split) != 1:
        raise ValueError("expected exactly one lazy split in Selections.get")
    evident.write_text(lazy.replace(split, "  | _ :: _, .cons head tail, i => Fin.cases head (fun j => tail.get j) i\n"))
    rejected("trustedRuntime", "ArtaEngine.Rules.EvidentChoices", "eager Fin eliminator in generated object")
    evident.write_text(lazy)
    # A library function can call an eliminator for a module whose own code names none. The
    # specialization of bits named after its caller reaches Fin.hIterate through BitVec.iunfoldr; only the
    # compiled-IR audit sees it, and it must name that chain, not one that stops short of the eliminator.
    added.write_text("module\npublic section\nnamespace ArtaEngine.EagerControl\n"
                     "@[specialize] def bits (f : Nat → Bool) (w : Nat) : BitVec w :=\n"
                     "  (BitVec.iunfoldr (fun i (s : Unit) => (s, f i.val)) ()).2\n"
                     "def probe (w : Nat) : BitVec w := bits (fun i => i % 2 == 0) w\n"
                     "end ArtaEngine.EagerControl\n")
    rejected("trustedRuntime", "ArtaEngine.NewModule", "probe.spec_0 → BitVec.iunfoldr._redArg → Fin.hIterate")
    for excluded in ("ArtaReader.Stream", "Main"):
        added.write_text(f"import {excluded}\n")
        rejected("trustedRuntime", "ArtaEngine/NewModule", excluded.rsplit(".", 1)[-1])


def reader_controls(work: Path) -> None:
    """Keep the registered reader, ownership budget, and registry probes on the same Lake outputs."""
    pkg = Path("engine/runtime")
    rejected = rejections_in(work)
    added = work / "ArtaEngine/NewModule.lean"
    added.write_text("import ArtaReader.Elaborate\n")
    pure = work / "engine/reader/ArtaReader/Elaborate.lean"
    saved = pure.read_text()
    header, separator, body = saved.partition("\n")
    if header != "module" or not separator:
        raise ValueError("expected the reader module header")
    pure.write_text(f"{header}\npublic import Lean.Environment\n{body}")
    rejected("trustedRuntime", "ArtaReader.Elaborate", "unapproved import Lean.Environment")
    pure.write_text(f"{header}\nimport Lean.Util.CollectLevelParams\n{body}")
    rejected("trustedRuntime", "ArtaReader.Elaborate", "unapproved import Lean.Util.CollectLevelParams")
    pure.write_text(saved + "\ndef forbiddenInput := IO.getStdin\n")
    rejected("trustedRuntime", "ArtaReader.Elaborate", "unapproved I/O")
    pure.write_text(saved)
    new_reader = pure.with_name("Additional.lean")
    new_reader.write_text('module\npublic import ArtaReader.Elaborate\npublic def extraReading := ArtaReader.parse\n')
    run = run_supervised(["lake", "-d", pkg, "build", "--wfail", "trustedRuntime"], timeout=BUILD_SECONDS,
                         cwd=work, capture_output=True, text=True)
    diagnostic = "Lake reader modules differ from the reader's effect-free modules"
    if run.returncode != 1 or diagnostic not in run.stdout + run.stderr:
        raise ValueError(f"expected the undeclared pure module to fail the gate: {run.stdout}{run.stderr}")
    print(f"Expected exit 1: {diagnostic}", flush=True)
    lakefile = work / pkg / "lakefile.lean"
    lakefile.write_text(lakefile.read_text().replace("roots := #[`ArtaReader.Scoped",
                                                    "roots := #[`ArtaReader.Additional, `ArtaReader.Scoped"))
    added.write_text("module\npublic import ArtaReader.Additional\npublic import ArtaReader.Input\n\n"
                     "public def useExtraReading := extraReading\npublic def decodeExport := ArtaReader.readSignatures\n")
    run_supervised(["lake", "-d", pkg, "build", "--wfail", "ArtaEngine"], timeout=BUILD_SECONDS, cwd=work,
                   check=True)
    # The same compiled module set must fail when the budget falls below Lean's own footprint.
    builder = work / "engine/runtime/build.py"
    source = builder.read_text()
    builder.write_text(re.sub(r"^OWNERSHIP_RSS_BUDGET_BYTES = .+$", "OWNERSHIP_RSS_BUDGET_BYTES = 1 << 20",
                              source, count=1, flags=re.MULTILINE))
    rejected("trustedRuntime", "Core ownership audit", "exceeds the budget of 1048576 bytes")
    builder.write_text(source)
    registry_controls(work, rejected)
    new_reader.write_text('module\npublic import Init\n@[extern "control"] public opaque extraReading : Nat\n')
    rejected("trustedRuntime", "ArtaReader/Additional", "forbidden source token extern")


def source_controls(work: Path) -> None:
    INPUTS.copy_to(ROOT, work)
    import_controls(work)
    reader_controls(work)


def startup_controls(work: Path) -> None:
    _, prefix, env = toolchain()
    env["LEAN_PATH"] = str(work)
    source = work / "Main.lean"

    def startup(program: str, label: str) -> set[str]:
        source.write_text(program)
        obj = compile_object(source, work, source, prefix, env)
        return link(work / label, [obj], prefix, env)

    baseline = startup(INPUT_FREE, "input-free")
    changed = startup(INPUT_FREE + "\ninitialize startupProbe : IO.Ref Bool ← IO.mkRef false\n", "changed")
    for before, after in [(baseline, changed), (changed, baseline)]:
        try:
            compare_startup(before, after)
        except ValueError as exc:
            if "initFn" not in str(exc):
                raise
            print(f"Expected {exc}", flush=True)
        else:
            raise ValueError("the link audit admitted a changed startup set")


def reader_and_startup_controls(work: Path) -> None:
    # The serial import controls leave this owner declaration in place for the reader builds.
    add_cases_on_predicate(work)
    reader_controls(work)
    startup_controls(work)


def stamp_controls(work: Path) -> None:
    """The build's stamp says unmodified for an unedited checkout and modified once a declared input
    is edited, here a reader source, which it missed while its paths were not INPUTS': the regression
    runner accepts a binary only when its stamp says unmodified. The
    private checkout becomes a repository of its own, so that the build's git queries read it. It
    ignores only the cache directories the build writes into its source trees (CACHE_DIRS), and holds
    nothing but the declared inputs, which every clone of the export has: a rule file copied from the
    checkout could be one that a clone lacks."""
    (work / ".gitignore").write_text("".join(f"{name}/\n" for name in sorted(CACHE_DIRS)))
    run_git("-c", "init.defaultBranch=main", "init", "-q", cwd=work)
    run_git("add", "--all", cwd=work)
    run_git("commit", "-q", "-m", "declared inputs", cwd=work)
    stamp = work / ".cache/arta-runtime/reader-build.json"
    reader = Path("engine/reader/ArtaReader/Canonical.lean")
    for edited in (False, True):
        if edited:
            with (work / reader).open("a") as source:
                source.write("-- An edit the stamp must report.\n")
        stamp.unlink(missing_ok=True)
        run_supervised(["lake", "-d", "engine/runtime", "build", "--wfail", "trustedRuntime"],
                       timeout=BUILD_SECONDS, cwd=work, env=isolated_git_env(), check=True)
        case = f"modifiedSources {edited} {'after' if edited else 'before'} editing {reader}"
        if json.loads(stamp.read_text())["modifiedSources"] is not edited:
            raise ValueError(f"expected {case}, not the stamp {stamp.read_text().strip()}")
        print(f"Expected {case}", flush=True)


def construction_controls(work: Path) -> None:
    """The construction census refuses a declaration that mints a dictionary,
    applies `Term.app`, decodes an expression or renames constants without a review; a review whose
    declaration no longer makes its construction; and a watched builder that no longer exists."""
    rejected = rejections_in(work)
    world = work / "engine/reader/ArtaReader/World.lean"
    saved = world.read_text()
    planted = (
        # An inductive's namespace can also contain ordinary, user-written definitions.
        ("Term._sizeOf_bypass", "(f a : Term Γ) : Term Γ := .app f a", "Term.app"),
        ("censusControl", "(t : Term Γ) : Dictionary Γ := Dictionary.elected `Add t", "Dictionary.elected"),
        # Context.apply already has a review for Term.app. Its independent child needs its own.
        ("Context.apply.proof_length", "(f a : Term Γ) : Term Γ := .app f a", "Term.app"),
        ("censusControl", ": Search ClosedExpr :=\n  Term.fromWire [] (mkApp (mkConst `Nat.succ) (mkConst `Nat.zero))",
         "Term.fromWire"),
        ("censusControl", "(t : Term Γ) : Term Γ := t.mapConstants fun _ => `Nat", "Term.mapConstants"),
    )
    for name, definition, constant in planted:
        world.write_text(saved.replace("\nend ArtaReader", f"\ndef {name} {definition}\n\nend ArtaReader"))
        rejected("trustedRuntime", "ArtaReader/World",
                 f"unreviewed construction ArtaReader.{name} of ArtaReader.{constant}")
    world.write_text(saved)
    census = work / "engine/runtime/constructions.py"
    reviewed = census.read_text()
    census.write_text(reviewed + '\nREVIEWED["ArtaReader.Term.app"]["ArtaReader.Context.available"] = '
                      'Review("a checked call", "planted")\n')
    rejected("trustedRuntime", "engine/runtime/constructions.py",
             "stale construction entry ArtaReader.Context.available of ArtaReader.Term.app")
    census.write_text(reviewed)
    audit = work / "engine/runtime/ConstructionAudit.lean"
    watched = audit.read_text()
    audit.write_text(watched.replace("[`Term.app,", "[`Term.censusControl, `Term.app,", 1))
    rejected("trustedRuntime", "ConstructionAudit", "missing watched builder ArtaReader.Term.censusControl")
    audit.write_text(watched)


if __name__ == "__main__":
    run_groups(__file__, import_controls, reader_and_startup_controls, stamp_controls, construction_controls)

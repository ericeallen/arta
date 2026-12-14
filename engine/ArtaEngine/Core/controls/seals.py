"""Check the pilot's ownership boundary through the real trusted Lake target."""

from pathlib import Path
import re
import subprocess
import sys

if __name__ == "__main__" and not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from engine.gate import run_supervised
from engine.runtime.build import INPUTS, ROOT
from validation.gated_controls import BUILD_SECONDS, run_groups

PROBE = Path("ArtaEngine/SealProbe.lean")
SOURCE = Path("ArtaEngine/Core/Source.lean")
REGISTRY = Path("engine/runtime/ArtaSealRegistry.lean")

# Each registered friend's use of its row's type, appended to the friend, must pass the trusted build.
FRIEND_USES = {
    Path("ArtaEngine/Core/Interface.lean"): ["@ArtaEngine.Core.Frozen.mk", "@ArtaEngine.Core.Arena.mk"],
    Path("ArtaEngine/Core/Codec.lean"): ["@ArtaEngine.Core.Reduction.mk"],
}
# A non-friend must fail at the named seal. Give the probe the other seals needed to import
# the owner's private interface. Adapter builds Formation and Extension, so a probe of Kernel
# or Proposal needs access to those modules as well as the other Adapter seal.
ROW_REFUSALS = [
    ("Frozen", ("Work",), "all ArtaEngine.Core.Types", "ArtaEngine.Core.Frozen.mk from ArtaEngine.Core.Types"),
    ("Arena", (), "all ArtaEngine.Core.Arena", "SealProbe: private import of ArtaEngine.Core.Arena"),
    ("Reduction", ("Goal",), "all ArtaEngine.Core.Term", "ArtaEngine.Core.Reduction.mk from ArtaEngine.Core.Term"),
    ("Formation", ("Goal",), "all ArtaEngine.Core.Term", "ArtaEngine.Core.Formation.mk from ArtaEngine.Core.Term"),
    ("Kernel", ("Proposal", "Goal", "Extension"), "all ArtaEngine.Core.Adapter",
     "ArtaEngine.Core.Kernel.mk from ArtaEngine.Core.Adapter"),
    ("Proposal", ("Kernel", "Goal", "Extension"), "all ArtaEngine.Core.Adapter",
     "ArtaEngine.Core.Proposal.mk from ArtaEngine.Core.Adapter"),
    ("ViewPrefix", ("Kernel", "Proposal", "Goal", "Extension"), "all ArtaEngine.Core.Adapter",
     "ArtaEngine.Core.ViewPrefix.mk from ArtaEngine.Core.Adapter"),
]

# A client could previously observe a binder hint through Codec.encode and Tm.same. Each small HintProbe names
# just one operation. The raw writers are private and the compiled audit checks
# the public eliminator even when a rule uses it in a private definition.
HINT_USES = (
    ("@Arena.foldWitness", "sealed reference ArtaEngine.Core.Arena.foldWitness from"),
    ("@Codec.encode", "Unknown identifier `Codec.encode`"),
    ("fun {I u s} (a b : Tm I u s) => a.same .exact b", "sealed reference ArtaEngine.Core.Tm.same from"),
    ("@Codec.encodeRecord", "Unknown identifier `Codec.encodeRecord`"),
    ("fun (e : Codec.Encoded) => e.casesOn (motive := fun _ => Array ByteArray) id",
     "sealed reference ArtaEngine.Core.Codec.Encoded.casesOn from"),
    # The eliminator's dependent type names the private constructor.
    ("@Codec.ViewEntries.casesOn",
     "sealed reference _private.ArtaEngine.Core.Codec.0.ArtaEngine.Core.Codec.ViewEntries.mk from"),
)


def hint_probe(use: str) -> str:
    return f"module\nimport ArtaEngine.Core.Codec\nopen ArtaEngine.Core\nprivate def ruleUse := {use}\n"


def hint_controls(work: Path) -> None:
    rule = Path("ArtaEngine/Rules/HintProbe.lean")
    try:
        for use, reason in HINT_USES:
            rejected(work, hint_probe(use), reason, rule)
        private_writer = hint_probe("@Codec.encodeRecord").replace("import ArtaEngine", "import all ArtaEngine")
        rejected(work, private_writer, "HintProbe: private import of ArtaEngine.Core.Codec", rule)
    finally:
        (work / rule).unlink(missing_ok=True)


def fixture(work: Path) -> None:
    INPUTS.copy_to(ROOT, work)


def build(work: Path) -> subprocess.CompletedProcess[str]:
    return run_supervised(["lake", "-d", "engine/runtime", "build", "--wfail", "trustedRuntime"],
                          timeout=BUILD_SECONDS, cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True)


def rejected(work: Path, code: str, reason: str, source: Path = PROBE) -> None:
    """Test one mutation and restore the fixture before another module is probed."""
    path = work / source
    original = path.read_bytes() if path.exists() else None
    try:
        path.write_text(code)
        actual = build(work)
    finally:
        if original is None:
            path.unlink(missing_ok=True)
        else:
            path.write_bytes(original)
    if actual.returncode != 1 or reason not in actual.stdout:
        raise ValueError(f"expected trusted target to reject {reason}:\n{actual.stdout}")
    print(f"Trusted build rejected {reason}", flush=True)


def accepted(work: Path, use: str) -> None:
    actual = build(work)
    if actual.returncode != 0:
        raise ValueError(f"expected trusted target to accept {use}:\n{actual.stdout}")
    print(f"Trusted build accepted {use}", flush=True)


def befriend(work: Path, type_name: str, client: str = "ArtaEngine.SealProbe") -> None:
    """Add a friend to one Core type's row in the fixture's registry."""
    registry = work / REGISTRY
    row = re.compile(rf"coreType `{type_name} `\w+(?: \[[^\]]*\])?")
    widened, count = row.subn(lambda m: f"{{ {m[0]} with friends := ({m[0]}).friends ++ [`{client}] }}",
                              registry.read_text())
    if count != 1:
        raise ValueError(f"expected one registry row for {type_name}, found {count}")
    registry.write_text(widened)


def registry_rows(work: Path, widened: bool = False) -> None:
    """Each approved row admits its friends' use and refuses a non-friend's. With widened, each
    refusal's probe is also made a friend of the row it tests, and the build must then admit it:
    this shows that the row, not some other check, refuses the probe."""
    if not widened:
        originals = {path: (work / path).read_text() for path in FRIEND_USES}
        for path, uses in FRIEND_USES.items():
            probes = "".join(f"\nprivate def friendUse{i} := {use}\n" for i, use in enumerate(uses))
            (work / path).write_text(originals[path] + probes)
        # The traversal audit needs compiled IR for every module, which an empty probe lacks.
        (work / PROBE).unlink(missing_ok=True)
        accepted(work, "each friend's use of its row's type")
        for path, text in originals.items():
            (work / path).write_text(text)
    original = (work / REGISTRY).read_text()
    for type_name, other_seals, imported, reason in ROW_REFUSALS:
        for sibling in other_seals:
            befriend(work, sibling)
        code = f"module\nimport {imported}\nprivate def nonFriendUse := @ArtaEngine.Core.{type_name}.mk\n"
        if widened:
            befriend(work, type_name)
            (work / PROBE).write_text(code)
            accepted(work, f"the probe's use of {type_name} once its row names the probe")
        else:
            rejected(work, code, reason)
        (work / REGISTRY).write_text(original)


def site_grants(work: Path) -> None:
    """Check naming and insertion rights in the actual heading consumer and its neighbor."""
    for module, operation, unavailable in (
        ("SourceShape", "GeneratedSite.mk", True),
        ("SourceShape", "GeneratedSite.forRange", True),
        ("SourceShape", "MemberSite.auxiliary", False),
        ("SourceShape", "Kernel.extension", True),
        ("ChapterShape", "Kernel.headingExtension", False),
    ):
        path = Path(f"ArtaEngine/Modules/{module}.lean")
        original = (work / path).read_text()
        with_adapter = original.replace("module\n", "module\nimport ArtaEngine.Core.Adapter\n", 1)
        name = f"ArtaEngine.Core.{operation}"
        reason = f"Unknown constant `{name}`" if unavailable else f"sealed reference {name} from"
        rejected(work, with_adapter + f"\nprivate def otherSiteProducer := @{name}\n",
                 reason, path)


def extension_controls(work: Path) -> None:
    """Each chapter operation has its own naming and insertion rights."""
    for purpose in ("reading", "candidate", "projection", "closerResult"):
        rejected(work, "module\nimport ArtaEngine.Core.Extension\nopen ArtaEngine.Core\n"
                 f"private def wrongKind (site : HeadingSite) : MemberSite .{purpose} :=\n"
                 "  MemberSite.heading site .theoremHeader\n",
                 f"expected to have type\n  MemberSite ExtensionPurpose.{purpose}")
    rejected(work, "module\nimport ArtaEngine.Core.Extension\n"
             "private def nameHeading := @ArtaEngine.Core.HeadingSite.fromToken\n",
             "sealed reference ArtaEngine.Core.HeadingSite.fromToken")
    site_grants(work)
    for wrong, module in (("Auxiliaries", "Closer/Verify"), ("SourceShape", "Modules"),
                          ("HelperProjection", "")):
        client = Path("ArtaEngine") / module / f"{wrong}.lean"
        with_import = (work / client).read_text().replace("module\n", "module\nimport ArtaEngine.Core.Extension\n", 1)
        rejected(work, with_import +
                 "\nprivate def manufactureResult := @ArtaEngine.Core.MemberSite.closerResult\n",
                 "sealed reference ArtaEngine.Core.MemberSite.closerResult", client)
        for operation in ("checkedParent", "checkedContradiction"):
            name = f"ArtaEngine.Core.ExtensionBatch.{operation}"
            rejected(work, (work / client).read_text().replace("module\n", "module\nimport ArtaEngine.Core.Adapter\n", 1)
                     + f"\nprivate def otherResult := @{name}\n", f"sealed reference {name}", client)
    writer = Path("ArtaEngine/Closer/Verify/Records.lean")
    rejected(work, (work / writer).read_text() +
             "\nprivate def secondOutputWriter := @ArtaEngine.Core.Kernel.extend\n",
             "sealed reference ArtaEngine.Core.Kernel.extend", writer)
    # Only the Adapter builds a closer-result site: the writer receives it, never names it.
    rejected(work, (work / writer).read_text().replace("module\n", "module\nimport ArtaEngine.Core.Extension\n", 1) +
             "\nprivate def manufactureResult := @ArtaEngine.Core.MemberSite.closerResult\n",
             "sealed reference ArtaEngine.Core.MemberSite.closerResult", writer)
    rejected(work, "module\nimport all ArtaEngine.Closer.RecordSite\n",
             "private import of ArtaEngine.Closer.RecordSite")
    rejected(work, "module\nimport ArtaEngine.Structural\n"
             "private def newChapterConsumer := ArtaEngine.Structural.termBudget\n",
             "unapproved Structural dependency ArtaEngine.Structural.termBudget")
    chapter = Path("ArtaEngine/Modules/ChapterShape.lean")
    rejected(work, (work / chapter).read_text() +
             "\nprivate def extraChapterOperation := @ArtaEngine.Structural.constants\n",
             "unapproved Structural dependency ArtaEngine.Structural.constants", chapter)
    # This inert theorem calls the public kernel operation in its type. A trusted
    # client outside the adapter must fail the audit even if it discards the result.
    adapter = Path("ArtaEngine/Core/Adapter.lean")
    rejected(work, (work / adapter).read_text() + """
private theorem uncheckedInsertion (env : Lean.Kernel.Environment) (d : Lean.Declaration) :
    (env.addDeclWithoutChecking d).isOk = (env.addDeclWithoutChecking d).isOk := rfl
""", "kernel call outside its checked operation: Lean.Kernel.Environment.addDeclWithoutChecking", adapter)
    projection = Path("ArtaEngine/HelperProjection.lean")
    rejected(work, (work / projection).read_text() +
             "\nprivate def otherProjection := @ArtaEngine.Core.Kernel.extend\n",
             "sealed reference ArtaEngine.Core.Kernel.extend from", projection)
    # A decoded signature cannot stand for an installed kernel.
    rejected(work, """module
import ArtaEngine.Closer.Wire.Rows
import ArtaEngine.Core.Adapter
open ArtaEngine.Core ArtaEngine.Closer
private def installed {id : BinderId} {ps : Array Lean.Name} {s : Scope}
    (decoded : Wire.DecodedWitness id ps s) := Kernel.declaration decoded.interface `P .type
""", "expected to have type\n  Kernel")
    rejected(work, "module\nimport ArtaEngine.Core.Adapter\nopen ArtaEngine.Core\n"
             "private def installAux (k : Kernel) (p : Proposal) := Adapter.insert .submitted k p\n",
             "kernel call outside its checked operation: ArtaEngine.Core.Adapter.insert")
    adapter = Path("ArtaEngine/Core/Adapter.lean")
    original_adapter = (work / adapter).read_text()
    rejected(work, original_adapter +
             "\nprivate def installAuxUnchecked (k : ArtaEngine.Core.Kernel) (p : ArtaEngine.Core.Proposal) :=\n"
             "  ArtaEngine.Core.Adapter.insert .submitted k p\n",
             "kernel call outside its checked operation: ArtaEngine.Core.Adapter.insert", adapter)
    # A worker view has no door of its own: its entry is a batch of Kernel.extend, which reserves
    # every name. The view's operation calling the unit installer itself, as it did before, is a
    # second door past that reservation, and the audit refuses it.
    door = "  let ⟨k, _⟩ ← p.kernel.extend (.viewEntry a book chapter decl)\n"
    if original_adapter.count(door) != 1:
        raise ValueError("expected the view's one call of Kernel.extend")
    # The source audit wants every argument referenced, so the mutation keeps the entry's position.
    rejected(work, original_adapter.replace(door, "  let _ := (book, chapter, decl)\n"
                                                  "  let k ← Adapter.installUnit a p.interface p.kernel a.declarations\n"),
             "kernel call outside its checked operation: ArtaEngine.Core.Adapter.installUnit", adapter)
    verify = Path("ArtaEngine/Closer/Verify/Auxiliaries.lean")
    original_verify = (work / verify).read_text()
    rejected(work, original_verify + "\nprivate def otherVerifier := @ArtaEngine.Core.Kernel.extend\n",
             "sealed reference ArtaEngine.Core.Kernel.extend", verify)
    rejected(work, original_verify + "\nprivate def closerEquation := ArtaEngine.Core.MemberSite.equation\n",
             "sealed reference ArtaEngine.Core.MemberSite.equation", verify)
    for module in ("Elaborate", "RangeObligations"):
        reader = Path("engine/reader/ArtaReader") / f"{module}.lean"
        source = (work / reader).read_text().replace("module\n", "module\nimport ArtaEngine.Core.Extension\n", 1)
        rejected(work, source + "\nprivate def readerEquation := ArtaEngine.Core.MemberSite.equation\n",
                 f"ArtaReader.{module}: unapproved import ArtaEngine.Core.Extension", reader)


def public_api_controls(work: Path) -> None:
    hint_controls(work)
    unlisted = Path("ArtaEngine/Core/Unlisted.lean")
    rejected(work, "module\nprivate def localOnly : Nat := 0\n",
             "Core module outside the declared API: ArtaEngine.Core.Unlisted", unlisted)

    printer_probe = Path("ArtaEngine/Rules/PrintProbe.lean")
    rejected(work, "module\nimport ArtaReader.Term\n"
             'private def diagnostic (e : Lean.Expr) : String := s!"refused {e}"\n',
             "reader or rule renders a term through Lean.Expr.instToString", printer_probe)

    types = Path("ArtaEngine/Core/Types.lean")
    original = (work / types).read_text()
    rejected(work, original + "\npublic def ArtaEngine.Core.Frozen.unlisted : Nat := 7\n",
             "public declaration outside the Core API: ArtaEngine.Core.Frozen.unlisted", types)
    (work / types).write_text(original +
                              "\npublic def ArtaEngine.escapePilot : ArtaEngine.Core.Frozen := ⟨{}, none⟩\n")
    rejected(work, "module\nimport ArtaEngine.Core.Types\nprivate def usePilot := ArtaEngine.escapePilot\n",
             "public declaration outside the Core API: ArtaEngine.escapePilot")
    (work / types).write_text(original)
    rejected(work, "module\nimport ArtaEngine.Core.Types\n"
             "public def ArtaEngine.Core.Work.spend.unlisted : Nat := 7\n",
             "public declaration outside the Core API: ArtaEngine.Core.Work.spend.unlisted")
    rejected(work, "module\nimport ArtaEngine.Core.Types\nprivate def fixture := ArtaEngine.Core.Frozen.pilot\n",
             "Unknown constant `ArtaEngine.Core.Frozen.pilot`")
    rejected(work, "module\nimport all ArtaEngine.Core.Term\n", "private import of ArtaEngine.Core.Term")
    rejected(work, "module\nimport ArtaEngine.Core.Source\n"
             "open /- comment -/ private Source.mk from ArtaEngine.Core.Source\n",
             "open private outside the sealed core")
    rejected(work, "module\nimport all ArtaReader.Lexicon\n",
             "private import of ArtaReader.Lexicon")


def term_controls(work: Path) -> None:
    # A legacy consumer can gain private access through an ordinary module import.
    (work / "ArtaEngine/SealBridge.lean").write_text("module\npublic import ArtaEngine.Core.Term\n")
    rejected(work, "import ArtaEngine.SealBridge\n", "SealProbe: private import of ArtaEngine.Core.")
    (work / "ArtaEngine/SealBridge.lean").unlink()
    rejected(work, """module
import ArtaEngine.Core.Term
open ArtaEngine.Core
private noncomputable def count {I : Frozen} {u : Nat} {s : Scope} (e : Tm I u s) : Nat :=
  Tm.rec (motive := fun _ _ => Nat) (fun {_ _} _ => 1) (fun {_} _ _ => 1)
    (fun {_} _ => 1) (fun {_} _ => 1) (fun {_} _ _ f a => 1+f+a)
    (fun {_} _ _ _ n => 1+n) (fun {_} _ _ _ _ _ d b => 1+d+b)
    (fun {_} _ _ _ _ _ _ d v b => 1+d+v+b) e
""", "sealed reference ArtaEngine.Core.Tm.rec")
    rejected(work, "module\nimport ArtaEngine.Core.Types\n"
             "private def restart := @ArtaEngine.Core.Work.run\n", "sealed reference ArtaEngine.Core.Work.run")
    for op in ("open", "binder"):
        rejected(work, "module\nimport ArtaEngine.Core.Types\n"
                 f"private def written := @ArtaEngine.Core.FormulaOrigin.{op}\n",
                 f"sealed reference ArtaEngine.Core.FormulaOrigin.{op}")
    rejected(work, "module\nimport ArtaEngine.Core.Term\n"
             "private def reading := @ArtaEngine.Core.Goal.written\n", "sealed reference ArtaEngine.Core.Goal.written")
    rejected(work, "module\nimport ArtaEngine.Core.Term\nopen ArtaEngine.Core\n"
             "def cross {I : Frozen} {x y : BinderId} (t : Tm I 0 [x]) : Tm I 0 [y] := t\n",
             "Type mismatch")
    rejected(work, "module\nimport ArtaEngine.Core.Types\n"
             "private def token := ArtaEngine.Core.Ident.checked \"x\"\n",
             "sealed reference ArtaEngine.Core.Ident.checked")
    rejected(work, "module\nimport ArtaEngine.Core.Source\n"
             "private def receive := ArtaEngine.Core.Source.receive\n",
             "sealed reference ArtaEngine.Core.Source.receive")
    # Only the startup, which compiles the build's pin record in, states what a file's bytes are.
    rejected(work, "module\nimport ArtaEngine.Core.Source\n"
             "private def pin := ArtaEngine.Core.Pin.ofRecord\n",
             "sealed reference ArtaEngine.Core.Pin.ofRecord")
    # A record enters where its pin is stated: neither of its edges is a trusted module's to call.
    for edge in ("receive", "load"):
        rejected(work, "module\nimport ArtaEngine.Core.Source\n"
                 f"private def record := ArtaEngine.Core.Artifact.{edge}\n",
                 f"sealed reference ArtaEngine.Core.Artifact.{edge}")
    # Only stage 2's comparator compares an export's records with the pinned foundation's.
    for operation in ("declarations", "admits"):
        rejected(work, "module\nimport ArtaEngine.Core.Interface\n"
                 f"private def foundationRecord := @ArtaEngine.Core.Foundation.{operation}\n",
                 f"sealed reference ArtaEngine.Core.Foundation.{operation}")
    # The refused side has no value that denotes a limit.
    rejected(work, "module\nimport ArtaEngine.Core.Types\nopen ArtaEngine.Core\n"
             "def limitAsRefusal : Result Nat := .refused .exhausted\n", "Unknown constant `ArtaEngine.Core.Refusal.exhausted`")
    rejected(work, "module\nimport ArtaEngine.Core.Types\nopen ArtaEngine.Core\n"
             "def escape {I J : Frozen} (g : Global I) : Global J := g\n", "Type mismatch")
    extension_controls(work)
    # The eliminator would reveal the private native half of the checked pair.
    rejected(work, "module\nimport ArtaEngine.Core.Adapter\nopen ArtaEngine.Core\n"
             "private def expose {I u s} (e : WitnessTerm I u s) : Nat :=\n"
             "  WitnessTerm.casesOn (motive := fun _ => Nat) e fun _ _ _ _ => 0\n",
             "sealed reference _private.ArtaEngine.Core.Adapter.0.ArtaEngine.Core.Adapter.NativeTerm from")
    # The seam: a term of the view becomes a term of the real interface only through the check.
    rejected(work, "module\nimport ArtaEngine.Closer.View\n"
             "private def unchecked := @ArtaEngine.Closer.View.restore\n",
             "Unknown constant `ArtaEngine.Closer.View.restore`")


def closer_controls(work: Path) -> None:
    # A trusted caller cannot pair a term with invented credit, even through
    # a generated eliminator, or put a hand-built fact list in an inspection call.
    for sealed, parameters in (
        ("Bracket", "p ctx"), ("FixedPremises", "ctx"), ("Fact", "ctx"),
        ("Catalog", "h"), ("PreparedRows", "I ps s v"),
    ):
        name = f"ArtaEngine.Closer.{sealed}"
        # A concrete motive keeps the private constructor out of the probe's type.
        code = ("module\nimport ArtaEngine.Closer.Prepare\nopen ArtaEngine.Core ArtaEngine.Closer\n"
                "variable {I : Frozen} {u : Nat} {s : Scope} {ctx : Ctx I u s}\n"
                "variable {p : ArtaEngine.Rules.Profile I u} {h : Fact ctx} {ps : Array Lean.Name} {v : View I}\n"
                f"private noncomputable def bypass (x : {sealed} {parameters}) : Nat :=\n"
                f"  {sealed}.casesOn (motive := fun _ => Nat) x (by intros; exact 0)\n")
        rejected(work, code, f"sealed reference {name}.casesOn")
    rejected(work, "module\nimport all ArtaEngine.Closer.Call\n",
             "private import of ArtaEngine.Closer.Call")
    # A private legacy helper is visible in the compiled audit, even if it never runs.
    rejected(work, "module\nimport ArtaEngine.Structural\nprivate def hidden := @Lean.Kernel.check\n",
             "kernel call outside its checked operation: Lean.Kernel.check")
    # Also check the loader's own module, which is allowed to mention each constructor: a text
    # built past its edge could keep a mark or a return, and a record built past its edge could
    # carry a digest of other bytes. The forgery swaps the bytes of a received value, so it is
    # well typed whatever fields the type has, and only the audit refuses it.
    for sealed in ("Source", "Artifact"):
        with (work / SOURCE).open("a") as stream:
            stream.write(f"\nnamespace ArtaEngine.Core\nprivate def forged{sealed} (x : {sealed}) (b : ByteArray) :"
                         f" {sealed} := {{x with bytes := b}}\nend ArtaEngine.Core\n")
        rejected(work, "module\nimport ArtaEngine.Core.Source\n", f"{sealed} construction outside the loading edge")
        (work / SOURCE).write_text((ROOT / SOURCE).read_text())


GROUPS = (public_api_controls, term_controls, closer_controls, registry_rows)


def controls(work: Path) -> None:
    fixture(work)
    for group in GROUPS:
        group(work)


if __name__ == "__main__":
    run_groups(__file__, *GROUPS)

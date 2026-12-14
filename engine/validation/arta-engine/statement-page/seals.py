"""Outside its module a sealed result has no constructor, so a module that forges one does
not elaborate. An accepted record has no default for a fact it reports, so a module that
completes a check without one does not elaborate, and neither does one that gives a record an
input it did not read, an occurrence no stage observed or an audit that did not check. Run
inside the Lean gate under
`lake -d engine/runtime env`, so that `lean` reads the trusted runtime's objects."""

from dataclasses import dataclass
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from engine.gate import in_slot


@dataclass(frozen=True)
class Forgery:
    what: str
    imports: str
    body: str
    refusal: str


def private(sealed: str) -> str:
    return f"Invalid `⟨...⟩` notation: Constructor for `{sealed}` is marked as private"


def sealed(name: str, imports: str, body: str) -> Forgery:
    return Forgery(name, imports, body, private(name))


# An input a record reports is observed: its digest is a value, not an option.
UNREAD = "is expected to have type\n  ArtaEngine.Modules.Digest"


FORGERIES = (
    sealed("ArtaEngine.Check.Book.Fixed", "ArtaEngine.Check.Book",
           "def forged : _ → _ → ArtaEngine.Check.Book.Fixed := fun e s => ⟨e, s⟩"),
    sealed("ArtaEngine.StatementPage.CheckedEditions", "ArtaEngine.StatementPage",
           "def forged (bytes : ArtaEngine.StatementPage.Editions) : "
           "ArtaEngine.StatementPage.CheckedEditions bytes := ⟨⟩"),
    sealed("ArtaEngine.StatementPage.Published", "ArtaEngine.StatementPage.Publish",
           "def forged (hash : ArtaEngine.Modules.Digest) : ArtaEngine.StatementPage.Published := "
           "⟨\"statement.html\", hash, \"statement.txt\", hash⟩"),
    sealed("ArtaEngine.Check.FinalRecord", "ArtaEngine.Check.FinalRecord",
           "def forged (ending : ArtaEngine.Check.Ending) : ArtaEngine.Check.FinalRecord := ⟨ending⟩"),
    Forgery("an accepted record without its challenge", "ArtaEngine.Check.FinalRecord",
            "open ArtaEngine.Check in\n"
            "def incomplete (pages : ArtaEngine.StatementPage.Published) (solutionExport : SolutionExport) :\n"
            "    FinalRecord :=\n"
            "  let read (kind : FileKind) : Observed := ⟨\"input\", kind, ArtaEngine.Modules.Digest.ofBytes .empty⟩\n"
            "  FinalRecord.completed {\n"
            "    selected := ⟨`Test.heading, .ordinary⟩, linked := ⟨#[], #[], #[]⟩, statement := read .statement,\n"
            "    proof := .exported \"input\" (read .exported).digest, supportingInputs := #[], solutionExport, kernel := .accepted,\n"
            "    installation := [], pages, requested := .replay } .replay false",
            "Fields missing: `challenge`"),
    # An acceptance binds the solution the kernel replayed, and only retention makes one.
    sealed("ArtaEngine.Check.SolutionExport", "ArtaEngine.Check.Kernel",
           "def forged (hash : ArtaEngine.Modules.Digest) : ArtaEngine.Check.SolutionExport := "
           "⟨\"solution.ndjson\", hash⟩"),
    Forgery("an accepted record without its replayed solution", "ArtaEngine.Check.FinalRecord",
            "open ArtaEngine.Check in\n"
            "def unbound (pages : ArtaEngine.StatementPage.Published) : FinalRecord :=\n"
            "  let read (kind : FileKind) : Observed := ⟨\"input\", kind, ArtaEngine.Modules.Digest.ofBytes .empty⟩\n"
            "  FinalRecord.completed {\n"
            "    selected := ⟨`Test.heading, .ordinary⟩, linked := ⟨#[], #[], #[]⟩, statement := read .statement,\n"
            "    proof := .exported \"input\" (read .exported).digest, supportingInputs := #[],\n"
            "    challenge := ArtaEngine.Modules.Digest.ofBytes .empty, kernel := .accepted, installation := [],\n"
            "    pages, requested := .replay } .replay false",
            "Fields missing: `solutionExport`"),
    # Values the types make unrepresentable: a supporting input reported without being read, by a
    # backend or through the accepted record's own constructor, an occurrence carried in the
    # evidence so far, and an audit that reports it did not check.
    Forgery("a backend reporting a supporting input it did not read", "ArtaEngine.Check.Driver",
            "def forged (backend : ArtaEngine.Check.Backend Unit) : ArtaEngine.Check.Backend Unit :=\n"
            "  { backend with supportingInputs := fun _ => #[⟨\"imported.arta\", .imported, none⟩] }",
            UNREAD),
    Forgery("an accepted record with a supporting input it did not read", "ArtaEngine.Check.FinalRecord",
            "open ArtaEngine.Check in\n"
            "def unread (pages : ArtaEngine.StatementPage.Published) (solutionExport : SolutionExport) :\n"
            "    FinalRecord :=\n"
            "  let read (kind : FileKind) : Observed := ⟨\"input\", kind, ArtaEngine.Modules.Digest.ofBytes .empty⟩\n"
            "  FinalRecord.completed {\n"
            "    selected := ⟨`Test.heading, .ordinary⟩, linked := ⟨#[], #[], #[]⟩, statement := read .statement,\n"
            "    proof := .exported \"input\" (read .exported).digest, supportingInputs := #[⟨\"imported.arta\", .imported, none⟩],\n"
            "    challenge := ArtaEngine.Modules.Digest.ofBytes .empty, solutionExport, kernel := .accepted,\n"
            "    installation := [], pages, requested := .replay } .replay false",
            UNREAD),
    Forgery("an occurrence carried in the evidence so far", "ArtaEngine.Check.FinalRecord",
            "def forged : ArtaEngine.Check.Evidence := { occurrence := some (.declaration `x) }",
            "`occurrence` is not a field of structure `ArtaEngine.Check.Evidence`"),
    Forgery("an audit that reports it did not check", "ArtaEngine.Check.FinalRecord",
            "def forged : ArtaEngine.Check.Audit := .unchecked \"\"",
            "Unknown constant `ArtaEngine.Check.Audit.unchecked`"),
    *(Forgery(f"an occurrence with {field} zero", "ArtaEngine.Check.FinalRecord",
              "open ArtaEngine.Check in\n"
              f"def zero : Occurrence := .input .statement {{ line := {line}, column := {column} }}",
              "0 < 0")
      for field, line, column in (("line", 0, 1), ("column", 1, 0))),
    Forgery("a written proof without a passing audit", "ArtaEngine.Check.FinalRecord",
            "open ArtaEngine.Check in\n"
            "def unaudited (d : ArtaEngine.Modules.Digest) : ProofRead := .written \"p.arta\" d",
            "Passed d → ProofRead"),
    Forgery("an audit of another proof text", "ArtaEngine.Check.FinalRecord",
            "open ArtaEngine.Check in\n"
            "def other (d e : ArtaEngine.Modules.Digest) (pass : Passed d) : ProofRead := .written \"p.arta\" e pass",
            "is expected to have type\n  Passed e"),
    sealed("ArtaEngine.Check.Passed", "ArtaEngine.Check.FinalRecord",
           "def forged (d : ArtaEngine.Modules.Digest) : ArtaEngine.Check.Passed d := ⟨⟩"),
    Forgery("the named constructor of a passing audit", "ArtaEngine.Check.FinalRecord",
            "#check ArtaEngine.Check.Passed.mk", "Unknown constant `ArtaEngine.Check.Passed.mk`"),
)


def main() -> int:
    if not in_slot():
        sys.exit("run through the Arta Lean gate")
    failed = False
    with TemporaryDirectory() as scratch:
        for number, forgery in enumerate(FORGERIES):
            source = Path(scratch) / f"Forgery{number}.lean"
            source.write_text(f"module\nimport {forgery.imports}\n{forgery.body}\n")
            run = subprocess.run(["lean", "-DwarningAsError=true", str(source)],
                                 capture_output=True, text=True, timeout=600)
            output = run.stdout + run.stderr
            if run.returncode == 0:
                print(f"{forgery.what}: a forged value elaborated", file=sys.stderr)
                failed = True
            elif forgery.refusal not in output:
                print(f"{forgery.what}: the forgery failed for another reason:\n{output}", file=sys.stderr)
                failed = True
            else:
                print(f"{forgery.what}: {forgery.refusal}")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())

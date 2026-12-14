module
public import ArtaEngine.Core.Types

public section
/-! The public command's arguments, parsed before any input is opened. A request the command
cannot parse is the caller's error, so it is refused. -/
namespace ArtaEngine.Check
open ArtaEngine.Core (Refusal Result)

inductive ProofInput where
  | exported (file : System.FilePath)
  | written (file : System.FilePath)
  deriving Repr

structure Request where
  statement : System.FilePath
  theoremName : Option Lean.Name
  proofInput : ProofInput
  requireUnconditional : Bool
  deriving Repr

private def pathArg (s : String) : Except Refusal System.FilePath := do
  if s.isEmpty || s.startsWith "--" then throw ⟨"expected a filename"⟩
  return s

private def usage :=
  "usage: arta check STATEMENT [--theorem NAME] [--require-unconditional] --export FILE"

/-- No option may be given twice. The preview cannot assemble proof text, so `--proof` is refused
in any option position before any input is opened, instead of starting a check that could only stop
at the proof-text stage. Operand positions (`STATEMENT`, `--export`, `--theorem`) are parsed as
operands, not options. -/
private def flags (path : System.FilePath) :
    List String → Option Lean.Name → Option ProofInput → Bool → Except Refusal Request
  | [], name, some input, strict => .ok ⟨path, name, input, strict⟩
  | [], _, none, _ => throw ⟨"supply --export FILE"⟩
  | "--theorem" :: spelling :: more, none, input, strict => do
    let name := spelling.toName
    if name == .anonymous then throw ⟨s!"invalid qualified theorem name {spelling.quote}"⟩
    flags path more (some name) input strict
  | "--require-unconditional" :: more, name, input, false => flags path more name input true
  | "--export" :: file :: more, name, none, strict => do
    flags path more name (some (.exported (← pathArg file))) strict
  | "--proof" :: _, _, _, _ => throw ⟨"proof text is not supported in this preview; use --export"⟩
  | option :: _, _, _, _ => throw ⟨s!"unknown, incomplete or repeated argument {option.quote}"⟩

def arguments (args : List String) : Result Request :=
  let parsed : Except Refusal Request := match args with
    | "check" :: statement :: rest => do flags (← pathArg statement) rest none none false
    | _ => throw ⟨usage⟩
  match parsed with
  | .ok request => .ok request
  | .error why => .refused why

end ArtaEngine.Check

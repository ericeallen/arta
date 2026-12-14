module
public import Lean.Data.Json.Parser

public section
/-! # Structured names on the wire

A structured name is a non-empty JSON array of string and natural-number components, read from the
first: `["Corpus", "Axler", 1]` is `Corpus.Axler.1`. The book manifest's identities and the modular
worker's declaration names are both read here, each into its own kind of name, so one grammar
decides both: the worker is compiled by the pinned modular toolchain, and this module is written to
compile under it and the engine's toolchain alike. -/
namespace ArtaEngine.StructuredName

/-- The name `j` spells, built from `anonymous` by `str` for a string component and `num` for a
number. An empty array and an empty string component are refused. -/
def decode {α : Type} (anonymous : α) (str : α → String → α) (num : α → Nat → α) (j : Lean.Json) :
    Except String α := do
  let parts ← j.getArr?
  if parts.isEmpty then throw "missing structured name"
  parts.foldlM (init := anonymous) fun n p => do
    match p with
    | .str s => if s.isEmpty then throw "empty name component" else return str n s
    | _ => return num n (← p.getNat?)

end ArtaEngine.StructuredName

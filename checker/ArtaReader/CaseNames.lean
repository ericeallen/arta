import Lean

/-! Library-declared part names for the cases of an induction principle. After `We use induction
on x`, a heading `Proof of the base case` or `Proof of the inductive step` opens the case a name
declares, as `Case p` opens the case its pattern names. A principle declares its names,
`attribute [case_name "base case" zero] Nat.recAux`. One that declares none, and has one case
without an induction hypothesis and one with, has the names `base case` and `inductive step`;
any other takes `Case` blocks only. -/
namespace Arta.CaseNames
open Lean Meta

/-- A phrase naming the case of the rule `rule` of the principle `eliminator`. -/
structure Declaration where
  eliminator : Name
  rule : Name
  words : List String
  deriving Inhabited

initialize extension : SimpleScopedEnvExtension Declaration (Array Declaration) ←
  registerSimpleScopedEnvExtension { addEntry := Array.push, initial := #[] }

/-- `@[case_name "base case" zero]` on an induction principle: the phrase names the case of its
rule `zero`. -/
syntax (name := caseNameAttribute) "case_name" str ident : attr

initialize registerBuiltinAttribute {
  name := `caseNameAttribute
  descr := "a library-declared part name for a case of an induction principle"
  add := fun eliminator stx scope => do
    let some phrase := stx[1].isStrLit? | throwError "a case name is written as a string"
    let words := phrase.splitOn " "
    unless !words.isEmpty &&
        words.all (fun w => !w.isEmpty && w.all (fun c => c.isAlphanum || c == '_')) do
      throwError "a case name is nonempty words separated by single spaces"
    let rule := stx[2].getId
    let rules ← (do
      let info ← getElimInfo eliminator
      return info.altsInfo.map (·.name) : MetaM (Array Name)).run'
    unless rules.contains rule do
      throwError m!"{eliminator} has no rule {rule}: its rules are {rules.toList}"
    extension.add { eliminator, rule, words } scope
}

/-- The phrases declared for the case of `eliminator`'s rule `rule`. -/
def declared (env : Environment) (eliminator rule : Name) : Array (List String) :=
  ((extension.getState env).filter fun d => d.eliminator == eliminator && d.rule == rule).map
    (·.words)

/-- Whether `eliminator` declares any case name. -/
def declares (env : Environment) (eliminator : Name) : Bool :=
  (extension.getState env).any (·.eliminator == eliminator)

/-- The default names, where a principle declares none: `base case` for its one case without an
induction hypothesis, `inductive step` for its one case with one. -/
def defaultName (hasHypothesis : Bool) : List String :=
  if hasHypothesis then ["inductive", "step"] else ["base", "case"]

/-- The words a heading's descriptor writes, `the base case` read as `base case`. -/
def headingWords (descriptor : String) : List String :=
  match (descriptor.trimAscii.toString.splitOn " ").filter (!·.isEmpty) with
  | "the" :: rest => rest
  | words => words

end Arta.CaseNames

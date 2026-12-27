import ArtaReader.Certify.KernelCheck

/-!
# What is open behind a proof

`sorryAx` is among the axioms of a proof in two cases, which Lean does not tell apart. The proof may be
open itself. Or it may be complete and rest on an open result: one that it cites, or that a declaration
behind it does. The certified check reads the text of the second kind as that of any other proof, with
the statement of the open result taken as given. So it asks here which kind a proof is (`ofProof`), and
whether it can read the text at all (`computedWith`): it unfolds definitions, and one that computes with
a `sorry` says nothing.
-/

namespace Arta.Certify.Admissions

open Lean Meta

/-- A declaration that has a `sorry` of its own, by the name that its author gave it. -/
structure OpenResult where
  name : Name
  /-- The module that declares it; none for the file that is checked. -/
  module? : Option Name
  deriving BEq, Inhabited

/-- `results` in a message, those of one file together: `Early.last, Early.later (Early.lean); Here.next (this
file)`. -/
def describe (results : Array OpenResult) : String :=
  let file : Option Name → String
    | none => "this file"
    | some module =>
      let parts := module.components.map fun (part : Name) => part.toString (escape := false)
      ((System.mkFilePath parts).addExtension "lean").toString
  let modules := (results.toList.map (·.module?)).eraseDups
  "; ".intercalate <| modules.map fun module? =>
    let names := results.toList.filterMap fun result =>
      if result.module? == module? then some (privateToUserName result.name).toString else none
    s!"{", ".intercalate names} ({file module?})"

/-- What is open behind a proof: nothing, unless `sorryAx` is among its axioms. -/
structure Admissions where
  /-- The proof has a `sorry` of its own, in its term or in a lemma that Lean made for it. -/
  own : Bool := false
  /-- The other declarations behind it that have one, in the order of their names. -/
  results : Array OpenResult := #[]
  deriving Inhabited

/-- All open results behind the theorem `name` of this file, itself included if it is one. -/
def Admissions.all (found : Admissions) (name : Name) : Array OpenResult :=
  let itself : Array OpenResult := if found.own then #[{ name, module? := none }] else #[]
  itself ++ found.results

/-- Whether `sorryAx` is among the axioms of the constant `name`. -/
private def restsOnSorry (name : Name) : CoreM Bool :=
  return (← collectAxioms name).contains ``sorryAx

/-- An admission in the actual source term or any declaration it reaches. A matching theorem
name lets Lean collect its whole footprint in one memoized walk; arbitrary API inputs are
checked by their actual constants instead, never by trusting a supplied name. -/
private def hasAdmission (name : Name) (type value : Expr) : MetaM Bool := do
  if type.hasSorry || value.hasSorry then return true
  if let some (.thmInfo info) := (← getEnv).find? name then
    if info.type == type && info.value == value then return ← restsOnSorry name
  (type.getUsedConstants ++ value.getUsedConstants).anyM (restsOnSorry ·)

/-- The declarations that name `sorryAx`, among `start` and all that `next` leads to from them. Lean
records the axioms of an imported declaration, so the search passes over one without `sorryAx`. -/
private def openAmong (next : ConstantInfo → MetaM NameSet) (start : Array Name) : MetaM NameSet := do
  let env ← getEnv
  let mut pending := start
  let mut seen : NameSet := {}
  let mut found : NameSet := {}
  repeat
    let some name := pending.back? | break
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.find? name | continue
    if (env.getModuleIdxFor? name).isSome && !(← restsOnSorry name) then continue
    let used ← next info
    if used.contains ``sorryAx then found := found.insert name
    pending := pending ++ used.toArray
  return found

/-- `names` as open results, each once and in order, a lemma that Lean made for a declaration under the
name of that declaration. -/
private def openResults (names : NameSet) : CoreM (Array OpenResult) := do
  let env ← getEnv
  let written := names.foldl (fun found name => found.insert (KernelCheck.written env name)) ({} : NameSet)
  return (written.toArray.qsort Name.lt).map fun name =>
    { name, module? := (env.getModuleIdxFor? name).bind (env.header.moduleNames[·.toNat]?) }

/-- What is open behind `name`, which has `sorryAx` among its axioms and names the constants `used`. A
`sorry` for which no other declaration accounts is its own. -/
private def behind (name : Name) (used : NameSet) : MetaM Admissions := do
  let found ← openResults (← openAmong (fun info => return info.getUsedConstantsAsSet) used.toArray)
  let itself := KernelCheck.written (← getEnv) name
  let results := found.filter (·.name != itself)
  return { own := used.contains ``sorryAx || results.size < found.size || results.isEmpty, results }

/-- What is open behind the proof `value` of `type`, the theorem `name`. -/
def ofProof (name : Name) (type value : Expr) : MetaM Admissions := do
  unless ← hasAdmission name type value do return {}
  behind name (type.getUsedConstantsAsSet ++ value.getUsedConstantsAsSet)

/-- Whether every `sorry` in a statement and its proof is one that Lean puts where it reports an error. -/
def onlyRecovered (type value : Expr) : Bool :=
  (type.hasSyntheticSorry || value.hasSyntheticSorry) &&
    !type.hasNonSyntheticSorry && !value.hasNonSyntheticSorry

/-- What is open behind the declaration `info`, which has `sorryAx` among its axioms. -/
def ofDeclaration (info : ConstantInfo) : MetaM Admissions :=
  behind info.name info.getUsedConstantsAsSet

/-- The constants that a computation meets in `info`: those of its type and, if it is a definition, of
its value, in both outside the proofs, with which nothing computes. -/
private def computed (info : ConstantInfo) : MetaM NameSet := do
  let found ← IO.mkRef <| match info with
    | .inductInfo family => NameSet.ofList family.ctors
    | _ => {}
  for expression in #[info.type] ++ info.value?.toArray do
    forEachExpr' expression fun part => do
      if ← isProof part then return false
      if let .const name _ := part then found.modify (·.insert name)
      return true
  found.get

/-- The declarations that have a `sorry` in what they compute, among those that the check may unfold as
it reads the proof `value` of `type`. One that only holds an open proof is not among them. -/
def computedWith (type value : Expr) : MetaM (Array OpenResult) := do
  openResults (← openAmong computed (type.getUsedConstants ++ value.getUsedConstants))

end Arta.Certify.Admissions

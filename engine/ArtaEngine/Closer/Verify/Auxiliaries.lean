module
public import ArtaEngine.Closer.RecordSite
public import ArtaEngine.Closer.Wire.Rows
public import ArtaEngine.Core.Adapter

public section
/-! # Installing closer auxiliary theorems

Install each auxiliary theorem of a `DecodedWitness` as a private kernel-checked theorem in the
chapter `Kernel` (`withCheckedAuxiliaries`) and then compile the witness leaf against the extended
kernel. Because wire auxiliary calls pass only suffix universe arguments, `restoreNames` prepends
the owner's `prefixLevels` to every `.auxiliary i` call and routes other globals through `inverse`
and `inc`. -/
namespace ArtaEngine.Closer.Verify
open ArtaEngine.Core
open Lean (Name)

/-- A wire auxiliary supplies its extra universe arguments. Its private theorem
also takes every owner universe, in order. Other names keep their exact headers. -/
private def restoreNames {I : Frozen} {u : Nat} {s : Scope} (wire installed : Frozen) (owner : AuxiliaryOwner)
    (prefixLevels : Array (Level u)) (inverse : Rebase wire I u []) (inc : Inclusion I installed) :
    Rebase wire installed u s where
  const g levels := do
    match g.header.kind with
    | .auxiliary i =>
      Work.spend (prefixLevels.size + levels.size)
      Tm.global (GeneratedName.auxiliary owner i).spelling (prefixLevels ++ levels.toArray)
    | _ => do
      let real ← inc.term (← inverse.const g levels)
      real.thin (fun {_} (pos : At _ []) => nomatch pos)
  owner g := do
    let ⟨real, fields⟩ ← inverse.owner g
    let next ← installed.resolve real.header.name
    if equal : next.header.fields.getD 0 = real.header.fields.getD 0 then return ⟨next,equal.trans fields⟩
    else Work.engineFault "a retained projection changed its field count"

/-- Build the vector of formal `Level.param` arguments for the first `n` owner universes. -/
private def ownerLevels (u n : Nat) (fits : n ≤ u) : Work (Array (Level u)) := do
  Work.spend n
  return Array.ofFn fun i : Fin n => .param (i.castLE fits)

/-- Convert each auxiliary block in `witness` into an ordered `GeneratedDeclaration` step that
compiles its type and value with `restoreNames` and checks it as a `.theoremBody`. -/
private def declarations {slot : BinderId} {ps : Array Name} {s : Scope} (I : Frozen)
    (site : RecordSite) (source : CandidateSource) (witness : Wire.DecodedWitness slot ps s)
    (inverse : ∀ {u}, Rebase witness.interface I u []) :
    Work (List (GeneratedDeclaration I .candidate)) := do
  let aux := witness.auxiliaries
  let mut steps : Array (GeneratedDeclaration I .candidate) := #[]
  for h : i in [:aux.size] do
    Work.spend
    let a := aux[i].block
    Work.spend (ps.size + a.levels.size)
    let levels := ps ++ a.levels
    steps := steps.push ⟨.auxiliary site.owner i source, levels, fun J inc => do
      let prefixLevels ← ownerLevels levels.size ps.size (by simp [levels])
      let names := restoreNames witness.interface J site.owner prefixLevels inverse inc
      let (type, value) ← a.compile ps i names
      return .theoremBody type.term value.term⟩
  Work.spend steps.size
  return steps.toList

/-- Install the reached theorems in dependency order. Compile the named leaf
under the claim's retained telescope before passing it to the record writer. -/
def withCheckedAuxiliaries {α : Type} {slot : BinderId} {ps : Array Name} {s : Scope}
    (k : Kernel) (site : RecordSite) (source : CandidateSource) (witness : Wire.DecodedWitness slot ps s)
    (claim : Tm k.interface ps.size [])
    (use : (next : Kernel) → Inclusion k.interface next.interface → WitnessTerm next.interface ps.size [] → Work α)
    (inverse : ∀ {u}, Rebase witness.interface k.interface u [] := fun {_} => .inclusion witness.interface k.interface) :
    Work α := do
  let steps ← declarations k.interface site source witness inverse
  let checked ← k.extend steps
  let prefixLevels ← ownerLevels ps.size ps.size (Nat.le_refl _)
  let names := restoreNames witness.interface checked.val.interface site.owner prefixLevels inverse checked.property
  source.judge do
    let leaf ← witness.closeAt (← checked.property.term claim) names
    use checked.val checked.property leaf

end ArtaEngine.Closer.Verify

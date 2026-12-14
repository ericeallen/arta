module
public import ArtaEngine.Modules.Manifest

public section
/-! # Pairwise agreement components

Partition readings of a citation or world key into mutually agreeing `AgreementComponent`s sorted by
the caller's `before` order (so the earliest reading becomes each component's `representative`).
`agreementComponents` compares each candidate directly with every existing member rather than only
the representative, refusing non-transitive partial matches or bridges between separate groups. -/
namespace ArtaEngine.Modules

/-- One equivalence class of mutually agreeing indices into an array of `size` readings. -/
structure AgreementComponent (size : Nat) where
  representative : Fin size
  others : Array (Fin size)

/-- All indices belonging to `c`, starting with its `representative`. -/
def AgreementComponent.members {size : Nat} (c : AgreementComponent size) : Array (Fin size) :=
  #[c.representative] ++ c.others

/-- Each new member compares with every earlier member, including those already
in components. A partly matching component contains a failed endpoint. Joining
two existing components would connect an already mismatching pair. -/
def agreementComponents {α : Type} (readings : Array α) (label : α → String)
    (before : α → α → Bool) (direct : α → α → Except AdmissionError Bool) :
    Except AdmissionError (Array (AgreementComponent readings.size)) := do
  let mut groups : Array (AgreementComponent readings.size) := #[]
  let order := (Array.finRange readings.size).toList.mergeSort fun i j => before readings[i] readings[j]
  let conflict (a b : Fin readings.size) :=
    AdmissionError.refused s!"connected readings disagree: {label readings[a]} and {label readings[b]}"
  for i in order do
    let mut joined : Option (Fin readings.size) := none
    let mut updated := #[]
    for group in groups do
      let mut yes := false
      let mut failed := none
      for j in group.members do
        if ← direct readings[j] readings[i] then yes := true else failed := some j
      if yes then
        if let some j := failed then throw (conflict j i)
        if let some other := joined then throw (conflict other group.representative)
        joined := some group.representative
        updated := updated.push {group with others := group.others.push i}
      else updated := updated.push group
    if joined.isNone then updated := updated.push ⟨i, #[]⟩
    groups := updated
  return groups

end ArtaEngine.Modules

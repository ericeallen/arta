module
public import ArtaEngine.Modules.Manifest

public section
/-! A declaration, obligation or discharge has one original site. Instantiating a
provider again does not introduce another graph vertex. -/
namespace ArtaEngine.Modules

/-- Endpoints are positions in the one finite list of original sites. -/
structure SiteGraph (n : Nat) where
  labels : Vector String n
  needs : Vector (Array (Fin n)) n

/-- Ranks strictly decrease on every selected edge, including prerequisite and
provider edges. A directed cycle in a returned graph would give k < k. -/
structure OrderedSites {n : Nat} (graph : SiteGraph n) where
  private mk ::
  ranks : Vector Nat n
  earlier : ∀ i : Fin n, ∀ j ∈ graph.needs[i], ranks[j] < ranks[i]

private def numberSites {n : Nat} (graph : SiteGraph n) :
    Nat → List (Fin n) → Fin n → Vector (Option Nat) n → Except AdmissionError (Vector (Option Nat) n)
  | fuel, path, i, ranks => do
    if ranks[i].isSome then return ranks
    if path.contains i then
      let names := (i :: (path.takeWhile (· != i)).reverse ++ [i]).map fun k => graph.labels[k]
      throw (.refused s!"cyclic link: {String.intercalate " → " names}")
    match fuel with
    | 0 => throw (.unavailable "exhausted the finite site set")
    | remaining+1 =>
      let mut ranks := ranks
      let mut rank := 0
      for j in graph.needs[i] do
        ranks ← numberSites graph remaining (i :: path) j ranks
        let some r := ranks[j] | throw (.unavailable "missing prerequisite rank")
        rank := max rank (r + 1)
      return ranks.set i (some rank)

def SiteGraph.order {n : Nat} (g : SiteGraph n) : Except AdmissionError (OrderedSites g) := do
  let mut assigned := Vector.replicate n none
  for i in Array.finRange n do assigned ← numberSites g n [] i assigned
  let ranks ← assigned.mapM fun
    | some r => pure r
    | none => throw (.unavailable "unranked original site")
  if h : ∀ i : Fin n, ∀ j ∈ g.needs[i], ranks[j] < ranks[i] then return ⟨ranks,h⟩
  else throw (.unavailable "invalid link order")

end ArtaEngine.Modules

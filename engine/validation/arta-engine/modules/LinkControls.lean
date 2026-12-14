import ArtaEngine.Modules.Components
import ArtaEngine.Modules.Requirements

open ArtaEngine.Modules

private def refused {α : Type} (r : Except AdmissionError α) (why : String) : Except String Unit :=
  match r with
  | .ok _ => .error s!"accepted case requiring {why}"
  | .error (.refused msg) => unless msg.contains why do throw msg
  | .error (.unavailable msg) => .error msg

private def explain {α : Type} (r : Except AdmissionError α) : Except String α :=
  r.mapError fun | .refused s | .unavailable s => s

private def checks : Except String Unit := do
  let readings := #[1,2,3,10]
  let same (x y : Nat) : Except AdmissionError Bool := return x / 4 == y / 4
  let partition ← explain (agreementComponents readings toString (· ≤ ·) same)
  let members := partition.map fun c => c.members.map fun i => readings[i]
  unless members == #[#[1,2,3], #[10]] do throw s!"wrong members {members}"
  let near (x y : Nat) : Except AdmissionError Bool := return max x y - min x y ≤ 1
  for order in [[1,2,3], [1,3,2], [2,1,3], [2,3,1], [3,1,2], [3,2,1]] do
    refused (agreementComponents order.toArray toString (fun _ _ => true) near) "connected readings disagree"
  let g : SiteGraph 4 := ⟨#v["book theorem","cited result","provider","external premise"],
    #v[#[1], #[2], #[3], #[]]⟩
  let sorted ← explain g.order
  unless sorted.ranks == #v[3,2,1,0] do throw "incorrect transitive ranks"
  let cycle := {g with needs := g.needs.set 2 #[3,0]}
  refused (cycle.order.map fun _ => ()) "cyclic link"
  let self := {g with needs := g.needs.set 1 #[1]}
  refused (self.order.map fun _ => ()) "cyclic link"
  let empty : SiteGraph 0 := ⟨#v[], #v[]⟩
  discard <| explain empty.order
  let k := Arta.CiteKey.obligation `External `definition.domain
  let book := Arta.CiteKey.item `Book `Theorem `one none
  let sites : Vector (SelectedSite 5) 5 := #v[
    .declaration `Subject false #[1,2], .hole book #[3] (some 2),
    .declaration `Proof true #[3,4], .hole k #[] none, .hole book #[] none]
  let report ← explain (DependencyReport.trace sites)
  let req ← explain (report.forTheorems `Book [0])
  unless req.internal == [4] && req.external == [3] && req.conjectures == [2] &&
      req.rank == (1,1) do throw "wrong dependency report over the diamond"
  let complete := sites.set 4 (.hole book #[] (some 3))
  let lower ← explain (DependencyReport.trace complete)
  let completeReq ← explain (lower.forTheorems `Book [0])
  unless completeReq.rank == (0,1) && completeReq.precedes req do throw "preferred an incomplete in-book assignment"

def main : IO Unit := do
  IO.ofExcept checks
  IO.println "Direct pair checks on every member, all six bridge orders, and cyclic, acyclic and empty link graphs passed."

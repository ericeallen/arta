import ArtaEngine.Structural

open Lean ArtaEngine.Structural

private def mapAtoms (budget : Nat) (replace : Nat → Expr → Expr) (e : Expr) :=
  Prod.fst <$> transform budget e () (fun state _ _ => state) replace

private def checks : Except String Unit := do
  let c := mkConst `hole
  let t := Expr.forallE `a c (.letE `b c c (.lam `z c (.app c (.proj `Owner 0 c)) .implicit) true) .instImplicit
  let mapped ← mapAtoms 11 (fun d a => if a == c then .bvar d else a) t
  let expected := Expr.forallE `a (.bvar 0) (.letE `b (.bvar 1) (.bvar 1)
    (.lam `z (.bvar 2) (.app (.bvar 3) (.proj `Owner 0 (.bvar 3))) .implicit) true) .instImplicit
  unless mapped.equal expected do throw "binder depth or constructor fields changed"
  let (_, seen) ← transform 11 t ([] : List Name) (fun seen _ e => match e with
    | .const n _ | .proj n .. => seen ++ [n]
    | _ => seen) (fun _ atom => atom)
  unless seen == [`hole, `hole, `hole, `hole, `hole, `Owner, `hole] do throw "missing occurrence or projection owner"
  let names ← constants 11 t
  unless names.toList.length == 2 && names.contains `Owner && names.contains `hole do throw "incomplete chapter dependencies"
  let cost := 12
  let shared := (List.range cost).foldl (fun e _ => mkApp e e) c
  let count := 2 ^ (cost + 1) - 1
  let low := mapAtoms (count - 1) (fun _ x => x) shared
  unless low matches .error "term traversal budget exhausted" do throw "partial mapping after exhaustion"
  unless (constants (count - 1) shared).isOk == false do throw "fold skipped shared occurrences"
  discard <| mapAtoms count (fun _ x => x) shared
  let applied := mkApp (mkLambda `x .default (mkSort .zero) (.bvar 0)) c
  let sub ← mapAtoms 4 (fun d e => match e with
    | .bvar i => if i == d then c else e
    | _ => e) applied.appFn!.bindingBody!
  unless sub.equal c do throw "closed replacement at the binder"
  if (mapAtoms 0 (fun _ x => x) c).isOk then throw "zero budget visited an atom"

def main : IO Unit := do
  IO.ofExcept checks
  IO.println "Binder depth, node identity, projection owners and exact shared-occurrence thresholds passed."

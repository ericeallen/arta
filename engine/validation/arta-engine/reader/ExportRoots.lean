import ArtaReader.Export
import LeanExport.Parse

/-! The decoded roots of checked-in exports, and the one decoder's agreement with the export decoder
it replaced. `smoke.py` runs this on the eleven registered headings' per-page exports, the shaped
parallelogram heading and the registered host.

For every root `readPrefix` decodes (each declaration's type; the values of `pathDefinitions`, of safe
`_template` definitions and of `Arta.KeyAgreement` theorems), read independently by the toolchain's
`LeanExport` parser, the load's term is `Term.identical` to the reference decoder's: a copy of the
export decoder before census follow-up B, uncharged and uncapped. The one decoder charges exactly one
step per node the reference builds, for each root and for a whole load through `extendSignatures`.
A seeded property test checks the same on generated closed terms under the depth cap.

Each signature's type also decodes again from its erasure to the identical term, binders and written
operands included: `Signatures.dataHead` classifies the type itself on that ground. -/
open Lean ArtaReader

/-- The export decoder before census follow-up B (`Term.fromExport`): no allowance and no depth cap.
It counts the nodes it enters, one at each edge that materializes a shared child. -/
private def reference (Γ : Binders) (localAt boundAt : Nat → Except String (Var Γ)) (expr : Expr) :
    ExceptT String (StateM Nat) (Term Γ) := do
  modify (· + 1)
  match expr with
  | .fvar ⟨.num .anonymous i⟩ => return .var (← localAt i)
  | .bvar i => return .var (← boundAt i)
  | .const n us => return .const n us
  | .sort u => return .sort u
  | .lit v => return .lit v
  | .app f a => return .app (← reference Γ localAt boundAt f) (← reference Γ localAt boundAt a)
  | .forallE n t e bi =>
    return .forallE {name := n} (← reference Γ localAt boundAt t)
      (← reference ({name := n} :: Γ) (lift localAt) (bind boundAt) e) bi
  | .lam n t e bi =>
    return .lam {name := n} (← reference Γ localAt boundAt t)
      (← reference ({name := n} :: Γ) (lift localAt) (bind boundAt) e) bi
  | .letE n t v e d =>
    return .letE {name := n} (← reference Γ localAt boundAt t) (← reference Γ localAt boundAt v)
      (← reference ({name := n} :: Γ) (lift localAt) (bind boundAt) e) d
  | .proj n i e => return .proj n i (← reference Γ localAt boundAt e)
  | .mdata _ e => reference Γ localAt boundAt e
  | .mvar _ => throw "unresolved term metavariable in input"
  | .fvar _ => throw "unknown wire local"
where
  lift {b : Binder} (f : Nat → Except String (Var Γ)) (i : Nat) : Except String (Var (b :: Γ)) := Fin.succ <$> f i
  bind {b : Binder} (f : Nat → Except String (Var Γ)) : Nat → Except String (Var (b :: Γ))
    | 0 => pure 0
    | i+1 => Fin.succ <$> f i

/-- A closed root through the reference decoder, with the number of nodes it built. -/
private def referenceClosed (e : Expr) : Except String (ClosedExpr × Nat) :=
  match (reference [] (fun _ => throw "local in closed declaration")
      (fun i => throw s!"loose bound variable {i} in declaration") e).run.run 0 with
  | (.ok t, nodes) => .ok (t, nodes)
  | (.error why, _) => .error why

/-- What a `Search` computation spends of `fuel`, with its result. -/
private def spent (search : Search α) (fuel : Nat) : Except String (α × Nat) :=
  match search.run.run fuel with
  | none => .error s!"exhausted {fuel} steps"
  | some (.error why, _) => .error why
  | some (.ok value, left) => .ok (value, fuel - left)

/-- One closed root: the one decoder gives the reference's term and charges exactly its nodes. -/
private def agrees (what : String) (e : Expr) : Except String (ClosedExpr × Nat) := do
  let (expected, nodes) ← referenceClosed e
  let (decoded, charge) ← spent (ClosedExpr.fromWire e) (nodes + 1)
  unless decoded.identical expected do throw s!"{what}: the one decoder's term differs from the reference's"
  unless charge == nodes do throw s!"{what}: charged {charge} steps for {nodes} nodes"
  return (expected, nodes)

private def sameRoot (what : String) (loaded expected : Option ClosedExpr) : Except String Unit :=
  match loaded, expected with
  | some a, some b => unless a.identical b do throw s!"{what}: the load's term differs from the reference's"
  | none, none => pure ()
  | _, _ => throw s!"{what}: the load and the reference disagree on whether it has this root"

/-- The roots `readPrefix` decodes, as the reference reads them from `LeanExport`'s constants. -/
private structure Roots where
  types : Std.HashMap Name ClosedExpr := {}
  pathBodies : Std.HashMap Name ClosedExpr := {}
  templateBodies : Std.HashMap Name ClosedExpr := {}
  agreements : Array ClosedExpr := #[]
  /-- What `extendSignatures` decodes: each declaration, with a body where the reader keeps one. -/
  records : Array SignatureSource := #[]
  recordNodes : Nat := 0
  nodes : Nat := 0
  count : Nat := 0

private def Roots.add (r : Roots) (what : String) (e : Expr) (record : Bool) : Except String (ClosedExpr × Roots) := do
  let (term, nodes) ← agrees what e
  return (term, {r with
    nodes := r.nodes + nodes, count := r.count + 1
    recordNodes := if record then r.recordNodes + nodes else r.recordNodes})

private def roots (env : LeanExport.ExportedEnv) : Except String Roots :=
  env.constOrder.foldlM (init := {}) fun r n => do
    let some info := env.constMap[n]? | throw s!"{n}: missing from the export's constants"
    let (type, r) ← r.add s!"{n} type" info.type true
    let mut r := {r with types := r.types.insert n type}
    let (kind, value) : SignatureKind × Option Expr := match info with
      | .defnInfo d => (.definition (d.safety == .safe), some d.value)
      | _ => (.other, none)
    let path := pathDefinitions.contains n
    let template := kind matches .definition true && n matches .str _ "_template"
    let kept := if path || template then value else none
    if let some e := kept then
      let (body, next) ← r.add s!"{n} value" e true
      r := if path then {next with pathBodies := next.pathBodies.insert n body}
        else {next with templateBodies := next.templateBodies.insert n body}
    r := {r with records := r.records.push ⟨n, info.levelParams, info.type, kind, kept⟩}
    if let .thmInfo t := info then
      if (`Arta.KeyAgreement).isPrefixOf n then
        let (body, next) ← r.add s!"{n} value" t.value false
        r := {next with agreements := next.agreements.push body}
    return r

/-- Every root the load decodes is the reference's. Returns the roots, with what a load of the same
declarations through `extendSignatures` charges: the nodes of each type and of each body the reader
keeps, one step per node (`main` compares). -/
private def agreeWithReference (path : System.FilePath) (bytes : ByteArray) (env : LeanExport.ExportedEnv) :
    Except String (Roots × Nat) := do
  let r ← roots env
  let loaded ← (readPrefix bytes).mapError toString
  unless loaded.sigs.size == r.types.size do throw s!"{path}: the load and the reference differ in declarations"
  for (n, sig) in loaded.sigs do
    sameRoot s!"{n} type" (some sig.type) r.types[n]?
    sameRoot s!"{n} path body" sig.pathBody r.pathBodies[n]?
    sameRoot s!"{n} template body" sig.templateBody r.templateBodies[n]?
  unless loaded.reflDecls.size == r.agreements.size &&
      (loaded.reflDecls.zip r.agreements).all fun (d, body) => d.value.identical body do
    throw s!"{path}: the load's agreement bodies differ from the reference's"
  let (extended, charge) ← spent (extendSignatures (m := Search) {} r.records fun _ => pure []) (r.recordNodes + 1)
  unless extended.size == r.types.size do throw s!"{path}: extendSignatures lost declarations"
  return (r, charge)

/-- Each signature's type decodes from its erasure to the identical term. -/
private def typesRoundTrip (path : System.FilePath) (sigs : Signatures) : Except String Nat := do
  for (name, sig) in sigs do
    let raw ← sig.type.raw.evaluate.mapError toString
    let (again, _) ← spent (ClosedExpr.fromWire raw) Search.defaultFuel
    unless again.identical sig.type do
      throw s!"{path}: the erasure of the type of {name} decodes to a different term"
  return sigs.size

/-! ## Generated closed terms

A seeded generator of closed expressions under the depth cap, with shared subterms, every expression
constructor the decoder reads (metadata included) and arbitrary universe levels. -/

private abbrev Gen := StateM StdGen

private def below (n : Nat) : Gen Nat := do
  let (k, g) := randNat (← get) 0 (n - 1)
  set g
  return k

private def pick (xs : Array α) [Inhabited α] : Gen α := return xs[← below xs.size]!

private def level : Nat → Gen Level
  | 0 => pick #[.zero, .param `u, .param `v]
  | fuel + 1 => do
    match ← below 6 with
    | 0 => return .succ (← level fuel)
    | 1 => return .max (← level fuel) (← level fuel)
    | 2 => return .imax (← level fuel) (← level fuel)
    | _ => level 0

private def binderName : Gen Name := pick #[`x, `y, .anonymous, `x.y, .num `h 2]
private def binderInfo : Gen BinderInfo := pick #[.default, .implicit, .strictImplicit, .instImplicit]

/-- The nodes on the longest path of `e` as the one decoder enters them: one per expression node,
metadata included. The decoder enters no level. -/
private def pathDepth : Expr → Nat
  | .app f a => max (pathDepth f) (pathDepth a) + 1
  | .forallE _ t e _ | .lam _ t e _ => max (pathDepth t) (pathDepth e) + 1
  | .letE _ t v e _ => max (pathDepth t) (max (pathDepth v) (pathDepth e)) + 1
  | .proj _ _ e | .mdata _ e => pathDepth e + 1
  | _ => 1

/-- An expression closed under `binders` binders, `fuel` constructors deep or a spine of up to 300
applications around one that is, and at most `room` nodes deep as the decoder enters them
(`pathDepth`). A shared child is the same object at both edges. The room binds only where the term
drawn without it would be deeper: a constructor drawn without room for a child is a leaf, and a spine
is cut to the room its inner term leaves. So from one seed, every term that fits is drawn as before. -/
private def term (binders room : Nat) : Nat → Gen Expr
  | 0 => leaf binders
  | fuel + 1 => do
    match ← below 10 with
    | 7 => do
      let inner ← term binders room fuel
      let length := min (← below 300) (room - pathDepth inner)
      return (List.range length).foldl (init := inner) fun t _ => .app (.const `f []) t
    | choice =>
      if choice ≥ 8 || room ≤ 1 then leaf binders else
      let room := room - 1
      match choice with
      | 0 => do let x ← term binders room fuel; return .app x x
      | 1 => return .app (← term binders room fuel) (← term binders room fuel)
      | 2 => return .forallE (← binderName) (← term binders room fuel) (← term (binders + 1) room fuel) (← binderInfo)
      | 3 => return .lam (← binderName) (← term binders room fuel) (← term (binders + 1) room fuel) (← binderInfo)
      | 4 => return .letE (← binderName) (← term binders room fuel) (← term binders room fuel) (← term (binders + 1) room fuel) ((← below 2) == 0)
      | 5 => return .proj (← pick #[`Prod, `PProd]) (← below 3) (← term binders room fuel)
      | _ => return .mdata {} (← term binders room fuel)
where
  leaf (binders : Nat) : Gen Expr := do
    match ← below (if binders == 0 then 4 else 5) with
    | 0 => return .sort (← level 3)
    | 1 => return .const (← pick #[`Nat, `List.map, `C]) [← level 2, ← level 1]
    | 2 => return .lit (.natVal (← below 1000))
    | 3 => return .lit (.strVal (← pick #["", "a", "∀"]))
    | _ => return .bvar (← below binders)

private def sample (gen : StdGen) : (Nat × Expr) × StdGen :=
  Id.run <| (do
    let fuel := 3 + (← below 12)
    return (fuel, ← term 0 ArtaEngine.InputLimits.termDepth fuel) : Gen (Nat × Expr)).run gen

/-- `pathDepth` counts as the decoder enters: a closed term at the cap, nested through every
constructor in turn, decodes, and one a node deeper exhausts the decoder within an allowance that
covers all its nodes. -/
private def capAgrees : Except String Unit := do
  let cap := ArtaEngine.InputLimits.termDepth
  let leaf : Expr := .sort .zero
  let wrap (t : Expr) (i : Nat) : Expr := match i % 6 with
    | 0 => .app (.const `f []) t
    | 1 => .lam `x leaf t .default
    | 2 => .forallE `x leaf t .implicit
    | 3 => .letE `x leaf leaf t false
    | 4 => .proj `Prod 0 t
    | _ => .mdata {} t
  let nested (n : Nat) : Expr := (List.range n).foldl wrap (.const `C [])
  unless pathDepth (nested (cap - 1)) == cap && pathDepth (nested cap) == cap + 1 do
    throw "pathDepth miscounts a nested term"
  discard <| spent (ClosedExpr.fromWire (nested (cap - 1))) (4 * cap)
  if (ClosedExpr.fromWire (nested cap)).run.run (4 * cap) |>.isSome then
    throw s!"a term {cap + 1} nodes deep decoded within the depth cap"

/-- `e`'s depth, if it is within the decoder's cap, so that no generated case tests exhaustion. -/
private def withinCap (what : String) (e : Expr) : Except String Nat := do
  let deep := pathDepth e
  unless deep ≤ ArtaEngine.InputLimits.termDepth do
    throw s!"{what} is {deep} nodes deep, over the decoder's cap of {ArtaEngine.InputLimits.termDepth}"
  return deep

/-- The generator's depth cap on more terms than `generated` decodes: the first `cases` terms of `seed`,
each checked without decoding. Returns the deepest. -/
private def sweep (seed cases : Nat) : Except String Nat := do
  let mut gen := mkStdGen seed
  let mut deepest := 0
  for i in [:cases] do
    let ((fuel, e), next) := sample gen
    gen := next
    deepest := max deepest (← withinCap s!"generated term {i} of seed {seed} (fuel {fuel})" e)
  return deepest

/-- On seeded terms, the one decoder agrees with the reference and charges its nodes, and a load of
the same root through `extendSignatures` decodes the same term. Returns the nodes, with the cases
whose load charged other than their nodes. -/
private def generated (seed cases : Nat) : Except String (Nat × Array String) := do
  let mut gen := mkStdGen seed
  let mut nodes := 0
  let mut misses := #[]
  for i in [:cases] do
    let ((fuel, e), next) := sample gen
    gen := next
    discard <| withinCap s!"generated term {i} (fuel {fuel})" e
    let (expected, count) ← agrees s!"generated term {i} (fuel {fuel})" e
    let record : SignatureSource := ⟨`T, [`u, `v], e, .other, none⟩
    let (sigs, charge) ← spent (extendSignatures (m := Search) {} #[record] fun _ => pure []) (count + 1)
    let some sig := sigs[`T]? | throw s!"generated term {i}: extendSignatures lost it"
    unless sig.type.identical expected do throw s!"generated term {i}: extendSignatures decoded a different term"
    unless charge == count do misses := misses.push s!"generated term {i}: the load charged {charge} steps for {count} nodes"
    nodes := nodes + count
  return (nodes, misses)

/-- Term agreement must hold for every export before any charge is judged, so a run on a decoder
that does not charge still shows that the reference reads as the load does. -/
def main (paths : List String) : IO Unit := do
  if paths.isEmpty then throw (IO.userError "usage: lean --run ExportRoots.lean EXPORT...")
  let mut misses := #[]
  for path in paths do
    let bytes ← IO.FS.readBinFile path
    let env ← IO.FS.withFile path .read fun h => LeanExport.parseStream (.ofHandle h)
    let (r, charge) ← IO.ofExcept (agreeWithReference path bytes env)
    IO.println s!"{path}: {r.count} roots of {r.nodes} nodes decode as the reference decodes them, one step per node"
    unless charge == r.recordNodes do
      misses := misses.push s!"{path}: the load charged {charge} steps for {r.recordNodes} nodes"
    let sigs ← IO.ofExcept ((readSignatures bytes).mapError toString)
    let count ← IO.ofExcept (typesRoundTrip path sigs)
    IO.println s!"{path}: each of {count} signature types decodes from its erasure to the identical term"
  -- Seed 424's first 1300 terms include its first three that the generator drew deeper than the cap
  -- before it was given one (cases 886, 1109 and 1286).
  let swept := 1300
  IO.ofExcept capAgrees
  let deepest ← IO.ofExcept (sweep 424 swept)
  IO.println s!"The first {swept} generated terms are at most {deepest} nodes deep, within the decoder's cap."
  let cases := 400
  let (nodes, generatedMisses) ← IO.ofExcept (generated 424 cases)
  IO.println s!"{cases} generated closed terms of {nodes} nodes decode as the reference decodes them, one step per node"
  misses := misses ++ generatedMisses
  unless misses.isEmpty do
    throw (IO.userError s!"{misses.size} loads charged other than their nodes:\n{"\n".intercalate misses.toList}")
  IO.println s!"Each load through extendSignatures charged exactly its nodes."

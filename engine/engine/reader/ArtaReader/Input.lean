module
public import ArtaReader.Export

/-!
# Reader Request Wire Decoder

Decodes JSON formula requests sent to `arta-reader`: expression node DAGs (`DecodedNodes`), local
captured contexts, lexical `Scope` tables, optional expected types, and raw book-row payloads.

**Design choices:**
- **Two-phase decoding separates engine faults from author refusals.** Phase 1 (`decodeNodes`,
  `decodeRequest`) checks the wire format of every node, active instance, and local entry first,
  throwing `Search` (machine) errors on malformed protocol data while merely recording any
  unresolved term or universe metavariable inside `DecodedNodes.unresolved`. Phase 2
  (`RequestWire.judge`) runs only after phase 1 passes, reporting author defects (first unresolved
  metavariable in node order, then anonymous visible locals) as `Refusal`.
- **Fuel-bounded DAG decoding.** `levelAt` bounds universe nesting by `fuel` (throwing on deeper
  inputs), and `decodeNodesUnder` charges `Search.step` once per JSON node so oversized graphs
  exhaust the request's allowance while malformed nodes throw machine-input errors.
-/

public section

namespace ArtaReader
open Lean

/-- Decodes a JSON array of string and natural components into a `Lean.Name`. -/
def nameFrom (j : Json) : Read Name := do
  (← j.getArr?).foldlM (init := Name.anonymous) fun n k =>
    if let .str s := k then pure (.str n s) else return .num n (← k.getNat?)

/-- Malformed protocol data reports a machine error in Search. An input
containing an authored defect, such as an unresolved variable, carries a refusal. -/
abbrev InputRead := ExceptT ArtaEngine.Core.Refusal Search

/-- Template universes are known by their declaration. Without one, only the wire format
of a universe reference is decoded, and the nodes are not admitted. -/
private def levelAt (universes : Option (List Name)) : Nat → Json → Read Level
  | 0, _ => throw "universe nesting exceeds the input"
  | fuel+1, j => do
    match ← j.getArr? with
    | #[.str "zero"] => return .zero
    | #[.str "succ", u] => return .succ (← levelAt universes fuel u)
    | #[.str "max", u, v] => return .max (← levelAt universes fuel u) (← levelAt universes fuel v)
    | #[.str "imax", u, v] => return .imax (← levelAt universes fuel u) (← levelAt universes fuel v)
    | #[.str "param", n] => return .param (← nameFrom n)
    | #[.str "universe", i] =>
      let i ← i.getNat?
      let some declared := universes | return .zero
      let some n := declared[i]? | throw "undeclared template universe"
      return .param n
    | #[.str "levelMVar", n] => return .mvar ⟨← nameFrom n⟩
    | _ => throw "unknown context universe"

private def inputNode (sigs : Signatures) (universes : Option (List Name)) (fuel : Nat) (xs : Array Expr) (j : Json) :
    Read Expr := do
  let child := lookupIndex xs
  match ← j.getArr? with
  | #[.str "const", n, us] => do
    let name ← nameFrom n
    let levels ← (← us.getArr?).toList.mapM (levelAt universes fuel)
    let _ ← signatureAt sigs name levels
    return .const name levels
  | #[.str "sort", u] => return .sort (← levelAt universes fuel u)
  | #[.str "local", i] => return .fvar ⟨.num .anonymous (← i.getNat?)⟩
  | #[.str "bvar", i] => return .bvar (← i.getNat?)
  | #[.str "app", f, a] => return .app (← child f) (← child a)
  | #[.str "forall", n, bi, t, b] => return .forallE (← nameFrom n) (← child t) (← child b) (← decBinder (← bi.getStr?))
  | #[.str "lam", n, bi, t, b] => return .lam (← nameFrom n) (← child t) (← child b) (← decBinder (← bi.getStr?))
  | #[.str "mvar", n] => return .mvar ⟨← nameFrom n⟩
  | #[.str "nat", n] => return .lit (.natVal (← n.getNat?))
  | #[.str "string", s] => return .lit (.strVal (← s.getStr?))
  | #[.str "proj", n, i, b] => do
    let name ← nameFrom n
    unless sigs.contains name do throw s!"projection type absent from inert export: {name}"
    return .proj name (← i.getNat?) (← child b)
  | #[.str "let", n, t, v, b, d] => return .letE (← nameFrom n) (← child t) (← child v) (← child b) (← d.getBool?)
  | _ => throw "unknown context expression"

/-- The authored defect a node carries itself. Its children are earlier nodes. -/
private def unresolvedAt : Expr → Option ArtaEngine.Core.Refusal
  | .mvar _ => some ⟨"unresolved term metavariable in input"⟩
  | .const _ us => if us.any Level.hasMVar then some ⟨"unresolved universe metavariable in input"⟩ else none
  | .sort u => if u.hasMVar then some ⟨"unresolved universe metavariable in input"⟩ else none
  | _ => none

/-- Nodes whose wire format has been decoded. An unresolved metavariable is the author's defect.
It is reported when the nodes are admitted, after the wire format of the whole request has been
decoded, so that a malformed node gets no verdict wherever it is. -/
structure DecodedNodes where
  private mk ::
  private exprs : Array Expr
  private unresolved : Option ArtaEngine.Core.Refusal

def DecodedNodes.size (d : DecodedNodes) : Nat := d.exprs.size

def DecodedNodes.index (d : DecodedNodes) (j : Json) : Read (Fin d.size) := readIndexBelow d.size j

/-- An active instance is named by a node, which must be a local. -/
def DecodedNodes.local? (d : DecodedNodes) (i : Fin d.size) : Option Nat :=
  match d.exprs[i.val]'i.isLt with
  | .fvar ⟨.num .anonymous k⟩ => some k
  | _ => none

/-- The nodes, once no node carries an authored defect. The first such node, in wire order, is refused. -/
def DecodedNodes.judge (d : DecodedNodes) : InputRead (Fin d.size → Expr) := do
  if let some why := d.unresolved then throw why
  return fun i => d.exprs[i.val]'i.isLt

private def decodeNodesUnder (sigs : Signatures) (nodes : Array Json) (fuel : Nat) (universes : Option (List Name)) :
    Search DecodedNodes := do
  let (exprs, unresolved) ← nodes.foldlM (init := (#[], none)) fun (prior, found) node => Search.within s!"nodes[{prior.size}]" do
    Search.step
    let e ← liftM (m := Read) (inputNode sigs universes fuel prior node)
    return (prior.push e, found <|> unresolvedAt e)
  return ⟨exprs, unresolved⟩

def decodeNodes (sigs : Signatures) (nodes : Array Json) (fuel : Nat) (universes : List Name) : Search DecodedNodes :=
  decodeNodesUnder sigs nodes fuel (some universes)

/-- The wire format of nodes that are not admitted, because their target is unavailable. A declared
target's universes are its declaration's; an undeclared target's are unknown (`none`). The size is
the table's, so roots can be checked against it. -/
def checkNodes (sigs : Signatures) (nodes : Array Json) (fuel : Nat) (universes : Option (List Name)) : Search Nat :=
  DecodedNodes.size <$> decodeNodesUnder sigs nodes fuel universes

def readNodes (sigs : Signatures) (nodes : Array Json) (fuel : Nat) (universes : List Name := []) : Search (Array Expr) := do
  let d ← decodeNodes sigs nodes fuel universes
  let term ← liftM (m := Read) ((← d.judge.run).mapError (·.message))
  return (Array.finRange d.size).map term

/-- A scope names its names by exactly one of a module, whose declarations it reads, and captured
bindings. -/
private def scopeBindings (j : Json) : Read NameBindings := do
  let raw ← match (field j "bindings").toOption, (field j "module").toOption with
    | some raw, none => pure raw
    | none, some module => return .declarations (← nameFrom module)
    | _, _ => throw "scope needs exactly one of bindings and module"
  let mut bindings : Std.HashMap Name (List Name) := {}
  for group in ← raw.getArr? do
    let #[parent, entries] ← group.getArr? | throw "invalid scope binding group"
    let ns ← nameFrom parent
    for entry in ← entries.getArr? do
      let (key, targets) ← match entry with
        | .str spelling =>
          let n := ns.str spelling
          pure (n, [n])
        | .arr #[.str spelling, names] => do
          let targets ← (← names.getArr?).toList.mapM nameFrom
          if targets.isEmpty || targets.any Name.isAnonymous || (Std.HashSet.ofList targets).size != targets.length then
            throw "invalid scope binding targets"
          pure (ns.str spelling, targets)
        | _ => throw "invalid scope binding"
      if bindings.contains key then throw s!"duplicate scope binding: {key}"
      bindings := bindings.insert key targets
  return .captured bindings

private def scopeFrom (j : Json) : Read Scope := do
  -- scopeBindings checks the exclusive choice separately so it can name both alternatives.
  let keys := (← j.getObj?).toList.map Prod.fst
  unless keys.filter (fun k => k != "module" && k != "bindings") ==
      ["moduleConstants", "namespace", "opens", "scoped"] do
    throw "unexpected reader input fields"
  let opens ← (← (← field j "opens").getArr?).toList.mapM fun op => do
    match ← op.getArr? with
    | #[.str "open", ns, ex] => return OpenName.simple (← nameFrom ns) (← (← ex.getArr?).toList.mapM nameFrom)
    | #[.str "explicit", n, decl] => return OpenName.alias (← nameFrom n) (← nameFrom decl)
    | _ => throw "unknown open declaration"
  let names := fun k => do (← (← field j k).getArr?).toList.mapM nameFrom
  return {
    namespaceName := ← nameFrom (← field j "namespace")
    opens
    activeScopes := ← names "scoped"
    chapterNames := .ofList (← names "moduleConstants")
    bindings := ← scopeBindings j
  }

/-- Validated formula request ready for parsing and elaboration: source text, scoped binders and
`Context`, and optional expected type. -/
structure Request where
  text : String
  binders : Binders
  context : Context binders
  expected : Option (Term binders)

/-- A request after phase 1: its wire format, telescope and expected expression checked, its book rows
not yet decoded. Nothing in it has been judged. -/
structure RequestWire where
  private mk ::
  private nodes : DecodedNodes
  private locals : List CapturedLocal
  /-- The typed telescope and expected expression, when neither holds an unresolved metavariable. -/
  private typed : Option ((context : InitialContext) × Option (Term context.binders))
  scope : Scope
  text : String
  bookRows : Array Json

/-- Phase 1 reads the nodes as they are: an expression holding an unresolved metavariable only ever
reaches `Term.checkWire`, never `Term.fromWire`. -/
private def DecodedNodes.raw (d : DecodedNodes) (i : Fin d.size) : Expr := d.exprs[i.val]'i.isLt

/-- Phase 1 of a request: every check of the engine's own input, each a machine error. Only the
projected inputs of an E-A observation enter this decoder. -/
def decodeRequest (sigs : Signatures) (j : Json) (fuel : Nat) : Search RequestWire := do
  let keys := (← j.getObj?).toList.map Prod.fst
  unless keys == ["bookRows","expected","generalize","instances","nodes","quotation","scope","source","start","telescope","version"] do
    throw "unexpected reader input fields"
  unless (← (← field j "version").getNat?) == 1 do throw "unsupported context format"
  let nodes ← decodeNodes sigs (← (← field j "nodes").getArr?) fuel []
  let term : Json → Read Expr := fun x => do return nodes.raw (← nodes.index x)
  let optTerm := fun x => if x == Json.null then pure none else some <$> term x
  let telescope ← (← field j "telescope").getArr?
  let mut active : Std.HashMap Nat Name := {}
  for (inst, k) in (← (← field j "instances").getArr?).toList.zipIdx do
    let (i, cls) ← Search.within s!"instances[{k}]" do
      let some i := nodes.local? (← nodes.index (← field inst "term")) | throw "active instance is not a local"
      unless i < telescope.size do throw "active instance outside telescope"
      if active.contains i then throw "duplicate active instance"
      return (i, ← nameFrom (← field inst "class"))
    active := active.insert i cls
  let locals ← telescope.toList.zipIdx.mapM fun (d, i) => Search.within s!"telescope[{i}]" do
    let kind ← (← field d "kind").getStr?
    unless ["default","implementationDetail","auxDecl"].contains kind do throw "unknown local declaration kind"
    let name ← nameFrom (← field d "name")
    let type ← term (← field d "type")
    let value ← optTerm (← field d "value")
    let value ← match value, ← field d "nondep" with
      | none, .null => pure none
      | some v, .bool nd => pure (some (v, nd))
      | _, _ => throw "inconsistent let entry"
    let info ← decBinder (← (← field d "binder").getStr?)
    return (⟨name, type, value, info, kind == "default", active[i]?⟩ : CapturedLocal)
  let scope ← scopeFrom (← field j "scope")
  let pos ← (← field j "start").getNat?
  let heading ← (← field j "generalize").getBool?
  let quotation ← (← field j "quotation").getBool?
  if heading && quotation then throw "inconsistent formula site"
  let site := if quotation then FormulaSite.quotation else if heading then .heading else .ordinary
  let expected ← optTerm (← field j "expected")
  let rows ← (← field j "bookRows").getArr?
  let text ← (← field j "source").getStr?
  let scope := {scope with site}
  let telescope ← Context.checkSnapshot sigs scope (.num (`_artaFresh) pos) locals
  let typed ← match telescope, expected with
    | some context, none => pure (some ⟨context, none⟩)
    | some context, some e =>
      Search.within "expected" do
        if e.hasMVar then do Term.checkWire locals.length e; pure none
        else pure (some ⟨context, some (← Term.fromWire context.binders e)⟩)
    | none, some e => Search.within "expected" do Term.checkWire locals.length e; pure none
    | none, none => pure none
  return ⟨nodes, locals, typed, scope, text, rows⟩

/-- Phase 2 of a request: the author's defects, in their old order. The first unresolved
metavariable in node order comes first, then an anonymous visible local. -/
def RequestWire.judge (w : RequestWire) : InputRead Request := do
  discard w.nodes.judge
  discard <| liftExcept (m := InputRead) (Context.judgeSnapshot w.locals (w.typed.map (·.1)))
  match w.typed with
  | some ⟨⟨Γ, c, _⟩, expected⟩ => return ⟨w.text, Γ, c, expected⟩
  | none => throw ⟨"unresolved term metavariable in input"⟩

def request (sigs : Signatures) (j : Json) (fuel : Nat) : Search Request := do
  let wire ← decodeRequest sigs j fuel
  liftM (m := Read) ((← wire.judge.run).mapError (·.message))

end ArtaReader

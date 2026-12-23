import ArtaReader.Validate

/-! The two checkers export checked expressions through the same host-term encoding.
The adapter consumes this private side channel only after the native process exits. -/
namespace Arta.Reading
open Lean Meta Elab Term

structure Span where
  start : Nat
  stop : Nat
  deriving Inhabited, BEq

instance : ToJson Span where
  toJson s := json% {"start": $(s.start), "end": $(s.stop)}

structure Source where
  levels : List Name
  offset : Nat → Nat
  globals : Expr → TermElabM NameSet
  nativeUses : IO.Ref (Array Json)
  outside : Std.HashSet FVarId

/-- Keep the credits of the written inputs while building an enclosing block. Only
the wire value leaves the reader. -/
structure Annotated where
  wire : Json
  written : NameSet

instance : ToJson Annotated := ⟨Annotated.wire⟩

def Source.span (src : Source) (s : Syntax) : TermElabM Span := do
  let (some a, some b) := (s.getPos?, s.getTailPos?)
    | throwError "missing parser positions for {s.getKind}"
  return ⟨src.offset a.byteIdx, src.offset b.byteIdx⟩

/-- Half-open intervals of ownership come solely from the parsed list. In particular, a
missing first observation cannot move a child boundary to the second sentence. -/
def tile (src : Source) (items : Array Syntax) (within_ : Option Span) :
    TermElabM (Array Span) := do
  let spans ← items.mapM src.span
  let some region := within_ | return spans
  if spans.isEmpty then throwError "empty authored body"
  return spans.mapIdx fun i s =>
    ⟨if i == 0 then region.start else s.start, (spans[i+1]?.map (·.start)).getD region.stop⟩

/-- The final arm includes any trailing whitespace of the enclosing body. -/
def armSpans (src : Source) (arms : Array Syntax) (stop : Nat) : TermElabM (Array Span) := do
  let some first := arms[0]? | throwError "empty case list"
  tile src arms (some ⟨(← src.span first).start, stop⟩)

def identityOf (x : FVarId) : String := x.name.toString

def localTarget (x : FVarId) : Json := json% {"local": $(identityOf x)}
def globalTarget (x : Name) : Json := json% {"global": $(x.toString)}

private def level (params : List Name) : Level → MetaM Json
  | .zero => pure (toJson "zero")
  | .succ l => do return json% {"succ": $(← level params l)}
  | .max a b => do return json% {"max": [$(← level params a), $(← level params b)]}
  | .imax a b => do return json% {"imax": [$(← level params a), $(← level params b)]}
  | .param n => do
    let some i := params.idxOf? n | throwError "undeclared universe {n}"
    return json% {"param": $i}
  | .mvar _ => throwError "unresolved universe in reading"

/-- Open binders while inspecting argument positions, and close them with de Bruijn indices.
The telescope of a dependent application can reveal more binders after substitution. -/
partial def Source.term (src : Source) (e : Expr) (bound : List FVarId := [])
    (visible : Option (IO.Ref NameSet) := none) : MetaM Json := do
  let encode := fun e => src.term e bound visible
  match e with
  | .mdata _ value => encode value
  | .bvar _ | .mvar _ => throwError "unresolved variable in reading"
  | .fvar x =>
    if let some i := bound.idxOf? x then return json% {"bound": $i}
    return localTarget x
  | .sort l => return json% {"sort": $(← level src.levels l)}
  | .const n us =>
    if let some ref := visible then ref.modify (·.insert n)
    return json% {"const": $(n.toString), "levels": $(← us.mapM (level src.levels))}
  | .lit (.natVal n) => return json% {"nat": $(toString n)}
  | .lit (.strVal s) => return json% {"str": $s}
  | .lam n t b bi | .forallE n t b bi =>
    let body ← withLocalDecl n bi t fun x => src.term (b.instantiate1 x) (x.fvarId! :: bound) visible
    return Json.mkObj [(if e.isLambda then "lam" else "pi", .arr #[← encode t, body])]
  | .letE n t v b _ =>
    let body ← withLetDecl n t v fun x => src.term (b.instantiate1 x) (x.fvarId! :: bound) visible
    return json% {"let": [$(← encode t), $(← encode v), $body]}
  | .proj n i v =>
    let ty ← whnf (← inferType v)
    let some info := getStructureInfo? (← getEnv) n | throwError "unknown projection of {n}"
    let some fn := info.getProjFn? i | throwError "unknown field {i} of {n}"
    unless ty.isAppOf n do throwError "unexpected projection type {ty}"
    encode (mkApp (mkAppN (mkConst fn ty.getAppFn.constLevels!) ty.getAppArgs) v)
  | .app .. =>
    let mut head := e.getAppFn.consumeMData
    let mut args := e.getAppArgs
    while head.isApp do
      args := head.getAppArgs ++ args
      head := head.getAppFn.consumeMData
    let mut spine := #[← encode head]
    let mut ty ← inferType head
    for arg in args do
      let .forallE _ _ body bi ← whnf ty | throwError "missing argument binder for {head}"
      let value ← if bi.isInstImplicit then src.term arg bound else encode arg
      spine := spine.push <| match bi with
        | .default => value
        | .instImplicit => json% {"inst": $value}
        | .implicit | .strictImplicit => json% {"imp": $value}
      ty := body.instantiate1 arg
    return json% {"app": $spine}

def Source.binder (src : Source) (d : LocalDecl) (equationFor : Option FVarId := none)
    (hidden := false) (reachable := true) (name? : Option String := none) : MetaM Json := do
  let value := d.value? (allowNondep := true)
  let prop ← isProp d.type
  let kind := if value.isSome then "definition" else if prop then "fact" else "variable"
  let visibility := match d.binderInfo with
    | .default => "explicit"
    | .instImplicit => "instance"
    | .implicit | .strictImplicit => "implicit"
  let n := d.userName
  let name := match name? with
    | some label => if hidden then none else some label
    | none =>
      if hidden || n.hasMacroScopes || n.isAnonymous || n == `this ||
          n.isInternal || n.isInaccessibleUserName || n.components.any Name.isInaccessibleUserName ||
          n.getRoot == `artaParsed then none else some n.toString
  let lctx ← getLCtx
  let reachable := reachable && (name?.isSome || name.isNone || !lctx.contains d.fvarId ||
    (lctx.findFromUserName? n).all (·.fvarId == d.fvarId))
  return json% {"id": $(identityOf d.fvarId), "name": $name, "kind": $kind,
    "type": $(← src.term d.type), "value": $(← value.mapM (fun v => src.term v)),
    "equationFor": $(equationFor.map identityOf), "visibility": $visibility, "reachableByName": $reachable}

def Source.reading (src : Source) (span : Span) (value : Expr) (expected : Option Expr)
    (raw := false) (witness : Option FVarId := none) (binders : Array Json := #[]) : TermElabM Annotated := do
  let visible ← IO.mkRef ({} : NameSet)
  let term ← src.term value [] (some visible)
  let credited ← src.globals value
  let wire := json% {"span": $span, "mode": $(if raw then "raw" else "stated"),
    "expected": $(← expected.mapM (fun e => src.term e)), "term": $term,
    "scope": {"witness": $(witness.map identityOf), "binders": $binders}}
  return ⟨wire, credited ∩ (← visible.get)⟩

def derived (sectionName : String) (row : Nat) : Json :=
  json% {"section": $sectionName, "row": $row}

structure Node where
  span : Span
  headSpan : Span
  form : Json
  expansionIndex : Nat
  rule : Option String
  goalIn : Json
  readings : Array Annotated := #[]
  introduces : Array Json := #[]
  witness : Option Json := none
  references : Array Json := #[]
  obligation : Option Annotated := none
  children : Array Annotated := #[]
  deriving ToJson

def reference (span : Span) (kind : String) (target : Json) : Json :=
  json% {"span": $span, "kind": $kind, "target": $target}

structure Credits where
  facts : Array FVarId := #[]
  definitions : Array FVarId := #[]
  results : Array Name := #[]

def Credits.targets (c : Credits) : Array Json :=
  (c.facts ++ c.definitions).map localTarget ++ c.results.map globalTarget

def Node.inputs (node : Node) : NameSet :=
  (node.readings ++ node.children).foldl (fun names a => names.union a.written) {}

/-- A local use is native. A global use also needs an authored credit. Supplied terms,
search results and inserted instance arguments alone cannot supply that credit. -/
def Source.obligation (src : Source) (node : Node) (span : Span) (formula : Expr) (justification : Json)
    (hence : Bool) (reason required native : Credits) (authored : Array Name := #[]) :
    MetaM Annotated := do
  src.nativeUses.modify fun rows => rows.push <| json% {
    "span": $span, "expansionIndex": $(node.expansionIndex), "uses": $(native.targets)}
  let written := authored.foldl (·.insert ·) node.inputs
  let uses := {native with results := native.results.filter written.contains}
  let wire := json% {"span": $span, "formula": $(← src.term formula), "justification": $justification,
    "reason": {"hence": $hence, "facts": $(reason.facts.map identityOf),
      "definitions": $(reason.definitions.map identityOf), "results": $(reason.results.map Name.toString)},
    "required": $(required.targets), "uses": $(uses.targets)}
  return ⟨wire, written⟩

def child (kind : String) (name : Option String) (span : Span) (introduced : Array Json)
    (body : Array Node) : Annotated :=
  let written := body.foldl (init := ({} : NameSet)) fun names node =>
    names.union ((node.obligation.map (·.written)).getD node.inputs)
  let wire := json% {"kind": $kind, "name": $name, "bodySpan": $span, "introduces": $introduced, "body": $body}
  ⟨wire, written⟩

/-- The header check identifies the written parameters with the trailing declarations of
the initial telescope. A shared domain such as the V of 'Let u, v ∈ V' occurs once. -/
def Source.statement (src : Source) (command body : Syntax) (params : Array LocalDecl)
    (goal : Expr) : TermElabM Json := do
  let span := Span.mk (← src.span command).start (← src.span body).stop
  let parts ← StatementCheck.partsOf body
  -- Only type membership contributes one parameter with the written domain as
  -- its type. A set membership also introduces a fact, and ⊆ inserts Set.
  let written ← parts.mapM fun part => do
    match part with
    | .variable x t => return (some x.getId, t, false)
    | .hypothesis p name? => return (name?, some p, true)
    | .predicate x pred =>
      let some site := membershipIn? pred | throwErrorAt pred "unobserved heading predicate"
      unless (← StatementCheck.rangeType? pred).isSome do
        throwErrorAt pred "unobserved heading predicate"
      return (some x.getId, some site.raw, false)
    | .noted _ => throwError "no observation of a noted preamble"
  unless written.size ≤ params.size do throwError "heading parameters differ from the checked telescope"
  let mut readings := #[]
  let mut previous := none
  for (name?, site?, prop) in written, d in params.extract (params.size - written.size) params.size do
    if name?.any (·.eraseMacroScopes != d.userName.eraseMacroScopes) || prop != (← isProp d.type) then
      throwErrorAt body "heading parameter differs from checked binder {d.userName}"
    let some site := site? | continue
    let region ← src.span site
    if previous != some region then
      readings := readings.push (← src.reading region d.type (if prop then some (mkSort .zero) else none))
      previous := some region
  let conclusion ← src.span (Preamble.conclusionBody body[1])
  readings := readings.push (← src.reading conclusion goal (some (mkSort .zero)))
  let binders ← params.mapM fun d => src.binder d
  return json% {"span": $span, "readings": $readings, "binders": $binders, "conclusion": $(← src.term goal)}

/-- Capture in the live scope. The caller publishes only after the enclosing check has
finished, since a later frontend error invalidates the whole author file. -/
def prepare (dir : System.FilePath) (target : Name) (build : IO.Ref (Array Json) → TermElabM (Json × Array Node)) :
    TermElabM (IO Unit) := do
  try
    let native ← IO.mkRef #[]
    let (statement, proof) ← withoutModifyingState <| withCurrHeartbeats (build native)
    let record := json% {"theorem": $(target.toString), "statement": $statement, "proof": $proof}
    let credits := toJson (← native.get)
    return do
      IO.FS.writeFile (dir / "native-uses.json") credits.compress
      IO.FS.writeFile (dir / "reading.json") record.compress
  catch e =>
    let message ← e.toMessageData.toString
    return IO.FS.writeFile (dir / "reading-error.txt") message

end Arta.Reading

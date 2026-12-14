module
public import ArtaEngine.Closer.Wire.Rows
public import ArtaEngine.Closer.Call
public import ArtaEngine.Core.Credit

/-! # Closer request preparation and reply checking

Prepare a `ScopedRequest` into a sealed wire payload (`PreparedRows`) against a `View`, and decode
and verify a worker or submitted reply against the exact real claim (`PreparedRows.withReply`).

**Keeping trusted context and credit off the wire.** `View.prepareRows` retains the real `claim`,
required fact/result credits, and `Frame.Request` header inside `PreparedRows`, sending only the
projected terms, dependency lists, elected dictionaries, and catalog ordinals to the worker. Roles
for each local binder are fixed in the real context and checked position-by-position in
`presentedLocals` so projection cannot reclassify a local.

**Restricted decoding for `evident`, post-hoc check for brackets.** For an `evident` reply,
`PreparedRows.withReply` validates the worker's `Choices` against `p.catalog`, computes the exact
restricted telescope and permitted interface symbols (`p.header.restriction`), and decodes the
witness directly in that narrowed scope. For a bracket call, the worker sees the full context, and
`PreparedRows.uncited` identifies the facts outside `Γ″` for the verifier to reject.

**Parts.** `PreparedRows` holds the prepared request and encoded payload; `View.prepareRows` builds
it; `PreparedRows.uncited`, `ReplyInput`, `PreparedRows.withReply`, and `PreparedRows.withTerms`
decode and check replies through `v.checkProof`.
-/
public section
namespace ArtaEngine.Closer
open ArtaEngine.Core
open Lean (Name)

/-- Prepared closer request pairing the sealed wire payload (`encoded`) with the trusted real claim,
projected `ForwardClaim`, dependency header, and required credits. -/
structure PreparedRows (I : Frozen) (ps : Array Name) (s : Scope) (view : View I) where
  private mk ::
  claim : Tm I ps.size []
  private target : ForwardClaim view.V ps.size
  mentioned : Lean.NameSet
  private header : Frame.Request
  private requiredFacts : Array Nat
  private requiredResults : Array (Global I)
  encoded : Codec.Encoded

/-- Projected and forward-rewritten claim type in `v.V` sent to the closer worker. -/
def PreparedRows.projected {I : Frozen} {ps : Array Name} {s : Scope} {v : View I}
    (p : PreparedRows I ps s v) : Tm v.V ps.size [] := p.target.type

/-- Convert de Bruijn indices (newest-first) in `r.locals` into oldest-first telescope positions. -/
private def positions (r : References) (size : Nat) : Work References := do
  Work.spend r.locals.size
  return {r with locals := r.locals.reverse.map (fun offset => size - 1 - offset)}

/-- Read dependencies in the presented signature. Roles came from the real context's formation
and stay at their original introduction positions. The view never reclassifies a local. -/
private def presentedLocals {V : Frozen} {u : Nat} (roles : Array Dependency) :
    (remaining : Nat) → {s : Scope} → Tm V u s → Array Frame.Local → Work (Array Frame.Local × References)
  | 0, _, g, ls => do return (ls, ← positions (← g.references) ls.size)
  | n+1, _, e, ls => do
    let some entry := roles[ls.size]? | refuse "missing closer context entry"
    match ← e.view, entry.role with
    | .bind .pi _ _ d b, role => do
      let r := match role with | .fact => some Frame.BinderRole.fact | .dataVar => some .dataVar | _ => none
      let some r := r | refuse "presented binder disagrees with its role"
      let deps ← positions (← d.references) ls.size
      presentedLocals roles n b (ls.push ⟨r, deps.locals, deps.globals⟩)
    | .letE _ _ _ t v b, .definition => do
      let d ← positions (← t.references) ls.size
      let x ← positions (← v.references) ls.size
      presentedLocals roles n b (ls.push ⟨.definition, d.locals ++ x.locals, d.globals ++ x.globals⟩)
    | _, _ => refuse "view changed the closer telescope"

/-- Strip the closed context before looking up the specialized names of the
written operands. The telescope can mention a different instance. -/
private def operandGlobals {V : Frozen} {u : Nat} :
    (locals : Nat) → {s : Scope} → Tm V u s → Work (Array Name)
  | 0, _, t => return (← t.references).globals
  | n+1, _, t => do
    match ← t.view with
    | .bind .lam _ _ _ body | .letE _ _ _ _ _ body => operandGlobals n body
    | _ => Work.engineFault "the presented operand is missing its context"

/-- A local already has its position in the checked telescope. The projected
claim supplies the same binder domains and lets to every such operand. -/
private def presentOperand {I : Frozen} {s : Scope} {u : Nat} (view : View I) (ctx : Ctx I u s)
    (claim : Tm view.V u []) (operand : Tm I u s) : Work (Tm view.V u []) := do
  if let .var pos ← operand.view then
    return ← ctx.abstractClaim claim fun _ => Tm.build (.var pos)
  view.forwardOperand s.length claim (← view.present (← ctx.close .value operand))

/-- Keep the checked context and the written credit on the trusted side. Only the
presented terms and the inspection catalog appear on the wire. -/
def View.prepareRows {I : Frozen} {s : Scope} (v : View I) (ps : Array Name)
    (q : ScopedRequest I ps.size s) : Work (PreparedRows I ps s v) := Work.ofEngine do
  let real ← q.ctx.close .type q.goal
  let target ← v.forwardClaim (← v.present real)
  let projected := target.type
  let roles ← q.ctx.dependencies
  let (locals, deps) ← presentedLocals roles roles.size projected #[]
  let (call, facts, results, mentioned) ← match q.call with
    | .brackets tag premises => do
      let ts ← premises.terms.mapM (presentOperand v q.ctx projected)
      let mut mentioned : Lean.NameSet := {}
      if premises.results.any v.multiple then
        for t in ts do
          for name in ← operandGlobals roles.size t do
            Work.spend
            mentioned := mentioned.insert name
      pure (Wire.Premises.brackets tag ts, premises.facts, premises.results, mentioned)
    | .evident h phi => do
      Work.spend phi.facts.size
      pure (.evident h.ordinal (phi.facts.map (·.ordinal)), #[], #[], {})
  let dictionaries ← q.dictionaries.mapM (presentOperand v q.ctx projected)
  let (header, encoded) ← Wire.request ps.toVector locals deps v.entries projected call dictionaries
  return ⟨real, target, mentioned, header, facts, results, encoded⟩

/-- Who supplied a closer candidate. -/
abbrev Provenance := CandidateSource

namespace Provenance
export CandidateSource (live submitted)

abbrev judge {α : Type} (source : Provenance) (act : Work α) : Work α :=
  CandidateSource.judge source act
end Provenance

/-- Eligible fact catalog `Φ` for an `evident` request, or `#[]` for a bracket request. -/
def PreparedRows.catalog {I : Frozen} {ps : Array Name} {s : Scope} {v : View I}
    (p : PreparedRows I ps s v) : Array Nat :=
  match p.header.call with
  | .evident _ phi => phi
  | .brackets .. => #[]

/-- True when `p` is an `evident` inspection request rather than a bracketed closer call. -/
def PreparedRows.isEvident {I : Frozen} {ps : Array Name} {s : Scope} {v : View I}
    (p : PreparedRows I ps s v) : Bool := p.header.call matches .evident ..

/-- The facts of Γ that a bracket call leaves out of Γ″, by position in introduction order. Γ″
keeps data, definitions, the bracketed facts and the goal's locals, closed over the types and
values of what it keeps, as the request's own dependency lists give them. The closer is sent the
whole context, so this bound is checked on its reply. The inspection call has none: its witness is
decoded in its restricted frame. -/
def PreparedRows.uncited {I : Frozen} {ps : Array Name} {s : Scope} {v : View I}
    (p : PreparedRows I ps s v) : Work (Array Nat) := do
  if p.isEvident then return #[]
  Work.spend (p.header.localWork p.requiredFacts + 1)
  match p.header.localPositions p.requiredFacts with
  | .error why => Work.engineFault why
  | .ok kept => return (Array.range kept.size).filter fun i => kept[i]?.join.isNone

/-- A worker or submitted frame carries an unparsed choice vector. A saved solution
takes its choices from the text's designated position and its roots from that solution. -/
inductive ReplyInput (phi : Array Nat) where
  | bytes (source : CandidateSource) (data : ByteArray)
  | snapshot (choices : Choices phi) (aux : Array Wire.Auxiliary) (leaf : Wire.TermBlock)

/-- Provenance of `ReplyInput` (`.submitted` for snapshots, or the carried `CandidateSource`). -/
def ReplyInput.source {phi : Array Nat} : ReplyInput phi → CandidateSource
  | .bytes s _ => s
  | .snapshot .. => .submitted

/-- Decode raw wire bytes (validating evident choices against `phi`) or pass a snapshot through. -/
private def ReplyInput.read {phi : Array Nat} (input : ReplyInput phi) (treeLimit : Nat) :
    Work (Wire.Reply (Choices phi)) := do
  match input with
  | .snapshot choices aux leaf => return .evident choices aux leaf
  | .bytes _ payload =>
    match ← Wire.reply payload treeLimit with
    | .noWitness reason => return .noWitness reason
    | .witness aux leaf => return .witness aux leaf
    | .evident raw aux leaf =>
      return .evident (← Work.parse ((raw.decode phi).mapError fun i => s!"choice {i} is outside Φ")) aux leaf

/-- Assemble a candidate from the decoded leaf at the request's scope and check it against the
original claim. The assembly's accompanying data is returned with the checked term. Only a
complete no-witness reply can refuse outside the candidate judgment. -/
def PreparedRows.withReply {I : Frozen} {ps : Array Name} {s : Scope} {v : View I} {α : Type}
    (p : PreparedRows I ps s v) (site : RecordSite) (slot : BinderId) (input : ReplyInput p.catalog) (treeLimit : Nat)
    (assemble : (scope : Scope) → Renaming scope s → CreditMode → Array (Global I) →
      Wire.DecodedWitness slot ps scope → Work (CandidateBody v.V ps.size × (WitnessTerm I ps.size [] → Tm v.V ps.size [] → Work α))) :
    Work (Tm I ps.size [] × α) := do
  let checked ← input.source.judge do
    let reply ← input.read treeLimit
    let candidate ← match p.header.call, reply with
      | _, .noWitness _ => pure none
      | .brackets .., .witness aux leaf => do
        let allowed ← Wire.witnessInterface v.V v.entries.contains aux leaf
        some <$> assemble s (fun i => pure i) (.brackets p.requiredFacts) p.requiredResults
          (← Wire.decodeWitness allowed ps slot s aux leaf v.V)
      | .evident h _, .evident choices aux leaf => do
        let facts := #[h] ++ choices.facts
        -- The choices are in range. The remaining dependencies came from the engine's request.
        Work.spend (p.header.restrictionWork facts + 1)
        let (pos, permitted) ← match p.header.restriction facts with
          | .ok kept => pure kept
          | .error why => Work.engineFault why
        let kept ← Rules.selectScope s pos.toList.reverse
        let allowed ← Wire.witnessInterface v.V permitted.contains aux leaf
        some <$> assemble kept.scope kept.embed (.evident h choices.facts) #[]
          (← Wire.decodeWitness allowed ps slot kept.scope aux leaf v.V)
      | _, _ => Work.engineFault "witness kind differs from the request"
    candidate.mapM fun (term, finish) => do
      let subject := site.resultName (if p.isEvident then .falseWitness else .parent)
      let (real, projected) ← v.checkProof subject p.claim p.target term
      return (real.term, ← finish real projected)
  let some result := checked | refuse "no witness"
  return result

/-- Pass the components of the decoded witness to a term-only assembler. -/
def PreparedRows.withTerms {I : Frozen} {ps : Array Name} {s : Scope} {v : View I} {α : Type}
    (p : PreparedRows I ps s v) (source : Provenance) (slot : BinderId) (bytes : ByteArray) (treeLimit : Nat)
    (assemble : (scope : Scope) → Renaming scope s → CreditMode → Array (Global I) → (J : Frozen) →
      Array (Wire.DecodedAux J ps) → Tm J ps.size scope → Work (Tm v.V ps.size [] × α)) :
    Work (Tm I ps.size [] × α) :=
  p.withReply .standalone slot (.bytes source bytes) treeLimit fun scope embed mode results w => do
    let (term, data) ← assemble scope embed mode results w.interface w.auxiliaries (← w.leaf)
    return (.assembled term, fun _ _ => pure data)

end ArtaEngine.Closer

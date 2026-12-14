module
public import ArtaEngine.Closer.Wire.Premises
public import ArtaEngine.Closer.View
import ArtaEngine.Core.Compare

/-! # Export-row reply decoding and auxiliary reachability

Encode closer requests (`request`), parse framed `ARTA-R2` export-row replies (`reply`), restrict
the allowed signature (`witnessInterface`), and decode auxiliaries and the leaf into a sealed
`DecodedWitness` (`decodeWitness`) with full reachability and universe-suffix checks.

**Strict auxiliary discipline (`decodeWitness` / `checkInstances`).** Every auxiliary theorem in a
reply is decoded at `owner ++ a.levels`, may reference only strictly earlier ordinals (`< i`,
enforced by `witnessCalls`), and must be reachable from `leaf` via `reachedCalls`. In addition,
`Level.ownerParameter?` semantically detects when a suffix universe argument equals a fixed owner
parameter regardless of spelling (`max v v`, `imax 1 v`, etc.), refusing any auxiliary that keeps a
constant owner universe parameter in its extra suffix across all call sites.

**Parts.** `request`, `TermBlock`, `Auxiliary`, `Reply`, and `reply` handle wire framing and arena
parsing; `witnessInterface` filters book constants; `DecodedAux`, `reachedCalls`, `Level.value`,
and `checkInstances` check auxiliary DAGs and universe suffixes; `DecodedWitness`, `decodeWitness`,
and `withWitness` expose the verified packet.
-/
public section
namespace ArtaEngine.Closer.Wire
open ArtaEngine.Core
open Lean (Name)

/-! ## Request encoding and reply block decoding -/

/-- Serialize the projected request on its slot's work allowance. -/
def request {V : Frozen} {u : Nat} (ps : Vector Name u) (locals : Array Frame.Local)
    (goal : References) (units : Codec.ViewEntries V)
    (claim : Tm V u []) (call : Premises V u) (dictionaries : Array (Tm V u []) := #[]) :
    Work (Frame.Request × Codec.Encoded) :=
  Codec.encodeRequest ps locals goal units claim call dictionaries

/-- A complete term block. Reading its rows is a transport operation; decoding the root
at the slot's universes, interface and scope is a separate candidate check. -/
abbrev TermBlock := WitnessBlock

/-- Decode the root term of `b` in interface `I`, universe parameters `ps`, and local scope `s`. -/
def TermBlock.decode (b : TermBlock) (I : Frozen) (ps : Array Name) (owner : Name) (s : Scope) :
    Work (Tm I ps.size s) :=
  b.arena.witness I ps owner .closer s b.root

/-- One wire-decoded auxiliary theorem: extra universe levels plus its `type` and `value` blocks. -/
structure Auxiliary where
  levels : Array Name
  type : TermBlock
  value : TermBlock

/-- Materialize the same polymorphic record at an installed or presented interface.
The wire ordinal fixes binder provenance. The supplied map restores earlier calls. -/
def Auxiliary.compile {I J : Frozen} (a : Auxiliary) (owner : Array Name) (ordinal : Nat)
    (names : Rebase I J (owner ++ a.levels).size []) :
    Work (WitnessTerm J (owner ++ a.levels).size [] × WitnessTerm J (owner ++ a.levels).size []) := do
  Work.spend (owner.size + a.levels.size)
  let ps := owner ++ a.levels
  let n := (GeneratedName.auxiliary .standalone ordinal).spelling
  return (← WitnessTerm.decode a.type.arena ps n .closer [] a.type.root names,
    ← WitnessTerm.decode a.value.arena ps n .closer [] a.value.root names)

set_option genSizeOf false in
/-- Decoded `ARTA-R2` reply carrying parsed `TermBlock` arenas rather than raw row counts. -/
inductive Reply (κ : Type := WireChoices) where
  | witness (aux : Array Auxiliary) (leaf : TermBlock)
  | evident (choices : κ) (aux : Array Auxiliary) (leaf : TermBlock)
  | noWitness (reason : Reason)

private abbrev Read := StateT Frame.Cursor Work

private def readTerm (limit : Nat) (r : Frame.Root) : Read TermBlock := do
  let (block, rest) ← liftM (Work.parse ((← get).take r.rows))
  set rest
  let arena ← liftM (Arena.read .witness limit (Frame.exportText block))
  liftM <| WitnessBlock.atIndex arena r.index

private def readAux (limit : Nat) (a : Frame.Auxiliary) : Read Auxiliary := do
  return ⟨a.levels, ← readTerm limit a.type, ← readTerm limit a.value⟩

/-- Malformed header or row bytes give no verdict in either provenance. A complete frame is
decoded at the slot's scope inside the candidate judgment. -/
def reply (bytes : ByteArray) (treeLimit : Nat) : Work (Reply WireChoices) := Work.ofEngine do
  Work.spend (1 + bytes.size)
  let (line, rows) ← Work.parse (Frame.split Frame.replyLimit bytes)
  Work.spend line.cost
  let header ← Work.parse (Frame.Reply.read line)
  let read : Read (Reply WireChoices) := do
    match header with
    | .noWitness why => return .noWitness why
    | .witness aux leaf => return .witness (← aux.mapM (readAux treeLimit)) (← readTerm treeLimit leaf)
    | .evident ks aux leaf => return .evident ks (← aux.mapM (readAux treeLimit)) (← readTerm treeLimit leaf)
  let (result, cursor) ← read.run ⟨rows, 0⟩
  Work.parse cursor.finish
  return result

/-! ## Witness interface restriction and auxiliary reachability -/

/-- Restrict chapter units to the request. Core judges witness eligibility for
the referenced host and private declarations; current auxiliaries enter by ordinal. -/
def witnessInterface (V : Frozen) (book : Name → Bool) (aux : Array Auxiliary) (leaf : TermBlock) :
    Work Frozen := do
  let mut names := ← leaf.arena.cellReferences
  for a in aux do
    names := names ++ (← a.type.arena.cellReferences) ++ (← a.value.arena.cellReferences)
  let mut allowed := #[]
  let mut seen : Lean.NameSet := {}
  for n in names do
    Work.spend
    if seen.contains n then continue
    seen := seen.insert n
    if AuxiliaryOwner.standalone.family.isPrefixOf n then continue
    let d := (← V.resolve n).header
    match d.origin with
    | .host | .slot => allowed := allowed.push n
    | .book .. | .equation .. => if book n then allowed := allowed.push n
  V.restrict allowed

/-- The bound universe parameters include the owner's prefix; a reference supplies only
the suffix. Both terms stay closed at that full universe scope. -/
structure DecodedAux (I : Frozen) (owner : Array Name) where
  block : Auxiliary
  type : Tm I (owner ++ block.levels).size []
  value : Tm I (owner ++ block.levels).size []
  calls : Array (Verify.AuxiliaryCall (owner ++ block.levels).size)

/-- Concatenate the slot's `owner` levels with an auxiliary call's `suffix`, checking arity. -/
def DecodedAux.levelsAt {I : Frozen} {ps : Array Name} {u : Nat} (a : DecodedAux I ps)
    (owner : Vector (Level u) ps.size) (suffix : Array (Level u)) :
    Work (Vector (Level u) (ps ++ a.block.levels).size) := do
  if h : suffix.size = a.block.levels.size then
    Work.spend (owner.size + suffix.size)
    return ⟨owner.toArray ++ suffix, by simp [h]⟩
  else refuse "wrong auxiliary universe arity"

private inductive Visit (u : Nat) where
  | enter (call : Verify.AuxiliaryCall u)
  | emit (call : Verify.AuxiliaryCall u)

/-- Follow each distinct call at its actual levels. Earlier ordinals come first,
so the resulting order also scopes the lets used in readback. -/
def reachedCalls {I : Frozen} {ps : Array Name} {u : Nat} (owner : Vector (Level u) ps.size)
    (aux : Array (DecodedAux I ps)) (roots : Array (Verify.AuxiliaryCall u)) :
    Work (Array (Verify.AuxiliaryCall u)) := do
  Work.spend roots.size
  Work.forWorklist (roots.toList.map Visit.enter) #[] fun pending rest reached => do
    match pending with
    | .emit call => return (rest, reached.push call)
    | .enter call =>
      if ← reached.anyM (fun k => do Work.spend; k.same call) then return (rest, reached)
      let some a := aux[call.ordinal]? | refuse "unknown auxiliary ordinal"
      let levels ← a.levelsAt owner call.suffix
      Work.spend a.calls.size
      let children ← a.calls.mapM fun c => do
        return Visit.enter {c with suffix := ← c.suffix.mapM (·.instantiate levels)}
      return (children.foldr List.cons (.emit call :: rest), reached)

/-- The owner parameters a level mentions when every parameter is positive. There, a level
mentioning one parameter `x` is exactly `max floor (x + offset)`. -/
private inductive Mentions (u : Nat) where
  | none | one (x : Fin u) (offset : Nat) | several

private def Mentions.join {u : Nat} : Mentions u → Mentions u → Mentions u
  | .none, m | m, .none => m
  | .one x k, .one y j => if x == y then .one x (Nat.max k j) else .several
  | _, _ => .several

/-- A level's value with every parameter at zero, and its form when every parameter is positive. -/
private structure LevelValue (u : Nat) where
  atZero : Nat
  floor : Nat
  mentions : Mentions u

/-- Positive at every positive assignment; otherwise zero at every assignment, as levels are monotone. -/
private def LevelValue.positive {u : Nat} (v : LevelValue u) : Bool :=
  v.floor != 0 || !(v.mentions matches .none)

/-- One unit per node. Instantiation can deepen a level, so the recursion is bounded by the codec's depth. -/
private def Level.value {u : Nat} : Nat → Level u → Work (LevelValue u)
  | 0, _ => Work.exhausted
  | room + 1, l => do
    Work.spend
    match l with
    | .zero => return ⟨0, 0, .none⟩
    | .param x => return ⟨0, 0, .one x 0⟩
    | .succ l =>
      let v ← Level.value room l
      return ⟨v.atZero + 1, v.floor + 1, match v.mentions with | .one x k => .one x (k + 1) | m => m⟩
    | .max l r =>
      let a ← Level.value room l
      let b ← Level.value room r
      return ⟨Nat.max a.atZero b.atZero, Nat.max a.floor b.floor, a.mentions.join b.mentions⟩
    | .imax l r =>
      let a ← Level.value room l
      let b ← Level.value room r
      return ⟨if b.atZero == 0 then 0 else Nat.max a.atZero b.atZero,
        if b.positive then Nat.max a.floor b.floor else 0,
        if b.positive then a.mentions.join b.mentions else .none⟩

/-- The owner parameter a level equals at every assignment, whatever its spelling: `max v v`,
`max 0 v`, `imax v v` and `imax 1 v` all equal `v`. A level mentioning only `x` when every
parameter is positive does not depend on the others, so its value at zero settles `x = 0`. -/
private def Level.ownerParameter? {u : Nat} (l : Level u) : Work (Option (Fin u)) := do
  let v ← Level.value Codec.depthLimit l
  match v.atZero, v.floor, v.mentions with
  | 0, 0, .one x 0 | 0, 1, .one x 0 => return some x
  | _, _, _ => return none

/-- An owner parameter that is fixed at every occurrence belongs in the owner prefix. -/
private def checkInstances {I : Frozen} {ps : Array Name} (aux : Array (DecodedAux I ps))
    (keys : Array (Verify.AuxiliaryCall ps.size)) : Work Unit := do
  Work.spend aux.size
  let mut common : Array (Option (Array (Option (Fin ps.size)))) := Array.replicate aux.size none
  for key in keys do
    Work.spend (1 + key.suffix.size)
    let current ← key.suffix.mapM Level.ownerParameter?
    let some old := common[key.ordinal]? | Work.engineFault "installed instance outside its owner"
    let stable := match old with
      | none => current
      | some previous => previous.zipWith (fun a b => if a == b then a else none) current
    common := common.set! key.ordinal (some stable)
  for h : j in [:common.size] do
    Work.spend
    let some positions := common[j] | refuse "unreachable auxiliary theorem"
    for fixed in positions do
      Work.spend
      if let some i := fixed then refuse s!"auxiliary {j} retains fixed owner universe {ps[i]} in its suffix"

set_option genSizeOf false in
/-- The decoder fixes the ordinal order, scope and reachability together. Only this
module can issue this packet to a verifier that installs private theorems. -/
structure DecodedWitness (slot : BinderId) (owner : Array Name) (s : Scope) where
  private mk ::
  interface : Frozen
  presented : Frozen
  auxiliaries : Array (DecodedAux interface owner)
  instances : Array (Verify.AuxiliaryCall owner.size)
  private leafBlock : TermBlock

/-- Decode the leaf term of `w` in `w.interface` at open scope `s`. -/
def DecodedWitness.leaf {slot : BinderId} {ps : Array Name} {s : Scope} (w : DecodedWitness slot ps s) :
    Work (Tm w.interface ps.size s) :=
  w.leafBlock.decode w.interface ps slot.owner s

/-- Read the same leaf over the retained telescope after its auxiliary names
have been restored. The native fold shares repeated cells in that scope. -/
def DecodedWitness.closeAt {slot : BinderId} {ps : Array Name} {s : Scope} {J : Frozen}
    (w : DecodedWitness slot ps s) (claim : Tm J ps.size []) (names : Rebase w.interface J ps.size []) :
    Work (WitnessTerm J ps.size []) :=
  WitnessTerm.underClaim claim s.length fun {scope} _ =>
    WitnessTerm.decode w.leafBlock.arena ps slot.owner .closer scope w.leafBlock.root names

/-- Package `w`'s leaf as a `.leaf` `CandidateBody` for direct compilation (no auxiliaries). -/
def DecodedWitness.direct {slot : BinderId} {ps : Array Name} {s : Scope} {V : Frozen}
    (w : DecodedWitness slot ps s) : CandidateBody V ps.size :=
  .leaf ps.toVector slot.owner s.length w.interface w.leafBlock.arena w.leafBlock.root

/-- Decode every block under the slot's own interfaces and universe declarations. The leaf
is open at precisely the selected scope. Every auxiliary must be reachable from it. -/
def decodeWitness (allowed : Frozen) (owner : Array Name) (slot : BinderId) (s : Scope)
    (aux : Array Auxiliary) (leaf : TermBlock) (full : Frozen := allowed) : Work (DecodedWitness slot owner s) := do
  Work.spend aux.size
  let arities := aux.map (·.levels.size)
  full.withSlotAux slot arities fun V => allowed.withSlotAux slot arities fun J => do
    let mut decoded := #[]
    for h : i in [:aux.size] do
      let a := aux[i]
      Work.spend (1 + owner.size + a.levels.size)
      let ps := owner ++ a.levels
      let n := (GeneratedName.auxiliary .standalone i).spelling
      let t ← a.type.decode J ps n []
      let v ← a.value.decode J ps n []
      let refs ← a.type.arena.witnessCalls J ps a.type.root i
      let values ← a.value.arena.witnessCalls J ps a.value.root i
      Work.spend (refs.size + values.size)
      let calls := (refs ++ values).map fun (j,ls) => (⟨j, ls⟩ : Verify.AuxiliaryCall ps.size)
      decoded := decoded.push (⟨a, t, v, calls⟩ : DecodedAux J owner)
    let roots ← leaf.arena.witnessCalls J owner leaf.root aux.size
    Work.spend (roots.size + owner.size)
    let keys ← reachedCalls (.ofFn Level.param) decoded (roots.map fun (j,ls) => ⟨j,ls⟩)
    checkInstances decoded keys
    return ⟨J, V, decoded, keys, leaf⟩

/-- Inspect the restricted terms for credit and readback. -/
def withWitness {α : Type} (allowed : Frozen) (owner : Array Name) (slot : BinderId) (s : Scope)
    (aux : Array Auxiliary) (leaf : TermBlock)
    (use : (J : Frozen) → Array (DecodedAux J owner) → Tm J owner.size s → Work α) : Work α := do
  let w ← decodeWitness allowed owner slot s aux leaf
  use w.interface w.auxiliaries (← w.leaf)

end ArtaEngine.Closer.Wire

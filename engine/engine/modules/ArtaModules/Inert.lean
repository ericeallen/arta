import ConLeche.Driver.Reach
import ConLeche.Frontend.Prelude
import ConLeche.Cached.StreamIndex

/-! # Inert modular checker adapter

Bind and kernel-check a multi-chapter development inside the ConLeche modular checker (pinned to
Lean 4.35) without loading compiled book `.olean` files or running author code.

**Proof-carrying checks (`PLift`).** The context and own-record checkers return `PLift p` proof
values via `requireThat` and `every`, assembling a kernel-checked `Evidence` witness for every
chapter in the returned `CheckedDevelopment`. `ArtaEngineSoundness.Modular` consumes these
`Evidence` fields to discharge the global modular soundness theorem.

**Theorems become axioms across boundaries.** `presentation` strips theorem proof bodies into
`.axiomDecl cv` when exporting across chapter interfaces, while keeping definitions, opaques,
inductives, and quotients intact. Each chapter's `Plan` names imported records by `(owner, slot)`
into an already-bound earlier chapter rather than accepting raw serialized declarations.

**Sound incremental recheck (`recheckOwner`).** Replacing one chapter still rechecks `checkContext`
across the whole development, always runs `checkOwn` on the replaced `owner`, and reuses an earlier
`OwnPass` proof on other chapters only when `ownBytes`, `context`, and `own` are provably equal
(`previousJobs`), recording which chapters actually ran `checkOwn` in `checkedPositions`.

**Parts.** `presentation`, `ImportRef`, `Plan`, `BoundChapter`, and `bind` assemble chapters in
topological order; `OwnPass`, `checkOwn`, `HomeRoute`, `CheckedContext`, `Evidence`, and
`checkContext` build the per-chapter proofs; `CheckedDevelopment`, `checkPlans`, and `recheckOwner`
run full and incremental checks.

**Lean notation.** `PLift p` wraps a `Prop` proof inside `Type` so monadic `Except` code can return
proofs alongside runtime checks; `.down` extracts the underlying proof.
-/
namespace ArtaModules
open ConLeche ConLeche.Cached ConLeche.Modular

/-! ## Proof-carrying check combinators and module binding -/

/-- Checker monad returning ConLeche `CheckError` failures. -/
abbrev Check := Except CheckError

/-- Decide `p` at runtime and return its proof wrapped in `PLift`, or fail with `.invalid why`. -/
private def requireThat (why : String) (p : Prop) [Decidable p] : Check (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error (.invalid why)

/-- Run a proof-producing check on every element of `xs` and assemble a universal `PLift` proof. -/
private def every {m : Type → Type} [Monad m] {α : Type} {p : α → Prop}
    (test : (x : α) → m (PLift (p x))) : (xs : List α) → m (PLift (∀ x ∈ xs, p x))
  | [] => pure ⟨by simp only [List.not_mem_nil, false_implies, implies_true]⟩
  | x :: xs => do
    let first ← test x
    let rest ← every test xs
    return ⟨by simpa only [List.forall_mem_cons] using And.intro first.down rest.down⟩

/-- A theorem crosses an interface with its statement. Data and entire inductive blocks
retain the record checked by the owner. -/
def presentation : Declaration → Declaration
  | .thmDecl cv _ => .axiomDecl cv
  | d@(.axiomDecl _) | d@(.defnDecl ..) | d@(.opaqueDecl ..)
  | d@(.indDecl ..) | d@(.quotDecl ..) => d

/-- Pointer to export position `slot` of an earlier chapter `owner`. -/
structure ImportRef where
  owner : Nat
  slot : Nat

/-- A position in the supplying module's actual interface, never a serialized declaration. -/
structure Plan where
  imports : List Nat
  context : Array ImportRef
  rawOwn : ByteArray
  exported : Array Name

/-- One chapter after binding its imports, parsing its raw ConLeche declarations, and resolving
exported declaration indices into `own`. -/
structure BoundChapter where
  private mk ::
  imports : List Nat
  context : Array Declaration
  homes : Std.HashMap Name Nat
  ownBytes : ByteArray
  own : Array Declaration
  exports : Array (Fin own.size)

/-- View a `BoundChapter` in ConLeche's `Modular.Module` representation. -/
def BoundChapter.asModule (c : BoundChapter) : Modular.Module where
  imports := c.imports
  ctx := c.context.toList
  decls := c.own.toList
  src n := c.homes.getD n 0
  iface := c.exports.toList.map fun i => presentation c.own[i]

private def emptyModule : Modular.Module := ⟨[], [], [], fun _ => 0, []⟩

/-- Total index from chapter position `i` to its `Modular.Module` (defaulting out-of-bounds to
`emptyModule`), matching the `Nat → Modular.Module` signature expected by ConLeche's soundness
lemmas. -/
def development (chapters : Array BoundChapter) (i : Nat) : Modular.Module :=
  (chapters[i]?.map BoundChapter.asModule).getD emptyModule

/-- Freeze the development in dependency order. Each import belongs to the transitive
closure of a direct edge, even when several paths lead to its owner. -/
def bind (earlier : Array BoundChapter) (p : Plan) : Except CheckError BoundChapter := do
  unless p.imports.all (· < earlier.size) && p.imports.eraseDups == p.imports do
    throw (.invalid "duplicate, missing or forward module import")
  let mut visible := Std.HashSet.ofList p.imports
  for i in (List.range earlier.size).reverse do
    if visible.contains i then
      let some prev := earlier[i]? | throw (.internal "absent earlier module")
      visible := prev.imports.foldl (fun s n => s.insert n) visible
  let mut ctx := #[]
  let mut homes : Std.HashMap Name Nat := {}
  for r in p.context do
    unless visible.contains r.owner do throw (.invalid "context owner is outside the imports")
    let some owner := earlier[r.owner]? | throw (.invalid "context owner is absent")
    let some atHome := owner.exports[r.slot]? | throw (.invalid "record is outside the owner's interface")
    let d := presentation owner.own[atHome]
    for n in declNames d do
      if homes.contains n then throw (.invalid s!"duplicate context name {n}")
      homes := homes.insert n r.owner
    ctx := ctx.push d
  let parsed ← (Frontend.parseBytes p.rawOwn).mapError Prod.fst
  -- Chapter 0 is the foundation module and gets ConLeche's pinned built-in prelude prepended.
  let own ← if earlier.isEmpty then do
      let pre ← Frontend.builtinPreludeE.mapError (fun _ => CheckError.internal "pinned prelude did not decode")
      pure (Frontend.preparePrelude pre parsed.decls)
    else pure parsed.decls
  let mut exported : Array (Fin own.size) := #[]
  for name in p.exported do
    let some k := (Array.finRange own.size).find? (fun k => (declNames own[k]).contains name)
      | throw (.invalid s!"export has no own record for {name}")
    if exported.contains k then throw (.invalid "duplicate interface record")
    exported := exported.push k
  return ⟨p.imports, ctx, homes, p.rawOwn, own, exported⟩

/-! ## Per-chapter kernel and context evidence -/

/-- Proposition that ConLeche's verified `recordJob` accepts every own declaration of a chapter
(positions `ctx.size ≤ k < (ctx ++ own).size`) against the frozen index of `ctx ++ own`. -/
def OwnPass (ctx own : Array Declaration) : Prop :=
  ∀ k (hk : k < (ctx ++ own).size), ctx.size ≤ k →
    recordJob .verified natOpPinSets maxNatSizeDefault none
      (buildIndex (ctx ++ own)).freeze k (ctx ++ own)[k] = .ok ()

/-- Run ConLeche's `recordJob` on every own declaration and return a `PLift (OwnPass ctx own)`. -/
private def checkOwn (ctx own : Array Declaration) : Check (PLift (OwnPass ctx own)) := do
  let ds := ctx ++ own
  let index := (buildIndex ds).freeze
  let passed ← every (p := fun k : Fin ds.size => ctx.size ≤ k.val →
      recordJob .verified natOpPinSets maxNatSizeDefault none index k.val ds[k] = .ok ())
    (fun k => do
      if h : ctx.size ≤ k.val then
        match hj : recordJob .verified natOpPinSets maxNatSizeDefault none index k.val ds[k] with
        | .ok () => return ⟨fun _ => hj⟩
        | .error e => throw e
      else return ⟨fun q => False.elim (h q)⟩) (List.finRange ds.size)
  return ⟨fun k hk => passed.down ⟨k,hk⟩ (by simp only [List.mem_finRange])⟩

/-- With a unique original owner, a read either names that owner's own constant or
follows the same earlier home through its context. These are the two routes needed for diamonds. -/
inductive HomeRoute (dev : Nat → Modular.Module) (i b : Nat) (n : Name) : Prop where
  | direct (h : b = (dev i).src n)
  | inherited (stored : ((dev b).context.find? n).isSome = true)
      (earlier : (dev b).src n < b) (same : (dev b).src n = (dev i).src n)

/-- Proposition that constant `n` is present in ConLeche environment `env`. -/
def Stored (env : Env) (n : Name) := (env.find? n).isSome = true
instance (env : Env) (n : Name) : Decidable (Stored env n) := inferInstanceAs (Decidable (_ = true))

/-- Prove `HomeRoute dev i b n`: either `b` is `n`'s direct owner, or `b` inherits `n` in its
context from the same strictly earlier owner. -/
private def route (dev : Nat → Modular.Module) (i b : Nat) (n : Name) :
    Check (PLift (HomeRoute dev i b n)) := do
  if h : b = (dev i).src n then return ⟨.direct h⟩
  let shared ← requireThat s!"context disagrees about the owner of {n}"
    (Stored (dev b).context n ∧ (dev b).src n < b ∧ (dev b).src n = (dev i).src n)
  return ⟨.inherited shared.down.1 shared.down.2.1 shared.down.2.2⟩

/-- Every constant read by context record `k` is already present in the prefix `ctx[0..k]`. -/
def OrderedReads (m : Modular.Module) (k : Fin m.ctx.length) : Prop :=
  ∀ n ∈ recordReads m.ctx[k], Stored (streamEnv (m.ctx.take (k.val + 1))) n

/-- Every constant read by imported record `d` is stored in both `dev i`'s context and owner `b`'s
own declarations, with a valid `HomeRoute` tying their origins together. -/
def CoveredReads (dev : Nat → Modular.Module) (i b : Nat) (d : Declaration) : Prop :=
  ∀ n ∈ recordReads d, Stored (dev i).context n ∧ Stored (dev b).own n ∧ HomeRoute dev i b n

/-- Complete context-consistency proof for chapter `i`: acyclic imports, distinct earlier-owned
context names, no reserved reduction constants exported, valid owner interfaces, and read order. -/
structure CheckedContext (dev : Nat → Modular.Module) (i : Nat) (c : BoundChapter) : Prop where
  below : ∀ b ∈ c.imports, b < i
  source : ∀ n ∈ c.asModule.context.consts.map (·.toConstantVal.name), c.asModule.src n < i
  distinct : (c.asModule.context.consts.map (·.toConstantVal.name)).Nodup
  offered : ∀ k ∈ c.exports.toList, ∀ n ∈ declNames c.own[k], n ∉ reduceOpNames
  imported : ∀ d ∈ c.context.toList, ∀ n ∈ declNames d,
    d ∈ (dev (c.asModule.src n)).iface ∧
    (∀ n' ∈ declNames d, c.asModule.src n = c.asModule.src n') ∧
    CoveredReads dev i (c.asModule.src n) d
  ordered : ∀ k : Fin c.context.size, OrderedReads c.asModule ⟨k.val, by
    simp only [BoundChapter.asModule, Fin.getElem_fin, Array.length_toList, Fin.is_lt]⟩

/-- Combined context-consistency proof and ConLeche own-record pass proof for chapter `i`. -/
structure Evidence (dev : Nat → Modular.Module) (i : Nat) (c : BoundChapter) : Prop
    extends CheckedContext dev i c where
  jobs : OwnPass c.context c.own

/-- Check all own positions, all exported records and every context read, including
tables and arithmetic pins. Missing owners and wrong read order cannot issue evidence. -/
private def checkContext (dev : Nat → Modular.Module) (i : Nat) (c : BoundChapter) :
    Check (PLift (CheckedContext dev i c)) := do
  let m := c.asModule
  let below ← requireThat "import is not earlier" (∀ b ∈ c.imports, b < i)
  let names : List Name := m.context.consts.map (·.toConstantVal.name)
  let distinct ← requireThat "context names are not distinct" names.Nodup
  let source ← requireThat "name has no earlier owner" (∀ n ∈ names, m.src n < i)
  let offered ← every (fun k : Fin c.own.size => every (fun n : Name =>
    requireThat "reserved reduction constant at an export" (n ∉ reduceOpNames)) (declNames c.own[k])) c.exports.toList
  let scope := (dev i).context
  let imported ← every (fun d : Declaration => every (fun n : Name => do
    let b := m.src n
    let src := dev b
    let atHome ← requireThat s!"{n} is outside the owner's interface" (d ∈ src.iface)
    let single ← requireThat "declaration block has multiple homes" (∀ n' ∈ declNames d, b = m.src n')
    let reads ← every (fun y : Name => do
      let here ← requireThat s!"missing context read {y}" (Stored scope y)
      let home ← requireThat s!"missing owner read {y}" (Stored src.own y)
      let agrees ← route dev i b y
      return (⟨here.down, home.down, agrees.down⟩ : PLift
        (Stored scope y ∧ Stored src.own y ∧ HomeRoute dev i b y))) (recordReads d).toList
    return (⟨atHome.down, single.down, fun y hy => reads.down y (by simpa only [Array.mem_toList_iff] using hy)⟩ : PLift
      (d ∈ src.iface ∧ (∀ n' ∈ declNames d, b = m.src n') ∧ CoveredReads dev i b d))) (declNames d)) c.context.toList
  let order ← every (fun k : Fin m.ctx.length => do
    let e := streamEnv (m.ctx.take (k.val + 1))
    let passed ← every (fun n : Name => requireThat s!"context reads {n} before its record"
      (Stored e n)) (recordReads m.ctx[k]).toList
    return (⟨fun n hn => passed.down n (by simpa only [Fin.getElem_fin, Array.mem_toList_iff] using hn)⟩ : PLift (OrderedReads m k))) (List.finRange m.ctx.length)
  return ⟨{ below := below.down, source := source.down, distinct := distinct.down, offered := offered.down,
            imported := imported.down, ordered := fun k => order.down _ (by simp only [List.mem_finRange]) }⟩

/-! ## Full and incremental development checking -/

/-- The worker returns this value only after checking the whole supplied development.
The source linker must additionally bind the owners, interfaces, inventories and the final link. -/
structure CheckedDevelopment where
  private mk ::
  chapters : Array BoundChapter
  /-- Positions at which this run actually invoked the own-record checker. -/
  checkedPositions : Array Nat
  nonempty : 0 < chapters.size
  evidence : ∀ k : Fin chapters.size, Evidence (development chapters) k.val chapters[k]

/-- Old jobs are available only from a verified development in memory. Equality
of both complete checker operands transports the proof of the exact record jobs. -/
private def previousJobs (saved : CheckedDevelopment) (i : Nat) (c : BoundChapter) :
    Option (PLift (OwnPass c.context c.own)) := do
  if h : i < saved.chapters.size then
    let prev := saved.chapters[i]
    if prev.ownBytes == c.ownBytes then
      if hc : prev.context = c.context then
        if ho : prev.own = c.own then
          return ⟨by rw [← hc, ← ho]; exact (saved.evidence ⟨i,h⟩).jobs⟩
  none

/-- State monad recording the chapter indices where `checkOwn` actually ran. -/
private abbrev Schedule := StateT (Array Nat) Check

/-- Bind all `plans`, enforce globally unique own declaration names, verify `CheckedContext` for
every chapter, and run `checkOwn` on each chapter (or reuse `previous`'s `OwnPass` on unchanged
chapters other than the replaced index). -/
private def checkPlansFrom (plans : Array Plan) (previous : Option (CheckedDevelopment × Nat)) :
    Check CheckedDevelopment := do
  let mut chapters := #[]
  let mut owners : Std.HashSet Name := {}
  for plan in plans do
    let c ← bind chapters plan
    for d in c.own do
      for n in declNames d do
        if owners.contains n then throw (.invalid s!"duplicate own declaration {n}")
        owners := owners.insert n
    chapters := chapters.push c
  if h : 0 < chapters.size then
    let check (k : Fin chapters.size) : Schedule (PLift (Evidence (development chapters) k.val chapters[k])) := do
      let c := chapters[k]
      let ctx ← liftM (checkContext (development chapters) k.val c)
      let available := previous.bind fun (saved, replaced) =>
        if k.val == replaced then none else previousJobs saved k.val c
      let jobs ← match available with
        | some passed => pure passed
        | none => do
          modify (·.push k.val)
          liftM (checkOwn c.context c.own)
      return (⟨⟨ctx.down, jobs.down⟩⟩ : PLift (Evidence (development chapters) k.val c))
    let (passed, positions) ← ((every (m := Schedule) (p := fun k : Fin chapters.size =>
      Evidence (development chapters) k.val chapters[k]) check
      (List.finRange chapters.size)).run #[])
    return ⟨chapters, positions, h, fun k => passed.down k (by simp only [List.mem_finRange])⟩
  else throw (.invalid "development is missing its foundation")

/-- Check every chapter in `plans` from scratch, running `checkOwn` at every position. -/
def checkPlans (plans : Array Plan) : Check CheckedDevelopment := checkPlansFrom plans none

/-- Recheck the changed owner at its real position. The caller must separately
compare the source-derived interfaces and authorize precisely these import pins. -/
def recheckOwner (saved : CheckedDevelopment) (owner : Fin saved.chapters.size) (plans : Array Plan) :
    Check CheckedDevelopment := do
  unless plans.size == saved.chapters.size do throw (.invalid "replacement changed the chapter set")
  checkPlansFrom plans (some (saved, owner.val))

end ArtaModules

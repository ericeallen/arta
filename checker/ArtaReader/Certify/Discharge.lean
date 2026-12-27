import Lean
import ArtaReader
import ArtaReader.Certify.Erase
import ArtaReader.Certify.Progress
import ArtaSemantics.Certificate

/-!
# Discharging the trusted claims

The proved checker decides correspondence up to the judgments it cannot decide, which it returns
as trusted claims (arta-semantics' `TrustedClaim`), each with the context it is made in; the
certificate asserts each with its kind's `Discharger`. This
module discharges them, in the claim's context:

- **`conv Γ a b` at transparency t**: both the kernel, which type-checks the auxiliary theorem
  `∀ Γ, a = b := fun Γ => rfl`, Γ's definitions bound by `let`, in a scratch environment thrown
  away (`kernelRfl`), and the presentation, `withTransparency t (isDefEq a b)`, which re-checks
  the transparency the elaborator recorded.
- **`evident Γ p`**: the native closer's direct contradiction check under the ordinary claim
  limit, then inspection's attempts (`Arta.Inspection.namedAttempts`, then a closed fact's
  evaluation), without the cache, the attempt the certificate names first, each within a
  budget of its own, `arta.evidentHeartbeats`; the step is evident if any closes it with a
  proof the books in scope permit (decision I).
- **The recomputed claims**: each computed again by the elaborator's own function in the claim's
  context, its result erased and compared with the claim's (`recompute`).

The trusted dischargers, the functions of ArtaReader's elaborator whose results the recomputed
claims are taken on, are these, and nothing else:
- `eliminator`: `Arta.Cases.eliminatorFor`, the eliminator a split applies when the text cites
  none;
- `recursor`: `Arta.Cases.blockRecursors`, the recursors of a block of inductive types, one for
  each motive, by which a simultaneous induction proves the goal's parts;
- `unfolds`: the exact expression results of the two native unfolding operations:
  `simp only [names]` before a split, and `Arta.CaseUnfolding.unfold` within each case,
  which tries `dsimp` first and then `simp` where an equation is not `rfl`. A hypothesis may
  simplify to `True`; the tactic's prohibition on solving the goal before a split does not
  apply to this expression judgment. A term the definitions do not occur in, which neither
  operation changes, unfolds to itself, as an unfolding everywhere leaves such a goal;
- `given`: `Arta.knownByStructure?`, an instance by `synthInstance?` or a field of a known
  structure;
- `derives`: `Arta.derive`, on the operation's syntax rebuilt from its name, the variables it
  replaces by theirs (`operationSyntax`);
  The reserved `Arta.Claims.closing` operation instead calls `Arta.closingWith?` on the claim and the
  goal. Which variable is the witness of the goal's ∃ is what its letter names in the text. The kernel's
  term cannot show the letter, nor the text's name of a variable, so the walk of the text gives both
  (`Inputs.completed`), and is trusted for them alone.
  The reserved `Arta.Backward.extensionality` and `Arta.Backward.definition` operations
  instead call `Arta.backwardReduction` with the corresponding reduction, compare the
  implication exactly, and compare the erased bridge structurally up to binder names;
  proof irrelevance is insufficient.
- `isProp`: `Lean.Meta.isProp`, an undetermined sort refused;
- `implication`: `Arta.Conditions.implications`;
- `fields`: `Arta.structureAsConjunction?`.
Besides them, the discharge trusts `erase` (`ArtaReader.Certify.Erase`), Lean's elaborator and
kernel, and inspection's tactics.

**The claim's context.** A claim's terms number the context's variables (`Ref.fvar i`); the
context (`Context`, latest first) says what each is. The discharge builds it as a Lean local
context (`scopeOf`): each entry a local, its type the entry's; a variable that a definition's
equation `x_def : x = v` defines is `let x := v`, so that it unfolds by ζ; a fact a hypothesis;
and the entries automation does not see, definitions' equations, those a substitution erased, and
a replay's `let`s, implementation details, as the elaborator binds them. Nothing but the context
says what a variable is: an entry's value is the one its definition's equation states, never one
from elsewhere, so that a value the context does not record cannot make a claim hold.

**Each scope built once.** A proof's claims, formulas and citations are made in contexts that
extend one another, an entry at a time, and the same context serves several of them. A
verification therefore keeps the scopes it builds (`ScopeCache`): a context's scope extends the
kept scope of its longest prefix by the entries after it, each checked once, in the same scope,
by the same `termIn`. A scope with a metavariable left in it is not kept (`cachedScope`). A term
read in a kept scope with no form of the emitter's, as a `conv` claim's terms are read to select
its transparency and again to discharge it, is likewise read once (`termIn`).

**Terms.** Each of the claim's terms, and each entry's type and value, is an `Expr` the emitter
erased, if the index holds one that erases to it and type-checks there (`TermIndex`, keyed by the
erased term, which the emitter fills from every `Expr` it erased; `ContextSource` for the
entries), or else the term un-erased (`unerase`): each constant at fresh universe metavariables,
each sort `Sort ?u`, the levels then solved by `Meta.check` and unification. Every term's erasure
must be the claim's term (decision G: some level assignment makes them well-typed and equal;
levels left unsolved become universe parameters, the most general assignment, so that a claim
never holds by a choice of level, as two values of a type taken to be a proposition would by
proof irrelevance).
-/

namespace Arta.Certify.Discharge

open Lean hiding Term
open Meta Elab
open Elab.Term (TermElabM)
open ArtaSemantics (Term Ref Entry EntryKind TrustedClaim Discharger Transparency LatestSelection)

/-- A claim's context, as the model has it. -/
abbrev Context := ArtaSemantics.Context

/-- A trusted claim with its discharger, as the certificate asserts it. -/
abbrev Assertion := ArtaSemantics.Assertion

deriving instance Hashable for ArtaSemantics.Ref

/-- A term's hash, which each table below keys its terms by. -/
def termHash : Term → UInt64
  | .ref r => mixHash 3 (hash r)
  | .bvar i => mixHash 5 (hash i)
  | .app f a => mixHash 7 (mixHash (termHash f) (termHash a))
  | .lam n t b => mixHash 11 (mixHash (hash n) (mixHash (termHash t) (termHash b)))
  | .pi n t b => mixHash 13 (mixHash (hash n) (mixHash (termHash t) (termHash b)))
  | .letE n t v b =>
    mixHash 17 (mixHash (hash n) (mixHash (termHash t) (mixHash (termHash v) (termHash b))))
  | .proj s i e => mixHash 19 (mixHash (hash s) (mixHash (hash i) (termHash e)))
  | .natLit n => mixHash 23 (hash n)
  | .strLit s => mixHash 29 (hash s)
  | .sort => 31

/-- The same hash, with the hash of each subterm the term shares computed once. -/
def termHashWalk : (term : Term) → Squash (Term.Memo.Table (fun _ t => termHash t)) →
    Term.Memo.Result (fun _ t => termHash t) 0 term
  | term, table => Term.Memo.compute (fun _ t => termHash t) 0 term table fun seen =>
    match term with
    | .app f a =>
      let wf := termHashWalk f seen
      let wa := termHashWalk a wf.2
      (⟨mixHash 7 (mixHash wf.1.1 wa.1.1), by simp only [termHash, wf.1.2, wa.1.2]⟩, wa.2)
    | .lam n type body =>
      let wt := termHashWalk type seen
      let wb := termHashWalk body wt.2
      (⟨mixHash 11 (mixHash (hash n) (mixHash wt.1.1 wb.1.1)),
        by simp only [termHash, wt.1.2, wb.1.2]⟩, wb.2)
    | .pi n type body =>
      let wt := termHashWalk type seen
      let wb := termHashWalk body wt.2
      (⟨mixHash 13 (mixHash (hash n) (mixHash wt.1.1 wb.1.1)),
        by simp only [termHash, wt.1.2, wb.1.2]⟩, wb.2)
    | .letE n type value body =>
      let wt := termHashWalk type seen
      let wv := termHashWalk value wt.2
      let wb := termHashWalk body wv.2
      (⟨mixHash 17 (mixHash (hash n) (mixHash wt.1.1 (mixHash wv.1.1 wb.1.1))),
        by simp only [termHash, wt.1.2, wv.1.2, wb.1.2]⟩, wb.2)
    | .proj s i value =>
      let wv := termHashWalk value seen
      (⟨mixHash 19 (mixHash (hash s) (mixHash (hash i) wv.1.1)),
        by simp only [termHash, wv.1.2]⟩, wv.2)
    | .ref r => (⟨termHash (.ref r), rfl⟩, seen)
    | .bvar i => (⟨termHash (.bvar i), rfl⟩, seen)
    | .natLit n => (⟨termHash (.natLit n), rfl⟩, seen)
    | .strLit s => (⟨termHash (.strLit s), rfl⟩, seen)
    | .sort => (⟨termHash .sort, rfl⟩, seen)

def termHashShared (term : Term) : UInt64 :=
  (termHashWalk term (Squash.mk (Term.Memo.Table.empty _))).1.1

/-- Compiled hashing computes the reference function exactly. -/
@[csimp] theorem termHash_eq_shared : termHash = termHashShared := by
  funext term
  exact (termHashWalk term (Squash.mk (Term.Memo.Table.empty _))).1.2.symm

instance : Hashable Term := ⟨termHash⟩

/-! ## What the emitter provides -/

/-- The exact kernel term of each erased term the emitter met, keyed by its erasure: what a claim's
term is read as wherever one erases to it in the claim's context. -/
abbrev TermIndex := Std.HashMap Term Expr

/-- An entry of a claim's context as the emitter's local context had it where the claim was made:
its free variable, its type, and its value, if Lean bound it by `let`. The `Expr`s refer to the
earlier entries by their free variables. -/
structure EntryExpr where
  fvarId : FVarId
  type : Expr
  value? : Option Expr := none

/-- The emitter's local context at a claim, by the numbers of the context's entries. -/
abbrev ContextSource := Std.HashMap Nat EntryExpr

/-- A claim's context as a Lean local context: its local instances, the numbering of its free
variables (`erase` reads it), each entry's free variable by its number, and the free variables in
order, for abstracting over them. -/
structure Scope where
  lctx : LocalContext := {}
  localInstances : LocalInstances := #[]
  numbering : Numbering := {}
  fvarOf : Std.HashMap Nat FVarId := {}
  fvars : Array Expr := #[]
  /-- Its node in the verification's `ScopeCache`, if the cache keeps it. -/
  node? : Option Nat := none

/-- One step of building a claim's context as a scope (`Scope.add`): the entry, the value its
definition's equation gives it, and the emitter's form of it. -/
structure ScopeStep where
  entry : Entry
  value? : Option Term
  exact? : Option EntryExpr

/-- A scope the cache holds, a context's earliest entries, and the scopes it extends to by one
step more, each with the number of its node. -/
structure ScopeNode where
  scope : Scope
  next : Array (ScopeStep × Nat) := #[]

/-- The scopes built for one certificate's verification, as a tree of steps from the empty
context (`scopeOf`); the terms read in them with no form of the emitter's, by the scope's node and
the term (`termIn`); and how much they saved: the contexts asked for, their entries, and the
entries actually built (`Scope.add`), and the terms asked for and built. -/
structure ScopeCache where
  nodes : Array ScopeNode := #[{ scope := { node? := some 0 } }]
  terms : Std.HashMap (Nat × Term) Expr := {}
  contexts : Nat := 0
  entries : Nat := 0
  built : Nat := 0
  termsAsked : Nat := 0
  termsBuilt : Nat := 0

/-- A claim that is the goal for what the goal's letters name, as the walk of the text found it
(`Validate.Completed`), its terms over the numbered variables. -/
structure CompletedClaim where
  claim : Term
  goal : Term
  /-- The step from the claim to the goal, as the proof takes it there. -/
  glue : Term
  /-- The goal as the text writes it, with its letters, or why it is no term of these variables. -/
  written : Except String Term
  /-- The name that the text gives each variable there. -/
  names : Std.HashMap Nat Name

/-- What the discharge reads besides the claims: the exact terms the emitter erased, the local
context it had at each claim's context, and the kernel's budget, in heartbeats (thousands),
`none` the declaration's own (`maxHeartbeats`). Each is a preference, never trusted: an `Expr`
counts only if it type-checks in the claim's context and erases to the claim's term. `scopes`, if
given, keeps the scopes built for one verification, so that each is built once (`scopeOf`).

`completed` is no preference: it says what the text's letters are, which nothing in the claims or in the
kernel's proof can show. A closing by those letters is refused if it is not here. -/
structure Inputs where
  index : TermIndex := {}
  sourceOf : Context → ContextSource := fun _ => {}
  kernelHeartbeats : Option Nat := none
  scopes : Option (IO.Ref ScopeCache) := none
  completed : Array CompletedClaim := #[]

/-! ## The claim's context as a local context -/

/-- `x` in the local context `scope`. -/
def Scope.run {α : Type} {m : Type → Type} [Monad m] [MonadControlT MetaM m] (scope : Scope)
    (x : m α) : m α :=
  withLCtx scope.lctx scope.localInstances x

/-- The term `t` as a kernel term over the free variables `fvarOf`, its universe levels left to
solve: each constant at fresh level metavariables, each sort `Sort ?u`, each binder explicit, and
each local definition a `let`. Structural, `erase`'s inverse up to levels, binder information, and
metadata. -/
def unerase (fvarOf : Std.HashMap Nat FVarId) : Term → MetaM Expr
  | .ref (.const c) => do
    unless (← getEnv).contains c do throwError "the constant `{c}` is not in the environment"
    mkConstWithFreshMVarLevels c
  | .ref (.fvar i) => match fvarOf[i]? with
    | some x => pure (.fvar x)
    | none => throwError "the term refers to #{i}, which the context does not bind before it"
  | .bvar i => pure (.bvar i)
  | .app f a => return .app (← unerase fvarOf f) (← unerase fvarOf a)
  | .lam n t b => return .lam n (← unerase fvarOf t) (← unerase fvarOf b) .default
  | .pi n t b => return .forallE n (← unerase fvarOf t) (← unerase fvarOf b) .default
  | .letE n t v b =>
    return .letE n (← unerase fvarOf t) (← unerase fvarOf v) (← unerase fvarOf b) false
  | .proj s i e => return .proj s i (← unerase fvarOf e)
  | .natLit n => pure (.lit (.natVal n))
  | .strLit s => pure (.lit (.strVal s))
  | .sort => return .sort (← mkFreshLevelMVar)

/-- Whether nothing a term's check in the local context reads is undecided: no type or value of the
context's entries, and no level constraint already postponed, mentions an unassigned metavariable.
A metavariable found makes the answer no, so the types and contexts of metavariables need no walk. -/
def scopeSettled : MetaM Bool := do
  for decl in ← getLCtx do
    if (← instantiateMVars decl.type).hasMVar then return false
    if let some value := decl.value? then
      if (← instantiateMVars value).hasMVar then return false
  for constraint in (← getPostponed).toArray do
    if (← instantiateLevelMVars constraint.lhs).hasMVar ||
        (← instantiateLevelMVars constraint.rhs).hasMVar then return false
  return true

/-- `e` checked by itself in a settled scope (`scopeSettled`), its levels solved, if that settles
it: it is well-typed, and
1. no universe level of it is left open, and
2. `Meta.check` has postponed no constraint.
Otherwise `none`, and nothing is solved.

`Meta.check` checks a subterm before it compares it with anything around it, except the value of a
`let`. Its check of a subterm reads only the subterm, the context and the constraints postponed,
and in a settled scope nothing of the context or those constraints is open. So outside such a
value, a subterm that settles by itself has these levels wherever it occurs. A postponed constraint
is never returned to, and a second check of the solved term could refuse it. -/
def settled? (e : Expr) : MetaM (Option Expr) := do
  let saved ← saveState
  let undecided ← getNumPostponed
  if ← isTypeCorrect e then
    let e ← instantiateMVars e
    if !e.hasLevelMVar && (← getNumPostponed) == undecided then
      return some e
  saved.restore
  return none

/-- `unerase`, except that the reading of a subterm is used again at its other occurrences, found by
pointer, if the subterm has no loose bound variable and settles by itself (`settled?`). It is used
only in a settled scope (`scopeSettled`). Every other subterm is read afresh at each occurrence,
with levels of its own, its subterms by this same rule. After `Meta.check` the result is therefore
`unerase`'s, but for its sharing.

The value of a `let` is read by `unerase` throughout: `Meta.check` compares its type with the `let`'s
before it checks the value, so its levels can be settled from outside first. An application in
function position is not tried by itself, only its arguments and the whole application. -/
unsafe def uneraseSharedImpl (fvarOf : Std.HashMap Nat FVarId) (t : Term) : MetaM Expr :=
  (go t).run' (mkPtrMap 1024)
where
  /-- `known` holds each compound subterm tried: its reading if it settled, `none` if not. -/
  go (t : Term) : StateT (PtrMap Term (Option Expr)) MetaM Expr := do
    if t matches .ref _ | .bvar _ | .natLit _ | .strLit _ | .sort then return ← unerase fvarOf t
    match (← get).find? t with
    | some (some e) => return e
    | some none => parts t
    | none =>
      let e ← parts t
      let known ← if e.hasLooseBVars then pure none else settled? e
      modify (·.insert t known)
      return known.getD e
  parts (t : Term) : StateT (PtrMap Term (Option Expr)) MetaM Expr := do
    match t with
    | .app f a => return .app (← function f) (← go a)
    | .lam n t b => return .lam n (← go t) (← go b) .default
    | .pi n t b => return .forallE n (← go t) (← go b) .default
    | .letE n t v b => return .letE n (← go t) (← unerase fvarOf v) (← go b) false
    | .proj s i e => return .proj s i (← go e)
    | leaf => unerase fvarOf leaf
  function (t : Term) : StateT (PtrMap Term (Option Expr)) MetaM Expr := do
    match t with
    | .app f a => return .app (← function f) (← go a)
    | t => go t

@[implemented_by uneraseSharedImpl, inherit_doc uneraseSharedImpl]
opaque uneraseShared (fvarOf : Std.HashMap Nat FVarId) (t : Term) : MetaM Expr

/-- Resource exhaustion stops claim discharge. -/
def isResourceFailure (error : Exception) : Bool :=
  error.isInterrupt || (ResourceLimit.ofException? error).isSome

/-- `t` un-erased, its universe levels solved by `Meta.check`: what `unerase` gives, but for its
sharing. A term over nested instances is a small graph with an exponentially larger tree, which
`unerase` and the check would walk, so it is read with the sharing that cannot change it
(`uneraseShared`), if the scope is settled (`scopeSettled`). In a scope that is not, a subterm's
levels can depend on what the term around it settles there first, and `t` is read as its tree.

If that reading fails, except on a resource limit, the state is restored and `t` is read as its tree:
the result, the term or the error, is then the tree's by construction. A shared reading's error can
differ in its text alone, since sharing makes equal arguments one expression before it is raised. -/
def uneraseChecked (fvarOf : Std.HashMap Nat FVarId) (t : Term) : MetaM Expr := do
  let tree : MetaM Expr := do
    let e ← unerase fvarOf t
    Meta.check e
    instantiateMVars e
  unless ← scopeSettled do return ← tree
  let saved ← saveState
  tryCatchRuntimeEx
    (do
      let e ← uneraseShared fvarOf (_root_.ShareCommon.shareCommon' t)
      Meta.check e
      instantiateMVars e)
    fun error => do
      if isResourceFailure error then throw error
      saved.restore
      tree

/-- Whether `e`, in the scope, erases to `t`. -/
def erasesTo (scope : Scope) (e : Expr) (t : Term) : MetaM Bool := do
  match eraseShared scope.numbering (← instantiateMVars e) with
  | .ok erased => return Term.beqShared erased t
  | .error _ => return false

/-- `t` as it reads in the scope, for a message: un-erased, its levels left open. -/
def shown (scope : Scope) (t : Term) : MetaM MessageData := do
  try return indentExpr (← unerase scope.fvarOf t) catch _ => return indentD (repr t)

/-- Require that `e` erases to `t`, `what` being what `e` is. -/
def requireErasesTo (scope : Scope) (what : String) (e : Expr) (t : Term) : MetaM Unit :=
  scope.run do
    match eraseShared scope.numbering (← instantiateMVars e) with
    | .ok erased =>
      unless Term.beqShared erased t do
        throwError "{what}{indentExpr e}\nnot the claim's{← shown scope t}"
    | .error message => throwError "{what}{indentExpr e}\ndoes not erase: {message}"

/-- Whether `e` is a term of the scope that erases to `t`: well-typed there, and erasing to it. -/
def fits (scope : Scope) (e : Expr) (t : Term) : MetaM Bool :=
  scope.run do
    let saved ← saveState
    try
      Meta.check e
      if ← erasesTo scope e t then return true
      saved.restore
      return false
    catch _ =>
      saved.restore
      return false

/-- `termIn`, read afresh. -/
def termInScope (inputs : Inputs) (scope : Scope) (t : Term) (exact? : Option Expr := none) :
    MetaM Expr := scope.run do
  -- Every universe erases to the same Sort. Only a context-specific preference can fix its
  -- level; a global Prop/Type entry would constrain unrelated, later reconstructed binders.
  let indexed := if t == .sort then none else inputs.index[t]?
  for e in exact?.toList ++ indexed.toList do
    if ← fits scope e t then return ← instantiateMVars e
  let e ← uneraseChecked scope.fvarOf t
  requireErasesTo scope "the term un-erased" e t
  return e

/-- The kernel term the claim's term `t` is read as in the scope: `exact?`, or else the index's
term for `t`, if it fits (`fits`); or else `t` un-erased, its levels solved by `Meta.check`. Its
erasure is `t`, required.

In a scope the verification keeps (`Scope.node?`), a term read with no form of the emitter's is
read once, at the default transparency, if its `Expr` has no metavariable: then it means the same
wherever that scope is used, as a `conv` claim's terms are read twice, to select its transparency
and to discharge it. -/
def termIn (inputs : Inputs) (scope : Scope) (t : Term) (exact? : Option Expr := none) :
    MetaM Expr := do
  let (some cache, some node, none) := (inputs.scopes, scope.node?, exact?)
    | termInScope inputs scope t exact?
  if (← getTransparency) != .default then return ← termInScope inputs scope t
  let known ← cache.modifyGet fun c =>
    (c.terms[(node, t)]?, { c with termsAsked := c.termsAsked + 1 })
  if let some e := known then return e
  let e ← termInScope inputs scope t
  cache.modify fun c => { c with
    termsBuilt := c.termsBuilt + 1
    terms := if e.hasMVar then c.terms else c.terms.insert (node, t) e }
  return e

/-- The value of each variable of `Γ` that a definition's equation, `x_def : x = v`, defines: what
makes it a `let`. -/
def definedValues (Γ : Context) : Std.HashMap Nat Term :=
  Γ.foldl (init := {}) fun values e =>
    if e.kind == .definition then
      match e.type with
      | .app (.app (.app (.ref (.const `Eq)) _) (.ref (.fvar i))) v => values.insert i v
      | _ => values
    else values

/-- Whether automation sees an entry of this kind: not a definition's equation, an entry a
substitution erased, or a replay's `let` (`Context.facts`), each an implementation detail. -/
def visibleToAutomation : EntryKind → Bool
  | .definition | .gone | .replayed => false
  | .variable | .bound | .fact => true

/-- Attach ordinary error messages before leaving the context that their expressions use.
Internal, resource and interrupt exceptions retain their original tags. -/
private def Scope.withDiagnosticContext {α : Type} (scope : Scope) (action : MetaM α) : MetaM α :=
  scope.run <| tryCatchRuntimeEx action fun error => do
    match error with
    | .error ref message => throw <| .error ref (← addMessageContext message)
    | error => throw error

/-- `scope` with the entry `entry`, its value `value?` if a definition's equation defines it, and
the emitter's form of it `exact?`. -/
def Scope.add (inputs : Inputs) (scope : Scope) (entry : Entry) (value? : Option Term)
    (exact? : Option EntryExpr) : MetaM Scope := do
  if scope.fvarOf.contains entry.id then
    throwError "the context binds #{entry.id} twice"
  let type ← termIn inputs scope entry.type (exact?.map (·.type))
  scope.withDiagnosticContext do
    let sort ← whnfD (← inferType type)
    unless sort.isSort do throwError "the type of #{entry.id} is not a type:{indentExpr type}"
    -- A fact states a proposition, as the context says.
    if entry.isFact then
      unless ← isDefEq sort (mkSort .zero) do
        throwError "#{entry.id}, a fact, states{indentExpr type}\nwhich is not a proposition"
  let value? ← value?.mapM fun v => do
    let value ← termIn inputs scope v (exact?.bind (·.value?))
    scope.withDiagnosticContext do
      unless ← isDefEq (← inferType value) type do
        throwError "the value of #{entry.id}{indentExpr value}\nis not of its type{indentExpr type}"
    pure value
  let fvarId ← match exact? with
    | some e => if scope.lctx.contains e.fvarId then mkFreshFVarId else pure e.fvarId
    | none => mkFreshFVarId
  let kind : LocalDeclKind := if visibleToAutomation entry.kind then .default else .implDetail
  let lctx := match value? with
    | some value => scope.lctx.mkLetDecl fvarId entry.name type value (kind := kind)
    | none => scope.lctx.mkLocalDecl fvarId entry.name type (kind := kind)
  let localInstances ← match ← scope.run (isClass? type) with
    | some className => pure (scope.localInstances.push { className, fvar := .fvar fvarId })
    | none => pure scope.localInstances
  -- A definition's equation is a fact the text knows, though automation does not see it
  -- (`Arta.isKnownDecl`), as the elaborator marks it.
  if entry.kind == .definition then markDefinition fvarId
  return { lctx, localInstances, numbering := scope.numbering.insert fvarId entry.id
           fvarOf := scope.fvarOf.insert entry.id fvarId, fvars := scope.fvars.push (.fvar fvarId) }

/-- `scope` extended by the step `step`. -/
def Scope.extend (inputs : Inputs) (scope : Scope) (step : ScopeStep) : MetaM Scope :=
  scope.add inputs step.entry step.value? step.exact?

/-- Whether `Scope.add` makes the same scope of the two steps from the same scope: they agree in
everything it reads, the emitter's forms compared with their binder names, which erasure keeps. -/
def ScopeStep.same (a b : ScopeStep) : Bool :=
  let sameTerm (x y : Option Term) : Bool := match x, y with
    | some x, some y => Term.beqShared x y
    | none, none => true
    | _, _ => false
  let sameExpr (x y : Option Expr) : Bool := match x, y with
    | some x, some y => x.equal y
    | none, none => true
    | _, _ => false
  a.entry.id == b.entry.id && a.entry.kind == b.entry.kind && a.entry.name == b.entry.name &&
    Term.beqShared a.entry.type b.entry.type && sameTerm a.value? b.value? &&
    match a.exact?, b.exact? with
    | some x, some y => x.fvarId == y.fvarId && x.type.equal y.type && sameExpr x.value? y.value?
    | none, none => true
    | _, _ => false

/-- The node of the longest prefix of `steps` that `nodes` holds, from the node `node`, and the
steps after it. -/
def ScopeCache.follow (nodes : Array ScopeNode) (node : Nat) :
    List ScopeStep → Nat × List ScopeStep
  | [] => (node, [])
  | step :: rest =>
    match (nodes[node]?.map (·.next)).getD #[] |>.find? (·.1.same step) with
    | some (_, child) => follow nodes child rest
    | none => (node, step :: rest)

/-- Whether the latest entry of `scope` has no metavariable in its type or value, so that the
scope means the same in any metavariable context: a scope that has one can be reused only where
that metavariable is as it was. -/
def Scope.latestClosed (scope : Scope) : Bool :=
  match scope.fvars.back?.bind (scope.lctx.find? ·.fvarId!) with
  | some decl => !decl.type.hasMVar && !(decl.value?.any (·.hasMVar))
  | none => true

/-- The scope of the steps `steps`, earliest first, by the cache `cache`: its scope of their
longest prefix it holds, extended by the rest, each scope it extends to kept while it and every
scope before it has no metavariables (`Scope.latestClosed`).

A scope built for the same steps from the same scope is the same: `Scope.add` reads nothing else
but the environment, which a verification does not change under its claims' contexts, and the
transparency, which is the default wherever a scope is built (another bypasses the cache). Every
entry is still checked, in the same context, by the same `termIn`, once. -/
def cachedScope (cache : IO.Ref ScopeCache) (inputs : Inputs) (steps : List ScopeStep) :
    MetaM Scope := do
  if (← getTransparency) != .default then
    return ← steps.foldlM (init := {}) (Scope.extend inputs)
  let (node, rest, scope) ← cache.modifyGet fun c =>
    let (node, rest) := ScopeCache.follow c.nodes 0 steps
    let scope := (c.nodes[node]?.map (·.scope)).getD {}
    ((node, rest, scope),
      { c with contexts := c.contexts + 1, entries := c.entries + steps.length })
  let mut scope := scope
  let mut parent? := some node
  for step in rest do
    scope ← scope.extend inputs step
    cache.modify fun c => { c with built := c.built + 1 }
    let some parent := parent? | continue
    unless scope.latestClosed do
      parent? := none
      continue
    let child ← cache.modifyGet fun c =>
      let child := c.nodes.size
      let nodes := c.nodes.modify parent fun n => { n with next := n.next.push (step, child) }
      (child, { c with nodes := nodes.push { scope := { scope with node? := some child } } })
    scope := { scope with node? := some child }
    parent? := some child
  return scope

/-- The claim's context `Γ` as a local context, its entries in order, earliest first. Built
once per verification for each prefix of a context, if `inputs` keeps the scopes built
(`cachedScope`): consecutive claims' contexts share all but their latest entries. -/
def scopeOf (inputs : Inputs) (Γ : Context) : MetaM Scope := do
  let source := inputs.sourceOf Γ
  let values := definedValues Γ
  let steps := Γ.reverse.map fun entry =>
    let value? := entry.value?.orElse fun _ =>
      if entry.kind == .variable || entry.kind == .bound then values[entry.id]? else none
    { entry, value?, exact? := source[entry.id]? : ScopeStep }
  match inputs.scopes with
  | some cache => cachedScope cache inputs steps
  | none => steps.foldlM (init := {}) (Scope.extend inputs)

/-! ## `conv` -/

/-- Lean's transparency for the model's. -/
def transparencyMode : Transparency → TransparencyMode
  | .reducible => .reducible
  | .instances => .instances
  | .default => .default
  | .all => .all

/-- The transparency's name, as Lean's options write it. -/
def transparencyName : Transparency → String
  | .reducible => "reducible"
  | .instances => "instances"
  | .default => "default"
  | .all => "all"

/-- A name for an auxiliary declaration that the environment does not hold, under the prefix an
asynchronous elaboration requires. -/
def auxiliaryName (base : Name) : CoreM Name := do
  let env ← getEnv
  let base := (env.asyncPrefix?.getD .anonymous) ++ base
  let mut i := 1
  while env.contains (base.appendIndexAfter i) do i := i + 1
  return base.appendIndexAfter i

/-- The kernel's verdict that `a` and `b` are definitionally equal in the scope: it type-checks
the theorem `∀ Γ, a = b := fun Γ => rfl`, each definition of Γ a `let` in both, in a scratch
environment that is thrown away, within `heartbeats`. Levels left unsolved become universe
parameters. -/
def kernelRfl (scope : Scope) (a b : Expr) (heartbeats : Option Nat) : TermElabM Unit := do
  let (type, value) ← scope.run do
    let type ← mkForallFVars scope.fvars (← mkEq a b) (usedLetOnly := false)
    let value ← mkLambdaFVars scope.fvars (← mkEqRefl a) (usedLetOnly := false)
    pure (type, value)
  let type ← Elab.Term.levelMVarToParam (← instantiateMVars type)
  let value ← Elab.Term.levelMVarToParam (← instantiateMVars value)
  if type.hasMVar || value.hasMVar then
    throwError "kernel: the statement still has metavariables:{indentExpr type}"
  let levelParams := (collectLevelParams (collectLevelParams {} type) value).params.toList
  let name ← auxiliaryName `_arta_discharge_conv
  let decl := Declaration.thmDecl { name, levelParams, type, value }
  let core ← readThe Core.Context
  let maxHeartbeats := match heartbeats with
    | some h => h * 1000
    | none => core.maxHeartbeats
  match (← getEnv).addDeclCore maxHeartbeats.toUSize core.maxRecDepth.toUSize decl none with
  | .ok _ => pure ()
  | .error e => throwKernelError e "kernel" (← getOptions)

/-- `conv Γ a b`, compared by the elaborator at `transparency`: the presentation, that
`withTransparency t (isDefEq a b)` holds, which re-checks the transparency recorded; and the
kernel's `rfl` (`kernelRfl`). -/
def conv (inputs : Inputs) (Γ : Context) (a b : Term) (transparency : Transparency) :
    TermElabM Unit := do
  Progress.report .anonymous s!"conversion discharge: context ({Γ.length} entries)"
  let scope ← scopeOf inputs Γ
  Progress.report .anonymous "conversion discharge: terms"
  let ea ← termIn inputs scope a
  let eb ← termIn inputs scope b
  Progress.report .anonymous "conversion discharge: presentation"
  scope.run do
    unless ← withTransparency (transparencyMode transparency) (isDefEq ea eb) do
      throwError "presentation: not definitionally equal at {transparencyName transparency} transparency:\
        {indentExpr ea}\nand{indentExpr eb}"
  Progress.report .anonymous "conversion discharge: kernel"
  kernelRfl scope ea eb inputs.kernelHeartbeats

/-! ## `evident` -/

/-- The attempt that evaluates a closed fact, by `decide`, last among inspection's
(`Arta.Inspection.orByEvaluation`). -/
def evaluationAttempt : String := "evaluation"

/-- The native contradiction closer's first check, replayed in the reconstructed context.
It uses the latest visible fact and an earlier fact, or conjuncts of either, with only
reducible unfolding. As in the native closer, this check precedes inspection and uses the
ordinary claim limit, not the inspection-attempt limit. -/
def directContradictionAttempt : Tactic.TacticM Unit := do
  let goal ← Tactic.getMainGoal
  goal.withContext do
    unless (← whnfR (← goal.getType)).isConstOf ``False do
      throwError "the goal is not False"
    let facts := (← getLCtx).decls.toArray.filterMap id
    let some claimed ← facts.reverse.findM? (fun fact =>
        if fact.isImplementationDetail then pure false else isProp fact.type)
      | throwError "there is no visible claimed fact"
    unless ← Arta.directContradiction goal claimed.fvarId do
      throwError "the latest fact does not directly contradict an earlier fact"
    Tactic.replaceMainGoal []

/-- Whether `goal` is closed by the native direct contradiction check or by one of inspection's
attempts, `named` first and then the rest in inspection's order, each within a budget of its
own, `arta.evidentHeartbeats`, and with a proof
the books in scope permit (`Arta.Inspection.attempt`, `Prerequisites.unpermitted`), complete,
without `sorry`. The cache is neither read nor written (`cacheDisabled`), and no winner reorders
the attempts. -/
def closesByInspection (goal : MVarId) (named : String) : TermElabM Unit := do
  let run : Tactic.TacticM Unit := do
    let stx := mkNode ``inspectionTactic #[mkAtom "inspection"]
    let attempts := (← Inspection.namedAttempts stx).map (fun (n, t) => (n, true, t)) ++
      [(evaluationAttempt, false, Inspection.orByEvaluation (throwError "not a closed fact that evaluation decides"))]
    let some first := attempts.find? (·.1 == named)
      | throwError "the certificate names `{named}`, which is not one of inspection's attempts: \
          {attempts.map (·.1)}"
    let ordered := first :: attempts.filter (·.1 != named)
    let inBook ← Prerequisites.inBook
    let budget ← checkOption arta.evidentHeartbeats (← getOptions) (← getRef)
    let mut failures : Array MessageData := #[]
    let mut resourceFailure? : Option Exception := none
    -- This is the native closer's structural check, before automation spends its budget.
    -- `attempt` applies the same prerequisite policy and rolls back an unsuccessful check.
    match ← Inspection.attempt directContradictionAttempt with
    | .closed =>
      let proof ← instantiateMVars (mkMVar goal)
      unless proof.hasMVar || proof.hasSorry do return
      throwError "direct contradiction leaves the goal open"
    | .unpermitted refusals =>
      failures := failures.push
        (← Prerequisites.unpermittedMessage "direct contradiction: closes it with a proof that"
          refusals)
    | .failed error =>
      if isResourceFailure error then throw error
    for (name, deep, tactic) in ordered do
      let bounded : Tactic.TacticM Unit :=
        withOptions (arta.inspection.attemptHeartbeats.set · budget) <|
          if budget == 0 then tactic else
          withTheReader Core.Context ({ · with maxHeartbeats := budget * 1000 }) <|
            withCurrHeartbeats tactic
      let outcome ← (if inBook && deep then Inspection.withAttemptDepth else id) <|
        Inspection.attempt bounded
      match outcome with
      | .closed =>
        let proof ← instantiateMVars (mkMVar goal)
        if proof.hasMVar || proof.hasSorry then
          failures := failures.push m!"{name}: leaves the goal open"
        else return
      | .unpermitted refusals =>
        failures := failures.push
          (← Prerequisites.unpermittedMessage m!"{name}: closes it with a proof that" refusals)
      | .failed error =>
        if isResourceFailure error then resourceFailure? := resourceFailure?.or (some error)
        failures := failures.push m!"{name}: {error.toMessageData}"
    if let some error := resourceFailure? then throw error
    throwError "no attempt of inspection closes it:{indentD (MessageData.joinSep failures.toList "\n")}"
  let previous ← cacheDisabled.get
  cacheDisabled.set true
  try
    discard <| (run { elaborator := .anonymous, recover := false }).run' { goals := [goal] }
  finally cacheDisabled.set previous

/-- `evident Γ p`, by the attempt `named` first. -/
def evident (inputs : Inputs) (Γ : Context) (p : Term) (named : String) : TermElabM Unit := do
  let scope ← scopeOf inputs Γ
  let ep ← termIn inputs scope p
  scope.run do
    unless ← isProp ep do throwError "the statement is not a proposition:{indentExpr ep}"
    let goal ← mkFreshExprSyntheticOpaqueMVar ep
    closesByInspection goal.mvarId! named

/-! ## The recomputed claims -/

/-- `x` run on a goal of type `target`, its result returned. -/
def onGoal {α : Type} (target : Expr) (x : Tactic.TacticM α) : TermElabM α := do
  let goal ← mkFreshExprSyntheticOpaqueMVar target
  (x { elaborator := .anonymous, recover := false }).run' { goals := [goal.mvarId!] }

/-- The exact results of unfolding `names` in the expression `a`: full simplification before
a split, or the deferred case operation's `dsimp`-first simplification. The generic `unfolds`
judgment serves both operations. Running the goal tactic here would wrongly reject a hypothesis
that simplifies to `True` because that tactic requires a goal left for its following cases. -/
def unfolded (names : List Name) (a : Expr) : TermElabM (Array Expr) :=
  onGoal a do
    -- Each name read as the text's unfolding reads it (`Arta.unfoldedDefinition`): the
    -- value the scope defines under it, a `let`, or else the constant.
    let lctx ← getLCtx
    let locals := names.filterMap fun n => (lctx.findFromUserName? n).filter (·.isLet)
    let lemmas ← names.toArray.mapM fun n =>
      if locals.any (·.userName == n) then `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident)
      else `(Lean.Parser.Tactic.simpLemma| $(mkCIdent n):ident)
    let { ctx, simprocs, .. } ← Tactic.mkSimpContext (← `(tactic| simp only [$lemmas,*])) false
    let { ctx := dsimpCtx, .. } ← Tactic.mkSimpContext
      (← `(tactic| dsimp only [$lemmas,*])) false (kind := .dsimp)
    let before ← instantiateMVars (← simp a ctx simprocs).1.expr
    let unfolding : CaseUnfolding := {
      ctx := dsimpCtx, hypotheses := #[], inGoal := true, names := names.toArray, simpCtx := ctx }
    let deferred ← instantiateMVars ((← unfolding.unfold a).map (·.1) |>.getD a)
    let mentions := a.getUsedConstants.any names.contains ||
      locals.any fun d => a.containsFVar d.fvarId
    let results := (if before == deferred then #[before] else #[before, deferred]).filter
      fun result => result != a || mentions
    -- A term the definitions do not occur in, which neither simplification changes, unfolds to
    -- itself, as an unfolding everywhere leaves a goal that does not mention them
    -- (`unfoldsBeforeCheck`, whose places must each change where the text names them).
    return if results.isEmpty then #[a] else results

/-- The template of an operation's sentence, by the name `Reason.derived` gives it
(`Arta.Certify.operationReason`), the variables it replaces `__variable0, …`, its operands
`__operand0, …`, and the facts it operates on `__source0, …`; `variables` the number of variables,
each replaced by the operand of its number, and `sources` the number of facts. -/
def operationTemplate (op : Name) (variables sources : Nat) : CoreM String := do
  if op == `instantiate then
    if variables == 1 && sources == 1 then return "Taking __variable0 = __operand0 in __source0"
    throwError "`Taking x = t` replaces one variable in one source fact"
  if op == `replace then
    if variables == 0 || sources != 1 then
      throwError "`Replacing` replaces at least one variable in one source fact"
    let replacements := " and ".intercalate ((List.range variables).map fun i =>
      s!"__variable{i} with __operand{i}")
    return s!"Replacing {replacements} in __source0"
  unless variables == 0 do throwError "a library operation replaces no bound variables"
  let some entry := Arta.operationDeclaration? (← getEnv) op
    | throwError "no in-scope @[operation] declaration is named `{op}`"
  let verb := entry.phrase.capitalize
  match entry.slots with
  | .both_sides => return s!"{verb} __operand0 to both sides of __source0"
  | .from_both_sides => return s!"{verb} __operand0 from both sides of __source0"
  | .equations => return s!"{verb} these two equations"
  | .from_equations => return s!"{verb} __source0 from __source1"
  | .both_sides_by | .left => return s!"{verb} both sides of __source0 by __operand0"
  | .right => return s!"{verb} both sides of __source0 by __operand0 on the right"
  | .taking => return s!"Taking {entry.phrase} of both sides of __source0"

/-- The syntax of the operation `op`, replacing the variables named `variables`, with the
operands `operands` on the facts `sources`. Operands and already-applied/local facts
are quoted exactly. Instantiation/replacement of a named global uses its canonical identifier,
so its leading implicit parameters are inferred as in the live sentence; their authenticity is
checked separately below. Each variable retains its written name. -/
def operationSyntax (op : Name) (variables : List Name) (operands sources : List Expr) :
    TermElabM Syntax := do
  let expectedOperands ← if op == `instantiate || op == `replace then pure variables.length else do
    let some entry := Arta.operationDeclaration? (← getEnv) op
      | throwError "no in-scope @[operation] declaration is named `{op}`"
    let expectedSources := if entry.slots == .equations || entry.slots == .from_equations then 2 else 1
    unless sources.length == expectedSources do
      throwError "the operation records {sources.length} source facts, but its declaration expects {expectedSources}"
    pure (if entry.slots == .taking || expectedSources == 2 then 0 else 1)
  unless operands.length == expectedOperands do
    throwError "the operation records {operands.length} operands, but its declaration expects {expectedOperands}"
  let template ← operationTemplate op variables.length sources.length
  let text := template ++ ", we get True"
  let stx ← match Parser.runParserCategory (← getEnv) `arta_sentence text with
    | .ok stx => pure stx
    | .error e => throwError "the operation `{op}` does not parse as `{text}`: {e}"
  let quoted ← operands.toArray.mapM Elab.Term.exprToSyntax
  let references ← sources.toArray.mapM fun source => do
    if op == `instantiate || op == `replace then
      if let .const name _ := source then return (mkCIdent name).raw
    return (← Elab.Term.exprToSyntax source).raw
  let named : Array Syntax := variables.toArray.map fun x => (mkIdent x).raw
  let placeholders := (List.range variables.length).map (fun i => Name.mkSimple s!"__variable{i}") ++
    (List.range operands.length).map (fun i => Name.mkSimple s!"__operand{i}") ++
    (List.range sources.length).map (fun i => Name.mkSimple s!"__source{i}")
  let substitutes := named ++ quoted.map (·.raw) ++ references
  stx[0].replaceM fun s =>
    pure <| if s.isIdent then
      (placeholders.idxOf? s.getId).bind fun i => substitutes[i]?
    else none

/-- `e` without a type hint, `@id τ e`, the form an equation once unfolded is operated on in. -/
def withoutHint (e : Expr) : Expr :=
  if e.isAppOfArity ``id 2 then e.appArg! else e

/-- A solved application of exactly this kernel declaration's complete leading implicit
prefix. No explicit binder can be supplied or discarded. The environment supplies binder kinds;
the replay supplies arguments, independently of the claimed result and proof. -/
def implicitInstanceOf (name : Name) (actual : Expr) : MetaM Bool := do
  if actual.hasMVar then return false
  let .const head _ := actual.getAppFn | return false
  unless head == name do return false
  let mut type ← inferType actual.getAppFn
  for arg in actual.getAppArgs do
    let .forallE _ _ body info ← whnfD type | return false
    if info == .default then return false
    type := body.instantiate1 arg
  if let .forallE _ _ _ info ← whnfD type then
    unless info == .default do return false
  Meta.check actual
  return true

/-- `derives Γ op variables operands sources fact proof`, by ArtaReader's `derive` on the operation's
syntax, its variables by name: the facts it operates on are `sources` (or, for `these two
equations`, the latest two, which must be them), and the fact and its proof it derives are `fact`
and `proof`, erased equal, or as the validator compares them (`walkOperation`: the fact up to
reducible unfolding, the proof up to definitional equality). -/
def derives (inputs : Inputs) (scope : Scope) (op : Name) (variables : List Name)
    (operands sources : List Term) (fact proof : Term) : TermElabM Unit := do
  if op == `Arta.Rule.eachChoice then
    let [pointwise] := operands
      | throwError "pointwise choice has exactly its written existence statement as operand"
    let [source] := sources
      | throwError "pointwise choice has exactly its written justification as source"
    unless variables.isEmpty do throwError "pointwise choice replaces no named variables"
    scope.run do
      let statement ← termIn inputs scope pointwise
      let source ← termIn inputs scope source
      unless ← isDefEq (← inferType source) statement do
        throwError "the pointwise choice's source does not prove its written statement"
      let (actual, _, _) ← Arta.eachChoiceOf source
      let target ← termIn inputs scope fact
      unless ← isDefEq (← inferType actual) target do
        throwError "pointwise choice derives a different function-existence statement"
      let .ok erased := eraseShared scope.numbering (← instantiateMVars actual)
        | throwError "the pointwise choice proof cannot be erased in its context"
      unless sameUpToBinderNames erased proof do
        throwError "the pointwise choice differs structurally from the kernel's proof"
    return
  if op == `Arta.Claims.contradiction then
    unless variables.isEmpty && sources.isEmpty && !operands.isEmpty && fact == .falsity do
      throwError "a cited contradiction needs opponents, no variables or sources, and concludes False"
    let opponents ← (operands.toArray.mapM (termIn inputs scope) : MetaM (Array Expr))
    scope.run do
      let facts := (← getLCtx).decls.toArray.filterMap id
      let some claimed ← facts.reverse.findM? (fun entry =>
          if entry.isImplementationDetail then pure false else isProp entry.type)
        | throwError "a cited contradiction has no latest claim"
      let goal ← mkFreshExprSyntheticOpaqueMVar (mkConst ``False)
      let cited ← opponents.mapM Elab.Term.exprToSyntax
      let replay : Tactic.TacticM Unit := do
        unless ← Arta.contradictWith goal.mvarId! claimed.fvarId (cited.map (·.raw)) do
          throwError "the cited opponents do not contradict the latest claim"
      discard <| (replay { elaborator := .anonymous, recover := false }).run' { goals := [goal.mvarId!] }
      let actual ← instantiateMVars goal
      if actual.hasMVar || actual.hasSorry then throwError "the cited contradiction leaves its proof open"
      let forbidden ← Prerequisites.refusalsIn actual
      unless forbidden.isEmpty do
        throwError (← Prerequisites.unpermittedMessage "the cited contradiction" forbidden)
      let .ok erased := eraseShared scope.numbering actual
        | throwError "the cited contradiction cannot be erased in its context"
      unless sameUpToBinderNames erased proof do
        throwError "the cited contradiction differs structurally from the kernel's proof"
    return
  if op == `Arta.Claims.closing then
    unless variables.isEmpty && sources.isEmpty do
      throwError "a closing operation has no variables or source facts"
    let [claim, goal] := operands |
      throwError "a closing operation has exactly a claim and a goal"
    unless fact == .arrow claim goal do
      throwError "the closing fact is not the claimed implication"
    let eclaim ← termIn inputs scope claim
    let egoal ← termIn inputs scope goal
    -- Every place of the text that says this, by this step: the claim does not say which place it is of. Two
    -- goals that differ only in their letters are one goal here, and the step tells them apart. Where it does not,
    -- it must be the step for the letters of each.
    let places := inputs.completed.filter fun place =>
      sameUpToBinderNames place.claim claim && sameUpToBinderNames place.goal goal &&
        sameUpToBinderNames place.glue proof
    if places.isEmpty then throwError "the text does not say of this claim that it is the goal"
    for { written, names, .. } in places do
      let .ok written := written
        | throwError "the goal cannot be read here as the text writes it"
      let ewritten ← termIn inputs scope written
      let lctx := scope.fvars.foldl (init := scope.lctx) fun lctx x =>
        match scope.numbering[x.fvarId!]?.bind (names[·]?) with
        | some name => lctx.setUserName x.fvarId! name
        | none => lctx
      withLCtx lctx scope.localInstances do
        unless ← withTransparency .all (isDefEq ewritten egoal) do
          throwError "the goal that the text writes is not the goal"
        let some bridge ← Arta.closingWith? eclaim (.of egoal ewritten)
          | throwError "the claim does not supply the goal's witnesses and missing facts"
        let .ok actual := eraseShared scope.numbering (← instantiateMVars bridge)
          | throwError "the recomputed closing bridge cannot be erased in its context"
        unless sameUpToBinderNames actual proof do
          throwError "the closing bridge differs structurally from the kernel's proof"
    return
  if op == `Arta.Backward.extensionality || op == `Arta.Backward.definition then
    let byDefinition := op == `Arta.Backward.definition
    let description := if byDefinition then "definition" else "extensionality"
    unless variables.isEmpty && sources.isEmpty do
      throwError "a backward {description} operation has no variables or source facts"
    let [claim, goal] := operands |
      throwError "a backward {description} operation has exactly a claim and a goal"
    unless fact == .arrow claim goal do
      throwError "the backward {description} fact is not the claimed implication"
    let eclaim ← termIn inputs scope claim
    let egoal ← termIn inputs scope goal
    scope.run do
      let bridge ← Elab.Term.withoutErrToSorry <|
        Arta.backwardReduction Syntax.missing
          (if byDefinition then .definition else .extensionality) eclaim egoal
      let .ok actual := eraseShared scope.numbering (← instantiateMVars bridge)
        | throwError "the recomputed {description} bridge cannot be erased in its context"
      unless sameUpToBinderNames actual proof do
        throwError "the backward {description} bridge differs structurally from the claim's proof"
    return
  let operands ← (operands.mapM (termIn inputs scope) : MetaM (List Expr))
  let sourceExprs ← (sources.mapM (termIn inputs scope) : MetaM (List Expr))
  let efact ← termIn inputs scope fact
  let eproof ← termIn inputs scope proof
  scope.run do
    let derived ← Elab.Term.withoutErrToSorry <|
      derive (← operationSyntax op variables operands sourceExprs)
    unless derived.operationName == op do
      throwError "the source selects operation declaration {derived.operationName}, not {op}"
    let used ← derived.sources.toList.mapM fun s => instantiateMVars (withoutHint s)
    unless used.length == sources.length do
      throwError "the operation operates on {used.length} facts, not {sources.length}"
    for (u, s) in used.zip sources do
      if ← erasesTo scope u s then continue
      if op == `instantiate || op == `replace then
        if let .ref (.const name) := s then
          if ← implicitInstanceOf name u then continue
      requireErasesTo scope "the operation operates on" u s
    let dfact ← instantiateMVars derived.fact
    let dproof ← instantiateMVars derived.proof
    unless ← erasesTo scope dfact fact <||> withReducible (isDefEq dfact efact) do
      throwError "the operation derives{indentExpr dfact}\nnot{indentExpr efact}"
    unless ← erasesTo scope dproof proof <||> isDefEq dproof eproof do
      throwError "the operation derives its fact by{indentExpr dproof}\nnot by{indentExpr eproof}"

/-- The native facts selected by the source's implicit-reference words, in source order. -/
def selectedOperationFacts (selection : LatestSelection) (count : Nat) : TermElabM (Array Expr) := do
  if count == 0 then return #[]
  unless selection == .equations || count == 1 do
    throwError "this implicit reference selects one fact"
  match selection with
  | .equations => return (← Arta.latestEquations count).map (·.toExpr)
  | .about x => return #[← Arta.latestFactAbout Syntax.missing x]
  | .equation | .inequality | .relation =>
    let some fact ← Arta.latestRelation (selection == .inequality) (either := selection == .relation)
      | throwError "the text's latest relation does not exist"
    return #[fact.toExpr]

/-- Recompute the exact selected identities in the independently reconstructed scope. A later
fact cannot be skipped or an older proof of the same proposition substituted. -/
def latestEquations (inputs : Inputs) (Γ : Context) (ids : List Nat)
    (selection : LatestSelection := .equations) : TermElabM Unit := do
  let scope ← scopeOf inputs Γ
  let actual ← scope.run do
    (← selectedOperationFacts selection ids.length).toList.mapM fun proof =>
      match scope.numbering[proof.fvarId!]? with
      | some id => pure id
      | none => throwError "the selected fact is outside the certified context"
  unless actual == ids do
    throwError "the selected fact IDs are {actual}, not {ids}"

/-- `isProp Γ τ`: `τ` is a proposition, by Lean's type inference, its sort determined. -/
def isPropClaim (e : Expr) : MetaM Unit := do
  let sort ← instantiateMVars (← whnfD (← inferType e))
  let .sort level := sort | throwError "{e} is not a type: its type is{indentExpr sort}"
  if level.hasMVar then
    throwError "whether{indentExpr e}\nis a proposition is undetermined: its sort is{indentExpr sort}"
  unless ← Meta.isProp e do throwError "{e} is not a proposition: its sort is{indentExpr sort}"

/-- A recomputed claim, by the elaborator's own function in its context (see the module's
docstring). -/
def recompute (inputs : Inputs) : TrustedClaim → TermElabM Unit
  | .eliminator Γ target induction name => do
    let scope ← scopeOf inputs Γ
    let e ← termIn inputs scope target
    let chosen ← scope.run (Cases.eliminatorFor e induction)
    unless chosen == name do throwError "ArtaReader applies `{chosen}`, not `{name}`"
  | .recursor _ r k name => do
    let some (.recInfo info) := (← getEnv).find? r | throwError "`{r}` is not a recursor"
    let recursors ← Cases.blockRecursors info
    unless recursors[k]? == some name do
      throwError "the recursor of `{r}`'s block for its motive {k} is \
        `{recursors[k]?.getD .anonymous}`, not `{name}`"
  | .unfolds Γ names a b => do
    let scope ← scopeOf inputs Γ
    let ea ← termIn inputs scope a
    let results ← scope.run (unfolded names ea)
    scope.run do
      -- The names of bound variables say nothing here: the letters of a goal are the text's
      -- (`Inputs.completed`).
      let unfolds (result : Expr) : MetaM Bool := do
        match eraseShared scope.numbering (← instantiateMVars result) with
        | .ok erased => return sameUpToBinderNames erased b
        | .error _ => return false
      unless ← results.anyM (unfolds ·) do
        let alternatives := MessageData.joinSep (results.toList.map indentExpr) "\nor"
        throwError "unfolding {names} gives{alternatives}\nnot the claim's{← shown scope b}"
  | .given Γ p => do
    let scope ← scopeOf inputs Γ
    let ep ← termIn inputs scope p
    if (← scope.run (knownByStructure? ep)).isNone then
      throwError "the context gives no instance or field stating{indentExpr ep}"
  | .derives Γ op variables operands sources fact proof => do
    let scope ← scopeOf inputs Γ
    derives inputs scope op variables operands sources fact proof
  | .latestEquations Γ ids selection => latestEquations inputs Γ ids selection
  | .isProp Γ τ => do
    let scope ← scopeOf inputs Γ
    let e ← termIn inputs scope τ
    scope.run (isPropClaim e)
  | .implication Γ p q => do
    let scope ← scopeOf inputs Γ
    let ep ← termIn inputs scope p
    let eq ← termIn inputs scope q
    let edges ← scope.run (Conditions.implications #[ep, eq])
    unless edges.any fun (i, j, _) => i == 0 && j == 1 do
      throwError "no fact gives{indentExpr ep}\n⇒{indentExpr eq}"
  | .fields Γ result conjunction => do
    let scope ← scopeOf inputs Γ
    let e ← termIn inputs scope result
    let some (c, _) ← scope.run (structureAsConjunction? e)
      | throwError "{e} is not a structure of propositions"
    scope.run (requireErasesTo scope "its fields' conjunction" c conjunction)
  | .premises Γ result conjunction => do
    let scope ← scopeOf inputs Γ
    let e ← termIn inputs scope result
    let proposed ← termIn inputs scope conjunction
    unless ← scope.run (ProofParts.checkConjunction e proposed) do
      throwError "the conjunction does not partition the declared introduction premises"
  | claim => throwError "the claim is not recomputed: {repr claim}"

/-! ## Discharging -/

/-- Discharge one assertion: its claim, by its discharger, which must be its kind's
(`Assertion.wellFormed`). Leaves no trace: the environment, the metavariables, and the messages
are as they were. -/
def discharge (inputs : Inputs) (a : Assertion) : MetaM (Except String Unit) :=
  withoutModifyingState do
    let run : TermElabM Unit := do
      unless a.wellFormed do
        throwError "the claim is asserted with another kind's discharger: {repr a.discharger}"
      match a.claim, a.discharger with
      | .conv Γ x y, .kernel t | .convWithin _ Γ x y, .kernel t => conv inputs Γ x y t
      | .evident Γ p, .inspection named => evident inputs Γ p named
      | claim, _ => recompute inputs claim
    -- Keep runtime failures out of rejected-claim feedback, including the kernel's own limits.
    tryCatchRuntimeEx
      (do (Elab.Term.withoutErrToSorry run).run'; return .ok ())
      fun error => do
        if isResourceFailure error then throw error
        return .error (← error.toMessageData.toString)

/-- Discharge each assertion, in order, each with its verdict: `.ok ()` if it holds, or why not.
The checker returns claims; the certificate asserts each with its discharger, which carries what a
claim does not, the transparency of a comparison and the attempt of an evident step. -/
def dischargeAll (inputs : Inputs) (assertions : List Assertion) :
    MetaM (List (TrustedClaim × Except String Unit)) :=
  assertions.mapM fun a => return (a.claim, ← discharge inputs a)

end Arta.Certify.Discharge

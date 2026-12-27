import Lean
import ArtaReader.Budget
import ArtaReader.Rules
import ArtaReader.Cases
import ArtaReader.Accounted
import ArtaReader.Certify.Erase
import ArtaSemantics.Embed

/-!
# Extracting a proof's skeleton

The skeleton a ArtaReader proof's kernel term is built from (arta-semantics' `Skeleton`), read
off the term with its frame (`ProofFrame`), what of the term the skeleton does not record. This
half of the extraction is not trusted: it may read the term however it needs to, through the structure Lean's tactics
build around a rule's premises, and its result counts only if the skeleton denotes exactly the
erased term (`ArtaSemantics.Skeleton.denotes`, `Arta.Certify.check`). Certification also
independently replays declaration metadata, including constructor values for structural branches,
against the actual kernel source and declaration environment (`Metadata`). Denotation alone does not
authenticate that metadata. A producer error must fail these checks before acceptance.

It reads each rule of `ArtaReader/Rules.lean` that a skeleton node stands for, through the glue
Lean's tactics build around a rule's premises: an eliminator's application, `obtain` (the value it names
before the cases of an expression the skeleton's, `Skeleton.obtain`), casts,
`subst`'s transport, the unification a case analysis performs between a case's binders, `Or.elim`,
Mathlib's `wlog`. It reports each binder's name as Lean gives it, which the check confirms. It
refuses, saying why:
- a statement or a justification that names a variable a tactic bound for itself, which a
  skeleton's binders cannot record;
- a direction of an equivalence that binds no hypothesis and closes no goal;
- a rule's application inside a term it does not read.
-/

namespace Arta.Certify

open Lean hiding Term
open Meta hiding SplitKind
open ArtaSemantics (Term Skeleton Branch Bind SplitKind ProofFrame)

/-- A node the extraction read: its skeleton and its frame. -/
structure Node where
  skeleton : Skeleton
  frame : ProofFrame
  deriving Inhabited

/-- Where the extraction is in the term. -/
structure Scope where
  /-- The context's variables, by number: the statement's, then those the skeleton binds. -/
  levels : Array FVarId := #[]
  /-- Their numbering. -/
  numbering : Numbering := {}
  /-- The variables the glue binds, outermost first, which no field of the skeleton names. -/
  glue : Array FVarId := #[]

/-- A node read, with where it was read: the subterm, the context's variables then, and the glue
in scope. What diagnoses a failed check, node by node. -/
structure Read where
  node : Node
  source : Expr
  levels : Array FVarId
  glue : Array FVarId
  lctx : LocalContext
  localInstances : LocalInstances

/-- The extraction: in a scope, recording each node read. -/
abbrev ExtractM := ReaderT Scope (StateRefT (Array Read) MetaM)

/-- Whether `c` is a rule of ArtaReader that a skeleton reads, except proof-level wrappers: `Rule.restated` marks a restated hypothesis's proof, and
`Rule.eachChoice` is the independently rechecked pointwise choice derivation. -/
def isStructuralRule (c : Name) : Bool :=
  (`Arta.Rule).isPrefixOf c && c != ``Rule.restated && c != ``Rule.eachChoice

/-- Whether `e` applies a rule a skeleton reads anywhere. -/
def mentionsRules (e : Expr) : Bool :=
  (e.find? fun x => x.isConst && isStructuralRule x.constName!).isSome

/-- The rule `e` applies and its arguments, if it applies one. -/
def ruleApp? (e : Expr) : Option (Name × Array Expr) :=
  match e.getAppFn with
  | .const c _ => if (`Arta.Rule).isPrefixOf c then some (c, e.getAppArgs) else none
  | _ => none

/-- Fail, saying what the extraction does not read. -/
def refuse {α : Type} (what : MessageData) : ExtractM α := throwError what

/-- `e`, a statement or a justification the skeleton records: erased, closed in the context. -/
def field (e : Expr) : ExtractM Term := do
  let s ← read
  let e ← instantiateMVars e
  if e.hasAnyFVar s.glue.contains then
    refuse m!"a statement of the proof names a variable a tactic bound for itself:{indentExpr e}"
  match eraseShared s.numbering e with
  | .ok t => return t
  | .error why => refuse m!"{why}:{indentExpr e}"

/-- `e`, a datum of the frame: erased, the glue's variables in scope the bound variables of the
glue's binders. -/
def datum (e : Expr) : ExtractM Term := do
  let s ← read
  let e := (← instantiateMVars e).abstract (s.glue.map mkFVar)
  match eraseShared s.numbering e with
  | .ok t => return t
  | .error why => refuse m!"{why}:{indentExpr e}"

/-- Run `k` with `x : t`, a variable the skeleton binds, the context's next. -/
def withLevel {α : Type} (n : Name) (bi : BinderInfo) (t : Expr) (k : Expr → ExtractM α) :
    ExtractM α :=
  withLocalDecl n bi t fun x => withReader (fun s =>
    { s with levels := s.levels.push x.fvarId!,
             numbering := s.numbering.insert x.fvarId! s.levels.size }) (k x)

/-- Run `k` with `x := v`, a definition the skeleton binds, the context's next variable. -/
def withLevelLet {α : Type} (n : Name) (t v : Expr) (k : Expr → ExtractM α) : ExtractM α :=
  withLetDecl n t v fun x => withReader (fun s =>
    { s with levels := s.levels.push x.fvarId!,
             numbering := s.numbering.insert x.fvarId! s.levels.size }) (k x)

/-- Run `k` with a variable a tactic binds for itself, in glue. -/
def withGlue {m : Type → Type} [Monad m] [MonadControlT MetaM m] [MonadWithReaderOf Scope m]
    {α : Type} (n : Name) (bi : BinderInfo) (t : Expr) (k : Expr → m α) : m α :=
  withLocalDecl n bi t fun x => withReader (fun s => { s with glue := s.glue.push x.fvarId! }) (k x)

/-- Run `k` with a definition a tactic makes for itself, in glue. -/
def withGlueLet {m : Type → Type} [Monad m] [MonadControlT MetaM m] [MonadWithReaderOf Scope m]
    {α : Type} (n : Name) (t v : Expr) (k : Expr → m α) : m α :=
  withLetDecl n t v fun x => withReader (fun s => { s with glue := s.glue.push x.fvarId! }) (k x)

/-- Run `k` on the body of `e`, a function, with its variable the context's next. -/
def underBinder {α : Type} (what : String) (e : Expr) (k : Expr → Expr → ExtractM α) :
    ExtractM α := do
  match e.consumeMData with
  | .lam n t b bi => withLevel n bi t fun x => k x (b.instantiate1 x)
  | e => refuse m!"{what} is not a function, as its rule's premise is:{indentExpr e}"

/-- A motive `p` at `x`, as the rule's premise states it (`Term.appliedTo`): a function's body
at `x`, or the application of an η-reduced one. -/
def applied (p x : Expr) : Expr :=
  match p.consumeMData with
  | .lam _ _ b _ => b.instantiate1 x
  | p => mkApp p x

/-- The name and the type the function `e` binds its variable at, for the frame. -/
def binderOf (what : String) (e : Expr) : ExtractM (Name × Term) := do
  match e.consumeMData with
  | .lam n t _ _ => return (n, ← datum t)
  | e => refuse m!"{what} is not a function, as its rule's premise is:{indentExpr e}"

/-- A frame of data, binder names, and parts, from binders given as name and type. -/
def frameOf (data : List Term) (binders : List (Name × Term)) (parts : List ProofFrame) :
    ProofFrame :=
  .mk (data ++ binders.map (·.2)) (binders.map (·.1)) parts

/-- A frame of data and parts, naming no binder. -/
def nodeFrame (data : List Term) (parts : List ProofFrame) : ProofFrame := .mk data [] parts

/-- A rule's name without its namespace, for messages. -/
def ruleName (c : Name) : String := (c.replacePrefix `Arta.Rule .anonymous).toString

/-! ## Glue -/

/-- Glue: the term `e`, Lean's tactics' structure around the parts of a node, with a hole where
`classify` finds a part, numbered as it says, `part` reading each part where it is (its first
occurrence; a later one is assumed the same, which the check confirms). Everything else is data,
the glue's own binders bound in it. -/
partial def glueOf {α : Type} (e : Expr) (classify : Expr → ExtractM (Option Nat))
    (part : Nat → Expr → ExtractM α) : StateT (Array (Nat × α)) ExtractM Term := do
  let e := e.consumeMData
  if let some i ← classify e then
    unless (← get).any (·.1 == i) do
      let result ← part i e
      modify (·.push (i, result))
    return Term.hole i
  match e with
  | .lam n t b bi =>
    let t' ← datum t
    let b' ← withGlue n bi t fun x => glueOf (b.instantiate1 x) classify part
    return .lam n t' b'
  | .forallE n t b bi =>
    let t' ← datum t
    let b' ← withGlue n bi t fun x => glueOf (b.instantiate1 x) classify part
    return .pi n t' b'
  | .letE n t v b _ =>
    let t' ← datum t
    let v' ← glueOf v classify part
    let b' ← withGlueLet n t v fun x => glueOf (b.instantiate1 x) classify part
    return .letE n t' v' b'
  | .app f a => return .app (← glueOf f classify part) (← glueOf a classify part)
  | .proj s i x => return .proj s i (← glueOf x classify part)
  | e => datum e

/-- The glue of `e` and its parts, found by `classify`, in order of their numbers. -/
def glue {α : Type} (what : String) (e : Expr) (count : Nat)
    (classify : Expr → ExtractM (Option Nat)) (part : Nat → Expr → ExtractM α) :
    ExtractM (Term × Array α) := do
  let (t, parts) ← (glueOf e classify part).run #[]
  let parts := parts.qsort (·.1 < ·.1)
  unless parts.map (·.1) == (Array.range count) do
    refuse m!"{what}: the proof's structure around its parts is not one the extraction reads \
      (found the parts {parts.map (·.1)} of {count}):{indentExpr e}"
  return (t, parts.map (·.2))

/-- Whether `e` is `fun … => r …`, a telescope of functions around the rule `r`. -/
partial def telescopeOf? (r : Name) (e : Expr) : Bool :=
  match e.consumeMData with
  | .lam _ _ b _ | .letE _ _ _ b _ => telescopeOf? r b
  | e => e.isAppOf r

/-- The case number `Rule.case` records, if `e` is a case: `fun … => Rule.case k …`. -/
partial def caseNumber? (e : Expr) : Option Nat :=
  match e.consumeMData with
  | .lam _ _ b _ | .letE _ _ _ b _ => caseNumber? b
  | e => if e.isAppOfArity ``Rule.case 3 then (e.getArg! 0).nat? else none

/-! ## Nodes -/

/-- The kind of a skeleton's node, for the corpus table. -/
def _root_.ArtaSemantics.Skeleton.kind : Skeleton → String
  | .prepared .. => "prepared"
  | .leaf .. => "leaf" | .note .. => "note" | .closes .. => "closes"
  | .closesSymm .. => "closesSymm" | .closesWith .. => "closesWith"
  | .contradiction .. => "contradiction" | .suffices .. => "suffices"
  | .choose .. => "choose" | .define .. => "define" | .defineFact .. => "defineFact"
  | .defineBy .. => "defineBy" | .defineUnique .. => "defineUnique" | .take .. => "take"
  | .let .. => "let" | .letSuch .. => "letSuch" | .letSuchDep .. => "letSuchDep"
  | .suppose .. => "suppose"
  | .supposeDep .. => "supposeDep"
  | .supposeContrary .. => "supposeContrary" | .byContradiction .. => "byContradiction"
  | .iff .. => "iff" | .casesOf .. => "casesOf" | .parts .. => "parts" | .remains .. => "remains"
  | .restate .. => "restate" | .substitution .. => "substitution" | .chain .. => "chain"
  | .split kind .. => match kind with
    | .induction => "split.induction" | .inductionAt => "split.inductionAt"
    | .cases => "split.cases" | .inversion => "split.inversion"
    | .computation => "split.computation" | .simultaneous _ => "split.simultaneous"
    | .simultaneousParts _ _ => "split.simultaneousParts"
    | .disjunction => "split.disjunction"
  | .disjunction .. => "disjunction" | .unfolding .. => "unfolding" | .under .. => "under"
  | .omitted => "omitted" | .wlog .. => "wlog" | .takeBounded .. => "takeBounded"
  | .iffConverse .. => "iffConverse" | .asConjunction .. => "asConjunction"
  | .similarly .. => "similarly" | .statedMotive .. => "statedMotive" | .implied .. => "implied"
  | .conditions .. => "conditions" | .obtain .. => "obtain" | .because .. => "because"

/-- The proofs a node is made of, in order. -/
def _root_.ArtaSemantics.Skeleton.subproofs : Skeleton → List Skeleton
  | .leaf _ | .omitted => []
  | .prepared _ body => [body]
  | .note _ _ p r | .contradiction _ _ p r | .suffices _ _ p r
  | .choose _ _ _ p r | .iff _ _ p r | .casesOf _ _ p r | .parts _ _ p r
  | .defineUnique _ _ _ _ p r | .wlog _ _ p _ r _ => [p, r]
  | .closes _ _ p | .closesSymm _ _ p | .closesWith _ _ _ p | .define _ _ _ p | .defineFact _ _ _ p
  | .let _ _ p | .letSuch _ _ _ p | .letSuchDep _ _ _ p | .suppose _ _ p | .supposeDep _ _ p
  | .supposeContrary _ p
  | .byContradiction _ p
  | .remains _ _ _ p | .restate _ _ p | .unfolding _ _ _ _ p | .under _ p | .obtain _ _ p
  | .because _ _ p => [p]
  | .defineBy _ _ _ _ none p => [p]
  | .defineBy _ _ _ _ (some (_, q)) p => [p, q]
  | .take _ _ p none => [p]
  | .take _ _ p (some (_, q)) => [p, q]
  | .substitution _ _ _ h _ _ _ p _ => [h, p]
  | .takeBounded _ _ _ b p none => [b, p]
  | .takeBounded _ _ _ b p (some (_, q)) => [b, p, q]
  | .iffConverse _ _ p r => [p, r]
  | .asConjunction _ _ _ p | .similarly _ _ p | .implied _ _ _ p | .conditions _ _ p => [p]
  | .statedMotive _ _ _ _ _ first _ _ step _ finish => [first, step, finish]
  | .chain links => links.map (·.2)
  | .split _ _ _ _ branches => branches.map fun | .mk _ _ _ b => b
  | .disjunction _ p branches => p :: branches.map fun | .mk _ _ _ b => b

/-- `s` with `f` applied to each of the proofs it is made of (`subproofs`). -/
def _root_.ArtaSemantics.Skeleton.mapParts (f : Skeleton → Skeleton) : Skeleton → Skeleton
  | .leaf t => .leaf t
  | .prepared proofs body => .prepared proofs (f body)
  | .omitted => .omitted
  | .note c g p r => .note c g (f p) (f r)
  | .contradiction c g p a => .contradiction c g (f p) (f a)
  | .suffices c g p b => .suffices c g (f p) (f b)
  | .choose d p g w r => .choose d p g (f w) (f r)
  | .iff p q a b => .iff p q (f a) (f b)
  | .iffConverse p q a b => .iffConverse p q (f a) (f b)
  | .casesOf p g o b => .casesOf p g (f o) (f b)
  | .parts a b p r => .parts a b (f p) (f r)
  | .defineUnique t s u p w b => .defineUnique t s u p (f w) (f b)
  | .wlog s g r bs b routes => .wlog s g (f r) bs (f b) routes
  | .closes c g p => .closes c g (f p)
  | .closesSymm c g p => .closesSymm c g (f p)
  | .closesWith c g glue p => .closesWith c g glue (f p)
  | .define t v i b => .define t v i (f b)
  | .defineFact s j i b => .defineFact s j i (f b)
  | .let t g b => .let t g (f b)
  | .letSuch t p g b => .letSuch t p g (f b)
  | .letSuchDep t p g b => .letSuchDep t p g (f b)
  | .suppose h c b => .suppose h c (f b)
  | .supposeDep h g b => .supposeDep h g (f b)
  | .supposeContrary h b => .supposeContrary h (f b)
  | .byContradiction g b => .byContradiction g (f b)
  | .remains k r x b => .remains k r x (f b)
  | .restate s g b => .restate s g (f b)
  | .unfolding g u e r b => .unfolding g u e r (f b)
  | .under bs b => .under bs (f b)
  | .obtain v e b => .obtain v e (f b)
  | .because r j b => .because r j (f b)
  | .defineBy t s p v o b => .defineBy t s p v (o.map fun (q, j) => (q, f j)) (f b)
  | .take v i b u => .take v i (f b) (u.map fun (q, j) => (q, f j))
  | .substitution t x e h erased restated g p routes =>
    .substitution t x e (f h) erased restated g (f p) routes
  | .takeBounded v b i bp body u =>
    .takeBounded v b i (f bp) (f body) (u.map fun (q, j) => (q, f j))
  | .asConjunction r c b p => .asConjunction r c b (f p)
  | .similarly ls t p => .similarly ls t (f p)
  | .implied l s c p => .implied l s c (f p)
  | .conditions e l p => .conditions e l (f p)
  | .statedMotive start last state fb fg first sb sg step ff finish =>
    .statedMotive start last state fb fg (f first) sb sg (f step) ff (f finish)
  | .chain links => .chain (links.map fun (s, p) => (s, f p))
  | .split k e t erased branches =>
    .split k e t erased (branches.map fun | .mk c bs g b => .mk c bs g (f b))
  | .disjunction s p branches =>
    .disjunction s (f p) (branches.map fun | .mk c bs g b => .mk c bs g (f b))

/-- Each node of `s`, `s` first, then its parts in order. -/
partial def _root_.ArtaSemantics.Skeleton.nodes (s : Skeleton) : List Skeleton :=
  s :: (s.subproofs.flatMap ArtaSemantics.Skeleton.nodes)

/-- What strong induction's application gives, for its node once the glue around it is known. -/
structure StrongInduction where
  motive : Term
  value : Term
  post : List Term
  erased : List Nat
  target : Term
  branch : Branch
  frame : ProofFrame

/-- Strong induction's node, `glue` around its application. -/
def StrongInduction.node (s : StrongInduction) (next : Nat) (glue : Term) : Node :=
  let routes := (ArtaSemantics.strongInductionRoutes next glue s.post s.branch).getD []
  ⟨.split .induction ``Rule.induction s.target
      { erased := s.erased, inductionValue? := ArtaSemantics.strongInductionValue glue s.value,
        routes, arity? := if routes.isEmpty then none else some 3 }
      [s.branch],
    nodeFrame [glue, s.motive, s.value] [nodeFrame s.post [], s.frame]⟩

/-- A binder as a branch records it, of the variable `x`, Lean's `fun` or `let`. -/
def bindOf (n : Name) (x : Expr) : ExtractM Bind := do
  let t ← x.fvarId!.getType
  let value? ← x.fvarId!.getValue?
  return { name := n, type := ← field t, fact := ← isProp t, inductionHypothesis := false,
           metadata := { value? := ← value?.mapM field } }

/-- The path a branch binds along (`Bind.path`): its binders, `fun`s and `let`s, counted in runs,
and the glue between them, each with one hole where the rest goes. -/
structure Path where
  /-- The segments, in order: `.natLit m` for a run of `m` binders, else glue. -/
  segments : Array Term := #[]
  /-- The binders, in order. -/
  binds : Array Bind := #[]
  /-- Their variables. -/
  binders : Array Expr := #[]

/-- The path with the binder `x`, named `n`, after it. -/
def Path.bind (p : Path) (n : Name) (x : Expr) : ExtractM Path := do
  let segments := match p.segments.back? with
    | some (.natLit m) => p.segments.pop.push (.natLit (m + 1))
    | _ => p.segments.push (.natLit 1)
  return { segments, binds := p.binds.push (← bindOf n x), binders := p.binders.push x }

/-- The argument of the application `e` in which `wanted` holds of a subterm, and the glue that is
`e` with a hole there: what a path passes through to reach its rest. -/
def throughGlue (e : Expr) (wanted : Expr → Bool) : ExtractM (Option (Term × Expr)) := do
  let fn := e.getAppFn
  let args := e.getAppArgs
  let some i := (List.range args.size).find? fun i => (args[i]!.find? wanted).isSome | return none
  let glue := Term.apps (← datum fn) ((← (args.extract 0 i).toList.mapM datum) ++
    [Term.hole 0] ++ (← (args.extract (i + 1) args.size).toList.mapM datum))
  return some (glue, args[i]!)

/-- The value of one actual kernel minor premise, read from the eliminator's declared
motive rather than from an administrative `let` in the proof. -/
partial def caseValueOf (app branch : Expr) : ExtractM (Option Term) := do
  let info ← getElimExprInfo app.getAppFn
  let rec enter (e : Expr) (leading : Array Expr) : ExtractM (Option Term) := do
    match e.consumeMData with
    | .lam n type body bi =>
      withLevel n bi type fun x => enter (body.instantiate1 x) (leading.push x)
    | .letE n type value body _ =>
      withLevelLet n type value fun x => enter (body.instantiate1 x) leading
    | e =>
      if e.isAppOfArity ``Rule.case 3 then
        let some k := (e.getArg! 0).nat? | return none
        let some alt := (← Cases.ruleInfos info)[k]? | return none
        if leading.size < alt.numFields then return none
        let actual ← Cases.altOf app k (leading.extract 0 alt.numFields)
        return some (← field actual.value)
      let some (_, rest) ← throughGlue e (·.isAppOfArity ``Rule.case 3) | return none
      enter rest leading
  enter branch #[]

/-- Actual branch order, including omitted branches, is the order of marked kernel minors. -/
def caseValuesOf (app : Expr) : ExtractM (List (Option Term)) :=
  (app.getAppArgs.toList.filter fun arg =>
    (arg.find? (·.isAppOfArity ``Rule.case 3)).isSome).mapM (caseValueOf app)

mutual

/-- Read `e` into a node, and record it. -/
partial def walk (e : Expr) : ExtractM Node := do
  let node ← walkCore e.consumeMData
  let s ← read
  let lctx ← getLCtx
  let localInstances ← getLocalInstances
  modify (·.push { node, source := e, levels := s.levels, glue := s.glue, lctx, localInstances })
  return node

/-- Read `e`. A part of the proof that no sentence gives, a case that the text leaves out for one, is refused where it is
opened (`Accounted`): in the skeleton it would be data, which the checker compares with no text. -/
partial def walkCore (e : Expr) : ExtractM Node := do
  let accounted : ExtractM Unit := do
    if let some what ← Accounted.unaccounted? e (substitutions? := none) then refuse what
  if let some (r, a) := ruleApp? e then
    -- A restated hypothesis's proof is part of the proof that uses it.
    if r == ``Rule.restated && !mentionsRules e then return ← leaf e
    accounted
    return ← walkRule e r a
  -- A justification may bind, as `set` does; only rules make a node.
  if !mentionsRules e then return ← leaf e
  match e with
  | .letE .. => walkLet e
  | .lam .. => walkUnder e #[]
  | e => do
    accounted
    walkGlued e

/-- A justification: a term no rule's application is read in. -/
partial def leaf (e : Expr) : ExtractM Node := do
  return ⟨.leaf (← field e), nodeFrame [] []⟩

/-- Read a rule's application. -/
partial def walkRule (e : Expr) (r : Name) (a : Array Expr) : ExtractM Node := do
  let arity (n : Nat) : ExtractM Unit := do
    unless a.size == n do
      refuse m!"{ruleName r} is applied to {a.size} arguments, not its {n}:{indentExpr e}"
  match r with
  | ``Rule.note => do
    arity 4
    let p ← walk a[2]!
    let binder ← binderOf "the rest of a claim" a[3]!
    let rest ← underBinder "the rest of a claim" a[3]! fun _ b => walk b
    return ⟨.note (← field a[0]!) (← field a[1]!) p.skeleton rest.skeleton,
      frameOf [] [binder] [p.frame, rest.frame]⟩
  | ``Rule.closes => do
    arity 4
    let p ← walk a[3]!
    return ⟨.closes (← field a[0]!) (← field a[1]!) p.skeleton, nodeFrame [] [p.frame]⟩
  | ``Rule.closesSymm => do
    arity 4
    let (α, x, y) := (← field a[0]!, ← field a[1]!, ← field a[2]!)
    let p ← walk a[3]!
    return ⟨.closesSymm (.eq α y x) (.eq α x y) p.skeleton, nodeFrame [] [p.frame]⟩
  | ``Rule.closesWith => do
    arity 4
    let p ← walk a[3]!
    return ⟨.closesWith (← field a[0]!) (← field a[1]!) (← field a[2]!) p.skeleton,
      nodeFrame [] [p.frame]⟩
  | ``Rule.contradiction => do
    arity 4
    let p ← walk a[2]!
    let binder ← binderOf "a contradiction's refutation" a[3]!
    let absurd ← underBinder "a contradiction's refutation" a[3]! fun _ b => walk b
    return ⟨.contradiction (← field a[0]!) (← field a[1]!) p.skeleton absurd.skeleton,
      frameOf [] [binder] [p.frame, absurd.frame]⟩
  | ``Rule.because => do
    arity 4
    let goal ← datum a[1]!
    let binder ← binderOf "the move after a reason" a[3]!
    let body ← underBinder "the move after a reason" a[3]! fun _ b => walk b
    return ⟨.because (← field a[0]!) (← field a[2]!) body.skeleton,
      frameOf [goal] [binder] [body.frame]⟩
  | ``Rule.suffices => do
    arity 4
    let reduction ← walk a[2]!
    let body ← walk a[3]!
    return ⟨.suffices (← field a[0]!) (← field a[1]!) reduction.skeleton body.skeleton,
      nodeFrame [] [reduction.frame, body.frame]⟩
  | ``Rule.eachChoice => do
    arity 4
    leaf e
  | ``Rule.choose => do
    arity 5
    let w ← walk a[3]!
    let motive ← datum a[1]!
    let xBinder ← binderOf "the rest of a choice" a[4]!
    let (property, hBinder, rest) ← underBinder "the rest of a choice" a[4]! fun x b => do
      let property ← field (applied a[1]! x)
      let hBinder ← binderOf "the rest of a choice" b
      let rest ← underBinder "the rest of a choice" b fun _ b => walk b
      return (property, hBinder, rest)
    return ⟨.choose (← field a[0]!) property (← field a[2]!) w.skeleton rest.skeleton,
      frameOf [motive] [xBinder, hBinder] [w.frame, rest.frame]⟩
  | ``Rule.defineBy => do
    arity 6
    let goal ← datum a[1]!
    let holds ← datum a[4]!
    let obligation? ← definedByObligation a[3]!
    let ob? ← obligation?.mapM fun (φ, proof) => return (← field φ, ← walk proof)
    let xBinder ← binderOf "the rest of a definition" a[5]!
    let (property, hBinder, body) ← underBinder "the rest of a definition" a[5]! fun x b => do
      return (← field (applied a[2]! x), ← binderOf "the rest of a definition" b,
        ← underBinder "the rest of a definition" b fun _ b => walk b)
    return ⟨.defineBy (← field a[0]!) (← field a[2]!) property (← field a[3]!)
        (ob?.map fun (φ, n) => (φ, n.skeleton)) body.skeleton,
      frameOf [goal, holds] [xBinder, hBinder] ([body.frame] ++ (ob?.map (·.2.frame)).toList)⟩
  | ``Rule.defineProperties => do
    arity 5
    let goal ← datum a[1]!
    let w ← walk a[3]!
    let type ← field a[0]!
    let spec ← field a[2]!
    let xBinder ← binderOf "the rest of a definition" a[4]!
    let (x, uBinder, hBinder, body) ← underBinder "the rest of a definition" a[4]! fun x b => do
      let uBinder ← binderOf "the rest of a definition" b
      underBinder "the rest of a definition" b fun _ b => do
        return (← field x, uBinder, ← binderOf "the rest of a definition" b,
          ← underBinder "the rest of a definition" b fun _ b => walk b)
    return ⟨.defineUnique type spec (ArtaSemantics.uniqueAt type spec x) (spec.appliedTo x)
        w.skeleton body.skeleton,
      frameOf [goal] [xBinder, uBinder, hBinder] [w.frame, body.frame]⟩
  | ``Rule.take => do
    arity 4
    let α ← datum a[0]!
    let motive ← datum a[1]!
    let instantiated ← field (applied a[1]! a[2]!)
    let body ← walk a[3]!
    return ⟨.take (← field a[2]!) instantiated body.skeleton none, nodeFrame [α, motive] [body.frame]⟩
  | ``Rule.takeUnique => do
    arity 5
    let α ← datum a[0]!
    let motive ← datum a[1]!
    let value ← field a[2]!
    let instantiated ← field (applied a[1]! a[2]!)
    let existence ← walk a[3]!
    let unique ← walk a[4]!
    return ⟨.take value instantiated existence.skeleton
        (some (ArtaSemantics.uniqueAt α motive value, unique.skeleton)),
      nodeFrame [α, motive] [existence.frame, unique.frame]⟩
  | ``Rule.takeBounded | ``Rule.takeUniqueBounded => do
    arity (if r == ``Rule.takeBounded then 6 else 7)
    let α ← datum a[0]!
    let boundMotive ← datum a[1]!
    let motive ← datum a[2]!
    let value ← field a[3]!
    let bound ← field (applied a[1]! a[3]!)
    let instantiated ← field (applied a[2]! a[3]!)
    let boundProof ← walk a[4]!
    let body ← walk a[5]!
    let unique? ← if r == ``Rule.takeBounded then pure none else some <$> walk a[6]!
    return ⟨.takeBounded value bound instantiated boundProof.skeleton body.skeleton
        (unique?.map fun u =>
          (ArtaSemantics.uniqueBoundedAt α boundMotive motive value, u.skeleton)),
      nodeFrame [α, boundMotive, motive]
        ([boundProof.frame, body.frame] ++ (unique?.map (·.frame)).toList)⟩
  | ``Rule.let => do
    arity 3
    let motive ← datum a[1]!
    let binder ← binderOf "the rest of `Let`" a[2]!
    let (goal, body) ← underBinder "the rest of `Let`" a[2]! fun x b => do
      return (← field (applied a[1]! x), ← walk b)
    return ⟨.let (← field a[0]!) goal body.skeleton, frameOf [motive] [binder] [body.frame]⟩
  | ``Rule.letSuch => do
    arity 4
    let propertyMotive ← datum a[1]!
    let goalMotive ← datum a[2]!
    let xBinder ← binderOf "the rest of `Let`" a[3]!
    let (property, goal, hBinder, body) ← underBinder "the rest of `Let`" a[3]! fun x b => do
      return (← field (applied a[1]! x), ← field (applied a[2]! x),
        ← binderOf "the rest of `Let`" b, ← underBinder "the rest of `Let`" b fun _ b => walk b)
    return ⟨.letSuch (← field a[0]!) property goal body.skeleton,
      frameOf [propertyMotive, goalMotive] [xBinder, hBinder] [body.frame]⟩
  | ``Rule.letSuchDep => do
    arity 4
    let propertyMotive ← datum a[1]!
    let goalMotive ← datum a[2]!
    let xBinder ← binderOf "the rest of `Let`" a[3]!
    -- The goal is the two-place motive at the variable and its hypothesis, as the rule's
    -- premise states it (`Term.appliedTo`, twice).
    let (property, hBinder, goal, body) ← underBinder "the rest of `Let`" a[3]! fun x b => do
      return (← field (applied a[1]! x), ← binderOf "the rest of `Let`" b,
        ← underBinder "the rest of `Let`" b fun h b => do
          return (← field (applied (applied a[2]! x) h), ← walk b))
    return ⟨.letSuchDep (← field a[0]!) property goal body.skeleton,
      frameOf [propertyMotive, goalMotive] [xBinder, hBinder] [body.frame]⟩
  | ``Rule.suppose => do
    arity 3
    let binder ← binderOf "the rest of a supposition" a[2]!
    let body ← underBinder "the rest of a supposition" a[2]! fun _ b => walk b
    return ⟨.suppose (← field a[0]!) (← field a[1]!) body.skeleton,
      frameOf [] [binder] [body.frame]⟩
  | ``Rule.supposeDep => do
    arity 3
    let motive ← datum a[1]!
    let binder ← binderOf "the rest of a supposition" a[2]!
    let (goal, body) ← underBinder "the rest of a supposition" a[2]! fun h b => do
      return (← field (applied a[1]! h), ← walk b)
    return ⟨.supposeDep (← field a[0]!) goal body.skeleton, frameOf [motive] [binder] [body.frame]⟩
  | ``Rule.supposeContrary => do
    arity 2
    let binder ← binderOf "the rest of a supposition" a[1]!
    let body ← underBinder "the rest of a supposition" a[1]! fun _ b => walk b
    return ⟨.supposeContrary (← field a[0]!) body.skeleton, frameOf [] [binder] [body.frame]⟩
  | ``Rule.byContradiction => do
    arity 2
    let binder ← binderOf "the rest of a supposition" a[1]!
    let body ← underBinder "the rest of a supposition" a[1]! fun _ b => walk b
    return ⟨.byContradiction (← field a[0]!) body.skeleton, frameOf [] [binder] [body.frame]⟩
  | ``Rule.iff => do
    arity 4
    -- A direction that binds its hypothesis, with `fun` or `Rule.suppose`; or none.
    let direction? (d : Expr) : ExtractM (Option (ProofFrame × Node)) := do
      if let some (``Rule.suppose, s) := ruleApp? d.consumeMData then
        if s.size == 3 then
          let (n, t) ← binderOf "a direction's supposition" s[2]!
          let body ← underBinder "a direction's supposition" s[2]! fun _ b => walk b
          return some (.mk [Term.rule "suppose", t] [n] [body.frame], body)
      match d.consumeMData with
      | .lam .. =>
        let (n, t) ← binderOf "a direction" d
        let body ← underBinder "a direction" d fun _ b => walk b
        return some (.mk [t] [n] [body.frame], body)
      | _ => return none
    let some (forwardFrame, forward) ← direction? a[2]!
      | refuse m!"the first direction of an equivalence binds no hypothesis:{indentExpr a[2]!}"
    match ← direction? a[3]! with
    | some (backwardFrame, backward) =>
      return ⟨.iff (← field a[0]!) (← field a[1]!) forward.skeleton backward.skeleton,
        nodeFrame [] [forwardFrame, backwardFrame]⟩
    | none =>
      -- The converse proved whole, as a claim of the implication proves it.
      let backward ← walk a[3]!
      return ⟨.iffConverse (← field a[0]!) (← field a[1]!) forward.skeleton backward.skeleton,
        nodeFrame [] [forwardFrame, backward.frame]⟩
  | ``Rule.cases => do
    arity 4
    let other ← walk a[2]!
    let binder ← binderOf "the case supposed" a[3]!
    let body ← underBinder "the case supposed" a[3]! fun _ b => walk b
    return ⟨.casesOf (← field a[0]!) (← field a[1]!) other.skeleton body.skeleton,
      frameOf [] [binder] [other.frame, body.frame]⟩
  | ``Rule.parts => do
    arity 4
    let first ← walk a[2]!
    let binder ← binderOf "the rest of the parts" a[3]!
    let rest ← underBinder "the rest of the parts" a[3]! fun _ b => walk b
    return ⟨.parts (← field a[0]!) (← field a[1]!) first.skeleton rest.skeleton,
      frameOf [] [binder] [first.frame, rest.frame]⟩
  | ``Rule.asConjunction => do
    arity 4
    let proof ← walk a[3]!
    return ⟨.asConjunction (← field a[0]!) (← field a[1]!) (← field a[2]!) proof.skeleton,
      nodeFrame [] [proof.frame]⟩
  | ``Rule.remainsRight => do
    arity 4
    let body ← walk a[3]!
    return ⟨.remains (← field a[0]!) (← field a[1]!) (← field a[2]!) body.skeleton,
      nodeFrame [Term.rule "remainsRight"] [body.frame]⟩
  | ``Rule.remainsLeft => do
    arity 4
    let body ← walk a[3]!
    return ⟨.remains (← field a[1]!) (← field a[0]!) (← field a[2]!) body.skeleton,
      nodeFrame [Term.rule "remainsLeft"] [body.frame]⟩
  | ``Rule.restate => do
    arity 4
    let body ← walk a[3]!
    return ⟨.restate (← field a[0]!) (← field a[1]!) body.skeleton, nodeFrame [] [body.frame]⟩
  | ``Rule.chain | ``Rule.chainMem | ``Rule.chainMemEq | ``Rule.chainMemWithin => walkChain e
  | ``Rule.substitution => do
    arity 6
    let equation ← walk a[3]!
    let before ← datum a[4]!
    let (g, parts) ← glue "a substitution" a[5]! 1
      (fun x => return if telescopeOf? ``Rule.substituted x then some 0 else none)
      fun _ x => restating ``Rule.substituted x
    let some (restated, goal, proof) := parts[0]? | refuse "a substitution has no continuation"
    -- A hypothesis the proof goes on using as it is, Lean's `subst` kept: as the elaborator
    -- has it, its statement does not mention the variable (`Validate.substitutedContext`).
    let continuation := (a[5]!.find? (·.isAppOfArity ``Rule.substituted 2)).getD a[5]!
    let erased ← erasedWith #[a[1]!, a[3]!] (kept := continuation.containsFVar)
    return ⟨.substitution (← field a[0]!) (← field a[1]!) (← field a[2]!) equation.skeleton erased
        restated goal proof.skeleton
        (ArtaSemantics.substitutionRoutes (← read).levels.size g restated),
      nodeFrame [before, g] [equation.frame, proof.frame]⟩
  | ``Rule.unfolding => do
    arity 2
    let (g, parts) ← glue "an unfolding" a[1]! 1
      (fun x => return if telescopeOf? ``Rule.unfolded x then some 0 else none)
      fun _ x => restating ``Rule.unfolded x
    let some (restated, unfolded, body) := parts[0]? | refuse "an unfolding has no continuation"
    let scope ← read
    -- The hypothesis each restatement replaces, in order: the latest of the context by its name,
    -- as the text names it, not one an older scope shadows, as an induction's case does the
    -- statement's (`Matches.unfoldingCases`).
    let erased ← restated.filterMapM fun b => do
      let latest? ← scope.levels.reverse.findM? fun x => do
        return (← x.getUserName).eraseMacroScopes == b.name.eraseMacroScopes
      return latest?.bind (scope.numbering[·]?)
    return ⟨.unfolding (← field a[0]!) unfolded erased restated body.skeleton,
      nodeFrame [g] [body.frame]⟩
  | ``Rule.structural | ``Rule.structuralAt | ``Rule.casesOf | ``Rule.inversion
  | ``Rule.computation | ``Rule.simultaneous => do
    arity 4
    walkSplit r a
  | ``Rule.simultaneousParts => do
    arity 2
    walkParts a
  | ``Rule.induction => do
    unless a.size ≥ 3 do refuse m!"`Rule.induction` is applied to too few arguments"
    return (← strongParts e).node (← read).levels.size (Term.hole 0)
  | ``Rule.disjunctionCases => do
    arity 4
    walkDisjunction a
  | ``Rule.statedMotive => do
    arity 7
    walkStatedMotive a
  | ``Rule.implied => do
    arity 5
    let (some supposed, some concluded) := (a[1]!.nat?, a[2]!.nat?)
      | refuse m!"`Rule.implied` numbers its conditions otherwise than by numerals"
    let proof ← walk a[4]!
    return ⟨.implied (← field a[0]!) supposed concluded proof.skeleton,
      nodeFrame [← datum a[3]!] [proof.frame]⟩
  | ``Rule.equivalent | ``Rule.implications => do
    arity 2
    let proof ← walk a[1]!
    return ⟨.conditions (r == ``Rule.equivalent) (← field a[0]!) proof.skeleton,
      nodeFrame [] [proof.frame]⟩
  | ``Rule.omitted => do
    arity 2
    return ⟨.omitted, nodeFrame [← datum a[0]!, ← datum a[1]!] []⟩
  | ``Rule.similarly => walkReplay e #[]
  | r => refuse m!"no node of the skeleton reads `{ruleName r}` yet:{indentExpr e}"

/-- A `let`: a replay's `let`s around `Rule.similarly`, `Define x = t` (`Rule.definedAs` after
it), or a definition of a proof. -/
partial def walkLet (e : Expr) : ExtractM Node := do
  -- A replay: the `let`s of the variables it changes, then `Rule.similarly`.
  let rec replay? (e : Expr) : Bool :=
    match e.consumeMData with
    | .letE _ _ _ b _ => replay? b
    | e => e.isAppOfArity ``Rule.similarly 2
  if replay? e then return ← walkReplay e #[]
  let .letE n t v b _ := e | refuse "no `let`"
  let type ← field t
  let value ← field v
  let binder := (← read).levels.size
  withLevelLet n t v fun x => do
    let body := (b.instantiate1 x).consumeMData
    if body.isAppOfArity ``Rule.definedAs 6 && body.getArg! 1 == x then
      let a := body.getAppArgs
      let goal ← datum a[4]!
      let (equation, _) ← binderOf "the rest of a definition" a[5]!
      let rest ← underBinder "the rest of a definition" a[5]! fun _ b => walk b
      return ⟨.define type value binder rest.skeleton, .mk [goal] [n, equation] [rest.frame]⟩
    if ← isProp t then
      let rest ← walk body
      return ⟨.defineFact type value binder rest.skeleton, .mk [] [n] [rest.frame]⟩
    refuse m!"a `let` of {n} that is neither a definition (`Rule.definedAs`), nor a proof's, nor \
      a replay's"

/-- A replay, `let x := t; …; Rule.similarly ψ replay`: its `let`s, each the context's next
variable, then the replayed block's proof. -/
partial def walkReplay (e : Expr) (lets : Array (Name × Term × Term)) : ExtractM Node := do
  match e.consumeMData with
  | .letE n t v b _ =>
    let l := (n, ← field t, ← field v)
    withLevelLet n t v fun x => walkReplay (b.instantiate1 x) (lets.push l)
  | e =>
    let some (``Rule.similarly, a) := ruleApp? e | refuse "a replay's `let`s reach no replay"
    unless a.size == 2 do refuse "`Rule.similarly` is applied to too few arguments"
    let replay ← walk a[1]!
    return ⟨.similarly lets.toList (← field a[0]!) replay.skeleton, nodeFrame [] [replay.frame]⟩

/-- A proof under binders, `fun x h => body`, its body built from rules. -/
partial def walkUnder (e : Expr) (binds : Array Bind) : ExtractM Node := do
  match e.consumeMData with
  | .lam n t b bi =>
    withLevel n bi t fun x => do walkUnder (b.instantiate1 x) (binds.push (← bindOf n x))
  | body => do
    let inner ← walk body
    return ⟨.under binds.toList inner.skeleton, nodeFrame [] [inner.frame]⟩

/-- A term that is no rule's application but has one inside: the structure a tactic builds
around one, as `obtain` around strong induction on an expression's value. -/
partial def walkGlued (e : Expr) : ExtractM Node := do
  let some inner := e.find? fun x => (ruleApp? x).any fun (r, _) => isStructuralRule r
    | leaf e
  let some (r, a) := ruleApp? inner | leaf e
  if r == ``Rule.induction && a.size ≥ 3 then
    let (g, parts) ← glue "a strong induction" e 1
      (fun x => return if x.isAppOf ``Rule.induction && x.getAppNumArgs ≥ 3 then some 0 else none)
      fun _ x => strongParts x
    let some induction := parts[0]? | refuse "a strong induction has no `Rule.induction`"
    return induction.node (← read).levels.size g
  if r == ``Rule.withoutLoss then return ← walkWlog e
  refuse m!"`{ruleName r}` is applied inside a term the extraction does not read, \
    {e.getAppFn.constName?.getD `fun}:{indentExpr e}"

/-- `Without loss of generality, suppose p`: Mathlib's `wlog` splits on `p`.
The positive case applies the branch marked by `Rule.withoutLoss` to the context's variables
and the supposition. The negative case can use the branch at other values. Read the reduction
as a function whose premise is the positive branch's statement, keeping the reverted `let`s. -/
partial def walkWlog (e : Expr) : ExtractM Node := do
  let e := e.consumeMData
  let some (positive, reduction) := e.getAppFn.constName?.bind (fun head =>
      ArtaSemantics.wlogBranches head e.getAppArgs.toList)
    | refuse m!"`Without loss of generality` does not split on the supposition or its negation:{indentExpr e}"
  let marked (x : Expr) : Bool := x.isLambda && !x.hasLooseBVars && telescopeOf? ``Rule.withoutLoss x
  let some branch := positive.find? marked
    | refuse m!"`wlog`'s case under the supposition has no branch marked `Rule.withoutLoss`"
  -- The statement the branch proves, every variable it binds generalized, its `let`s kept.
  let rec statementOf (x : Expr) (xs : Array Expr) : MetaM Expr := do
    match x.consumeMData with
    | .lam n t b bi => withLocalDecl n bi t fun y => statementOf (b.instantiate1 y) (xs.push y)
    | .letE n t v b _ => withLetDecl n t v fun y => statementOf (b.instantiate1 y) (xs.push y)
    | x => mkForallFVars xs (x.getArg! 1) (usedLetOnly := false)
  let symmetry ← statementOf branch #[]
  let reductionProof ← withLocalDeclD `symmetry symmetry fun s => do
    mkLambdaFVars #[s] (reduction.replace fun y => if y == branch then some s else none)
  let reductionGoal ← field (← inferType reductionProof)
  let reductionNode ← walk reductionProof
  let (g, parts) ← glue "`wlog`'s term" e 2
    (fun x => return if x == reduction then some 1 else if x == branch then some 0 else none)
    fun i x => do
      if i == 1 then return none
      let rec into (x : Expr) (binds : Array Bind) : ExtractM (Term × Term × Array Bind × Node) := do
        match x.consumeMData with
        | .lam n t b bi =>
          withLevel n bi t fun y => do into (b.instantiate1 y) (binds.push (← bindOf n y))
        | .letE n t v b _ =>
          withLevelLet n t v fun y => do into (b.instantiate1 y) (binds.push (← bindOf n y))
        | x =>
          let some (``Rule.withoutLoss, a) := ruleApp? x | refuse "no `Rule.withoutLoss`"
          unless a.size == 3 do refuse "`Rule.withoutLoss` is applied to too few arguments"
          return (← field a[0]!, ← datum a[1]!, binds, ← walk a[2]!)
      return some (← into x #[])
  let some (supposition, goal, binds, body) := parts[0]?.join
    | refuse "`wlog`'s term has no branch under the supposition"
  let routes ← match ArtaSemantics.wlogRoutes (← read).levels.size g binds.toList with
    | some routes => pure routes
    | none => refuse "wlog's branch arguments do not match its actual binders"
  return ⟨.wlog supposition reductionGoal reductionNode.skeleton binds.toList body.skeleton routes,
    nodeFrame [g, goal] [reductionNode.frame, body.frame]⟩

/-- A node's continuation through the binders it restates, its `fun`s and `let`s. Dependent data
remains data; propositional hypotheses remain facts in the continuation; a `let`, as a restated
induction hypothesis's named projections are bound, keeps its value. -/
partial def restating (mark : Name) (e : Expr) :
    ExtractM (List Bind × Term × Node) := do
  match e.consumeMData with
  | .lam n t b bi =>
    withLevel n bi t fun x => do
      let binder ← bindOf n x
      let (restated, goal, body) ← restating mark (b.instantiate1 x)
      return (binder :: restated, goal, body)
  | .letE n t v b _ =>
    withLevelLet n t v fun x => do
      let binder ← bindOf n x
      let (restated, goal, body) ← restating mark (b.instantiate1 x)
      return (binder :: restated, goal, body)
  | e =>
    let some (r, a) := ruleApp? e | refuse m!"no `{ruleName mark}`:{indentExpr e}"
    unless r == mark && a.size == 2 do refuse m!"no `{ruleName mark}`:{indentExpr e}"
    return ([], ← field a[0]!, ← walk a[1]!)

/-- What a substitution erases: the variables `xs` among the context's, and every variable of the
context whose statement depends on one erased, except those `kept`. -/
partial def erasedWith (xs : Array Expr) (kept : FVarId → Bool := fun _ => false) :
    ExtractM (List Nat) := do
  let s ← read
  let mut gone : Array FVarId := xs.filterMap fun x => if x.isFVar then some x.fvarId! else none
  for x in s.levels do
    if gone.contains x || kept x then continue
    let type ← instantiateMVars (← x.getType)
    if type.hasAnyFVar gone.contains then gone := gone.push x
  return (gone.filterMap (s.numbering[·]?)).toList.eraseDups

/-- A chain: its combinations, innermost first, each its rule and implicit arguments, and its
links' proofs, in the text's order. -/
partial def chainParts (e : Expr) : ExtractM (List (List Term) × List Expr) := do
  let some (r, a) := ruleApp? e.consumeMData | refuse m!"a chain's link is no combination"
  let implicit := match r with
    | ``Rule.chain => 10 | ``Rule.chainMem | ``Rule.chainMemEq => 6 | ``Rule.chainMemWithin => 8
    | _ => 0
  unless implicit > 0 && a.size == implicit + 2 do
    refuse m!"a chain's combination is not one the extraction reads:{indentExpr e}"
  let combo := Term.rule (ruleName r) :: (← (a.extract 0 implicit).toList.mapM datum)
  let left := a[implicit]!
  let right := a[implicit + 1]!
  match ruleApp? left.consumeMData with
  | some (``Rule.chain, _) | some (``Rule.chainMem, _) | some (``Rule.chainMemEq, _)
  | some (``Rule.chainMemWithin, _) =>
    let (combos, links) ← chainParts left
    return (combos ++ [combo], links ++ [right])
  | _ => return ([combo], [left, right])

/-- A chain `a r b`, `s c`, …: its links, each with the statement its combination records. -/
partial def walkChain (e : Expr) : ExtractM Node := do
  let (combos, linkProofs) ← chainParts e
  let some first := combos.head? | refuse "a chain has no combination"
  let statement (combo : List Term) (left : Bool) : ExtractM Term := do
    let head :: args := combo | refuse "a chain's combination has no rule"
    let some (l, r) := ArtaSemantics.chainStatements head args
      | refuse "a chain's combination has arguments its rule does not take"
    return if left then l else r
  let statements := (← statement first true) :: (← combos.mapM (statement · false))
  let nodes ← linkProofs.mapM walk
  return ⟨.chain (statements.zip (nodes.map (·.skeleton))),
    nodeFrame [] (combos.map (nodeFrame · []) ++ nodes.map (·.frame))⟩

/-- Whether `e` is a `let` the text writes, a `Define x = t` (its body `Rule.definedAs` of its
variable): a node, never a binder of a path. -/
partial def isDefinition (e : Expr) : Bool :=
  match e.consumeMData with
  | .letE _ _ _ b _ =>
    let b := b.consumeMData
    b.isAppOfArity ``Rule.definedAs 6 && b.getArg! 1 == .bvar 0
  | _ => false

/-- Rebind the exact closed hypothesis markers that native validation exposes at a reduced
case. Each path segment retains its original marked proof; embedding substitutes the fresh
variable back to that value, so neither a fabricated binding nor an erased marker can pass. -/
partial def withRestatedPath {α : Type} (proof : Expr) (path : Path)
    (k : Expr → Path → ExtractM α) : ExtractM α := do
  let some marked := proof.find? fun x =>
      x.isAppOfArity ``Rule.restated 2 && !x.hasLooseBVars
    | k proof path
  Meta.check marked
  let type := marked.appFn!.appArg!
  let name ← match marked.appArg!.getAppArgs.back? with
    | some (.fvar h) => h.getUserName
    | _ => pure `this
  let value ← field marked
  withLevel name .default type fun x => do
    let path := { path with
      segments := path.segments.push value
      binds := path.binds.push { (← bindOf name x) with metadata.restated? := some value }
      binders := path.binders.push x }
    withRestatedPath (proof.replace fun y => if y == marked then some x else none) path k

/-- Administrative definitions after a case's second mark, before its written text.
`In each case` names the constructor value here after indexed-case unification. Written
definitions remain skeleton nodes, and the frame keeps these implicit binders inside the mark. -/
partial def afterSecondMark (e : Expr) (path : Path) : ExtractM (Path × Node) := do
  let e := e.consumeMData
  if isDefinition e then return (path, ← walk e)
  match e with
  | .letE n t v b _ =>
    withLevelLet n t v fun x => do afterSecondMark (b.instantiate1 x) (← path.bind n x)
  | _ => return (path, ← walk e)

/-- The rest of a branch after its case's mark, along `path`: its binders and glue, up to a
second mark, where its text begins, or else to its text; then the branch's goal, its body, and
the mark, if there is one, with the administrative binders inside that second mark. -/
partial def afterMark (e : Expr) (path : Path) :
    ExtractM (Path × Term × Node × Option Term × Path) := do
  let e := e.consumeMData
  if Accounted.isSecondMark e then
    let mark := Term.rule (ruleName e.getAppFn.constName!)
    if e.isAppOfArity ``Rule.reduced 2 then
      return ← withRestatedPath (e.getArg! 1) path fun body path => do
        let (inside, proof) ← afterSecondMark body {}
        return (path, ← field (e.getArg! 0), proof, some mark, inside)
    let (inside, proof) ← afterSecondMark (e.getArg! 1) {}
    return (path, ← field (e.getArg! 0), proof, some mark, inside)
  let below := (e.find? Accounted.isSecondMark).isSome
  if isDefinition e then return (path, .sort, ← walk e, none, {})
  match e with
  | .letE n t v b _ =>
    withLevelLet n t v fun x => do afterMark (b.instantiate1 x) (← path.bind n x)
  | .lam n t b bi =>
    if below then withLevel n bi t fun x => do afterMark (b.instantiate1 x) (← path.bind n x)
    else return (path, .sort, ← walk e, none, {})
  | e =>
    if (ruleApp? e).isSome || !mentionsRules e then return (path, .sort, ← walk e, none, {})
    let wanted (x : Expr) : Bool :=
      if below then Accounted.isSecondMark x else (ruleApp? x).any fun (r, _) => isStructuralRule r
    let some (glue, rest) ← throughGlue e wanted
      | refuse m!"a case's proof is not one the extraction reads:{indentExpr e}"
    afterMark rest { path with segments := path.segments.push glue }

/-- A branch, a premise of an eliminator or a case of a disjunction: every binder on its path to
its case's mark, `Rule.case k`, through the glue between them, then every binder after it, up to
where its text begins (`afterMark`). `skip` of its binders are bound already, the rest of a
disjunction a later case shares (`shared`); `elimApp?` is the eliminator's application, for its
induction hypotheses; `position` is its place among the premises. -/
partial def walkBranch (elimApp? : Option Expr) (position : Nat) (constructor : Name)
    (shared : Array Bind) (e : Expr) (rec? : Option Cases.SimultaneousElim := none)
    (erased : List Nat := []) : ExtractM (Branch × ProofFrame) := do
  let outer ← getLCtx
  let outerNumbering := (← read).numbering
  let rec before (e : Expr) (path : Path) : ExtractM (Branch × ProofFrame) := do
    let e := e.consumeMData
    match e with
    | .lam n t b bi => withLevel n bi t fun x => do before (b.instantiate1 x) (← path.bind n x)
    | .letE n t v b _ =>
      withLevelLet n t v fun x => do before (b.instantiate1 x) (← path.bind n x)
    | e =>
      if let some (``Rule.case, a) := ruleApp? e then
        unless a.size == 3 do refuse "`Rule.case` is applied to too few arguments"
        let some k := a[0]!.nat? | refuse "a case is numbered otherwise than by a numeral"
        let (after, goal', body, mark?, inside) ← afterMark a[2]! {}
        let goal ← if mark?.isSome then pure goal' else field a[1]!
        -- Which of the leading binders the rule declares induction hypotheses.
        let leading := match path.segments[0]? with
          | some (.natLit m) => path.binders.extract 0 m
          | _ => #[]
        let rec hypothesesOf (app : Expr) : List Nat → MetaM (Array Bool × Array Name)
          | [] => pure (#[], #[])
          | m :: more => do
            try
              let alt ← Cases.altOf app k (leading.extract 0 m)
              let later ← (leading.extract m leading.size).mapM (·.fvarId!.getUserName)
              let inScope (name : Name) := later.contains name || outer.any fun d =>
                d.userName == name && !(outerNumbering[d.fvarId]?).any erased.contains
              return (alt.isHypothesis, Arta.defaultCaseNames alt inScope)
            catch _ => hypothesesOf app more
        let (hypotheses, defaults) ← match elimApp?, rec? with
          | none, _ => pure (#[], #[])
          -- A simultaneous induction's rule, read off its recursor, of several motives; after its
          -- binders, the parts of the hypotheses of motives several claims share, each a `let`
          -- of a part of one.
          | some app, some rec => try
              let some rule ← Cases.premise? app.getAppFn (rec.numParams + rec.numMotives + k) | pure (#[], #[])
              let own := (← Cases.simultaneousAltOf app rec k (leading.extract 0 rule.own) #[] #[]).isHypothesis
              let lctx ← getLCtx
              pure (leading.mapIdx (fun i x => own[i]?.getD false ||
                ((lctx.find? x.fvarId!).bind (·.value?)).any fun v =>
                  (List.range own.size).any fun j => own[j]! && v.containsFVar leading[j]!.fvarId!), #[])
            catch _ => pure (#[], #[])
          | some app, none => hypothesesOf app (List.range (leading.size + 1)).reverse
        let binds := (path.binds ++ after.binds ++ inside.binds).mapIdx fun i b =>
          let ih := hypotheses[i]?.getD false
          let name? := (defaults[i]?).filter (fun n => ih && !n.isAnonymous)
          { b with inductionHypothesis := ih, metadata.sourceName? := name? }
        let data ← match mark? with
          | none => pure []
          | some mark => pure [← datum a[1]!, mark]
        let paths := if inside.segments.isEmpty && after.segments.isEmpty &&
            path.segments.size ≤ 1 then []
          else [nodeFrame path.segments.toList [], nodeFrame after.segments.toList []]
        let number := if k != position then [nodeFrame [.natLit k] []]
          else if inside.segments.isEmpty then [] else [.empty]
        let parts := [body.frame] ++ (if paths.isEmpty && !number.isEmpty then [.empty, .empty]
          else paths) ++ number ++ (if inside.segments.isEmpty then []
          else [nodeFrame inside.segments.toList []])
        let frame := nodeFrame data parts
        let preparations := ArtaSemantics.branchPreparations frame body.skeleton
        let skeleton := if preparations.isEmpty then body.skeleton
          else .prepared preparations body.skeleton
        return (.mk constructor (shared ++ binds).toList goal skeleton, frame)
      let some (glue, rest) ← throughGlue e (·.isAppOfArity ``Rule.case 3)
        | refuse m!"the case is not marked `Rule.case`:{indentExpr e}"
      before rest { path with segments := path.segments.push glue }
  before e {}

/-- The name of a split's `k`-th branch's constructor: the eliminator's rule's, a constructor of
the eliminator's type where it is one. -/
partial def constructorName (elim : Name) (alt : Name) : MetaM Name := do
  if let some (.inductInfo info) := (← getEnv).find? elim.getPrefix then
    if let some c := info.ctors.find? (·.getString! == alt.getString!) then return c
  return alt

/-- A split by an eliminator: `Rule.structural`, `Rule.structuralAt`, `Rule.casesOf`, or
`Rule.inversion` around the glue a tactic builds, with the eliminator's application inside, its
premises with cases the branches. -/
partial def walkSplit (r : Name) (a : Array Expr) : ExtractM Node := do
  let kind : SplitKind := if r == ``Rule.casesOf then .cases
    else if r == ``Rule.inversion then .inversion
    else if r == ``Rule.computation then .computation
    else if r == ``Rule.structuralAt then .inductionAt else .induction
  -- A computation's eliminator is its definition's functional cases principle, its cases named
  -- after the principle's premises (`Cases.computationShape`).
  let computation? ← if r == ``Rule.computation then do
      let .const f _ := (← instantiateMVars a[1]!).getAppFn
        | refuse "a computation's analysis takes apart no definition's value"
      let elim := f ++ `fun_cases_unfolding
      pure (some (elim, ← Cases.computationShape elim))
    else pure none
  -- A simultaneous induction's eliminator is its value's type's recursor, its motives the claims
  -- and `True`, the skeleton's, at holes after the branches.
  -- By a principle the text cites, the principle applied to the values the marker records.
  let simultaneous? : Option Cases.SimultaneousElim ← if r == ``Rule.simultaneous then do
      let marked (x : Expr) : Bool := (x.find? (·.isAppOfArity ``Rule.case 3)).isSome
      let applied? := (← instantiateMVars a[3]!).find? fun x =>
        x.isApp && x.getAppFn.isConst && x.getAppArgs.any marked
      match applied?.bind (·.getAppFn.constName?) with
      | some n =>
        if isRecCore (← getEnv) n then
          pure (some ((← Cases.simultaneousRecursor (← instantiateMVars a[1]!)) : Cases.SimultaneousElim))
        else pure (some (← Cases.SimultaneousElim.ofPrinciple n))
      | none => pure (some ((← Cases.simultaneousRecursor (← instantiateMVars a[1]!)) : Cases.SimultaneousElim))
    else pure none
  let α ← datum a[0]!
  let target ← field a[1]!
  let goal ← datum a[2]!
  -- The eliminator's application: an eliminator of the target's type with cases among its
  -- arguments.
  let typeName := (← whnfD a[0]!).getAppFn.constName?
  let hasCase (x : Expr) : Bool := (x.find? (·.isAppOfArity ``Rule.case 3)).isSome
  let ofType (x : Expr) : Bool := x.isApp && x.getAppFn.isConst &&
    typeName.any (· == x.getAppFn.constName!.getPrefix)
  -- An inversion that Lean's unification leaves no case of, every rule refuted, as of `none =
  -- some n`, has no case among its eliminator's arguments: its eliminator is the first
  -- application of one of the type's.
  let caseless := r == ``Rule.inversion && !hasCase a[3]!
  let isElimApp (x : Expr) : Bool := match computation?, simultaneous? with
    | some (elim, _), _ => x.isAppOf elim && x.getAppArgs.any hasCase
    | none, some rec => x.isAppOf rec.name && x.getAppArgs.any hasCase
    | none, none => ofType x && (caseless || x.getAppArgs.any hasCase)
  let classify (x : Expr) : ExtractM (Option Nat) := do
    if isElimApp x then return some 0
    -- An explicitly chosen induction principle need not share the target type's namespace.
    -- Recognize its marked minor premise and its actual declared major-target position.
    unless (r == ``Rule.structural || r == ``Rule.structuralAt) && x.getAppFn.isConst &&
        x.getAppArgs.any (telescopeOf? ``Rule.case) do return none
    let info ← getElimExprInfo x.getAppFn
    let some position := info.targetsPos.back? | return none
    if x.getAppArgs[position]? == some a[1]! then return some 0
    -- A principle on several values: the marker records its explicit targets as nested pairs.
    let count ← Cases.explicitTargetCount info
    let some values := Cases.markerTargets a[1]! count | return none
    let explicit ← Cases.explicitTargetValues x info
    return if count > 1 && explicit == values then some 0 else none
  let readElim (_ : Nat) (app : Expr) :
      ExtractM (Name × Array Term × Array (Branch × ProofFrame) × ArtaSemantics.SplitBindings × List Term) := do
      let elim := app.getAppFn.constName!
      let args := app.getAppArgs
      -- A simultaneous induction's motives, by their positions, each at a hole after the
      -- branches'.
      let (motivePositions, ruleCtors) ← match simultaneous? with
        | some rec => do
          let ctors ← (List.range rec.numMinors).toArray.mapM fun j => Cases.recursorRuleCtor rec j
          pure ((List.range rec.numMotives).toArray.map (rec.numParams + ·), ctors)
        | none => pure (#[], #[])
      let branchCount := (args.filter hasCase).size
      let motives ← motivePositions.toList.mapM fun i => field args[i]!
      -- The eliminator's rules, by their positions among its arguments, and their names.
      let (positions, altNames) ← match computation? with
        | some (_, shape) => pure ((List.range shape.cases.size).toArray.map
            (shape.motivePos + 1 + ·), shape.cases.map (·.1))
        | none => try
            let info ← getElimExprInfo app.getAppFn
            pure (← Cases.rulePositions app.getAppFn info, (← Cases.ruleInfos info).map (·.name))
          catch _ => pure (#[], #[])
      -- The cleared outer variables are already known before branch extraction. Default IH
      -- names use the same surviving outer scope as the native case reader.
      let arity ← forallTelescope (← inferType app.getAppFn) fun xs _ => pure xs.size
      let afterIndex := (((List.range args.size).filter fun i => hasCase args[i]!).getLast?).map
        (· + 1) |>.getD arity
      let after := args.extract afterIndex args.size
      -- What the split is on: the marker, or each value of a principle on several.
      let targets ← try
          let info ← getElimExprInfo app.getAppFn
          let count ← Cases.explicitTargetCount info
          pure (if count > 1 then (Cases.markerTargets a[1]! count).getD #[a[1]!] else #[a[1]!])
        catch _ => pure #[a[1]!]
      let erased ← erasedOn targets after (args.filter hasCase)
      let mut data := #[]
      let mut branches := #[]
      for h : i in [:args.size] do
        if let some m := motivePositions.idxOf? i then
          data := data.push (Term.hole (branchCount + m))
        else if hasCase args[i] then
          let rule := (positions.idxOf? i).getD branches.size
          let constructor ← match simultaneous? with
            | some rec => pure (ruleCtors[i - rec.numParams - rec.numMotives]?.getD .anonymous)
            | none => constructorName elim (altNames[rule]?.getD (.mkSimple s!"case{rule}"))
          branches := branches.push
            (← walkBranch (some app) branches.size constructor #[] args[i] simultaneous? erased)
          data := data.push (Term.hole (branches.size - 1))
        else
          data := data.push (← datum args[i])
      let next := (← read).levels.size
      let routes := ArtaSemantics.reboundRoutes next arity data.toList
        (branches.map (·.1)).toList (branches.map (·.2)).toList
      let bindings : ArtaSemantics.SplitBindings := match routes with
        | some (_ :: _) => { erased, arity? := some arity, routes := routes.getD [] }
        | _ => { erased }
      let bindings ← if simultaneous?.isNone &&
          (kind == .cases || kind == .induction || kind == .inductionAt) then
          pure { bindings with caseValues := ← caseValuesOf app }
        else pure bindings
      let originalGoals := ArtaSemantics.originalCaseGoals
        (branches.map (·.1)).toList (branches.map (·.2)).toList
      let bindings := if kind == .cases || kind == .inversion then
          { bindings with caseGoals := originalGoals }
        else bindings
      return (elim, data, branches, bindings, motives)
  -- The cases of an expression, its value named first, `obtain ⟨value, this⟩ : ∃ x, e = x`
  -- (`Exists.casesOn`): the value and its equation are the context's, which the cases'
  -- statements speak of (`Skeleton.obtain`), bound on the path from the rule to the glue
  -- around the eliminator's application.
  if let some (obtained, minor) ← obtainedValue? a[3]! then
    let .lam vn vt vb vbi := minor | refuse "the value of the cases' expression is not bound"
    let obtainedFirst := (← read).levels.size
    return ← withLevel vn vbi vt fun v => do
      let .lam hn ht hb hbi := (vb.instantiate1 v).consumeMData
        | refuse "the equation of the cases' expression is not bound"
      withLevel hn hbi ht fun h => do
        let value ← bindOf vn v
        let equation ← bindOf hn h
        let (g, parts) ← glue "a split" (hb.instantiate1 h) 1 classify readElim
        let some (elim, data, branches, erased, _) := parts[0]? | refuse "a split has no eliminator"
        -- `Context.afterObtain` already hides both administrative entries. Reverting its
        -- equation again is not a generalization of a source variable, and changes no scope.
        let erased := { erased with erased := erased.erased.filter fun id =>
          id != obtainedFirst && id != obtainedFirst + 1 }
        let path := [obtained, .natLit 2] ++ (if g == .hole 0 then [] else [g])
        return ⟨.obtain value equation (.split kind elim target erased (branches.map (·.1)).toList),
          nodeFrame [Term.rule (ruleName r), α, goal]
            ([nodeFrame data.toList [], nodeFrame path []] ++ (branches.map (·.2)).toList)⟩
  let (g, parts) ← glue "a split" a[3]! 1 classify readElim
  let some (elim, data, branches, erased, motives) := parts[0]? | refuse "a split has no eliminator"
  let kind := if simultaneous?.isSome then .simultaneous motives else kind
  return ⟨.split kind elim target erased (branches.map (·.1)).toList,
    nodeFrame [Term.rule (ruleName r), α, goal, g] ([nodeFrame data.toList []] ++ (branches.map (·.2)).toList)⟩

/-- A simultaneous induction proving the goal's parts, `Rule.simultaneousParts G proof`: `proof`
the conjunction of the parts' proofs (`Cases.conjunctionProof`), each a recursor of one block
applied to the same arguments, its parameters, its motives, the claims and `True`, and its rules,
and to nothing more. The first's application is read as a split's eliminator's is, its cases the
branches and its motives at holes after them; the others' give their recursors. -/
partial def walkParts (a : Array Expr) : ExtractM Node := do
  let target ← field a[0]!
  let proof ← instantiateMVars a[1]!
  -- A part's proof is a recursor's application, never a conjunction's.
  let rec proofsOf (e : Expr) : List Expr :=
    let e := e.consumeMData
    if e.isAppOfArity ``And.intro 4 then e.appFn!.appArg!.consumeMData :: proofsOf e.appArg!
    else [e]
  let proofs := proofsOf proof
  let some firstProof := proofs.head? | refuse "a simultaneous induction proves no part"
  let some (.recInfo rec) := (← getEnv).find? (Cases.partRecursorName firstProof)
    | refuse m!"the proof of a simultaneous induction's first part applies no recursor:\
        {indentExpr firstProof}"
  let arity := rec.numParams + rec.numMotives + rec.numMinors
  -- Each part's recursor's application, under the part's projection where several claims
  -- concern one type.
  let some cores := proofs.mapM (Cases.partRecursor? · arity |>.map (·.1))
    | refuse m!"a part of a simultaneous induction is proved otherwise than by a recursor applied \
        to its motives and rules:{indentExpr proof}"
  let some first := cores.head? | refuse "a simultaneous induction proves no part"
  let args := first.getAppArgs
  for core in cores do
    unless core.getAppArgs == args do
      refuse m!"the parts of a simultaneous induction apply their recursors to different \
        arguments:{indentExpr core}"
  -- The recursors, each once, in the order the parts first apply them.
  let parts := cores.foldl (init := []) fun seen c => if seen.contains c then seen else seen ++ [c]
  let eliminators := parts.map (·.getAppFn.constName!)
  let hasCase (x : Expr) : Bool := (x.find? (·.isAppOfArity ``Rule.case 3)).isSome
  let classify (x : Expr) : ExtractM (Option Nat) := return parts.idxOf? x
  let readPart (i : Nat) (app : Expr) :
      ExtractM (Option (Array Term × Array (Branch × ProofFrame) × List Term)) := do
    unless i == 0 do return none
    let ctors ← (List.range rec.numMinors).toArray.mapM fun j => Cases.recursorRuleCtor rec j
    let motivePositions := (List.range rec.numMotives).toArray.map (rec.numParams + ·)
    let branchCount := (args.filter hasCase).size
    let motives ← motivePositions.toList.mapM fun i => field args[i]!
    let mut data := #[]
    let mut branches := #[]
    for h : i in [:args.size] do
      if let some m := motivePositions.idxOf? i then
        data := data.push (Term.hole (branchCount + m))
      else if hasCase args[i] then
        let constructor := ctors[i - rec.numParams - rec.numMotives]?.getD .anonymous
        branches := branches.push
          (← walkBranch (some app) branches.size constructor #[] args[i] (some rec))
        data := data.push (Term.hole (branches.size - 1))
      else
        data := data.push (← datum args[i])
    return some (data, branches, motives)
  let (g, results) ← glue "a simultaneous induction's parts" proof parts.length classify readPart
  let some (some (data, branches, motives)) := results[0]?
    | refuse "a simultaneous induction's first part was not read"
  return ⟨.split (.simultaneousParts motives eliminators) first.getAppFn.constName! target ({} : ArtaSemantics.SplitBindings)
      (branches.map (·.1)).toList,
    nodeFrame [Term.rule (ruleName ``Rule.simultaneousParts), g]
      ([nodeFrame data.toList []] ++ (branches.map (·.2)).toList)⟩

/-- The value ArtaReader names before the cases of an expression, `Exists.casesOn` of
`⟨e, rfl⟩ : ∃ x, e = x`: the glue around its minor premise, with a hole there, and the minor
premise, `fun value this => …`. -/
partial def obtainedValue? (e : Expr) : ExtractM (Option (Term × Expr)) := do
  let e := e.consumeMData
  let some minor := Cases.obtainedValueMinor? e | return none
  let a := e.getAppArgs
  let glue := Term.apps (← datum e.getAppFn) ((← (a.extract 0 4).toList.mapM datum) ++ [.hole 0])
  return some (glue, minor)

/-- What a split erases: the value split, if it is a variable, the variables the eliminator's
application passes after its own arguments (what Lean reverted), and what depends on them. -/
partial def erasedBy (target : Expr) (after : Array Expr) : ExtractM (List Nat) :=
  erasedOn #[target] after

/-- `erasedBy`, of a split on several values, as a principle on several is. A variable that a
branch, among `branches`, still uses as it is was not reverted, whatever its statement in the
proof says: unfolded definitionally before the split, the elaborator's statement of it need not
mention the value (`Matches.unfoldingBeforeView`), and it is not erased. -/
partial def erasedOn (targets : Array Expr) (after : Array Expr) (branches : Array Expr := #[]) :
    ExtractM (List Nat) := do
  let reverted := after.filterMap fun x => if x.consumeMData.isFVar then some x.consumeMData else none
  erasedWith (targets ++ reverted) (kept := fun x => branches.any (·.containsFVar x))

/-- Strong induction, `Rule.induction motive n step` with what it generalized after: its one
branch the step, which binds the value, the hypothesis, and what was generalized, then
`Rule.inductionStep e G body`; its node once the glue around it is known. -/
partial def strongParts (app : Expr) : ExtractM StrongInduction := do
  let a := app.consumeMData.getAppArgs
  let motive ← datum a[0]!
  let value ← datum a[1]!
  let post ← (a.extract 3 a.size).toList.mapM datum
  let erased ← erasedBy a[1]! (a.extract 3 a.size)
  let rec go (e : Expr) (binds : Array Bind) : ExtractM (Term × Branch × ProofFrame) := do
    match e.consumeMData with
    | .lam n t b bi =>
      withLevel n bi t fun x => do
        let bind ← bindOf n x
        go (b.instantiate1 x) (binds.push { bind with inductionHypothesis := binds.size == 1 })
    | e =>
      let some (``Rule.inductionStep, s) := ruleApp? e
        | refuse m!"the induction's step does not reach `Rule.inductionStep`:{indentExpr e}"
      unless s.size == 3 do refuse "`Rule.inductionStep` is applied to too few arguments"
      let target ← field s[0]!
      let goal ← field s[1]!
      let body ← walk s[2]!
      return (target, .mk `step binds.toList goal body.skeleton, nodeFrame [] [body.frame])
  let (target, branch, frame) ← go a[2]! #[]
  return { motive, value, post, erased, target, branch, frame }

/-- The cases of a disjunction `D`, proved by `h`: `Rule.disjunctionCases D h G proof`, the
proof `Or.elim`s taking `D` apart, each case marked `Rule.case k`, the later cases sharing the
binder of the rest of the disjunction that the `Or.elim` taking it apart binds. -/
partial def walkDisjunction (a : Array Expr) : ExtractM Node := do
  let statement ← field a[0]!
  let goal ← datum a[2]!
  let proof ← walk a[1]!
  let rec cases (e : Expr) (k : Nat) (shared : Array Bind) :
      ExtractM (Array (Branch × ProofFrame)) := do
    let e := e.consumeMData
    unless e.isAppOfArity ``Or.elim 6 do
      refuse m!"the cases of a disjunction are not taken apart by `Or.elim`:{indentExpr e}"
    let left ← walkBranch none k `Or.inl shared (e.getArg! 4)
    let right := (e.getArg! 5).consumeMData
    -- The rest of the disjunction, bound, and taken apart in turn; or the last case.
    let rec restIsSplit (x : Expr) : Bool := match x.consumeMData with
      | .lam _ _ b _ => b.consumeMData.isAppOfArity ``Or.elim 6
      | _ => false
    if restIsSplit right then
      let .lam n t b bi := right | refuse "the rest of a disjunction is not bound"
      withLevel n bi t fun x => do
        let more ← cases (b.instantiate1 x) (k + 1) (shared.push (← bindOf n x))
        return #[left] ++ more
    else
      return #[left, ← walkBranch none (k + 1) `Or.inr shared right]
  let branches ← cases a[3]! 0 #[]
  return ⟨.disjunction statement proof.skeleton (branches.map (·.1)).toList,
    nodeFrame [goal] (proof.frame :: (branches.map (·.2)).toList)⟩

/-- A stated motive, `Rule.statedMotive G a b state first step finish`: the start's case, its binder
`this : a ≤ b` and its proof; the general case's, `j`, `a ≤ j`, `j + 1 ≤ b` and the induction
hypothesis, the statement at `j`; and the rest's. -/
partial def walkStatedMotive (a : Array Expr) : ExtractM Node := do
  let state ← field a[3]!
  -- A case: its `binders` binders (`Rule.statedMotive` states them), through glue, to its proof.
  let rec caseOf (e : Expr) (binders : Nat) (path : Path) : ExtractM (Path × Node) := do
    let e := e.consumeMData
    match binders, e with
    | b + 1, .lam n t body bi =>
      withLevel n bi t fun x => do caseOf (body.instantiate1 x) b (← path.bind n x)
    | b + 1, .letE n t v body _ =>
      withLevelLet n t v fun x => do caseOf (body.instantiate1 x) b (← path.bind n x)
    | 0, e => return (path, ← walk e)
    | binders, e =>
      if (ruleApp? e).isSome || !mentionsRules e then return (path, ← walk e)
      let some (glue, rest) ← throughGlue e fun x => (ruleApp? x).any fun (r, _) => isStructuralRule r
        | refuse m!"a stated motive's case is not one the extraction reads:{indentExpr e}"
      caseOf rest binders { path with segments := path.segments.push glue }
  let (firstPath, first) ← caseOf a[4]! 1 {}
  let firstGoal ← field (applied a[3]! a[1]!)
  let (stepPath, step) ← caseOf a[5]! 4 {}
  -- The statement at `j + 1`, `j` the general case's first variable, numbered as the case's
  -- binders are, from the context's next.
  let some j := stepPath.binders[0]? | refuse "a stated motive's general case does not bind `j`"
  let s ← read
  let numbering := stepPath.binders.zipIdx.foldl
    (fun m (x, i) => m.insert x.fvarId! (s.levels.size + i)) s.numbering
  -- `j + 1` as the elaborator builds it (`Arta.elabStatedMotive`), `j` out of scope here.
  let nat := mkConst ``Nat
  let next := mkApp6 (mkConst ``HAdd.hAdd [.zero, .zero, .zero]) nat nat nat
    (mkApp2 (mkConst ``instHAdd [.zero]) nat (mkConst ``instAddNat)) j (mkNatLit 1)
  let .ok stepGoal := eraseShared numbering (applied a[3]! next)
    | refuse "the statement at a stated motive's value names a variable outside its context"
  -- Its last binder is the induction hypothesis.
  let stepBinds := stepPath.binds.toList.mapIdx fun i b =>
    if i == 3 then { b with inductionHypothesis := true } else b
  let (finishName, _) ← binderOf "the rest after a stated motive" a[6]!
  let .lam _ finishType _ _ := a[6]!.consumeMData
    | refuse "the rest after a stated motive binds nothing"
  let finishFact ← field finishType
  let finish ← underBinder "the rest after a stated motive" a[6]! fun _ b => walk b
  return ⟨.statedMotive (← field a[1]!) (← field a[2]!) state firstPath.binds.toList firstGoal
      first.skeleton stepBinds stepGoal step.skeleton finishFact finish.skeleton,
    .mk [← datum a[0]!] [finishName]
      [first.frame, step.frame, finish.frame, nodeFrame firstPath.segments.toList [],
        nodeFrame stepPath.segments.toList []]⟩

/-- What a definition by formula requires, and its proof: the conjunction of what the
constructor's explicit proof arguments prove, and the proof they project (`buildFromFunction`);
none if it takes no proof. -/
partial def definedByObligation (value : Expr) : ExtractM (Option (Expr × Expr)) := do
  let value := value.consumeMData
  let info ← getFunInfo value.getAppFn
  let args := value.getAppArgs
  let mut proofs := #[]
  for i in [:args.size] do
    let explicit := (info.paramInfo[i]?.map (·.binderInfo.isExplicit)).getD true
    if explicit && (← isProof args[i]!) then proofs := proofs.push args[i]!
  let some first := proofs[0]? | return none
  if proofs.size == 1 then return some (← inferType first, first)
  -- Several, the projections of one proof of their conjunction.
  let rec root (p : Expr) : Expr :=
    if p.isAppOfArity ``And.left 3 || p.isAppOfArity ``And.right 3 then root (p.getArg! 2) else p
  let proof := root first
  return some (← inferType proof, proof)

end

/-! ## Outlines -/

/-- A binder's name as a message shows it: a hygienic one, which no text can name, with `✝`. -/
def shownName (n : Name) : String :=
  if n.hasMacroScopes then s!"{n.eraseMacroScopes}✝" else toString n

mutual

/-- The outline of a skeleton, one line for each node but the justifications, indented by its
depth. -/
partial def _root_.ArtaSemantics.Skeleton.outline (s : Skeleton) (depth : Nat := 0) :
    List String :=
  let line (text : String) : List String := ["".pushn ' ' (2 * depth) ++ text]
  let parts (ps : List Skeleton) : List String := ps.flatMap (·.outline (depth + 1))
  match s with
  | .leaf _ => []
  | .prepared _ body => line "prepared" ++ body.outline (depth + 1)
  | .chain links => line s!"chain of {links.length} links" ++ parts (links.map (·.2))
  | .split _ eliminator _ erased branches =>
    line s!"{s.kind} by {eliminator}, erasing {erased.erased}" ++ branchesOutline branches (depth + 1)
  | .disjunction _ proof branches =>
    line "disjunction" ++ proof.outline (depth + 1) ++ branchesOutline branches (depth + 1)
  | .under binds body => line s!"under {binds.map (shownName ·.name)}" ++ body.outline (depth + 1)
  | .wlog _ _ reduction binds body _ =>
    line s!"wlog, binding {binds.map (shownName ·.name)}" ++ parts [reduction, body]
  | .substitution _ _ _ equation erased restated _ proof _ =>
    line s!"substitution, erasing {erased}, restating {restated.map (shownName ·.name)}" ++
      parts [equation, proof]
  | .similarly lets _ replay =>
    line s!"similarly, binding {lets.map (shownName ·.1)}" ++ replay.outline (depth + 1)
  | s => line s.kind ++ parts s.subproofs

/-- The outline of a split's branches. -/
partial def branchesOutline (branches : List Branch) (depth : Nat) : List String :=
  branches.flatMap fun
    | .mk constructor binds _ body =>
      let marks := binds.map fun b =>
        s!"{shownName b.name}{if b.value?.isSome && b.inductionHypothesis then
            " (defined, induction hypothesis)" else
          if b.value?.isSome then " (defined)" else
          if b.inductionHypothesis then " (induction hypothesis)" else
          if b.fact then " (fact)" else ""}"
      ["".pushn ' ' (2 * depth) ++ s!"case {constructor}, binding {marks}"] ++
        body.outline (depth + 1)

end

/-! ## The check -/

/-- A proof's skeleton, its frame, and the nodes read, extracted from `value`, a proof of `type`,
its leading binders the context: the statement's variables and hypotheses. -/
partial def extract (type value : Expr) (levels : Array FVarId := #[]) :
    MetaM (Array FVarId × Node × Array Read × Expr) := do
  match value.consumeMData, type.consumeMData with
  | .lam n t body bi, .forallE _ _ typeBody _ =>
    withLocalDecl n bi t fun x =>
      extract (typeBody.instantiate1 x) (body.instantiate1 x) (levels.push x.fvarId!)
  | body, _ =>
    let scope : Scope := { levels, numbering := Numbering.of levels }
    let (node, reads) ← ((walk body).run scope).run #[]
    return (levels, node, reads, body)

/-- Whether `a` and `b` are the same term, `a == b`, compared once for each subterm they share
once their common subterms are made one (`ShareCommon`): a kernel term's erasure, and what a
skeleton denotes, are graphs whose trees can be exponentially larger. -/
def sameTerm (a b : Term) : Bool :=
  let (a, b) := _root_.ShareCommon.shareCommon' (a, b)
  Term.beqShared a b

/-- Where the term `a` the skeleton denotes first differs from the term `b`: the path to the
first subterm that differs, and the two. -/
partial def firstDifference (a b : Term) (path : List String := []) :
    Option (List String × Term × Term) :=
  if a == b then none else
  match a, b with
  | .app f x, .app g y =>
    (firstDifference f g (path ++ ["function"])).orElse fun _ =>
      firstDifference x y (path ++ ["argument"])
  | .lam n t x, .lam m u y | .pi n t x, .pi m u y =>
    if n != m then some (path ++ ["binder name"], a, b) else
    (firstDifference t u (path ++ ["binder type"])).orElse fun _ =>
      firstDifference x y (path ++ ["body"])
  | .letE n t v x, .letE m u w y =>
    if n != m then some (path ++ ["binder name"], a, b) else
    ((firstDifference t u (path ++ ["type"])).orElse fun _ =>
      firstDifference v w (path ++ ["value"])).orElse fun _ => firstDifference x y (path ++ ["body"])
  | .proj _ _ x, .proj _ _ y => firstDifference x y (path ++ ["projection"])
  | _, _ => some (path, a, b)

/-- A term as a message shows it: constants by name, the context's variables as `#i`, bound
variables as `^i`, applications flattened. -/
partial def _root_.ArtaSemantics.Term.show : Term → String
  | .ref (.const c) => toString c
  | .ref (.fvar i) => s!"#{i}"
  | .bvar i => s!"^{i}"
  | t@(.app ..) =>
    let rec spine : Term → List Term → Term × List Term
      | .app f a, args => spine f (a :: args)
      | f, args => (f, args)
    let (f, args) := spine t []
    "(" ++ " ".intercalate ((f :: args).map (·.show)) ++ ")"
  | .lam n t b => s!"(fun {shownName n} : {t.show} => {b.show})"
  | .pi n t b => s!"(∀ {shownName n} : {t.show}, {b.show})"
  | .letE n t v b => s!"(let {shownName n} : {t.show} := {v.show}; {b.show})"
  | .proj _ i e => s!"{e.show}.{i}"
  | .natLit n => toString n
  | .strLit s => s.quote
  | .sort => "Sort"

/-- A term, briefly. -/
def _root_.ArtaSemantics.Term.brief (t : Term) (width : Nat := 120) : String :=
  let s := t.show
  if s.length ≤ width then s else (s.take width).toString ++ "…"

/-- Why the nodes read do not denote their terms: the first node, innermost, whose skeleton,
with its frame, denotes something other than its subterm erased, and where. -/
def diagnose (reads : Array Read) : MetaM String := do
  for r in reads do
    let numbering := Numbering.of r.levels
    let source := (← instantiateMVars r.source).abstract (r.glue.map mkFVar)
    let .ok expected := eraseShared numbering source | continue
    match r.node.skeleton.toTermAt r.levels.size r.node.frame with
    | none =>
      return s!"at a node {r.node.skeleton.kind}: its fields disagree with the term where it \
        records one twice, or its frame does not fit it"
    | some actual =>
      if !(sameTerm actual expected) then
        let some (path, x, y) := firstDifference actual expected
          | return s!"at a node {r.node.skeleton.kind}"
        return s!"at a node {r.node.skeleton.kind}, at {" → ".intercalate path}: the skeleton \
          denotes {x.brief}, the term has {y.brief}"
  return "the whole proof's skeleton does not denote it, though each node does"

/-- The verdict on one proof. -/
inductive Verdict where
  /-- The extraction checks: its skeleton denotes the term. The kinds of its nodes. -/
  | checks (kinds : List String)
  /-- The extraction refuses, and why. -/
  | refused (why : String)
  /-- The extraction gives a skeleton that does not denote the term, and where. -/
  | mismatch (kinds : List String) (why : String)

/-- The verdict, as `arta extract` and the tests say it: whether the extraction checks, and the
outline of the skeleton or why not. -/
def Verdict.render : Verdict → String
  | .checks _ => "checks"
  | .refused why => s!"does not extract: {why}"
  | .mismatch _ why => s!"extracts, but does not check: {why}"

/-- Extract the skeleton of `value`, a proof of `type`, and check it: it must denote the term
erased (`Skeleton.denotes`). `mutate?` changes the skeleton before the check, to see that a wrong
extraction is caught. -/
def check (type value : Expr) (mutate? : Option (Skeleton → Skeleton) := none) :
    MetaM Verdict := do
  let (levels, node, reads, body) ← try extract type value
    catch e =>
      Unanswered.rethrow e
      return .refused (← e.toMessageData.toString)
  let skeleton := (mutate?.getD id) node.skeleton
  let kinds := skeleton.nodes.map (·.kind)
  -- The erasure, its variables numbered as the extraction's context numbers them.
  match eraseShared (Numbering.of levels) body with
  | .error why => return .refused s!"the term does not erase: {why}"
  | .ok term =>
    -- `Skeleton.denotes`, its comparison made once for each shared subterm (`sameTerm`).
    if (skeleton.toTermAt levels.size node.frame).any (sameTerm · term) then
      return .checks kinds
    if mutate?.isNone then return .mismatch kinds (← diagnose reads)
    let why := match skeleton.toTermAt levels.size node.frame with
      | none => "the skeleton's fields disagree with the term where it records one twice, or \
          its frame does not fit it"
      | some actual => match firstDifference actual term with
        | some (path, x, y) => s!"at {" → ".intercalate path}: the skeleton denotes {x.brief}, \
            the term has {y.brief}"
        | none => "the skeleton denotes the term"
    return .mismatch kinds why

/-- The verdict on the theorem `name`, and, if it checks, its skeleton's outline. `mutate?` changes the
skeleton before the check. -/
def outlineOf (name : Name) (mutate? : Option (Skeleton → Skeleton) := none) :
    MetaM String := do
  let some (.thmInfo t) := (← getEnv).find? name | throwError "no theorem {name}"
  let verdict ← check t.type t.value mutate?
  match verdict with
  | .checks _ =>
    let (_, node, _, _) ← extract t.type t.value
    return "\n".intercalate ("checks:" :: ((mutate?.getD id) node.skeleton).outline)
  | v => return v.render

end Arta.Certify

namespace Arta.Certify.Metadata

open Lean hiding Term
open ArtaSemantics
open Meta hiding SplitKind

/-- Check the declaration association of the finite arity data that guides pure embedding.
The extractor's number is never authority: reconstruct the kernel constant's full telescope. -/
partial def check (s : Skeleton) : MetaM Unit := do
  if let .split _ eliminator _ bindings _ := s then
    if let some reported := bindings.arity? then
      let constant ← mkConstWithFreshMVarLevels eliminator
      let actual ← forallTelescope (← inferType constant) fun xs _ => pure xs.size
      unless actual == reported do
        throwError "eliminator `{eliminator}` has kernel arity {actual}, not {reported}"
    else unless bindings.routes.isEmpty do
      throwError "rebound routes have no independently checked eliminator arity"
  for part in s.subproofs do check part

private def structural (kind : SplitKind) (eliminator : Name) : Bool :=
  (kind == .cases || kind == .induction || kind == .inductionAt) &&
    eliminator != ``Rule.induction

private partial def ownSplit : Skeleton → Option Skeleton
  | s@(.split ..) => some s
  | .obtain _ _ body | .prepared _ body => ownSplit body
  | _ => none

/-- Kernel-node recording and this traversal both visit children before parents. -/
private partial def structuralSplits (s : Skeleton) : List Skeleton :=
  s.subproofs.flatMap structuralSplits ++ (match s with
    | .split kind eliminator _ _ _ => if structural kind eliminator then [s] else []
    | _ => [])

private def restatedBindings? : Skeleton → Option (List Bind)
  | .substitution _ _ _ _ _ binds _ _ _ | .unfolding _ _ _ binds _ => some binds
  | _ => none

private partial def restatements (s : Skeleton) : List (List Bind) :=
  s.subproofs.flatMap restatements ++ (restatedBindings? s).toList

/-- Restatement classifications come from the actual kernel binder types, recorded while
reading the source. They are not checked by erased denotation, which omits types of types. -/
def checkRestatedBindings (sources : Array Read) (candidate : Skeleton) : MetaM Unit := do
  let actual := sources.toList.filterMap fun source => do
    let (rule, _) ← ruleApp? source.source.consumeMData
    unless rule == ``Rule.substitution || rule == ``Rule.unfolding do none
    restatedBindings? source.node.skeleton
  unless restatements candidate == actual do
    throwError "restated binders differ from the actual kernel binder classifications"

private def sameBranches (left right : List Branch) : Bool :=
  left.length == right.length && (left.zip right).all fun
    | (.mk c binds goal _, .mk c' binds' goal' _) =>
      c == c' && binds == binds' && sameTerm goal goal'

/-- Authenticate optional structural-branch values against the actual kernel application and
the actual eliminator declaration. Replaying the declaration's motive never reads a candidate
value or its administrative let. The retained source scopes are reference input, like the
original kernel term; they are not supplied by a candidate certificate. -/
def checkCaseValues (sources : Array Read) (candidate : Skeleton) : MetaM Unit := do
  let actual := sources.toList.filterMap fun source => do
    let (rule, _) ← ruleApp? source.source.consumeMData
    unless rule == ``Rule.casesOf || rule == ``Rule.structural || rule == ``Rule.structuralAt do
      none
    let split ← ownSplit source.node.skeleton
    match split with
    | .split kind eliminator _ _ _ =>
      if structural kind eliminator then some (source, split) else none
    | _ => none
  let supplied := structuralSplits candidate
  unless supplied.length == actual.length do
    throwError "structural branch metadata does not have the actual kernel split count"
  for (split, source, reference) in supplied.zip actual do
    let .split kind eliminator target bindings branches := split
      | throwError "expected a structural split"
    let .split actualKind actualEliminator actualTarget _ actualBranches := reference
      | throwError "expected an actual kernel split"
    unless kind == actualKind && eliminator == actualEliminator &&
        sameTerm target actualTarget && sameBranches branches actualBranches do
      throwError "structural branch metadata does not name the actual ordered kernel branches"
    let values ← withLCtx source.lctx source.localInstances do
      let scope : Scope := {
        levels := source.levels
        numbering := Numbering.of source.levels
        glue := source.glue }
      let replay : ExtractM (List Name × List (Option Term)) := do
        let some (_, args) := ruleApp? source.source.consumeMData
          | throwError "actual structural rule is absent"
        let some proof := args[3]? | throwError "actual structural rule has no kernel proof"
        let run (proof : Expr) : ExtractM (List Name × List (Option Term)) := do
          let (_, results) ← glue "actual structural branch values" proof 1
            (fun app => pure (if app.isAppOf eliminator && app.getAppArgs.any
              (fun arg => (arg.find? (·.isAppOfArity ``Rule.case 3)).isSome) then some 0 else none))
            (fun _ app => do
              let info ← getElimExprInfo app.getAppFn
              let names ← (app.getAppArgs.toList.filterMap fun arg =>
                arg.find? (·.isAppOfArity ``Rule.case 3)).mapM fun marked => do
                  let some k := (marked.getArg! 0).nat?
                    | throwError "actual kernel case has no literal index"
                  let some alt := (← Cases.ruleInfos info)[k]?
                    | throwError "actual kernel case names no declared eliminator rule"
                  constructorName eliminator alt.name
              return (names, ← caseValuesOf app))
          let #[values] := results | throwError "actual eliminator application is absent or ambiguous"
          return values
        if let some (_, minor) ← obtainedValue? proof then
          let .lam vn vt vb vbi := minor | throwError "actual obtained value has no binder"
          return ← withLevel vn vbi vt fun v => do
            let .lam hn ht hb hbi := (vb.instantiate1 v).consumeMData
              | throwError "actual obtained equation has no binder"
            withLevel hn hbi ht fun h => run (hb.instantiate1 h)
        run proof
      return (← (replay.run scope).run #[]).1
    unless values.1 == branches.map (fun | .mk c _ _ _ => c) do
      throwError "structural branch constructors differ from the actual eliminator declaration"
    unless bindings.caseValues.length == branches.length && bindings.caseValues == values.2 do
      throwError "structural branch values differ from the actual kernel eliminator's motive"

end Metadata

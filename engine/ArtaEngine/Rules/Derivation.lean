module
public import ArtaEngine.Core.Take
public import ArtaEngine.Rules.Clauses
public import ArtaEngine.Rules.Claims
public import ArtaEngine.Rules.Cases
public import ArtaEngine.Rules.Closer

/-!
# Proof Derivations and Rule Interpreter

The core interpreter for Arta's 21 proof rules. Every rule executes the canonical typestate program
`ruleClause r` from `ArtaEngine/Rules/Clauses.lean`, threading staged `Evidence` through each
premise and returning an intrinsically typed `Derivation` whose constructors are `private` to this
module.

**Design choices:**
- **Sealed, intrinsically typed derivation trees.** `Derivation profile ctx goal r` indexes every
  checked proof tree by its context, target claim, and outer rule `r`, and marks all 21
  constructors `private`. Callers outside this module can inspect the resulting proof term via
  `Derivation.value`, but can build a `Derivation` only by running `evalRule` (or one of the 21
  `check*` wrappers) through `RuleInterpreter.fixed`.
- **Higher-order child callbacks (`CheckChild`).** Instead of coupling the rule engine to a
  concrete surface AST, `RuleOperands` takes child-checking callbacks parameterized by the exact
  `Ctx` and `Goal` computed by the parent rule. This guarantees that recursive calls cannot alter
  their own context or goal.
- **Typestate-driven execution (`runRule`).** `runRule` recurses structurally on `RuleProgram`
  (`termination_by structural ... => program`), so Lean checks that every premise in `Clauses.lean`
  is executed in order and that every rule concludes at `.assemble`, where the assembled term is
  checked against `goal.claim`.
- **Sealed interpreter for specification auditing.** Just like `ReadInterpreter` in `Reading.lean`,
  `RuleInterpreter` keeps its `run` field `private` so `evalRule` and the 21 `check*` entry points
  can be `@[expose]`d for `engine/definition/` correspondence checks without letting callers run
  arbitrary `RuleProgram` values.

**Map:**
- `LetFrame`, `ProductFrame`, `Point`, `Derivation`, `Derivation.value`: typed derivation trees.
- `Child`, `CheckChild`, `Packed`, `SideProof`, `SideCheck`, `checkSpine`: child-combining helpers
  and `J-App` spine verification.
- `RuleOperands`, `Evidence`: rule inputs and per-stage intermediate payloads.
- `runRule`: the 21-rule premise interpreter.
- `RuleInterpreter`, `evalRule`, `checkJTerm` … `checkCases`: sealed entry points.

Lean notation: `h ▸ x` transports `x` along an equality proof `h` (`Eq.rec`); `termination_by
structural ... => program` tells Lean to verify termination by structural descent on `program`.
-/

public section
set_option genSizeOf false
namespace ArtaEngine.Rules
open Core

variable {I : Frozen} {u : Nat} {s : Scope}
variable {ctx : Ctx I u s}

/-- The stated domain, its sort and the actual prefix returned by formation. -/
structure LetFrame (profile : Profile I u) (ctx : Ctx I u s) (x : BinderId)
    (tree : profile.reader.Tree s .stated) where
  domain : Written profile ctx tree none
  level : Level u
  sort : Tm I u s
  inner : Ctx I u (x :: s)

/-- Opening the exposed product replaces its bound position by the author's x.
The original domain and the opened body have different scopes. -/
structure ProductFrame (profile : Profile I u) (ctx : Ctx I u s) (x : BinderId)
    (tree : profile.reader.Tree s .stated) extends LetFrame profile ctx x tree where
  exposedDomain : Tm I u s
  body : Goal I u (x :: s)

/-- A finite family of checked children can have different telescopes,
goals and outer rules. The position indexes the actual stored derivation. -/
structure Point (I : Frozen) (u : Nat) (kind : Kind) where
  scope : Scope
  ctx : Ctx I u scope
  goal : Tm I u scope
  rule : RuleId kind

/-- Scope, context and target are indices. Constructors keep each child's
original judgment, including an extended telescope or a different claim. -/
inductive Derivation (profile : Profile I u) :
    {s : Scope} → Ctx I u s → Tm I u s → {k : Kind} → RuleId k → Type where
  | private jTerm {s : Scope} {ctx : Ctx I u s} {goal : Tm I u s} (tree : profile.reader.Tree s .raw)
      (read : Written profile ctx tree (some goal)) : Derivation profile ctx goal .jTerm
  | private aTerm {s : Scope} {ctx : Ctx I u s} {goal : Tm I u s} (tree : profile.reader.Tree s .raw)
      (read : Written profile ctx tree (some goal)) : Derivation profile ctx goal .aTerm
  | private aComponentTerm {s : Scope} {ctx : Ctx I u s} {goal : Tm I u s} (tree : profile.reader.Tree s .raw)
      (read : Written profile ctx tree (some goal)) : Derivation profile ctx goal .aComponentTerm
  | private oJust {s : Scope} {ctx : Ctx I u s} {goal : Tm I u s} (reason : Reason I s) {r : RuleId .justification}
      (child : Derivation profile ctx goal r) (value : Tm I u s) : Derivation profile ctx goal .oJust
  | private showStep {s : Scope} {ctx : Ctx I u s} {goal : Tm I u s} (tree : profile.reader.Tree s .stated) (prop : Tm I u s)
      (claim : Written profile ctx tree (some prop)) (sameGoal : Conversion ctx prop claim.term goal)
      {r : RuleId .obligation} (child : Derivation profile ctx claim.term r) (value : Tm I u s) : Derivation profile ctx goal .showStep
  | private letVar {s : Scope} {ctx : Ctx I u s} {goal : Tm I u s} (x : BinderId) (name : Option Ident) (tree : profile.reader.Tree s .stated)
      (frame : ProductFrame profile ctx x tree)
      (sameDomain : Conversion ctx frame.sort frame.domain.term frame.exposedDomain)
      {r : RuleId .proof} (child : Derivation profile frame.inner frame.body.claim r) (value : Tm I u s) :
      Derivation profile ctx goal .letVar
  | private oBlock {s : Scope} {ctx : Ctx I u s} {goal : Tm I u s}
      (reason : Reason I s) {r : RuleId .proof}
      (child : Derivation profile ctx goal r)
      (value : Tm I u s) : Derivation profile ctx goal .oBlock
  | private aHole {s : Scope} {ctx : Ctx I u s} {goal : Tm I u s}
      (site : BinderId)
      (value : Tm I u s) : Derivation profile ctx goal .aHole
  | private aCloser {s : Scope} {ctx : Ctx I u s} {goal : Tm I u s}
      (child : Derivation profile ctx goal .jCloser)
      (value : Tm I u s) : Derivation profile ctx goal .aCloser
  | private aComponentJust {s : Scope} {ctx : Ctx I u s} {goal : Tm I u s}
      {r : RuleId .justification} (child : Derivation profile ctx goal r)
      (value : Tm I u s) : Derivation profile ctx goal .aComponentJust
  | private haveStep {s : Scope} {ctx : Ctx I u s} {goal : Tm I u s}
      (mode : HaveMode) (h : Binder) (tree : profile.reader.Tree s .stated)
      (f : Hypothesis profile ctx h tree) (target : Tm I u (h.id :: s)) {a : RuleId .obligation} {b : RuleId .proof}
      (first : Derivation profile ctx f.claim.term a) (body : Derivation profile f.inner target b)
      (value : Tm I u s) : Derivation profile ctx goal .haveStep
  | private sufficesStep {s : Scope} {ctx : Ctx I u s} {goal : Tm I u s}
      (tree : profile.reader.Tree s .stated) (f : ReadClaim profile ctx tree) (arrow : Tm I u s)
      {a : RuleId .obligation} {b : RuleId .proof} (reduction : Derivation profile ctx arrow a)
      (body : Derivation profile ctx f.claim.term b)
      (value : Tm I u s) : Derivation profile ctx goal .sufficesStep
  | private supposeStep {s : Scope} {ctx : Ctx I u s} {goal : Tm I u s}
      (h : Binder) (tree : profile.reader.Tree s .stated) (f : OpenHypothesis profile ctx h tree)
      (same : Conversion ctx f.prop f.claim.term f.exposedDomain) {r : RuleId .proof} (body : Derivation profile f.inner f.body.claim r)
      (value : Tm I u s) : Derivation profile ctx goal .supposeStep
  | private takeStep {s : Scope} {ctx : Ctx I u s} {goal : Tm I u s}
      (tree : profile.reader.Tree s .stated) (name : Option Ident) (f : TakeView I u s)
      (read : Written profile ctx tree (some f.domain)) (target : Tm I u s) {r : RuleId .proof}
      (body : Derivation profile ctx target r)
      (value : Tm I u s) : Derivation profile ctx goal .takeStep
  | private chooseStep {s : Scope} {ctx : Ctx I u s} {goal : Tm I u s}
      (x h : Binder) (domain : profile.reader.Tree s .stated)
      (property : profile.reader.Tree (x.id :: s) .stated) (f : ChoiceFrame profile ctx x h domain property)
      {a : RuleId .obligation} {b : RuleId .proof} (existence : Derivation profile ctx f.existence.claim a)
      (body : Derivation profile f.continuation f.target.claim b)
      (value : Tm I u s) : Derivation profile ctx goal .chooseStep
  | private letDef {s : Scope} {ctx : Ctx I u s} {goal : Tm I u s}
      (x h : Binder) (tree : profile.reader.Tree s .stated) (f : EquationFrame profile ctx x h tree)
      {r : RuleId .proof} (body : Derivation profile f.continuation f.target.claim r)
      (value : Tm I u s) : Derivation profile ctx goal .letDef
  | private jApp {s : Scope} {ctx : Ctx I u s} {goal : Tm I u s}
      (site : BinderId) (f : AppFrame profile ctx) (n : Nat) (points : Fin n → Tm I u s × RuleId .argument)
      (children : (i : Fin n) → Derivation profile ctx (points i).1 (points i).2)
      (value : Tm I u s) : Derivation profile ctx goal .jApp
  | private jTuple {s : Scope} {ctx : Ctx I u s} {goal : Tm I u s}
      (tuple : TupleView I u s) (n : Nat) (points : Fin n → Tm I u s × RuleId .aComponent)
      (children : (i : Fin n) → Derivation profile ctx (points i).1 (points i).2)
      (value : Tm I u s) : Derivation profile ctx goal .jTuple
  | private jCloser {s : Scope} {ctx : Ctx I u s} {goal : Tm I u s}
      (site : BinderId) (call : CallInput profile ctx) (checked : CheckedCall profile ctx goal site)
      (value : Tm I u s) : Derivation profile ctx goal .jCloser
  | private splitStep {s : Scope} {ctx : Ctx I u s} {goal : Tm I u s}
      (labels : Array Binder) (tuple : TupleView I u s) (n : Nat) (points : Fin n → Point I u .proof)
      (children : (i : Fin n) → Derivation profile (points i).ctx (points i).goal (points i).rule)
      (value : Tm I u s) : Derivation profile ctx goal .splitStep
  | private casesStep {s : Scope} {ctx : Ctx I u s} {goal : Tm I u s}
      (plan : CasesPlan profile ctx)
      (sideRule : (q : Goal I u s) → plan.side = some q → RuleId .obligation)
      (sideChild : (q : Goal I u s) → (h : plan.side = some q) → Derivation profile ctx q.claim (sideRule q h))
      (n : Nat) (points : Fin n → Point I u .proof)
      (children : (i : Fin n) → Derivation profile (points i).ctx (points i).goal (points i).rule)
      (value : Tm I u s) : Derivation profile ctx goal .casesStep

variable {profile : Profile I u} {k : Kind} {r : RuleId k}

/-- Extracts the checked proof term (`Tm I u s`) built by a `Derivation`. -/
@[expose] def Derivation.value {claim : Tm I u s} (d : Derivation profile ctx claim r) : Tm I u s :=
  d.casesOn (motive := fun {w} _ _ {_} _ _ => Tm I u w)
    (fun _ read => read.term) (fun _ read => read.term) (fun _ read => read.term)
    (fun {_ _ _} _ {_} _ value => value)
    (fun {_ _ _} _ _ _ _ {_} _ value => value)
    (fun {_ _ _} _ _ _ _ _ {_} _ value => value)
    (fun {_ _ _} _ {_} _ value => value)
    (fun {_ _ _} _ value => value)
    (fun {_ _ _} _ value => value)
    (fun {_ _ _} {_} _ value => value)
    (fun {_ _ _} _ _ _ _ _ {_} {_} _ _ value => value)
    (fun {_ _ _} _ _ _ {_} {_} _ _ value => value)
    (fun {_ _ _} _ _ _ _ {_} _ value => value)
    (fun {_ _ _} _ _ _ _ _ {_} _ value => value)
    (fun {_ _ _} _ _ _ _ _ {_} {_} _ _ value => value)
    (fun {_ _ _} _ _ _ _ {_} _ value => value)
    (fun {_ _ _} _ _ _ _ _ value => value)
    (fun {_ _ _} _ _ _ _ value => value)
    (fun {_ _ _} _ _ _ value => value)
    (fun {_ _ _} _ _ _ _ _ value => value)
    (fun {_ _ _} _ _ _ _ _ _ value => value)

/-! ## Child Combinators and Application Spine Checking -/

/-- An existential pair of a rule identifier of kind `kind` and a `Derivation` using that rule. -/
abbrev Child (profile : Profile I u) (ctx : Ctx I u s) (goal : Tm I u s) (kind : Kind) :=
  (r : RuleId kind) × Derivation profile ctx goal r

/-- A child always receives the goal computed by its parent rule. Its proof is
indexed by the claim in that goal. -/
abbrev CheckChild (profile : Profile I u) (ctx : Ctx I u s) (kind : Kind) :=
  (goal : Goal I u s) → Work (Child profile ctx goal.claim kind)

/-- A `Derivation` packaged with its own `Point` (scope, context, goal, and rule) so heterogeneously
scoped children (from `Split` or `Cases`) can live in one array. -/
abbrev Packed (profile : Profile I u) (kind : Kind) :=
  (point : Point I u kind) × Derivation profile point.ctx point.goal point.rule

/-- Checked proof of a `Cases` eliminator's optional side condition, indexed by `plan.side`. -/
private inductive SideProof (profile : Profile I u) (ctx : Ctx I u s) : Option (Goal I u s) → Type where
  | absent : SideProof profile ctx none
  | present {q : Goal I u s} (child : Child profile ctx q.claim .obligation) : SideProof profile ctx (some q)

-- Distinguish the Option constructors directly. Dependent pattern matching on rfl here
-- makes Lean split the opaque Goal to prove that the absent case is impossible.
private def SideProof.childAt : {side : Option (Goal I u s)} → SideProof profile ctx side →
    (q : Goal I u s) → side = some q → Child profile ctx q.claim .obligation
  | _, .absent, q, h => (Option.some_ne_none q h.symm).elim
  | _, .present child, _, h => Option.some.inj h ▸ child

private def SideProof.term : {side : Option (Goal I u s)} → SideProof profile ctx side → SideTerm I u s side
  | _, .absent => .absent
  | _, .present child => .present child.2.value

/-- The side obligation's check, present exactly when the plan has a side condition. -/
private inductive SideCheck (profile : Profile I u) (ctx : Ctx I u s) : Option (Goal I u s) → Type where
  | absent : SideCheck profile ctx none
  | present {q : Goal I u s} (prove : CheckChild profile ctx .obligation) : SideCheck profile ctx (some q)

private def sidePresence (check : Option (CheckChild profile ctx .obligation)) :
    (side : Option (Goal I u s)) → Work (SideCheck profile ctx side)
  | none => match check with
    | none => pure .absent
    | some _ => refuse "wrong presence of the side obligation"
  | some _ => match check with
    | some prove => pure (.present prove)
    | none => refuse "wrong presence of the side obligation"

private def proveSide : {side : Option (Goal I u s)} → SideCheck profile ctx side →
    Work (SideProof profile ctx side)
  | _, .absent => pure .absent
  | _, .present (q := q) prove => do return .present (← prove q)

private def packChild (ctx : Ctx I u s) (goal : Tm I u s) (child : Child profile ctx goal k) : Packed profile k :=
  ⟨⟨s, ctx, goal, child.1⟩, child.2⟩

private structure HaveChildren (profile : Profile I u) (ctx : Ctx I u s) (_goal : Tm I u s)
    (h : Binder) (tree : profile.reader.Tree s .stated) where
  frame : Hypothesis profile ctx h tree
  target : Tm I u (h.id :: s)
  obligation : Child profile ctx frame.claim.term .obligation
  body : Child profile frame.inner target .proof

/-- Walks the prepared `J-App` spine slot by slot: checks each written argument against the
progressively instantiated Pi domain (certifying conversion if the reader's annotation differs
structurally), verifies terms/holes match preparation and closers match their site, type-checks
every argument, and returns the applied proof term with its checked argument derivations. -/
private def checkSpine (profile : Profile I u) (ctx : Ctx I u s) (frame : AppFrame profile ctx)
    (arguments : Array (CheckChild profile ctx .argument)) :
    Work (Tm I u s × Array ((domain : Tm I u s) × Child profile ctx domain .argument)) := do
  let mut fn := frame.head
  let mut type := frame.type
  let mut children := #[]
  for slot in frame.prepared.slots do
    let .bind .pi _ _ domain tail ← type.view | refuse "no syntactic product at the application prefix"
    let arg ← match slot with
      | .implicitArg value => pure value
      | .written form fixedDomain => do
        let some check := arguments[children.size]? | refuse "missing written argument"
        -- The reader's saved annotation only witnesses conversion. The child's goal, and with it a
        -- closer's bounds, is the declared domain at the earlier arguments.
        if !(← fixedDomain.sameKernel domain) then
          let level ← profile.reader.sortOf ctx fixedDomain
          discard <| profile.reader.conversion ctx (.succ level) (← Tm.build (.sort level)) fixedDomain domain
        let argGoal := Goal.supplied domain
        let child ← check argGoal
        match form, child with
        | .term fixed, ⟨.aTerm, proof⟩ =>
          unless ← fixed.sameKernel proof.value do refuse "written argument changed after preparation"
        | .closer expectedSite, ⟨.aCloser, .aCloser (.jCloser actualSite ..) _⟩ =>
          unless actualSite == expectedSite do refuse "closer belongs to a different application slot"
        | .hole fixed, ⟨.aHole, proof⟩ =>
          unless ← fixed.sameKernel proof.value do refuse "data filler changed after preparation"
        | _, _ => refuse "wrong rule for this written argument"
        children := children.push ⟨argGoal.claim, child⟩
        pure child.2.value
    profile.reader.checkType ctx arg domain
    fn ← Tm.build (.app fn arg)
    type ← tail.instantiate arg
  return (fn, children)

/-! ## Rule Operands, Staged Evidence, and Interpreter

`RuleOperands` bundles the inputs for each `RuleId`, `Evidence` defines the intermediate type
carried at each `RuleStage`, and `runRule` steps through the canonical `RuleProgram` until
`.assemble` builds and checks the final `Derivation`. -/

/-- Inputs required to check one instance of rule `r` at `(ctx, goal)`. -/
inductive RuleOperands (profile : Profile I u) :
    {s : Scope} → Ctx I u s → Goal I u s → {k : Kind} → RuleId k → Type where
  | jTerm {s : Scope} {ctx : Ctx I u s} {goal : Goal I u s} (tree : profile.reader.Tree s .raw) : RuleOperands profile ctx goal .jTerm
  | aTerm {s : Scope} {ctx : Ctx I u s} {goal : Goal I u s} (tree : profile.reader.Tree s .raw) : RuleOperands profile ctx goal .aTerm
  | aComponentTerm {s : Scope} {ctx : Ctx I u s} {goal : Goal I u s} (tree : profile.reader.Tree s .raw) : RuleOperands profile ctx goal .aComponentTerm
  | oJust {s : Scope} {ctx : Ctx I u s} {goal : Goal I u s} (reason : Reason I s) (child : CheckChild profile ctx .justification) :
      RuleOperands profile ctx goal .oJust
  | showStep {s : Scope} {ctx : Ctx I u s} {goal : Goal I u s} (tree : profile.reader.Tree s .stated)
      (child : CheckChild profile ctx .obligation) : RuleOperands profile ctx goal .showStep
  | letVar {s : Scope} {ctx : Ctx I u s} {goal : Goal I u s} (x : BinderId) (name : Option Ident) (tree : profile.reader.Tree s .stated)
      (child : (inner : Ctx I u (x :: s)) → CheckChild profile inner .proof) :
      RuleOperands profile ctx goal .letVar
  | oBlock {s : Scope} {ctx : Ctx I u s} {goal : Goal I u s}
      (reason : Reason I s)
      (check : CheckChild profile ctx .proof) : RuleOperands profile ctx goal .oBlock
  | aHole {s : Scope} {ctx : Ctx I u s} {goal : Goal I u s}
      (site : BinderId) : RuleOperands profile ctx goal .aHole
  | aCloser {s : Scope} {ctx : Ctx I u s} {goal : Goal I u s}
      (check : (g : Goal I u s) → Work (Derivation profile ctx g.claim .jCloser)) : RuleOperands profile ctx goal .aCloser
  | aComponentJust {s : Scope} {ctx : Ctx I u s} {goal : Goal I u s}
      (check : CheckChild profile ctx .justification) : RuleOperands profile ctx goal .aComponentJust
  | haveStep {s : Scope} {ctx : Ctx I u s} {goal : Goal I u s}
      (mode : HaveMode)
      (h : Binder)
      (tree : profile.reader.Tree s .stated)
      (prove : CheckChild profile ctx .obligation)
      (body : (inner : Ctx I u (h.id :: s)) → CheckChild profile inner .proof) : RuleOperands profile ctx goal .haveStep
  | sufficesStep {s : Scope} {ctx : Ctx I u s} {goal : Goal I u s}
      (site : BinderId)
      (tree : profile.reader.Tree s .stated)
      (prove : CheckChild profile ctx .obligation)
      (body : CheckChild profile ctx .proof) : RuleOperands profile ctx goal .sufficesStep
  | supposeStep {s : Scope} {ctx : Ctx I u s} {goal : Goal I u s}
      (h : Binder)
      (tree : profile.reader.Tree s .stated)
      (body : (inner : Ctx I u (h.id :: s)) → CheckChild profile inner .proof) : RuleOperands profile ctx goal .supposeStep
  | takeStep {s : Scope} {ctx : Ctx I u s} {goal : Goal I u s} (name : Option Ident)
      (tree : profile.reader.Tree s .stated)
      (body : CheckChild profile ctx .proof) : RuleOperands profile ctx goal .takeStep
  | chooseStep {s : Scope} {ctx : Ctx I u s} {goal : Goal I u s}
      (x : Binder)
      (h : Binder)
      (domain : profile.reader.Tree s .stated)
      (property : profile.reader.Tree (x.id :: s) .stated)
      (prove : CheckChild profile ctx .obligation)
      (body : (inner : Ctx I u (h.id :: x.id :: s)) → CheckChild profile inner .proof) : RuleOperands profile ctx goal .chooseStep
  | letDef {s : Scope} {ctx : Ctx I u s} {goal : Goal I u s}
      (x : Binder)
      (h : Binder)
      (tree : profile.reader.Tree s .stated)
      (body : (inner : Ctx I u (h.id :: x.id :: s)) → CheckChild profile inner .proof) : RuleOperands profile ctx goal .letDef
  | jApp {s : Scope} {ctx : Ctx I u s} {goal : Goal I u s}
      (site : BinderId)
      (arguments : Array (CheckChild profile ctx .argument)) : RuleOperands profile ctx goal .jApp
  | jTuple {s : Scope} {ctx : Ctx I u s} {goal : Goal I u s}
      (components : Array (CheckChild profile ctx .aComponent)) : RuleOperands profile ctx goal .jTuple
  | jCloser {s : Scope} {ctx : Ctx I u s} {goal : Goal I u s}
      (site : BinderId)
      (call : CallInput profile ctx) : RuleOperands profile ctx goal .jCloser
  | splitStep {s : Scope} {ctx : Ctx I u s} {goal : Goal I u s}
      (labels : Array Binder)
      (parts : Array ({w : Scope} → (inner : Ctx I u w) → CheckChild profile inner .proof)) : RuleOperands profile ctx goal .splitStep
  | casesStep {s : Scope} {ctx : Ctx I u s} {goal : Goal I u s}
      (cases : CasesInput profile s)
      (side : Option (CheckChild profile ctx .obligation))
      (arms : Array ({w : Scope} → (inner : Ctx I u w) → CheckChild profile inner .proof)) : RuleOperands profile ctx goal .casesStep

private structure ComparedClaim (profile : Profile I u) (ctx : Ctx I u s) (goal : Tm I u s)
    (tree : profile.reader.Tree s .stated) extends ReadClaim profile ctx tree where
  sameGoal : Conversion ctx prop claim.term goal

private structure ComparedDomain (profile : Profile I u) (ctx : Ctx I u s) (x : BinderId)
    (tree : profile.reader.Tree s .stated) where
  frame : ProductFrame profile ctx x tree
  sameDomain : Conversion ctx frame.sort frame.domain.term frame.exposedDomain

variable {goal : Goal I u s}

/-- Maps each `(rule, stage)` pair to the exact intermediate evidence available upon reaching that
stage in `runRule`. -/
private def Evidence : {k : Kind} → {r : RuleId k} → RuleOperands profile ctx goal r → RuleStage r → Type
  | _, _, _, .start => Unit
  | _, _, .jTerm tree, .ready => Written profile ctx tree (some goal.claim)
  | _, _, .aTerm tree, .ready => Written profile ctx tree (some goal.claim)
  | _, _, .aComponentTerm tree, .ready => Written profile ctx tree (some goal.claim)
  | _, _, .oJust .., .justified | _, _, .oJust .., .ready => Child profile ctx goal.claim .justification
  | _, _, .showStep tree _, .claimRead => ReadClaim profile ctx tree
  | _, _, .showStep tree _, .goalCompared => ComparedClaim profile ctx goal.claim tree
  | _, _, .showStep tree _, .ready => (c : ComparedClaim profile ctx goal.claim tree) × Child profile ctx c.claim.term .obligation
  | _, _, .letVar _ _ tree _, .domainRead => Written profile ctx tree none
  | _, _, .letVar _ _ tree _, .domainTyped => Written profile ctx tree none × Level u × Tm I u s
  | _, _, .letVar x _ tree _, .extended => LetFrame profile ctx x tree
  | _, _, .letVar x _ tree _, .product => ProductFrame profile ctx x tree
  | _, _, .letVar x _ tree _, .domainCompared | _, _, .letVar x _ tree _, .dataChecked =>
    ComparedDomain profile ctx x tree
  | _, _, .letVar x _ tree _, .ready =>
    (c : ComparedDomain profile ctx x tree) × Child profile c.frame.inner c.frame.body.claim .proof
  | _, _, .oBlock _ _, RuleStage.oBlock.proves =>
    Child profile ctx goal.claim .proof
  | _, _, .oBlock _ _, .ready =>
    Child profile ctx goal.claim .proof
  | _, _, .aHole _, RuleStage.aHole.dataType =>
    Unit
  | _, _, .aHole _, .ready =>
    Tm I u s
  | _, _, .aCloser _, RuleStage.aCloser.proposition =>
    Unit
  | _, _, .aCloser _, .ready =>
    Derivation profile ctx goal.claim .jCloser
  | _, _, .aComponentJust _, RuleStage.aComponentJust.proposition =>
    Unit
  | _, _, .aComponentJust _, .ready =>
    Child profile ctx goal.claim .justification
  | _, _, .haveStep _ _ tree _ _, RuleStage.haveStep.readsClaim =>
    ReadClaim profile ctx tree
  | _, _, .haveStep _ h tree _ _, RuleStage.haveStep.fresh =>
    Hypothesis profile ctx h tree
  | _, _, .haveStep _ h tree _ _, RuleStage.haveStep.provesClaim =>
    (f : Hypothesis profile ctx h tree) × Child profile ctx f.claim.term .obligation
  | _, _, .haveStep _ h tree _ _, RuleStage.haveStep.continues =>
    HaveChildren profile ctx goal.claim h tree
  | _, _, .haveStep _ h tree _ _, .ready =>
    HaveChildren profile ctx goal.claim h tree
  | _, _, .sufficesStep _ tree _ _, RuleStage.sufficesStep.readsClaim =>
    ReadClaim profile ctx tree
  | _, _, .sufficesStep _ tree _ _, RuleStage.sufficesStep.provesReduction =>
    ReadClaim profile ctx tree × (arrow : Tm I u s) × Child profile ctx arrow .obligation
  | _, _, .sufficesStep _ tree _ _, .ready =>
    (f : ReadClaim profile ctx tree) × (arrow : Tm I u s) × Child profile ctx arrow .obligation × Child profile ctx f.claim.term .proof
  | _, _, .supposeStep _ tree _, RuleStage.supposeStep.readsClaim =>
    ReadClaim profile ctx tree
  | _, _, .supposeStep h tree _, RuleStage.supposeStep.fresh =>
    Hypothesis profile ctx h tree
  | _, _, .supposeStep h tree _, RuleStage.supposeStep.exposesProduct =>
    OpenHypothesis profile ctx h tree
  | _, _, .supposeStep h tree _, RuleStage.supposeStep.sameDomain =>
    (f : OpenHypothesis profile ctx h tree) × Conversion ctx f.prop f.claim.term f.exposedDomain
  | _, _, .supposeStep h tree _, .ready =>
    (f : OpenHypothesis profile ctx h tree) × Conversion ctx f.prop f.claim.term f.exposedDomain × Child profile f.inner f.body.claim .proof
  | _, _, .takeStep _ _ _, RuleStage.takeStep.exposesExists =>
    TakeView I u s
  | _, _, .takeStep _ tree _, RuleStage.takeStep.readsWitness =>
    (f : TakeView I u s) × Written profile ctx tree (some f.domain)
  | _, _, .takeStep _ tree _, .ready =>
    (f : TakeView I u s) × Written profile ctx tree (some f.domain) × (target : Tm I u s) × Child profile ctx target .proof
  | _, _, .chooseStep _ _ domain _ _ _, RuleStage.chooseStep.readsDomain =>
    Written profile ctx domain none
  | _, _, .chooseStep _ _ domain _ _ _, RuleStage.chooseStep.typeDomain =>
    WitnessDomain profile ctx domain
  | _, _, .chooseStep x _ domain _ _ _, RuleStage.chooseStep.freshWitness =>
    WitnessFrame profile ctx x domain
  | _, _, .chooseStep x _ domain property _ _, RuleStage.chooseStep.readsProperty =>
    WitnessProperty profile ctx x domain property
  | _, _, .chooseStep x h domain property _ _, RuleStage.chooseStep.freshFact =>
    ChoiceFrame profile ctx x h domain property
  | _, _, .chooseStep x h domain property _ _, RuleStage.chooseStep.provesExistence =>
    (f : ChoiceFrame profile ctx x h domain property) × Child profile ctx f.existence.claim .obligation
  | _, _, .chooseStep x h domain property _ _, RuleStage.chooseStep.continues =>
    (f : ChoiceFrame profile ctx x h domain property) × Child profile ctx f.existence.claim .obligation × Child profile f.continuation f.target.claim .proof
  | _, _, .chooseStep x h domain property _ _, .ready =>
    (f : ChoiceFrame profile ctx x h domain property) × Child profile ctx f.existence.claim .obligation × Child profile f.continuation f.target.claim .proof
  | _, _, .letDef _ _ tree _, RuleStage.letDef.readsValue =>
    Written profile ctx tree none
  | _, _, .letDef _ _ tree _, RuleStage.letDef.typed =>
    Written profile ctx tree none
  | _, _, .letDef x _ tree _, RuleStage.letDef.freshName =>
    DefinitionFrame profile ctx x tree
  | _, _, .letDef x h tree _, RuleStage.letDef.freshEquation =>
    EquationFrame profile ctx x h tree
  | _, _, .letDef x h tree _, RuleStage.letDef.continues =>
    (f : EquationFrame profile ctx x h tree) × Child profile f.continuation f.target.claim .proof
  | _, _, .letDef x h tree _, .ready =>
    (f : EquationFrame profile ctx x h tree) × Child profile f.continuation f.target.claim .proof
  | _, _, .jApp _ _, RuleStage.jApp.application =>
    AppFrame profile ctx
  | _, _, .jApp _ _, RuleStage.jApp.checksArguments =>
    AppFrame profile ctx × Tm I u s × Array ((domain : Tm I u s) × Child profile ctx domain .argument)
  | _, _, .jApp _ _, .ready =>
    AppFrame profile ctx × Tm I u s × Array ((domain : Tm I u s) × Child profile ctx domain .argument)
  | _, _, .jTuple _, RuleStage.jTuple.tuple =>
    TupleView I u s
  | _, _, .jTuple components, RuleStage.jTuple.termCount =>
    TupleView I u s × Vector (CheckChild profile ctx .aComponent) components.size
  | _, _, .jTuple components, RuleStage.jTuple.fieldCount =>
    TupleView I u s × Vector (CheckChild profile ctx .aComponent) components.size
  | _, _, .jTuple _, .ready =>
    TupleView I u s × Tm I u s × Array ((domain : Tm I u s) × Child profile ctx domain .aComponent)
  | _, _, .jCloser site _, RuleStage.jCloser.closer =>
    CallFrame profile ctx goal.claim site
  | _, _, .jCloser site _, RuleStage.jCloser.typed =>
    CheckedCall profile ctx goal.claim site
  | _, _, .jCloser site _, RuleStage.jCloser.usesFacts =>
    CheckedCall profile ctx goal.claim site
  | _, _, .jCloser site _, .ready =>
    CheckedCall profile ctx goal.claim site
  | _, _, .splitStep _ _, RuleStage.splitStep.split =>
    TupleView I u s
  | _, _, .splitStep _ _, RuleStage.splitStep.fieldCount =>
    TupleView I u s
  | _, _, .splitStep _ _, .ready =>
    TupleView I u s × Tm I u s × Array (Packed profile .proof)
  | _, _, .casesStep _ _ _, RuleStage.casesStep.casesInstance =>
    CasesPlan profile ctx
  | _, _, .casesStep _ _ _, RuleStage.casesStep.sidePresent =>
    (plan : CasesPlan profile ctx) × SideCheck profile ctx plan.side
  | _, _, .casesStep _ _ _, RuleStage.casesStep.provesSide =>
    (plan : CasesPlan profile ctx) × SideProof profile ctx plan.side
  | _, _, .casesStep _ _ _, RuleStage.casesStep.armCount =>
    (plan : CasesPlan profile ctx) × SideProof profile ctx plan.side ×
      Vector ({w : Scope} → (inner : Ctx I u w) → CheckChild profile inner .proof) plan.input.arms.size
  | _, _, .casesStep _ _ _, .ready =>
    (plan : CasesPlan profile ctx) × SideProof profile ctx plan.side × Tm I u s × Array (Packed profile .proof)

-- Elaborating the exhaustive, dependently indexed table is larger than a single row.
set_option maxHeartbeats 800000 in
/-- Executes one `RuleProgram` step by step, checking every premise in `Clauses.lean` order and
returning a sealed `Derivation` at `.assemble`. -/
private def runRule : {k : Kind} → {r : RuleId k} → {stage : RuleStage r} → RuleProgram r stage →
    (input : RuleOperands profile ctx goal r) → Evidence input stage → Work (Derivation profile ctx goal.claim r)
  | _, _, _, .readsTerm next, .jTerm tree, _ => do
    runRule next (.jTerm tree) (← readWritten profile.reader ctx tree (some goal.claim))
  | _, _, _, .readsArgument next, .aTerm tree, _ => do
    runRule next (.aTerm tree) (← readWritten profile.reader ctx tree (some goal.claim))
  | _, _, _, .readsComponent next, .aComponentTerm tree, _ => do
    runRule next (.aComponentTerm tree) (← readWritten profile.reader ctx tree (some goal.claim))
  | _, _, _, .justifies next, .oJust reason childCheck, _ => do runRule next (.oJust reason childCheck) (← childCheck goal)
  | _, _, _, .meetsReason next, .oJust reason childCheck, child => do
    profile.language.met profile.reader ctx reason child.2.value
    runRule next (.oJust reason childCheck) child
  | _, _, _, .readsClaim next, .showStep tree prove, _ => do
    runRule next (.showStep tree prove) (← statedClaim profile ctx tree)
  | _, _, _, .sameGoal next, .showStep tree prove, claim => do
    let same ← profile.reader.conversion ctx (.succ .zero) claim.prop claim.claim.term goal.claim
    runRule next (.showStep tree prove) ⟨claim, same⟩
  | _, _, _, .provesClaim next, .showStep tree prove, claim => do
    runRule next (.showStep tree prove) ⟨claim, ← prove claim.claim.goal⟩
  | _, _, _, .readsDomain next, .letVar x name tree checkBody, _ => do
    runRule next (.letVar x name tree checkBody) (← readWritten profile.reader ctx tree none)
  | _, _, _, .typeDomain next, .letVar x name tree checkBody, domain => do
    let .sort level ← (← domain.type.whnf (profile.reader.reduction ctx)).view | refuse "Let requires a type"
    let sort ← Tm.build (.sort level)
    profile.reader.checkType ctx domain.term sort
    runRule next (.letVar x name tree checkBody) (domain, level, sort)
  | _, _, _, .fresh next, .letVar x name tree checkBody, (domain, level, sort) => do
    let inner ← introduceWritten profile ctx ⟨x, name⟩ domain.term (profile.reader.classAtSort ctx level)
    runRule next (.letVar x name tree checkBody) ⟨domain, level, sort, inner⟩
  | _, _, _, .exposesProduct next, .letVar x name tree checkBody, frame => do
    let some ⟨_, exposed, body⟩ ← goal.product? (profile.reader.reduction ctx) | refuse "Let requires a product"
    runRule next (.letVar x name tree checkBody) ⟨frame, exposed.claim, ← body.openAs x⟩
  | _, _, _, .sameDomain next, .letVar x name tree checkBody, frame => do
    let same ← profile.reader.conversion ctx (.succ frame.level) frame.sort frame.domain.term frame.exposedDomain
    runRule next (.letVar x name tree checkBody) ⟨frame, same⟩
  | _, _, _, .dataDomain next, .letVar x name tree checkBody, c => do
    let .assumption (.data _) _ ← c.frame.inner.lookup .here | refuse "Let requires a data domain"
    runRule next (.letVar x name tree checkBody) c
  | _, _, _, .continues next, .letVar x name tree checkBody, c => do
    runRule next (.letVar x name tree checkBody) ⟨c, ← checkBody c.frame.inner c.frame.body⟩
  | _, _, _, .assemble, .jTerm tree, read => return .jTerm tree read
  | _, _, _, .assemble, .aTerm tree, read => return .aTerm tree read
  | _, _, _, .assemble, .aComponentTerm tree, read => return .aComponentTerm tree read
  | _, _, _, .assemble, .oJust reason _, checked => return .oJust reason checked.2 checked.2.value
  | _, _, _, .assemble, .showStep tree _, checked => do
    let ⟨c, _, child⟩ := checked
    profile.reader.checkType ctx child.value goal.claim
    return .showStep tree c.prop c.claim c.sameGoal child child.value
  | _, _, _, .assemble, .letVar x name tree _, checked => do
    let ⟨c, _, child⟩ := checked
    let value ← Binder.lam ⟨x, name⟩ c.frame.domain.term child.value
    profile.reader.checkType ctx value goal.claim
    return .letVar x name tree c.frame c.sameDomain child value
  | _, _, _, RuleProgram.oBlock.proves next, .oBlock reason check, _ => do
    runRule next (.oBlock reason check) (← check goal)
  | _, _, _, RuleProgram.oBlock.meetsReason next, .oBlock reason check, child => do
    profile.language.met profile.reader ctx reason child.2.value
    runRule next (.oBlock reason check) child
  | _, _, _, .assemble, .oBlock reason _, checked => do
    let ⟨_, child⟩ := checked
    return .oBlock reason child child.value
  | _, _, _, RuleProgram.aHole.dataType next, .aHole site, _ => do
    profile.reader.requireData ctx goal.claim
    runRule next (.aHole site) ()
  | _, _, _, RuleProgram.aHole.typed next, .aHole site, _ => do
    let value ← profile.data.filler ctx goal.claim site
    profile.reader.checkType ctx value goal.claim
    runRule next (.aHole site) value
  | _, _, _, .assemble, .aHole site, value => do
    return .aHole site value
  | _, _, _, RuleProgram.aCloser.proposition next, .aCloser check, _ => do
    profile.reader.checkType ctx goal.claim (← Tm.build (.sort .zero))
    runRule next (.aCloser check) ()
  | _, _, _, RuleProgram.aCloser.justifies next, .aCloser check, _ => do
    runRule next (.aCloser check) (← check goal)
  | _, _, _, .assemble, .aCloser _, child => do
    return .aCloser child child.value
  | _, _, _, RuleProgram.aComponentJust.proposition next, .aComponentJust check, _ => do
    profile.reader.checkType ctx goal.claim (← Tm.build (.sort .zero))
    runRule next (.aComponentJust check) ()
  | _, _, _, RuleProgram.aComponentJust.justifies next, .aComponentJust check, _ => do
    runRule next (.aComponentJust check) (← check goal)
  | _, _, _, .assemble, .aComponentJust _, checked => do
    let ⟨_, child⟩ := checked
    return .aComponentJust child child.value
  | _, _, _, RuleProgram.haveStep.readsClaim next, .haveStep mode h tree prove runBody, _ => do
    runRule next (.haveStep mode h tree prove runBody) (← statedClaim profile ctx tree)
  | _, _, _, RuleProgram.haveStep.fresh next, .haveStep mode h tree prove runBody, claim => do
    runRule next (.haveStep mode h tree prove runBody) ⟨claim, ← assumeFact profile ctx h claim.claim.term⟩
  | _, _, _, RuleProgram.haveStep.provesClaim next, .haveStep mode h tree prove runBody, f => do
    runRule next (.haveStep mode h tree prove runBody) ⟨f, ← prove f.claim.goal⟩
  | _, _, _, RuleProgram.haveStep.continues next, .haveStep mode h tree prove runBody, checked => do
    let ⟨f, obligation⟩ := checked
    let target ← goal.weaken h.id
    runRule next (.haveStep mode h tree prove runBody) ⟨f, target.claim, obligation, ← runBody f.inner target⟩
  | _, _, _, RuleProgram.haveStep.usesClaim next, .haveStep mode h tree prove runBody, c => do
    match mode with
    | .remark => pure ()
    | .argument =>
      unless ← profile.language.usesEither profile.reader c.frame.inner c.body.2.value h.id h.id do refuse "the continuation omits the claim"
    runRule next (.haveStep mode h tree prove runBody) c
  | _, _, _, .assemble, .haveStep mode h tree _ body, c => do
    let value ← note h c.frame.claim.term goal.claim c.obligation.2.value c.body.2.value
    profile.reader.checkType ctx value goal.claim
    return .haveStep mode h tree c.frame c.target c.obligation.2 c.body.2 value
  | _, _, _, RuleProgram.sufficesStep.readsClaim next, .sufficesStep site tree prove runBody, _ => do
    runRule next (.sufficesStep site tree prove runBody) (← statedClaim profile ctx tree)
  | _, _, _, RuleProgram.sufficesStep.provesReduction next, .sufficesStep site tree prove runBody, f => do
    let arrow ← Goal.implies site f.claim.goal goal
    runRule next (.sufficesStep site tree prove runBody) ⟨f, arrow.claim, ← prove arrow⟩
  | _, _, _, RuleProgram.sufficesStep.continues next, .sufficesStep site tree prove runBody, checked => do
    let ⟨f, arrow, reduction⟩ := checked
    runRule next (.sufficesStep site tree prove runBody) ⟨f, arrow, reduction, ← runBody f.claim.goal⟩
  | _, _, _, .assemble, .sufficesStep _ tree _ body, checked => do
    let ⟨f, arrow, reduction, body⟩ := checked
    let value ← applyRule `Arta.Rule.suffices #[] #[f.claim.term, goal.claim, reduction.2.value, body.2.value]
    profile.reader.checkType ctx value goal.claim
    return .sufficesStep tree f arrow reduction.2 body.2 value
  | _, _, _, RuleProgram.supposeStep.readsClaim next, .supposeStep h tree runBody, _ => do
    runRule next (.supposeStep h tree runBody) (← statedClaim profile ctx tree)
  | _, _, _, RuleProgram.supposeStep.fresh next, .supposeStep h tree runBody, f => do
    runRule next (.supposeStep h tree runBody) ⟨f, ← assumeFact profile ctx h f.claim.term⟩
  | _, _, _, RuleProgram.supposeStep.exposesProduct next, .supposeStep h tree runBody, f => do
    let some ⟨_, domain, tail⟩ ← goal.product? (profile.reader.reduction ctx) | refuse "Suppose requires a product"
    runRule next (.supposeStep h tree runBody) ⟨f, domain.claim, ← tail.openAs h.id⟩
  | _, _, _, RuleProgram.supposeStep.sameDomain next, .supposeStep h tree runBody, f => do
    runRule next (.supposeStep h tree runBody) ⟨f, ← profile.reader.conversion ctx (.succ .zero) f.prop f.claim.term f.exposedDomain⟩
  | _, _, _, RuleProgram.supposeStep.continues next, .supposeStep h tree runBody, checked => do
    let ⟨f, same⟩ := checked
    runRule next (.supposeStep h tree runBody) ⟨f, same, ← runBody f.inner f.body⟩
  | _, _, _, .assemble, .supposeStep h tree body, checked => do
    let ⟨f, same, body⟩ := checked
    let value ← h.lam f.claim.term body.2.value
    profile.reader.checkType ctx value goal.claim
    return .supposeStep h tree f same body.2 value
  | _, _, _, RuleProgram.takeStep.exposesExists next, .takeStep name tree runBody, _ => do
    runRule next (.takeStep name tree runBody) (← Core.checkTake.expose goal name (profile.reader.reduction ctx))
  | _, _, _, RuleProgram.takeStep.readsWitness next, .takeStep name tree runBody, f => do
    runRule next (.takeStep name tree runBody) ⟨f, ← readWritten profile.reader ctx tree (some f.domain)⟩
  | _, _, _, RuleProgram.takeStep.continues next, .takeStep name tree runBody, checked => do
    let ⟨f, read⟩ := checked
    let target ← f.body.instantiate read.term
    runRule next (.takeStep name tree runBody) ⟨f, read, target.claim, ← runBody target⟩
  | _, _, _, .assemble, .takeStep name tree body, checked => do
    let ⟨f, read, target, body⟩ := checked
    let value ← f.assemble read.term body.2.value
    profile.reader.checkType ctx value goal.claim
    return .takeStep tree name f read target body.2 value
  | _, _, _, RuleProgram.chooseStep.readsDomain next, .chooseStep x h domain property prove runBody, _ => do
    runRule next (.chooseStep x h domain property prove runBody) (← readWritten profile.reader ctx domain none)
  | _, _, _, RuleProgram.chooseStep.typeDomain next, .chooseStep x h domain property prove runBody, read => do
    let .sort level ← (← read.type.whnf (profile.reader.reduction ctx)).view | refuse "Choose requires a type"
    profile.reader.checkType ctx read.term (← Tm.build (.sort level))
    runRule next (.chooseStep x h domain property prove runBody) ⟨read, level⟩
  | _, _, _, RuleProgram.chooseStep.freshWitness next, .chooseStep x h domain property prove runBody, f => do
    let inner ← introduceWritten profile ctx x f.read.term (profile.reader.classAtSort ctx f.level)
    runRule next (.chooseStep x h domain property prove runBody) ⟨f, inner⟩
  | _, _, _, RuleProgram.chooseStep.readsProperty next, .chooseStep x h domain property prove runBody, f => do
    runRule next (.chooseStep x h domain property prove runBody) ⟨f, ← statedClaim profile f.inner property⟩
  | _, _, _, RuleProgram.chooseStep.freshFact next, .chooseStep x h domain property prove runBody, f => do
    let inner ← assumeFact profile f.inner h f.fact.claim.term
    let (predicate, existence) ← Goal.existsOf x.id x.name f.level f.read.term f.fact.claim.goal
    runRule next (.chooseStep x h domain property prove runBody) ⟨f, inner, ← (← goal.weaken x.id).weaken h.id, predicate, existence⟩
  | _, _, _, RuleProgram.chooseStep.provesExistence next, .chooseStep x h domain property prove runBody, f => do
    runRule next (.chooseStep x h domain property prove runBody) ⟨f, ← prove f.existence⟩
  | _, _, _, RuleProgram.chooseStep.continues next, .chooseStep x h domain property prove runBody, checked => do
    let ⟨f, existence⟩ := checked
    runRule next (.chooseStep x h domain property prove runBody) ⟨f, existence, ← runBody f.continuation f.target⟩
  | _, _, _, RuleProgram.chooseStep.usesWitnessOrFact next, .chooseStep x h domain property prove runBody, checked => do
    let ⟨f, _, body⟩ := checked
    unless ← profile.language.usesEither profile.reader f.continuation body.2.value x.id h.id do refuse "the continuation omits the witness and its fact"
    runRule next (.chooseStep x h domain property prove runBody) checked
  | _, _, _, .assemble, .chooseStep x h domain property _ body, checked => do
    let ⟨f, existence, body⟩ := checked
    let underH ← h.lam f.fact.claim.term body.2.value
    let underX ← x.lam f.read.term underH
    let value ← applyRule `Arta.Rule.choose #[f.level] #[f.read.term, f.predicate, goal.claim, existence.2.value, underX]
    profile.reader.checkType ctx value goal.claim
    return .chooseStep x h domain property f existence.2 body.2 value
  | _, _, _, RuleProgram.letDef.readsValue next, .letDef x h tree runBody, _ => do
    runRule next (.letDef x h tree runBody) (← readWritten profile.reader ctx tree none)
  | _, _, _, RuleProgram.letDef.typed next, .letDef x h tree runBody, read => do
    profile.reader.checkType ctx read.term read.type
    runRule next (.letDef x h tree runBody) read
  | _, _, _, RuleProgram.letDef.freshName next, .letDef x h tree runBody, read => do
    let inner ← introduceWritten profile ctx x read.type (profile.reader.domainClass ctx read.type) (some read.term)
    runRule next (.letDef x h tree runBody) ⟨read, inner⟩
  | _, _, _, RuleProgram.letDef.freshEquation next, .letDef x h tree runBody, f => do
    runRule next (.letDef x h tree runBody) (← definitionEquation f h goal)
  | _, _, _, RuleProgram.letDef.continues next, .letDef x h tree runBody, f => do
    runRule next (.letDef x h tree runBody) ⟨f, ← runBody f.continuation f.target⟩
  | _, _, _, RuleProgram.letDef.typeDomain next, .letDef x h tree runBody, checked => do
    let f := checked.1
    profile.reader.checkType ctx f.read.type (← Tm.build (.sort f.level))
    runRule next (.letDef x h tree runBody) checked
  | _, _, _, .assemble, .letDef x h tree body, checked => do
    let ⟨f, body⟩ := checked
    let rest ← note h f.equation (← goal.claim.weaken x.id) f.reflexivity body.2.value
    let value ← x.letE f.read.type f.read.term rest
    profile.reader.checkType ctx value goal.claim
    return .letDef x h tree f body.2 value
  | _, _, _, RuleProgram.jApp.application next, .jApp site arguments, _ => do
    runRule next (.jApp site arguments) (← prepareApplication profile ctx goal.claim site arguments.size)
  | _, _, _, RuleProgram.jApp.checksArguments next, .jApp site arguments, f => do
    let (value, children) ← checkSpine profile ctx f arguments
    runRule next (.jApp site arguments) (f, value, children)
  | _, _, _, RuleProgram.jApp.typed next, .jApp site arguments, checked => do
    profile.reader.checkType ctx checked.2.1 goal.claim
    runRule next (.jApp site arguments) checked
  | _, _, _, .assemble, .jApp site _, checked => do
    let ⟨f, value, children⟩ := checked
    return .jApp site f children.size (fun i => (children[i].1, children[i].2.1)) (fun i => children[i].2.2) value
  | _, _, _, RuleProgram.jTuple.tuple next, .jTuple components, _ => do
    runRule next (.jTuple components) (← tupleAt profile ctx goal)
  | _, _, _, RuleProgram.jTuple.termCount next, .jTuple components, tuple => do
    runRule next (.jTuple components) (tuple, components.toVector)
  | _, _, _, RuleProgram.jTuple.fieldCount next, .jTuple components, checked => do
    unless checked.2.size == checked.1.fields do refuse "wrong number of tuple components"
    runRule next (.jTuple components) checked
  | _, _, _, RuleProgram.jTuple.checksFields next, .jTuple components, checked => do
    let ⟨tuple, fields⟩ := checked
    let mut value := tuple.constructor
    let mut type := tuple.remaining
    let mut children := #[]
    for check in fields.toArray do
      let some ⟨_, domain, tail⟩ ← type.product? | refuse "missing tuple field"
      let child ← check domain
      value ← Tm.build (.app value child.2.value)
      type ← tail.instantiate child.2.value
      children := children.push ⟨domain.claim, child⟩
    profile.reader.checkType ctx value goal.claim
    runRule next (.jTuple components) (tuple, value, children)
  | _, _, _, .assemble, .jTuple _, checked => do
    let ⟨tuple, value, children⟩ := checked
    return .jTuple tuple children.size (fun i => (children[i].1, children[i].2.1)) (fun i => children[i].2.2) value
  | _, _, _, RuleProgram.jCloser.closer next, .jCloser site call, _ => do
    runRule next (.jCloser site call) (← prepareCall profile ctx goal.claim site call)
  | _, _, _, RuleProgram.jCloser.typed next, .jCloser site call, f => do
    runRule next (.jCloser site call) (← f.checkReturned)
  | _, _, _, RuleProgram.jCloser.usesFacts next, .jCloser site call, checked => do
    checked.usesFacts
    runRule next (.jCloser site call) checked
  | _, _, _, RuleProgram.jCloser.usesResults next, .jCloser site call, checked => do
    checked.usesResults
    runRule next (.jCloser site call) checked
  | _, _, _, .assemble, .jCloser site call, checked => do
    return .jCloser site call checked checked.value
  | _, _, _, RuleProgram.splitStep.split next, .splitStep labels parts, _ => do
    runRule next (.splitStep labels parts) (← splitAt profile ctx goal labels)
  | _, _, _, RuleProgram.splitStep.fieldCount next, .splitStep labels parts, tuple => do
    unless labels.size == tuple.fields && parts.size == labels.size do refuse "wrong number of split parts"
    runRule next (.splitStep labels parts) tuple
  | _, _, _, RuleProgram.splitStep.provesParts next, .splitStep labels parts, tuple => do
    let (value, children) ← proveParts profile (fun i {_} inner target => do
      let some prove := parts[i]? | refuse "missing part proof"
      let child ← prove inner target
      return (child.2.value, packChild inner target.claim child)) ctx tuple.exposed tuple.constructor tuple.remaining labels.toList 0
    profile.reader.checkType ctx value goal.claim
    runRule next (.splitStep labels parts) (tuple, value, children.toArray)
  | _, _, _, .assemble, .splitStep labels _, checked => do
    let ⟨tuple, value, children⟩ := checked
    return .splitStep labels tuple children.size (fun i => children[i].1) (fun i => children[i].2) value
  | _, _, _, RuleProgram.casesStep.casesInstance next, .casesStep cases runSide arms, _ => do
    runRule next (.casesStep cases runSide arms) (← casesAt profile ctx goal cases)
  | _, _, _, RuleProgram.casesStep.sidePresent next, .casesStep cases runSide arms, plan => do
    runRule next (.casesStep cases runSide arms) ⟨plan, ← sidePresence runSide plan.side⟩
  | _, _, _, RuleProgram.casesStep.provesSide next, .casesStep cases runSide arms, checked => do
    let ⟨plan, check⟩ := checked
    runRule next (.casesStep cases runSide arms) ⟨plan, ← proveSide check⟩
  | _, _, _, RuleProgram.casesStep.armCount next, .casesStep cases runSide arms, checked => do
    let ⟨plan, sideChild⟩ := checked
    if counted : arms.size = plan.input.arms.size then
      runRule next (.casesStep cases runSide arms) ⟨plan, sideChild, ⟨arms, counted⟩⟩
    else refuse "wrong number of arm proofs"
  | _, _, _, RuleProgram.casesStep.provesArms next, .casesStep cases runSide arms, checked => do
    let ⟨plan, sideChild, proofs⟩ := checked
    let proved ← plan.arms.mapM fun arm => do
      let child ← proofs[arm.sourceIndex] arm.branch.ctx arm.goal
      return (← arm.branch.close .lam child.2.value, packChild arm.branch.ctx arm.goal.claim child)
    let value ← plan.assemble (proved.map (·.1)) sideChild.term
    profile.reader.checkType ctx value goal.claim
    runRule next (.casesStep cases runSide arms) ⟨plan, sideChild, value, (proved.map (·.2)).toArray⟩
  | _, _, _, .assemble, .casesStep _ _ _, checked => do
    let ⟨plan, sideChild, value, children⟩ := checked
    return .casesStep plan (fun q h => (sideChild.childAt q h).1) (fun q h => (sideChild.childAt q h).2)
      children.size (fun i => children[i].1) (fun i => children[i].2) value

termination_by structural _ _ _ program _ _ => program

/-! ## Sealed Interpreter and Public Entry Points

`RuleInterpreter.fixed` hides `runRule` behind a `private` field so `evalRule` and the 21
`check*` wrappers below can expose which `ruleClause` they invoke while preventing external code
from constructing derivations via custom `RuleProgram`s. -/

/-- The sealed interpreter gives evalRule access to the implementation at
the table's chosen program. Its only public operation takes a fixed rule ID. -/
structure RuleInterpreter where
  private mk ::
  private run : {I : Frozen} → {u : Nat} → {s : Scope} → {profile : Profile I u} →
    {ctx : Ctx I u s} → {goal : Goal I u s} → {k : Kind} → {r : RuleId k} → RuleClause r →
    RuleOperands profile ctx goal r → Work (Derivation profile ctx goal.claim r)

/-- The sole `RuleInterpreter` instance, invoking `runRule` from empty initial evidence. -/
def RuleInterpreter.fixed : RuleInterpreter := ⟨fun clause input => runRule clause input ()⟩

/-- Runs the canonical `ruleClause r` on `input` through `RuleInterpreter.fixed`. -/
@[expose] def evalRule (r : RuleId k) (input : RuleOperands profile ctx goal r) : Work (Derivation profile ctx goal.claim r) :=
  RuleInterpreter.fixed.casesOn fun run => run (ruleClause r) input

@[expose] def checkJTerm (profile : Profile I u) (ctx : Ctx I u s) (goal : Goal I u s) (tree : profile.reader.Tree s .raw) :=
  evalRule .jTerm (.jTerm (ctx := ctx) (goal := goal) tree)

@[expose] def checkATerm (profile : Profile I u) (ctx : Ctx I u s) (goal : Goal I u s) (tree : profile.reader.Tree s .raw) :=
  evalRule .aTerm (.aTerm (ctx := ctx) (goal := goal) tree)

@[expose] def checkAComponentTerm (profile : Profile I u) (ctx : Ctx I u s) (goal : Goal I u s)
    (tree : profile.reader.Tree s .raw) :=
  evalRule .aComponentTerm (.aComponentTerm (ctx := ctx) (goal := goal) tree)

@[expose] def checkOJust (profile : Profile I u) (ctx : Ctx I u s) (goal : Goal I u s)
    (reason : Reason I s) (child : CheckChild profile ctx .justification) :=
  evalRule .oJust (.oJust (goal := goal) reason child)

@[expose] def checkShow (profile : Profile I u) (ctx : Ctx I u s) (goal : Goal I u s)
    (tree : profile.reader.Tree s .stated) (child : CheckChild profile ctx .obligation) :=
  evalRule .showStep (.showStep (goal := goal) tree child)

@[expose] def checkLet (profile : Profile I u) (ctx : Ctx I u s) (goal : Goal I u s)
    (x : BinderId) (name : Option Ident) (tree : profile.reader.Tree s .stated)
    (child : (inner : Ctx I u (x :: s)) → CheckChild profile inner .proof) :=
  evalRule .letVar (.letVar (ctx := ctx) (goal := goal) x name tree child)

@[expose] def checkOBlock (profile : Profile I u) (ctx : Ctx I u s) (goal : Goal I u s)
    (reason : Reason I s)
    (check : CheckChild profile ctx .proof) :=
  evalRule .oBlock (.oBlock (ctx := ctx) (goal := goal) reason check)

@[expose] def checkAHole (profile : Profile I u) (ctx : Ctx I u s) (goal : Goal I u s)
    (site : BinderId) :=
  evalRule (profile := profile) .aHole (.aHole (ctx := ctx) (goal := goal) site)

@[expose] def checkACloser (profile : Profile I u) (ctx : Ctx I u s) (goal : Goal I u s)
    (check : (g : Goal I u s) → Work (Derivation profile ctx g.claim .jCloser)) :=
  evalRule .aCloser (.aCloser (ctx := ctx) (goal := goal) check)

@[expose] def checkAJust (profile : Profile I u) (ctx : Ctx I u s) (goal : Goal I u s)
    (check : CheckChild profile ctx .justification) :=
  evalRule .aComponentJust (.aComponentJust (ctx := ctx) (goal := goal) check)

@[expose] def checkHave (profile : Profile I u) (ctx : Ctx I u s) (goal : Goal I u s)
    (mode : HaveMode)
    (h : Binder)
    (tree : profile.reader.Tree s .stated)
    (prove : CheckChild profile ctx .obligation)
    (body : (inner : Ctx I u (h.id :: s)) → CheckChild profile inner .proof) :=
  evalRule .haveStep (.haveStep (ctx := ctx) (goal := goal) mode h tree prove body)

@[expose] def checkSuffices (profile : Profile I u) (ctx : Ctx I u s) (goal : Goal I u s)
    (site : BinderId)
    (tree : profile.reader.Tree s .stated)
    (prove : CheckChild profile ctx .obligation)
    (body : CheckChild profile ctx .proof) :=
  evalRule .sufficesStep (.sufficesStep (ctx := ctx) (goal := goal) site tree prove body)

@[expose] def checkSuppose (profile : Profile I u) (ctx : Ctx I u s) (goal : Goal I u s)
    (h : Binder)
    (tree : profile.reader.Tree s .stated)
    (body : (inner : Ctx I u (h.id :: s)) → CheckChild profile inner .proof) :=
  evalRule .supposeStep (.supposeStep (ctx := ctx) (goal := goal) h tree body)

@[expose] def checkTake (profile : Profile I u) (ctx : Ctx I u s) (goal : Goal I u s) (name : Option Ident)
    (tree : profile.reader.Tree s .stated)
    (body : CheckChild profile ctx .proof) :=
  evalRule .takeStep (.takeStep (ctx := ctx) (goal := goal) name tree body)

@[expose] def checkChoose (profile : Profile I u) (ctx : Ctx I u s) (goal : Goal I u s)
    (x : Binder)
    (h : Binder)
    (domain : profile.reader.Tree s .stated)
    (property : profile.reader.Tree (x.id :: s) .stated)
    (prove : CheckChild profile ctx .obligation)
    (body : (inner : Ctx I u (h.id :: x.id :: s)) → CheckChild profile inner .proof) :=
  evalRule .chooseStep (.chooseStep (ctx := ctx) (goal := goal) x h domain property prove body)

@[expose] def checkLetDef (profile : Profile I u) (ctx : Ctx I u s) (goal : Goal I u s)
    (x : Binder)
    (h : Binder)
    (tree : profile.reader.Tree s .stated)
    (body : (inner : Ctx I u (h.id :: x.id :: s)) → CheckChild profile inner .proof) :=
  evalRule .letDef (.letDef (ctx := ctx) (goal := goal) x h tree body)

@[expose] def checkJApp (profile : Profile I u) (ctx : Ctx I u s) (goal : Goal I u s)
    (site : BinderId)
    (arguments : Array (CheckChild profile ctx .argument)) :=
  evalRule .jApp (.jApp (ctx := ctx) (goal := goal) site arguments)

@[expose] def checkJTuple (profile : Profile I u) (ctx : Ctx I u s) (goal : Goal I u s)
    (components : Array (CheckChild profile ctx .aComponent)) :=
  evalRule .jTuple (.jTuple (ctx := ctx) (goal := goal) components)

@[expose] def checkJCloser (profile : Profile I u) (ctx : Ctx I u s) (goal : Goal I u s)
    (site : BinderId)
    (call : CallInput profile ctx) :=
  evalRule .jCloser (.jCloser (ctx := ctx) (goal := goal) site call)

@[expose] def checkSplit (profile : Profile I u) (ctx : Ctx I u s) (goal : Goal I u s)
    (labels : Array Binder)
    (parts : Array ({w : Scope} → (inner : Ctx I u w) → CheckChild profile inner .proof)) :=
  evalRule .splitStep (.splitStep (ctx := ctx) (goal := goal) labels parts)

@[expose] def checkCases (profile : Profile I u) (ctx : Ctx I u s) (goal : Goal I u s)
    (cases : CasesInput profile s)
    (side : Option (CheckChild profile ctx .obligation))
    (arms : Array ({w : Scope} → (inner : Ctx I u w) → CheckChild profile inner .proof)) :=
  evalRule .casesStep (.casesStep (ctx := ctx) (goal := goal) cases side arms)

end ArtaEngine.Rules

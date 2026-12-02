/-!
# The term model

What of Lean's proof term correspondence speaks of: the skeleton of `Arta.Rule` applications that ArtaReader builds, and at its leaves
the justifications, as first-order terms. Every assertion a ArtaReader text makes about a proof is
about which rule a node applies or which names a leaf uses, so the model keeps what `uses` reads
and nothing more: references to constants and to the context's variables, application, binding,
projection, and literals. Universe levels and metadata are not represented.

A binder keeps the name Lean gives it, so that the check
of an extraction, which compares the term a skeleton denotes with the kernel term erased, confirms
the names the skeleton reports for its binders (`Bind.name`), which the relation reads. Nothing
else reads a binder's name: a term is matched by its shape, which a pattern reads without the
name, and compared with another by the kernel's equality (`Judgments.conv`), which is
α-equivalence and more; the terms the relation builds itself bind `Lean.Name.anonymous`. Until  one row compared a text's formula by `=`, `Matches.contradicts` after
`Matches.byContradiction`; it compares by the kernel's equality now. The obligation of
`Matches.exist` now uses the skeleton's property abstracted over its witness, as `existSeveral`
does; the statement comparison independently checks the written property by conversion.
`Matches.obtain` compares the two internal copies of its equation up to lambda, pi, and let
bound names (`Term.alphaEq`), retaining the names of the actual obtain binders. No reading of
a text's formula requires structural equality of its internal bound names.

`uses` is the model's counterpart of ArtaReader's `usesCitation` and `usesFact`, and must agree with
them on the corpus: a binding the proof never uses does not count (`have := X; omega` does not use
`X` unless `omega` does), pruned innermost first, and a reference to an auxiliary lemma, as the
ones `grind` wraps its proofs in, counts what the lemma's own proof uses.
-/

namespace ArtaSemantics

/-- What a leaf may refer to: a constant of the signature, a result or a definition, or a
variable of the context, by the number the certificate gives it. -/
inductive Ref where
  | const (name : Lean.Name)
  | fvar (id : Nat)
  deriving BEq, ReflBEq, LawfulBEq, Repr, Inhabited

/-- A first-order term: Lean's `Expr` without universe levels and metadata. Bound variables are
de Bruijn indices, and each binder keeps its name, which only the check of an extraction reads;
`letE` stands for both of Lean's local definitions, `let` and `have`. -/
inductive Term where
  | ref (r : Ref)
  | bvar (index : Nat)
  | app (fn arg : Term)
  | lam (name : Lean.Name) (type body : Term)
  | pi (name : Lean.Name) (type body : Term)
  | letE (name : Lean.Name) (type value body : Term)
  | proj (struct : Lean.Name) (index : Nat) (e : Term)
  | natLit (n : Nat)
  | strLit (s : String)
  | sort
  deriving BEq, ReflBEq, LawfulBEq, Repr, Inhabited

namespace Term

/-- Whether `e` mentions the bound variable `i`, counting only the bindings it uses: the type and
value of a `let` whose variable its body never mentions are not part of `e`, as ArtaReader prunes
them before asking what a proof uses, innermost first. -/
def mentions (i : Nat) : Term → Bool
  | .bvar j => j == i
  | .letE _ t v b =>
    if b.mentions 0 then t.mentions i || v.mentions i || b.mentions (i + 1) else b.mentions (i + 1)
  | .app f a => f.mentions i || a.mentions i
  | .lam _ t b | .pi _ t b => t.mentions i || b.mentions (i + 1)
  | .proj _ _ e => e.mentions i
  | .ref _ | .natLit _ | .strLit _ | .sort => false

/-- The references `e` makes, counting only the bindings it uses (`mentions`). -/
def refs : Term → List Ref
  | .ref r => [r]
  | .letE _ t v b => if b.mentions 0 then t.refs ++ v.refs ++ b.refs else b.refs
  | .app f a => f.refs ++ a.refs
  | .lam _ t b | .pi _ t b => t.refs ++ b.refs
  | .proj _ _ e => e.refs
  | .bvar _ | .natLit _ | .strLit _ | .sort => []

/-- The context's variables `e` refers to, by number, counting only the bindings it uses. -/
def fvars (e : Term) : List Nat :=
  e.refs.filterMap fun
    | .fvar i => some i
    | .const _ => none

/-- `e` with the bound variable `i` replaced by `v`, a term without loose bound variables, and
the bound variables above `i` lowered: the instance of a body at `v`. -/
def instantiateAt (v : Term) : Nat → Term → Term
  | i, .bvar j => if j = i then v else if i < j then .bvar (j - 1) else .bvar j
  | i, .app f a => .app (instantiateAt v i f) (instantiateAt v i a)
  | i, .lam n t b => .lam n (instantiateAt v i t) (instantiateAt v (i + 1) b)
  | i, .pi n t b => .pi n (instantiateAt v i t) (instantiateAt v (i + 1) b)
  | i, .letE n t x b =>
    .letE n (instantiateAt v i t) (instantiateAt v i x) (instantiateAt v (i + 1) b)
  | i, .proj s k e => .proj s k (instantiateAt v i e)
  | _, e@(.ref _) | _, e@(.natLit _) | _, e@(.strLit _) | _, e@.sort => e

/-- The instance of the body `e`, under one binder, at `v`. -/
def instantiate (e v : Term) : Term := instantiateAt v 0 e

/-- `e` with the context's variable `id` made the bound variable `i`, and the bound variables at
or above `i` raised, for a body under one more binder: the inverse of `instantiateAt` at a
variable. -/
def abstractAt (id : Nat) : Nat → Term → Term
  | i, .ref (.fvar j) => if j = id then .bvar i else .ref (.fvar j)
  | i, .bvar j => if i ≤ j then .bvar (j + 1) else .bvar j
  | i, .app f a => .app (abstractAt id i f) (abstractAt id i a)
  | i, .lam n t b => .lam n (abstractAt id i t) (abstractAt id (i + 1) b)
  | i, .pi n t b => .pi n (abstractAt id i t) (abstractAt id (i + 1) b)
  | i, .letE n t x b =>
    .letE n (abstractAt id i t) (abstractAt id i x) (abstractAt id (i + 1) b)
  | i, .proj s k e => .proj s k (abstractAt id i e)
  | _, e@(.ref (.const _)) | _, e@(.natLit _) | _, e@(.strLit _) | _, e@.sort => e

/-- `e`, a statement of the context's variable `id`, as a body under one binder for it. -/
def abstract (e : Term) (id : Nat) : Term := abstractAt id 0 e

/-- The instance of the body `e`, under one binder for each of `vs`, the last the bound
variable 0, at `vs`: what a statement under several binders says of the values `vs`. -/
def instantiateAll (e : Term) (vs : List Term) : Term :=
  vs.foldr (fun v e => e.instantiate v) e

/-- Whether `e` is an equation, `@Eq α a b`. -/
def isEq : Term → Bool
  | .app (.app (.app (.ref (.const `Eq)) _) _) _ => true
  | _ => false

/-- Whether `e` states an equation or a `≠`, perhaps for every value of some variables: what "the
equation above" of `The equation above implies` speaks of (ArtaReader's `wordFailure`, its
`equationBody`), as a chain of equations ending in `≠` leaves one (Axler 8.45). -/
def isEquationBody : Term → Bool
  | .pi _ _ body => isEquationBody body
  | .app (.app (.app (.ref (.const `Ne)) _) _) _ => true
  | e => e.isEq

/-- The left side of an equation `@Eq α a b`. -/
def eqLhs? : Term → Option Term
  | .app (.app (.app (.ref (.const `Eq)) _) a) _ => some a
  | _ => none

/-- `False`. -/
def falsity : Term := .ref (.const `False)

/-- `¬ p`. -/
def neg (p : Term) : Term := .app (.ref (.const `Not)) p

/-- `p → q`, for a `q` without loose bound variables. -/
def arrow (p q : Term) : Term := .pi .anonymous p q

/-- `a = b`, at the type `α`. -/
def eq (α a b : Term) : Term := .app (.app (.app (.ref (.const `Eq)) α) a) b

/-- `∃ x : α, p`, for the body `p` under one binder. -/
def «exists» (α p : Term) : Term := .app (.app (.ref (.const `Exists)) α) (.lam .anonymous α p)

/-- The order `<` of the natural numbers, `@LT.lt ℕ instLTNat`: what strong induction is along. -/
def natLt : Term :=
  .app (.app (.ref (.const `LT.lt)) (.ref (.const `Nat))) (.ref (.const `instLTNat))

/-- The disjuncts of `p ∨ q ∨ …`, in order. -/
def disjuncts : Term → List Term
  | .app (.app (.ref (.const `Or)) a) b => a :: disjuncts b
  | t => [t]

/-- The `n` cases a text lists of the disjunction `p ∨ q ∨ …`: its first `n - 1` disjuncts, then
the rest, `p` and `q ∨ r` the two of `p ∨ (q ∨ r)`; the term itself for one. -/
def disjunctsN : Nat → Term → List Term
  | n + 2, .app (.app (.ref (.const `Or)) a) b => a :: disjunctsN (n + 1) b
  | _, t => [t]

/-- The conjuncts of `p ∧ q ∧ …`, in order. -/
def conjuncts : Term → List Term
  | .app (.app (.ref (.const `And)) a) b => a :: conjuncts b
  | t => [t]

/-- `p` and its parts, `a ∧ b` read as itself, `a`, `b`, and their parts: what a hypothesis
states of a reason `Because p` may give (ArtaReader's `statementParts`). -/
def parts : Term → List Term
  | e@(.app (.app (.ref (.const `And)) a) b) => e :: (parts a ++ parts b)
  | e => [e]

/-- `p ∧ q`. -/
def and (p q : Term) : Term := .app (.app (.ref (.const `And)) p) q

/-- `∃ x : α, spec x ∧ ∀ y : α, spec y → y = x`, for `α` and the function `spec` without loose
bound variables: that `spec` specifies a unique value. -/
def uniquely (α spec : Term) : Term :=
  .exists α (and (.app spec (.bvar 0))
    (.pi .anonymous α (.pi .anonymous (.app spec (.bvar 0)) (eq α (.bvar 1) (.bvar 2)))))

end Term

/-- The complete application arity and minor-premise constructor binders of a genuine kernel
recursor or its generated case/equality eliminator, authenticated by the environment bridge. -/
structure CitationSchema where
  arity : Nat
  minors : List (Nat × Nat)
  deriving BEq, ReflBEq, LawfulBEq, Repr, Inhabited

/-- Environment data used when reading a proof's references. `proofs` are the actual bodies of
internal auxiliary lemmas. `definitionEquations` associates a definition with its genuine
compiler-registered equation theorems. The caller independently checks both against the actual
environment; an arbitrary name prefix establishes no association. `citationSchemas` describes
genuine kernel eliminators: every supplied arity, minor position and constructor-binder count
is independently recomputed from the actual declaration before acceptance. -/
structure Auxiliaries where
  proofs : List (Lean.Name × Term) := []
  definitionEquations : List (Lean.Name × Lean.Name) := []
  citationSchemas : List (Lean.Name × CitationSchema) := []
  deriving Inhabited, Repr

/-- A proof-only auxiliary environment, preserving existing certificate notation. -/
instance : Coe (List (Lean.Name × Term)) Auxiliaries := ⟨fun proofs => { proofs }⟩
instance {α : Type} : CoeDep (List α) [] Auxiliaries := ⟨{}⟩

/-- The actual auxiliary body, if this constant has one recorded. -/
def Auxiliaries.lookup (aux : Auxiliaries) (name : Lean.Name) : Option Term :=
  aux.proofs.lookup name

/-- The closure bound counts actual proof bodies, not declaration-family metadata. -/
def Auxiliaries.length (aux : Auxiliaries) : Nat := aux.proofs.length

instance : HAppend Auxiliaries (List (Lean.Name × Term)) Auxiliaries :=
  ⟨fun aux more => { aux with proofs := aux.proofs ++ more }⟩

/-- An exact value occurs in the proof term, with unused let-bindings excluded. Projection
structure is retained, so two fields of one hypothesis cannot be mistaken for each other. -/
def Term.containsValue (proof value : Term) : Bool := match proof with
  | e@(.letE _ t v b) => e == value ||
      if b.mentions 0 then t.containsValue value || v.containsValue value || b.containsValue value
      else b.containsValue value
  | e@(.app f a) => e == value || f.containsValue value || a.containsValue value
  | e@(.lam _ t b) | e@(.pi _ t b) => e == value || t.containsValue value || b.containsValue value
  | e@(.proj _ _ b) => e == value || b.containsValue value
  | e => e == value

namespace Term

/-- Raise loose bound variables while preserving binders introduced inside the term. -/
def liftOpen (amount : Nat) : Nat → Term → Term
  | cutoff, .bvar i => .bvar (if cutoff ≤ i then i + amount else i)
  | cutoff, .app f a => .app (liftOpen amount cutoff f) (liftOpen amount cutoff a)
  | cutoff, .lam n t b => .lam n (liftOpen amount cutoff t) (liftOpen amount (cutoff + 1) b)
  | cutoff, .pi n t b => .pi n (liftOpen amount cutoff t) (liftOpen amount (cutoff + 1) b)
  | cutoff, .letE n t v b =>
    .letE n (liftOpen amount cutoff t) (liftOpen amount cutoff v) (liftOpen amount (cutoff + 1) b)
  | cutoff, .proj n i b => .proj n i (liftOpen amount cutoff b)
  | _, e => e

/-- Capture-avoiding instantiation when the supplied argument can mention constructor binders.
The earlier `instantiateAt` is for arguments without loose bound variables. -/
def instantiateOpen (value : Term) : Nat → Term → Term
  | depth, .bvar i =>
    if i == depth then liftOpen depth 0 value else .bvar (if depth < i then i - 1 else i)
  | depth, .app f a => .app (instantiateOpen value depth f) (instantiateOpen value depth a)
  | depth, .lam n t b => .lam n (instantiateOpen value depth t) (instantiateOpen value (depth + 1) b)
  | depth, .pi n t b => .pi n (instantiateOpen value depth t) (instantiateOpen value (depth + 1) b)
  | depth, .letE n t v b =>
    .letE n (instantiateOpen value depth t) (instantiateOpen value depth v)
      (instantiateOpen value (depth + 1) b)
  | depth, .proj n i b => .proj n i (instantiateOpen value depth b)
  | _, e => e

/-- A finite structural bound for inspecting a reference view. Exhaustion refuses the view. -/
def citationSize : Term → Nat
  | .app f a => 1 + citationSize f + citationSize a
  | .lam _ t b | .pi _ t b => 1 + citationSize t + citationSize b
  | .letE _ t v b => 1 + citationSize t + citationSize v + citationSize b
  | .proj _ _ b => 1 + citationSize b
  | _ => 1

/-- Beta/let reduction and the fixed kernel conjunction projection identities. The exact
parent, field and further applications survive; proposition types do not establish value use.
No incomplete normalization is accepted. -/
def citationNormal : Nat → Term → Option Term
  | 0, _ => none
  | fuel + 1, .app f a => do
    let f ← citationNormal fuel f
    if let .lam _ _ body := f then
      citationNormal fuel (instantiateOpen a 0 body)
    else
      let a ← citationNormal fuel a
      match f with
      | .app (.app (.ref (.const `And.left)) _) _ => some (.proj `And 0 a)
      | .app (.app (.ref (.const `And.right)) _) _ => some (.proj `And 1 a)
      | _ => some (.app f a)
  | fuel + 1, .letE _ _ value body => citationNormal fuel (instantiateOpen value 0 body)
  | fuel + 1, .lam n t b => return .lam n (← citationNormal fuel t) (← citationNormal fuel b)
  | fuel + 1, .pi n t b => return .pi n (← citationNormal fuel t) (← citationNormal fuel b)
  | fuel + 1, .proj n i b => return .proj n i (← citationNormal fuel b)
  | _ + 1, e => some e

def citationSpine : Term → List Term → Term × List Term
  | .app f a, args => citationSpine f (a :: args)
  | head, args => (head, args)

/-- Move one loose binder inside the intervening binders, without expanding its value. -/
def moveOpenToFront (index : Nat) : Nat → Term → Term
  | depth, .bvar i =>
    .bvar (if i == depth + index then depth
      else if depth ≤ i && i < depth + index then i + 1 else i)
  | depth, .app f a => .app (moveOpenToFront index depth f) (moveOpenToFront index depth a)
  | depth, .lam n t b =>
    .lam n (moveOpenToFront index depth t) (moveOpenToFront index (depth + 1) b)
  | depth, .pi n t b =>
    .pi n (moveOpenToFront index depth t) (moveOpenToFront index (depth + 1) b)
  | depth, .letE n t v b =>
    .letE n (moveOpenToFront index depth t) (moveOpenToFront index depth v)
      (moveOpenToFront index (depth + 1) b)
  | depth, .proj n i b => .proj n i (moveOpenToFront index depth b)
  | _, e => e

/-- Peel a minor's constructor and generalized binders through its local definitions.
Keep each definition below the peeled binders, with its indices adjusted, rather than
duplicating its value at every use. Its annotation is discarded, as in let reduction;
neither an unused definition nor its type alone establishes value use. -/
def citationMinor : Nat → Term → Option Term
  | 0, body => some body
  | fields + 1, .lam _ _ body => citationMinor fields body
  | fields + 1, .letE name _ value body =>
    (citationMinor (fields + 1) body).map fun body =>
      .letE name .sort (liftOpen (fields + 1) 0 value)
        (moveOpenToFront (fields + 1) 0 body)
  | _ + 1, _ => none

/-- A marker above every actual free-variable number cannot equal a cited/source subterm. -/
def citationMaxFVar : Term → Nat
  | .ref (.fvar i) => i + 1
  | .app f a => max (citationMaxFVar f) (citationMaxFVar a)
  | .lam _ t b | .pi _ t b => max (citationMaxFVar t) (citationMaxFVar b)
  | .letE _ t v b => max (citationMaxFVar t) (max (citationMaxFVar v) (citationMaxFVar b))
  | .proj _ _ b => citationMaxFVar b
  | _ => 0

def citationPruneAt (schemas : List (Lean.Name × CitationSchema)) (marker proof : Term) : Term := Id.run do
  let (head, args) := citationSpine proof []
  let .ref (.const name) := head | return proof
  let some schema := schemas.lookup name | return proof
  unless schema.arity < args.length && !schema.minors.isEmpty do return proof
  let extra := args.length - schema.arity
  let some bodies := schema.minors.mapM (fun (position, fields) => do
      citationMinor (fields + extra) (← args[position]?)) | return proof
  let args := args.mapIdx fun i arg =>
    if i < schema.arity || bodies.any (·.mentions (extra - 1 - (i - schema.arity))) then arg
    else marker
  return args.foldl .app head

/-- Remove only arguments whose actual minor binders are explicitly unused. A fresh marker
keeps all other argument positions exact without introducing a value a source could cite. -/
def citationPrune (schemas : List (Lean.Name × CitationSchema)) (marker : Term) : Term → Term
  | .app f a => citationPruneAt schemas marker (.app (citationPrune schemas marker f) (citationPrune schemas marker a))
  | .lam n t b => .lam n (citationPrune schemas marker t) (citationPrune schemas marker b)
  | .pi n t b => .pi n (citationPrune schemas marker t) (citationPrune schemas marker b)
  | .letE n t v b => .letE n (citationPrune schemas marker t)
      (citationPrune schemas marker v) (citationPrune schemas marker b)
  | .proj n i b => .proj n i (citationPrune schemas marker b)
  | e => e

/-- Actual trailing generalized arguments substituted into only the authenticated minor
premises, leaving their constructor fields loose and keeping all argument positions exact. -/
def citationViewsAt (schemas : List (Lean.Name × CitationSchema)) (proof : Term) : List Term :=
  let (head, args) := citationSpine proof []
  match head with
  | .ref (.const name) => match schemas.lookup name with
    | some schema => if schema.arity < args.length then
        schema.minors.filterMap fun (position, fields) => do
          let body ← citationMinor fields (← args[position]?)
          some ((args.drop schema.arity).foldl
            (fun f a => .app f (liftOpen fields 0 a)) body)
      else []
    | none => []
  | _ => []

def citationViews (schemas : List (Lean.Name × CitationSchema)) : Term → List Term
  | proof@(.app f a) =>
    citationViewsAt schemas proof ++ citationViews schemas f ++ citationViews schemas a
  | proof@(.lam _ t b) | proof@(.pi _ t b) =>
    citationViewsAt schemas proof ++ citationViews schemas t ++ citationViews schemas b
  | proof@(.letE _ t v b) => citationViewsAt schemas proof ++ citationViews schemas t ++
    citationViews schemas v ++ citationViews schemas b
  | proof@(.proj _ _ b) => citationViewsAt schemas proof ++ citationViews schemas b
  | proof => citationViewsAt schemas proof

def citationContainsView (contains : Term → Term → Bool)
    (schemas : List (Lean.Name × CitationSchema)) : Nat → Term → Term → Bool
  | 0, _, _ => false
  | fuel + 1, proof, value => match citationNormal (citationSize proof + 1) proof with
    | none => false
    | some normal => contains normal value ||
      (citationViews schemas normal).any (fun view => citationContainsView contains schemas fuel view value)

/-- Exact value occurrence, optionally through authenticated eliminator rebinding. The fast
literal occurrence check retains the established sharing-aware traversal in compiled code. -/
def containsCitation (contains : Term → Term → Bool)
    (schemas : List (Lean.Name × CitationSchema)) (proof value : Term) : Bool :=
  let proof := if schemas.isEmpty then proof else
    let marker := .ref (.fvar (max (citationMaxFVar proof) (citationMaxFVar value)))
    citationPrune schemas marker proof
  contains proof value || match citationNormal (citationSize value + 1) value with
    | none => false
    | some value => citationContainsView contains schemas (citationSize proof + 1) proof value

end Term

/-- The actual term with only authenticated unused generalized arguments removed. The
marker contributes no reference, and every other argument remains in its original position. -/
def Term.referenceView (schemas : List (Lean.Name × CitationSchema)) (term : Term) : Term :=
  if schemas.isEmpty then term else Term.citationPrune schemas .sort term

/-- The references reachable from `rs` through `aux`, in at most `fuel` steps of looking inside an
auxiliary lemma. `fuel` is the number of auxiliary lemmas, so every one is looked inside if
reached. -/
def reach (aux : Auxiliaries) : Nat → List Ref → List Ref
  | 0, rs => rs
  | fuel + 1, rs =>
    let inner := rs.flatMap fun
      | .const c => (aux.lookup c).map (fun body => (body.referenceView aux.citationSchemas).refs) |>.getD []
      | .fvar _ => []
    if inner.all (rs.contains ·) then rs else reach aux fuel (rs ++ inner)

/-- Whether the proof `e` uses `r`: refers to it, through the bindings it uses and the auxiliary
lemmas `aux` it refers to. -/
def uses (aux : Auxiliaries) (e : Term) (r : Ref) : Bool :=
  (reach aux aux.length (e.referenceView aux.citationSchemas).refs).contains r

/-- Apply an authenticated helper body to this call's complete arguments. Traversal skips
application prefixes, whose unapplied binders could falsely retain a value discarded by the
complete call. Fuel bounds structural traversal, including open terms below binders. -/
def Term.helperApplications (bodies : List (Lean.Name × Term)) : Nat → Term → List Term
  | 0, _ => []
  | fuel + 1, proof =>
    let (head, args) := proof.citationSpine []
    let here := match head with
      | .ref (.const name) => (bodies.lookup name).toList.map (fun body => args.foldl .app body)
      | _ => []
    here ++ match proof with
      | .app .. =>
        (match head with
          | .ref (.const _) => []
          | _ => helperApplications bodies fuel head) ++
        args.flatMap (helperApplications bodies fuel)
      | .lam _ type body | .pi _ type body =>
        helperApplications bodies fuel type ++ helperApplications bodies fuel body
      | .letE _ type value body => helperApplications bodies fuel type ++
        helperApplications bodies fuel value ++ helperApplications bodies fuel body
      | .proj _ _ body => helperApplications bodies fuel body
      | _ => []

/-- Inspect actual helper applications and authenticated eliminator views together. Each
recursive step consumes fuel; an exhausted or incomplete view establishes no dependency. -/
def Term.containsAuxiliaryValue (contains : Term → Term → Bool) (aux : Auxiliaries) :
    Nat → Term → Term → Bool
  | 0, _, _ => false
  | fuel + 1, proof, value =>
    let marker := .ref (.fvar (max (citationMaxFVar proof) (citationMaxFVar value)))
    let proof := citationPrune aux.citationSchemas marker proof
    match citationNormal (citationSize proof + 1) proof with
    | none => false
    | some normal =>
      containsCitation contains aux.citationSchemas normal value ||
        (helperApplications aux.proofs (citationSize normal + 1) normal ++
          citationViews aux.citationSchemas normal).any
          (fun view => containsAuxiliaryValue contains aux fuel view value)

/-- The literal query stays fast; helper inspection retains argument substitution and exact
projection identity, with a bound from the actual proof and recorded helper bodies. -/
def usesValueWith (contains : Term → Term → Bool) (aux : Auxiliaries) (proof value : Term) : Bool :=
  Term.containsCitation contains aux.citationSchemas proof value ||
    (!aux.proofs.isEmpty && Term.containsAuxiliaryValue contains aux
      (proof.citationSize + aux.proofs.foldl (fun n entry => n + entry.2.citationSize) 1) proof value)

/-- Exact value use through authenticated helpers at their actual call arguments. -/
def usesValue (aux : Auxiliaries) (proof value : Term) : Bool :=
  usesValueWith Term.containsValue aux proof value

end ArtaSemantics

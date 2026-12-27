import Arta.Term

/-! Read the scoping and formation judgments first. The fields of Host state the
typing, equality and reading contracts of the metatheory. FullHost adds further
equality and reading clauses, declaration blocks and realizations. -/
namespace Arta
open Term Telescope

/-- Erase the equation mark of an assumption, and leave a definition as it is. -/
def Entry.unmark (e : Entry) : Entry :=
  match e.value with
  | none => { e with equationFor := none }
  | some _ => e

@[simp] theorem Entry.unmark_assumption : Entry.unmark ⟨x, A, none, m⟩ = ⟨x, A, none, none⟩ := rfl
@[simp] theorem Entry.unmark_definition : Entry.unmark ⟨x, A, some a, m⟩ = ⟨x, A, some a, m⟩ := rfl
theorem Entry.unmark_of_none {d : Entry} (h : d.value = none) :
    d.unmark = ⟨d.name, d.type, none, none⟩ := by
  rcases d with ⟨x, A, value, mark⟩
  dsimp at h
  subst value
  rfl

/-- A dependency closure includes entire declaration units. -/
inductive Closure (Sg : Signature) (seeds : Name → Prop) : Name → Prop where
  /-- Every seed belongs to its closure. -/
  | seed (isSeed : seeds c) :
      Closure Sg seeds c
  /-- Include the constants in the type of an included declaration. -/
  | type (included : Closure Sg seeds c) (declared : d ∈ Sg) (sameName : d.name = c) (mentions : d.type.constant k) :
      Closure Sg seeds k
  /-- Include the constants in its transparent body. -/
  | value (included : Closure Sg seeds c) (declared : d ∈ Sg) (sameName : d.name = c)
      (defines : d.value = some a) (mentions : a.constant k) :
      Closure Sg seeds k
  /-- Include every declaration in the same unit. -/
  | unit (included : Closure Sg seeds c) (declared : d ∈ Sg) (sameName : d.name = c)
      (member : d' ∈ Sg) (sameUnit : d'.unit = d.unit) :
      Closure Sg seeds d'.name

/-- The signature Σ contains a declaration for c. -/
def SigContains (Sg : Signature) (c : Name) := ∃ d ∈ Sg, d.name = c
/-- A subsequence is closed when it contains exactly its dependency closure in the ambient
signature. -/
def ClosedIn (ambient subset : Signature) :=
  ∀ c, Closure ambient (SigContains subset) c ↔ SigContains subset c
/-- A signature is closed under its own declaration dependencies. -/
def SigClosed (Sg : Signature) := ClosedIn Sg Sg

/-- The constant c has type A at a universe instance us of the declared arity whose levels are in scope in U. -/
def Declared (Sg : Signature) (U : Nat) (c : Name) (us : List Level) (A : Term) :=
  ∃ d ∈ Sg, d.name = c ∧ d.universeParams = us.length ∧
    (∀ l ∈ us, l.wf U) ∧ Term.instantiateLevels us d.type = A

/-- A well-formed telescope Γ extends the empty telescope with typed, fresh entries. -/
inductive WellFormed (typing : Signature → Nat → Telescope → Term → Term → Prop)
    (Sg : Signature) (U : Nat) : Telescope → Prop where
  /-- The empty telescope is well formed. -/
  | nil :
      WellFormed typing Sg U []
  /-- Extend Γ by a fresh assumption of a well-sorted type, carrying any equation mark. -/
  | bind (context : WellFormed typing Sg U Γ) (fresh : Γ.fresh x) (typeDomain : typing Sg U Γ A (.sort u)) :
      WellFormed typing Sg U (Γ ++ [⟨x, A, none, equationMark⟩])
  /-- Extend Γ by a fresh definition with a typed value. -/
  | define (context : WellFormed typing Sg U Γ) (fresh : Γ.fresh x) (typed : typing Sg U Γ a A) :
      WellFormed typing Sg U (Γ.define x A a)

/-- A well-formed signature Σ extends the empty signature with fresh, typed declarations. -/
inductive SigWellFormed (typing : Signature → Nat → Telescope → Term → Term → Prop) : Signature → Prop where
  /-- The empty signature is well formed. -/
  | nil :
      SigWellFormed typing []
  /-- Declare a fresh opaque constant of a type sorted under its own universe parameters. -/
  | opaque (signature : SigWellFormed typing Sg) (fresh : ¬ SigContains Sg c) (typeDomain : typing Sg parameterCount [] A (.sort u)) :
      SigWellFormed typing (Sg ++ [⟨c, parameterCount, A, none, unit⟩])
  /-- Declare a fresh transparent constant whose body is typed under its own universe parameters. -/
  | transparent (signature : SigWellFormed typing Sg) (fresh : ¬ SigContains Sg c) (typed : typing Sg parameterCount [] a A) :
      SigWellFormed typing (Sg ++ [⟨c, parameterCount, A, some a, unit⟩])

/-- Named one-hole contexts close names only when crossing their binder. -/
inductive TermContext where
  /-- The hole itself. -/
  | hole
  /-- The hole in the function of an application. -/
  | appLeft : TermContext → Term → TermContext
  /-- The hole in an argument. -/
  | appRight : Term → TermContext → TermContext
  /-- The hole in a product domain. -/
  | piDomain : TermContext → Term → TermContext
  /-- The hole in a product codomain under x. -/
  | piBody : Name → Term → TermContext → TermContext
  /-- The hole in a parameter type. -/
  | lamDomain : TermContext → Term → TermContext
  /-- The hole in a function body under x. -/
  | lamBody : Name → Term → TermContext → TermContext
  /-- The hole in a local definition’s type. -/
  | letType : TermContext → Term → Term → TermContext
  /-- The hole in its value. -/
  | letValue : Term → TermContext → Term → TermContext
  /-- The hole in its body under x. -/
  | letBody : Name → Term → Term → TermContext → TermContext
namespace TermContext
/-- C[a] fills the hole with a and closes the names bound along the path to it. -/
def fill : TermContext → Term → Term
  | .hole, a => a
  | .appLeft C b, a => .app (C.fill a) b
  | .appRight b C, a => .app b (C.fill a)
  | .piDomain C B, a => .pi (C.fill a) B
  | .piBody x A C, a => Term.all x A (C.fill a)
  | .lamDomain C b, a => .lam (C.fill a) b
  | .lamBody x A C, a => Term.lambda x A (C.fill a)
  | .letType C v b, a => .letE (C.fill a) v b
  | .letValue A C b, a => .letE A (C.fill a) b
  | .letBody x A v C, a => Term.lets x A v (C.fill a)
/-- The binder telescope of C lists the variables and definitions in scope at its hole. -/
def binders : TermContext → Telescope
  | .hole => []
  | .appLeft C _ | .appRight _ C | .piDomain C _ | .lamDomain C _
  | .letType C _ _ | .letValue _ C _ => C.binders
  | .piBody x A C | .lamBody x A C => [⟨x, A, none, none⟩] ++ C.binders
  | .letBody x A v C => [⟨x, A, some v, none⟩] ++ C.binders
end TermContext

/-- Consume only actual leading products; used by generation X2(c). -/
def productPrefix : Term → List Term → Option Term
  | T, [] => some T
  | .pi _ B, a :: as => productPrefix (Term.openAt a 0 B) as
  | _, _ :: _ => none

/-- The type of an application head comes from its instantiated declaration or its local entry. -/
def HeadType (Sg : Signature) (U : Nat) (Γ : Telescope) (head T : Term) : Prop :=
  (∃ c us, head = .const c us ∧ Declared Sg U c us T) ∨
  (∃ e ∈ Γ, head = .free e.name ∧ T = e.type)

/-- An eligible head for X2(c) is a constant at the universe instance used or a local
entry without a definition (a variable or a fact). -/
def GenerationHeadType (Sg : Signature) (U : Nat) (Γ : Telescope) (head T : Term) : Prop :=
  (∃ c us, head = .const c us ∧ Declared Sg U c us T) ∨
  (∃ e ∈ Γ, head = .free e.name ∧ T = e.type ∧ e.value = none)

/-- The declared type has at least n syntactic binders, before any arguments
are substituted. The remaining body need not be a proposition or a product. -/
inductive HasBinders : Nat → Term → Prop where
  /-- Every type has at least zero leading binders. -/
  | zero :
      HasBinders 0 T
  /-- A product adds one binder to those in its codomain. -/
  | succ (remaining : HasBinders n B) :
      HasBinders (n + 1) (.pi A B)

namespace Term
/-- Interpretation of constants leaves local binding syntax intact. -/
def realize (σ : Name → List Level → Term) : Term → Term
  | .const c us => σ c us
  | .app f a => .app (realize σ f) (realize σ a)
  | .pi A B => .pi (realize σ A) (realize σ B)
  | .lam A b => .lam (realize σ A) (realize σ b)
  | .letE A a b => .letE (realize σ A) (realize σ a) (realize σ b)
  | t => t
end Term

/-- Interpret every type and definiens in Γ through the realization σ. -/
def RealizedTelescope (σ : Name → List Level → Term) (Γ : Telescope) : Telescope := Γ.map fun e =>
  { e with type := Term.realize σ e.type, value := e.value.map (Term.realize σ) }

/-- The identities required of a realization are supplied as sets of units and
fixed constants (the three axioms and the rule constants). -/
structure Realization
    (typing equal : Signature → Nat → Telescope → Term → Term → Prop)
    (S E : Signature) (U : Nat) (units fixed : List Name) (σ : Name → List Level → Term) : Prop where
  closed : ∀ d ∈ S, ∀ us, us.length = d.universeParams → (∀ l ∈ us, l.wf U) →
    (σ d.name us).locallyClosedAt 0 ∧
    ∀ x, ¬ (σ d.name us).occurs x
  typed : ∀ d ∈ S, ∀ us, us.length = d.universeParams → (∀ l ∈ us, l.wf U) →
    typing E U [] (σ d.name us) (Term.realize σ (Term.instantiateLevels us d.type))
  transparent : ∀ d ∈ S, ∀ a us, us.length = d.universeParams → (∀ l ∈ us, l.wf U) → d.value = some a →
    equal E U [] (σ d.name us) (Term.realize σ (Term.instantiateLevels us a))
  identity : ∀ d ∈ S, ∀ us, us.length = d.universeParams → (∀ l ∈ us, l.wf U) →
    d.unit ∈ units ∨ d.name ∈ fixed → σ d.name us = .const d.name us
  /-- Equal instances of the same source declaration have equal images in the target.
  In Lean this includes instances at pointwise equivalent universe levels. -/
  congruent : ∀ d ∈ S, ∀ us vs, us.length = d.universeParams → vs.length = d.universeParams →
    (∀ l ∈ us, l.wf U) → (∀ l ∈ vs, l.wf U) →
    equal S U [] (.const d.name us) (.const d.name vs) → equal E U [] (σ d.name us) (σ d.name vs)

/-- The host supplies typing, equality, reduction and reading. Its contracts are the hypotheses
of the metatheory. Scoping includes local closure for the chosen representation of terms. -/
structure Host where
  /-- P0. Σ; U; Γ ⊢ a : A is the host typing judgment. -/
  typing : Signature → Nat → Telescope → Term → Term → Prop
  /-- H4. Σ; U; Γ ⊢ a ≡ b is the host equality judgment. -/
  equal : Signature → Nat → Telescope → Term → Term → Prop

  /-- Marks. Erasing equation marks on assumptions preserves host typing. -/
  marks_type : Γ.map Entry.unmark = Γ'.map Entry.unmark →
    (typing Sg U Γ a A ↔ typing Sg U Γ' a A)
  /-- Marks. Erasing equation marks on assumptions preserves host equality. -/
  marks_equal : Γ.map Entry.unmark = Γ'.map Entry.unmark →
    (equal Sg U Γ a b ↔ equal Sg U Γ' a b)
  /-- P0. A declared constant has its instantiated type in a well-formed telescope. -/
  P0_const : SigWellFormed typing Sg → WellFormed typing Sg U Γ → Declared Sg U c us A →
    typing Sg U Γ (.const c us) A
  /-- P0. A local name has the type recorded in its telescope entry. -/
  P0_var : WellFormed typing Sg U Γ → e ∈ Γ → e.name = x → typing Sg U Γ (.free x) e.type
  /-- P0. Application substitutes the argument in the codomain. -/
  P0_app : typing Sg U Γ f (.pi A B) → typing Sg U Γ a A → typing Sg U Γ (.app f a) (Term.openAt a 0 B)
  /-- P0. Abstracting a fresh name gives a function at the corresponding product type. -/
  P0_lam : Γ.fresh x → typing Sg U (Γ.bind x A) e B →
    typing Sg U Γ (Term.lambda x A e) (Term.all x A B)
  /-- P0. A local definition in the telescope can be discharged by a let. -/
  P0_let : Γ.fresh x → typing Sg U (Γ.define x A a) e B →
    typing Sg U Γ (Term.lets x A a e) (Term.lets x A a B)
  /-- P0. A dependent product with propositional codomain is a proposition. -/
  P0_piProp : Γ.fresh x → typing Sg U Γ A (.sort u) → typing Sg U (Γ.bind x A) B .prop →
    typing Sg U Γ (Term.all x A B) .prop
  /-- H1. Every free name of a typed term belongs to its telescope. -/
  H1_free : typing Sg U Γ a A → a.occurs x → x ∈ Γ.names
  /-- H1. Every constant of a typed term belongs to its signature. -/
  H1_const : typing Sg U Γ a A → a.constant c → SigContains Sg c
  /-- H1. A typed term and its type have no dangling bound indices. -/
  H1_bound : typing Sg U Γ a A → a.locallyClosedAt 0 ∧ A.locallyClosedAt 0
  /-- H1. Every universe parameter in the term and its type belongs to the item's context U. -/
  H1_level : typing Sg U Γ a A → a.levelsWF U ∧ A.levelsWF U
  /-- H2. Extending a well-formed telescope preserves typing. -/
  H2_type : typing Sg U Γ a A → WellFormed typing Sg U Γ' → Γ.Sublist Γ' → typing Sg U Γ' a A
  /-- H2. Extending a well-formed telescope preserves equality. -/
  H2_equal : equal Sg U Γ a b → WellFormed typing Sg U Γ' → Γ.Sublist Γ' → equal Sg U Γ' a b
  /-- H2. Extending a well-formed signature in declaration order preserves typing. -/
  H2_sigType : SigWellFormed typing S → SigWellFormed typing Sg → S.Sublist Sg →
    typing S U Γ a A → typing Sg U Γ a A
  /-- H3. Substituting a typed term for a variable preserves typing. -/
  H3_type : typing Sg U (Γ.bind x A ++ Δ) e B → typing Sg U Γ a A →
    typing Sg U (Γ ++ Δ.subst x a) (Term.subst x a e) (Term.subst x a B)
  /-- H3. Substituting a typed term for a variable preserves equality. -/
  H3_equal : equal Sg U (Γ.bind x A ++ Δ) e f → typing Sg U Γ a A →
    equal Sg U (Γ ++ Δ.subst x a) (Term.subst x a e) (Term.subst x a f)
  /-- H3. Substituting a typed term for a variable preserves telescope formation. -/
  H3_wf : WellFormed typing Sg U (Γ.bind x A ++ Δ) → typing Sg U Γ a A →
    WellFormed typing Sg U (Γ ++ Δ.subst x a)
  /-- H4. Equal terms have a common type. -/
  equal_typed : equal Sg U Γ a b → ∃ A, typing Sg U Γ a A ∧ typing Sg U Γ b A
  /-- H4. Every typed term is equal to itself. -/
  H4_refl : typing Sg U Γ a A → equal Sg U Γ a a
  /-- H4. Host equality is symmetric. -/
  H4_symm : equal Sg U Γ a b → equal Sg U Γ b a
  /-- H4. Host equality is transitive. -/
  H4_trans : equal Sg U Γ a b → equal Sg U Γ b c → equal Sg U Γ a c
  /-- H4. A typed application of a lambda equals its substituted body. -/
  H4_beta : typing Sg U Γ (.app (.lam A b) a) T → equal Sg U Γ (.app (.lam A b) a) (Term.openAt a 0 b)
  /-- H4. A typed let equals its body with the definition substituted. -/
  H4_let : typing Sg U Γ (.letE A a b) T → equal Sg U Γ (.letE A a b) (Term.openAt a 0 b)
  /-- H4. A local definition equals its definiens. -/
  H4_local : WellFormed typing Sg U Γ → e ∈ Γ → e.name = x → e.value = some a → equal Sg U Γ (.free x) a
  /-- H4. A transparent constant equals its body at the chosen universe instance. The universe-scope
  regressions use this clause to unfold a polymorphic constant in a monomorphic item and to
  check the transparent case of a realization. -/
  H4_const : SigWellFormed typing Sg → WellFormed typing Sg U Γ → d ∈ Sg → d.value = some a →
    us.length = d.universeParams → (∀ l ∈ us, l.wf U) → equal Sg U Γ (.const d.name us) (Term.instantiateLevels us a)
  /-- H4. Replacing an equal subterm in a typed one-hole context preserves equality. -/
  H4_congr : {C : TermContext} → typing Sg U Γ (C.fill a) T → equal Sg U (Γ ++ C.binders) a b →
    equal Sg U Γ (C.fill a) (C.fill b)
  /-- H4a. A term can be typed at a definitionally equal type. -/
  H4a : typing Sg U Γ a A → equal Sg U Γ A B → typing Sg U Γ a B
  /-- H4b. A definitionally equal term has the same type. -/
  H4b : typing Sg U Γ a A → equal Sg U Γ a b → typing Sg U Γ b A
  /-- H5. Compute weak-head normal form in the signature of the item. -/
  whnf : Signature → Nat → Term → Term
  /-- H5. A typed term is equal to its weak-head normal form. -/
  H5 : typing Sg U Γ a A → equal Sg U Γ a (whnf Sg U a)
  /-- H6. The reader carries the elaboration state of the library. -/
  ReaderState : Type
  /-- H6. The reader receives the names open at the input. -/
  OpenNames : Type
  /-- H6. Read a written term in context, optionally at an expected type. -/
  read : Signature → Nat → ReaderState → OpenNames → Telescope → String → Option Term → Option Term
  /-- H6. A successful reading at A has type A. -/
  H6_expected : read Sg U L N Γ s (some A) = some e → typing Sg U Γ e A
  /-- H6. A successful reading without an expected type has some type. -/
  H6_infer : read Sg U L N Γ s none = some e → ∃ A, typing Sg U Γ e A
  /-- H6. This parse tree is admissible as a stated term. -/
  statedTree : Signature → OpenNames → Telescope → String → Prop
  /-- X1. Typing implies telescope formation and a well-sorted type. -/
  X1 : typing Sg U Γ a A → WellFormed typing Sg U Γ ∧ ∃ u, typing Sg U Γ A (.sort u)
  /-- X2(a). Invert a product at a fresh name, retaining a propositional codomain when the product
  has type Prop. -/
  X2_pi : typing Sg U Γ (.pi A B) T → Γ.fresh x → ¬ A.occurs x → ¬ B.occurs x →
    (∃ u, typing Sg U Γ A (.sort u)) ∧
    (∃ v, typing Sg U (Γ.bind x A) (Term.openAt (.free x) 0 B) (.sort v)) ∧
    (T = .prop → typing Sg U (Γ.bind x A) (Term.openAt (.free x) 0 B) .prop)
  /-- X2(b). Invert a propositional let at a fresh name to type its value and opened body. -/
  X2_let : typing Sg U Γ (.letE A a B) .prop → Γ.fresh x → ¬ B.occurs x →
    typing Sg U Γ a A ∧ typing Sg U (Γ.define x A a) (Term.openAt (.free x) 0 B) .prop
  /-- X2(c). Each argument of an eligible head has the domain obtained after the preceding
  arguments. -/
  X2_spine : GenerationHeadType Sg U Γ head T → HasBinders as.length T →
    typing Sg U Γ (Term.apps head as) R →
    ∀ i (hi : i < as.length) A B,
      productPrefix T (as.take i) = some (.pi A B) → typing Sg U Γ (as[i]) A
  /-- X3. Drop an assumption absent from the term, its type and the remaining entries. -/
  X3_type : typing Sg U (Γ.bind x A ++ Δ) e B → ¬ e.occurs x → ¬ B.occurs x →
    (∀ d ∈ Δ, ¬ Telescope.mentions d x) → typing Sg U (Γ ++ Δ) e B
  /-- X4. A closed subsequence of a well-formed signature is well formed. -/
  X4 : SigWellFormed typing Sg → S.Sublist Sg → ClosedIn Sg S → SigWellFormed typing S
  /-- X5. Replacing the value of a typed let by an equal typed value gives equal body instances.
  -/
  X5 : typing Sg U Γ (.letE A a T) R → typing Sg U Γ b A → equal Sg U Γ b a →
    equal Sg U Γ (Term.openAt a 0 T) (Term.openAt b 0 T)

/-- FullHost also requires the appendix's equality clauses for signature weakening and telescope
strengthening, and its proof-argument clause for stated terms. H7 covers declaration blocks and
H8 covers realizations. T1⁺ and T2 quantify over Host. -/
structure FullHost extends Host where
  /-- H2. Extending a well-formed signature in declaration order preserves equality. -/
  H2_sigEqual : SigWellFormed typing S → SigWellFormed typing Sg → S.Sublist Sg →
    equal S U Γ a b → equal Sg U Γ a b
  /-- H6. Identify a proof argument p : P of e outside instance-implicit positions. -/
  nonInstanceProofArgument : Term → Term → Term → Prop
  /-- H6. Such an argument of a stated reading is a fact of Γ at its exact formula and occurs in
  the result. -/
  H6_proofArgument : statedTree Sg N Γ s → read Sg U L N Γ s expected = some e →
    nonInstanceProofArgument e p P → ∃ h, p = .free h ∧ ∃ entry ∈ Γ,
      entry.name = h ∧ entry.type = P ∧ entry.value = none ∧ typing Sg U Γ P .prop ∧ e.occurs h
  /-- X3. Drop an assumption absent from both sides of an equality and the remaining entries. -/
  X3_equal : equal Sg U (Γ.bind x A ++ Δ) e f → ¬ e.occurs x → ¬ f.occurs x →
    (∀ d ∈ Δ, ¬ Telescope.mentions d x) → equal Sg U (Γ ++ Δ) e f

  /-- H7. The host accepts a type declaration together with its constructors and other
  declarations. -/
  acceptsBlock : Signature → Declaration → Signature → Signature → Prop
  /-- H7. An accepted block gives a well-formed extension whose constructors share its unit and
  universe arity. -/
  H7 : acceptsBlock Sg typeDeclaration constructors other →
    SigWellFormed typing (Sg ++ [typeDeclaration] ++ constructors ++ other) ∧
    (∀ d ∈ constructors, d.unit = typeDeclaration.unit ∧
      d.universeParams = typeDeclaration.universeParams)

  /-- H8. Identify declaration units fixed by realizations. -/
  realizationUnits : Signature → List Name
  /-- H8. Identify individual constants fixed by realizations. -/
  realizationFixed : Signature → List Name
  /-- H8. A realization between well-formed signatures transports typing. -/
  H8_type : SigWellFormed typing S → SigWellFormed typing E →
    Realization typing equal S E U (realizationUnits S) (realizationFixed S) σ → typing S U Γ a A →
    typing E U (RealizedTelescope σ Γ) (Term.realize σ a) (Term.realize σ A)
  /-- H8. A realization between well-formed signatures transports equality. -/
  H8_equal : SigWellFormed typing S → SigWellFormed typing E →
    Realization typing equal S E U (realizationUnits S) (realizationFixed S) σ → equal S U Γ a b →
    equal E U (RealizedTelescope σ Γ) (Term.realize σ a) (Term.realize σ b)

/-- Typing and definitional equality in the signature, universe context and telescope of host H. -/
scoped notation:45 H:46 " ⟦" Sg:46 "; " U:46 "; " Γ:46 " ⊢ " a:46 " : " A:46 "⟧" => Host.typing H Sg U Γ a A
scoped notation:45 H:46 " ⟦" Sg:46 "; " U:46 "; " Γ:46 " ⊢ " a:46 " ≡ " b:46 "⟧" => Host.equal H Sg U Γ a b

namespace Host
/-- WF Σ U Γ means that Γ is a well-formed telescope for an item with U universe parameters in Σ. -/
abbrev WF (H : Host) := WellFormed H.typing
/-- SWF Σ means that Σ is a well-formed signature. -/
abbrev SWF (H : Host) := SigWellFormed H.typing
/-- A is a type in Γ when the host assigns it some sort. -/
abbrev IsType (H : Host) (Sg : Signature) (U : Nat) (Γ : Telescope) (A : Term) := ∃ u, H ⟦Sg; U; Γ ⊢ A : .sort u⟧
/-- A is a proposition in Γ when the host assigns it Prop. -/
abbrev IsProp (H : Host) (Sg : Signature) (U : Nat) (Γ : Telescope) (A : Term) := H ⟦Sg; U; Γ ⊢ A : .prop⟧

/-- A successful read has a well-formed telescope and, when given an expected type, that type
has a sort. This part of H6 follows by applying validity (X1) to the reader's typing judgment. -/
theorem H6_wf (self : Host) {Sg U L N Γ s expected e}
    (success : self.read Sg U L N Γ s expected = some e) :
    self.WF Sg U Γ ∧ (∀ A, expected = some A → self.IsType Sg U Γ A) := by
  cases expected with
  | none =>
    obtain ⟨_, typed⟩ := self.H6_infer success
    exact ⟨(self.X1 typed).1, fun A eq => (Option.some_ne_none A eq.symm).elim⟩
  | some A =>
    obtain ⟨wf, sorted⟩ := self.X1 (self.H6_expected success)
    exact ⟨wf, fun _ eq => Option.some.inj eq ▸ sorted⟩
end Host
end Arta

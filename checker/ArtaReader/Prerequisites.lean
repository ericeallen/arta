import Lean
import ArtaReader.Cited
import ArtaReader.Libraries
import ArtaReader.ScopeRegistry
import ArtaReader.ScopeIndex
import ArtaReader.IdentificationRegistry

/-!
# What a proof may use: the scope guarantee

A book's proofs use only what its imports provide:

> **Scope guarantee.** For a book `B`, `arta-lean check` passes only if every constant in every
> declaration of `B` lies in `Scope(B)`, judged as its kind requires, and every proof the term
> extracts from data comes from data in `Scope(B)`.

**The scope of a book** (§3.2) is:
1. its own declarations, those of its module;
2. the results of the books and chunks it imports, directly or not;
3. ArtaReader's core, a pinned list (`ArtaReader.ScopeRegistry`): Lean's logic, ArtaReader's rules, and the
   decision of literal `=` and `≤`;
4. the plumbing the imported chunks register;
5. the theories the imported chunks declare, each with its procedures' lemmas;
6. its cited results, the fields of its cited classes.

A generated declaration inherits the scope of what it is generated from: an equation lemma its
definition's, a constructor's injectivity or a recursor its type's.

**Each constant is judged by its kind** (§3.3, `Kind`), never by the tactic that produced it, the
class of an instance, or its appearing in the claim:
- a *proof* (a constant whose type is a proposition: a theorem, a projection onto a proof field, a
  Prop-valued instance, an axiom) is admitted by 1, 2, 3, 5 and 6, and by 4 only for a Prop-valued
  instance a chunk registers by name;
- *proof-carrying data* (a `Decidable` instance, an instance of a class with axioms, a value of a
  type whose values hold proofs, as `Finset.range n`) by 1–4;
- an *eliminator* (a recursor, `casesOn`, or data projection of a type whose values hold proofs,
  as `Field.toCommRing`) by its type's scope, or a plumbing pattern over its class;
- a *notion* (other data: types, functions, proof-free instances) is admitted: under the import
  rule a book's environment holds only what its books and chunks import.

Every axiom but `propext`, `Classical.choice` and `Quot.sound` is out of scope, wherever it is
declared; `sorry` is left to the check of admissions.

**Proofs hidden in data** (§3.4). A proof can sit inside a definition's value, as `Nat.prime_two`
inside the instance `Inhabited Nat.Primes`, and be taken out without naming it: `(default :
Nat.Primes).2 : Nat.Prime 2`. So wherever a proof is taken out of data (an *extraction site*: a
projection onto a proof field of a data structure, primitive or not, or a recursor or `casesOn`
with a `Prop` motive over a type whose values hold proofs) the data must come from the term itself:
a variable, a constructor applied in the term, or a constant in scope that is not merely a notion
(the book's, a library's, the core's, or plumbing registered by name), applied to arguments that
satisfy the same rule (`sourceOf`). Any other shape is refused.

**Where it is checked.** `arta-lean check` walks every declaration of a book (`judgeModule`), looking
through auxiliary declarations and reading primitive projections, which name no constant. Each
justification is judged as it is elaborated too (`judgeJustification`), so that a refusal points at
the justification that caused it; automation there sees only the core's rules, the chunks' and
their theories'. `arta scope MODULE…` runs the walk over built
modules.
-/

namespace Arta.Prerequisites

open Lean Meta Elab Command

/-! ## Transcriptions

The book's results that transcribe a library's (`@[transcribes]`, `ArtaReader.Transcription`): only in
their proofs are the transcribed library's results admitted (audit D3). -/

/-- The declarations that carry `@[transcribes]`, imported and this module's. -/
initialize transcriptionDecls : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension {
    addEntryFn := NameSet.insert
    addImportedFn := fun modules => modules.foldl (init := {}) fun set names =>
      names.foldl NameSet.insert set
  }

/-! ## The scope of a module -/

/-- What deciding the scope of a module reads from the environment, read once for a whole check
(`Environment.header` is slow to reach, about 0.1 ms an access, and a check judges thousands of
constants). -/
structure Scope where
  env : Environment
  /-- The module whose declarations are judged. -/
  module : Name
  /-- Its index, if it is imported (a post-hoc check of a built module); `none` for the module
  being elaborated. -/
  moduleIndex? : Option Nat
  /-- Whether the module is a book, so that its proofs are judged at all. -/
  isBook : Bool
  moduleNames : Array Name
  /-- The modules it imports, directly or not, by index; `none`: every module of `env`. -/
  closure? : Option (Std.HashSet Nat)
  /-- ArtaReader's own modules (`artaModules`). -/
  arta : NameSet
  /-- The recorded books and chunks the module imports, and itself. -/
  libraries : NameMap LibraryKind
  /-- The libraries the module transcribes. -/
  transcribed : Array Name
  /-- The theories the chunks it imports declare. -/
  theories : Array Theory
  /-- Each constant a theory names, with the theory's index. -/
  theoryConstants : NameMap Nat
  /-- The plumbing the chunks it imports register. -/
  plumbing : Array Plumbing
  /-- Each constant registered by name, with its registration's index. -/
  plumbingNames : NameMap Nat
  /-- The constants registered as sources (`arta_plumbing … sources`), from whose values a
  proof may be taken. -/
  sourceNames : NameSet
  /-- Each class a pattern names, with its registration's index. -/
  patternClasses : NameMap Nat
  /-- The book's transcriptions. -/
  transcriptions : NameSet

/-- Whether the module `index` is among those the judged module imports. -/
def Scope.imports (scope : Scope) (index : Nat) : Bool :=
  scope.closure?.map (·.contains index) |>.getD true

/-- The module that declares `name`: an imported one's, or the module being elaborated. -/
def Scope.moduleOf (scope : Scope) (name : Name) : Name :=
  match scope.env.getModuleIdxFor? name with
  | some index => scope.moduleNames[index.toNat]!
  | none => scope.env.mainModule

/-- Whether `name` is declared in the judged module. -/
def Scope.isOwn (scope : Scope) (name : Name) : Bool :=
  match scope.env.getModuleIdxFor? name, scope.moduleIndex? with
  | none, none => true
  | some index, some own => index.toNat == own
  | _, _ => false

/-- The scope of the module `module` of `env`: `index` is its index if it is imported, `none` if it
is the module being elaborated. `assumed` are modules treated as imported too, with their own
imports: what a migration would add (`arta scope --assume`). -/
def scopeIn (env : Environment) (index? : Option Nat) (assumed : Array Name := #[]) :
    MetaM Scope := do
  let moduleNames := env.header.moduleNames
  let module := match index? with
    | some index => moduleNames[index]!
    | none => env.mainModule
  let closure? := index?.map fun index =>
    let byName := moduleIndices env
    assumed.foldl (init := importClosure env byName index) fun closure m =>
      match byName.get? m with
      | some i => (importClosure env byName i).fold (·.insert ·) (closure.insert i)
      | none => closure
  let imports (i : Nat) := closure?.map (·.contains i) |>.getD true
  let byName := moduleIndices env
  let importsModule (m : Name) : Bool :=
    m == module || (byName.get? m).any imports
  let libraries := (libraries.getState env).foldl (init := {}) fun map m kind =>
    if importsModule m then map.insert m kind else map
  let isBook := libraries.get? module == some .book
  let transcribed := (transcribedLibraries.getState env).getD module #[]
  -- Only chunks register theories and plumbing; a book honours those of the chunks it imports.
  let fromImportedChunk (chunk : Name) : Bool :=
    chunk != module && libraries.get? chunk == some .chunk
  let theories := (theoryExtension.getState env).filter (fromImportedChunk ·.chunk)
  let theoryConstants := theories.zipIdx.foldl (init := {}) fun map (theory, i) =>
    theory.constants.foldl (fun map c => map.insert c i) map
  let plumbing := (plumbingExtension.getState env).filter (fromImportedChunk ·.chunk)
  let mut plumbingNames : NameMap Nat := {}
  let mut sourceNames : NameSet := {}
  let mut classOwners : NameMap Nat := {}
  for (entry, i) in plumbing.zipIdx do
    match entry.rule with
    | .names constants => plumbingNames := constants.foldl (fun map c => map.insert c i) plumbingNames
    | .sources constants =>
      plumbingNames := constants.foldl (fun map c => map.insert c i) plumbingNames
      sourceNames := constants.foldl NameSet.insert sourceNames
    | .classes modules _ =>
      let (classes, _) ← patternClasses modules
      classOwners := classes.foldl (fun map c => map.insert c i) classOwners
  let transcriptions := (transcriptionDecls.getState env).foldl (init := {}) fun set decl =>
    let own := match env.getModuleIdxFor? decl, index? with
      | none, none => true
      | some i, some j => i.toNat == j
      | _, _ => false
    if own then set.insert decl else set
  return { env, module, moduleIndex? := index?, isBook, moduleNames, closure?,
           arta := artaModules env, libraries, transcribed, theories, theoryConstants,
           plumbing, plumbingNames, sourceNames, patternClasses := classOwners, transcriptions }

/-- The scope cache: the scope of the module being elaborated, by what it depends on. -/
private initialize scopeCache : IO.Ref (Option ((Name × Nat × Nat × Nat × Nat × Option LibraryKind) × Scope)) ←
  IO.mkRef none

/-- The scope of the module being elaborated. -/
def scope : MetaM Scope := do
  let env ← getEnv
  let key := (env.mainModule, env.header.moduleNames.size, (libraries.getState env).size,
    (theoryExtension.getState env).size, (plumbingExtension.getState env).size, libraryKindOf env)
  if let some (cached, found) := ← scopeCache.get then
    if cached == key then
      -- The transcriptions grow as the module is elaborated; read them afresh.
      let transcriptions := (transcriptionDecls.getState env).foldl (init := {}) fun set decl =>
        if (env.getModuleIdxFor? decl).isNone then set.insert decl else set
      return { found with env, transcriptions }
  let found ← scopeIn env none
  scopeCache.set (some (key, found))
  return found

/-- The class of an instance's type `∀ xs, C as`, if it has one. -/
def classOfInstanceType (type : Expr) : MetaM (Option Name) :=
  forallTelescopeReducing type fun _ conclusion =>
    return conclusion.consumeMData.getAppFn.constName?

/-! ## Kinds -/

/-- What a constant is, for judging it (§3.3). -/
inductive Kind where
  /-- Its type is a proposition. -/
  | proof
  /-- Data whose values hold proofs. -/
  | proofData
  /-- A recursor, `casesOn` or data projection of the type `ind`, whose values hold proofs. -/
  | eliminator (ind : Name)
  /-- A type, a type family, a class, or a predicate. -/
  | typeFormer
  /-- Other data. -/
  | notion
  /-- An axiom other than the standard three. -/
  | nonstandardAxiom
  /-- One of `propext`, `Classical.choice` and `Quot.sound`. -/
  | standardAxiom
  /-- `sorryAx`, which the check of admissions reports. -/
  | admitted
  deriving Inhabited, BEq, Repr

/-- The conclusion of `type` after its binders. -/
def conclusionOf {α : Type} (type : Expr) (k : Expr → MetaM α) : MetaM α :=
  forallTelescopeReducing type fun _ body => k body

/-- Whether values of `type` hold proofs: after its binders, an inductive type one of whose
constructors, at the type's parameters, has a field that is a proof or whose type's values hold
proofs (`Nat.Primes`, a subtype; `Finset ℕ`; `Field ℝ`; `Decidable p`; `Inhabited Nat.Primes`).
Types themselves, and functions returning them, hold none; ℝ, built through a quotient, holds none
that can be taken out. -/
partial def valueCarriesProofs (type : Expr) (fuel : Nat := 6) (seen : NameSet := {}) :
    MetaM Bool := do
  if fuel == 0 then return false
  forallTelescopeReducing type fun _ body => do
    if (← whnf body).isSort then return false
    if ← isProp body then return false
    let body ← whnf body
    let .const ind _ := body.getAppFn | return false
    if seen.contains ind then return false
    let some (.inductInfo info) := (← getEnv).find? ind | return false
    let args := body.getAppArgs
    unless args.size ≥ info.numParams do return false
    for ctor in info.ctors do
      let some ctorInfo := (← getEnv).find? ctor | continue
      let ctorType ← instantiateForall
        (ctorInfo.instantiateTypeLevelParams body.getAppFn.constLevels!)
        (args.extract 0 info.numParams)
      let found ← forallTelescopeReducing ctorType fun fields _ => do
        for field in fields do
          let fieldType ← inferType field
          if ← isProp fieldType then return true
          if ← valueCarriesProofs fieldType (fuel - 1) (seen.insert ind) then return true
        return false
      if found then return true
    return false

/-- The kinds of the imported constants judged so far: an imported constant's kind never
changes. -/
private initialize kindCache : IO.Ref (NameMap Kind) ← IO.mkRef {}

/-- Whether the inductive `ind` is a proposition. -/
def isPropInductive (ind : Name) : MetaM Bool := do
  let some info := (← getEnv).find? ind | return false
  forallTelescopeReducing info.type fun _ body => return body.isProp

/-- The kind of an eliminator of the inductive `ind`: a proof if `ind` is a proposition, an
eliminator if its values hold proofs, otherwise a notion. -/
def eliminatorKind (ind : Name) : MetaM Kind := do
  if ← isPropInductive ind then return .proof
  if ← carriesProofs ind then return .eliminator ind
  return .notion

/-- The kind of the constant `name` (§3.3). -/
def kindOf (name : Name) : MetaM Kind := do
  let env ← getEnv
  let imported := (env.getModuleIdxFor? name).isSome
  if imported then
    if let some kind := (← kindCache.get).find? name then return kind
  let kind ← compute env
  if imported then kindCache.modify (·.insert name kind)
  return kind
where
  compute (env : Environment) : MetaM Kind := do
    let some info := env.find? name | return .notion
    match info with
    | .axiomInfo _ =>
      if name == ``sorryAx then return .admitted
      if Cited.standardAxioms.contains name then return .standardAxiom
      return .nonstandardAxiom
    | .inductInfo _ => return .typeFormer
    | .recInfo r => eliminatorKind r.getMajorInduct
    | .ctorInfo _ =>
      conclusionOf info.type fun body => do return if ← isProp body then .proof else .notion
    | _ =>
      if isAuxRecursor env name || isNoConfusion env name then
        if let some (.inductInfo _) := env.find? name.getPrefix then
          return ← eliminatorKind name.getPrefix
      if let some structure_ := env.getProjectionStructureName? name then
        let proof ← conclusionOf info.type fun body => isProp body
        if proof then return .proof
        -- A projection onto a decision procedure decides a proposition: judged by name.
        let decides ← conclusionOf info.type fun body => do
          return (← whnf body).getAppFn.constName? == some ``Decidable
        if decides then return .proofData
        return ← eliminatorKind structure_
      conclusionOf info.type fun body => do
        if ← isProp body then return .proof
        if (← whnf body).isSort then return .typeFormer
        if ← valueCarriesProofs info.type then return .proofData
        return .notion

/-! ## Generated declarations -/

/-- The suffixes of the declarations Lean generates for an inductive type or its constructors,
which inherit its scope (§3.2). -/
def structuralSuffixes : List String :=
  ["injEq", "inj", "noConfusion", "noConfusionType", "sizeOf_spec", "ctorIdx", "rec", "recOn",
   "casesOn", "below", "brecOn", "binductionOn", "ibelow"]

/-- Source ranges distinguish authored helpers (including `where` and `let rec`) from
range-free equation lemmas and structural constructions. Read both exported and server ranges. -/
private def sourceRange? (env : Environment) (name : Name) : Option DeclarationRanges :=
  declRangeExt.find? (level := .exported) env name <|>
    declRangeExt.find? (level := .server) env name

/-- What `name` is generated from, if Lean generated it for a definition or a type: an equation
lemma, a functional induction or cases principle, a congruence theorem or a matcher's equation
(Lean's reserved names), or a type's recursor, injectivity or size lemma. These state what their
definition or type means and inherit its scope (§3.2). An auxiliary proof inside a definition,
`f.proof_1`, is not one: it is looked through to what it uses. A reserved name or structural
suffix with a source range of its own is authored and never inherits its base's admission. -/
def generatedBase? (env : Environment) (name : Name) : Option Name :=
  match name with
  | .str base suffix =>
    let structural := structuralSuffixes.contains suffix &&
      (env.find? base).any fun info => info.isInductive || info.isCtor
    if env.contains base && (structural || isReservedName env name) &&
        (sourceRange? env name).isNone then some base else none
  | _ => none

/-! ## Admission -/

/-- How an admitted constant is in scope, for the report (§6). -/
inductive Admission where
  | own
  | library (module : Name)
  | core
  | transcribed (library : Name)
  | theory (index : Nat)
  | plumbing (index : Nat)
  | cited
  | notion
  deriving Inhabited, BEq, Repr

/-- How `admission` admits a constant, in a word or two, for tests and traces. -/
def Admission.describe : Admission → String
  | .own => "own"
  | .library module => s!"library {module}"
  | .core => "core"
  | .transcribed source => s!"transcribed {source}"
  | .theory _ => "theory"
  | .plumbing _ => "plumbing"
  | .cited => "cited"
  | .notion => "notion"

/-- Why a constant is refused. -/
inductive Reason where
  /-- A proof, proof-carrying data or eliminator from a module outside the scope. -/
  | outside (kind : Kind) (module : Name)
  /-- An axiom other than the standard three. -/
  | nonstandardAxiom
  /-- A result of a transcribed library, outside a `@[transcribes]` proof. -/
  | transcribedOutside (library : Name)
  /-- A proof taken out of the value of `source` by `eliminator`, at an extraction site. -/
  | site (eliminator : Name) (source : Name)
  /-- A proof taken out of data whose source the check cannot follow. -/
  | unknownSite (eliminator : Name)
  /-- A procedure's lemma, which the justification names by hand (decision 6). -/
  | procedureLemma (theory : Nat)
  /-- A procedure no imported chunk declares, written in the justification. -/
  | procedure (name : Name)
  /-- A theorem its module declares above its first `arta_book`: setup, never a result of the
  book (D2(a)). -/
  | setup (module : Name)
  deriving Inhabited, BEq, Repr

/-- Why `reason` refuses a constant, in a word or two, for tests and traces. -/
def Reason.describe : Reason → String
  | .outside _ module => s!"outside, from {module}"
  | .nonstandardAxiom => "a nonstandard axiom"
  | .transcribedOutside source => s!"{source}'s result outside a transcription"
  | .site _ source => s!"a proof taken out of {source}"
  | .unknownSite _ => "a proof taken out of a datum it cannot follow"
  | .procedureLemma _ => "a procedure's lemma named by hand"
  | .procedure name => s!"the procedure {name}, undeclared"
  | .setup module => s!"setup above {module}'s arta_book"

/-- Whether a constant is in scope, and how, or why not, in a word or two. -/
def describeAdmission : Except Reason Admission → String
  | .ok admission => admission.describe
  | .error reason => s!"refused: {reason.describe}"

/-- One refusal: what, and why. -/
structure Refusal where
  constant : Name
  reason : Reason
  deriving Inhabited, BEq, Repr

/-- The context a constant is judged in: whether the declaration is a transcription, whose proof
may use the transcribed library. -/
structure Context where
  inTranscription : Bool := false
  deriving Inhabited

/-- Whether `name` is a cited result's field: the cited binder, an fvar of the proof, is what the
proof rests on. -/
def Scope.isCitedField (scope : Scope) (name : Name) : Bool :=
  match scope.env.getProjectionStructureName? name with
  | some structure_ => Cited.isCitedClass scope.env structure_
  | none => false

/-- The theory that names `name`, by name or by module, if one does. -/
def Scope.theoryOf? (scope : Scope) (name : Name) : Option Nat :=
  scope.theoryConstants.find? name <|>
    let module := scope.moduleOf name
    scope.theories.zipIdx.findSome? fun (theory, i) =>
      if theory.coversModule module then some i else none

/-- Whether a theory in scope that declares no procedure lists the constant `name`, as Lean's
library of ℕ lists its theorems: a fact the book imported, which it may cite by name. -/
def Scope.isLibraryFact (scope : Scope) (name : Name) : Bool :=
  let module := scope.moduleOf name
  scope.theories.any fun theory => theory.procedures.isEmpty &&
    (theory.constants.contains name || theory.coversModule module)

/-- The plumbing pattern that admits a constant of kind `kind` and type `type`, if one does: an
eliminator of a pattern's class, or a constant whose type concludes in an instance of one, on
the pattern's types if it names any. -/
def Scope.patternOf? (scope : Scope) (kind : Kind) (type : Expr) :
    MetaM (Option Nat) := do
  if let .eliminator ind := kind then
    if let some i := scope.patternClasses.find? ind then return some i
  conclusionOf type fun body => do
    let some cls := body.getAppFn.constName? | return none
    let some i := scope.patternClasses.find? cls | return none
    let .classes _ types := scope.plumbing[i]!.rule | return none
    if types.isEmpty then return some i
    let mentioned := body.getAppArgs.any fun arg =>
      (arg.find? fun e => e.constName?.any types.contains).isSome
    return if mentioned then some i else none

/-- Whether the module `module` is one the judged module may use as a whole: its own, a recorded
book or chunk it imports, or the core. -/
def Scope.admitsModule (scope : Scope) (module : Name) : Option Admission :=
  if module == scope.module then some .own
  else match scope.libraries.get? module with
    | some _ => some (.library module)
    | none => if isCoreModule scope.arta module then some .core else none

/-- How the constant `name` is in scope, or why it is not (§3.3). -/
partial def Scope.admit (scope : Scope) (context : Context) (name : Name) :
    MetaM (Except Reason Admission) := do
  if let some base := generatedBase? scope.env name then
    return ← scope.admit context base
  let kind ← kindOf name
  match kind with
  | .admitted | .standardAxiom => return .ok .core
  | .nonstandardAxiom => return .error .nonstandardAxiom
  | _ => pure ()
  -- A theorem above a module's first `arta_book` is setup, never a result (D2(a)): otherwise a
  -- Lean helper moved above the line would pass as one.
  if scope.isBook && (setupDeclarations.getState scope.env).contains name &&
      (scope.env.find? name matches some (.thmInfo _)) && !(← isInstance name) then
    return .error (.setup (scope.moduleOf name))
  if scope.isOwn name then return .ok .own
  let module := scope.moduleOf name
  if let some admission := scope.admitsModule module then return .ok admission
  if coreConstants.contains name then return .ok .core
  -- A transcribed library's definitions are what the book talks about, admitted everywhere: its
  -- notions, and the constructors and recursors of its inductive predicates. Its results, the
  -- theorems it proves, are admitted only in the proofs of the book's `@[transcribes]` results
  -- (audit D3).
  -- A class's or structure's propositional field is a law it assumes, not a result the library
  -- proves: what proves it is the instance the projection is applied to, which the
  -- extraction-site rule judges (§3.4), so that a law taken from a bound instance is the binder's
  -- and one taken from the library's instance is refused.
  if let some library := scope.transcribed.find? (·.isPrefixOf module) then
    let result := kind == .proof && (scope.env.getProjectionStructureName? name).isNone &&
      (scope.env.find? name).any fun info => info matches .thmInfo _ | .defnInfo _ | .opaqueInfo _
    return match kind with
      | .notion | .typeFormer => .ok .notion
      | _ => if !result || context.inTranscription then .ok (.transcribed library)
        else .error (.transcribedOutside library)
  if scope.isCitedField name then return .ok .cited
  let some info := scope.env.find? name | return .ok .notion
  match kind with
  | .notion | .typeFormer => return .ok .notion
  | .proof =>
    if let some i := scope.theoryOf? name then return .ok (.theory i)
    -- A Prop-valued instance a chunk registers by name.
    if let some i := scope.plumbingNames.find? name then
      if ← isInstance name then return .ok (.plumbing i)
    return .error (.outside kind module)
  | _ =>
    if let some i := scope.plumbingNames.find? name then return .ok (.plumbing i)
    if let some i ← scope.patternOf? kind info.type then return .ok (.plumbing i)
    if let some i := scope.theoryOf? name then return .ok (.theory i)
    if let .eliminator ind := kind then
      if let some i := scope.plumbingNames.find? ind then return .ok (.plumbing i)
    return .error (.outside kind module)

/-! ## Extraction sites (§3.4) -/

/-- Where the value of a datum, the major premise of an extraction site, comes from. -/
inductive Source where
  /-- A variable, a constructor applied in the term, or a constant in scope that is not merely a
  notion, applied to arguments of the same kind: its proofs are the term's or the scope's. -/
  | inScope
  /-- The constants whose values supply the datum, none of them in scope as a source: the head
  of the datum and those of its arguments that are not either. -/
  | constants (names : Array Name)
  /-- A shape the check cannot follow. -/
  | unknown
  deriving Inhabited, BEq

/-- Both sources: a shape the check cannot follow in either is one; otherwise the constants of
both. -/
def Source.merge : Source → Source → Source
  | .unknown, _ | _, .unknown => .unknown
  | .inScope, s | s, .inScope => s
  | .constants a, .constants b => .constants (b.foldl (fun a n => if a.contains n then a else a.push n) a)

/-- Whether a datum's value may come from the constant `c` (§3.4): it is in scope other than as a
notion, the book's, a library's or the core's, or a chunk registers it as a source. A constant a
chunk registers only by name, or an instance of a class a pattern names, is admitted in a term,
but its value's proofs are the library's: taking one out of it is refused. -/
def Scope.admitsSource (scope : Scope) (context : Context) (c : Name) : MetaM Bool := do
  if scope.sourceNames.contains c then return true
  match ← scope.admit context c with
  | .ok (.own) | .ok (.library _) | .ok .core => return true
  | .ok (.transcribed _) => return context.inTranscription
  | _ => return false

/-- If `c` is the function that takes a structure to a parent that is not a subobject, which Lean
defines from the structure's fields: the number of the structure's parameters, after which the
structure itself is the argument. -/
def parentProjectionParameters? (env : Environment) (c : Name) : Option Nat := do
  let structure_ := c.getPrefix
  let info ← getStructureInfo? env structure_
  guard (info.parentInfo.any fun parent => parent.projFn == c && !parent.subobject)
  let .inductInfo ind ← env.find? structure_ | none
  return ind.numParams

/-- Core functions that pass their arguments through, so that a datum's value comes from those
arguments: `id x`, `cast h x`, `inferInstanceAs α x`. Their arguments are followed. -/
def transparentCore : List Name :=
  [``id, ``cast, ``Eq.mpr, ``Eq.mp, `inferInstanceAs, `inferInstance, ``ite, ``dite, ``cond,
   ``Eq.ndrec, ``Eq.rec, ``Eq.recOn, ``Eq.casesOn, ``HEq.ndrec, ``Function.comp]

/-- Where the datum `e` comes from (§3.4): `binders` holds, for each enclosing binder, the value
of a `let`, or none for a variable. A variable's data are the statement's hypotheses; a
constructor's proofs are subterms, judged. The constant the datum is taken from, after following
projections, a parent built from its argument, and the core functions that pass their arguments
through (`transparentCore`), is `strict`ly judged: it must be in scope other than as a notion,
the book's, a library's, the core's, or plumbing registered by name (decision 5). The arguments it
is applied to may pass data through to it, so each must be in scope as well, by any admission:
an instance of a pattern's class, whose proofs are the class's own axioms that the chunk attests,
passes there. -/
partial def Scope.sourceOf (scope : Scope) (context : Context) (binders : List (Option Expr))
    (e : Expr) (strict : Bool := true) (fuel : Nat := 64) : MetaM Source := do
  if fuel == 0 then return .unknown
  let e := e.consumeMData.headBeta
  match e with
  | .fvar id =>
    match (← getLCtx).find? id with
    -- A `let` of the justification's context, as a `Define` sentence makes: its value, whose
    -- metavariables the elaborator may not yet have instantiated.
    | some (.ldecl (value := value) ..) =>
      scope.sourceOf context [] (← instantiateMVars value) strict (fuel - 1)
    | _ => return .inScope
  | .bvar i =>
    match binders.drop i with
    | some value :: rest => scope.sourceOf context rest value strict (fuel - 1)
    | _ => return .inScope
  | .proj _ _ b => scope.sourceOf context binders b strict (fuel - 1)
  | .letE _ _ v b _ => scope.sourceOf context (some v :: binders) b strict (fuel - 1)
  | .lit _ | .sort _ | .forallE .. => return .inScope
  | .lam _ _ b _ => scope.sourceOf context (none :: binders) b strict (fuel - 1)
  | .mvar _ => return .unknown
  | _ =>
    let args := e.getAppArgs
    let arguments (strict : Bool) : MetaM Source :=
      args.foldlM (init := .inScope) fun found arg => do
        return found.merge (← scope.sourceOf context binders arg strict (fuel - 1))
    match e.getAppFn.consumeMData with
    | .fvar _ | .bvar _ => return .inScope
    | .const c _ =>
      let env := scope.env
      if (env.find? c).any (·.isCtor) then return ← arguments false
      if let some info := env.getProjectionFnInfo? c then
        if h : info.numParams < args.size then
          return ← scope.sourceOf context binders args[info.numParams] strict (fuel - 1)
      -- A parent that is not a subobject (`AddCancelMonoid.toAddRightCancelMonoid`) is a
      -- definition built from its argument's fields: the datum comes from the argument.
      if let some parameters := parentProjectionParameters? env c then
        if h : parameters < args.size then
          return ← scope.sourceOf context binders args[parameters] strict (fuel - 1)
      if transparentCore.contains c then return ← arguments strict
      match ← kindOf c with
      | .proof | .typeFormer => return .inScope
      | _ =>
        let admitted ← if strict then scope.admitsSource context c
          else pure ((← scope.admit context c) matches .ok _)
        let head : Source := if admitted then .inScope else .constants #[c]
        return head.merge (← arguments false)
    | _ => return .unknown

/-- The extraction site `e` is, if it is one: the eliminator, and the major premise whose value
the proof is taken from. A projection onto a proof field of a data structure, or a recursor or
`casesOn` with a `Prop` motive over a type whose values hold proofs. -/
def siteOf? (e : Expr) : MetaM (Option (Name × Expr)) := do
  let .const c levels := e.getAppFn.consumeMData | return none
  let env ← getEnv
  let args := e.getAppArgs
  if let some info := env.getProjectionFnInfo? c then
    if (← kindOf c) == .proof then
      let some structure_ := env.getProjectionStructureName? c | return none
      if ← isPropInductive structure_ then return none
      if h : info.numParams < args.size then return some (c, args[info.numParams])
    return none
  let major? : Option (Name × Nat) := match env.find? c with
    | some (.recInfo r) => some (r.getMajorInduct, r.getMajorIdx)
    | _ =>
      if isCasesOnRecursor env c then
        match env.find? c.getPrefix with
        | some (.inductInfo i) => some (i.name, i.numParams + 1 + i.numIndices)
        | _ => none
      else none
  let some (ind, index) := major? | return none
  unless levels.head? == some .zero do return none
  if ← isPropInductive ind then return none
  unless ← carriesProofs ind do return none
  if h : index < args.size then return some (c, args[index]) else return none

/-! ## The walk -/

/-- What judging a term found: each refused constant once, and how the admitted ones are in
scope, for the report. -/
structure Judgement where
  refusals : Array Refusal := #[]
  theories : Std.HashSet Nat := {}
  plumbing : Std.HashSet Nat := {}
  /-- The adoption equations used, each from a book-owned adoption statement. -/
  identifications : NameSet := {}
  deriving Inhabited

/-- What two declarations rest on together: their refusals, theories, plumbing and
identifications. -/
def Judgement.union (a b : Judgement) : Judgement where
  refusals := a.refusals ++ b.refusals
  theories := a.theories.insertMany b.theories
  plumbing := a.plumbing.insertMany b.plumbing
  identifications := b.identifications.foldl NameSet.insert a.identifications

/-- The walk's state: the constants and closed subterms already judged. -/
structure WalkState where
  judgement : Judgement := {}
  constants : NameSet := {}
  terms : Std.HashSet (Expr × UInt64) := {}

/-- Record `refusal`, once. -/
def WalkState.refuse (s : WalkState) (refusal : Refusal) : WalkState :=
  if s.judgement.refusals.contains refusal then s
  else { s with judgement := { s.judgement with refusals := s.judgement.refusals.push refusal } }

/-- Whether a name resembles a compiler auxiliary. This is a presentation filter and a candidate
test only; integrity checks use `isGeneratedAuxiliary` with the declaration's provenance. -/
def isAuxiliary (name : Name) : Bool :=
  (privateToUserName name).isInternalDetail ||
    match privateToUserName name with
    | .str _ last => last.startsWith "hcongr_"
    | _ => false

/-- A compiler auxiliary belongs to the declaration that made it and is read in its caller's
context. A name is only a candidate: Lean must identify it as generated, or give it no source
range. In particular, `where` and `let rec` declarations have source ranges whose selection may
start at the same position as the declaration; they still need their own scope judgement. A
command elaborator with that shape has positive provenance in Lean's elaborator registry. -/
def isGeneratedAuxiliary (env : Environment) (name : Name) : Bool :=
  isAuxiliary name && !Meta.isInstanceCore env name &&
    (Meta.isMatcherCore env name || isAuxRecursor env name ||
      -- Reserved spelling adds no provenance: an authored `where eq_1` has its own range.
      (let range? := sourceRange? env name
       range?.isNone ||
         (range?.any (fun range => range.range.pos == range.selectionRange.pos) &&
           (commandElabAttribute.ext.getState env).declNames.contains name)))

/-- Whether a primitive projection's field is a proof, read from the sole constructor when
the inductive has no registered structure metadata. As `kindOf` does for a named projection,
classify the field under its declaration's binders; the walked term may have loose bound
variables, so inferring its type here would lose their context. -/
private def projectionFieldIsProof (ind : Name) (index : Nat) : MetaM Bool := do
  let info ← getConstInfoInduct ind
  let [constructor] := info.ctors
    | throwError "invalid primitive projection from `{ind}`: expected one constructor"
  let ctor ← getConstInfoCtor constructor
  forallTelescopeReducing ctor.type fun args _ => do
    let fieldIndex := ctor.numParams + index
    if h : fieldIndex < args.size then
      isProp (← inferType args[fieldIndex])
    else
      throwError "invalid primitive projection from `{ind}`: no field {index}"

mutual
/-- Judge the constant `name` (§3.3), looking through an auxiliary declaration that is not in
scope by its module to what its value uses. An imported book's auxiliary is read too:
its module admits the book's results, not arbitrary proofs hidden in generated values. -/
partial def Scope.judgeConstant (scope : Scope) (context : Context) (name : Name) :
    StateT WalkState MetaM Unit := do
  if (← get).constants.contains name then return
  modify fun s => { s with constants := s.constants.insert name }
  let adoption? := Identification.adoptionFor? scope.env name
  if let some adoption := adoption? then
    modify fun s => { s with judgement := { s.judgement with
      identifications := s.judgement.identifications.insert adoption.declaration } }
  let auxiliary := adoption?.isNone && isGeneratedAuxiliary scope.env name &&
    (generatedBase? scope.env name).isNone
  if auxiliary && (scope.isOwn name ||
      scope.libraries.get? (scope.moduleOf name) == some .book ||
      (scope.admitsModule (scope.moduleOf name)).isNone) then
    if let some info := scope.env.find? name then
      scope.judgeTerm context [] info.type
      if let some value := info.value? (allowOpaque := true) then
        scope.judgeTerm context [] value
      return
  match ← scope.admit context name with
  | .ok (.theory i) => modify fun s =>
      { s with judgement := { s.judgement with theories := s.judgement.theories.insert i } }
  | .ok (.plumbing i) => modify fun s =>
      { s with judgement := { s.judgement with plumbing := s.judgement.plumbing.insert i } }
  | .ok _ => pure ()
  | .error reason => modify (·.refuse { constant := name, reason })

/-- Judge the extraction site of `eliminator` over `major` (§3.4). -/
partial def Scope.judgeSite (scope : Scope) (context : Context) (binders : List (Option Expr))
    (eliminator : Name) (major : Expr) : StateT WalkState MetaM Unit := do
  match ← scope.sourceOf context binders major with
  | .inScope => pure ()
  | .constants sources =>
    for source in sources do
      modify (·.refuse { constant := source, reason := .site eliminator source })
  | .unknown => modify (·.refuse { constant := eliminator, reason := .unknownSite eliminator })

/-- Judge every constant and extraction site of `e`, under `binders` (`Scope.sourceOf`). -/
partial def Scope.judgeTerm (scope : Scope) (context : Context) (binders : List (Option Expr))
    (e : Expr) : StateT WalkState MetaM Unit := do
  let key := (e, if e.hasLooseBVars then hash (binders.map (·.map hash)) else 0)
  if (← get).terms.contains key then return
  modify fun s => { s with terms := s.terms.insert key }
  match e with
  | .const name _ => scope.judgeConstant context name
  | .proj structure_ index b =>
    if let some info := getStructureInfo? scope.env structure_ then
      let fields := info.fieldNames
      if h : index < fields.size then
        let projection := structure_ ++ fields[index]
        scope.judgeConstant context projection
        if (← kindOf projection) == .proof then
          unless ← isPropInductive structure_ do
            scope.judgeSite context binders projection b
    else
      -- The kernel also projects from one-constructor inductives such as `Exists`. There
      -- is no field function to judge: its recursor has the inductive's scope, and a proof
      -- taken out of data has the same extraction-site rule as that recursor.
      let eliminator := structure_ ++ `rec
      scope.judgeConstant context eliminator
      if ← projectionFieldIsProof structure_ index then
        unless ← isPropInductive structure_ do
          scope.judgeSite context binders eliminator b
    scope.judgeTerm context binders b
  | .app .. =>
    if let some (eliminator, major) ← siteOf? e then
      scope.judgeSite context binders eliminator major
    scope.judgeTerm context binders e.getAppFn
    for arg in e.getAppArgs do scope.judgeTerm context binders arg
  | .lam _ type body _ | .forallE _ type body _ =>
    scope.judgeTerm context binders type
    scope.judgeTerm context (none :: binders) body
  | .letE _ type value body _ =>
    scope.judgeTerm context binders type
    scope.judgeTerm context binders value
    scope.judgeTerm context (some value :: binders) body
  | .mdata _ b => scope.judgeTerm context binders b
  | _ => pure ()
end

/-- Judge the terms `es` in `scope`. -/
def Scope.judge (scope : Scope) (context : Context) (es : Array Expr) : MetaM Judgement := do
  let (_, s) ← (es.forM (scope.judgeTerm context [])).run {}
  return s.judgement

/-- The context the declaration `decl` is judged in: a transcription's proof may use the
transcribed library. -/
def Scope.contextOf (scope : Scope) (decl : Name) : Context :=
  { inTranscription := scope.transcriptions.contains decl }

/-- Judge the declaration `decl` in `context`: its type, and its value if it has one, or a
type's constructors. -/
private def Scope.walkDeclaration (scope : Scope) (decl : Name)
    (context : Context := scope.contextOf decl) : MetaM (Judgement × NameSet) := do
  let some info := scope.env.find? decl | return ({}, {})
  let mut terms := #[info.type]
  if let some value := info.value? (allowOpaque := true) then terms := terms.push value
  if let .inductInfo ind := info then
    for ctor in ind.ctors do
      if let some c := scope.env.find? ctor then terms := terms.push c.type
  let (_, state) ← (terms.forM (scope.judgeTerm context [])).run {}
  let judgement := state.judgement
  let identifications := terms.foldl (init := judgement.identifications) fun found term =>
    (Identification.usedAdoptionEquations scope.env term).foldl NameSet.insert found
  return ({ judgement with identifications }, state.constants.insert decl)

/-- Judge a declaration in its own context, keeping the traversal cache local to that root. -/
def Scope.judgeDeclaration (scope : Scope) (decl : Name) : MetaM Judgement := do
  return (← scope.walkDeclaration decl).1

/-- All kernel names belonging to the judged module, including generated declarations. -/
private def Scope.ownNames (scope : Scope) : Array Name :=
  match scope.moduleIndex? with
  | some index => scope.env.header.moduleData[index]!.constNames
  | none => (scope.env.constants.map₂.toList.map fun (p : Name × ConstantInfo) => p.1).toArray

/-- The declarations of the judged module that the walk judges on their own. Genuine compiler
auxiliaries are read where they are used; a source declaration's name never exempts it. -/
def Scope.declarations (scope : Scope) : Array Name :=
  let judged := scope.ownNames.filter fun name =>
    (Identification.adoptionFor? scope.env name).isSome ||
      (!isGeneratedAuxiliary scope.env name && (generatedBase? scope.env name).isNone)
  judged.qsort Name.lt

/-- The source declaration among `sources` whose elaboration made the generated name `name`:
the longest proper prefix of `name` among them. Lean names an auxiliary after the declaration
it elaborates (`f._proof_1`, `f._simp_1_1`, `S.mk._flat_ctor`). -/
private def ownerOf? (sources : NameSet) : Name → Option Name
  | .str parent _ | .num parent _ =>
    if sources.contains parent then some parent else ownerOf? sources parent
  | .anonymous => none

/-- Judge every source declaration of a book, then its unreached generated auxiliaries,
with each group in name order. Reached helpers retain their callers' contexts. An unreached
auxiliary is judged in the context of the source declaration that made it, and its judgement
is returned under that declaration's name, the one its report and line belong to; one with no
such owner keeps its own name and is judged outside any transcription. -/
def Scope.judgeModule (scope : Scope) : MetaM (Array (Name × Judgement)) := do
  unless scope.isBook do return #[]
  let mut judgements := #[]
  let mut reached : NameSet := {}
  let sources := scope.declarations
  for decl in sources do
    let (judgement, constants) ← scope.walkDeclaration decl
    judgements := judgements.push (decl, judgement)
    reached := constants.foldl NameSet.insert reached
  -- A caller supplies a generated helper's context. With no caller, the generated value is
  -- still part of the book: defaults and discarded simp/auxiliary lemmas cannot hide proofs.
  -- It was made while its owner was elaborated, so it may use what its owner may: a
  -- transcription's `simp [← r]` makes `_simp_N` from the library's `r` even when unused.
  let sourceSet := sources.foldl NameSet.insert {}
  let auxiliaries := scope.ownNames.filter (isGeneratedAuxiliary scope.env) |>.qsort Name.lt
  for decl in auxiliaries do
    unless reached.contains decl do
      let owner := (ownerOf? sourceSet decl).getD decl
      let (judgement, constants) ← if (generatedBase? scope.env decl).isSome then do
          -- A lazily generated equation lemma may belong to an imported notion. Its
          -- base still supplies its scope; being an orphan does not expose its backing.
          let (_, state) ← (scope.judgeConstant (scope.contextOf owner) decl).run {}
          pure (state.judgement, state.constants)
        else scope.walkDeclaration decl (scope.contextOf owner)
      judgements := judgements.push (owner, judgement)
      reached := constants.foldl NameSet.insert reached
  return judgements

/-- The chunk theorems a declaration uses, directly or through the book's own declarations and
imported books' results, for the report: a chunk's boundary is where its Mathlib backing begins,
which is the adaptor's proof, not the book's prerequisite. -/
partial def chunkTheoremsUsed (decl : Name) : MetaM (Array Name) := do
  let scope ← scope
  let rec visit (pending : List Name) (seen found : NameSet) : MetaM NameSet := do
    match pending with
    | [] => return found
    | name :: rest =>
      if seen.contains name then return ← visit rest seen found
      let seen := seen.insert name
      let some info := scope.env.find? name | return ← visit rest seen found
      let module := scope.moduleOf name
      if module != scope.env.mainModule && scope.libraries.get? module == some .chunk &&
          (← kindOf name) == .proof then
        return ← visit rest seen (found.insert name)
      let inner := if scope.isOwn name || (scope.libraries.get? module).isSome then
          (info.value? (allowOpaque := true)).map (·.getUsedConstants.toList) |>.getD []
        else []
      visit (inner ++ rest) seen found
  let found ← visit [decl] {} {}
  return found.toArray.qsort Name.lt

/-! ## Messages (§6) -/

/-- What kind of thing `kind` is, in a message. -/
def Kind.describe : Kind → String
  | .proof => "a proof"
  | .proofData => "data that holds proofs"
  | .eliminator ind => s!"an eliminator of `{ind}`, whose values hold proofs"
  | .typeFormer => "a type"
  | .notion => "a notion"
  | .nonstandardAxiom => "an axiom"
  | .standardAxiom => "a standard axiom"
  | .admitted => "`sorry`"

/-- The Almanac chunk whose theory provides the constant `name` of the module `module`,
if the index knows one (`ArtaReader.ScopeIndex`): a theory that names it, or else the theory that lists
the most specific of its modules. -/
def suggestedChunk? (module : Name) (name : Name := .anonymous) : Option Name :=
  match ScopeIndex.theories.find? (·.lemmas.contains name) with
  | some theory => some theory.chunk
  | none =>
    let listed := ScopeIndex.theories.flatMap fun theory =>
      (theory.modules.filter (·.isPrefixOf module)).map (·, theory.chunk)
    (listed.foldl (init := none) fun best (m, chunk) =>
      match best with
      | some (b, _) => if b.getNumParts ≥ m.getNumParts then best else some (m, chunk)
      | none => some (m, chunk)).map (·.2)

/-- Where the module `module` is from, in a message: "Lean's library of ℕ", "Mathlib". -/
def describeModule (module : Name) : String :=
  match module.getRoot with
  | `Mathlib => if (`Mathlib.Tactic).isPrefixOf module then s!"Mathlib's tactic `{module}`"
    else s!"Mathlib (`{module}`)"
  | `Init => s!"Lean's library (`{module}`)"
  | `Std => s!"Lean's `Std` library (`{module}`)"
  | `Lean => s!"Lean's implementation (`{module}`)"
  | _ => s!"`{module}`"

/-- Whether the module `module` is part of a library a chunk adapts (Lean's, Mathlib, Batteries):
its declarations reach a book only through chunks. -/
def isAdaptedLibrary (module : Name) : Bool :=
  [`Init, `Std, `Lean, `Aesop, `Mathlib, `Batteries, `Qq, `ProofWidgets, `Plausible].contains
    module.getRoot

/-- The chunk whose theory declares the procedure `procedure`, if the index knows one. -/
def suggestedProcedureChunk? (procedure : Name) : Option Name :=
  (ScopeIndex.theories.find? (·.procedures.contains procedure)).map (·.chunk)

/-- The restatements cache: for the module being judged, by its name and its imports' count, each
library theorem that a chunk theorem restates, with that theorem. -/
private initialize restatementCache : IO.Ref (Option ((Name × Nat) × NameMap Name)) ← IO.mkRef none

/-- A theorem of a chunk this book imports that states the library theorem `name`: one whose proof
uses no other theorem of an adapted library, its instances aside, as `Arta.Almanac.Ring.mul_add`
restates `mul_add`. -/
def Scope.restatement? (scope : Scope) (name : Name) : MetaM (Option Name) := do
  let env := scope.env
  let key := (scope.module, env.header.moduleNames.size)
  if let some (cached, found) := ← restatementCache.get then
    if cached == key then return found.find? name
  let mut found : NameMap Name := {}
  for (module, index) in env.header.moduleNames.zipIdx do
    unless scope.libraries.get? module == some .chunk do continue
    for decl in env.header.moduleData[index]!.constNames do
      if isGeneratedAuxiliary env decl then continue
      let some (.thmInfo info) := env.find? decl | continue
      let used ← info.value.getUsedConstants.filterM fun c => do
        unless (env.find? c).any (· matches .thmInfo _) do return false
        unless (env.getModuleIdxFor? c).any fun i => isAdaptedLibrary env.header.moduleNames[i.toNat]! do
          return false
        return !(← isInstance c)
      if let #[restated] := used then
        unless found.contains restated do found := found.insert restated decl
  restatementCache.set (some (key, found))
  return found.find? name

/-- One refusal, in a message: the constant, what it is, where it is from, and what would put it
in scope (§6). -/
def Scope.describeRefusal (scope : Scope) (refusal : Refusal) : MetaM MessageData := do
  let name := m!"`{.ofConstName refusal.constant}`"
  match refusal.reason with
  | .outside kind module =>
    let what := m!"{name}, {kind.describe} from {describeModule module}"
    let cite := match kind with
      | .proof => "cite a result of a book or chunk this book imports"
      | _ => "a chunk this book imports must register it as plumbing"
    if kind matches .proof then
      if let some theorem_ ← scope.restatement? refusal.constant then
        return m!"{what}, which is outside this book's scope: the chunk theorem \
          `{.ofConstName theorem_}` states it; cite that"
    if let some chunk := suggestedChunk? module refusal.constant then
      return m!"{what}, which the chunk `{chunk}` provides and this book does not import: import \
        {chunk}, or {cite}"
    if let some (_, chunk) := ScopeIndex.decisions.find? (·.1 == refusal.constant) then
      return m!"{what}, which the chunk `{chunk}` registers and this book does not import: import \
        {chunk}"
    if isAdaptedLibrary module then
      return m!"{what}, which is outside this book's scope: {cite}"
    return m!"{what}, which is neither a ArtaReader book nor a chunk: {cite}, or make `{module}` a \
      book"
  | .nonstandardAxiom =>
    return m!"{name}, an axiom: a proof rests on `propext`, `Classical.choice` and `Quot.sound` \
      only"
  | .transcribedOutside library =>
    return m!"{name}, a result of `{library}`, which the book transcribes, in a proof that \
      transcribes nothing: only a `@[transcribes]` result's proof uses the library; cite the \
      book's own transcription of it"
  | .site eliminator source =>
    return m!"a proof taken out of the value of `{.ofConstName source}` (by \
      `{.ofConstName eliminator}`), which no chunk this book imports registers as a source: a proof \
      inside a definition is a citation of that definition. Cite a result that states the fact, or \
      import the chunk that registers the definition as a source"
  | .unknownSite eliminator =>
    return m!"a proof taken out of a datum (by `{.ofConstName eliminator}`) whose value the \
      check cannot follow: take the fact from a stated result"
  | .procedureLemma i =>
    let theory := (scope.theories[i]?.map fun t => s!"{t.description} ({t.chunk})").getD "a theory"
    return m!"{name}, a lemma of {theory} named by hand: a justification cites results, and a \
      procedure's lemmas belong to its proofs"
  | .procedure procedure =>
    let chunk := (suggestedProcedureChunk? procedure).map (s!"import {·}, or ") |>.getD ""
    return m!"the procedure `{procedure}`, which no chunk this book imports declares: {chunk}\
      cite the results it would use"
  | .setup module =>
    return m!"{name}, which `{module}` declares above its `arta_book`: what a module declares \
      before its book begins is setup, never one of the book's results, since a book holds no \
      result proved in Lean. State it as a `Lemma` of the book, proved in \
      ArtaReader text"

/-- That `what` uses what is refused for `refusals`, each with why and what would put it in
scope. -/
def Scope.refusalMessage (scope : Scope) (what : MessageData) (refusals : Array Refusal) :
    MetaM MessageData := do
  -- The first few, so that a proof built by a procedure does not list each of its lemmas.
  let shown := 8
  let lines ← (refusals.extract 0 shown).mapM scope.describeRefusal
  let more := if refusals.size > shown then
      m!"\n- and {refusals.size - shown} more"
    else m!""
  match lines.toList with
  | [one] => return m!"{what} uses {one}"
  | lines => return m!"{what} uses what this book's imports do not provide:\
      {MessageData.joinSep (lines.map (m!"\n- " ++ ·)) ""}{more}"

/-! ## Judging a proof -/

/-- Whether the scope check's errors are suspended for a migration (`ARTA_SCOPE_MIGRATION=1` in
the build's environment): a book's justifications and declarations are then judged and elaborated
as always, but what they are refused for is not reported, so that a corpus builds whole and
`arta scope` reports what each book needs (scripts/c2/scope_migrate.py). A search that skips a
refused proof skips only those the migration will not make permitted (`refusalsIn`), so that each
book builds as it will once migrated: automation is confined as always. The reader's check never runs under it:
`arta` refuses every command but `scope` while it is set. A module built under it must be
rebuilt without it. -/
initialize migrating : Bool ← return (← IO.getEnv "ARTA_SCOPE_MIGRATION").isSome

/-- Whether a justification is being elaborated again without the scope's confinement, to name what
its failure would have used (`unconfinedRefusals`): its automation then sees every tagged lemma, and
no search skips a refused proof. -/
initialize unconfined : IO.Ref Bool ← IO.mkRef false

/-- Whether the migration (scripts/c2/scope_migrate.py) resolves the refusal `refusal` by an import
or a chunk's registration: a lemma of a theory a chunk declares, a procedure, plumbing, a
Prop-valued instance, a source. A theorem the text cites, or an axiom, it does not. -/
def migrationResolves (refusal : Refusal) : MetaM Bool := do
  match refusal.reason with
  | .outside .proof module =>
    return (suggestedChunk? module refusal.constant).isSome || (← isInstance refusal.constant)
  | .outside .. | .site .. | .procedure _ => return true
  | _ => return false

/-- What the proof `proof` uses that the book's scope does not admit, in the module being
elaborated: nothing outside a book. Constants of the claim are judged with the declaration. During
a migration (`migrating`), only what the migration does not resolve (`migrationResolves`), unless
`asMigrated` is false, so that a search that skips a refused proof skips the proofs the migrated
book will refuse, and no other. -/
def refusalsIn (proof : Expr) (claim? : Option Expr := none) (asMigrated : Bool := true) :
    MetaM (Array Refusal) := do
  unless ← inBook do return #[]
  if ← unconfined.get then return #[]
  let scope ← scope
  let claim := match claim? with
    | some claim => claim.getUsedConstants
    | none => #[]
  -- The declaration's `@[transcribes]` is not known until it is declared: a transcribed library is
  -- admitted here, and the walk of `arta-lean check` holds it to the book's transcriptions.
  let judgement ← scope.judge { inTranscription := true } #[← instantiateMVars proof]
  let refusals := judgement.refusals.filter fun r =>
    match r.reason with
    | .outside .. => !claim.contains r.constant
    | _ => true
  if migrating && asMigrated then refusals.filterM fun r => return !(← migrationResolves r)
  else return refusals

/-- The constants `proof` uses that the book does not admit (`refusalsIn`), in order of name. -/
def unpermitted (proof : Expr) : MetaM (Array Name) := do
  return ((← refusalsIn proof).map (·.constant)).toList.eraseDups.toArray.qsort Name.lt

/-- That `what` uses what `refusals` refuse. -/
def unpermittedMessage (what : MessageData) (refusals : Array Refusal) : MetaM MessageData := do
  (← scope).refusalMessage what refusals

/-! ## A book's declarations, judged where each is made

`arta-lean check` judges every declaration of a book from the environment (`judgeModule`), so that no
`#guard_msgs` hides one. The linter `arta.declarations` judges them in the build too, each where
it is made, its type and value whole: a definition's proof fields `⟨3, double 3⟩`, a plain Lean
theorem's term `:= double n`, a private helper's tactic block. A theorem whose proof is ArtaReader text is left to its
justifications, each judged where it is written (`judgeJustification`). -/

register_option arta.declarations : String := {
  defValue := "error"
  descr := "judge a book's declarations in the build, where each is made, unless its proof is \
    ArtaReader text: error (the default), or off for a text not yet rewritten to it; `arta-lean check` \
    judges them whatever this says"
}

/-- Whether a book's declarations are judged where they are made (`arta.declarations` is
`error`). The mode is checked when used, so an unknown value cannot disable it. -/
def judgesDeclarations {m : Type → Type} [Monad m] [MonadOptions m] [MonadError m] : m Bool := do
  match arta.declarations.get (← getOptions) with
  | "error" => return true
  | "off" => return false
  | mode => throwError "unknown arta.declarations value `{mode}`; use error or off"

/-- Whether the declaration `info` is built from ArtaReader's rules, its proof ArtaReader text. -/
def builtFromRules (info : ConstantInfo) : Bool :=
  (info.value? (allowOpaque := true)).any fun value =>
    value.getUsedConstants.any (`Arta.Rule).isPrefixOf

/-- The declarations among the source binders `names` that this file makes, excluding genuine
compiler implementations. A written declaration's spelling never exempts it. -/
def judgedAtDeclaration (env : Environment) (names : Array Name) : Array Name :=
  names.filter fun name => (env.getModuleIdxFor? name).isNone && env.contains name &&
    !isGeneratedAuxiliary env name

/-- The declarations the info trees `trees` record as made by their binders. -/
def declaredIn (trees : PersistentArray InfoTree) : NameSet :=
  trees.foldl (init := {}) fun found tree =>
    tree.foldInfo (init := found) fun _ info found =>
      match info with
      | .ofTermInfo ti =>
        match ti.isBinder, ti.expr.constName? with
        | true, some name => found.insert name
        | _, _ => found
      | _ => found

/-- In a book, each declaration the command makes, judged where it is made (`judgeDeclaration`):
an error at the command for each that uses what the book's scope does not admit. A theorem whose
proof is ArtaReader text has had each justification judged where it was written, except for a result
of a library the book transcribes, which a justification may use only in a transcription, as the
declaration's attribute says after its proof: that alone is judged here. A declaration that
carries `@[transcribes]` is left to the transcription's own check. -/
def declarationLinter : Linter where
  name := `arta.declarations
  run := withSetOptionIn fun stx => do
    unless libraryKindOf (← getEnv) == some .book do return
    unless ← judgesDeclarations do return
    if migrating then return
    if (stx.find? (·.isOfKind `Arta.Transcription.transcribes)).isSome then return
    let env ← getEnv
    let names := judgedAtDeclaration env ((declaredIn (← getInfoTrees)).toArray.qsort Name.lt)
    for name in names do
      let some info := env.find? name | continue
      let text := info matches .thmInfo _ && builtFromRules info
      liftTermElabM do
        let scope ← scope
        let refusals := (← scope.judgeDeclaration name).refusals.filter fun refusal =>
          !text || refusal.reason matches .transcribedOutside _
        unless refusals.isEmpty do
          let kind := if ← isProp info.type then "the theorem" else "the definition"
          logErrorAt stx (← scope.refusalMessage m!"{kind} `{.ofConstName name}`" refusals)

initialize addLinter declarationLinter

/-! ## What a reader finds routine (§3.6, C3; §5)

Inside a book, automation sees only the core's logic rules, the rule sets of the chunks the book
imports and of their theories, and the facts a justification names: `simp`, `simp_all`, `grind`
and inspection's attempts run with their sets confined to those. A book's own `simp` or `grind`
tag has no effect on any book's automation, and neither has an imported book's.

`grind` must receive its lemmas as one set. Given several, it activates a symbol's theorems from
only the first set that has any (`TheoremsArray.retrieve?`, Lean v4.33.0), so an evident result
about `∈` would never fire beside the library's results about `∈`. The library's theorems are
therefore added to the background's set. The library's lemmas are fixed once imported, so this is
done once per file and scope. -/

/-- Whether automation inside a book may use the tagged lemma `name`: a lemma of the
core, of a chunk the book imports, or of a theory's own modules, and an equation Lean generates for
a definition in scope; never the book's own tagged results, an imported book's, a transcribed
library's, plumbing or a notion. -/
def Scope.isRule (scope : Scope) (name : Name) : MetaM Bool := do
  -- An equation or injectivity lemma Lean generates states what its definition or type means:
  -- a rule wherever its base is in scope.
  if let some base := generatedBase? scope.env name then
    return (← scope.admit { inTranscription := true } base) matches .ok _
  match ← scope.admit { inTranscription := true } name with
  | .ok .core => return true
  -- A chunk's tagged results are the rule sets the chunk registers; a book's, the module's own or
  -- an imported book's, and a transcribed library's are not: a fact a book wants treated as
  -- routine is named where it is used, `by simp [foo]`.
  | .ok (.library module) => return scope.libraries.get? module == some .chunk
  -- A theory's rules are its procedures' own modules' lemmas; the lemmas it names one by one, as
  -- `le_of_not_gt`, are admitted in a proof but not given to automation.
  | .ok (.theory i) => return scope.theories[i]!.coversModule (scope.moduleOf name)
  | _ => return false

/-- What the routine lemmas depend on: the file, the module's kind, how many modules are recorded
and theories declared, and how many `simp` lemmas the file itself declares, so that new defining
equations join the set. -/
abbrev RoutineKey := Name × Nat × Nat × Option LibraryKind × Nat × Bool

private def routineKey : MetaM RoutineKey := do
  let env ← getEnv
  let simp ← getSimpTheorems
  let fileSimpLemmas := env.constants.foldStage2
    (fun count name _ => if simp.isLemma (.decl name) then count + 1 else count) 0
  return (env.mainModule, (libraries.getState env).size, (theoryExtension.getState env).size,
    libraryKindOf env, fileSimpLemmas, ← unconfined.get)

/-- The routine lemmas in scope. -/
structure RoutineLemmas where
  /-- `grind`'s default set without its E-matching theorems. -/
  grindBase : Grind.ExtensionState
  /-- Its E-matching theorems, with their symbols restored so that they can join another
  set. -/
  grindTheorems : Array Grind.EMatchTheorem
  simp : SimpTheorems
  deriving Inhabited

private initialize routineCache : IO.Ref (Option (RoutineKey × RoutineLemmas)) ← IO.mkRef none

/-- `thms`, theorems of `theorems`, with their symbols restored: `grind` files a theorem
under its first symbol and stores the others, so the first is the pattern constant it is
filed under. Each such constant's file is read once. -/
private def withAllSymbols (theorems : Grind.EMatchTheorems) (thms : Array Grind.EMatchTheorem) :
    Array Grind.EMatchTheorem := Id.run do
  let identify (thm : Grind.EMatchTheorem) := (thm.origin.key, hash thm.patterns, thm.symbols)
  let constants := thms.foldl (init := (∅ : NameSet)) fun found thm =>
    thm.patterns.foldl (fun found p => p.getUsedConstants.foldl NameSet.insert found) found
  let mut filedUnder : Std.HashMap (Name × UInt64 × List HeadIndex) Name := {}
  for constant in constants do
    let some (filed, _) := theorems.retrieve? constant | continue
    for thm in filed do
      filedUnder := filedUnder.insert (identify thm) constant
  return thms.filterMap fun thm =>
    (filedUnder.get? (identify thm)).map fun constant =>
      { thm with symbols := .const constant :: thm.symbols }

/-- The routine lemmas in scope (`RoutineLemmas`): inside a book, those `Scope.isRule` keeps;
elsewhere all that are tagged. -/
def routineLemmas : MetaM RoutineLemmas := do
  let key ← routineKey
  if let some (cachedKey, lemmas) := ← routineCache.get then
    if cachedKey == key then return lemmas
  let grind ← Grind.getDefaultExtensionState
  let env ← getEnv
  let scope ← scope
  let confined := (← inBook) && !(← unconfined.get)
  let keeps (name : Name) : MetaM Bool := if confined then scope.isRule name else pure true
  let marked := env.constants.fold (init := #[]) fun found name info =>
    if info matches .thmInfo _ &&
        (grind.ematch.contains (.decl name) || grind.inj.contains (.decl name)) then
      found.push name
    else found
  let mut kept := #[]
  let mut inj := grind.inj
  for name in marked do
    if ← keeps name then
      kept := kept ++ (grind.ematch.find (.decl name)).toArray
    else
      inj := inj.erase (.decl name)
  let theorems := withAllSymbols grind.ematch kept
  unless theorems.size == kept.size do
    throwError "cannot find how `grind` files {kept.size - theorems.size} of its theorems"
  let extThms ← grind.extThms.foldM (init := grind.extThms) fun kept name => do
    return if ← keeps name then kept else kept.erase name
  let simp ← getSimpTheorems
  let simp ← simp.lemmaNames.foldM (init := simp) fun kept origin => do
    let .decl name .. := origin | return kept
    return if ← keeps name then kept else kept.eraseCore origin
  let lemmas : RoutineLemmas := {
    grindBase := { grind with ematch := {}, inj := inj, extThms := extThms }
    grindTheorems := theorems
    simp := simp }
  routineCache.set (some (key, lemmas))
  return lemmas

private unsafe def sameObjectUnsafe {α : Type} (a b : α) : Bool := ptrAddrUnsafe a == ptrAddrUnsafe b

/-- Whether `a` and `b` are the same object in memory. -/
@[implemented_by sameObjectUnsafe] private opaque sameObject {α : Type} (a b : α) : Bool

/-- The background a merged set was built from, kept so that its identity stays meaningful,
with the merged set. -/
private initialize mergedCache : IO.Ref (Option (RoutineKey × Grind.ExtensionState ×
    Grind.ExtensionState)) ← IO.mkRef none

/-- The background `evident` set with only the entries automation may use inside a book: those
ArtaReader and the chunks declared. -/
def confinedBackground (background : Grind.ExtensionState) : MetaM Grind.ExtensionState := do
  unless ← inBook do return background
  let scope ← scope
  let mut ematch := background.ematch
  for origin in background.ematch.getOrigins do
    let .decl name .. := origin | continue
    unless ← scope.isRule name do ematch := ematch.erase origin
  return { background with ematch }

/-- One lemma set for `grind`: the routine lemmas in scope and `background`. -/
def grindLemmas (background : Grind.ExtensionState) : MetaM Grind.ExtensionState := do
  let key ← routineKey
  if let some (cachedKey, cachedBackground, merged) := ← mergedCache.get then
    if cachedKey == key && sameObject cachedBackground background then return merged
  let routine ← routineLemmas
  let confined ← confinedBackground background
  let merged := { routine.grindBase with
    ematch := routine.grindTheorems.foldl (·.insert ·) confined.ematch }
  mergedCache.set (some (key, background, merged))
  return merged

/-- The routine `simp` lemmas in scope. -/
def simpLemmas : MetaM SimpTheorems :=
  return (← routineLemmas).simp

/-! ## Confining the tactics that apply tagged lemmas

Around a justification inside a book, the default sets of `simp`, its simprocs and `grind` are
replaced by the routine lemmas, and the extension sets of other tactics by what their registered
confiners keep; afterwards each is restored, and the rest of the environment, as the auxiliary
lemmas the justification declared, is kept. -/

/-- `ext`'s current state set to `state`, in this branch of the environment only. A justification
is elaborated inside a theorem's proof, which can run asynchronously, where an extension that only
the main thread may modify must not be modified globally; a branch's own scope is local, as `open
… in` and `classical` make it. -/
def setScopedLocally {α β σ : Type} (ext : ScopedEnvExtension α β σ) (env : Environment)
    (state : σ) : Environment :=
  ext.ext.modifyState (asyncMode := .local) env fun s =>
    match s.stateStack with
    | top :: stack => { s with stateStack := { top with state } :: stack }
    | [] => s

/-- One tactic's sets confined: how to install them, and how to restore them as they were in an
environment. -/
structure Confinement where
  confine : Environment → Environment
  restore : (original : Environment) → Environment → Environment

/-- A confiner, registered by a module that knows a tactic's extension: the confinement of its
sets, given which modules a proof may use. -/
abbrev Confiner := (Name → Bool) → Environment → Options → Except String Confinement

/-- The registered confiners, each with its key. -/
initialize confiners : IO.Ref (Array (Name × Confiner)) ← IO.mkRef #[]

/-- Register a confiner under `key`, as `ArtaReader.Theories.MathlibTactics` does for `norm_num`
and `positivity`. -/
def registerConfiner (key : Name) (confiner : Confiner) : IO Unit :=
  confiners.modify fun found => if found.any (·.1 == key) then found else found.push (key, confiner)

/-- Whether a tactic's extensions declared in the module `module` may run inside a book: Lean's
own (its built-in simprocs, `reduceCtorEq` and literal arithmetic among them, are its
implementation, and every lemma they put in a proof is judged with the proof), the core's, a
chunk's, or a theory's module. -/
def Scope.isTrustedExtensionModule (scope : Scope) (module : Name) : Bool :=
  [`Init, `Lean].contains module.getRoot ||
    isCoreModule scope.arta module || scope.libraries.get? module == some .chunk ||
    scope.theories.any (·.coversModule module)

/-- The confinement of `simp`, its simprocs and `grind` to the routine lemmas in scope. -/
def coreConfinement (scope : Scope) : MetaM Confinement := do
  let routine ← routineLemmas
  let grind := { routine.grindBase with
    ematch := routine.grindTheorems.foldl (·.insert ·) ({} : Grind.EMatchTheorems) }
  let procs := Simp.simprocExtension.getState scope.env
  let procs := procs.simprocNames.fold (init := procs) fun kept name =>
    if (scope.env.getModuleIdxFor? name).isNone ||
        scope.isTrustedExtensionModule (scope.moduleOf name) then kept
    else kept.erase name
  return {
    confine := fun env =>
      let env := setScopedLocally simpExtension env routine.simp
      let env := setScopedLocally Simp.simprocExtension env procs
      setScopedLocally Grind.grindExt env grind
    restore := fun original env =>
      let env := setScopedLocally simpExtension env (simpExtension.getState original)
      let env := setScopedLocally Simp.simprocExtension env
        (Simp.simprocExtension.getState original)
      setScopedLocally Grind.grindExt env (Grind.grindExt.getState original) }

private initialize confinementCache : IO.Ref (Option (RoutineKey × Array Confinement)) ←
  IO.mkRef none

/-- The confinements in scope: the core one, and each registered confiner's. -/
def confinements : MetaM (Array Confinement) := do
  let key ← routineKey
  if let some (cachedKey, found) := ← confinementCache.get then
    if cachedKey == key then return found
  let scope ← scope
  let mut found := #[← coreConfinement scope]
  for (name, confiner) in ← confiners.get do
    match confiner scope.isTrustedExtensionModule scope.env (← getOptions) with
    | .ok confinement => found := found.push confinement
    | .error why => throwError "cannot confine `{name}` to what the book permits: {why}"
  confinementCache.set (some (key, found))
  return found

/-- `x` with every set confined to what the book permits, restored after it. -/
def withConfinedSets {α : Type} {m : Type → Type} [Monad m] [MonadEnv m] [MonadFinally m]
    [MonadLiftT MetaM m] (x : m α) : m α := do
  let found ← (confinements : MetaM _)
  let original ← getEnv
  setEnv (found.foldl (fun env c => c.confine env) original)
  try x
  finally modifyEnv fun env => found.foldl (fun env c => c.restore original env) env

/-! ## Judging a justification

A justification is elaborated with automation confined and its proof judged (§3.1): the seam
check, whose refusals point at the justification. Two more refusals are made here, from its
syntax: a procedure that no imported chunk declares (§5, a courtesy, since the term check would
refuse its lemmas), and a procedure's lemma named by hand (decision 6, G5). -/

/-- The procedures, by the syntax kinds of the tactics that run them, with the names theories
declare them by. Names of Mathlib's parsers are data: ArtaReader does not import Mathlib. `decide` is
not one: the core decides literals (decision 3), and a decision instance is judged. -/
def procedureKinds : List (Name × Name) := [
  (`Mathlib.Tactic.RingNF.ring, `ring), (`Mathlib.Tactic.Ring.ring1, `ring),
  (`Mathlib.Tactic.RingNF.ringNF, `ring_nf), (`Mathlib.Tactic.linarith, `linarith),
  (`Mathlib.Tactic.nlinarith, `nlinarith), (`Lean.Parser.Tactic.omega, `omega),
  (`Mathlib.Tactic.Positivity.positivity, `positivity), (`Mathlib.Tactic.normNum, `norm_num),
  (`Mathlib.Tactic.LinearCombination.linearCombination, `linear_combination),
  (`Mathlib.Tactic.FieldSimp.fieldSimp, `field_simp), (`Mathlib.Tactic.GCongr.gcongr, `gcongr)]

/-- The procedures `stx` runs that no theory in `scope` declares. -/
def undeclaredProcedures (scope : Scope) (stx : Syntax) : Array Name := Id.run do
  let declared := scope.theories.foldl (init := ({} : NameSet)) fun set theory =>
    theory.procedures.foldl NameSet.insert set
  let mut found := #[]
  for node in stx.topDown do
    if let some (_, procedure) := procedureKinds.find? (·.1 == node.getKind) then
      unless declared.contains procedure || found.contains procedure do
        found := found.push procedure
  return found

/-- The constants the identifiers of `stx` name, resolved as global names; an identifier that is a
variable of `lctx` names that variable. -/
def constantsNamed (stx : Syntax) (lctx : LocalContext) : MetaM NameSet := do
  let mut found : NameSet := {}
  for id in stx.topDown do
    unless id.isIdent do continue
    if (lctx.findFromUserName? id.getId).isSome then continue
    for (name, fields) in ← resolveGlobalName id.getId do
      if fields.isEmpty && (← getEnv).contains name then found := found.insert name
  return found

/-- The procedure lemmas `stx` names by hand: constants a theory admits that no book, chunk, the
core or a theory of Lean's library provides (decision 6). -/
def namedProcedureLemmas (scope : Scope) (stx : Syntax) : MetaM (Array Refusal) := do
  let mut found := #[]
  for name in ← constantsNamed stx (← getLCtx) do
    if let .ok (.theory i) ← scope.admit {} name then
      unless scope.isLibraryFact name do
        found := found.push { constant := name, reason := .procedureLemma i }
  return found

/-- `set_option trace.arta.permissions true` reports, for each justification judged inside a
book, what it was refused for. -/
initialize registerTraceClass `arta.permissions

/-- When a justification fails inside a book, whether it fails only for what the book's scope does
not admit: `elaborate`, run again from `saved` without the automation's confinement and without
error recovery, proves the claim, and its proof uses what the scope refuses. Then that proof and
its refusals, with the messages of the failed attempt gone; otherwise none, the state as it was. -/
def unconfinedRefusals (saved : Tactic.SavedState) (messages : MessageLog) (claim : Expr)
    (elaborate : Tactic.TacticM Expr) : Tactic.TacticM (Option (Expr × Array Refusal)) := do
  let failed ← saveState
  saved.restore
  let proof? ← try
      unconfined.set true
      let proof ← instantiateMVars (← Term.withoutErrToSorry (Tactic.withoutRecover elaborate))
      pure (if proof.hasSorry || proof.hasExprMVar then none else some proof)
    catch _ => pure none
    finally unconfined.set false
  if let some proof := proof? then
    -- Every refusal, during a migration too: the proof it would take is one that uses what the
    -- scope refuses, whether or not the migration will permit it.
    let refusals ← refusalsIn proof claim (asMigrated := false)
    unless refusals.isEmpty do
      modifyThe Core.State fun s => { s with messages }
      return some (proof, refusals)
  failed.restore
  return none

/-- Elaborate a justification by `elaborate` and judge it inside a book: with the tactics that
apply tagged lemmas confined, and its proof judged (`refusalsIn`), the procedures it runs and the
lemmas it names checked against the theories in scope. Returns the proof, and what it is refused
for, which is nothing during a migration (`migrating`). Outside a book it is `elaborate`, and
nothing is refused. -/
def judgeJustification (justification : Syntax) (claim : Expr)
    (elaborate : Tactic.TacticM Expr) : Tactic.TacticM (Expr × Array Refusal) := do
  unless ← inBook do return (← elaborate, #[])
  let scope ← scope
  let procedures := (undeclaredProcedures scope justification).map fun procedure =>
    { constant := procedure, reason := .procedure procedure : Refusal }
  -- A procedure no imported chunk declares is refused once, not again for each of its lemmas.
  -- And not for a lemma of a theory the procedure's chunk imports: theories nest.
  let refusedChunks := (procedures.filterMap fun r =>
    match r.reason with
    | .procedure p => suggestedProcedureChunk? p
    | _ => none).flatMap fun chunk =>
      #[chunk] ++ ((ScopeIndex.theories.find? (·.chunk == chunk)).map (·.within.toArray)).getD #[]
  let beyondProcedures (refusals : Array Refusal) : Array Refusal := refusals.filter fun r =>
    match r.reason with
    | .outside _ module => !(suggestedChunk? module r.constant).any refusedChunks.contains
    | _ => true
  let saved ← saveState
  let messages := (← getThe Core.State).messages
  let attempt ← try Except.ok <$> instantiateMVars (← withConfinedSets elaborate)
    catch e => pure (Except.error e)
  -- Confined automation that fails would often succeed with what the scope does not admit, a
  -- lemma of Lean's library or of a theory no imported chunk declares: the refusal names it, and
  -- the import that would provide it.
  let failed := match attempt with
    | .ok proof => proof.hasSyntheticSorry
    | .error _ => true
  if failed then
    if let some (proof, refusals) ← unconfinedRefusals saved messages claim elaborate then
      trace[arta.permissions] "refused, unconfined: {refusals.map (·.constant)}"
      return (proof, if migrating then #[] else procedures ++ beyondProcedures refusals)
  let proof ← match attempt with
    | .ok proof => pure proof
    | .error e => throw e
  let named ← namedProcedureLemmas scope justification
  let refusals := procedures ++ named ++ beyondProcedures (← refusalsIn proof claim)
  trace[arta.permissions] "refused: {refusals.map (·.constant)}"
  return (proof, if migrating then #[] else refusals)

end Arta.Prerequisites

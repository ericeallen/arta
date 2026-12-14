module
public import ArtaEngine.Rules.Reading
import ArtaEngine.Core.Interface

/-!
# Citation and Reason Checking

Checks that every item a proof step cites in its reason (`by h, Theorem 1`, or `Hence`) actually
contributes to the checked proof term. This prevents decorative citations that appear in the
surface prose without entering the proof.

**Design choices:**
- **Calling-convention-aware occurrence credit.** A naive free-variable scan would credit a
  hypothesis or lemma that appears only inside an inferred type argument or an eliminator motive.
  `Reading.layer` runs a single bottom-up fold (`Tm.fold`) over the proof term, consulting each
  head constant's `Tm.convention` (from its signature alone, never binder hints) to split positions
  into `.former` (dropped), `.inferred` (`anywhere` only), and `.explicit` (both). `occurrencesIn`
  then credits facts and global results only from `explicit`, while crediting data variables and
  data constants from `anywhere`.
- **Equation-aware data and definition citations.** Citing a global data declaration succeeds if
  either the declaration or any of its defining equations (`Language.equations`) occurs; citing a
  local definition succeeds if the local or any fact marked as its defining equation
  (`Language.mark`) occurs.
- **Sealed language capability.** `Language` keeps its classifier, base-set, equation, and
  definition-mark hooks `private`; `Language.met` eliminates it internally via `casesOn` so it can
  stay `@[expose]` for specification checks without letting callers construct a custom `Language`.

**Map:**
- `LocalRef`, `Citation`, `Reason`: resolved citations attached to an obligation.
- `Occurrences`, `DeclClass`, `Language`: credited occurrences and the language-supplied hooks.
- `Reading`, `headConvention`, `Reading.layer`, `occurrencesIn`, `usesEither`: the single-pass
  occurrence fold.
- `Language.met`: the full reason-checking judgment.

Lean notation: `let mut x := ...` declares a local mutable accumulator inside a `do` block;
`for x in xs do` iterates with `Work.spend` metering; `s!"..."` is string interpolation;
`arr[i]?.getD d` indexes safely into an `Array` with default `d`.
-/

public section
set_option genSizeOf false
namespace ArtaEngine.Rules
open Core

variable {I : Frozen} {u : Nat} {s : Scope}

/-- A written local reference denotes a position in this exact scope. -/
structure LocalRef (s : Scope) where
  id : BinderId
  pos : At id s

/-- One named item in a proof step's citation list: a global theorem (`result`), a global data
declaration (`data`), or a local `let`-binding (`definition`). -/
inductive Citation (I : Frozen) (s : Scope) where
  | result (g : Global I)
  | data (g : Global I)
  | definition (x : LocalRef s)

/-- Resolved reason attached to an obligation: cited local facts, named citations, and whether the
step used `Hence` (which requires at least one local fact in the proof). -/
structure Reason (I : Frozen) (s : Scope) where
  facts : Array (LocalRef s) := #[]
  citations : Array (Citation I s) := #[]
  hence : Bool := false

/-- Occurrences credited on the opened body. The engine reads them (`Language.occurrencesIn`); a
language supplies only their classes. -/
structure Occurrences (I : Frozen) (s : Scope) where
  locals : Array (LocalRef s)
  globals : Array (Global I)

private def Occurrences.append (a b : Occurrences I s) : Work (Occurrences I s) := do
  Work.spend (b.locals.size + b.globals.size)
  return ⟨a.locals ++ b.locals, a.globals ++ b.globals⟩

/-- The occurrences in a binder's body that are free outside it. -/
private def Occurrences.underBinder {b : BinderId} (uses : Occurrences I (b :: s)) :
    Work (Occurrences I s) := do
  let mut refs := #[]
  let outer? : {id : BinderId} → At id (b :: s) → Option (LocalRef s)
    | _, .here => none
    | id, .there outer => some ⟨id, outer⟩
  for ref in uses.locals do
    Work.spend
    if let some outer := outer? ref.pos then refs := refs.push outer
  return ⟨refs, uses.globals⟩

/-- Language-level classification of a global declaration as either a provable `result` (theorem
or lemma) or a `data` declaration (type, function, or constructor). -/
inductive DeclClass where | result | data
  deriving BEq

/-- Sealed hooks supplied by the host language to classify globals (`classify`), identify base
results (`inBase`), map data declarations to their equational lemmas (`equations`), and identify
which local facts serve as defining equations for a local definition (`mark`). -/
structure Language (I : Frozen) (u : Nat) where
  private mk ::
  private classify : Global I → Work DeclClass
  private inBase : Global I → Work Bool
  private equations : Global I → Work (Array (Global I))
  private mark : {w : Scope} → Ctx I u w → LocalRef w → Work (Option BinderId)

/-- Returns `true` when `g` is classified as a `.result` and does not belong to the language's
ambient base library (so citing or using it counts as a non-base result use). -/
def Language.resultOutsideBase (language : Language I u) (g : Global I) : Work Bool := do
  match ← language.classify g with
  | .result => return !(← language.inBase g)
  | .data => return false

/-- Returns `true` when `g` is classified as a `.result`. -/
def Language.isResult (language : Language I u) (g : Global I) : Work Bool := do
  return (← language.classify g) == .result

/-- Returns `true` when `g` belongs to the ambient base library. -/
def Language.isBase (language : Language I u) (g : Global I) := language.inBase g

/-- If `ref` is the defining-equation hypothesis created for a local `let`-definition, returns that
definition's `BinderId`; otherwise returns `none`. -/
def Language.markedFor (language : Language I u) (ctx : Ctx I u s) (ref : LocalRef s) :=
  language.mark ctx ref

/-! ## Occurrence Fold

`Reading.layer` executes one bottom-up step of `Tm.fold`, tracking both `explicit` and `anywhere`
occurrences while resolving the calling convention along each constant-headed application spine. -/

/-- What the fold reads in a subterm. `explicit` holds the occurrences reached only through
explicit places: heads, explicit arguments, λ and let bodies, let values and projected structures.
`anywhere` adds those inside an implicit, strict-implicit or instance argument, a binder's domain or a
let's type, which elaboration infers, as a compiler infers type arguments and dictionaries. Neither
holds anything in a goal or motive argument. An application spine also carries its head constant,
the arguments applied so far and the head's convention. -/
private structure Reading (I : Frozen) (u : Nat) (w : Scope) where
  explicit : Occurrences I w
  anywhere : Occurrences I w
  head : Option ((g : Global I) × Vector (Level u) g.header.arity) := none
  applied : Nat := 0
  convention : Array Position := #[]

private def Occurrences.empty : Occurrences I s := ⟨#[], #[]⟩

/-- A constant's calling convention, read from the signature alone (`Tm.convention`):
Rules never reads a binder hint. The arguments of any other head, and those past the convention,
keep the application's place. -/
private def headConvention (reader : Reader I u) (g : Global I) (us : Vector (Level u) g.header.arity) :
    Work (Array Position) := do
  let empty ← Ctx.empty
  Tm.convention (← reader.typeOf empty (← Tm.build (.const g us))) (reader.reduction empty)

private def Reading.layer (reader : Reader I u) {w : Scope} (layer : Layer I u Unit (Reading I u) w) :
    Work (Reading I u w) := do
  match layer with
  | .var (b := id) pos => let uses := ⟨#[⟨id, pos⟩], #[]⟩; return ⟨uses, uses, none, 0, #[]⟩
  | .const g us => let uses := ⟨#[], #[g]⟩; return ⟨uses, uses, some ⟨g, us⟩, 0, #[]⟩
  | .sort _ | .lit _ => return ⟨.empty, .empty, none, 0, #[]⟩
  | .proj g _ base =>
    return ⟨⟨base.explicit.locals, base.explicit.globals.push g⟩,
      ⟨base.anywhere.locals, base.anywhere.globals.push g⟩, none, 0, #[]⟩
  | .app fn arg =>
    -- Compute the head constant's calling convention once, at the first argument of the spine.
    let convention ← match fn.applied, fn.head with
      | 0, some ⟨g, us⟩ => headConvention reader g us
      | _, _ => pure fn.convention
    let next := {fn with applied := fn.applied + 1, convention}
    -- Past the declared convention length, treat extra arguments as explicit.
    match convention[fn.applied]?.getD .explicit with
    | .former => return next
    | .inferred => return {next with anywhere := ← fn.anywhere.append arg.anywhere}
    | .explicit =>
      return {next with explicit := ← fn.explicit.append arg.explicit,
                        anywhere := ← fn.anywhere.append arg.anywhere}
  | .bind kind _ _ domain body =>
    let anywhere ← domain.anywhere.append (← body.anywhere.underBinder)
    -- Pi types are type-level formers, so they contribute no explicit proof-term occurrences.
    let explicit ← match kind with
      | .lam => body.explicit.underBinder
      | .pi => pure .empty
    return ⟨explicit, anywhere, none, 0, #[]⟩
  | .letE _ _ _ type value body =>
    let explicit ← value.explicit.append (← body.explicit.underBinder)
    let anywhere ← (← type.anywhere.append value.anywhere).append (← body.anywhere.underBinder)
    return ⟨explicit, anywhere, none, 0, #[]⟩

private def isFact (ctx : Ctx I u s) (ref : LocalRef s) : Work Bool := do
  return match ← ctx.lookup ref.pos with
    | .assumption .proposition _ => true
    | _ => false

/-- The same rule credits uses in a reason's child, in an elaborated bracket and in
a closer's returned proof. A fact (a local hypothesis or a result) is used only at an explicit
place. Any other local or constant is used wherever it occurs. The signature gives the calling
convention for a constant's arguments, so the verdict depends only on the term's structure and
the signature. Nothing in a goal or motive argument of a constant is a use. The reading is one
fold over the term (`Tm.fold`). -/
def Language.occurrencesIn (language : Language I u) (reader : Reader I u) (ctx : Ctx I u s)
    (term : Tm I u s) : Work (Occurrences I s) := do
  let read ← term.fold (C := Reading I u) (Reading.layer reader)
  let mut locals := #[]
  for ref in read.explicit.locals do
    Work.spend
    if ← isFact ctx ref then locals := locals.push ref
  for ref in read.anywhere.locals do
    Work.spend
    unless ← isFact ctx ref do locals := locals.push ref
  let mut globals := #[]
  for g in read.explicit.globals do
    Work.spend
    if ← language.isResult g then globals := globals.push g
  for g in read.anywhere.globals do
    Work.spend
    unless ← language.isResult g do globals := globals.push g
  return ⟨locals, globals⟩

/-- Returns `true` if `term` has a credited occurrence of either binder `first` or `second`.
Used by `chooseStep` to enforce that at least the witness or its property fact is used. -/
def Language.usesEither (language : Language I u) (reader : Reader I u) (ctx : Ctx I u s)
    (term : Tm I u s) (first second : BinderId) : Work Bool := do
  for ref in (← language.occurrencesIn reader ctx term).locals do
    Work.spend
    if ref.id == first || ref.id == second then return true
  return false

/-- Figure 4's reason judgment. The classifier and definition marks belong to
the fixed language. A caller can supply only a resolved reason and its child. -/
@[expose] def Language.met (language : Language I u) (reader : Reader I u) (ctx : Ctx I u s)
    (reason : Reason I s) (term : Tm I u s) : Work Unit := do
  let uses ← language.occurrencesIn reader ctx term
  language.casesOn fun classify _ equations mark => do
    let mut locals : Std.HashSet BinderId := {}
    let mut marked : Std.HashSet BinderId := {}
    let mut anyFact := false
    for ref in uses.locals do
      Work.spend
      locals := locals.insert ref.id
      if let .assumption .proposition _ ← ctx.lookup ref.pos then
        anyFact := true
        if let some owner ← mark ctx ref then marked := marked.insert owner
    let mut globals : Std.HashSet Lean.Name := {}
    for g in uses.globals do
      Work.spend
      globals := globals.insert g.header.name
    for h in reason.facts do
      Work.spend
      let .assumption .proposition _ ← ctx.lookup h.pos | refuse "the cited local is not an undefined fact"
      unless locals.contains h.id do refuse "the cited fact does not occur in the proof"
    for citation in reason.citations do
      Work.spend
      match citation with
      | .result g =>
        unless (← classify g) == .result && globals.contains g.header.name do
          refuse s!"the cited result {g.header.name} does not occur in the proof as a result"
      | .data g =>
        unless (← classify g) == .data do refuse s!"{g.header.name} is not data"
        if !globals.contains g.header.name then
          let mut found := false
          for eqn in ← equations g do
            Work.spend
            if globals.contains eqn.header.name then found := true; break
          unless found do refuse s!"the cited data {g.header.name} and its equations are absent"
      | .definition x =>
        let .definition .. ← ctx.lookup x.pos | refuse "the cited local is not a definition"
        unless locals.contains x.id || marked.contains x.id do
          refuse "the cited definition and its marked equations are absent"
    if reason.hence && !anyFact then refuse "Hence requires a fact in the proof"

end ArtaEngine.Rules

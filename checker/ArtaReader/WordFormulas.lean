import ArtaReader.Preamble
import ArtaReader.Cases
import ArtaReader.IdentSlot

/-!
# Words in formulas

A formula may say in words what `∀`, `∃` and `→` say in symbols, wherever a proposition may stand, at any depth (§5(a)):

    for all v ∈ V, there exists w ∈ V such that v + w = 0
    for all ε > 0, there exists δ > 0 such that for all x, if |x - a| < δ, then |f x - f a| < ε

- `for all B, φ` (also `for every`, `for each`), with an optional condition `for all B such that
  p, φ`, is `∀ B, φ`, the condition `∀ _ : p, φ`;
- `there exists B such that φ` (also `there exist`, `there is`, `there are`) is `∃ B, φ`, and
  `there exists a unique x ∈ S such that φ` the unique existence ArtaReader's `Take` answers
  (`Rule.takeUnique`, `Rule.takeUniqueBounded`);
- `if p, then q` is `∀ _ : p, q`, which is `p → q`;
- `the desired result` is the goal in force at the sentence it is written in, and, in a strong
  induction, `the desired result holds for t` and `the desired result holds for all smaller
  values of n` read the induction hypothesis.

Each is capitalized at the start of a sentence (`For all`, `There exist`, `If`, `The desired
result`). A binding `B` is the binder grammar's groups (`Arta.Binders.groups`): names, then `: τ`, a set
`∈ S` (a type `T` read as `x : T`, `x ⊆ T` as `x : Set T`), or another binder predicate, or a noun
phrase in scope, `for every basis v of V`; its groups joined by `and`, the determiner repeated or
not, `for every basis v of V and every a : τ`.

**Scope** is Lean's binder rule, stated for the words. A binding ends at the first comma, outside
brackets, after a complete group; in `there exists B such that φ` at `such that`; in `if p, then
q`, `p` ends at `, then`. A body extends as far right as possible: to the end of the formula's
slot, a closing bracket, or the slot's stop phrase, as `∀ x, φ` does. A quantifier word never
scopes leftward: the postfix range of a claim, `q for every x ∈ S`, is not formula syntax.

**Reading.** The words are a syntax category of their own, `arta_word_formula`, whose forms
begin with a word. Lean files a term beginning with an identifier under `ident` alone (b4.md, §1),
so `syntax &"there" … : term` would never be tried. ArtaReader's one reader in the identifier slot
(`IdentSlot.reader`) reads them, and `IdentSlot.tokenReader` those led by `for` and `if`: each
gives up at once unless the token begins a form of the category (one table lookup), and otherwise
reads the form, so that `there` and `the` remain names wherever no form begins. A word formula
stands where `∀` does (`leadPrec`): not as an argument of an application, `f there`, which is the
application.

**Meaning.** Each form elaborates to the very term its symbols state: `for all x ∈ S, p` to
`∀ x ∈ S, p`, `there exists x ∈ S such that p` to `∃ x ∈ S, p`, `if p, then q` to `∀ _ : p, q`,
over a type where `S` is one (`arta_forall%`).
-/

namespace Arta.WordFormulas

open Lean Parser

/-- The word formulas: forms that begin with a word, read in a formula by `IdentSlot.reader` and
`IdentSlot.tokenReader`. -/
declare_syntax_cat arta_word_formula (behavior := both)

/-- The condition of a word formula's binding, `such that p`, or of `there exists B`: a term read
as far as Lean's term grammar goes. -/
syntax wordSuchThat := &"such" &"that" withoutForbidden(term)

/-- `for all B, φ` (also `For all`, `for every`, `for each`), with an optional condition `such
that p`: `∀ B, φ`, the condition `∀ _ : p, φ`. The body extends as far right as possible. -/
syntax (name := forAll) ("for" <|> &"For") (&"all" <|> &"every" <|> &"each")
  Arta.Binders.groups (wordSuchThat)? ", " withoutForbidden(term) :
  arta_word_formula

/-- The verb of `there exists`, `there exist`, `there is` or `there are`, with `a unique` if
it says the witness is unique. -/
syntax existsVerb := (&"exists" <|> &"exist" <|> &"is" <|> &"are") (atomic(&"a" &"unique"))?

/-- `there exists B such that φ` (also `There exist`, `there is`, `there are`): `∃ B, φ`. With
`a unique`, the unique existence of one witness. -/
syntax (name := thereExists) (&"there" <|> &"There") existsVerb
  Arta.Binders.groups wordSuchThat : arta_word_formula

/-- `if p, then q` (also `If`): `∀ _ : p, q`. -/
syntax (name := ifThen) ("if" <|> &"If") withoutForbidden(term) ", " &"then"
  withoutForbidden(term) : arta_word_formula

/-- `all smaller values of n`, the values a strong induction's hypothesis holds for. -/
syntax desiredSmaller := &"all" &"smaller" &"values" &"of" withoutForbidden(term:51)

/-- `holds`, `holds for t` or `holds for all smaller values of n`. -/
syntax desiredHolds := &"holds" ("for" (atomic(desiredSmaller) <|> withoutForbidden(term:51)))?

/-- `the desired result` (also `The`), the goal in force, with `holds` and, in a strong induction,
`for t` or `for all smaller values of n`. -/
syntax (name := desiredResult) (&"the" <|> &"The") &"desired" &"result" (desiredHolds)? :
  arta_word_formula

/-- The condition body of `wordSuchThat` (`such that p`). -/
def wordSuchThatBody? (stx : Syntax) : Option Syntax :=
  if stx.isOfKind ``wordSuchThat && stx.getNumArgs ≥ 3 then some stx[2] else none

/-- The `(groups, conditionBody?, body)` parts of `forAll` (`for all B [such that p], φ`). -/
def forAllParts? (stx : Syntax) : Option (Syntax × Option Syntax × Syntax) :=
  if stx.isOfKind ``forAll && stx.getNumArgs ≥ 6 then
    some (stx[2], stx[3].getOptional?.bind wordSuchThatBody?, stx[5])
  else none

/-- The `(groups, body)` parts of `thereExists` (`there exists B such that φ`). -/
def thereExistsParts? (stx : Syntax) : Option (Syntax × Syntax) :=
  if stx.isOfKind ``thereExists && stx.getNumArgs ≥ 4 then
    (wordSuchThatBody? stx[3]).map fun body => (stx[2], body)
  else none

/-- The `(premise, conclusion)` parts of `ifThen` (`if p, then q`). -/
def ifThenParts? (stx : Syntax) : Option (Syntax × Syntax) :=
  if stx.isOfKind ``ifThen && stx.getNumArgs ≥ 5 then some (stx[1], stx[4]) else none

/-- The target value of `desiredResult` (`the desired result [holds [for t | for all smaller
values of n]]`): `some (true, n)` for `all smaller values of n`, `some (false, t)` for `for t`,
or `none` for bare `the desired result [holds]`. -/
def desiredResultValue? (stx : Syntax) : Option (Bool × Syntax) :=
  if !stx.isOfKind ``desiredResult || stx.getNumArgs < 4 then none
  else
    stx[3].getOptional?.bind fun holds =>
      if holds.getNumArgs ≥ 2 && holds[1].getNumArgs == 2 then
        let values := holds[1][1]
        if values.isOfKind ``desiredSmaller && values.getNumArgs ≥ 5 then
          some (true, values[4])
        else some (false, values)
      else none

/-! ## The goal reference -/

/-- The goal in force at the sentence being elaborated, which `the desired result` names: set by
the sentence's elaborator (`withDesiredResult`), local to the proof (`ProofLocal`). -/
initialize desiredGoal : ProofLocal (Option Expr) ← ProofLocal.register none

/-- `k` with `goal` the goal `the desired result` names. -/
def withDesiredResult {α : Type} {m : Type → Type} [Monad m] [MonadEnv m] [MonadFinally m]
    (goal : Expr) (k : m α) : m α := do
  let saved ← desiredGoal.get
  desiredGoal.set (some goal)
  try k finally desiredGoal.set saved

/-- A strong induction's hypothesis, `ih : ∀ m, m < n → B m`: the hypothesis, the type of `m`,
the binder's name, the bound `m < n` as a function of `m`, and `B` as a function of `m`. -/
structure StrongHypothesis where
  hypothesis : LocalDecl
  domain : Expr
  binderName : Name
  /-- `fun m => m < n`, its body with the loose variable `m`. -/
  bound : Expr
  /-- `fun m => B m`, its body with the loose variable `m`. -/
  property : Expr

/-- The strong induction's hypothesis in scope (`Cases.citedHypothesis?`), if it has the shape
`∀ m, m < n → B m`, `B` not mentioning the bound's proof. -/
def strongHypothesis? : MetaM (Option StrongHypothesis) := do
  let some ih ← Cases.citedHypothesis? none | return none
  match (← instantiateMVars ih.type).consumeMData with
  | .forallE m domain (.forallE _ bound body _) _ =>
    if body.hasLooseBVar 0 || !bound.consumeMData.isAppOfArity ``LT.lt 4 then return none
    return some {
      hypothesis := ih, domain := domain, binderName := m, bound := bound,
      property := body.lowerLooseBVars 1 1 }
  | _ => return none

/-- The value below which `the desired result holds for all smaller values of e` speaks, `e`
elaborated as `stated`: the hypothesis's own value `n` where `e` is it, or where `e` is the
expression the induction is on, whose value `n` an equation in scope names (`hn : e = n`, as
`We use strong induction on dim V` states it); otherwise `e`. -/
def StrongHypothesis.valueOf (ih : StrongHypothesis) (stated : Expr) : MetaM Expr := do
  let isDefEq := Meta.isDefEq
  let some n := ih.bound.getAppArgs[3]? | return stated
  if n.hasLooseBVars then return stated
  if ← isDefEq stated n then return n
  let named ← (← getLCtx).anyM fun decl => do
    if decl.isImplementationDetail then return false
    let some (_, lhs, rhs) := (← instantiateMVars decl.type).consumeMData.eq? | return false
    return (← isDefEq rhs n <&&> isDefEq lhs stated) || (← isDefEq lhs n <&&> isDefEq rhs stated)
  return if named then n else stated

open Elab Term Meta in
/-- `the desired result [holds [for t | for all smaller values of n]]`: the goal in force
(`desiredGoal`); in a strong induction, the motive at `t`, with the generalized variables
quantified as the hypothesis quantifies them, or `∀ m, m < n → B m`. -/
@[term_elab desiredResult] def elabDesiredResult : TermElab := fun stx _ => do
  let value? := desiredResultValue? stx
  let result ← match value? with
    | none =>
      let some goal ← desiredGoal.get
        | throwErrorAt stx "`the desired result` is the goal of the sentence it is written in, \
            and nothing here says what that goal is"
      pure goal
    | some (isSmaller, termStx) =>
      let some ih ← strongHypothesis?
        | throwErrorAt stx "`the desired result holds for …` reads the hypothesis `ih` of a strong \
            induction, `∀ m, m < n → …`, and none is in scope"
      if isSmaller then
        let stated ← instantiateMVars (← elabTermEnsuringType termStx ih.domain)
        let n ← ih.valueOf stated
        withLocalDeclD ih.binderName ih.domain fun m => do
          -- The bound `m < n'`: the hypothesis's own `m < n`, its value replaced by `n`.
          let bound := ih.bound.instantiate1 m
          let bound := mkAppN bound.getAppFn (bound.getAppArgs.set! 3 n)
          mkForallFVars #[m] (← mkArrow bound (ih.property.instantiate1 m))
      else
        let t ← instantiateMVars (← elabTermEnsuringType termStx ih.domain)
        pure (ih.property.instantiate1 t)
  -- Each reference has its own outer kind. A goal may already contain a reference from
  -- an earlier restatement; its metadata cannot classify this new reference. Both kinds
  -- are opaque, and only the current-goal kind is a closing.
  let kind := if value?.isNone then `arta.currentResult else `arta.desiredResult
  return mkAnnotation kind result

/-! ## Quantifiers -/

open Elab Term in
/-- `for all B [such that p], φ`: `∀ B, φ`, the condition `∀ _ : p, φ`. -/
@[macro forAll] def expandForAll : Macro := fun stx => do
  let some (groupsStx, cond?, bodyStx) := forAllParts? stx | Macro.throwUnsupported
  let body : Term := ⟨bodyStx⟩
  let body ← match cond? with
    | some condBody => `(∀ _ : $(⟨condBody⟩), $body)
    | none => pure body
  Preamble.quantifyGroups true (Binders.groupsOf groupsStx) body

/-- `if p, then q`: `∀ _ : p, q`. -/
@[macro ifThen] def expandIfThen : Macro := fun stx => do
  let some (premise, conclusion) := ifThenParts? stx | Macro.throwUnsupported
  `(∀ _ : $(⟨premise⟩), $(⟨conclusion⟩))

open Elab Term Meta in
/-- `there exists a unique x B such that φ`, for `x` the one name of its binding `binding`: `∃ x,
A x ∧ ∀ y, A y → y = x`, where `A x` is `φ` for `x : τ` or `x ∈ T` with `T` a type, and `R x ∧
φ` for any other predicate `R` of `x`, as `x ∈ S` with `S` a set, or `x > 0`: the statements
ArtaReader's `Take` answers (`Rule.takeUnique`, `Rule.takeUniqueBounded`). -/
def elabUnique (stx : Syntax) (g : Binders.Group) (body : Syntax) : TermElabM Expr := do
  let #[x] := g.names
    | throwErrorAt g.ref "`there exists a unique` binds one name, the witness that is unique"
  let body : Term := ⟨body⟩
  let lam ← match g.domain with
    | .none => `(fun $x:ident => $body)
    | .type τ => `(fun ($x:ident : $τ) => $body)
    | .pred pred _ _ =>
      let pred : TSyntax `binderPred := ⟨pred⟩
      match Preamble.boundedBy? pred with
      | some (relation, set) =>
        if ← Preamble.isType set then
          let type ← if relation == "∈" then pure set else `($(mkCIdent `Set) $set)
          `(fun ($x:ident : $type) => $body)
        else `(fun $x:ident => satisfies_binder_pred% $x $pred ∧ $body)
      | none => `(fun $x:ident => satisfies_binder_pred% $x $pred ∧ $body)
    | .noun .. =>
      let some said := g.bound x | throwErrorAt g.ref "a noun phrase says nothing"
      `(fun $x:ident => $said ∧ $body)
  let property ← withMacroExpansion stx lam <| elabTerm lam none
  synthesizeSyntheticMVarsNoPostponing
  let property ← instantiateMVars property
  let .lam n type b _ := property.consumeMData
    | throwErrorAt stx "`there exists a unique` did not read as a property of its witness"
  withLocalDeclD n type fun w => do
    let unique ← withLocalDeclD `y type fun y => do
      mkForallFVars #[y] (← mkArrow (b.instantiate1 y) (← mkEq y w))
    let predicate ← mkLambdaFVars #[w] (mkAnd (b.instantiate1 w) unique)
    -- The existential keeps the annotations on the witness binder it reuses.
    mkAppM ``Exists #[property.replace fun e => if e.isLambda then some predicate else none]

open Elab Term in
/-- `there exists B such that φ`: `∃ B, φ`; with `a unique`, `elabUnique`. -/
@[term_elab thereExists] def elabThereExists : TermElab := fun stx expected? => do
  let some (groupsStx, body) := thereExistsParts? stx | throwUnsupportedSyntax
  let groups := Binders.groupsOf groupsStx
  if stx[1][1].isNone then
    let term ← liftMacroM <| Preamble.quantifyGroups false groups ⟨body⟩
    return ← withMacroExpansion stx term <| elabTerm term expected?
  unless groups.size == 1 do
    throwErrorAt groupsStx "`there exists a unique` binds one name, the witness that is unique"
  elabUnique stx groups[0]! body

end Arta.WordFormulas

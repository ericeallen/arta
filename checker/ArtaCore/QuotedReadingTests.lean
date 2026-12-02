import ArtaCore.ControlFuzzer

/-! Reading order and tuple grammar are checked against the public gate (`checkArtifact` against frozen records, then the kernel).

* Take,
  A-Term, J-App and J-Term read a written term at its expected type (H6), as
  Lean's `elabTermEnsuringType` does. The expected type is unified before any
  default instance applies, so `(0 : _)` at `W` is the numeral of `W`.
* the grammar's tuple components are `b ::= t | j`;
  a hole is an argument of J-App, never a component.
* `read` is partial. A string whose
  elaboration leaves a problem stuck has no reading, and a reading leaves no
  pending problem behind, so `read` is a function of its arguments alone. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Lean Meta Elab Term Command ArtaCore

namespace ArtaCore.QuotedReadingTests

/-- A type whose numeral `0` and whose coercion from `Nat` are different values. -/
structure W where
  tag : Nat
def w0 : W := ⟨0⟩
def w1 : W := ⟨1⟩
instance instOfNatW : OfNat W 0 := ⟨w0⟩
instance instCoeNatW : Coe Nat W := ⟨fun _ => w1⟩

theorem takesW (x : W) (_h : x = w1) (_k : True) : True := True.intro

private def abstractLocals (ctx : Telescope) (term : Expr) : Expr :=
  term.abstract (ctx.foldl (init := #[]) fun xs d => xs.push d.toExpr)

private def explicit (e : Expr) : MetaM String :=
  withOptions (fun o => o.setBool `pp.explicit true) do return s!"{← ppExpr e}"

/-- Produce untrusted records, assemble the term, then require `checkArtifact` to
accept exactly that term against frozen records and the kernel to accept it. With
`expected := some s`, the run must refuse with a message containing `s`; with
`term := some t`, an accepted run must assemble `t` (printed explicitly). -/
private def artifact (expected : Option String) (label : String) (c : ArtaCore.Context)
    (proof : Proof) (goal : Expr) (term : Option String := none) : TermElabM Unit := do
  let saved ← Term.saveState
  let outcome ← try
      let value ← (do
        let frozen ← produceContext c (fun c => checkProof c proof goal)
        let checked ← (checkProof frozen proof goal).run' {}
        let locals := c.telescope.foldl (init := #[]) fun xs d => xs.push d.toExpr
        let acceptedType := c.telescope.mkForall locals goal false
        let acceptedValue := c.telescope.mkLambda locals checked.term false
        let _ ← (checkArtifact frozen proof goal acceptedType acceptedValue).run' {}
        match (← getEnv).addDeclCore 0 0 (.thmDecl {
            name := `ArtaCore.BoundaryReadingEvidence, levelParams := [],
            type := acceptedType, value := acceptedValue }) none with
        | .ok _ => explicit checked.term
        | .error e => throwError "kernel refused: {e.toMessageData {}}" : CheckM String).run' {}
      pure (Except.ok value)
    catch e => pure (Except.error (← e.toMessageData.toString))
  saved.restore
  match expected, outcome with
  | none, .ok value =>
    if let some wanted := term then
      unless value == wanted do logError m!"{label}: assembled {value}, expected {wanted}"
    logInfo m!"BOUNDARY_READING_ACCEPTED/{label}: {value}"
  | some refusal, .error actual =>
    if actual.contains refusal then logInfo m!"BOUNDARY_READING_REFUSED/{label}: {refusal}"
    else logError m!"{label}: expected {refusal}, got {actual}"
  | none, .error actual => logError m!"{label}: refused: {actual}"
  | some refusal, .ok value => logError m!"{label}: accepted {value}, expected refusal {refusal}"

private def mkInterface (roots : NameSet) (kinds : NameSet) : TermElabM Interface := do
  let ambient ← getEnv
  let signature ← match closure ambient roots with
    | .ok s => pure s
    | .error m => throwError "{m}"
  let mut results : NameSet := {}
  for n in signature do
    if let some ci := ambient.find? n then
      if ← Meta.isProp ci.type then results := results.insert n
  let closers : Array Closer := #[{name := `evidence, theory := #[]}]
  return ({ambient, signature, base := signature, results, rawKinds := kinds, closers} : Interface)

private partial def syntaxKinds : Syntax → NameSet → NameSet
  | .node _ k args, kinds => args.foldl (fun kinds arg => syntaxKinds arg kinds) (kinds.insert k)
  | .ident .., kinds => kinds.insert identKind
  | _, kinds => kinds

elab "#boundary_reading_order" : command => liftTermElabM do
  let truth := Lean.mkConst ``True
  let evidence := Lean.mkConst ``True.intro
  let wTy := Lean.mkConst ``W
  let roots : NameSet := {``True, ``True.intro, ``Nat, ``Eq, ``Eq.refl, ``rfl, ``Exists, ``W, ``W.mk,
    ``w0, ``w1, ``instOfNatW, ``instCoeNatW, ``OfNat.ofNat, ``instOfNatNat, ``takesW, ``Coe.coe,
    ``Rule.take, ``Rule.note, ``And, ``And.intro}
  let interface ← mkInterface roots (rootRawKinds.insert `«term_=_» |>.insert `«term∃_,_»)
  let base : ArtaCore.Context := {interface, signature := interface.signature, telescope := {}, leaves := #[]}
  let existsEq (value : Name) : MetaM Expr := withLocalDeclD `x wTy fun x => do
    mkAppM ``Exists #[← mkLambdaFVars #[x] (← mkEq x (Lean.mkConst value))]

  -- T1: the witness `(0 : _)` read at `W` is `w0`, so the continuation goal is
  -- `w0 = w1`, which `w1 = w1` does not state.
  artifact (some "Show states a different goal") "T1 Take: witness `(0 : _)` at `W`, then `w1 = w1`" base
    (.take (.text "(0 : _)") (.show {} (.text "w1 = w1") (.term "rfl"))) (← existsEq ``w1)
  artifact (some "Show states a different goal") "control: witness `0` at `W`, then `w1 = w1`" base
    (.take (.text "0") (.show {} (.text "w1 = w1") (.term "rfl"))) (← existsEq ``w1)
  -- The positive side of the same reading: `(0 : _)` at `W` supplies `w0`.
  artifact none "positive: witness `(0 : _)` at `W`, then `w0 = w0`" base
    (.take (.text "(0 : _)") (.show {} (.text "w0 = w0") (.term "rfl"))) (← existsEq ``w0)

  -- T2: J-App reads the explicit argument at its domain `W`; `rfl` cannot then prove `w0 = w1`.
  let c := {base with leaves := #[{path := #[0, 2], term := evidence}]}
  artifact (some "Type mismatch") "T2 J-App: explicit argument `(0 : _)` at `W`, then `rfl : x = w1`" c
    (.show {} (.supplied truth) (.app (.label ``takesW) #[.term "(0 : _)", .term "rfl", .closer `evidence #[]])) truth
  artifact none "control: explicit argument `w1`, then `rfl : x = w1`" c
    (.show {} (.supplied truth) (.app (.label ``takesW) #[.term "w1", .term "rfl", .closer `evidence #[]])) truth

  -- Lean reads these at their expected types; so must the checker.
  let zero ← mkAppOptM ``OfNat.ofNat #[wTy, mkRawNatLit 0, Lean.mkConst ``instOfNatW]
  let zeroEq ← mkEq zero zero
  artifact none "J-Term: `(Eq.refl 0 : _)` at `(0 : W) = 0`" base
    (.show {} (.supplied zeroEq) (.term "(Eq.refl 0 : _)")) zeroEq
  artifact none "control: `Eq.refl 0` at `(0 : W) = 0`" base
    (.show {} (.supplied zeroEq) (.term "Eq.refl 0")) zeroEq
  artifact none "F12b Take: `(⟨0⟩ : _)` at `W`, then `(⟨0⟩ : W) = w0`" base
    (.take (.text "(⟨0⟩ : _)") (.show {} (.text "(⟨0⟩ : W) = w0") (.term "rfl"))) (← existsEq ``w0)

  -- `b ::= t | j`. A hole is not a tuple component, even with a recorded witness.
  let existsNat ← withLocalDeclD `n (Lean.mkConst ``Nat) fun n => do
    mkAppM ``Exists #[← mkLambdaFVars #[n] (← mkEq n n)]
  artifact (some "J-Tuple: a component is a term or a justification, not a hole")
    "J-Tuple: a recorded hole as a tuple component" {base with leaves := #[{path := #[0, 0], term := mkNatLit 0}]}
    (.show {} (.supplied existsNat) (.tuple #[.hole, .term "rfl"])) existsNat
  artifact none "control: the witness written as a term" base
    (.show {} (.supplied existsNat) (.tuple #[.term "0", .term "rfl"])) existsNat
#boundary_reading_order

def stuckTexts : Array String := #[
  "(n : (fun _ => Nat) default)",
  "(n : (fun _ _ => Nat) default default)",
  "(n : id ((fun _ => Nat) default))"]

elab "#boundary_stuck_reading" : command => liftTermElabM do
  let nat := Lean.mkConst ``Nat
  let ambient ← getEnv
  let (ctx, _) ← (addVariable {} `n nat).run' {}
  let mut kinds : NameSet := rootRawKinds
  for text in stuckTexts.push "(n : (fun _ => Nat) inferInstance)" do
    if let .ok s := Parser.runParserCategory ambient `term text then kinds := syntaxKinds s kinds
  let roots : NameSet := {``Nat, ``inferInstance, ``Inhabited, ``Inhabited.default, ``id, ``Eq,
    ``Eq.refl, ``Rule.note, ``True, ``True.intro}
  let interface ← mkInterface roots kinds
  let base : ArtaCore.Context := {interface, signature := interface.signature, telescope := ctx, leaves := #[]}
  let goal ← withLCtx ctx #[] do mkEq (ctx.getFVars[0]!) (ctx.getFVars[0]!)
  -- P1: Lean refuses each of these ("typeclass instance problem is stuck").
  for text in stuckTexts do
    artifact (some "typeclass instance problem is stuck") s!"P1 J-Term: `Eq.refl {text}`" base
      (.show {} (.supplied (abstractLocals ctx goal)) (.term s!"Eq.refl {text}")) goal
  artifact (some "type class instance expected") "P1 J-Term: `Eq.refl (n : (fun _ => Nat) inferInstance)`" base
    (.show {} (.supplied (abstractLocals ctx goal)) (.term "Eq.refl (n : (fun _ => Nat) inferInstance)")) goal
  artifact none "control: `Eq.refl (n : Nat)`" base
    (.show {} (.supplied (abstractLocals ctx goal)) (.term "Eq.refl (n : Nat)")) goal
  -- P2 (state): no reading, refused or completed, leaves a pending problem behind.
  for text in #["Eq.refl (n : (fun _ => Nat) default)", "Eq.refl (n : Nat)"] do
    let saved ← Term.saveState
    let before := (← getThe Term.State).pendingMVars.length
    let outcome ← try
        discard <| (readLeanTerm interface interface.signature ctx text (some goal)).run' {}
        pure "read"
      catch e => pure s!"refused: {((← e.toMessageData.toString).splitOn "\n")[0]!}"
    let after := (← getThe Term.State).pendingMVars.length
    saved.restore
    if after == before then logInfo m!"BOUNDARY_READING_NO_PENDING/{text}: {outcome}"
    else logError m!"`{text}` ({outcome}) left {after - before} pending elaboration problems behind"
#boundary_stuck_reading

/-! Quotations and written universe names.

* (c), a quotation matches up to bound names and binder
  visibility, so `‹∀ x : Nat, x = x›` quotes the fact stated `∀ {x : Nat}, x = x`; a formula
  that differs otherwise quotes nothing.
* the quotation denotes the last matching fact. The recorded
  constant occurrences must instantiate the quotation at that fact's universe.
* (d), a written term may not name a universe in this release. -/
universe u

private theorem fromUnitEquation (_ : PUnit.unit.{u} = PUnit.unit) : True := True.intro

private def universeCheck (expected : Option String) (label : String) (c : ArtaCore.Context)
    (proof : Proof) (goal : Expr) : TermElabM Unit := do
  let saved ← Term.saveState
  let outcome ← try
      (do
        let frozen ← produceContext c (fun c => checkProof c proof goal)
        let checked ← (checkProof frozen proof goal).run' {}
        let locals := c.telescope.foldl (init := #[]) fun xs d => xs.push d.toExpr
        let _ ← (checkArtifact frozen proof goal (c.telescope.mkForall locals goal false)
          (c.telescope.mkLambda locals checked.term false)).run' {}
        pure () : CheckM Unit).run' {}
      pure none
    catch e => pure (some (← e.toMessageData.toString))
  saved.restore
  match expected, outcome with
  | none, none => logInfo m!"BOUNDARY_READING_ACCEPTED/{label}"
  | some refusal, some actual =>
    if actual.contains refusal then logInfo m!"BOUNDARY_READING_REFUSED/{label}: {refusal}"
    else logError m!"{label}: expected {refusal}, got {actual}"
  | none, some actual => logError m!"{label}: refused: {actual}"
  | some refusal, none => logError m!"{label}: accepted, expected refusal {refusal}"

elab "#boundary_quotations_universes" : command => liftTermElabM do
  let nat := Lean.mkConst ``Nat
  let roots : NameSet := {``True, ``True.intro, ``Nat, ``Eq, ``Eq.refl, ``rfl, ``PUnit, ``PUnit.unit,
    ``OfNat.ofNat, ``instOfNatNat, ``Rule.note}
  let interface ← mkInterface roots (rootRawKinds.insert `«term_=_» |>.insert `«term‹_›»)
  let base : ArtaCore.Context := {interface, signature := interface.signature, telescope := {}, leaves := #[]}
  -- (c), the fact `k : ∀ {x : Nat}, x = x`, quoted with an explicit binder.
  let implicitForall : Expr :=
    .forallE `x nat (mkApp3 (Lean.mkConst ``Eq [.succ .zero]) nat (.bvar 0) (.bvar 0)) .implicit
  let (ctx, _) ← (addVariable {} `k implicitForall).run' {}
  let zero := mkApp3 (Lean.mkConst ``OfNat.ofNat [.zero]) nat (mkRawNatLit 0)
    (mkApp (Lean.mkConst ``instOfNatNat) (mkRawNatLit 0))
  let zeroEq ← mkEq zero zero
  let quoted := fun (text : String) =>
    (Proof.show {} (.supplied (abstractLocals ctx zeroEq)) (.term text))
  artifact none "(c) `‹∀ x : Nat, x = x›` quotes the fact stated `∀ {x : Nat}, x = x`"
    {base with telescope := ctx} (quoted "‹∀ x : Nat, x = x› (x := 0)") zeroEq
  artifact none "(c) control: up to bound names, `‹∀ y : Nat, y = y›`"
    {base with telescope := ctx} (quoted "‹∀ y : Nat, y = y› (x := 0)") zeroEq
  artifact (some "no fact matches the quoted formula") "(c) control: `‹∀ x : Nat, 0 = x›` quotes no fact"
    {base with telescope := ctx} (quoted "‹∀ x : Nat, 0 = x› (x := 0)") zeroEq
  artifact none "(c) control: the fact cited by name" {base with telescope := ctx} (quoted "k") zeroEq
  -- the quotation's record agrees with the preceding fact.
  let unitEq := mkApp3 (Lean.mkConst ``Eq [.succ .zero])
    (Lean.mkConst ``PUnit [.succ .zero]) (Lean.mkConst ``PUnit.unit [.succ .zero]) (Lean.mkConst ``PUnit.unit [.succ .zero])
  let (unitCtx, _) ← (addVariable {} `h unitEq).run' {}
  artifact none "`‹PUnit.unit = PUnit.unit›` at the recorded instance"
    {base with telescope := unitCtx} (.show {} (.supplied (abstractLocals unitCtx unitEq)) (.term "‹PUnit.unit = PUnit.unit›")) unitEq
  artifact none "control: the fact cited by name"
    {base with telescope := unitCtx} (.show {} (.supplied (abstractLocals unitCtx unitEq)) (.term "h")) unitEq
  -- (d), `Type u` names the item's universe parameter, which a written term may not.
  let uType := Expr.sort (.succ (.param `u))
  let (uCtx, _) ← (addVariable {} `α uType).run' {}
  let uBase := {base with telescope := uCtx, universeParams := [`u]}
  let goal := Expr.forallE `β uType (Lean.mkConst ``True) .default
  universeCheck (some "unresolved identifier u") "(d) Let: the domain `Type u` names a universe" uBase
    (.let `β (.text "Type u") (.show {} "True" (.term "True.intro"))) goal
  universeCheck none "(d) control: the same binder with its domain supplied" uBase
    (.let `β (.supplied uType) (.show {} "True" (.term "True.intro"))) goal
#boundary_quotations_universes

private def expectQuotationRefusal {α : Type} (label message : String) (check : CheckM α) :
    TermElabM Unit := do
  let actual ← try
    discard <| check.run' {}
    pure "accepted"
  catch e => pure (← e.toMessageData.toString)
  unless actual.contains message do throwError "{label}: expected {message}, got {actual}"
  logInfo m!"QUOTATION_RECORD_REFUSED/{label}: {message}"

elab "#quotation_records" : command => liftTermElabM do
  let source := "PUnit.unit = PUnit.unit"
  let unitEq (level : Level) :=
    let unit := Lean.mkConst ``PUnit.unit [level]
    mkApp3 (Lean.mkConst ``Eq [level]) (Lean.mkConst ``PUnit [level]) unit unit
  let earlier := Level.succ .zero
  let later := Level.succ earlier
  let goal := unitEq earlier
  let interface ← mkInterface {``PUnit, ``PUnit.unit, ``Eq, ``True, ``fromUnitEquation}
    (rootRawKinds.insert `«term_=_» |>.insert `«term‹_›»)
  let (ctx, h) ← (addVariable {} `h goal).run' {}
  let base : ArtaCore.Context := {interface, signature := interface.signature, telescope := ctx, leaves := #[]}
  let type := ctx.mkForall #[h] goal false
  let value := ctx.mkLambda #[h] h false
  let mismatch := "recorded levels do not match the quoted fact"
  for (label, reason, term) in #[
      ("term", ({} : Reason), s!"‹{source}›"),
      ("reason", {facts := .only #[.formula source]}, "h")] do
    let proof := Proof.show reason (.supplied (abstractLocals ctx goal)) (.term term)
    let frozen ← (produceContext base (fun c => checkProof c proof goal)).run' {}
    let some quote := frozen.readingInstances[0]? | throwError "missing quotation record"
    unless quote.source == source && quote.levels == constantUniverseVectors goal do
      throwError "unexpected quotation record: {quote.source} {quote.levels}"
    discard <| (checkArtifact frozen proof goal type value).run' {}
    fuzzRecords s!"quotation-{label}" frozen proof goal type value
    let replaceQuote := fun levels => frozen.readingInstances.set! 0 {quote with levels}
    for (records, message) in #[
        (replaceQuote (constantUniverseVectors (unitEq later)), mismatch),
        (#[], "missing recorded reading at 0:"),
        (replaceQuote quote.levels.pop, "missing recorded constant occurrence at 0:3:"),
        (replaceQuote (quote.levels.push []), "unused recorded constant occurrences at 0:"),
        (frozen.readingInstances.push quote, "unused recorded readings")] do
      expectQuotationRefusal label message
        (checkArtifact {frozen with readingInstances := records} proof goal type value)
    logInfo m!"QUOTATION_RECORD_ACCEPTED/{label}: {quote.levels.size} constant occurrences"
  -- Both facts match the open quotation. The accepted artifact must use the later fact.
  let (both, k) ← (addVariable ctx `k (unitEq later)).run' {}
  let truth := Lean.mkConst ``True
  let bothFacts := {base with telescope := both}
  let proof := Proof.show {} (.supplied truth) (.term s!"fromUnitEquation ‹{source}›")
  let frozen ← (produceContext bothFacts (fun c => checkProof c proof truth)).run' {}
  let type := both.mkForall #[h, k] truth false
  let value := both.mkLambda #[h, k] (mkApp (Lean.mkConst ``fromUnitEquation [later]) k) false
  discard <| (checkArtifact frozen proof truth type value).run' {}
  let denotation ← (do frozen.beginJudgment truth; resolveFact frozen (.formula source)).run' {}
  unless denotation == k do throwError "the prose quotation cited the earlier fact"
  logInfo "QUOTATION_RECORD_ACCEPTED/the term and prose reason cite the later fact"
  -- Change every occurrence together, including the enclosing polymorphic theorem.
  let changed := frozen.readingInstances.map fun record =>
    {record with levels := record.levels.map fun levels => if levels == [later] then [earlier] else levels}
  let mutant := {frozen with readingInstances := changed}
  expectQuotationRefusal "coordinated levels in a term" mismatch (checkProof mutant proof truth)
  expectQuotationRefusal "earlier fact in a reason" mismatch
    (do mutant.beginJudgment truth; resolveFact mutant (.formula source))
  fuzzRecords "quotation-alternate-fact" frozen proof truth type value
  -- A level fixed by the text still distinguishes the earlier fact.
  let fixedSource := "PUnit.unit.{1} = PUnit.unit"
  let fixed := {bothFacts with
    readingInstances := #[{source := fixedSource, levels := constantUniverseVectors goal}]}
  let selected ← (do fixed.beginJudgment truth; resolveFact fixed (.formula fixedSource)).run' {}
  unless selected == h do throwError "the quotation ignored its written universe level"
  -- Looking up a fact may match a bare sort, but no constant vector fixes that sort.
  let bareSort := "∀ _ : Type _, True"
  let formula := Expr.forallE .anonymous (.sort later) truth .default
  let (sortCtx, _) ← (addVariable {} `s formula).run' {}
  let unrecorded := {base with
    telescope := sortCtx
    readingInstances := #[{source := bareSort, levels := constantUniverseVectors formula}]}
  expectQuotationRefusal "unrecorded sort in a quotation" "unresolved recorded universe instance"
    (do unrecorded.beginJudgment truth; resolveFact unrecorded (.formula bareSort))

#quotation_records

end ArtaCore.QuotedReadingTests

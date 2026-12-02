import ArtaCore.ControlFuzzer

set_option autoImplicit false
namespace ArtaCore.RuleTests
open Lean Meta Elab Term Command

structure Carrier where
  type : Type
instance : CoeSort Carrier Type := ⟨Carrier.type⟩

universe u
/-- Stands for the library's classical result `¬¬a → a` in these core-only tests,
which import no library. -/
theorem doubleNegation {a : Prop} : ¬¬a → a := Classical.byContradiction
theorem polymorphic (_A : Type u) (C : Prop) (minor : C) : C := minor
theorem badMajor (C : Prop) (minor : C) (_major : C) : C := minor
theorem badConclusion (C : Prop) (_minor : C) : True := True.intro
theorem implicitProof {h : True} (_explicit : True) : True := h
theorem extraResult : True := True.intro
theorem zeroEquation : Nat.zero = Nat.zero := rfl
theorem badParameter (C : Nat → Prop) (z : Nat) (_p : Fin z) (minor : ∀ n, C n) : C z := minor z
theorem badTarget (C : Nat → Prop) (z : Nat) (minor : ∀ n, n = z → C n) : C z := minor z rfl
theorem badMinor (C : Prop) (minor : C) (_later : minor = minor) : C := minor
theorem oldDependentTarget (p : Nat) (C : Nat → Prop) (minor : C p)
    (n : Nat) (side : n = p) : C n := side.symm ▸ minor

private def refuses {α : Type} (fragment : String) (action : CheckM α) : CheckM Unit := do
  let before ← get
  let reason ← try
    let _ ← action
    pure none
  catch e => pure (some (← e.toMessageData.toString))
  set before
  match reason with
  | none => throwError "control unexpectedly passed: {fragment}"
  | some s => unless (s.splitOn fragment).length > 1 do
      throwError "expected {fragment}, got {s}"

private def readType (source : String) : TermElabM Expr := do
  let .ok s := Parser.runParserCategory (← getEnv) `term source
    | throwError "test goal parse failed"
  instantiateMVars (← elabTermAndSynthesize s (some (.sort .zero)))

private def doneTrue : Proof := .show {} "True" (.term "True.intro")

elab "#rule_controls" : command => liftTermElabM do
  let ambient ← getEnv
  let roots := ([``True, ``False, ``Not, ``Nat, ``List, ``List.rec, ``congrArg, ``And, ``Exists, ``id,
    ``OfNat.ofNat, ``instOfNatNat, ``Carrier, ``instCoeSortCarrierType, ``polymorphic, ``badMajor, ``badConclusion, ``implicitProof, ``zeroEquation, ``badParameter, ``badTarget, ``badMinor, ``oldDependentTarget, ``Or.elim, ``Fin.val,
    ``Rule.note, ``Rule.suffices, ``Rule.choose, ``Rule.take,
    ``doubleNegation] : List Name).foldl (·.insert ·) {}
  let sig ← match closure ambient roots with
    | .ok s => pure s
    | .error e => throwError "{e}"
  let i : Interface := {
    ambient, signature := sig, base := sig, results := sig, rawKinds := rootRawKinds.insert `«term¬_» |>.insert `«term_=_»
    equations := #[( ``Nat.zero, #[``zeroEquation])]
    closers := #[{ name := `evidence, theory := #[] }]
    eliminators := #[
      { name := ``polymorphic, cases := #[(`minor, 0)], positions := #[0, 1, 2], hasMajor := false },
      { name := ``badMajor, cases := #[(`minor, 0)], positions := #[0, 1, 2] },
      { name := ``badConclusion, cases := #[(`minor, 0)], positions := #[0, 1], hasMajor := false },
      { name := ``badParameter, cases := #[(`minor, 1)], positions := #[1, 3, 0, 2], hasMajor := false },
      { name := ``badTarget, cases := #[(`minor, 2)], positions := #[0, 2, 1], hasMajor := false },
      { name := ``oldDependentTarget, cases := #[(`minor, 0)], positions := #[0, 1, 2, 3, 4] },
      { name := ``badMinor, cases := #[(`minor, 0)], positions := #[0, 1, 2] },
      { name := ``Or.elim, cases := #[(`inl, 1), (`inr, 1)], positions := #[0, 1, 2, 5, 3, 4] },
      { name := ``Nat.rec, cases := #[(`zero, 0), (`succ, 2)], positions := #[0, 1, 2, 3], hasMajor := false },
      { name := ``List.rec, cases := #[(`nil, 0), (`cons, 3)], positions := #[0, 1, 2, 3, 4], hasMajor := false }] }
  let c : Context := { interface := i, signature := sig, telescope := {}, leaves := #[] }
  let tests : Array (String × String × Proof) := #[
    ("Have", "True", .have false {} `h "True" (.term "True.intro") (.show {} "True" (.term "h"))),
    ("Show", "True", doneTrue),
    ("Suffices", "True", .suffices {} "True" (.term "id") doneTrue),
    ("Let", "∀ n : Nat, True", .let `n "Nat" doneTrue),
    ("Let arrow type universe", "∀ f : Nat → Nat, True", .let `f "Nat → Nat" doneTrue),
    ("Suppose", "True → True", .suppose `h "True" (.show {} "True" (.term "h"))),
    ("Choose/J-Tuple", "True", .choose {} `x "Nat" `h "True"
      (.tuple #[.term "0", .term "True.intro"]) (.show {} "True" (.term "h"))),
    ("Take", "∃ n : Nat, True", .take "0" doneTrue),
    ("LetDef", "True", .letDef `n "Nat.zero" doneTrue),
    ("LetDef equation citation", "True", .letDef `n "Nat.zero" <|
      .show { results := .only #[`n] } "True" (.term "Rule.note n_def (fun _ => True.intro)")),
    ("LetDef equation counts for hence", "True", .letDef `n "Nat.zero" <|
      .show { hence := true } "True" (.term "Rule.note n_def (fun _ => True.intro)")),
    ("LetDef equation skipped by this", "True", .have false {} `h "True" (.term "True.intro") <|
      .letDef `n "Nat.zero" (.show {} "True" (.term "this"))),
    ("Global definition equation citation", "True", .show { results := .only #[``Nat.zero] } "True"
      (.term "Rule.note zeroEquation (fun _ => True.intro)")),
    ("Unmarked equation remains this", "True", .letDef `n "Nat.zero" <|
      .have false {} `h "n = Nat.zero" (.term "n_def") <|
      .show { facts := .only #[.this] } "True" (.term "Rule.note this (fun _ => True.intro)")),
    ("Split", "True ∧ True", .split #[(`left, doneTrue), (`right, doneTrue)]),
    ("Split zero fields", "True", .split #[]),
    ("Cases polymorphic parameter", "True", .cases #[] ``polymorphic #["Nat"] none
      #[(`minor, #[], doneTrue)]),
    -- Reading Nat assigns List.rec's universe. Its minor's original type
    -- still carries that metavariable when checked against the branch term.
    ("Cases assigned universe in minor", "∀ xs : List Nat, xs = xs", .let `xs "List Nat" <|
      .cases #[`xs] ``List.rec #["Nat"] none
        #[(`nil, #[], .show {} "(List.nil : List Nat) = List.nil" (.term "Eq.refl List.nil")),
          (`cons, #[`x, `ys, `ih], .show {} "List.cons x ys = List.cons x ys"
            (.term "congrArg (List.cons x) ih"))]),
    ("Cases recursor/dependent let", "∀ n : Nat, True", .let `n "Nat" <| .letDef `d "n" <|
      .cases #[`n] ``Nat.rec #[] none
        #[(`zero, #[], doneTrue), (`succ, #[`k, `ih], doneTrue)]),
    -- τ is original d.val, while Δ copies d : Fin n and its dependent fact.
    -- Capturing d in τ would put the not-yet-bound copy in its own domain.
    ("Cases old dependent in target", "∀ n : Nat, ∀ d : Fin n, n = Fin.val d → True",
      .let `n "Nat" <| .let `d "Fin n" <| .suppose `h "n = Fin.val d" <|
        .cases #[`n] ``oldDependentTarget #["Fin.val d"] (some ({}, .term "h"))
          #[(`minor, #[], doneTrue)]),
    ("Cases displayed reordering", "True", .cases #[] ``Or.elim #["True", "True"]
      (some ({}, .term "Or.inl True.intro"))
      #[(`inl, #[`h], .show {} "True" (.term "h")), (`inr, #[`h], .show {} "True" (.term "h"))]),
    ("Cases for-list", "∀ n m : Nat, True", .let `n "Nat" <| .let `m "Nat" <|
      .casesFor #[`n] #[`m] ``Nat.rec #[] none
        #[(`zero, #[], doneTrue), (`succ, #[`k, `ih], doneTrue)]),
    -- Proof by contradiction has no construct: Suffices ¬¬G, cited, then Suppose ¬G.
    ("Suffices and Suppose for a contradiction", "True",
      .suffices { facts := .only #[], results := .only #[``doubleNegation] } "¬¬True"
        (.term "doubleNegation") <|
      .suppose `h "¬True" (.show {} "False" (.term "h True.intro"))),
    ("Suppose at a negated goal", "¬¬True",
      .suppose `h "¬True" (.show {} "False" (.term "h True.intro"))) ]
  for (name, source, proof) in tests do
    let goal ← readType source
    let (_, stats) ← (do
      let c ← produceContext c (fun c => checkProof c proof goal)
      let checked ← checkProof c proof goal
      typed ambient sig {} checked.term goal
      let _ ← checkControlArtifact c proof goal goal checked.term
      let wrapped := mkApp (.lam `ignored goal checked.term .default) checked.term
      refuses "artifact value differs structurally" (checkControlArtifact c proof goal goal wrapped)
      : CheckM Unit).run { environments := #[(sig, ambient)] }
    logInfo m!"{name}: passed ({stats.kernelCalls} kernel calls)"
  let trueGoal := Lean.mkConst ``True
  let (_, _) ← (do
    let (carrierCtx, _) ← addVariable {} `carrier (Lean.mkConst ``Carrier)
    let carrierC := { c with telescope := carrierCtx }
    let carrierReader := {carrierC with produceUniverses := true}
    refuses "binder domain is not a type" (carrierReader.readType "carrier")
    let _ ← carrierReader.readType (.carrier "carrier")
    let (artifactCtx, _) ← addVariable {} `n (Lean.mkConst ``Nat)
    let artifactC ← produceContext { c with telescope := artifactCtx }
      (fun c => checkProof c doneTrue trueGoal)
    -- Accepted artifacts are closed declarations, even when n is unused.
    refuses "artifact statement differs" <|
      checkControlArtifact artifactC doneTrue trueGoal trueGoal (Lean.mkConst ``True.intro)
    let binders := artifactCtx.foldl (init := #[]) fun xs d => xs.push d.toExpr
    let acceptedType := artifactCtx.mkForall binders trueGoal false
    let acceptedValue := artifactCtx.mkLambda binders (Lean.mkConst ``True.intro) false
    let _ ← checkControlArtifact artifactC doneTrue trueGoal acceptedType acceptedValue
    let convertibleType := mkApp (.lam `P (.sort .zero) (.bvar 0) .default) acceptedType
    refuses "artifact statement differs" <|
      checkControlArtifact artifactC doneTrue trueGoal convertibleType acceptedValue
    refuses "Cases side premise presence differs from declaration" <|
      checkProducedControlProof c (.cases #[] ``polymorphic #["Nat"] (some ({}, .term "by exact True.intro"))
        #[(`minor, #[], doneTrue)]) trueGoal
    let implication := Expr.forallE `h trueGoal trueGoal .default
    let (firstCtx, first) ← addVariable {} `first implication
    let (bothCtx, _) ← addVariable firstCtx `last implication
    let referenceContext := { c with
      telescope := bothCtx
      leaves := #[{ path := #[0], term := Lean.mkConst ``True.intro }] }
    let reason : Reason := { facts := .only #[.label `first] }
    for head in #[Reference.this, Reference.formula "True → True"] do
      refuses "cited fact does not occur" <|
        checkProducedObligation referenceContext reason (.app head #[.closer `evidence #[]]) trueGoal
    unless first.isFVar do throwError "invalid reference fixture"
    -- A citation requires first; it does not prohibit the independent latest fact.
    let _ ← checkProducedObligation { referenceContext with leaves := #[] } reason
      (.term "first (last True.intro)") trueGoal
    let _ ← checkProducedControlProof c (.show {} (.supplied trueGoal) (.term "True.intro")) trueGoal
    refuses "kernel type mismatch" <|
      checkProducedControlProof c (.show {} (.supplied (Lean.mkConst ``Nat.zero)) (.term "True.intro")) trueGoal
    refuses "binder domain is not a type" <|
      checkProducedControlProof c (.choose {} `n (.supplied (Lean.mkConst ``Nat.zero)) `h "True"
        (.tuple #[.term "0", .term "True.intro"]) doneTrue) trueGoal
    refuses "cited definition does not occur" <|
      checkProducedControlProof c (.letDef `n "Nat.zero" <| .show { results := .only #[`n] } "True" (.term "True.intro")) trueGoal
    refuses "this has no preceding fact" <|
      checkProducedControlProof c (.letDef `n "Nat.zero" <| .show {} "True" (.term "this")) trueGoal
    refuses "eliminator D0" <|
      checkProducedControlProof c (.let `n "Nat" <| .cases #[`n] ``badParameter #["0"] none
        #[(`minor, #[`k], doneTrue)]) (.forallE `n (Lean.mkConst ``Nat) trueGoal .default)
    refuses "eliminator D1" <|
      checkProducedControlProof c (.let `n "Nat" <| .cases #[`n] ``badTarget #[] none
        #[(`minor, #[`k, `eq], doneTrue)]) (.forallE `n (Lean.mkConst ``Nat) trueGoal .default)
    refuses "eliminator D2" <|
      checkProducedControlProof c (.cases #[] ``badMinor #[] (some ({}, .term "True.intro"))
        #[(`minor, #[], doneTrue)]) trueGoal
    let ambientSignature ← closed ambient (sig.insert ``extraResult)
    let applicationInterface := { i with
      signature := ambientSignature, results := ambientSignature,
      closers := #[{ name := `evidence, theory := #[``extraResult] }] }
    let applicationContext := { c with
      signature := ambientSignature
      interface := applicationInterface
      leaves := #[{ path := #[0], term := Lean.mkConst ``extraResult },
        { path := #[1], term := Lean.mkConst ``extraResult }] }
    let application ← checkProducedJustification applicationContext
      (.app (.label ``implicitProof) #[.closer `evidence #[]]) trueGoal
    unless application.theory.contains ``extraResult do throwError "lost argument theory"
    refuses "Cases conclusion is not the generic motive" <|
      checkProducedControlProof c (.cases #[] ``badConclusion #[] none #[(`minor, #[], doneTrue)]) trueGoal
    refuses "Cases side premise depends on motive" <|
      checkProducedControlProof c (.cases #[] ``badMajor #[] (some ({}, .term "True.intro")) #[(`minor, #[], doneTrue)]) trueGoal
    let reduced := sig.erase ``polymorphic
    let cut := { c with signature := reduced, interface := { i with base := reduced } }
    refuses "constant outside signature" <|
      checkProducedControlProof cut (.cases #[] ``polymorphic #["Nat"] none #[(`minor, #[], doneTrue)]) trueGoal
    let (ctx, _) ← addDefinition {} `d (.forallE `h trueGoal trueGoal .default)
      (.lam `h trueGoal (Lean.mkConst ``True.intro) .default)
    let localContext := { c with telescope := ctx }
    refuses "reference names a definition" <|
      checkProducedJustification localContext (.app (.label `d) #[.closer `evidence #[]]) trueGoal
    refuses "label of a claim marked arg is unused" <|
      checkProducedControlProof c (.have false {} `h "True" (.term "True.intro") doneTrue) trueGoal
    -- Suppose has one rule: a goal that is not an implication is refused, whatever the formula.
    refuses "Let/Suppose requires a binder" <|
      checkProducedControlProof c (.suppose `h "¬True" (.show {} "False" (.term "h True.intro"))) trueGoal
    : CheckM Unit).run { environments := #[(sig, ambient)] }
  logInfo "Occurrence-only reasons, supplied typing, definition equations, Cases D0–D2/reordering/for-list, J-App theories and structural mutation controls passed"

#rule_controls
end ArtaCore.RuleTests

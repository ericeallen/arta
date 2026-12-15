import ArtaCore.ControlFuzzer
import ArtaCore.Input.Parser
import ArtaCore.Input.GenericInduction
import ArtaCore.Input.InductionSurface
import ArtaCore.Input.Interfaces

/-! Actual theorem-command bytes exercise imported structural induction.
The source cases, fixed parameters, kernel proof and independent surface
verdict are all checked, including a core-accepted source-name mutation. -/
namespace ArtaCore.Input
open Lean Meta Elab Term Command

private def fakeZero : Nat := 0

private def structuralSource (field : String := "k") (base : String := "0") : String :=
  s!"Theorem generic_nat_control\n  Then n = n.\nProof\n  We use induction on n using Nat.twoStepInduction\n  Case {base}\n    Then 0 = 0 := Eq.refl 0\n  Case 1\n    Then 1 = 1 := Eq.refl 1\n  Case {field} + 2\n    Then {field} + 2 = {field} + 2 := congrArg (fun r : Nat ↦ r + 2) ih{field}\n"

private def defaultSource : String :=
  "Theorem generic_nat_default\n  Then n = n.\nProof\n  We use induction on n\n  Case 0\n    Then 0 = 0 := Eq.refl 0\n  Case k + 1\n    Then k + 1 = k + 1 := congrArg Nat.succ ih\n"

private def multipleSource : String :=
  "Theorem generic_multiple_control\n  Then P m n.\nProof\n  We use induction on m and n using Nat.gcd.induction\n  Case H0 j\n    Then P 0 j := base j\n  Case H1 i j positive\n    Then P i j := step i j positive ih\n"

private def listSource : String :=
  "Theorem generic_list_control\n  Then xs = xs.\nProof\n  We use induction on xs using List.rec\n  Case []\n    Then (List.nil : List Nat) = List.nil := Eq.refl List.nil\n  Case x :: ys\n    Then List.cons x ys = List.cons x ys := congrArg (List.cons x) ihys\n"

private def unrelatedHypothesisSource : String :=
  structuralSource.replace "  We use induction on n"
    "  We have (0 : ℕ) = 0, and call this ih\n    := Eq.refl 0\n  We use induction on n"
    |>.replace "Then 0 = 0 := Eq.refl 0" "By the induction hypothesis, 0 = 0 := ih"

private def nestedHypothesisSource : String :=
  "Theorem generic_nested_hypothesis_control\n  Then ∀ n m : ℕ, n = n.\nProof\n  Let n ∈ ℕ\n  Let m ∈ ℕ\n  We use induction on n\n  Case 0\n    Then 0 = 0 := Eq.refl 0\n  Case n + 1\n    We use induction on m using Nat.twoStepInduction\n    Case 0\n      By the induction hypothesis, n + 1 = n + 1 := congrArg Nat.succ ih\n    Case 1\n      Then n + 1 = n + 1 := congrArg Nat.succ ih\n    Case k + 2\n      Then n + 1 = n + 1 := ihk\n"

private def copiedOwnerSource : String :=
  "Theorem generic_copied_owner_control\n  Then n = n.\nProof\n  We have n = n, and call this ih\n    := Eq.refl n\n  We use induction on n\n  Case 0\n    Then 0 = 0 := Eq.refl 0\n  Case n + 1\n    We have n + 1 = n + 1, and call this usedActual\n      := congrArg Nat.succ (‹(fun t : Nat ↦ ∀ h : t = t, t = t) n› (Eq.refl n))\n    By the induction hypothesis and usedActual, n + 1 = n + 1 := Eq.trans usedActual ih\n"

private def refuses (fragment : String) (action : TermElabM Unit) : TermElabM Unit := do
  let failure ← try withoutModifyingState action; pure none
    catch error => pure (some (← error.toMessageData.toString))
  let some failure := failure | throwError "generic induction control accepted mutation: {fragment}"
  unless (failure.splitOn fragment).length > 1 do
    throwError "generic induction control expected {fragment}, got {failure}"

private def certify (interface : Interface) (parsed : Parser.ParsedProof) (goal : Expr) :
    TermElabM (Array CheckedJudgment) := do
  let initial ← getLCtx
  Parser.checkInductionPermissions interface parsed.inductions {}
  let context := Parser.readingContext interface initial
  let context ← (produceContext context (fun c => checkProof c parsed.proof goal)).run' {}
  let (produced, _) ← (checkProof context parsed.proof goal).run {}
  let locals := Parser.telescopeValues initial
  let acceptedType := initial.mkForall locals goal false
  let acceptedValue := initial.mkLambda locals produced.term false
  let (_, measurements) ← (do
    typed interface.ambient interface.signature {} acceptedValue acceptedType
    let _ ← checkControlArtifact { context with recordDerivation := true }
      parsed.proof goal acceptedType acceptedValue
    : CheckM Unit).run {}
  return measurements.judgments

private def verify (interface : Interface) (source : String) (goal : Expr) :
    TermElabM Parser.ParsedProof := do
  let initial ← getLCtx
  let parsed ← Parser.parseProof source (some (interface, goal))
  let judgments ← certify interface parsed goal
  Parser.validateControlSurface interface initial parsed judgments
  return parsed

private def observeUnsafePatternBaseline (interface : Interface) (goal : Expr) :
    TermElabM Unit := do
  let source := structuralSource "k" "(by exact (0 : Nat))"
  let command ← match Lean.Parser.runParserCategory (← getEnv) `command source with
    | .ok command => pure command
    | .error error => throwError "unsafe-pattern baseline source failed to parse: {error}"
  let _ :: zeroCase :: _ := Arta.Blocks.itemsOf command[6][0]
    | throwError "unsafe-pattern baseline has no original zero Case"
  let descriptor ← Parser.frozenInductionDescriptor interface ``Nat.twoStepInduction
  let context := Parser.readingContext interface (← getLCtx)
  let branch ← Parser.inductionCaseContext context descriptor.declaration #[`n] #[] #[] 0 #[] goal
  let some value := branch.values.back?
    | throwError "unsafe-pattern baseline zero minor has no target"
  let alternative : Arta.Cases.Alt := {
    name := descriptor.caseLabels[0]!, value, values := branch.values,
    binders := branch.binders, hypothesisFor := branch.hypothesisFor,
    isHypothesis := (Array.range branch.binders.size).map branch.hypothesisIndices.contains,
    isExplicit := branch.explicitFields }
  let pattern := (Arta.casePatterns zeroCase)[0]!
  let matched ← Parser.withReadingTelescope branch.telescope <|
    Arta.Cases.patternNames? pattern alternative
  unless matched.isSome do
    throwError "unsafe-pattern baseline did not reproduce the unrestricted host fallback"
  logInfo "GENERIC_INDUCTION_BASELINE: unrestricted original Case reader accepts tactic-computed zero; guarded source reader must refuse"

private def renameStep (proof : Proof) : TermElabM Proof := do
  let .cases targets principle parameters side arms := proof
    | throwError "generic rename control: expected root Cases"
  let arms ← arms.mapM fun (caseName, names, body) => do
    if caseName != `more then return (caseName, names, body)
    let .show reason (.bareEnding ref (.text formula)) (.term term) := body
      | throwError "generic rename control: expected terminal claim"
    let names := names.map fun name =>
      if name == `k then `renamed else if name == `ihk then `ihrenamed else name
    return (caseName, names, Proof.show reason (.bareEnding ref (.text (formula.replace "k" "renamed")))
      (.term (term.replace "k" "renamed")))
  return .cases targets principle parameters side arms

elab "#generic_induction_controls" : command => liftTermElabM do
  let ambient ← getEnv
  let roots := NameSet.ofList (coreResults.toList ++ [``Nat, ``List, ``Eq.refl, ``congrArg,
    ``HAdd.hAdd, ``instHAdd, ``instAddNat, ``OfNat.ofNat, ``instOfNatNat,
    ``Nat.mod, ``Nat.lt, ``LT.lt, ``instLTNat, ``Nat.recAux, ``Nat.twoStepInduction, ``Nat.gcd.induction,
    ``Nat.casesOn, ``Nat.recCompiled, `Nat.add.match_1, ``Eq.subst, ``Function.swap, ``forall_imp, ``WellFounded.Nat.fix])
  let signature ← match closure ambient roots with
    | .ok signature => pure signature
    | .error error => throwError "{error}"
  -- This fixture's library explicitly grants its two functional induction
  -- rules. A theorem's presence in its signature alone grants neither one.
  let functionalRules ← #[``Nat.twoStepInduction, ``Nat.gcd.induction].mapM fun name => do
    return (← Parser.importedInductionDescriptor name).declaration
  let interface ← Parser.freezeInductionInterface {
    ambient, signature, base := signature, results := signature, rawKinds := pilotRawKinds.insert (← `(0 :: [])).raw.getKind
    eliminators := Parser.inductionEliminators ++ functionalRules }
  for name in #[``Nat.recCompiled, `Nat.add.match_1, ``Eq.subst, ``Function.swap, ``forall_imp, ``WellFounded.Nat.fix] do
    unless signature.contains name do throwError "control omitted {name} from the signature"
    if interface.eliminatorRules.any (·.name == name) then throwError "unruled induction principle {name}"
  for name in #[``Nat.rec, ``Nat.casesOn, ``List.rec] do
    unless interface.eliminatorRules.any (·.name == name) do throwError "missing ruled induction principle {name}"
  withLocalDeclD `xs (mkApp (mkConst ``List [.zero]) (mkConst ``Nat)) fun xs => do
    let goal ← mkEq xs xs
    let infixSource := listSource.replace "List.cons x ys" "(x :: ys)"
    discard <| verify interface infixSource goal
    logInfo "GENERIC_INDUCTION_ACCEPTED: infix List constructor in the stated formula"
    let zeroEq ← mkEq (mkNatLit 0) (mkNatLit 0)
    withLocalDeclD `ihys zeroEq fun _ => do
      refuses "induction hypothesis `ihys`" do discard <| verify interface listSource goal
    withLocalDeclD `hz zeroEq fun _ => do discard <| verify interface listSource goal
    logInfo "GENERIC_INDUCTION/a generated hypothesis respects the author's standing fact"
    let parsed ← verify interface listSource goal
    let .cases #[`xs] ``List.rec #[.text "Nat"] none arms := parsed.proof.tree
      | throwError "polymorphic source control lost its inferred raw parameter"
    unless arms.map (·.1) == #[`nil, `cons] && arms[1]!.2.1 == #[`x, `ys, `ihys] do
      throwError "polymorphic source control changed its original Case fields"
    logInfo "GENERIC_INDUCTION_ACCEPTED: List.rec actual command bytes; inferred Nat round-trips through raw reader; source Cases; core, closed kernel, independent surface"
    let _ ← verify interface (listSource.replace "using List.rec" "") goal
    let _ ← verify interface (listSource.replace "ys" "xs") goal
    logInfo "GENERIC_INDUCTION_ACCEPTED: polymorphic default principle and original target name reused in a Case"
    refuses "no induction hypothesis used after normalization" do
      let _ ← verify interface (listSource.replace "congrArg (List.cons x) ihys"
        "Eq.refl (List.cons x ys)") goal
    refuses "one unambiguous original Case" do
      let _ ← verify interface (listSource.replace "Case []" "Case 0") goal
    logInfo "GENERIC_INDUCTION_REFUSED: polymorphic unused IH and changed nil Case"
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    let goal ← mkEq n n
    let parsed ← verify interface structuralSource goal
    logInfo "GENERIC_INDUCTION_ACCEPTED: Nat.twoStepInduction actual command bytes; source cases and hypotheses; core, closed kernel, independent surface"
    let defaultParsed ← verify interface defaultSource goal
    let expected ← Parser.withReadingTelescope (← getLCtx) (Parser.defaultInductionPrinciple #[n])
    let some actual := defaultParsed.inductions[0]? | throwError "default induction metadata missing"
    unless actual.eliminator == expected do throwError "generic control chose a different frozen default"
    logInfo "GENERIC_INDUCTION_ACCEPTED: frozen imported default principle"
    let _ ← verify interface (structuralSource "n") goal
    logInfo "GENERIC_INDUCTION_ACCEPTED: source field shadows original induction target"
    let mutant := { parsed with proof := ← renameStep parsed.proof }
    let mutantJudgments ← certify interface mutant goal
    refuses "case identities or field names differ" <|
      Parser.validateControlSurface interface (← getLCtx) mutant mutantJudgments
    logInfo "GENERIC_INDUCTION_REFUSED: consistent field/proof rename accepted by core and kernel but absent from original Case"
    refuses "no induction hypothesis used after normalization" do
      let _ ← verify interface (structuralSource.replace "congrArg (fun r : Nat ↦ r + 2) ihk"
        "Eq.refl (k + 2)") goal
    observeUnsafePatternBaseline interface goal
    refuses "structural pattern syntax is not imported" do
      let _ ← verify interface (structuralSource "k" "(by exact (0 : Nat))") goal
    refuses "one unambiguous original Case" do
      let _ ← verify interface (structuralSource "k" "fakeZero") goal
    refuses "structural pattern syntax is not imported" do
      let _ ← verify interface (structuralSource "k" ".fakeZero") goal
    refuses "one unambiguous original Case" do
      let _ ← verify interface (structuralSource.replace "Case k + 2" "Case k + 3") goal
    logInfo "GENERIC_INDUCTION_REFUSED: unused IH; tactic-computed Case; bare alias; dot shorthand; changed constructor pattern"
    withLocalDeclD `ih (← mkEq (mkNatLit 0) (mkNatLit 0)) fun _ =>
      refuses "no unique hypothesis owned by the innermost induction arm" do
        let source := structuralSource.replace "Then 0 = 0 := Eq.refl 0"
          "By the induction hypothesis, 0 = 0 := ih"
        let _ ← verify interface source goal
    refuses "reserved name: `ih`" do
      let _ ← verify interface unrelatedHypothesisSource goal
    logInfo "GENERIC_INDUCTION_REFUSED: an unrelated earlier fact named ih is not the induction hypothesis"
    withLocalDeclD `ih goal fun _ =>
      refuses "earlier binder `ih` is still in scope" do
        let source := copiedOwnerSource.replace "  We have n = n, and call this ih\n    := Eq.refl n\n" ""
        let _ ← verify interface source goal
    logInfo "GENERIC_INDUCTION_REFUSED: a copied dependent fact cannot shadow the owned induction hypothesis"
  let nestedGoal ← elabType (← `(∀ n m : Nat, n = n))
  synthesizeSyntheticMVarsNoPostponing
  refuses "no unique hypothesis owned by the innermost induction arm" do
    let _ ← verify interface nestedHypothesisSource (← instantiateMVars nestedGoal)
  let nestedGoal ← instantiateMVars nestedGoal
  let bare := nestedHypothesisSource.replace "By the induction hypothesis, " "Then "
  refuses "cannot resolve citation `ih`" do
    discard <| verify interface (nestedHypothesisSource.replace "By the induction hypothesis, " "By ih, ") nestedGoal
  refuses "unresolved identifier ih" do discard <| verify interface bare nestedGoal
  -- Quotation compares the actual formula. The generated hypothesis is the motive applied to n.
  let formula := "‹(fun t : Nat ↦ t = t) n›"
  let quoted := bare.replace "congrArg Nat.succ ih" s!"congrArg Nat.succ {formula}"
  discard <| verify interface quoted nestedGoal
  let quotedReason := nestedHypothesisSource.replace "By the induction hypothesis, " s!"By {formula}, "
    |>.replace "congrArg Nat.succ ih" s!"congrArg Nat.succ {formula}"
  discard <| verify interface quotedReason nestedGoal
  let named := nestedHypothesisSource.replace "    We use induction on m"
      "    We have n = n, and call this hk\n      := ih\n    We use induction on m"
    |>.replace "By the induction hypothesis, " "By hk, "
    |>.replace "congrArg Nat.succ ih" "congrArg Nat.succ hk"
  discard <| verify interface named nestedGoal
  let indexed := (structuralSource "k").replace "  Then n = n.\nProof\n"
      "  Then ∀ n m : ℕ, n = n.\nProof\n  Let n ∈ ℕ\n  Let m ∈ ℕ\n"
    |>.replace "    Then k + 2 = k + 2 := congrArg (fun r : Nat ↦ r + 2) ihk"
      "    We use induction on m\n    Case 0\n      By ihk, k + 2 = k + 2 := congrArg (fun r : Nat ↦ r + 2) ihk\n    Case j + 1\n      Then k + 2 = k + 2 := ih"
  discard <| verify interface indexed nestedGoal
  logInfo "INDUCTION_SCOPE: inner base refuses outer ih in prose and Lean; named, quoted and field-specific outer hypotheses pass"
  logInfo "GENERIC_INDUCTION_REFUSED: an outer induction hypothesis does not belong to an inner base arm"
  let predicateType := Expr.forallE `m (mkConst ``Nat)
    (.forallE `n (mkConst ``Nat) (.sort .zero) .default) .default
  withLocalDeclD `P predicateType fun predicate => do
    let baseType ← elabType (← `(∀ j : Nat, $(← exprToSyntax predicate) 0 j))
    synthesizeSyntheticMVarsNoPostponing
    withLocalDeclD `base (← instantiateMVars baseType) fun _ => do
      let stepType ← elabType (← `(∀ i j : Nat, 0 < i →
        $(← exprToSyntax predicate) (Nat.mod j i) i → $(← exprToSyntax predicate) i j))
      synthesizeSyntheticMVarsNoPostponing
      withLocalDeclD `step (← instantiateMVars stepType) fun _ => do
        withLocalDeclD `m (mkConst ``Nat) fun m => do
          withLocalDeclD `n (mkConst ``Nat) fun n => do
            let goal := mkAppN predicate #[m, n]
            let parsed ← verify interface multipleSource goal
            let some metadata := parsed.inductions[0]? | throwError "multiple induction metadata missing"
            unless metadata.targets == #[`m, `n] && metadata.eliminator == ``Nat.gcd.induction do
              throwError "multiple induction lost actual source target order or principle"
            logInfo "GENERIC_INDUCTION_ACCEPTED: Nat.gcd.induction actual command bytes; two data targets; H0/H1 source names; joint IH; core, closed kernel, independent surface"
            let _ ← verify interface (multipleSource.replace "Then P i j"
              "By the induction hypothesis, P i j") goal
            logInfo "GENERIC_INDUCTION_ACCEPTED: the induction hypothesis names the unique hypothesis owned by the current arm"
            let _ ← verify interface (multipleSource.replace "Case H0 j" "Case 0, j") goal
            logInfo "GENERIC_INDUCTION_ACCEPTED: actual original two-value Case vector"
            refuses "written values do not match" do
              let _ ← verify interface (multipleSource.replace "on m and n" "on m") goal
            refuses "target is not a data variable" do
              let _ ← verify interface (multipleSource.replace "on m and n" "on base and n") goal
            refuses "pilot contextual reader: structural induction targets must be variables" do
              let _ ← verify interface (multipleSource.replace "on m and n" "on m + 1 and n") goal
            refuses "one unambiguous original Case" do
              let _ ← verify interface (multipleSource.replace "Case H0 j" "Case 1, j") goal
            logInfo "GENERIC_INDUCTION_REFUSED: omitted target; proof target; fixed expression target; changed value vector"
  refuses "the induction hypothesis requires actual induction branch context" do
    let _ ← Parser.parseProof (defaultSource.replace "Then k + 1 = k + 1"
      "By the induction hypothesis, k + 1 = k + 1")
  logInfo "GENERIC_INDUCTION_REFUSED: syntax-only parsing cannot manufacture induction-hypothesis ownership"
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    let goal ← mkEq n n
    let environment ← getEnv
    try
      -- This is the pinned induction_eliminator attribute's implementation.
      -- Change only its registration, keeping the imported theorem unchanged.
      addCustomEliminator ``Nat.twoStepInduction .local true
      unless (← getCustomEliminator? #[n] true) == some ``Nat.twoStepInduction do
        throwError "late-default control failed to change the host registration"
      refuses "default principle was not declared for these types by the frozen imports" do
        let _ ← verify interface defaultSource goal
    finally
      setEnv environment
    logInfo "GENERIC_INDUCTION_REFUSED: late default registration of an existing imported principle"

#generic_induction_controls

/-- A registered global bearing the name an explicit induction equation receives. -/
theorem hm : (0 : Nat) = 0 := rfl

/-- Use the ordinary theorem reader and verification path for both spellings of an
induction bridge. A quoted equation remains available even when it has no source name. -/
elab "#induction_equation " spelling:str : command => liftTermElabM do
  let ambient ← getEnv
  let roots := NameSet.ofList (coreResults.toList ++ [``hm, ``Nat.strongRecOn, ``Nat, ``OfNat.ofNat,
    ``instOfNatNat, ``HAdd.hAdd, ``instHAdd, ``instAddNat, ``Eq.refl, ``Eq.mp, ``congrArg,
    ``Not, ``False, ``absurd, ``And, ``And.left, ``And.intro])
  let signature ← ofExcept (closure ambient roots)
  let interface : Interface := {
    ambient, signature, base := signature, results := signature, rawKinds := pilotRawKinds, eliminators := Parser.inductionEliminators }
  withLocalDeclD `P (.forallE `n (mkConst ``Nat) (.sort .zero) .default) fun predicate => do
    let stepType ← elabType (← `(∀ n : Nat, (∀ k : Nat, k < n → $(← exprToSyntax predicate) k) →
      $(← exprToSyntax predicate) n))
    synthesizeSyntheticMVarsNoPostponing
    withLocalDeclD `strongStep (← instantiateMVars stepType) fun _ => do
      withLocalDeclD `x (mkConst ``Nat) fun _ => do
        let written := spelling.getString
        let explicitName := written == "hm" || written.startsWith "By hm" || written.startsWith "using hm"
        let clause := if explicitName then "m = x + 0" else "x + 0"
        let binder := if explicitName then "m" else "n"
        let hidden := Parser.inductionEquationName (← getLCtx) none
        let lead := if written == "By hm" then "By hm," else if written == "By hidden" then s!"By «{hidden}»," else "Then"
        let using_ := if written == "using hm" then " using hm" else ""
        let proofName := if written == "By hidden" then "‹n = x + 0›" else if explicitName then "hm" else written
        let text := s!"Theorem induction_value\n  Then P (x + 0).\nProof\n  We use strong induction on {clause}\n  {lead} P (x + 0){using_} := Eq.mp (congrArg P {proofName}) (strongStep {binder} (fun k hk ↦ ih k hk k (Eq.refl k)))\n"
        let goal ← (Parser.readingContext interface (← getLCtx)).readWritten (.text "P (x + 0)")
          (some (.sort .zero)) |>.run' {}
        if written == "contradicts hm" then
          withLocalDeclD `inconsistent (Lean.mkConst ``False) fun _ => do
            let against := "Theorem induction_value\n  Then P (x + 0).\nProof\n  We use strong induction on m = x + 0\n  We have ¬(m = x + 0), which contradicts hm := fun _ ↦ And.left (And.intro inconsistent (strongStep m (fun k hk ↦ ih k hk k (Eq.refl k))))\n"
            discard <| verify interface against goal
          logInfo "INDUCTION_NAME/accepted which contradicts hm"
        else if written == "By hidden" then
          refuses hidden.getRoot.toString do discard <| verify interface text goal
          logInfo "INDUCTION_NAME/refused printed internal equation in a citation"
        else if written == "hn" then
          refuses "hn" do discard <| verify interface text goal
          logInfo "INDUCTION_NAME/refused unnamed equation by name"
        else
          discard <| verify interface text goal
          logInfo m!"INDUCTION_NAME/accepted {written}"

#induction_equation "hm"
#induction_equation "‹n = x + 0›"
#induction_equation "hn"
#induction_equation "By hidden"
#induction_equation "By hm"
#induction_equation "using hm"
#induction_equation "contradicts hm"

elab "#induction_wildcard" : command => liftTermElabM do
  let ambient ← getEnv
  let signature ← ofExcept (closure ambient (NameSet.ofList (coreResults.toList ++
    [``Nat, ``List, ``Eq.refl, ``congrArg, ``OfNat.ofNat, ``instOfNatNat])))
  let interface ← Parser.freezeInductionInterface {
    ambient, signature, base := signature, results := signature, rawKinds := pilotRawKinds.insert (← `(0 :: [])).raw.getKind }
  withLocalDeclD `xs (mkApp (mkConst ``List [.zero]) (mkConst ``Nat)) fun xs => do
    let natural := "Case cons _ ys"
    let source := listSource.replace "Case x :: ys" natural
    let constantMotive := source.replace "xs = xs" "(0 : Nat) = 0"
      |>.replace "(List.nil : List Nat) = List.nil := Eq.refl List.nil" "(0 : Nat) = 0 := Eq.refl 0"
      |>.replace "List.cons x ys = List.cons x ys := congrArg (List.cons x) ihys" "(0 : Nat) = 0 := ihys"
    discard <| verify interface constantMotive (← mkEq (mkNatLit 0) (mkNatLit 0))
    let field := "artaInductionField1_0"
    let guessed := source.replace "List.cons x" s!"List.cons {field}"
    refuses field do discard <| verify interface guessed (← mkEq xs xs)
    logInfo "INDUCTION_NAME/wildcard field concealed and unused wildcard accepted"

#induction_wildcard

elab "#induction_value_fallback" : command => liftTermElabM do
  let ctx ← [`n, `m, `k, `n', `m', `k'].foldlM (init := ({} : Telescope)) fun ctx n =>
    return ctx.mkLocalDecl (← mkFreshFVarId) n (mkConst ``Nat)
  let fallback := Parser.inductionValueName ctx (Parser.telescopeNames ctx) none
  let .num .. := fallback | throwError "induction fallback is an author-writable name: {fallback}"
  unless Parser.inductionValueName {} {} none == `n && Parser.inductionValueName ctx (Parser.telescopeNames ctx) (some `v) == `v do
    throwError "the default or explicit induction value lost its source name"
  logInfo "INDUCTION_NAME/internal fallback concealed and author value names preserved"

#induction_value_fallback
end ArtaCore.Input

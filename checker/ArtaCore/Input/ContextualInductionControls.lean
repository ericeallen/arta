import ArtaCore.ControlFuzzer
import ArtaCore.Input.Parser
import ArtaCore.Input.InductionSurface
import ArtaCore.Input.Interfaces

/-! Actual theorem-command bytes exercise contextual induction. Positives pass
independent core, closed kernel and parsed-surface checks; mutations must fail. -/
namespace ArtaCore.Input
open Lean Meta Elab Term Command
open Arta.Almanac.Functions

private def refuses (fragment : String) (action : TermElabM Unit) : TermElabM Unit := do
  let failure ← try withoutModifyingState action; pure none catch error => pure (some (← error.toMessageData.toString))
  let some failure := failure | throwError "contextual induction control accepted mutation: {fragment}"
  unless (failure.splitOn fragment).length > 1 do throwError "expected {fragment}, got {failure}"

private def certify (interface : Interface) (parsed : Parser.ParsedProof) (goalText : String) :
    TermElabM (Array CheckedJudgment) := do
  let initial ← getLCtx
  Parser.checkInductionPermissions interface parsed.inductions {}
  let context := Parser.readingContext interface initial
  let goal ← context.readWritten (.text goalText) (some (.sort .zero)) |>.run' {}
  let context ← (produceContext context (fun c => checkProof c parsed.proof goal)).run' {}
  let (produced, _) ← (checkProof context parsed.proof goal).run {}
  let locals := Parser.telescopeValues initial
  let acceptedType := initial.mkForall locals goal false
  let acceptedValue := initial.mkLambda locals produced.term false
  let (_, measurements) ← (do
    typed interface.ambient interface.signature {} acceptedValue acceptedType
    let _ ← checkControlArtifact { context with recordDerivation := true } parsed.proof goal acceptedType acceptedValue
    : CheckM Unit).run {}
  return measurements.judgments

private def verify (interface : Interface) (source goalText : String) :
    TermElabM (Parser.ParsedProof × Array CheckedJudgment) := do
  let initial ← getLCtx
  let context := Parser.readingContext interface initial
  let goal ← context.readWritten (.text goalText) (some (.sort .zero)) |>.run' {}
  let parsed ← Parser.parseProof source (some (interface, goal))
  let judgments ← certify interface parsed goalText
  Parser.validateControlSurface interface initial parsed judgments
  return (parsed, judgments)

-- A late spelling for an already imported predicate grants no noun permission.
attribute [phrase "f is newly injective"] Function.Injective

private def expressionSource : String :=
  "Theorem expression_induction_control\n  Then P (n + 0).\nProof\n  We use strong induction on m = n + 0\n  Then P (n + 0) := Eq.mp (congrArg P hm) (strongStep m (fun k hk ↦ ih k hk k (Eq.refl k)))\n"

private def sizeSource : String :=
  expressionSource.replace "strong induction on m = n + 0" "induction on the size m of n"
    |>.replace "P (n + 0)" "P (sizeOf n)"

private def sizePermissionSource : String :=
  expressionSource.replace "strong induction on m = n + 0" "induction on the size m of n"
    |>.replace "P (n + 0)" "P n"

private def typedSource : String :=
  "Theorem typed_induction_control\n  Then ∀ j m : ℕ, j = j.\nProof\n  Let j ∈ ℕ\n  Let m ∈ ℕ\n  We use induction on j, for every m : ℕ\n  Case 0\n    Then 0 = 0 := Eq.refl 0\n  Case j + 1\n    Then j + 1 = j + 1 := congrArg Nat.succ (ih m)\n"

private def conditionalSource (binding arguments : String) : String :=
  s!"Theorem conditional_induction_control\n  Then ∀ j : ℕ, j = j.\nProof\n  Let j ∈ ℕ\n  We use induction on j, for every {binding}\n  Case 0\n    Then 0 = 0 := Eq.refl 0\n  Case j + 1\n    Then j + 1 = j + 1 := congrArg Nat.succ (ih {arguments})\n"

private def extraGeneralized (proof : Proof) : TermElabM Proof := do
  let .let n domain (.let m second (.casesFor targets generalized eliminator parameters side arms)) := proof
    | throwError "extra-generalization control: unexpected positive proof shape"
  let arms ← arms.mapM fun (name, fields, body) => do
    match body with
    | .show reason formula (.term justification) =>
      return (name, fields, Proof.show reason formula (.term (justification.replace "(ih m)" "(ih unused m)")))
    | _ => throwError "extra-generalization control: unexpected positive arm shape"
  return .let n domain (.let m second (.casesFor targets (#[`unused] ++ generalized) eliminator parameters side arms))

private partial def renamedHypothesis : Proof → Proof
  | .let name type body => .let name type (renamedHypothesis body)
  | .suppose name type body => .suppose name type (renamedHypothesis body)
  | .suffices reason formula justification body => .suffices reason formula justification (renamedHypothesis body)
  | .cases targets principle parameters side arms => .cases targets principle parameters side (arms.map renameArm)
  | .casesFor targets generalized principle parameters side arms =>
    .casesFor targets generalized principle parameters side (arms.map renameArm)
  | .show reason formula (.term justification) =>
    .show reason formula (.term (justification.replace "ih" "renamedIH"))
  | proof => proof
where
  renameArm (arm : Name × Array Name × Proof) : Name × Array Name × Proof :=
    (arm.1, arm.2.1.map (fun name => if name == `ih then `renamedIH else name), renamedHypothesis arm.2.2)

elab "#contextual_induction_controls" : command => liftTermElabM do
  let ambient ← getEnv
  let roots := NameSet.ofList (coreResults.toList ++ [``Nat.strongRecOn, ``Nat.recAux,
    ``Nat, ``OfNat.ofNat, ``instOfNatNat, ``HAdd.hAdd, ``instHAdd, ``instAddNat,
    ``Eq.refl, ``Eq.mp, ``congrArg, ``sizeOf_nat, ``And.left, ``And.right, ``Function.Injective, ``Int, ``True,
    ``GT.gt, ``GE.ge, ``Membership.mem, ``HasSubset.Subset, ``HasSSubset.SSubset])
  let signature ← match closure ambient roots with
    | .ok signature => pure signature
    | .error error => throwError "{error}"
  let interface : Interface := {
    ambient, signature, base := signature, results := signature, rawKinds := pilotRawKinds
    eliminators := Parser.inductionEliminators }
  withLocalDeclD `P (.forallE `n (mkConst ``Nat) (.sort .zero) .default) fun predicate => do
    let stepType ← elabType (← `(∀ n : Nat, (∀ k : Nat, k < n → $(← exprToSyntax predicate) k) →
      $(← exprToSyntax predicate) n))
    synthesizeSyntheticMVarsNoPostponing
    withLocalDeclD `strongStep (← instantiateMVars stepType) fun _ => do
      withLocalDeclD `n (mkConst ``Nat) fun _ => do
        let sizeFreeRoots := roots.erase ``sizeOf_nat
        let sizeFreeSignature ← match closure ambient sizeFreeRoots with
          | .ok value => pure value | .error error => throwError "{error}"
        unless !sizeFreeSignature.contains ``sizeOf do
          throwError "size permission control is confounded: method already in original signature"
        for declaration in ← getLCtx do
          if (constants declaration.type).contains ``sizeOf then
            throwError "size permission control is confounded: method already in original context"
        let sizeFreeInterface := { interface with
          signature := sizeFreeSignature, base := sizeFreeSignature, results := sizeFreeSignature }
        refuses s!"computation outside the frozen interface: {``sizeOf}" do
          discard <| verify sizeFreeInterface sizePermissionSource "P n"
        let (sizeParsed, sizeJudgments) ← verify interface sizePermissionSource "P n"
        logInfo "CONTEXTUAL_INDUCTION: size induction requires the frozen method and dictionary"
        let recursiveSource := sizePermissionSource.replace "the size m of n" "the size m of (sizeOf n)"
        refuses "identifier outside current signature" do
          discard <| verify sizeFreeInterface recursiveSource "P n"
        let some sizeMetadata := sizeParsed.inductions[0]? | throwError "size control lost source metadata"
        refuses "lacks its fixed method permission" <|
          Parser.validateControlSurface interface (← getLCtx)
            { sizeParsed with inductions := #[{ sizeMetadata with computationRoots := {} }] } sizeJudgments
        let extraRoot := { sizeParsed with inductions := #[{ sizeMetadata with
          computationRoots := sizeMetadata.computationRoots.insert ``instOfNatNat }] }
        let extraRootJudgments ← certify interface extraRoot "P n"
        refuses "computation permissions differ" <|
          Parser.validateControlSurface interface (← getLCtx) extraRoot extraRootJudgments
        logInfo "CONTEXTUAL_INDUCTION_REFUSED: missing size permission and core/kernel-accepted unrelated instance root"
        let selected := sizeMetadata.computationRoots.toList.filter (· != ``sizeOf)
        let some selected := selected.head? | throwError "size control did not select a global instance"
        let erased := instanceExtension.modifyState ambient (·.eraseCore selected)
        refuses "instance selection differs" <| withEnv erased do
          let _ ← verify { interface with ambient := erased } sizePermissionSource "P n"
        withoutModifyingState do
          addInstance selected .global 2000
          let changed ← getEnv
          refuses "late registration" <| withEnv changed do
            let _ ← verify { interface with ambient := changed } sizePermissionSource "P n"
        logInfo "CONTEXTUAL_INDUCTION_REFUSED: erasing or re-registering a frozen selected instance"
        let localType ← elabType (← `(∀ α : Type, SizeOf α))
        synthesizeSyntheticMVarsNoPostponing
        let localType ← instantiateMVars localType
        let localSignature ← match closure ambient ((constants localType).insert ``sizeOf) with
          | .ok value => pure (sizeFreeSignature ++ value)
          | .error error => throwError "{error}"
        let localInterface := { sizeFreeInterface with
          signature := localSignature, base := localSignature, results := localSignature }
        withLocalDeclD `localSizes localType fun dictionary => do
          let context := Parser.readingContext localInterface (← getLCtx)
          let termSyntax ← match Lean.Parser.runParserCategory ambient `term "n" with
            | .ok termSyntax => pure termSyntax | .error error => throwError "{error}"
          let computed ← Parser.readSizeComputation context "n" termSyntax
          let actual := computed.value.getAppArgs[1]!
          unless actual.getAppFn == dictionary && !actual.getAppArgs.isEmpty do
            throwError "local polymorphic size dictionary was not applied"
          logInfo "CONTEXTUAL_INDUCTION_ACCEPTED: applied original local polymorphic instance; frozen kernel typing"

        let (expression, _) ← verify interface expressionSource "P (n + 0)"
        let ordinary ← match closure ambient (({} : Signature).insert ``Nat.strongRecOn) with
          | .ok value => pure value | .error error => throwError "{error}"
        unless !ordinary.contains ``Nat.zero_le do
          throwError "proof-dependency control is confounded: excluded theorem already in ordinary closure"
        let restricted := { interface with signature := ordinary, base := ordinary, results := ordinary }
        refuses "principle proof depends on excluded declaration Nat.zero_le" do
          Parser.checkInductionPermissions restricted expression.inductions
            (({} : Signature).insert ``Nat.zero_le)
        logInfo "CONTEXTUAL_INDUCTION_REFUSED: imported strong principle depends on excluded Nat.zero_le only through theorem proofs"
        let renamed := { expression with proof := renamedHypothesis expression.proof }
        let renamedJudgments ← certify interface renamed "P (n + 0)"
        refuses "case identities or field names differ" <|
          Parser.validateControlSurface interface (← getLCtx) renamed renamedJudgments
        refuses "type mismatch" do
          let _ ← verify interface (expressionSource.replace "on m = n + 0" "on m = n + 1") "P (n + 0)"
        logInfo "CONTEXTUAL_INDUCTION_ACCEPTED: original expression-induction command; core, kernel and surface"
        withLocalDeclD `unused (mkConst ``Nat) fun _ => do
          let (parsed, judgments) ← verify interface typedSource "∀ n m : Nat, n = n"
          let initial ← getLCtx
          let renamed := { parsed with proof := renamedHypothesis parsed.proof }
          let renamedJudgments ← certify interface renamed "∀ n m : Nat, n = n"
          refuses "case identities or field names differ" <|
            Parser.validateControlSurface interface initial renamed renamedJudgments
          let withoutInduction := { parsed with
            proof := .show {} (.text "∀ n m : Nat, n = n") (.term "fun n _ => Eq.refl n")
            inductions := #[] }
          let directJudgments ← certify interface withoutInduction "∀ n m : Nat, n = n"
          refuses "original induction sentences and translated nodes differ" <|
            Parser.validateControlSurface interface initial withoutInduction directJudgments
          let some item := parsed.inductions[0]? | throwError "typed positive lost its induction"
          refuses "annotation presence differ" <|
            Parser.validateControlSurface interface initial
              { parsed with inductions := #[{ item with annotation := none }] } judgments
          let some evidence := item.annotation | throwError "typed positive lost its annotation"
          refuses "different written generalization binding" <|
            Parser.validateControlSurface interface initial
              { parsed with inductions := #[{ item with annotation := some { evidence with binding := parsed.statement } }] } judgments
          let extra := { parsed with proof := ← extraGeneralized parsed.proof }
          let extraJudgments ← certify interface extra "∀ n m : Nat, n = n"
          refuses "generalized variables differ" <| Parser.validateControlSurface interface initial extra extraJudgments
          refuses "stated generalization type differs" do
            let _ ← verify interface (typedSource.replace "for every m : ℕ" "for every m : Int") "∀ n m : Nat, n = n"
          logInfo "CONTEXTUAL_INDUCTION_REFUSED: omitted annotation, replaced binding, extra generalized variable, changed type"
        let explicitNat := typedSource.replace "induction on j," "induction on j using Nat.rec,"
        let _ ← verify interface explicitNat "∀ n m : Nat, n = n"
        refuses "no frozen induction schema for Eq.refl" do
          let _ ← verify interface (explicitNat.replace "using Nat.rec," "using Eq.refl,")
            "∀ n m : Nat, n = n"
        logInfo "CONTEXTUAL_INDUCTION_ACCEPTED: stated generalized type and explicit imported Nat.rec; changed principle refused"
        let _ ← verify interface sizeSource "P (sizeOf n)"
        let _ ← verify interface (sizeSource.replace "  Then P (sizeOf n) :=" "  By hm, P (sizeOf n) :=")
          "P (sizeOf n)"
        refuses "reserved name" do
          let _ ← verify interface (sizeSource.replace "the size m of n" "the size this of n") "P (sizeOf n)"
        refuses "type mismatch" do
          let _ ← verify interface (sizeSource.replace "the size m of n" "the size m of (n + 1)") "P (sizeOf n)"
        refuses "unresolved identifier" do
          let _ ← verify interface (sizeSource.replace "the size m of n" "the size q of n") "P (sizeOf n)"
        logInfo "CONTEXTUAL_INDUCTION_ACCEPTED: original size-induction command; core, kernel and surface"
        withLocalDeclD `m (mkConst ``Nat) fun m => do
          for (written, value) in [("True", Lean.mkConst ``True), ("False", Lean.mkConst ``False)] do
            withLocalDeclD `given value fun _ => do
              refuses "may not be" do
                let _ ← verify interface (conditionalSource s!"m such that {written}" "m") "∀ n : Nat, n = n"
          refuses "the frozen library declares no evident inspection interface" do
            let _ ← verify interface (conditionalSource "m such that m = m" "m") "∀ n : Nat, n = n"
          logInfo "CONTEXTUAL_INDUCTION_REFUSED: even a reflexive condition needs a stated fact or conjunct; inspection-only evidence is outside the approved fragment"
          let known ← Parser.readingContext interface (← getLCtx) |>.readWritten (.text "0 < m") (some (.sort .zero)) |>.run' {}
          withLocalDeclD `hm known fun _ => do
            let _ ← verify interface (conditionalSource "m > 0" "m hm") "∀ n : Nat, n = n"
            logInfo "CONTEXTUAL_INDUCTION_ACCEPTED: bound GT spelling from a fact containing only LT"
            let _ ← verify interface (conditionalSource "m such that 0 < m" "m hm") "∀ n : Nat, n = n"
            refuses "no fact/conjunct witness" do
              let _ ← verify interface (conditionalSource "m > 1" "m hm") "∀ n : Nat, n = n"
            logInfo "CONTEXTUAL_INDUCTION_ACCEPTED: known bound and such-that annotation; changed condition refused"
          let conjunction ← mkAppM ``And #[known, mkConst ``True]
          withLocalDeclD `both conjunction fun _ => do
            let (parsed, judgments) ← verify interface (conditionalSource "m > 0" "m both") "∀ n : Nat, n = n"
            let some item := parsed.inductions[0]? | throwError "conjunct control lost its induction"
            let some evidence := item.annotation | throwError "conjunct control lost its annotation"
            let some witness := evidence.facts[0]? | throwError "conjunct control lost its witness"
            let changed := { parsed with inductions := #[{ item with annotation := some {
              evidence with facts := #[{ witness with projections := #[true] }] } }] }
            refuses "type mismatch" <|
              Parser.validateControlSurface interface (← getLCtx) changed judgments
            logInfo "CONTEXTUAL_INDUCTION_ACCEPTED: annotation witnessed by a conjunct of a known fact"
          let _ := m
        withLocalDeclD `f (.forallE `x (mkConst ``Nat) (mkConst ``Nat) .default) fun f => do
          let injective ← mkAppM ``Function.Injective #[f]
          withLocalDeclD `hf injective fun _ => do
            let _ ← verify interface (conditionalSource "f be injective" "f hf") "∀ n : Nat, n = n"
            refuses "frozen reading" do
              let _ ← verify interface (conditionalSource "f be newly injective" "f hf") "∀ n : Nat, n = n"
            logInfo "CONTEXTUAL_INDUCTION_ACCEPTED: imported noun annotation witnessed by a known fact; late alias refused"

#contextual_induction_controls
end ArtaCore.Input

import ArtaCore.Input.Reading
import ArtaCore.Input.Compare
import ArtaCore.Input.SurfaceCheck
import ArtaCore.RecordFuzzer
import ArtaReader.Budget

/-! Read the publication files, compare literal trees, and independently check
the parsed trees. Frozen interfaces and closer theories precede production.
Mutation controls reuse the original certificates; no producer repairs them. -/
namespace ArtaCore.Input
open Lean Meta Elab Term Command
open ArtaCore.Input.Parser

/-- Published listings have separate source maps and mutation controls. Both inputs
must pass the same heading, kernel, artifact and surface checks. -/
inductive ReleaseInput where
  | published
  | manuscript (target declaringModule : Name)

def ReleaseInput.isPublished : ReleaseInput → Bool
  | .published => true
  | .manuscript .. => false

def ReleaseInput.verifyTarget (input : ReleaseInput) (selected : Name) : TermElabM Unit := do
  let .manuscript target declaringModule := input | return
  let env ← getEnv
  let actual := (env.getModuleIdxFor? selected).bind fun i => env.header.moduleNames[i.toNat]?
  unless selected == target && actual == some declaringModule do
    throwError "outside this release's checked corpus: the reviewed interface for {target} names a different declaration"

/-- Keep original ranges only. Exceptions from the driver itself can refer to the
driver's run command or to a separately parsed term with its own offsets. -/
def manuscriptFailure (source stage : String) (error : Exception) : IO (List (String × Json)) := do
  if error.isInterrupt then
    throw <| IO.userError (← error.toMessageData.toString)
  let ref := error.getRef
  let span := Id.run do
    let .original leading first .. := ref.getHeadInfo | return Json.null
    let some last := ref.getTailPos? | return Json.null
    unless leading.str == source do return Json.null
    let map := FileMap.ofString source
    return json% {"line": $((map.toPosition first).line), "endLine": $((map.toPosition last).line)}
  let message := error.toMessageData
  let limit := Arta.ResourceLimit.ofMessage? message
  return [("failedStage", toJson stage), ("error", toJson (← message.toString)),
    ("unsupported", toJson (limit.isNone && message.hasTag (· == `arta.unsupported))), ("span", span),
    ("resourceLimit", toJson limit)]

private def progress (message : String) : TermElabM Unit := do
  let stream ← IO.getStderr
  stream.putStrLn message
  stream.flush
  let log ← IO.FS.Handle.mk ".cache/prototype/parser/progress.log" .append
  log.putStrLn message
  log.flush

private def selection (name : String) : Option (Name × Proof × Nat × Array Name) :=
  match name with
  | "zero_smul" => some (``Corpus.Axler.zero_smul, zeroSmul, 1, #[])
  | "scalar_neg_smul" => some (``Corpus.Axler.scalar_neg_smul, scalarNegSmul, 0, #[])
  | "linear_map_zero" => some (``Corpus.Axler.linear_map_zero, linearMapZero, 0, #[])
  | "ordered_degrees_independent" => some
      (``Corpus.Axler.ordered_degrees_independent, orderedDegreesIndependent, 0, #[`hDegree])
  | "pythagoras" => some (``Corpus.Axler.pythagoras, pythagoras, 0, #[`hOrth])
  | "bessel_6_26" => some (``Corpus.Axler.bessel, bessel, 0, #[`hOrthonormal])
  | _ => none

private def mutation (name source : String) : Except String (String × String) := do
  let (before, after, expected) ← match name with
    | "zero_smul" => pure ("Hence 0 = 0 • v,", "Hence 0 = 1 • v,", "Show states a different goal")
    | "scalar_neg_smul" => pure ("By 1.32,", "By 1.31,", "citation is outside current signature")
    | "linear_map_zero" => pure ("Hence T 0 = 0,", "Hence T 0 = z,", "Show states a different goal")
    | "ordered_degrees_independent" => pure ("By padFinite_value,", "By padFinite_zero,", "cited result")
    | "pythagoras" => pure ("‖v‖ ^ 2, as desired", "‖v‖ ^ 3, as desired", "Show states a different goal")
    | "bessel_6_26" => pure ("as desired using 6.24", "as desired using 6.12", "cited result")
    | _ => throw "unknown mutation control"
  let pieces := source.splitOn before
  let first :: rest := pieces | throw "mutation split failed"
  unless !rest.isEmpty do throw "mutation target absent"
  let changed := first ++ after ++ String.intercalate before rest
  unless changed != source do throw "mutation did not change source bytes"
  return (changed, expected)

private def negateHeading (source : String) : Except String String := do
  let [heading, body] := source.splitOn "\nProof\n" | throw "expected one Proof boundary"
  let changed := if (heading.splitOn "Then ").length == 2 then heading.replace "Then " "Then ¬ "
    else heading.replace "For all v ∈ V, " "For all v ∈ V, ¬ "
  unless changed != heading do throw "heading mutation target absent"
  return changed ++ "\nProof\n" ++ body

def writeManuscriptRecord (path : System.FilePath) (fields : List (String × Json)) : IO Unit := do
  let temporary := System.FilePath.mk (path.toString ++ ".tmp")
  IO.FS.writeFile temporary (Json.mkObj fields).pretty
  IO.FS.rename temporary path

structure RunReport where
  fields : List (String × Json)
  stage : String

private def addFields (report : IO.Ref RunReport) (fields : List (String × Json)) : TermElabM Unit :=
  report.modify fun current => { current with fields := current.fields ++ fields }

private def checkpoint (path : System.FilePath) (report : IO.Ref RunReport) (stage : String) : TermElabM Unit := do
  report.modify fun current => { current with stage }
  let current ← report.get
  writeManuscriptRecord path (("stage", toJson current.stage) :: current.fields)

/-- Check the produced declaration with the kernel stage on disk before entering the kernel. -/
def checkParsedKernel (path : System.FilePath) (report : IO.Ref RunReport)
    (check : TermElabM (Except Kernel.Exception Environment)) : TermElabM Unit := do
  checkpoint path report "kernel"
  match ← check with
  | .error error => Arta.throwKernelError error "kernel refused parsed artifact"
  | .ok _ => pure ()

mutual
/-- Certificate production is untrusted. It may ignore rhetorical assertions;
the independent pass below always checks the original parsed reasons. -/
private partial def productionTree : Proof → Proof
  | .have mark _ name formula j rest => .have mark {} name formula (productionJustification j) (productionTree rest)
  | .show reason (.authoredClaim .contradictionGoal) j => .show reason (.authoredClaim .contradictionGoal) j
  | .show _ formula j => .show {} formula (productionJustification j)
  | .suffices _ formula j rest => .suffices {} formula (productionJustification j) (productionTree rest)
  | .let name ty rest => .let name ty (productionTree rest)
  | .suppose name formula rest => .suppose name formula (productionTree rest)
  | .choose _ name ty label formula j rest => .choose {} name ty label formula (productionJustification j) (productionTree rest)
  | .take term rest => .take term (productionTree rest)
  | .letDef name term rest => .letDef name term (productionTree rest)
  | .split parts => .split (parts.map fun (name, body) => (name, productionTree body))
  | .cases targets elim params side arms => .cases targets elim params
      (side.map fun (_, j) => ({}, productionJustification j))
      (arms.map fun (name, binders, body) => (name, binders, productionTree body))
  | .casesFor targets generalized elim params side arms => .casesFor targets generalized elim params
      (side.map fun (_, j) => ({}, productionJustification j))
      (arms.map fun (name, binders, body) => (name, binders, productionTree body))
private partial def productionJustification : Justification → Justification
  | .block body => .block (productionTree body)
  | other => other
end

def checkParserExample (name : String) (input : ReleaseInput := .published) : TermElabM Unit := do
  -- The hand-built trees' hypothesis labels are not given to the text: a proof
  -- names only what its heading declares or its section declares.
  let some (target, handBuilt, keep, _) := selection name | throwError "unknown proof"
  let source ← IO.FS.readFile s!".cache/prototype/examples/{name}/proof.arta.lean"
  let record : System.FilePath := s!".cache/prototype/parser/{name}.json"
  -- Lean's local mutable variables roll back on a caught elaboration error.
  let report ← IO.mkRef ({ fields := [("proof", toJson name),
    ("inputBytes", toJson source.utf8ByteSize)], stage := "startup" } : RunReport)
  tryCatchRuntimeEx (do
    checkpoint record report "startup"
    input.verifyTarget target
    let info ← getConstInfo target
    let headingCount ← forallTelescope info.type fun xs _ => pure (xs.size - keep)
    forallBoundedTelescope info.type (some headingCount) fun _ goal => do
      let scope ← theoremHeadingScope target (← getLCtx)
      let sourceInterface ← FrozenInterface.forTarget target
      checkpoint record report "parse"
      -- The proof reads the theorem's binders under the names its heading gives them, read only
      -- once the heading has passed the interface's kind screen.
      let ctx ← try sourceInterface.headingTelescope (← parseStatement source scope.closure) (← getLCtx) scope
        catch error =>
          Arta.ResourceLimit.rethrow error
          getLCtx
      withLCtx ctx #[] <| withNewLocalInstances
          (ctx.foldl (init := #[]) fun xs d => xs.push d.toExpr) 0 do
        progress s!"PARSER {name}: reading published bytes"
        let env ← getEnv
        let parsed ← sourceInterface.parseProof source goal scope
        let checkedInterface ← sourceInterface.checkInductions parsed.inductions
        checkedInterface.assertSubsetOf sourceInterface
        -- The bundle directory need not be the Lean declaration's name.
        unless parsed.theoremName.toString == target.getString! do throwError "parsed theorem name differs"
        addFields report [("parsed", toJson true), ("topLevelSentences", toJson parsed.sentenceCount)]
        checkpoint record report "heading"
        checkedInterface.verifyHeading parsed.statement ctx goal scope
        addFields report [("headingChecked", toJson true)]
        if input.isPublished then
          let changedHeading ← match negateHeading source with
            | .ok changed => pure changed
            | .error error => throwError "{error}"
          let headingFailure ← try
            checkedInterface.verifyHeading (← parseStatement changedHeading scope.closure) ctx goal scope
            pure none
          catch error =>
            Arta.ResourceLimit.rethrow error
            pure (some (← error.toMessageData.toString))
          let some headingFailure := headingFailure | throwError "changed theorem heading was accepted"
          unless (headingFailure.splitOn "parsed heading differs").length > 1 do
            throwError "heading mutation failed for an unexpected reason: {headingFailure}"
          addFields report [("headingMutationRejected", toJson true),
            ("headingMutationError", toJson headingFailure)]
        checkpoint record report "produce"
        let c := checkedInterface.productionContext env ctx info.levelParams
        progress s!"PARSER {name}: producing certificates from parsed tree"
        -- Each stage has the full heartbeat budget; the limit itself is unchanged.
        let production := {parsed.proof with tree := productionTree parsed.proof.tree}
        let (produced, measurements) ← withCurrHeartbeats <| (checkProof c production goal).run {
          environments := #[(c.signature, env)] }
        let locals := ctx.foldl (init := #[]) fun xs d => xs.push d.toExpr
        let acceptedValue := ctx.mkLambda locals produced.term false
        let declaration := Declaration.thmDecl {
          name := `ArtaCore.Input.Parsed ++ Name.mkSimple name,
          levelParams := info.levelParams, type := info.type, value := acceptedValue }
        checkParsedKernel record report do
          progress s!"PARSER {name}: checking the produced declaration in the kernel"
          return env.addDeclCore 0 0 declaration none
        addFields report [("kernelChecked", toJson true)]
        checkpoint record report "independent core check"
        let leaves := measurements.generatedLeaves.map fun (path, term) => { path, term : Leaf }
        let c ← c.withInterface checkedInterface leaves measurements parsed.proof goal
        let checkChangedSource (changed : String) : TermElabM Unit := withCurrHeartbeats do
          unless changed != source do throwError "control did not change source bytes"
          let mutant ← sourceInterface.parseProof changed goal scope
          let mutantInterface ← sourceInterface.checkInductions mutant.inductions
          mutantInterface.assertSubsetOf sourceInterface
          let (_, checked) ← c.checkCandidate mutant.proof goal info.type acceptedValue
          discard <| sourceInterface.checkedProof ctx mutant checked.judgments scope
        progress s!"PARSER {name}: independent frozen-interface check"
        let original : Except Exception (Proof × Nat) ← withCurrHeartbeats <| try
          let (_, read) ← c.check parsed.proof goal info.type acceptedValue
          checkpoint record report "surface check"
          let proof ← sourceInterface.checkedProof ctx parsed read.judgments scope
          let (_, checked) ← c.check proof goal info.type acceptedValue
          unless input.isPublished do
            Observation.observe target info.levelParams checkedInterface.results parsed checked goal
          addFields report [("coreChecked", toJson true), ("leaves", toJson leaves.size),
            ("kernelCalls", toJson checked.kernelCalls)]
          addFields report [("surfaceChecked", toJson true)]
          if input.isPublished then
            IO.FS.writeFile s!".cache/prototype/parser/{name}.parsed.json" (proofJson proof).pretty
            IO.FS.writeFile s!".cache/prototype/parser/{name}.hand-built.json" (proofJson handBuilt).pretty
            let differences := structuralDifferences proof handBuilt
            IO.FS.writeFile s!".cache/prototype/parser/{name}.differences.txt"
              (String.intercalate "\n" differences.toList ++ "\n")
            addFields report [("structurallyEqual", toJson differences.isEmpty), ("differences", toJson differences.size)]
            checkpoint record report "derivation export"
            let commit ← implementationCommit
            let input := s!".cache/prototype/examples/{name}/proof.arta.lean"
            let hash ← IO.Process.output { cmd := "shasum", args := #["-a", "256", input] }
            unless hash.exitCode == 0 do throwError "cannot hash parsed input: {hash.stderr}"
            unless (← IO.FS.readFile input) == source do throwError "parsed input changed during check"
            let digest := (hash.stdout.splitOn " ").head!
            checkedInterface.exportRecord name commit digest source.utf8ByteSize proof ctx goal checked leaves
            addFields report [("recordCommit", toJson commit), ("inputSha256", toJson digest),
              ("leanVersion", toJson Lean.versionStringCore), ("leanCommit", toJson Lean.githash),
              ("proofNodes", toJson checked.sentences.size),
              ("judgments", toJson checked.judgments.size),
              ("recordedWitnesses", toJson checked.usedLeaves.size),
              ("closerCalls", toJson checked.leafRequirements.size),
              ("record", toJson s!"{name}.record.txt")]
            pure (.ok (proof, differences.size))
          else pure (.ok (proof, 0))
        catch error => pure (.error error)
        unless input.isPublished do
          match original with
          | .error failure => throw failure
          | .ok _ => checkpoint record report "complete"
          return
        if let .error ex := original then
          Arta.ResourceLimit.rethrow ex
          let failure ← ex.toMessageData.toString
          addFields report [("originalRejected", toJson true), ("originalError", toJson failure),
            ("originalFailedStage", toJson (← report.get).stage)]
          -- Diagnostic only: these are the producer's kernel-typed judgments,
          -- not an independent acceptance pass. They locate the refused word.
          let diagnostic ← try
            discard <| sourceInterface.checkedProof ctx parsed measurements.judgments scope
            pure "no additional surface failure"
          catch error =>
            Arta.ResourceLimit.rethrow error
            pure (← error.toMessageData.toString)
          addFields report [("surfaceDiagnosticOnProducedTerm", toJson diagnostic)]
        checkpoint record report "mutation control"
        let (changed, expected) ← match mutation name source with
          | .ok value => pure value
          | .error error => throwError "{error}"
        IO.FS.writeFile s!".cache/prototype/parser/{name}.mutant.arta.lean" changed
        let failure ← try
          checkChangedSource changed
          pure none
        catch error =>
          Arta.ResourceLimit.rethrow error
          pure (some (← error.toMessageData.toString))
        let some failure := failure | throwError "meaningful byte mutation was accepted"
        unless expected.isEmpty || (failure.splitOn expected).length > 1 do
          throwError "mutation failed for an unexpected reason: {failure}"
        addFields report [("mutationRejected", toJson true), ("mutationError", toJson failure)]
        if name == "bessel_6_26" then
          -- Retain the previous run's exact mutation. Under the rule
          -- this is valid: the final link uses 6.24, though the first does not.
          let laterCitation := source.replace "By 6.12," "By 6.24,"
          checkChangedSource laterCitation
          addFields report [("leadingLaterLinkCitationAccepted", toJson true)]
          progress "PARSER bessel_6_26: leading 6.24 accepted through the last link"
          -- This result is in the frozen signature and used earlier in the
          -- proof, but nowhere in the chain block or its composition.
          let [before, chain] := source.splitOn "By 6.12,"
            | throwError "the Bessel citation control needs one terminal chain"
          let first :: following := chain.splitOn "\n" | throwError "missing cited chain"
          let cite := "By inner_sub_first,"
          let extra := String.ofList (List.replicate (cite.length - "By 6.12,".length) ' ')
          let unusedCitation := before ++ cite ++ "\n".intercalate (first :: following.map
            (fun line => if line.isEmpty then line else extra ++ line))
          IO.FS.writeFile ".cache/prototype/parser/bessel_6_26.unused-leading.arta.lean" unusedCitation
          let unusedFailure ← try
            checkChangedSource unusedCitation
            pure none
          catch error =>
            Arta.ResourceLimit.rethrow error
            pure (some (← error.toMessageData.toString))
          let some unusedFailure := unusedFailure
            | throwError "chain accepted a leading citation used nowhere in its block"
          unless (unusedFailure.splitOn
              "cited result or definition does not occur: Corpus.Axler.inner_sub_first").length > 1 do
            throwError "unused chain citation failed for an unexpected reason: {unusedFailure}"
          addFields report [("unusedLeadingCitationRejected", toJson true),
            ("unusedLeadingCitationError", toJson unusedFailure)]
          progress "PARSER bessel_6_26: unused leading citation refused at O-Block"
        match original with
        | .ok (proof, differences) =>
          c.fuzz sourceInterface name proof goal info.type acceptedValue parsed scope
          progress s!"PARSER {name}: original checked; {differences} literal tree differences; mutation refused"
          checkpoint record report "complete"
        | .error ex =>
          let failure ← ex.toMessageData.toString
          checkpoint record report "independent core/surface check"
          throwError "original published text was rejected: {failure}") fun error => do
    let current ← report.get
    writeManuscriptRecord record (current.fields ++ (← manuscriptFailure source current.stage error))
    Arta.ResourceLimit.rethrow error
    throwError "PARSER {name} failed during {current.stage}: {← error.toMessageData.toString}"

elab "#core_parse_check " name:str : command => do
  liftTermElabM do
    withTheReader Core.Context (fun ctx => { ctx with currNamespace := `Corpus.Axler }) do
      IO.FS.createDirAll ".cache/prototype/parser"
      checkParserExample name.getString

end ArtaCore.Input

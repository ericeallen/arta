import ArtaCore.Input.ParserRun

/-! Additional byte-read admissions. This driver uses the unchanged parser,
checker, raw grammar and nine closers. Interfaces are declared from library
statements and explicit earlier results, before certificate production. -/
namespace ArtaCore.Examples
open Lean Meta Elab Term Command
open ArtaCore ArtaCore.Input ArtaCore.Input.Parser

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

private def progress (message : String) : TermElabM Unit := do
  let stream ← IO.getStderr
  stream.putStrLn message
  stream.flush

/-- The new headings have no universally quantified conclusion at top level.
Count only the theorem type's written outer binders, without unfolding its goal. -/
private def binderCount : Expr → Nat
  | .forallE _ _ body _ => 1 + binderCount body
  | _ => 0

def runOne (name : String) (target : Name)
    (origins : Array Nat) (before after : String)
    (mutationError : String := "Show states a different goal")
    (keepGoalBinders : Nat := 0) (input : ReleaseInput := .published) (includeStudy : Bool := false) : TermElabM Unit := do
  let start ← IO.monoMsNow
  let directory := s!".cache/prototype/6ab/{name}"
  let record := s!"{directory}/checker-record.json"
  let source ← IO.FS.readFile s!"{directory}/proof.arta.lean"
  let stage ← IO.mkRef "startup"
  let fields ← IO.mkRef ([("proof", toJson name), ("coreRevision", toJson "1.0"),
    ("inputBytes", toJson source.utf8ByteSize), ("checkedSource", toJson source)] : List (String × Json))
  let add := fun entries => fields.modify (· ++ entries)
  let checkpoint := fun next => do
    stage.set next
    unless input.isPublished do
      writeManuscriptRecord record (("stage", toJson next) :: (← fields.get))
    progress s!"Proof {name}: {next}"
  tryCatchRuntimeEx (do
    checkpoint "startup"
    input.verifyTarget target
    let info ← getConstInfo target
    let sourceInterface ← FrozenInterface.forTarget target includeStudy
    add [("interfaceSeeds", toJson (sourceInterface.rootNames.map Name.toString))]
    forallBoundedTelescope info.type (some (binderCount info.type - keepGoalBinders)) fun _ goal => do
      let scope ← theoremHeadingScope target (← getLCtx)
      let env ← getEnv
      checkpoint "parse"
      -- The proof reads the theorem's binders under the names its heading gives them, read only
      -- once the heading has passed the interface's kind screen.
      let ctx ← try sourceInterface.headingTelescope (← parseStatement source scope.closure) (← getLCtx) scope
        catch error =>
          Arta.ResourceLimit.rethrow error
          getLCtx
      withLCtx ctx #[] <| withNewLocalInstances
          (ctx.foldl (init := #[]) fun xs d => xs.push d.toExpr) 0 do
        let parsed ← sourceInterface.parseProof source goal scope
        let checkedInterface ← sourceInterface.checkInductions parsed.inductions
        checkedInterface.assertSubsetOf sourceInterface
        unless parsed.theoremName.toString == target.getString! do throwError "theorem name differs"
        add [("parsed", toJson true), ("topLevelSentences", toJson parsed.sentenceCount)]
        checkpoint "heading"
        checkedInterface.verifyHeading parsed.statement ctx goal scope
        add [("headingChecked", toJson true)]
        if input.isPublished then
          let heading :: bodies := source.splitOn "\nProof" | throwError "missing proof boundary"
          unless !bodies.isEmpty do throwError "missing proof boundary"
          let changedHeading := (if (heading.splitOn "the following hold:").length > 1 then
              heading.replace "(a) " "(a) ¬ "
            else heading.replace "Then " "Then ¬ ") ++ "\nProof" ++ String.intercalate "\nProof" bodies
          unless changedHeading != source do throwError "heading mutation target absent"
          IO.FS.writeFile s!"{directory}/heading-mutant.arta.lean" changedHeading
          let headingFailure ← try
            checkedInterface.verifyHeading (← parseStatement changedHeading scope.closure) ctx goal scope
            pure none
          catch error =>
            Arta.ResourceLimit.rethrow error
            pure (some (← error.toMessageData.toString))
          let some headingFailure := headingFailure | throwError "negated heading accepted"
          unless (headingFailure.splitOn "parsed heading differs").length > 1 do
            throwError "unexpected heading mutation error: {headingFailure}"
          add [("headingMutationRejected", toJson true), ("headingMutationError", toJson headingFailure)]
        checkpoint "interface"
        let c := checkedInterface.productionContext env ctx info.levelParams
        checkpoint "produce"
        let production := {parsed.proof with tree := productionTree parsed.proof.tree}
        let (produced, measurements) ← (checkProof c production goal).run {
          environments := #[(c.signature, env)] }
        let locals := ctx.foldl (init := #[]) fun xs d => xs.push d.toExpr
        let acceptedValue := ctx.mkLambda locals produced.term false
        checkpoint "kernel"
        match env.addDeclCore 0 0 (.thmDecl {
            name := `ArtaCore.Examples.Accepted ++ Name.mkSimple name,
            levelParams := info.levelParams, type := info.type, value := acceptedValue }) none with
        | .error error => Arta.throwKernelError error "kernel refused"
        | .ok _ => pure ()
        add [("kernelChecked", toJson true)]
        checkpoint "independent core check"
        let leaves := measurements.generatedLeaves.map fun (path, term) => { path, term : Leaf }
        let c ← c.withInterface checkedInterface leaves measurements parsed.proof goal
        let (_, read) ← c.check parsed.proof goal info.type acceptedValue
        checkpoint "surface check"
        let proof ← sourceInterface.checkedProof ctx parsed read.judgments scope
        let (_, checked) ← c.check proof goal info.type acceptedValue
        unless input.isPublished do
          Observation.observe target info.levelParams checkedInterface.results parsed checked goal
        add [("coreChecked", toJson true), ("leaves", toJson leaves.size), ("kernelCalls", toJson checked.kernelCalls)]
        add [("surfaceChecked", toJson true)]
        unless input.isPublished do
          checkpoint "complete"
          return
        checkpoint "body mutation"
        let [first, last] := source.splitOn before | throwError "body mutation must match exactly once"
        let changed := first ++ after ++ last
        IO.FS.writeFile s!"{directory}/body-mutant.arta.lean" changed
        let mutant ← sourceInterface.parseProof changed goal scope
        let failure ← try
          let mutantInterface ← sourceInterface.checkInductions mutant.inductions
          mutantInterface.assertSubsetOf sourceInterface
          let (_, mutated) ← c.checkCandidate mutant.proof goal info.type acceptedValue
          discard <| sourceInterface.checkedProof ctx mutant mutated.judgments scope
          pure none
        catch error =>
          Arta.ResourceLimit.rethrow error
          pure (some (← error.toMessageData.toString))
        let some failure := failure | throwError "changed body accepted"
        unless (failure.splitOn mutationError).length > 1 do
          throwError "unexpected body mutation error: {failure}"
        add [("mutationRejected", toJson true), ("mutationError", toJson failure)]
        checkpoint "export"
        let paths := proofPaths proof #[]
        unless paths.size == origins.size && checked.sentences.size == paths.size do
          throwError "source map count differs: paths {paths.size}, origins {origins.size}, checked {checked.sentences.size}; tree {renderDerivation proof}"
        for path in paths do
          unless (checked.sentences.filter (·.1 == path)).size == 1 do throwError "source map path missing or duplicated"
        let commit ← implementationCommit
        checkedInterface.exportExample name commit proof ctx goal info.levelParams info.type acceptedValue checked (paths.zip origins)
        add [("sourceNodes", toJson paths.size), ("recordCommit", toJson commit),
          ("leanVersion", toJson Lean.versionStringCore), ("leanCommit", toJson Lean.githash)]
        checkpoint "record fuzzer"
        c.fuzz sourceInterface name proof goal info.type acceptedValue parsed scope
        checkpoint "complete"
    add [("elapsedMs", toJson ((← IO.monoMsNow) - start)), ("stage", toJson (← stage.get))]
    writeManuscriptRecord record (← fields.get)) fun error => do
    add [("elapsedMs", toJson ((← IO.monoMsNow) - start))]
    add (← manuscriptFailure source (← stage.get) error)
    writeManuscriptRecord record (← fields.get)
    throw error

def checkOrthonormalLinIndep (input : ReleaseInput := .published) : TermElabM Unit := do
  runOne "orthonormal_linIndep" ``Corpus.Axler.orthonormal_linIndep
    #[124, 125, 126, 129, 130, 131, 133, 135, 136, 138]
    "Then a k = 0, as desired" "Then a k = 1, as desired" (input := input)

elab "#admit_6_25" : command => liftTermElabM do
  withTheReader Core.Context (fun ctx => { ctx with currNamespace := `Corpus.Axler }) do
    checkOrthonormalLinIndep

def checkParallelogram (input : ReleaseInput := .published) : TermElabM Unit := do
  runOne "parallelogram" ``Corpus.Axler.parallelogram
    #[851, 851, 851, 851, 851, 860]
    "2 ⋅ (‖u‖ ^ 2 + ‖v‖ ^ 2), as desired" "3 ⋅ (‖u‖ ^ 2 + ‖v‖ ^ 2), as desired" (input := input)

elab "#admit_6_21" : command => liftTermElabM do
  withTheReader Core.Context (fun ctx => { ctx with currNamespace := `Corpus.Axler }) do
    checkParallelogram

end ArtaCore.Examples

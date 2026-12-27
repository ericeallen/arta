import ArtaCore.Checker
import Lean.Elab.Task

/-! Mutate certificates while preserving the proof tree and every written string.
The native-reading oracle compares expressions, including dictionary and default
arguments, before artifact identity can reject an otherwise valid derivation. -/
namespace ArtaCore
open Lean Meta Elab Term

namespace RecordFuzzer

private def failureTag : Name := `ArtaCore.RecordFuzzer.failure

/-- What the fuzzer asks whether an artifact is accepted: `checkArtifact`, except in a control of the
fuzzer, which hands it a faulty one. -/
abbrev ArtifactChecker :=
  Context → ProofInput → (statement acceptedType acceptedValue : Expr) → CheckM Result

/-- Admission retries may set aside unsupported syntax, never a failed fuzzer. -/
def isFailure (error : Exception) : Bool :=
  error.toMessageData.hasTag (· == failureTag)

/-- Additional universe syntax nodes beyond a vector's minimum size (its arity).
This single value controls enumeration and its reported evidence bound. -/
def vectorExtraNodeBound : Nat := 2

/-- Levels are enumerated by syntax size, without normalization: noncanonical
but well-formed `max` and `imax` expressions are deliberate test inputs. -/
partial def levelsOfSize (parameters : List Name) : Nat → Array Level
  | 0 => #[]
  | 1 => #[.zero] ++ parameters.toArray.map Level.param
  | size + 2 => Id.run do
      let mut levels := (levelsOfSize parameters (size + 1)).map Level.succ
      for leftSize in [1:size + 1] do
        let rightSize := size + 1 - leftSize
        for left in levelsOfSize parameters leftSize do
          for right in levelsOfSize parameters rightSize do
            levels := levels.push (.max left right) |>.push (.imax left right)
      return levels

/-- A vector of arity n has a minimum syntax size n. Enumerate every vector
whose total syntax size is at most n + vectorExtraNodeBound. Successors, max
and imax are retained whenever they fit this budget. -/
def vectors (parameters : List Name) (arity : Nat) : Array (List Level) :=
  build arity (arity + vectorExtraNodeBound)
where
  build : Nat → Nat → Array (List Level)
    | 0, _ => #[[]]
    | count + 1, budget => Id.run do
        let mut found := #[]
        for size in [1:budget - count + 1] do
          for level in levelsOfSize parameters size do
            for rest in build count (budget - size) do
              found := found.push (level :: rest)
        return found

private def telescopeVariables (telescope : Telescope) : Array Expr :=
  telescope.foldl (init := #[]) fun locals declaration => locals.push declaration.toExpr

private def progress (name : String) (tried accepted : Nat) : TermElabM Unit := do
  let stream ← IO.getStderr
  stream.putStrLn s!"RECORD FUZZ {name}: {tried} mutants, {accepted} artifact acceptances"
  stream.flush

private def nonRefusalFailure (error : Exception) : Bool :=
  match error with
  | .internal .. => true
  | .error .. => (Arta.ResourceLimit.ofException? error).isSome

/-- What `checkArtifact` says of a certificate with a record that no judgment used. -/
def unusedRecordRefusals : List String :=
  ["extra leaf records", "unused constant universe instance records", "unused recorded readings"]

private def sameJudgment (left right : Array Nat) : Bool :=
  left.pop == right.pop

private def transpose {α : Type} (values : Array α) (left right : Nat) : Array α :=
  match values[left]?, values[right]? with
  | some a, some b => values.set! left b |>.set! right a
  | _, _ => values

/-- A successful reading's pre-record expression determines all expression
nodes. The only variables in this comparison are fresh copies of its open
universe metavariables; the actual mutant must already be fully instantiated. -/
private partial def levelPairs (native actual : Expr) : Option (Array (Level × Level)) :=
  match native, actual with
  | .bvar a, .bvar b => if a == b then some #[] else none
  | .fvar a, .fvar b => if a == b then some #[] else none
  | .sort a, .sort b => some #[(a, b)]
  | .const a us, .const b vs =>
    if a == b && us.length == vs.length then some (us.zip vs).toArray else none
  | .app f a, .app g b => return (← levelPairs f g) ++ (← levelPairs a b)
  | .lam _ a b i, .lam _ c d j | .forallE _ a b i, .forallE _ c d j => do
    guard (i == j)
    return (← levelPairs a c) ++ (← levelPairs b d)
  | .letE _ a v b n, .letE _ c w d m => do
    guard (n == m)
    return (← levelPairs a c) ++ (← levelPairs v w) ++ (← levelPairs b d)
  | .lit a, .lit b => if a == b then some #[] else none
  | .mdata a e, .mdata b f => if a == b then levelPairs e f else none
  | .proj a i e, .proj b j f => if a == b && i == j then levelPairs e f else none
  | _, _ => none

private partial def freshLevel (level : Level) :
    StateT (Array (LMVarId × Level)) TermElabM Level := do
  match level with
  | .mvar id =>
    if let some (_, fresh) := (← get).find? (·.1 == id) then return fresh
    let fresh ← mkFreshLevelMVar
    modify (·.push (id, fresh))
    return fresh
  | .succ inner => return .succ (← freshLevel inner)
  | .max left right => return .max (← freshLevel left) (← freshLevel right)
  | .imax left right => return .imax (← freshLevel left) (← freshLevel right)
  | other => return other

/-- Compare the expression skeleton with one consistent assignment to fresh
copies of native-open levels. Exposed for the fuzzer's oracle controls. -/
def matchesNativeReading (native actual : Expr)
    (constraints : Array (Level × Level) := #[])
    (universeEquations : Array (Level × Level) := #[]) : TermElabM Bool := do
  if native.hasExprMVar || actual.hasMVar then return false
  if constraints.any (fun (_, actualLevel) => actualLevel.hasMVar) then return false
  let some pairs := levelPairs native actual | return false
  -- Only constant occurrences have recorded vectors. A sort is observed after
  -- those vectors and the native equations have been solved. Comparing it by
  -- unification here would let a bare Sort _ pick the mutant's answer.
  let constants : Array (Level × Level) := (constantUniverseOccurrences native).zip (constantUniverseOccurrences actual)
    |>.flatMap fun ((_, ns), (_, vs)) => (ns.zip vs).toArray
  let clone : StateT (Array (LMVarId × Level)) TermElabM
      (Array (Level × Level) × Array (Level × Level)) := do
    let assignments ← (constraints ++ constants).mapM fun (left, right) => do
      return (← freshLevel left, right)
    let residual ← universeEquations.mapM fun (left, right) => do
      return (← freshLevel left, ← freshLevel right)
    let observations ← pairs.mapM fun (left, right) => do
      return (← freshLevel left, right)
    return (assignments ++ residual, observations)
  withoutModifyingState do
    let (assignments, observations) ← clone.run' #[]
    setPostponed {}
    for (left, right) in assignments do
      unless ← isLevelDefEq left right do return false
    unless ← processPostponed (mayPostpone := false) do return false
    observations.allM fun (left, right) => do
      let resolved ← instantiateLevelMVars left
      return !resolved.hasMVar && resolved.isEquiv right

/-- A reading's input and output share their native-open universe variables.
Matching them separately would permit contradictory assignments to one level. -/
def matchesNativeReadingAt (nativeInput actualInput native actual : Expr)
    (universeEquations : Array (Level × Level) := #[]) : TermElabM Bool := do
  if nativeInput.hasExprMVar || actualInput.hasMVar then return false
  matchesNativeReading (.forallE .anonymous nativeInput native .default)
    (.forallE .anonymous actualInput actual .default) #[] universeEquations

/-- Even an unmutated artifact can come from a faulty reader. Compare its
readings to Lean reading each original string with only its own inputs. -/
def verifyIndependent (name : String) (readings : Array Reading) : TermElabM Unit := do
  for reading in readings do
    let some observation := reading.independent | throwError "missing native comparison for {name}"
    let observed ← match observation with
      | .ok value => pure value
      | .error why => throwError "independent native reader refused {name}, `{reading.source}`: {why}"
    let variables := telescopeVariables reading.telescope
    let actualInput ← instantiateMVars <| reading.telescope.mkForall variables
      (reading.expected.getD (.sort .zero)) false
    let actual ← instantiateMVars reading.term
    let closedActual := actual.abstract variables
    let input := observed.input
    let native := observed.term
    unless ← matchesNativeReadingAt input actualInput native closedActual observed.universeEquations do
      let (part, left, right) := if input.hasExprMVar || actualInput.hasMVar || (levelPairs input actualInput).isNone
        then ("input", input, actualInput) else ("term", native, closedActual)
      throwError "independent native reading differs for {name} ({part}), `{reading.source}`:\nnative {repr left}\nchecker {repr right}"

structure Counts where
  tried : Nat := 0
  accepted : Nat := 0
  recordRefused : Nat := 0
  artifactRefused : Nat := 0
  changedInputReadings : Nat := 0
  deriving Inhabited

/-- Warm only the pure declaration closures observed in this item's original
check. The environment is part of the entry's type. -/
def scopeClosures (env : Environment) (inputs : Array Signature) :
    TermElabM (Array (SignatureClosure env)) := do
  let mut entries : Array (SignatureClosure env) := #[]
  for seeds in inputs do
    unless entries.any (fun entry => sameSignature entry.seeds seeds) do
      match verified : closure env seeds with
      | .error reason => throwError "{reason}"
      | .ok scope => entries := entries.push {seeds, scope, verified}
  return entries

end RecordFuzzer

/-- The caller provides an independently kernel-accepted artifact and the frozen
records for its unchanged text. Set ARTA_RECORD_FUZZ=1 to exercise all mutants;
the extension pipeline sets this for every admitted example. -/
private def fuzzRecordsCore (name : String) (context : Context) (proof : ProofInput)
    (goal acceptedType nativeValue : Expr) (readingsOnly : Bool)
    (sourceCheck : Array CheckedJudgment → TermElabM Unit) (check : RecordFuzzer.ArtifactChecker) :
    TermElabM Unit := do
  if context.producer.isSome || context.produceUniverses then
    throwError "record fuzzer requires a frozen verification context"
  let saved ← Term.saveState
  let (_, baseline) ← withOptions (fun o => o.setBool `artaCore.compareNative true) <|
    withCurrHeartbeats <| (check {context with recordDerivation := true}
      proof goal acceptedType nativeValue).run {closureInputs := some #[]}
  sourceCheck baseline.judgments
  RecordFuzzer.verifyIndependent name baseline.completedReadings
  saved.restore (restoreInfo := true)
  if readingsOnly then
    IO.eprintln s!"INDEPENDENT NATIVE {name}: {baseline.completedReadings.size} readings"
    return
  unless baseline.leafInputs.size == context.leaves.size do
    throwError "record fuzzer did not trace every implicit and closer leaf"
  for leaf in context.leaves do
    unless (baseline.leafInputs.filter (·.path == leaf.path)).size == 1 do
      throwError "record fuzzer needs exactly one input telescope for leaf {leaf.path}"
  let (partition, partitions) ← match ← IO.getEnv "ARTA_FUZZ_PARTITION" with
    | none => pure (0, 1)
    | some value => do
      let [part, count] := value.splitOn "/" | throwError "expected ARTA_FUZZ_PARTITION=index/count"
      let some part := part.toNat? | throwError "invalid fuzzer partition index"
      let some count := count.toNat? | throwError "invalid fuzzer partition count"
      unless part < count do throwError "fuzzer partition index is outside its count"
      pure (part, count)
  let ordinal ← IO.mkRef 0
  let outputName := if partitions == 1 then name else s!"{name}.part-{partition}-of-{partitions}"
  let counts ← IO.mkRef ({} : RecordFuzzer.Counts)
  let evidence ← IO.mkRef (#[] : Array Json)
  IO.FS.createDirAll ".cache/phases/fuzzer"
  let closures ← RecordFuzzer.scopeClosures context.interface.ambient (baseline.closureInputs.getD #[])
  let context := {context with cachedClosures := closures}
  let environments := baseline.environments.map fun (sig, env) =>
    let key := if sameSignature sig context.signature then context.signature
      else (closures.find? (fun e => sameSignature e.scope sig)).map (·.scope) |>.getD sig
    (key, env)
  let initial : HostCache := { environments }
  let binders := RecordFuzzer.telescopeVariables context.telescope
  let parameters := (context.universeParams ++ universeParameters context.telescope goal).eraseDups
  let vectorSlots := context.constantInstances.map (·.levels) ++
    context.readingInstances.flatMap (·.levels)
  -- Enumeration is pure and repeats for every occurrence of the same arity.
  -- Keep its small cache local to this item's run and reuse it for sizing.
  let arities := (vectorSlots.map List.length).toList.eraseDups.toArray
  let alternatives := arities.map fun arity => (arity, RecordFuzzer.vectors parameters arity)
  let alternativesFor (arity : Nat) : TermElabM (Array (List Level)) := do
    let some (_, levels) := alternatives.find? (·.1 == arity)
      | throwError "record fuzzer missing vector arity {arity}"
    return levels
  let mut plannedVectorMutants := 0
  for original in vectorSlots do
    plannedVectorMutants := plannedVectorMutants +
      ((← alternativesFor original.length).filter (· != original)).size
  let stream ← IO.getStderr
  stream.putStrLn s!"RECORD FUZZ {name}: {plannedVectorMutants} planned vector mutants; syntax extra-node bound {RecordFuzzer.vectorExtraNodeBound}"
  stream.flush
  let started ← IO.monoMsNow
  -- `unused`: the change adds a record that no judgment calls for, and must be refused.
  let attempt (description : String) (mutant : Context) (unused : Bool := false) :
      TermElabM Unit := withCurrHeartbeats do
    let index ← ordinal.modifyGet fun i => (i, i + 1)
    unless index % partitions == partition do return
    saved.restore (restoreInfo := true)
    let recordRefused (reason : String) : TermElabM Unit := do
      counts.modify fun counts => {counts with recordRefused := counts.recordRefused + 1}
      evidence.modify (·.push (Json.mkObj [("mutant", toJson description),
        ("verdict", toJson "record refused"),
        ("reason", toJson (String.ofList (reason.toList.take 500)))]))
    let derived ← try
      let (result, trace) ← (checkProof {mutant with recordDerivation := true} proof goal).run initial
      let value ← instantiateMVars result.term
      pure (some (context.telescope.mkLambda binders value false, trace))
    catch error =>
      if RecordFuzzer.nonRefusalFailure error then throw error
      recordRefused (← error.toMessageData.toString)
      pure none
    -- A prior record can legitimately change an expected type. Replay each
    -- success through the public artifact checker at its own inputs. It alone
    -- says whether the proof used every record.
    let checked ← derived.bindM fun (assembled, trace) => do
      let after ← Term.saveState
      saved.restore (restoreInfo := true)
      try
        let (_, observed) ← withOptions (fun o => o.setBool `artaCore.compareNative true) <|
          (check {mutant with recordDerivation := true} proof goal acceptedType assembled).run initial
        if unused then
          throwError "record fuzzer: the checker accepted a record that nothing uses: {name}: {description}"
        sourceCheck observed.judgments
        RecordFuzzer.verifyIndependent s!"{name}: {description}" observed.completedReadings
        pure (some (assembled, trace))
      catch error =>
        if RecordFuzzer.nonRefusalFailure error then throw error
        let reason ← error.toMessageData.toString
        unless RecordFuzzer.unusedRecordRefusals.contains reason do throw error
        recordRefused reason
        pure none
      finally after.restore (restoreInfo := true)
    if let some (assembled, trace) := checked then
      -- This oracle deliberately precedes the frozen artifact comparison.
      -- A changed dictionary/default cannot hide behind an artifact refusal.
      let nativeReadings := baseline.completedReadings
      let actualReadings := trace.completedReadings
      unless nativeReadings.size == actualReadings.size do
        throwError "record fuzzer changed native reading count: {name}: {description}"
      for index in [:nativeReadings.size] do
        let some native := nativeReadings[index]? | throwError "missing native reading {index}"
        let some actual := actualReadings[index]? | throwError "missing mutant reading {index}"
        -- Sealed readings include the chosen vector. Compare a legal alternative
        -- to the independent pre-record observation at these inputs.
        let some (.ok pattern) := native.independent | throwError "missing independent native reading {index}"
        let actualVariables := RecordFuzzer.telescopeVariables actual.telescope
        let actualInput := actual.telescope.mkForall actualVariables
          (actual.expected.getD (.sort .zero)) false
        let sameInputs ← if native.expected.isSome == actual.expected.isSome then
          RecordFuzzer.matchesNativeReading pattern.input actualInput
          else pure false
        if !sameInputs then
          -- An earlier recorded implicit can change this reading's expected type.
          counts.modify fun counts => {counts with changedInputReadings := counts.changedInputReadings + 1}
          continue
        let actualTerm := actual.term.abstract actualVariables
        unless native.source == actual.source &&
            (← RecordFuzzer.matchesNativeReadingAt pattern.input actualInput pattern.term actualTerm pattern.universeEquations) do
          throwError "RECORD FUZZER NATIVE READING CHANGED: {name}: {description}, reading {index}: {native.source}\nnative: {repr pattern.term}\nmutant: {repr actualTerm}"
      match context.interface.ambient.addDeclCore 0 0 (.thmDecl {
          name := `ArtaCore.RecordFuzzer.Accepted ++ Name.mkSimple name,
          levelParams := (context.universeParams ++ universeParameters context.telescope goal).eraseDups,
          type := acceptedType, value := assembled }) none with
      | .error error => Arta.throwKernelError error s!"record fuzzer kernel refused accepted mutant: {name}: {description}"
      | .ok _ => pure ()
      if sameTerm assembled nativeValue then
        counts.modify fun counts => {counts with accepted := counts.accepted + 1}
        evidence.modify (·.push (Json.mkObj [("mutant", toJson description),
          ("verdict", toJson "accepted; native readings, artifact identity, kernel passed")]))
      else
        -- A different proof can still type-check. Ask the public checker for
        -- its verdict on the original artifact before counting the refusal.
        saved.restore (restoreInfo := true)
        let refusal ← try
          let _ ← (check mutant proof goal acceptedType nativeValue).run initial
          pure none
        catch error =>
          if RecordFuzzer.nonRefusalFailure error then throw error
          pure (some (← error.toMessageData.toString))
        let some reason := refusal
          | throwError "record fuzzer: checker accepted a different proof for {name}: {description}"
        unless reason == "artifact value differs structurally" do
          throwError "record fuzzer: unexpected refusal for {name}: {description}: {reason}"
        counts.modify fun counts => {counts with artifactRefused := counts.artifactRefused + 1}
        evidence.modify (·.push (Json.mkObj [("mutant", toJson description),
          ("verdict", toJson "artifact identity refused; native readings and kernel passed"),
          ("reason", toJson reason)]))
    counts.modify fun counts => {counts with tried := counts.tried + 1}
    let totals ← counts.get
    if totals.tried % 25 == 0 then
      RecordFuzzer.progress name totals.tried totals.accepted
      IO.FS.writeFile s!".cache/phases/fuzzer/{outputName}.progress.json" (Json.mkObj [
        ("mutants", toJson totals.tried), ("accepted", toJson totals.accepted),
        ("lastMutant", toJson description),
        ("plannedVectorMutants", toJson plannedVectorMutants),
        ("elapsedMs", toJson ((← IO.monoMsNow) - started))]).pretty
  for index in [:context.constantInstances.size] do
    let record := context.constantInstances[index]!
    for levels in (← alternativesFor record.levels.length) do
      if levels == record.levels then continue
      attempt s!"head[{index}] {record.name}: {repr levels}"
        {context with constantInstances := context.constantInstances.set! index {record with levels}}
  for index in [:context.readingInstances.size] do
    let record := context.readingInstances[index]!
    for occurrence in [:record.levels.size] do
      let original := record.levels[occurrence]!
      for levels in (← alternativesFor original.length) do
        if levels == original then continue
        let changed := {record with levels := record.levels.set! occurrence levels}
        attempt s!"reading[{index}].vector[{occurrence}]: {repr levels}"
          {context with readingInstances := context.readingInstances.set! index changed}
  -- A computed rule head and a written constant can share one universe. Change
  -- all occurrences of the same nonempty vector together as a second family.
  for original in vectorSlots.toList.eraseDups do
    if original.isEmpty || (vectorSlots.filter (· == original)).size < 2 then continue
    for levels in (← alternativesFor original.length) do
      if levels == original then continue
      let replace := fun xs => if xs == original then levels else xs
      attempt s!"coordinated {repr original} -> {repr levels}" { context with
        constantInstances := context.constantInstances.map fun head => {head with levels := replace head.levels}
        readingInstances := context.readingInstances.map fun r => {r with levels := r.levels.map replace} }
  -- A certificate can also supply a record when no judgment called for one.
  let paths := context.leaves.map (·.path) ++ context.constantInstances.map (·.path)
  let unusedPath := Array.replicate (paths.foldl (max · ·.size) 0 + 1) 0
  attempt "additional fresh leaf" (unused := true) {context with leaves := context.leaves.push {
    path := unusedPath, term := .letE `copy acceptedType nativeValue (.bvar 0) false}}
  attempt "additional constant instance" (unused := true) {context with
    constantInstances := context.constantInstances.push {path := unusedPath, name := ``True, levels := []}}
  attempt "additional reading" (unused := true) {context with
    readingInstances := context.readingInstances.push {source := "True", levels := #[]}}
  for left in [:context.leaves.size] do
    let original := context.leaves[left]!
    let some input := baseline.leafInputs.find? (·.path == original.path)
      | throwError "missing input to fresh leaf {left}"
    let locals := RecordFuzzer.telescopeVariables input.telescope
    let type ← withLCtx input.telescope #[] <| inferType (original.term.instantiateRev locals)
    let fresh := Expr.letE `copy (type.abstract locals) original.term (.bvar 0) false
    attempt s!"leaf[{left}] <- fresh let" { context with
      leaves := context.leaves.set! left {original with term := fresh} }
    for right in [:context.leaves.size] do
      if left == right then continue
      let replacement := context.leaves[right]!
      if sameTerm original.term replacement.term then continue
      -- Determine type compatibility in the destination telescope, using the
      -- checked judgment at the record's path; do not infer from path shape.
      let candidates := baseline.leafInputs.filter (·.path == original.path)
      let mut compatible := false
      for judgment in candidates do
        let locals := RecordFuzzer.telescopeVariables judgment.telescope
        let a := original.term.instantiateRev locals
        let b := replacement.term.instantiateRev locals
        if a.hasLooseBVars || b.hasLooseBVars then continue
        let state ← Term.saveState
        let matched ← withCurrHeartbeats <| try
          withLCtx judgment.telescope #[] do
            let aType ← inferType a
            let bType ← inferType b
            isDefEq aType bType
        catch error =>
          if RecordFuzzer.nonRefusalFailure error then throw error
          pure false
        state.restore (restoreInfo := true)
        if matched then compatible := true
      if compatible then
        attempt s!"leaf[{left}] <- leaf[{right}]"
          {context with leaves := context.leaves.set! left {original with term := replacement.term}}
  for left in [:context.leaves.size] do
    for right in [left + 1:context.leaves.size] do
      if RecordFuzzer.sameJudgment context.leaves[left]!.path context.leaves[right]!.path then
        attempt s!"transpose leaves {left} {right}"
          {context with leaves := RecordFuzzer.transpose context.leaves left right}
  for left in [:context.constantInstances.size] do
    for right in [left + 1:context.constantInstances.size] do
      if context.constantInstances[left]!.path == context.constantInstances[right]!.path then
        attempt s!"transpose heads {left} {right}"
          {context with constantInstances := RecordFuzzer.transpose context.constantInstances left right}
  -- Adjacent transpositions generate permutations of the sequential reading
  -- records, including the readings that belong to one judgment.
  for left in [:context.readingInstances.size - 1] do
    attempt s!"transpose readings {left} {left + 1}"
      {context with readingInstances := RecordFuzzer.transpose context.readingInstances left (left + 1)}
  for index in [:context.readingInstances.size] do
    let record := context.readingInstances[index]!
    for left in [:record.levels.size - 1] do
      if record.levels[left]! == record.levels[left + 1]! then continue
      let changed := {record with levels := RecordFuzzer.transpose record.levels left (left + 1)}
      attempt s!"transpose reading[{index}].vectors {left} {left + 1}"
        {context with readingInstances := context.readingInstances.set! index changed}
  saved.restore (restoreInfo := true)
  let totals ← counts.get
  IO.FS.createDirAll ".cache/phases/fuzzer"
  IO.FS.writeFile s!".cache/phases/fuzzer/{outputName}.json" (Json.mkObj [
    ("item", toJson name), ("vectorExtraNodeBound", toJson RecordFuzzer.vectorExtraNodeBound),
    ("universeParameters", toJson (parameters.map Name.toString)),
    ("mutants", toJson totals.tried), ("accepted", toJson totals.accepted),
    ("plannedVectorMutants", toJson plannedVectorMutants),
    ("partition", toJson partition), ("partitions", toJson partitions),
    ("enumerated", toJson (← ordinal.get)),
    ("elapsedMs", toJson ((← IO.monoMsNow) - started)),
    ("recordRefused", toJson totals.recordRefused),
    ("artifactRefused", toJson totals.artifactRefused),
    ("changedInputReadings", toJson totals.changedInputReadings),
    ("leafRecords", toJson baseline.leafInputs.size),
    ("nativeReadings", toJson baseline.completedReadings.size),
    ("evidence", Json.arr (← evidence.get))]).pretty
  RecordFuzzer.progress name totals.tried totals.accepted

/-- Run mutation testing with its own heartbeat budget, then wait for its verdict.
Its allocations must not deplete the enclosing proof's or a later control's budget. -/
def fuzzRecords (name : String) (context : Context) (proof : ProofInput)
    (goal acceptedType nativeValue : Expr)
    (prepareSourceCheck : TermElabM (Array CheckedJudgment → TermElabM Unit) := pure fun _ => pure ())
    (check : RecordFuzzer.ArtifactChecker := checkArtifact) : TermElabM Unit := do
  let mode ← IO.getEnv "ARTA_RECORD_FUZZ"
  unless mode == some "1" || mode == some "readings" do return
  try
    withoutModifyingState do
      let sourceCheck ← prepareSourceCheck
      let task ← TermElabM.asTask' <| withCurrHeartbeats <|
        fuzzRecordsCore name context proof goal acceptedType nativeValue (mode == some "readings") sourceCheck check
      task.get
  catch error => throwError (MessageData.tagged RecordFuzzer.failureTag error.toMessageData)

end ArtaCore

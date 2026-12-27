import ArtaReader.Structure
import ArtaReader.ReadText

/-! A proof heading selects declared introduction premises or statement labels. The same
selection is used by ordinary aims; a whole proof additionally checks the partition. -/
namespace Arta.ProofParts
open Lean Meta Elab Tactic

/-- Project an item of a right-associated conjunction, keeping its last item whole. -/
def projection (proof : Expr) (count index : Nat) : MetaM Expr := do
  let mut result := proof
  for i in [:index] do
    if i + 1 < count then result ← mkAppM ``And.right #[result]
  if index + 1 < count then mkAppM ``And.left #[result] else pure result

/-- Instantiate a declared introduction rule at this goal. Stop at its conclusion, including
a quantified conclusion; only named propositional premises may remain undetermined. -/
def fromRule? (rule : Name) (target : Expr) : MetaM (Option Obligation) := do
  let entries := (PremiseNames.extension.getState (← getEnv)).filter (·.rule == rule)
  let head ← mkConstWithFreshMVarLevels rule
  let rec go (applied type : Expr) (premises : Array Expr) : Nat → MetaM (Option Obligation)
    | 0 => pure none
    | fuel + 1 => do
      if !premises.isEmpty then
        let saved ← saveState
        if ← isDefEq type target then
          let types ← premises.mapM fun p => do instantiateMVars (← inferType p)
          if types.all (!·.hasExprMVar) && entries.all (·.premise < premises.size) &&
              (Array.range premises.size).all (fun i => entries.any (·.premise == i)) then
            let introduce ← withLocalDeclsDND (types.mapIdx fun i t => (.mkSimple s!"part{i}", t)) fun xs => do
              for (p, x) in premises.zip xs do p.mvarId!.assign x
              mkLambdaFVars xs (← instantiateMVars applied)
            if !introduce.hasExprMVar then
              let parts := types.mapIdx fun i p =>
                (⟨(entries.filter (·.premise == i)).map (fun e => " ".intercalate e.words), p⟩ : Part)
              return some { parts := parts, introduce := introduce }
        saved.restore
      let .forallE _ domain body bi := type.consumeMData | return none
      let value ← mkFreshExprMVar domain
      if bi == .instImplicit then
        try value.mvarId!.assign (← synthInstance (← instantiateMVars domain)) catch _ => pure ()
      let premises ← if bi.isExplicit && (← isProp domain) then pure (premises.push value)
        else pure premises
      go (mkApp applied value) (body.instantiate1 value) premises fuel
  let type ← inferType head
  go head type #[] (type.getForallBinderNames.length + 1)

/-- Resolve declared introduction premises, lifting them through universal quantifiers.
This is also how existence and uniqueness remain parts of a universally quantified theorem. -/
partial def obligation? (target : Expr) (ref : Syntax := .missing) : MetaM (Option Obligation) := do
  if let some pos := ref.getPos? then
    if let some whole := (wholeObligations.getState (← getEnv)).find? (fun p => p.start ≤ pos.byteIdx && pos.byteIdx < p.stop) then
      let introduce ← withLocalDeclD `part target fun p => mkLambdaFVars #[p] p
      return some ⟨#[⟨#[whole.name], target⟩], introduce⟩
  let labelled? := Numbering.labelledAround? (← getEnv) ref
  if let some (_, items) ← Conditions.conditionsOf? target then
    if target.isAppOfArity ``Arta.Equivalent 1 && items.size ≥ 2 then
      let names := (Array.range items.size).map fun i =>
        match labelled? with
        | some labels => Numbering.labelSpelling labels.labels[i]!
        | none => s!"({String.singleton (Char.ofNat ('a'.toNat + i))})"
      let parts ← (Array.range items.size).mapM fun i => do
        let j := (i + 1) % items.size
        return (⟨#[s!"{names[i]!} implies {names[j]!}"], ← mkArrow items[i]! items[j]!⟩ : Part)
      let introduce ← withLocalDeclsDND (parts.mapIdx fun i p => (.mkSimple s!"part{i}", p.proposition)) fun xs => do
        let edges := xs.mapIdx fun i x => (i, (i + 1) % items.size, x)
        let mut chain := mkConst ``True.intro
        for i in (List.range (items.size - 1)).reverse do
          let some forward ← Conditions.pathProof? items edges i (i + 1) | throwError "missing implication"
          let some backward ← Conditions.pathProof? items edges (i + 1) i | throwError "missing implication"
          let link ← mkAppM ``Iff.intro #[forward, backward]
          chain ← mkAppM ``And.intro #[link, chain]
        mkLambdaFVars xs chain
      return some ⟨parts, introduce⟩
  if let some labels := labelled? then
    if labels.site == .conjunction then
      if let some items ← Labels.listItems .conjunction labels.labels.size target then
        let parts := items.mapIdx fun i p => (⟨#[Numbering.labelSpelling labels.labels[i]!], p⟩ : Part)
        let introduce ← withLocalDeclsDND (parts.mapIdx fun i p => (.mkSimple s!"part{i}", p.proposition)) fun xs => do
          let mut proof := xs.back!
          for x in xs.pop.reverse do proof ← mkAppM ``And.intro #[x, proof]
          mkLambdaFVars xs proof
        return some ⟨parts, introduce⟩
  let rules := (PremiseNames.extension.getState (← getEnv)).map (·.rule) |>.toList.eraseDups
  for rule in rules do
    let saved ← saveState
    if let some result ← fromRule? rule target then return some result
    saved.restore
  if let .forallE n domain body bi := target.consumeMData then
    return ← withLocalDecl n bi domain fun x => do
      let some inner ← obligation? (body.instantiate1 x) ref | return none
      let parts ← inner.parts.mapM fun part =>
        return { part with proposition := ← mkForallFVars #[x] part.proposition }
      let introduce ← withLocalDeclsDND (parts.mapIdx fun i p => (.mkSimple s!"part{i}", p.proposition)) fun xs => do
        let proof := mkAppN inner.introduce (xs.map (mkApp · x))
        let proof ← mkLambdaFVars #[x] proof
        mkLambdaFVars xs proof
      return some ⟨parts, introduce⟩
  if let some (conjunction, build) ← structureAsConjunction? target then
    let some name := target.getAppFn.constName? | return none
    let some (.inductInfo info) := (← getEnv).find? name | return none
    let some (.ctorInfo ctor) := (← getEnv).find? info.ctors[0]! | return none
    let fields := getStructureFields (← getEnv) name
    let rec items (p : Expr) (n : Nat) : Array Expr :=
      if n ≤ 1 then #[p] else
        match p.and? with
        | some (a, b) => #[a] ++ items b (n - 1)
        | none => #[p]
    let propositions := items conjunction ctor.numFields
    let parts := propositions.mapIdx fun i p =>
      (⟨#[s!"({fields[i]!.toString.replace "_" " "})"], p⟩ : Part)
    let introduce ← withLocalDeclsDND (parts.mapIdx fun i p => (.mkSimple s!"part{i}", p.proposition)) fun xs => do
      let mut proof := xs.back!
      for x in xs.pop.reverse do proof ← mkAppM ``And.intro #[x, proof]
      mkLambdaFVars xs (mkApp build proof)
    return some ⟨parts, introduce⟩
  return none

/-- Independently recognize the conjunction of declared premises, allowing grouping and
permutation while preserving each complete premise. This is the certificate's `fields` claim. -/
partial def checkConjunction (result conjunction : Expr) : MetaM Bool := do
  let mut candidates : Array (Array Expr) := #[]
  if let some obligation ← obligation? result then
    candidates := candidates.push (obligation.parts.map (·.proposition))
  -- A conjunction's own leaves, whatever else names its parts: a library rule may name only the
  -- top conjunction's two sides, `a` and `b ∧ c ∧ d`, which a proof of the parts in another
  -- order, `(a)`, `(d)`, `(c)`, `(b)`, does not regroup.
  if result.and?.isSome then
    let rec leaves (p : Expr) : Array Expr :=
      match p.and? with
      | some (a, b) => leaves a ++ leaves b
      | none => #[p]
    candidates := candidates.push (leaves result)
  for propositions in candidates do
    let rec matchParts (p : Expr) (seen : Array Nat) : MetaM (Option (Array Nat)) := do
      for (part, i) in propositions.zipIdx do
        if !seen.contains i && (← withoutModifyingState (isDefEq part p)) then
          return some (seen.push i)
      if let some (a, b) := p.and? then
        let some seen ← matchParts a seen | return none
        matchParts b seen
      else return none
    if let some seen ← matchParts conjunction #[] then
      if seen.size == propositions.size then return true
  return false

/-- Whether a heading's descriptor names an induction's part, `the base case` or `the inductive
step`, which is a case of the induction the proof states, its heading inside it (F5). -/
def namesInductionPart (descriptor : String) : Bool :=
  CaseNames.headingWords descriptor ∈ [["base", "case"], ["inductive", "step"]]

/-- Where an induction's part heading at a proof's outer level goes. -/
def inductionPartMessage (descriptor : String) : MessageData :=
  m!"`{descriptor}` is a case of an induction, which the proof states: write `Proof`, then `We \
    use induction on n` and, indented under it, \
    `Proof of the {" ".intercalate (CaseNames.headingWords descriptor)}`"

/-- A heading names a declared premise; an explicit formula may name its exact proposition. -/
def select (heading : Syntax) (parts : Array Part) : TermElabM (Array Nat) := do
  let text := heading[2].getAtomVal
  let wordsOf (item : Substring.Raw) := ReadText.wordsOf item heading[2].getPos?
  let named? (words : Array ReadText.Word) : Option Nat :=
    parts.findIdx? (·.names.contains (ReadText.joined words))
  let whole := wordsOf text.toRawSubstring
  let items := if (named? whole).isSome then #[whole] else (descriptorItems text).map wordsOf
  items.mapM fun words => do
    if let some i := named? words then return i
    let descriptor := ReadText.joined words
    if descriptor.endsWith " is well defined" then
      if let some functionText ← (← ReadText.term (words.extract 0 (words.size - 3))).thrown then
        let function ← Term.withSynthesize (Term.elabTerm functionText none)
        if let some i := parts.findIdx? (fun part => part.names.contains "well defined" &&
            (part.proposition.find? (· == function)).isSome) then return i
    -- Read before anything is caught: what Arta refuses in the heading is refused here.
    let formula? ← (← ReadText.term words).thrown
    let saved ← saveState
    -- A trial, whose messages are lost: a sentence in the formula that fails must fail it.
    let found ← try withOptions withoutCollecting <| withSaveInfoContext do
      let some formula := formula? | throwError "not a formula"
      let stated ← instantiateMVars
        (← Term.withSynthesize (Term.withoutErrToSorry (Term.elabType formula)))
      parts.findIdxM? fun part => withoutModifyingState (isDefEq part.proposition stated)
      catch _ => pure none
    -- What was recorded of a formula that names a part stays, for the checks of the text's names.
    saved.restore (restoreInfo := found.isNone)
    let some i := found
      | if namesInductionPart descriptor then throwErrorAt heading (inductionPartMessage descriptor)
        throwErrorAt heading "this heading names no part of the obligation: `{descriptor}`"
    return i

/-- Check that every part occurs exactly once, before elaborating any block. -/
def partition (headings : Array Syntax) (parts : Array Part) : TermElabM (Array (Array Nat)) := do
  let groups ← headings.mapM (select · parts)
  let mut seen : Array Nat := #[]
  for (group, heading) in groups.zip headings do
    if group.isEmpty then throwErrorAt heading "this heading names no part of the obligation"
    for i in group do
      if seen.contains i then throwErrorAt heading "part `{parts[i]!.names[0]!}` is named twice"
      seen := seen.push i
  for (part, i) in parts.zipIdx do
    unless seen.contains i do
      throwErrorAt headings.back! "part `{part.names[0]!}` is never named"
  return groups

def groupType (parts : Array Part) (indices : Array Nat) : Expr :=
  Labels.conjunction (indices.map (parts[·]!.proposition))

/-- The introduction function for the partition's conjunction, allowing groups and order to
differ from the introduction rule's order without changing premise identities. -/
def groupedIntroduction (obligation : Obligation) (groups : Array (Array Nat)) : MetaM Expr := do
  let conjunction := Labels.conjunction (groups.map (groupType obligation.parts))
  withLocalDeclD `parts conjunction fun all => do
    let mut supplied : Array (Option Expr) := obligation.parts.map fun _ => none
    for (group, i) in groups.zipIdx do
      let proof ← projection all groups.size i
      for (index, j) in group.zipIdx do
        supplied := supplied.set! index (some (← projection proof group.size j))
    mkLambdaFVars #[all] (mkAppN obligation.introduce (supplied.map (·.get!)))

/-- `Base case` and `Inductive step`, headings of their own, are no longer forms of ArtaReader: each is refused with the part heading to write, inside the proof after
the sentence that states the induction. the development tool --check forms` writes the heading's
words; the induction's sentence and the indentation are a person's. -/
def refuseInductionHeadings (blocks : Array Syntax) : MetaM Unit := do
  for block in blocks do
    let heading := block[0]
    let word := heading[0].getAtomVal
    unless word == "Base" || word == "Inductive" do continue
    let written := if word == "Base" then "Base case" else "Inductive step"
    let part := if word == "Base" then "the base case" else "the inductive step"
    throwErrorAt heading m!"`{written}` is no longer a form of ArtaReader, a heading of its own: \
      write `Proof of {part}`, a case of the induction the proof states, inside the proof after \
      `We use induction on n`"

def elaborate : Tactic := fun stx => withMainContext do
  refuseInductionHeadings stx[0].getArgs
  let target ← getMainTarget
  let some obligation ← obligation? target stx
    | -- An induction's part names no declared part: say where it goes.
      for block in stx[0].getArgs do
        if let some descriptor := (descriptors block[0]).find? namesInductionPart then
          throwErrorAt block[0] (inductionPartMessage descriptor)
      throwErrorAt stx "this heading names no part of the obligation: no parts are declared"
  let blocks := stx[0].getArgs
  let goal ← getMainGoal
  let groups ← Labels.withScope { goals := [goal] } <|
    partition (blocks.map (·[0])) obligation.parts
  let outside := (← getGoals).tail
  let targets := if blocks.size == 1 then #[target] else groups.map (groupType obligation.parts)
  let aggregate := Labels.conjunction targets
  let root ← mkFreshExprSyntheticOpaqueMVar aggregate
  if blocks.size == 1 then goal.assign root
  else goal.assign (mkApp4 (mkConst ``Rule.asConjunction) target aggregate
    (← groupedIntroduction obligation groups) root)
  let mut remaining := root.mvarId!
  for (block, i) in blocks.zipIdx do
    setGoals [remaining]
    aimAtExpression block[0] targets[i]!
    let goals ← getGoals
    let some body := goals.head? | throwErrorAt block[0] "the heading opened no aim"
    let next? := goals[1]?
    setGoals [body]
    evalTactic block[1]
    unless (← getUnsolvedGoals).isEmpty do
      throwErrorAt block[0] "this block does not prove every part its heading names"
    if let some next := next? then remaining := next
  setGoals outside

initialize tacticElabAttribute.addBuiltin ``Arta.ProofParts.blocks ``elaborate elaborate

end Arta.ProofParts

module
import FixtureView
import RuleFixtures
import all ArtaEngine.Rules.Reading
import ArtaEngine.Rules.Brackets
import ArtaEngine.Rules.Derivation
import ArtaEngine.Closer.Prepare
import all ArtaEngine.Rules.Reason
import all ArtaEngine.Core.Term
import all ArtaEngine.Core.Types

open ArtaEngine.Core ArtaEngine.Rules ArtaEngine.Closer

private def interface : Frozen := ⟨.ofList ([
  (`P, {name := `P, arity := 0}), (`Q, {name := `Q, arity := 0}),
  (`Result, {name := `Result, arity := 0}), (`Data, {name := `Data, arity := 0}),
  (`equation, {name := `equation, arity := 0})] : List (_ × Header)), none⟩
private abbrev Term := Tm interface 0

private def inferLocal {s : Scope} (ctx : Ctx interface 0 s) (e : Term s) : Work (Term s) := do
  let .var atPos ← e.view | refuse "fixture expects a local"
  match ← ctx.lookup atPos with
  | .assumption _ ty | .definition _ ty _ => return ty

private inductive Tree (s : Scope) (m : Mode) where
  | overloaded {x y : BinderId} (first : At x s) (second : At y s)
  | atom {x : BinderId} (pos : At x s)

private def fixture : Reader interface 0 where
  Tree := Tree
  Origins := fun _ => Nat
  fixed := fun {_} ctx {_} tree expected => do
    let term ← match tree with
      | .atom pos => Tm.build (.var pos)
      | .overloaded a b => do
        let x ← Tm.build (.var a)
        if let some ty := expected then
          if ← ty.same .kernel (← inferLocal ctx x) then pure x else Tm.build (.var b)
        else pure x
    return ⟨.supplied term, ← inferLocal ctx term, 17⟩
  formation := fun _ => ⟨fun domain cls value => do
    let .const g _ ← domain.view | refuse "unknown fixture domain"
    match cls, value with
    | .proposition, none => if [`P, `Q].contains g.header.name then return
    | .proposition, some proof =>
      if let .const h _ ← proof.view then
        if g.header.name == `P && h.header.name == `Result then return
    | .data (.succ .zero), none => if g.header.name == `Data then return
    | .data _, _ => pure ()
    refuse "incorrect fixture class or definition"⟩
  reduction := fun _ => .opaqueOnly
  converts := fun _ a b => a.same .kernel b
  infer := inferLocal
  typeAt := fun ctx e ty => do
    unless ← (← inferLocal ctx e).same .kernel ty do refuse "wrong fixture type"

private def expect (test : Work Bool) : IO Unit := do
  match Work.run 4096 test with
  | .ok (true, _) => pure ()
  | .ok (false, _) => throw (IO.userError "reading changed its term, type, origin or selection")
  | .refused why | .unavailable why => throw (IO.userError (reprStr why))

private def pId := BinderId.made `reading `suppose [0]
private def qId := BinderId.made `reading `suppose [1]
private def site := BinderId.made `reading `evident [2]
private abbrev ScopePQ := [qId, pId]
private def setup : Work (Ctx interface 0 ScopePQ) := do
  let base ← Ctx.empty
  let ps ← base.assume (fixture.formation base) pId {} (← Tm.global `P #[]) .proposition
  ps.assume (fixture.formation ps) qId {} (← Tm.global `Q #[]) .proposition

private def controls : Work Bool := do
  let ctx ← setup
  let p ← Tm.global `P #[]
  let q ← Tm.global `Q #[]
  let h ← Supplied.fact ctx site (.there .here)
  let j ← Supplied.fact ctx site .here
  let tree : Tree ScopePQ .raw := .overloaded (.there .here) .here
  let a ← readWritten fixture ctx tree none
  let b ← readWritten fixture ctx tree (some q)
  let c ← readWritten fixture ctx (Tree.atom (m := .stated) (.there .here)) (some p)
  let d ← readSuppliedAt fixture .raw h p
  let e ← readSuppliedInfer fixture .raw j
  let .written origin := b.origin
  let catalog := #[h, j]
  let .ok positions := (WireChoices.indices #[1, 0, 1]).decode catalog | refuse "catalog"
  let reads ← readEvident fixture j positions
  let #[⟨_, latest⟩, ⟨_, first⟩, ⟨_, second⟩] := reads | refuse "wrong read count"
  return (BEq.beq (α := Nat) origin 17) && (← a.term.same .exact h.term) && (← a.type.same .exact p) &&
    (← b.term.same .exact j.term) && (← b.type.same .exact q) && (← c.term.same .exact h.term) &&
    (← d.term.same .exact h.term) && (← e.type.same .exact q) &&
    (← latest.term.same .exact j.term) && (← first.term.same .exact h.term) && (← second.term.same .exact j.term)

private def bad : Work Unit := do
  let ctx ← setup
  let h ← Supplied.fact ctx site (.there .here)
  discard <| readSuppliedAt fixture .raw h (← Tm.global `Q #[])

private def language : Language interface 0 where
  classify := fun _ => pure .data
  inBase := fun _ => pure false
  equations := fun _ => pure #[]
  mark := fun _ _ => pure none

private def profile : Profile interface 0 := ⟨fixture, language, RuleFixtures.data interface 0⟩

/-- The overloaded tree names the newer local and reads as the older one without an
expectation. A bracket cites what occurs in its reading (Definition Section 4), so only the older
local is cited. -/
private def occurrenceIndices : Work Bool := do
  let ctx ← setup
  let tree : Tree ScopePQ .raw := .overloaded (.there .here) .here
  let b ← readWritten fixture ctx tree none
  let .var (b := readId) _ ← b.term.view | refuse "expected the first local in the elaborated term"
  let bounds ← Citations.occurring language fixture ctx b.term
  return readId == pId && bounds.containsLocal (.there .here) && !bounds.containsLocal .here

/-- The two copies read as the older local, which is required once across both, even on
the reply path. A reply that returns the newer local misses exactly that requirement. -/
private def occurrenceCredit : Work Bool := do
  let ctx ← setup
  let goal ← Tm.global `P #[]
  let tree : Tree ScopePQ .raw := .overloaded (.there .here) .here
  let b ← Bracket.written (p := profile) (← readWritten fixture ctx tree none)
  let premises ← FixedPremises.ofBrackets #[b, b]
  let view := FixtureView.identity interface
  let request ← view.prepareRows #[] {ctx, goal, call := .brackets ⟨.rw, by decide⟩ premises}
  let missing (bvar : Nat) : Work (Array (Nat ⊕ Lean.Name)) := do
    let bytes := Frame.join (Frame.Reply.witness (κ := Array Nat) #[] ⟨1, 0⟩).encode
      #[s!"\{\"bvar\":{bvar},\"ie\":0}"]
    let (_, missing) ← request.withTerms .submitted site bytes 64 fun _ embed mode results J _ w => do
      let leaf ← w.rebase (Rebase.inclusion J interface) embed
      return (← ctx.close .value leaf, ← request.claim.missingCredit leaf mode results #[] .opaqueOnly)
    return missing
  let .var (b := actual) _ ← b.reading.term.view | return false
  return actual == pId && premises.terms.size == 2 && premises.facts == #[0] && premises.results.isEmpty &&
    (← missing 1) == #[] && (← missing 0) == #[.inl 0]

private def obligation (citeOther : Bool) : Work Bool := do
  let ctx ← setup
  let goal := Goal.supplied (← Tm.global `P #[])
  let tree : Tree ScopePQ .raw := .atom (.there .here)
  let reason : Reason interface ScopePQ :=
    { facts := #[if citeOther then ⟨qId, .here⟩ else ⟨pId, .there .here⟩], hence := true }
  let checked ← checkOJust profile ctx goal reason (fun g => do return ⟨.jTerm, ← checkJTerm profile ctx g tree⟩)
  let arg ← checkATerm profile ctx goal tree
  let component ← checkAComponentTerm profile ctx goal tree
  let h ← Tm.build (.var (.there (.here (x := pId) (s := [])) : At pId ScopePQ))
  return (← checked.value.same .exact h) && (← arg.value.same .exact h) && (← component.value.same .exact h)

private def ok {α : Type} (act : Work α) (fuel := 4096) : IO α := do
  match Work.run fuel act with
  | .ok (a, _) => return a
  | .refused why | .unavailable why => throw (IO.userError (reprStr why))

private def rejected {α : Type} (reason : String) (act : Work α) : IO Unit := do
  match Work.run 4096 act with
  | .refused ⟨actual⟩ => unless actual == reason do throw (IO.userError s!"expected {reason}, got {actual}")
  | _ => throw (IO.userError s!"expected refusal: {reason}")

private def boundary {α : Type} (label : String) (fuel : Nat) (act : Work α) : IO Unit := do
  let .ok (_, 0) := Work.run fuel act | throw (IO.userError s!"{label}: expected exactly {fuel} units")
  let .unavailable .exhausted := Work.run (fuel - 1) act | throw (IO.userError s!"{label}: failed exhaustion")
  IO.println s!"PASS {label}: accepted at {fuel}, exhausted at {fuel - 1}"

private def reasonControls : IO Unit := do
  let empty ← ok (Ctx.empty (I := interface) (u := 0))
  let p ← ok (Tm.global (I := interface) (u := 0) (s := []) `P #[])
  let letId := BinderId.made `reason `letDef []
  let dataId := BinderId.made `reason `letVar []
  let eqId := BinderId.made `reason `equation []
  let dataTerm ← ok (Tm.global (I := interface) (u := 0) (s := []) `Data #[])
  let resultTerm ← ok (Tm.global (I := interface) (u := 0) (s := []) `Result #[])
  let dataCtx ← ok (empty.assume (fixture.formation empty) dataId {} dataTerm (.data (.succ .zero)))
  let defCtx ← ok (empty.define (fixture.formation empty) letId `d false p resultTerm .proposition)
  let eqCtx ← ok (defCtx.assume (fixture.formation defCtx) eqId {} (← ok (p.weaken letId)) .proposition)
  rejected "the selected premise is not an undefined fact" (Supplied.fact dataCtx site .here)
  rejected "the selected premise is not an undefined fact" (Supplied.fact defCtx site .here)
  let supplied ← ok (Supplied.fact eqCtx site .here)
  let wrong : Reader interface 0 := {fixture with infer := fun _ _ => Tm.global `Q #[]}
  rejected "wrong fixture type" (readSuppliedInfer wrong .raw supplied)
  let result ← ok (interface.resolve `Result)
  let data ← ok (interface.resolve `Data)
  let eqn ← ok (interface.resolve `equation)
  let lang : Language interface 0 := {language with
    classify := fun g => pure (if g.header.name == `Result then .result else .data)
    equations := fun g => pure (if g.header.name == `Data then #[eqn] else #[])
    mark := fun _ ref => pure (if ref.id == eqId then some letId else none)}
  let eqTerm ← ok (Tm.global (I := interface) (u := 0) (s := []) `equation #[])
  ok (lang.met fixture empty {citations := #[.result result]} resultTerm)
  rejected "the cited result Result does not occur in the proof as a result"
    (lang.met fixture empty {citations := #[.result result]} dataTerm)
  rejected "the cited result Data does not occur in the proof as a result"
    (lang.met fixture empty {citations := #[.result data]} dataTerm)
  rejected "Result is not data" (lang.met fixture empty {citations := #[.data result]} resultTerm)
  ok (lang.met fixture empty {citations := #[.data data]} dataTerm)
  ok (lang.met fixture empty {citations := #[.data data]} eqTerm)
  rejected "the cited data Data and its equations are absent" (lang.met fixture empty {citations := #[.data data]} resultTerm)
  let localData ← ok (Tm.build (I := interface) (u := 0) (.var (.here (x := dataId) (s := []))))
  rejected "the cited local is not an undefined fact" (lang.met fixture dataCtx {facts := #[⟨dataId, .here⟩]} localData)
  rejected "Hence requires a fact in the proof" (lang.met fixture dataCtx {hence := true} localData)
  let localDef ← ok (Tm.build (I := interface) (u := 0) (.var (.here (x := letId) (s := []))))
  ok (lang.met fixture defCtx {citations := #[.definition ⟨letId, .here⟩]} localDef)
  ok (lang.met fixture eqCtx {citations := #[.definition ⟨letId, .there .here⟩], hence := true} supplied.term)
  rejected "the cited local is not a definition"
    (lang.met fixture eqCtx {citations := #[.definition ⟨eqId, .here⟩]} supplied.term)
  rejected "the cited definition and its marked equations are absent"
    (language.met fixture eqCtx {citations := #[.definition ⟨letId, .there .here⟩]} supplied.term)
  -- The fixture operations below cost zero. The engine views the term once to read its uses and
  -- classifies each occurrence twice, once among the explicit places and once among the rest.
  -- The loops under test debit the rest.
  boundary "credited global, data citation and registered equation" (1 + 2 + 3)
    (lang.met fixture empty {citations := #[.data data]} eqTerm)
  let .ok (_, left) := Work.run 256 (eqCtx.lookup .here) | throw (IO.userError "failed to cost the context lookup")
  -- The engine views the term once and looks the occurrence up in each of its two classifications.
  -- Core then looks up the occurrence and the demanded fact.
  boundary "credited local and demanded fact" (1 + 2 * (1 + (256 - left)) + 2 * (256 - left) + 2)
    (lang.met fixture eqCtx {facts := #[⟨eqId, .here⟩], hence := true} supplied.term)
  let free : Reader interface 0 := {fixture with infer := fun _ term => pure term, typeAt := fun _ _ _ => pure ()}
  let catalog := #[supplied, supplied]
  let .ok selection := (WireChoices.indices #[1, 0, 1]).decode catalog | throw (IO.userError "fixture indices")
  boundary "latest premise plus two distinct catalog positions" 3 (readEvident free supplied selection)
  IO.println "PASS supplied roles and inferred typing, result/data/definition citations and Hence"

public def main : IO Unit := do
  reasonControls
  expect (obligation false)
  rejected "the cited fact does not occur in the proof" (obligation true)
  IO.println "PASS O-Just tests the actual J-Term child; A-Term and A-ComponentTerm keep their own rule tags"
  expect occurrenceIndices
  expect occurrenceCredit
  IO.println "PASS a bracket cites the local that occurs in its reading, not the one its tree names"
  IO.println "PASS the prepared reply requires that local once across two brackets"
  expect controls
  rejected "wrong fixture type" bad
  let .unavailable .exhausted := Work.run 1 controls
    | throw (IO.userError "insufficient fuel did not give no verdict")
  IO.println "PASS all three reading judgments, original written and supplied inputs, canonical supplied brackets"

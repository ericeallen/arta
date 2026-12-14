import ArtaReader.Parser

open ArtaReader

private def insertedOrigins : Read Bool := do
  let s ← Insertion.insert "α\n β" [(⟨0, 6⟩, 1), (⟨0, 2⟩, 2), (⟨4, 6⟩, 1)]
  return s.text == "(((α))\n (β))" && (← s.original s.text.utf8ByteSize) == 6

#guard insertedOrigins.toOption == some true

private def checkFixed (text : String) : Search Nat := do
  let Γ := [`f, `g, `x, `y, `S, `P, `Q, `R].map fun n => ({name := n} : Binder)
  let scope : Scope := {activeScopes := [`BigOperators]}
  let r ← parseReading scope Γ text .empty
  unless Insertion.separated .empty r.tokens do throw "expected separated productions"
  checkOperandInsertions scope Γ text .empty r
  return 3 ^ (r.nodes.map (·.span)).eraseDups.length

-- The two lexical roles, two parser trials and one closing delimiter share a counter.
private def tight (text : String) := parse {} [{name := `P}, {name := `Q}] text
#guard Search.evaluate (tight "P∧(Q)") 4 matches .error .exhausted
#guard Search.evaluate (tight "P∧(Q)") 5 matches .ok ⟨.binary .and (.var _) (.var _), _⟩
#guard Search.evaluate (tight "P∧(U)") 3 matches .error .exhausted
#guard Search.evaluate (tight "P∧(U)") 4 matches .error (.grammar _)

-- Four insertion visits, two spelling blocks, then two parser trials with three closing delimiters in total.
private def groupedAtom := Insertion.every "P" [⟨0, 1⟩] fun s => discard (tight s.text)
#guard Search.evaluate groupedAtom 10 matches .error .exhausted
#guard Search.evaluate groupedAtom 11 matches .ok ()

-- The first nonempty spelling costs two blocks, including its new pair.
-- At four units even an invalid interval must exhaust before insert checks it.
#guard Search.evaluate (Insertion.every "123456789012345" [⟨0,16⟩] fun _ => pure ()) 4
  matches .error .exhausted
#guard Search.evaluate (Insertion.every "123456789012345" [⟨0,16⟩] fun _ => pure ()) 5
  matches .error (.grammar "invalid written operand interval")

-- Two gaps give seven mask visits, after admission's own charge for the row. The tightest mask has two
-- lexical roles.
private def binaryRow : BookRow :=
  let pattern := Pattern.pieces [.field .term, .literal "◇" .binary, .field .term]
  ⟨`Book.join, pattern, .fixed .addition, .priorField 0 (List.finRange pattern.arity)⟩
private def admit := BookTable.empty.declare binaryRow ⟨0, 5⟩ [] []
private def admission : Nat := Id.run do
  let some base := Admission.fixedAdmitted.get | return 0
  let some (_, left) := (Admission.declare base binaryRow.owner ⟨0, 5⟩ binaryRow.pattern binaryRow.group).run
    Search.defaultFuel | return 0
  return Search.defaultFuel - left
#guard admission > 0
#guard FormulaRead.result admit (admission + 8) matches .error (.noVerdict "notation search budget exhausted")
#guard (FormulaRead.result admit (admission + 9)).toOption.any fun t => t.spacings.toList == [[[false, false], [true, true]]]

-- The two children point to the same branch. Decoding still visits seven occurrences.
private def decodeShared : Search (Term []) :=
  let leaf := Lean.Expr.sort .zero
  let branch := Lean.Expr.app leaf leaf
  liftM (Term.fromWire [] (.app branch branch))

#guard Search.evaluate decodeShared 6 matches .error .exhausted
#guard Search.evaluate decodeShared 7 matches .ok (.app (.app ..) (.app ..))

-- Both snapshot entries and the parser draw on the same allowance.
private def snapshotAndParse : Search Unit := do
  let localA : CapturedLocal := ⟨`A, .sort .zero, none, .default, true, none⟩
  let ⟨Γ, c, _⟩ ← Context.fromSnapshot {} {} `fresh [localA, {localA with name := `B}]
  discard <| parse c.scope Γ "B"

#guard Search.evaluate snapshotAndParse 2 matches .error .exhausted
#guard Search.evaluate snapshotAndParse 3 matches .ok ()

/-- Compare the structural argument for fixed productions with every concrete
insertion. These include calls, tuples, multiline trivia and nested bar roles. -/
def main : IO Unit := do
  for text in ["f(x,y)", "f((x,y))", "g f(x)", "(g f)(x)", "P ∧ Q ∨ R", "‖‖x‖‖", "x +\n y",
               "fun z ↦ f z", "∑ k ∈ S, f k", "x ⋅ ∑ k ∈ S, f k"] do
    let n ← IO.ofExcept ((Search.evaluate (checkFixed text)).mapError reprStr)
    IO.println s!"{n} insertion choices passed on {text}"

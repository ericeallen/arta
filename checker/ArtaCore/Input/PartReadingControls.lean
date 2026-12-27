import ArtaCore.Input.ParserRun

/-! Two readings that the parser took from Lean or from text instead of from the reader.

* A part heading `Proof that φ` is `stated`, so its formula is
  read by the reader's `readStated`, not by Lean's elaborator after a syntactic screen. With `op`
  resolving to `Foo.op : Bool → ℕ` in the signature and to `Bar.op : ℕ → ℕ` outside it, Lean's
  overload resolution read `op Nat.zero = Nat.zero` with `Bar.op`, convertible to the part
  `(0 : ℕ) = 0`; the reader refuses it.
* `This is a contradiction` after `We have a ≠ b` with the heading's unnamed `a = b`: the
  partner is the complement the parser's matching uses (`a ≠ b` negates `a = b`), not the text
  `¬ (a ≠ b)`.
* Controls: `Proof that (0 : ℕ) = 0`, and the contradiction written `¬ (a = b)`.
* A number with a bare point in a part heading, `Proof that keep 0 1. = 0`: the heading is kept as
  written and read later, so its number is refused there, as a sentence's is, in a message that quotes
  the heading. So is a number in a sentence that the heading's formula holds,
  `keepProp <| by Then True := mkTrue 0 1.`: such a heading is not one that names no part. -/
namespace ArtaCore.Input.PartReadingControls
open Lean Meta Elab Term Command

namespace Foo
def op (_ : Bool) : Nat := 0
end Foo
namespace Bar
def op (n : Nat) : Nat := n
end Bar

/-- Point fixtures: a type whose literals are decimals, and a value from one it ignores. -/
structure Decimal where
instance decimalLiteral : OfScientific Decimal where ofScientific _ _ _ := {}
def keep (value : Nat) (_ : Decimal) : Nat := value
def keepProp (_ : True) : Prop := 0 = 0
theorem mkTrue (_ : Nat) (_ : Decimal) : True := trivial

private def compose (_ : Name) (ctx : Telescope) (facts : Array Expr) (goal : Expr) : TermElabM Expr :=
  withLCtx ctx #[] do
    let some first := facts[0]? | mkEqRefl (← whnf goal).getAppArgs[1]!
    (facts.extract 1 facts.size).foldlM (fun chain fact => mkEqTrans chain fact) first

/-- The runners' pipeline on `source`, as `ClauseReadingControls.checkText` runs it. -/
private def checkText (refusal : Option String) (label : String) (interface : Interface)
    (source : String) (goal : Expr) (frozen : Telescope := {}) : TermElabM Unit := do
  let saved ← Term.saveState
  let failure ← try
      let ctx ← try Parser.headingTelescope interface (← Parser.parseStatement source) frozen
        catch _ => pure frozen
      withLCtx ctx #[] <| withNewLocalInstances (ctx.foldl (init := #[]) fun xs d => xs.push d.toExpr) 0 do
        Parser.verifyHeading interface (← Parser.parseStatement source) ctx goal
        let parsed ← Parser.parseProof source (some (interface, goal))
        let base : ArtaCore.Context := {
          interface, signature := interface.signature, telescope := ctx, leaves := #[], recordDerivation := true }
        let (_, supplied) ← (checkProof {base with producer := some compose} parsed.proof goal).run {}
        let leaves := supplied.generatedLeaves.map fun (path, term) => ({path, term} : Leaf)
        let frozenContext ← (produceContext {base with leaves} (fun c => checkProof c parsed.proof goal)).run' {}
        let result ← (checkProof frozenContext parsed.proof goal).run' {}
        let xs := ctx.foldl (init := #[]) fun values d => values.push d.toExpr
        let type := ctx.mkForall xs goal false
        let term := ctx.mkLambda xs result.term false
        match interface.ambient.addDeclCore 0 0 (.thmDecl {
            name := `ArtaCore.PartReadingEvidence, levelParams := [], type, value := term}) none with
        | .error e => throwError "kernel: {e.toMessageData {}}"
        | .ok _ => pure ()
        let (_, checked) ← (checkArtifact frozenContext parsed.proof goal type term).run {}
        Parser.validateParsedSurface interface ctx parsed checked.judgments
      pure none
    catch e => pure (some (← e.toMessageData.toString))
    finally saved.restore (restoreInfo := true)
  match refusal, failure with
  | none, none => logInfo m!"PART_READING_ACCEPTED/{label}"
  | some expected, some actual =>
    if actual.contains expected then logInfo m!"PART_READING_REFUSED/{label}: {expected}"
    else logError m!"{label}: expected {expected}, got {actual}"
  | none, some actual => logError m!"{label}: refused: {actual}"
  | some expected, none => logError m!"{label}: accepted, expected {expected}"

private def baseRoots : List Name := [``True, ``True.intro, ``trivial, ``False, ``False.elim, ``Eq,
  ``Eq.refl, ``rfl, ``Nat, ``OfNat.ofNat, ``instOfNatNat, ``ArtaCore.Rule.note, ``ArtaCore.Rule.suffices,
  ``Not, ``Ne, ``And, ``And.intro, ``Or, ``Eq.symm, ``Eq.trans, ``id, ``congrArg, ``absurd, ``of_not_not]

elab "#part_readings" : command => liftTermElabM do
  let i ← interfaceFromRoots (← getEnv) ((baseRoots ++ [``Foo.op, ``Bool, ``Bool.true, ``Nat.zero]).foldl (·.insert ·) {})
    #[{name := `trans, theory := #[]}] #[]
  let interface := {i with rawKinds := [`«term_=_», `«term_≠_», `«term¬_», `«termℕ»].foldl (·.insert ·) i.rawKinds}
  -- A part heading read by Lean through a constant outside the signature.
  let zeroEq ← mkEq (mkNatLit 0) (mkNatLit 0)
  let goal := mkAnd zeroEq (← mkEq (mkNatLit 1) (mkNatLit 1))
  let statement := "Theorem p4\n  the following hold:\n    (a) (0 : ℕ) = 0;\n    (b) (1 : ℕ) = 1\n"
  let second := "\n  Then (0 : ℕ) = 0 := Eq.refl 0\nProof of (b)\n  Then (1 : ℕ) = 1 := Eq.refl 1\n"
  checkText (some "stated read") "(1) `Proof that op Nat.zero = Nat.zero`, `op` outside the signature as Lean reads it" interface
    (statement ++ "Proof that op Nat.zero = Nat.zero" ++ second) goal
  checkText none "(1) control `Proof that (0 : ℕ) = 0`" interface
    (statement ++ "Proof that (0 : ℕ) = 0" ++ second) goal
  let decimals ← interfaceFromRoots (← getEnv) ((baseRoots ++
      [``keep, ``Decimal, ``decimalLiteral, ``OfScientific.ofScientific, ``Bool.true]).foldl (·.insert ·) {})
    #[{name := `trans, theory := #[]}] #[]
  let decimals := {decimals with rawKinds := interface.rawKinds.insert `scientific}
  let refused := "Delete the point, or write 1.0. In this heading: "
  for (number, refusal) in [("1.0", none), ("1.", some (refused ++ "keep 0 1. = 0"))] do
    checkText refusal s!"the number {number} in a part heading" decimals
      (statement ++ s!"Proof that keep 0 {number} = 0" ++ second) goal
  for (number, refusal) in [("1.0", "not one a book may write"),
      ("1.", refused ++ "keepProp <| by Then True := mkTrue 0 1.")] do
    checkText (some refusal) s!"the number {number} in a sentence in a part heading" decimals
      (statement ++ s!"Proof that keepProp <| by Then True := mkTrue 0 {number}" ++ second) goal
  let partEnd := "Proof of (a)\n  Then (0 : ℕ) = 0, completing the proof of "
  let otherPart := " := rfl\nProof of (b)\n  Then (1 : ℕ) = 1 := rfl\n"
  for label in ["(a)", "(b)", "(c)"] do
    checkText (if label == "(a)" then none else some "does not complete") s!"completing {label} in part a"
      interface (statement ++ partEnd ++ label ++ otherPart) goal
  checkText (some "does not complete") "completing a part in a theorem without parts" interface
    "Theorem noparts\n  Then 0 = 0\nProof\n  Then 0 = 0, completing the proof of (a) := rfl\n" zeroEq
  let complete := ", completing the proof of (a)"
  let secondPart := "Proof of (b)\n  Then (1 : ℕ) = 1 := rfl\n"
  let early := some "does not complete"
  let part (body : String) := statement ++ "Proof of (a)\n" ++ body ++ secondPart
  checkText early "inside a claim" interface
    (part s!"  We claim that 1 = 1\n    Then 1 = 1{complete} := rfl\n  Then 0 = 0 := congrArg (fun _ : Nat ↦ 0) this\n") goal
  let orElim : Eliminator := {name := ``Or.elim, cases := #[(`inl, 1), (`inr, 1)], positions := #[0, 1, 2, 5, 3, 4]}
  let branchRoots := (baseRoots ++ [``Classical.em, ``Or.elim, ``And.left, ``Iff, ``Iff.intro]).foldl (·.insert ·) {}
  let branches ← interfaceFromRoots (← getEnv) branchRoots #[] #[orElim]
  checkText early "before the next case" branches
    (part s!"  We consider the cases 0 = 0 and ¬(0 = 0)\n  Case 0 = 0\n    Then 0 = 0{complete} := this\n  Case ¬(0 = 0)\n    Then 0 = 0 := And.left (And.intro rfl this)\n") goal
  let iffGoal := mkAnd (mkApp2 (mkConst ``Iff) zeroEq zeroEq) (← mkEq (mkNatLit 1) (mkNatLit 1))
  let iffSource := statement.replace "(a) (0 : ℕ) = 0" "(a) (0 : ℕ) = 0 ↔ (0 : ℕ) = 0"
  let directions := iffSource ++ s!"Proof of (a)\n  First suppose (0 : ℕ) = 0\n    Then (0 : ℕ) = 0{complete} := this\n  Conversely, suppose (0 : ℕ) = 0\n    Then (0 : ℕ) = 0 := this\n" ++ secondPart
  checkText early "before the converse" branches directions iffGoal
  checkText none "both directions without an early completion" branches (directions.replace complete "") iffGoal
  checkText early "a grouped heading" interface
    (statement ++ s!"Proof of (a) and (b)\n  Then (0 = 0) ∧ (1 = 1){complete} := ⟨rfl, rfl⟩\n") goal
  let boolean ← mkAppM ``BEq.beq #[mkNatLit 0, mkNatLit 0]
  let compared ← mkEq boolean (mkConst ``Bool.true)
  let booleanBase ← interfaceFromRoots (← getEnv)
    ((baseRoots ++ compared.getUsedConstants.toList).foldl (·.insert ·) {}) #[{name := `trans, theory := #[]}] #[]
  let booleanInterface := {booleanBase with rawKinds := booleanBase.rawKinds.insert `«term_==_»}
  let booleanStatement := statement.replace "(a) (0 : ℕ) = 0" "(a) (0 == 0) = true"
  checkText (some "Boolean") "Boolean in the part heading" booleanInterface
    (booleanStatement ++ "Proof that 0 == 0" ++ second.replace "(0 : ℕ) = 0 := Eq.refl 0" "(0 == 0) = true := rfl")
    (mkAnd compared (← mkEq (mkNatLit 1) (mkNatLit 1)))
  -- the frozen theorem `∀ (a b : ℕ) (h : a = b) (k : a ≠ b), 0 = 1`.
  let nat := Lean.mkConst ``Nat
  let zeroEqOne ← mkEq (mkNatLit 0) (mkNatLit 1)
  let (ctx, _) ← (do
    let (c1, a) ← addVariable {} `a nat
    let (c2, b) ← addVariable c1 `b nat
    let (c3, _) ← addVariable c2 `h (← withLCtx c2 #[] <| mkEq a b)
    let (c4, _) ← addVariable c3 `k (← withLCtx c3 #[] <| mkAppM ``Ne #[a, b])
    return (c4, ()) : CheckM _).run' {}
  let heading := "  Let a, b ∈ ℕ\n  Suppose a = b\n  Suppose a ≠ b\n  Then 0 = 1\nProof\n"
  checkText none "`We have a ≠ b`, then `This is a contradiction`" interface
    ("Theorem unequal_terms\n" ++ heading ++ "  We have a ≠ b\n    := ‹a ≠ b›\n  This is a contradiction\n") zeroEqOne ctx
  checkText none "control `We have ¬ (a = b)`" interface
    ("Theorem negated_equation\n" ++ heading ++ "  We have ¬ (a = b)\n    := ‹a ≠ b›\n  This is a contradiction\n") zeroEqOne ctx

-- `op` is read where both namespaces are open, as a book that opens them reads it.
open Foo Bar in
#part_readings

end ArtaCore.Input.PartReadingControls

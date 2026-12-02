import Arta.Outline

/-! Boundary checks for the distinction between source positions, literal host
subterms, and the named premise terms recovered at outline positions. -/
namespace Arta.OutlineRegression
open Arta Term Telescope OutlineEmbedding OutlineSubterm Outline

private def namedPair : Term := .app (.free 31) (.free 32)

private def nestedLambdas : TermContext :=
  .lamBody 31 .prop (.lamBody 32 (.free 31) .hole)

/-- A literal subterm under two binders has indices, and naming the binders
recovers the original premise. The inner annotation sees only the outer binder. -/
theorem nested_binders :
    rawAt (nestedLambdas.fill namedPair) [.lamBody, .lamBody] =
      some (.app (.bound 1) (.bound 0)) ∧
    (rawAt (nestedLambdas.fill namedPair) [.lamBody, .lamBody]).map
      (openNames [31, 32]) = some namedPair ∧
    rawAt (nestedLambdas.fill namedPair) [.lamBody, .lamDomain] = some (.bound 0) := by
  decide

private def definingContext : TermContext :=
  .letBody 31 .prop (.const 70 [])
    (.appRight (Term.apps Builtin.note.term
      [Builtin.eqTerm 0 .prop (.free 31) (.const 70 []), .prop,
        Term.apps (Builtin.refl.term [0]) [.prop, .free 31]])
      (.lamBody 32 (Builtin.eqTerm 0 .prop (.free 31) (.const 70 [])) .hole))

/-- LetDef puts a definition before its marked equation fact. Its literal body
closes both names, while marks affect neither binder syntax nor reopening. -/
theorem definition_and_equation :
    path definingContext = [.letBody, .appArgument, .lamBody] ∧
    definingContext.binders = eraseMarks
      ((Telescope.define [] 31 .prop (.const 70 [])).mark 32 31
        (Builtin.eqTerm 0 .prop (.free 31) (.const 70 []))) ∧
    rawAt (definingContext.fill namedPair) [.letBody, .appArgument, .lamBody] =
      some (.app (.bound 1) (.bound 0)) ∧
    (rawAt (definingContext.fill namedPair) [.letBody, .appArgument, .lamBody]).map
      (openNames [31, 32]) = some namedPair := by
  decide

private def splitBinders : Telescope :=
  [⟨31, .prop, none, none⟩, ⟨32, .prop, none, none⟩, ⟨33, .prop, none, none⟩]

private def splitProofs : List Term := [.free 80, .free 81, namedPair]

private def thirdSplitContext : TermContext :=
  notesContext .prop (.const 90 []) splitBinders splitProofs 2

private def splitAssembly : Term :=
  Term.apps Builtin.note.term [.prop, .prop, .free 80,
    Term.lambda 31 .prop (Term.apps Builtin.note.term [.prop, .prop, .free 81,
      Term.lambda 32 .prop (Term.apps Builtin.note.term [.prop, .prop, namedPair,
        Term.lambda 33 .prop (.const 90 [])])])]

/-- The third Split proof is enclosed by precisely the first two labels;
the label being proved is outside its own proof's scope. -/
theorem split_preceding_labels :
    thirdSplitContext.binders.names = [31, 32] ∧
    path thirdSplitContext =
      [.appArgument, .lamBody, .appArgument, .lamBody, .appFunction, .appArgument] ∧
    thirdSplitContext.fill namedPair = splitAssembly ∧
    rawAt splitAssembly (path thirdSplitContext) =
      some (.app (.bound 1) (.bound 0)) ∧
    (notesContext .prop (.const 90 []) splitBinders splitProofs 0).binders = [] := by
  decide

/-- Equal Cases arguments retain distinct declaration positions. Selecting an
argument by its value would lose this distinction. -/
theorem equal_arguments_distinct_positions :
    path (appsAt (.const 90 []) [.free 80, .free 80] 0) = [.appFunction, .appArgument] ∧
    path (appsAt (.const 90 []) [.free 80, .free 80] 1) = [.appArgument] ∧
    path (appsAt (.const 90 []) [.free 80, .free 80] 0) ≠
      path (appsAt (.const 90 []) [.free 80, .free 80] 1) ∧
    rawAt (Term.apps (.const 90 []) [.free 80, .free 80]) [.appFunction, .appArgument] =
      some (.free 80) ∧
    rawAt (Term.apps (.const 90 []) [.free 80, .free 80]) [.appArgument] = some (.free 80) := by
  decide

/-- Show's slot and its O-Block child are distinct source positions with the
same literal term position, without assuming a soundness proof or a host model. -/
theorem show_block_identity_positions
    (r : Reading H L Sg U Γ true φ (some .prop) F) (eq : H.equal Sg U Γ F G)
    (p : Derivation H L Sg U ⟨Γ, .proof proof, F, e⟩) (met : L.met Sg U Γ R e) :
    let root : Node H L Sg U := ⟨_, .Show r eq (.O_Block p met)⟩
    let slot := Position.down (Position.root (root := root)) ()
    let block := Position.down slot ()
    slot.path = [.slot] ∧ block.path = [.slot, .block] ∧
      «at» slot = [] ∧ «at» block = [] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end Arta.OutlineRegression

module
public import ArtaReader.RowSource
public import ArtaReader.RowOverlap

/-!
# Transactional Registration of Typeclass Attachments

Admits a manifest `Attachment` into an immutable `RowTable` in two transactional stages:
1. `Registration.shape` parses and mode/type-checks each relation, binder recipe (`BinderRecipe`),
   ordinary row, and canonical selection into a provisional `ShapedGroup`.
2. `RowTable.checkDeclaration` runs `Resolution.lookup` at every newly introduced ordinary head,
   every fresh and existing selection head, and every overlapping pair's `statedCommonKey`
   (`RowOverlap.lean`) before `Registration.publish` commits the group.

Also provides `RowTable.localCandidates`, which extracts candidate dictionaries from active local
binders (including applying local instance families to rigid coordinates and firing `BinderRecipe`
projections).
-/
public section
namespace ArtaReader.Canonical
open Lean RowAdmission RowSource

structure BinderRecipe where
  row : Ordinary
  structureBinder : Var row.binders

/-- The checked source of a formal recipe. Only actual, active structure
binders (or their application at a rigid coordinate) may supply the argument. -/
def BinderRecipe.apply (r : BinderRecipe) (ctx : Context Γ) (k : Key Γ) (value : Term Γ)
    (check : InputChecks Γ) : Check (Option (Candidate k)) := do
  if r.row.head.head != k.className then return none
  let t ← (ctx.typeOf value).mapError Error.refused
  let some s ← matchCheckedRowInputs r.row.params [(r.row.formals.lookup r.structureBinder).type] [t]
      [] [] (some (r.row.formals,ctx)) (sameInput := check.sameInput) | return none
  let some s := s.capture r.structureBinder value | throw (.refused "formal structure disagrees with its parameters")
  let apply := fun e => (s.apply e).mapError Error.refused
  let us ← r.row.head.independent.mapM (fun l => (s.level l).mapError Error.refused)
  unless (← check.key us (← r.row.head.inputs.mapM apply)) == k do return none
  return some {source := r.row.origin.source Γ, value := ← apply r.row.template,
               outputs := ← r.row.head.outputs.mapM apply,
               outputLevels := ← r.row.head.outputLevels.mapM fun l => (s.level l).mapError Error.refused}

/-- Immutable table of admitted ordinary rows, canonical selection rules, binder recipes, public
derivation names, visited anchors, and declared relations. -/
structure RowTable where
  ordinary : List (Admitted Ordinary) := []
  choices : List (Admitted Selection) := []
  binders : List BinderRecipe := []
  names : List (String × Path) := []
  anchors : List Anchor := []
  relations : List Relation := []

/-- Look up a local in the current telescope. A family supplies its value at
the rigid coordinate opened by the caller's guard. The original declaration
continues to own the result. -/
def RowTable.localCandidates (table : RowTable) (classes : Classes) (ctx : Context Γ)
    (k : Key Γ) (check : InputChecks Γ) : Check (List (Candidate k)) := do
  let mut candidates := []
  for i in List.finRange Γ.length do
    let d := ctx.lookup i
    if d.activeClass.isNone then continue
    let values ← match d.type with
      | .forallE _ dom _ _ => do
        let mut vs := []
        for coordinate in List.finRange i.val do
          let j : Var Γ := ⟨coordinate.val, Nat.lt_trans coordinate.isLt i.isLt⟩
          if (ctx.lookup j).coordinate && (ctx.lookup j).type == dom then
            vs := Term.app (.var i) (.var j) :: vs
        pure vs
      | _ => pure [.var i]
    for v in values do
      let type ← (ctx.typeOf v).mapError Error.refused
      let h ← (classes.head type).mapError Error.refused
      unless d.activeClass == some h.head do throw (.refused s!"class of active binder {i.val} changed")
      if h.head == k.className then
        if (← check.key h.independent h.inputs) == k then
          candidates := {source := .localBinder i, value := v, outputs := h.outputs,
                         outputLevels := h.outputLevels} :: candidates
      for recipe in table.binders do
        if let some c ← recipe.apply ctx k v check then candidates := c :: candidates
  return candidates

private inductive RegistrationHead where
  | ordinary (row : Ordinary)
  | choice (row : Selection)

private def RegistrationHead.stated (world : List Name → Resolution) (h : RegistrationHead) : Check StatedHead := do
  let (p,source) := match h with
    | .ordinary r => (r.toPattern, reprStr r.origin)
    | .choice r => (r.toPattern, toString r.owner)
  return ⟨p,source,← (world p.params).key p.formals p.head.head p.head.independent p.head.inputs⟩

private def StatedHead.checkAt (h : StatedHead) (w : Resolution) (fuel : Nat) : Check (Answer h.key) := do
  let p := h.pattern
  let some answer ← w.lookup fuel p.formals h.key (p.head.outputs.map .check)
    | throw (.refused s!"no ordinary candidate at {p.head.head}")
  return answer

/-- Check the new ordinary heads even if the author supplied no canonical
row. Earlier selections are still required to exist at their declared heads.
Only a newly declared displacement is subject to the fresh redundancy check. -/
def RowTable.checkDeclaration (t previous : RowTable) (fresh : List (Admitted Selection))
    (world : RowTable → List Name → Resolution) (fuel : Nat) : Check Unit := do
  let allChoices := t.choices ++ fresh
  let atCut := fun params => {world t params with inherited := allChoices}
  let introduced := t.ordinary.take (t.ordinary.length - previous.ordinary.length)
  let relevant := introduced.map (·.row.head.head) ++ fresh.map (·.row.head.head)
  let mut newHeads := []
  let mut oldHeads := []
  for ordinary in introduced do
    let r := ordinary.row
    let h ← (RegistrationHead.ordinary r).stated atCut
    let answer ← h.checkAt (atCut r.params) fuel
    unless answer.result.raw.any (·.source == r.origin.source h.pattern.binders) do
      throw (.refused s!"introduced row {repr r.origin} is absent at {h.key.className}")
    newHeads := h :: newHeads
  let checkChoice (r : Selection) (w : Resolution) := do
    let h ← (RegistrationHead.choice r).stated atCut
    let answer ← h.checkAt w fuel
    unless answer.result.choices.any (fun c => c.owner == r.owner &&
        c.selected == r.selected.terminal.source h.pattern.binders) do
      throw (.refused s!"the declared guards do not select {r.owner} at {h.key.className}")
    return h
  for (focus,i) in fresh.zipIdx do
    newHeads := (← checkChoice focus.row {atCut focus.row.params with
      fresh := [focus], inherited := t.choices ++ fresh.eraseIdx i}) :: newHeads
  for old in t.choices do
    let h ← checkChoice old.row (atCut old.row.params)
    if relevant.contains h.key.className then oldHeads := h :: oldHeads
  let checked := newHeads.length + oldHeads.length
  let ordinaryHeads ← (previous.ordinary.filter (fun r => relevant.contains r.row.head.head)).mapM fun r =>
    (RegistrationHead.ordinary r.row).stated atCut
  let stated := (newHeads ++ oldHeads ++ ordinaryHeads).zipIdx
  let mut needed : Std.HashSet Nat := {}
  for left in stated.take newHeads.length do
    for right in stated.drop (left.2 + 1) do
      if let some i ← statedCommonKey left right stated then needed := needed.insert i
  for (h,i) in stated.drop checked do
    if needed.contains i then
      let _ ← h.checkAt (atCut h.pattern.params) fuel

private def RowTable.bindName (table : RowTable) (n : String) (p : Path) : Check RowTable := do
  if table.names.any (·.1 == n) then throw (.refused s!"duplicate public derivation {n}")
  return {table with names := (n,p) :: table.names}

structure Registration where
  sigs : Signatures
  classes : Classes
  ranks : List Name
  /-- Names and checked templates visible here, including earlier items. -/
  scope : RowTable → Names
  owner : Name → Read Name
  /-- Ordinary providers from the declaration itself, including its checked
  parent projections. They enter together with its attached source rows. -/
  declarationRows : Anchor → Check (List Ordinary) := fun _ => pure []
  verifyType : ReflDecl → Check Unit
  /-- Compare the generated fieldless class and constructor to the admitted block. -/
  verifyRelation : Relation → Check Unit
  /-- Projections of the actual structure, or a constructor of a checked marker. -/
  permitsRecipe : BinderRecipe → Check Unit
  world : RowTable → List Name → Resolution

structure ShapedGroup where
  private mk ::
  provisional : RowTable
  fresh : List (Admitted Selection)

private def Registration.addOrdinary (r : Registration) (t : RowTable) (row : Ordinary) : Check RowTable := do
  if t.ordinary.any (·.row.origin == row.origin) then throw (.refused s!"duplicate row {repr row.origin}")
  return {t with ordinary := (← row.admitRow r.ranks r.verifyType) :: t.ordinary}

/-- Read and type an attachment. Its choices still have to be checked against
the complete provisional world before they may enter the published prefix. -/
def Registration.shape (r : Registration) (previous : RowTable) (a : Attachment) : Check ShapedGroup := do
  if previous.anchors.contains a.anchor then throw (.refused s!"anchor already visited: {a.anchor.declaration}")
  unless (← (r.owner a.anchor.declaration).mapError Error.refused) == a.anchor.chapter do
    throw (.refused s!"foreign anchor {a.anchor.declaration} in {a.anchor.chapter}")
  let mut t := previous
  for row in ← r.declarationRows a.anchor do
    let .book chapter name := row.origin | throw (.refused "a book declaration supplied a host row")
    unless chapter == a.anchor.chapter && (← (r.owner name).mapError Error.refused) == chapter do
      throw (.refused s!"foreign ordinary row {name} at {a.anchor.declaration}")
    t ← r.addOrdinary t row
  let mut fresh := []
  let mut group : Option BinderGroup := none
  for line in a.lines do
    let names := r.scope t
    if line.startsWith "relation " then
      let rel ← (relation names r.sigs a.anchor.declaration.getPrefix line).mapError Error.refused
      r.verifyRelation rel
      t := {t with relations := rel :: t.relations}
    else if line.startsWith "on binder " then
      if group.isSome then throw (.refused "nested formal recipe")
      group := some (← (binderGroup names r.sigs line).mapError Error.refused)
    else if line == "}" then
      if group.isNone then throw (.refused "unexpected end of formal recipe")
      group := none
    else
      match ← (readItem names r.classes r.sigs a.anchor line group).mapError Error.refused with
      | .derivation name path => t ← t.bindName name path
      | .selection row => fresh := (← row.checkPattern r.ranks) :: fresh
      | .ordinary name row =>
        if let some g := group then
          if h : g.structureBinder.val < row.binders.length then
            unless g.scope.binders == row.binders && row.guards.isEmpty do throw (.refused "invalid formal recipe telescope")
            let recipe : BinderRecipe := ⟨row, ⟨_,h⟩⟩
            r.permitsRecipe recipe
            r.verifyType (← (templateTyping row.formals row.params row.head.type row.template).mapError Error.refused)
            t := {t with binders := recipe :: t.binders}
          else throw (.refused "missing formal binder")
        else
          t ← r.addOrdinary t row
        t ← t.bindName name ⟨row.origin,[]⟩
  if group.isSome then throw (.refused "unterminated formal recipe")
  return ⟨t,fresh.reverse⟩

/-- Shapes an attachment and runs the complete declaration/overlap checks, returning the updated
`RowTable` only if every check succeeds. -/
def Registration.publish (r : Registration) (previous : RowTable) (a : Attachment) : Check RowTable := do
  try
    let ⟨t, fresh⟩ ← r.shape previous a
    t.checkDeclaration previous fresh r.world (r.ranks.length + 1)
    return {t with choices := previous.choices ++ fresh, anchors := a.anchor :: t.anchors}
  catch
    | .refused why => throw (.refused s!"{a.anchor.declaration}: {why}")
    | .noVerdict why => throw (.noVerdict s!"{a.anchor.declaration}: {why}")

end ArtaReader.Canonical

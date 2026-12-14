module
public import ArtaReader.Parser

/-!
# Grouped-Operand Round-Trip Verification (R4)

Verifies that admitting a `BookTable` neither hijacks built-in productions nor breaks book-row
round-tripping. Using fresh synthetic marks (`markName`), `checkFixedEntries` confirms built-in
forms parse identically under `table` and `.empty`, `checkGroupedRows` confirms each book row
recovers itself across its admitted spacing and outer-parenthesis masks, and a vocabulary check
rejects book phrase words that shadow visible names in `scope`. -/

public section
namespace ArtaReader
open Lean

/-- A mark must read as an ordinary variable and pass the binder check. Under
a range family's stem, `z₀` would read as a selection and conflict with the
stem. Only a family blocks a stem, so every index uses the first stem that no
family occupies, and each stem has more subscripts than occupied names. A
binder is one letter with decorations, which allows a hundred stems. -/
private def markName (Γ : Binders) (i : Nat) : Name := Id.run do
  let subscript (n : Nat) := (toString n).map (fun c => Char.ofNat (0x2080 + c.toNat - '0'.toNat))
  let free (id : Ident) := !Γ.any fun b => b.name == id.name || b.conflictsWithList id false
  let stems := ["", "′", "″", "‴"].flatMap fun primes => "zyxwvutsrqponmlkjihgfedcb".toList.map (String.singleton · ++ primes)
  for stem in stems do
    for k in [:Γ.length+1] do
      let n := Name.str .anonymous (stem ++ subscript (i*(Γ.length+1)+k))
      if (writtenSpelling? n).any free then return n
  return .anonymous

private def marks (tree : Formula lib t Γ) (ordinal : Nat) : Bool :=
  match tree with | .var v => v.val.val == ordinal | _ => false

private def represents (tree : Formula lib t Γ) (owner : Name) (names : List Name) (binder : Option Name) : Bool :=
  match tree with
  | .book row _ _ fields =>
    let r := t.rows.get row
    binder.isNone && r.owner == owner && r.pattern.arity == names.length &&
      (List.finRange r.pattern.arity).all fun i => marks (fields i) i.val
  | .generator row _ _ k _ sources index body =>
    (t.rows.get row).owner == owner && binder == some index.name && names.length == k.count + 1 &&
      (List.finRange k.count).all (fun i => marks (sources i) i.val) && marks body (k.count + 1)
  | _ => false

/-- Check a single token/gap representative. The normal parser does all
ownership and precedence checks. A mask with different lexical roles is
outside the declaration's admitted spellings. -/
private def checkMask (scope : Scope) (Γ : Binders) (t : BookTable) (owner : Name) (names : List Name) (binder : Option Name)
    (expected : List (String × TokenRole)) (raw : String) : Search Bool := do
  unless ← t.readsRoles raw expected do return false
  for spelling in [raw, "(" ++ raw ++ ")", "((" ++ raw ++ "))"] do
    match ← observing (parseReading scope Γ spelling t) with
    | .ok reading => unless represents reading.formula owner names binder do throw s!"R4: a competing production reads {spelling} at {owner}"
    | .error e => throw s!"R4 at {owner} on {spelling}: {e}"
  return true

private def checkFixedEntries (scope : Scope) (Γ : Binders) (table : BookTable) : Search Unit := do
  let x := markName Γ 0
  let y := markName Γ 1
  let f := markName Γ 2
  let names := [x, y, f].map fun n => ({name := n} : Binder)
  let outer := names ++ Γ.map (fun b => if b.name == `a then {b with name := .anonymous} else b)
  let check := fun bs text => do
    let expected ← parseReading scope bs text .empty
    let actual ← ExceptT.adapt (fun e => s!"R4 on fixed production {text}: {e}") (parseReading scope bs text table)
    unless expected.nodes == actual.nodes && expected.tokens == actual.tokens do
      throw s!"R4: a book row changes the fixed reading of {text}"
  let bound := {name := `a} :: outer
  for (a,b) in [(x.toString, y.toString), (s!"(({x}))", s!"(({y}))")] do
    for text in ["a", "(a)", "((a))", "Type*", "0", s!"a {b}", s!"{a} {b}", s!"{a}({b})", s!"{f}({a},{b})", s!"({a}, {b})",
        s!"({a},{b},{f})", s!"({a} : {b})", s!"{a} → {b}", s!"‖{a}‖", s!"⟨{a}⟩", s!"-{a}", s!"{a}²", s!"{a}⁻¹", s!"{a}²({b})"] do
      check bound text
    for op in hostInfix do check bound s!"{a} {op.token} {b}"
    for k in [`a, markName outer 0] do
      for text in [s!"∀ {k} : {a}, {b}", s!"∃ {k}, {b}", s!"fun {k} ↦ {b}"] do
        check outer text
      if scope.activeScopes.contains `BigOperators then
        for op in ["∑", "∏"] do check outer s!"{op} {k} ∈ {a}, {b}"

/-- Re-parse both the new row and every older row in the proposed union.
Ordinary tuple and grouping productions take part even in a term-only book. -/
def checkGroupedRows (scope : Scope) (Γ : Binders) (t : BookTable) : Search Unit := do
  for word in t.vocabulary do
    let id ← Lexicon.check .phraseWord word
    if (← id.findLocal Γ).isSome || !((Library.atScope scope).candidates scope id).isEmpty then
      throw s!"phrase word '{word}' conflicts with a visible name"
  checkFixedEntries scope Γ t
  for i in List.finRange t.rows.length do
    let r := t.rows.get i
    let names := (List.range r.pattern.arity).map (markName Γ)
    let operands := names.map fun n => ({name := n} : Binder)
    let markedScope := operands ++ Γ
    for grouped in [false, true] do
      let check := fun (context : Binders) (binder : Option Name) => do
        let items ← Representative.forPattern r.pattern names grouped (binder.getD .anonymous)
        let expected := items.flatMap (·.tokens)
        let mut hasSpacing := false
        for gaps in t.spacings[i] do
          if ← checkMask scope context t r.owner names binder expected (← Representative.spelling items gaps) then
            hasSpacing := true
        unless hasSpacing do throw s!"R4: no admitted spacing at {r.owner}"
      match r.pattern with
      | .pieces _ =>
        -- Test a genuine data variable at the article's spelling, including
        -- declarations whose own context contains a proof with that name.
        let noArticle := Γ.map fun b => if b.name == `a then {b with name := .anonymous} else b
        check (operands ++ {name := `a} :: noArticle) none
        if t.words.contains "a" then check (operands ++ noArticle) none
      | .big .. =>
        for binder in [markName markedScope 0, `a] do
          -- The binder slot may contain the article's spelling. Preserve the
          -- telescope positions needed by a row declared inside a structure.
          let context := markedScope.map fun b => if b.name == binder then {b with name := .anonymous} else b
          check context (some binder)

end ArtaReader

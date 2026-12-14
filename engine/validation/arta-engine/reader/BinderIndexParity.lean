import ArtaReader.Parser
import ArtaReader.Tokens

/-! `ArtaReader.Term`'s binder index against the scans of the scope it replaced.

A seeded property test builds random scopes, with shadowed, hidden, anonymous and unwritable names,
range families, and manifest names in five scopes, indexes each (`ofBinders`, then `push` for its
newest binders), and compares every lookup and binder check with 87f91a125's functions, refusal texts
included; it fails unless every refusal text occurs. The old functions are copied here. The
adapters `Ident.findLocal` and `checkBinder` are a fresh index's operations by definition, which the
two examples below check, so the random cases compare the indexes themselves.
`nameWord?` and `publicSpelling?` are private to Term.lean, so their bodies are rebuilt from the
public `Tokens.oneWord` and `Lexicon.check`; the manifest scan reads `Library.manifestSpellings`,
the list it scanned. smoke.py runs this file. -/

open Lean ArtaReader

/-- The reader's ident, not Lean's syntax node of the same name. -/
abbrev RIdent := ArtaReader.Ident

/-- 87f91a125's `Ident.findLocal`. -/
def oldFindLocal (id : RIdent) (Γ : Binders) : Option (Var Γ) :=
  (List.finRange Γ.length).find? fun i => (Γ.get i).alias? == some id

/-- 87f91a125's `nameWord?`. -/
def oldNameWord? : Name → Option String
  | .str .anonymous spelling => if Tokens.oneWord spelling then some spelling else none
  | _ => none

/-- 87f91a125's `Library.conflictsWithStem`, over the list it scanned. -/
def oldConflictsWithStem (lib : Library) (scope : Scope) (stem : RIdent) : Bool :=
  (lib.manifestSpellings scope).any fun short =>
    (splitSubscript short).1 == stem.spelling && (Lexicon.check .publicName short).toOption.any
      (fun id => !(lib.candidates scope id).isEmpty)

def oldConflicts (Γ : Binders) (id : RIdent) (incomingIsList : Bool) : Bool :=
  Γ.any fun old => old.visible && old.conflictsWithList id incomingIsList

/-- 87f91a125's `checkBinder`. -/
def oldCheckBinder (scope : Scope) (Γ : Binders) (b : Binder) (requireFresh := false) : Read Unit := do
  unless b.visible && !b.name.isAnonymous do return
  let some word := oldNameWord? b.name | return
  if compactProduct? word matches .ok (some _) then throw "a compact product cannot be a binder name"
  let some id := (Lexicon.check .publicName word).toOption | return
  let text := id.spelling
  if (Lexicon.fixedSpellings.lookup text).isSome then throw s!"fixed name cannot be rebound: {text}"
  if requireFresh && (oldFindLocal id Γ).isSome then
    throw s!"formula binder already in scope: {text}"
  if oldConflicts Γ id b.rangeFamily then
    throw s!"binder conflicting with a list stem: {text}"
  if b.rangeFamily && oldConflictsWithStem (Library.atScope scope) scope id then
    throw s!"list stem conflicts with a manifest name: {text}"

structure Rng where
  state : UInt64

def Rng.next (r : Rng) (bound : Nat) : Rng × Nat :=
  let s := r.state * 6364136223846793005 + 1442695040888963407
  (⟨s⟩, (s >>> 33).toNat % bound)

def namePool : Array Name := #[
  .anonymous, `x, `y, `v, `w, `z, Name.mkSimple "x₁", Name.mkSimple "x₂", Name.mkSimple "y₁",
  Name.mkSimple "v₁", Name.mkSimple "w₁", Name.mkSimple "x₁₂", Name.mkSimple "x′", Name.mkSimple "x′₁",
  Name.mkSimple "ℕ", Name.mkSimple "x₁ + y₂", Name.mkSimple "a₁b₂", `x.y, .num .anonymous 3,
  Name.mkSimple "α", Name.mkSimple "Σ", `f, Name.mkSimple "vₙ", Name.mkSimple "v₀", `fun, `Type,
  Name.mkNum `x 1, Name.mkSimple "xx", Name.mkSimple "x₁₁"]

def spellingPool : List String :=
  ["x", "y", "v", "w", "z", "x₁", "x₂", "y₁", "v₁", "w₁", "x₁₂", "x′", "x′₁", "α", "Σ", "f", "vₙ", "v₀",
   "xx", "x₁₁", "ℕ", "x₁ + y₂", "a₁b₂", "q"]

/-- The lexicon's ident for each admitted spelling, and a raw ident for every spelling, including
ones no source can write, which no lookup may find. -/
def probes : List RIdent :=
  (spellingPool.filterMap (fun s => (Lexicon.check .publicName s).toOption) ++
    spellingPool.map ArtaEngine.Core.Ident.checked).eraseDups

example (id : RIdent) (Γ : Binders) : Ident.findLocal id Γ = (BinderIndex.ofBinders Γ).findLocal id := rfl

example (scope : Scope) (Γ : Binders) (b : Binder) (requireFresh : Bool) :
    checkBinder scope Γ b requireFresh = discard ((BinderIndex.ofBinders Γ).checkAndPush scope b requireFresh) :=
  rfl

def randomBinder (r : Rng) : Rng × Binder :=
  let (r, n) := r.next namePool.size
  let (r, vis) := r.next 5
  let (r, fam) := r.next 3
  let (r, role) := r.next 4
  (r, {name := namePool[n]!, visible := vis != 0, rangeFamily := fam == 0,
       role := if role == 0 then .proofLocal else .data})

def randomBinders (r : Rng) : Nat → Rng × Binders
  | 0 => (r, [])
  | k + 1 => let (r, b) := randomBinder r; let (r, bs) := randomBinders r k; (r, b :: bs)

/-- An index of `Γ`: `ofBinders` on all but its newest `pushed` binders, then `push` for each. -/
def buildPushed : (Γ : Binders) → (pushed : Nat) → BinderIndex Γ
  | Γ, 0 => BinderIndex.ofBinders Γ
  | [], _ + 1 => BinderIndex.ofBinders []
  | b :: Γ, s + 1 => (buildPushed Γ s).push b

def scopes : List Scope :=
  [{}, {namespaceName := `Book, chapterNames := Std.HashSet.ofList
          [`Book ++ Name.mkSimple "v₁", `Book ++ Name.mkSimple "x₂", `Book.y, `Book.w]},
   {site := .quotation},
   {opens := [.alias (Name.mkSimple "y₁") (`Book ++ Name.mkSimple "y₁"), .alias `w `Book.w]},
   {bindings := .captured (Std.HashMap.ofList
      [(Name.mkSimple "v₁", [`Book ++ Name.mkSimple "v₁"]), (`x, [`Book.x])])}]

/-- A lookup's position, or none when it fails, which the old lookup never did. -/
def position : Read (Option (Var Γ)) → Option (Option Nat)
  | .ok found => some (found.map (·.val))
  | .error _ => none

def sameOutcome : Read Unit → Read Unit → Bool
  | .ok (), .ok () => true
  | .error e, .error f => e == f
  | _, _ => false

/-- The first disagreement between an index of `Γ` and the old lookups, if any. -/
def lookupMismatch (Γ : Binders) (idx : BinderIndex Γ) : Option String :=
  probes.findSome? fun id =>
    let old := (oldFindLocal id Γ).map (·.val)
    if position (idx.findLocal id) != some old then some s!"findLocal {id} in {repr Γ}"
    else if idx.hasLocal id != old.isSome then some s!"hasLocal {id} in {repr Γ}"
    else if idx.conflictsWithList id false != oldConflicts Γ id false then some s!"conflictsWithList {id} false in {repr Γ}"
    else if idx.conflictsWithList id true != oldConflicts Γ id true then some s!"conflictsWithList {id} true in {repr Γ}"
    else none

/-- `checkAndPush`, with a supplied stem table and with its own, against the old `checkBinder`; then
the extended index against the old lookups on `b :: Γ`. The stem table decides only a refusal, so the
second call's outcome is compared and the extended index is read once. Returns the first disagreement
and the old refusal. -/
def checkMismatch (scope : Scope) (Γ : Binders) (idx : BinderIndex Γ) (b : Binder) (requireFresh : Bool) :
    Option String × Option String :=
  let old := oldCheckBinder scope Γ b requireFresh
  let stems := Thunk.pure ((Library.atScope scope).manifestStems scope)
  let bad := if !sameOutcome (discard (idx.checkAndPush scope b requireFresh)) old then
      some s!"checkAndPush with its own stem table, {repr b} in {repr Γ}"
    else match old, idx.checkAndPush scope b requireFresh stems with
      | .ok (), .ok next => (lookupMismatch (b :: Γ) next).map (s!"after {repr b}: " ++ ·)
      | .error e, .error f => if e == f then none else some s!"refusal {f}, not {e}, for {repr b} in {repr Γ}"
      | .ok (), .error f => some s!"refuses {repr b} in {repr Γ}: {f}"
      | .error e, .ok _ => some s!"admits {repr b} in {repr Γ}, which 87f91a125 refused: {e}"
  (bad, match old with | .error e => some e | .ok () => none)

def refusalKinds : List String :=
  ["a compact product cannot be a binder name", "fixed name cannot be rebound",
   "formula binder already in scope", "binder conflicting with a list stem",
   "list stem conflicts with a manifest name"]

def main (args : List String) : IO UInt32 := do
  let cases := (args.head?.bind String.toNat?).getD 4000
  let mut r : Rng := ⟨0x5eed427⟩
  let mut refusals : Std.HashMap String Nat := {}
  let mut hidden := 0
  let mut shadowed := 0
  for _ in [0:cases] do
    let (r1, len) := r.next 11
    let (r2, Γ) := randomBinders r1 len
    let (r3, pushed) := r2.next (len + 1)
    let (r4, b) := randomBinder r3
    let (r5, si) := r4.next scopes.length
    let (r6, requireFresh) := r5.next 2
    r := r6
    if Γ.any (!·.visible) then hidden := hidden + 1
    let spellings := Γ.filterMap (·.alias?)
    if spellings.eraseDups.length < spellings.length then shadowed := shadowed + 1
    let idx := buildPushed Γ pushed
    if let some why := lookupMismatch Γ idx <|> lookupMismatch Γ (BinderIndex.ofBinders Γ) then
      IO.eprintln s!"MISMATCH {why}"
      return 1
    let (bad, refused) := checkMismatch (scopes.getD si {}) Γ idx b (requireFresh == 1)
    if let some why := bad then
      IO.eprintln s!"MISMATCH {why}"
      return 1
    if let some e := refused then
      let kind := (refusalKinds.find? fun kind => e.startsWith kind).getD e
      refusals := refusals.insert kind (refusals.getD kind 0 + 1)
  if let some missing := refusalKinds.find? (!refusals.contains ·) then
    IO.eprintln s!"no case reached the refusal: {missing}"
    return 1
  let counts := ", ".intercalate (refusalKinds.map fun k => s!"{refusals.getD k 0}")
  IO.println s!"{cases} random scopes agree with 87f91a125's lookups and binder check ({probes.length} probes each, \
    {hidden} with hidden names, {shadowed} with a shadowed spelling; refusals by kind: {counts})."
  return 0

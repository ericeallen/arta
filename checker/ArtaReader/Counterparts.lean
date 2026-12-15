import Lean
import ArtaReader.Numbering
import ArtaReader.Libraries
import ArtaReader.Transcription

/-!
# A result's counterparts in the library

A book that transcribes a textbook proves results the library already proves, in its own
generality: Axler's 6.15, the Cauchy–Schwarz inequality, is Mathlib's `norm_inner_le_norm`. A
proof of an earlier result must not rest on the library's version of a later one, directly or
through a chunk theorem's proof, as `Arta.Almanac.InnerProduct.cauchy_schwarz :=
norm_inner_le_norm` would carry it (audit D4(a), I9). The book declares, in its namespace, the
library constants that state each result or generalize it, by the result's number:

    arta_counterparts 6.15 norm_inner_le_norm

A number is a place in the book, whether or not a declaration carries it: a result the book states
after 6.2 without a number of its own is declared at 6.2, so that 6.2 and the results before it
may not use its counterparts. The names are recorded as written, in full, since the module that
declares them need not import the library they name.

The check applies to a book that declares counterparts, which proves its results in numbered
order, as a textbook does. A paper states its main theorem as 1.1 and proves it last, so a book
that declares none is held only to Lean's declaration order. The check (`violations`) reads each
numbered theorem of such a book (`@[ref]`, or the number of a
`Theorem 6.15 …` heading), except a transcription, whose proof is the library's by design. It
refuses one whose proof reaches a counterpart of a result numbered the same or later, or the
book's own result so numbered: directly, through a theorem of the book that has no number, or
through a chunk theorem's proof. A numbered theorem it reaches is checked in its own right, so the
walk stops there; so does a counterpart, and a chunk theorem the book declares as one stands for
the result it states, its proof the library's (`arta_counterparts 4.4
Arta.Almanac.Complex.absolute_triangle`: the triangle inequality for ℂ, by `norm_add_le`, which
also states 6.17). `arta-lean check` runs it over a file, against the counterparts its imports
declare; `arta-lean dev citations` runs it over a whole book, where every chapter's are in scope.
Book order is a whole-book property: a chapter's build cannot see what a later chapter declares.
-/

namespace Arta.Counterparts

open Lean Meta Elab Command

/-- A book's declaration that the library constants `names` state its result `number`, or
generalize it. -/
structure Entry where
  /-- The book's namespace, where its numbers hold. -/
  book : Name
  number : String
  names : Array Name
  /-- The module that declares it. -/
  module : Name
  deriving Inhabited

initialize extension : SimplePersistentEnvExtension Entry (Array Entry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun modules => modules.foldl (init := #[]) (· ++ ·)
  }

/-- `arta_counterparts 6.15 C₁ C₂ …`: the library constants `Cᵢ` state the book's result 6.15,
or generalize it, so that no proof of 6.15 or of a result before it may use them. A directive, so a
keyword. -/
syntax (name := artaCounterparts)
  "arta_counterparts" ppSpace scientific (ppSpace colGt ident)+ : command

@[command_elab artaCounterparts] def elabCounterparts : CommandElab := fun stx => do
  let some number := stx[1].isLit? scientificLitKind
    | throwErrorAt stx[1] "a result's number is written as the book writes it, such as 6.15"
  let book ← getCurrNamespace
  if book.isAnonymous then
    throwError "declare a result's counterparts in the book's namespace, where its numbers hold"
  let names := stx[2].getArgs.map fun id => id.getId.replacePrefix `_root_ .anonymous
  modifyEnv (extension.addEntry · { book, number, names, module := (← getEnv).mainModule })

/-- The value of a roman numeral written in lowercase, `iv` as 4. -/
def romanValue : List Char → Nat
  | [] => 0
  | [c] => romanDigit c
  | c :: d :: rest =>
    if romanDigit c < romanDigit d then romanValue (d :: rest) - romanDigit c
    else romanDigit c + romanValue (d :: rest)
where
  romanDigit : Char → Nat
    | 'i' => 1 | 'v' => 5 | 'x' => 10 | 'l' => 50 | 'c' => 100 | 'd' => 500 | 'm' => 1000 | _ => 0

/-- A part label's place among its result's parts: a letter by its position, `b` as 2, and a
roman numeral of several letters by its value, `ii` as 2. -/
def partValue : List Char → Nat
  | [c] => c.toNat - 'a'.toNat + 1
  | label => romanValue label

/-- A book's number, `9.87`, as the parts it is ordered by, `[9, 87]`; a numbered part, `8.17(b)`,
comes after its result and its earlier parts, `[8, 17, 2]`. -/
def numberParts (number : String) : List Nat :=
  (number.splitOn ".").flatMap fun piece =>
    let digits := piece.toList.takeWhile Char.isDigit
    let base := (String.ofList digits).toNat?.getD 0
    match piece.toList.dropWhile Char.isDigit with
    | '(' :: label => [base, partValue (label.takeWhile (· != ')'))]
    | _ => [base]

/-- Whether the number `a` comes strictly before `b`. -/
def numberBefore : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => x < y || (x == y && numberBefore xs ys)

/-- What a numbered result's proof reaches that it must not. -/
structure Violation where
  result : Name
  number : String
  /-- The constant reached. -/
  reached : Name
  /-- The number of the result `reached` is, or is the library's version of. -/
  later : String
  /-- Whether `reached` is the library's version of `later`, not the book's result. -/
  counterpart : Bool
  /-- The theorem the proof reaches it through, if not directly, and the theorem whose proof names
  it, if that is another. -/
  through : Option Name
  holder : Option Name := none
  deriving Inhabited

/-- The violation as `arta-lean check` and `arta-lean dev citations` print it. -/
def Violation.text (v : Violation) : String :=
  let holder := match v.through, v.holder with
    | some through, some holder =>
      if through == holder then "" else s!" (in `{privateToUserName holder}`)"
    | _, _ => ""
  let through := v.through.map (s!", through `{privateToUserName ·}`{holder}") |>.getD ""
  if v.counterpart then
    s!"{v.number} `{privateToUserName v.result}` reaches `{v.reached}`, the library's version of \
      {v.later}{through}: a proof may use the library's version of a result only after the book \
      proves or states it"
  else
    s!"{v.number} `{privateToUserName v.result}` uses {v.later}, \
      `{privateToUserName v.reached}`{through}, which is not before it"

/-- Each result the books of `env` number, with its book and number. -/
def numbered (env : Environment) : NameMap (Name × String) :=
  (Numbering.extension.ext.getState env).scopedEntries.map.fold (init := {})
    fun found book entries => entries.foldl (init := found) fun found entry =>
      found.insert entry.name (book, entry.number)

/-- The constants `marked` picks out that the theorem `name` reaches, directly or through the
theorems `followed` admits, each with the theorem whose proof names it; each theorem's computed
once in the state. -/
partial def reach (env : Environment) (marked followed : Name → Bool) (name : Name) :
    StateM (NameMap (NameMap Name)) (NameMap Name) := do
  if let some found := (← get).find? name then return found
  let some (.thmInfo info) := env.find? name | return {}
  let mut found : NameMap Name := {}
  for used in info.value.getUsedConstants do
    if marked used && !found.contains used then found := found.insert used name
    if followed used then
      for (target, holder) in ← reach env marked followed used do
        unless found.contains target do found := found.insert target holder
  modify (·.insert name found)
  return found

/-- The counterpart check over the numbered theorems `inScope` admits (`ArtaReader.Counterparts`). -/
def violations (inScope : Name → Bool) : MetaM (Array Violation) := do
  let env ← getEnv
  let numbers := numbered env
  let entries := extension.getState env
  -- What a walk looks for: each counterpart, and each numbered result, with its book and number.
  let mut marks : NameMap (Array (Name × String × Bool)) := {}
  for entry in entries do
    for name in entry.names do
      marks := marks.insert name ((marks.getD name #[]).push (entry.book, entry.number, true))
  for (name, (book, number)) in numbers do
    marks := marks.insert name ((marks.getD name #[]).push (book, number, false))
  let transcriptions := (Transcription.extension.getState env).foldl (init := ({} : NameSet))
    fun found _ decls => decls.foldl (·.insert ·) found
  let kinds := Prerequisites.libraries.getState env
  let moduleOf (name : Name) : Name :=
    match env.getModuleIdxFor? name with
    | some index => env.header.moduleNames[index.toNat]!
    | none => env.mainModule
  -- A walk follows a theorem of a book or a chunk that the book neither numbers nor declares: a
  -- chunk theorem declared as the library's version of a result stands for that result.
  let followed (name : Name) : Bool :=
    !marks.contains name && (env.find? name matches some (.thmInfo _)) &&
      (kinds.find? (moduleOf name)).isSome
  let mut found := #[]
  let mut reached : NameMap (NameMap Name) := {}
  -- Number order is proof order only in a book that proves its results in numbered order, a
  -- textbook, which declares its counterparts; a paper states 1.1 first and proves it last, so a
  -- book that declares none is held only to Lean's declaration order.
  let ordered : NameSet := entries.foldl (init := {}) fun found entry => found.insert entry.book
  for (result, (book, number)) in numbers do
    unless inScope result do continue
    unless ordered.contains book do continue
    let some (.thmInfo info) := env.find? result | continue
    if transcriptions.contains result then continue
    let parts := numberParts number
    for used in info.value.getUsedConstants.qsort Name.lt do
      -- What the proof reaches by `used`: `used` itself, and through it what it reaches.
      let mut targets : Array (Name × Option Name × Option Name) := #[]
      if marks.contains used then targets := targets.push (used, none, none)
      if followed used then
        let (map, cache) := (reach env (marks.contains ·) followed used).run reached
        reached := cache
        targets := targets ++ ((map.toList.toArray.qsort (·.1.lt ·.1)).map fun (target, holder) =>
          (target, some used, some holder))
      for (target, through, holder) in targets do
        if target == result then continue
        for (markBook, later, counterpart) in marks.getD target #[] do
          unless markBook == book do continue
          unless numberBefore parts (numberParts later) || parts == numberParts later do continue
          let violation := { result, number, reached := target, later, counterpart, through, holder }
          unless found.any fun v => v.result == result && v.reached == target do
            found := found.push violation
  return found.qsort fun a b =>
    numberBefore (numberParts a.number) (numberParts b.number) ||
      (a.number == b.number && a.reached.toString < b.reached.toString)

/-- The counterparts the books under `pfx` declare that `env` does not hold: none of the book's
proofs can reach them, and a misspelt name would check nothing. -/
def absent (env : Environment) (pfx : Name) : Array Name :=
  (extension.getState env).foldl (init := #[]) fun found entry =>
    if pfx.isPrefixOf entry.module then
      entry.names.foldl (init := found) fun found name =>
        if env.contains name || found.contains name then found else found.push name
    else found

end Arta.Counterparts

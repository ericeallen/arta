module
public import ArtaEngine.Rules.Reason
public import ArtaEngine.Closer.Choices

/-!
# Bracket Citations and Evident Premises

Collects and seals the local facts and non-base global results named in a closer's bracket premises
(`by [p₁, …, pₙ]`) or evident fallback, indexed by `language` and `ctx` so citation sets from
different telescopes cannot mix. `Citations.occurring` reuses `Language.occurrencesIn` so bracket
extraction follows the same calling-convention filter as credit checking. -/

public section
set_option genSizeOf false
namespace ArtaEngine.Rules
open Core Closer

variable {I : Frozen} {u : Nat} {s : Scope} {ctx : Ctx I u s}

/-- The fallback reads the latest fact first, then the selected catalog entries
in their canonical order. It keeps each reading attached to its supplied input. -/
def readEvident (reader : Reader I u) (latest : Supplied ctx)
    {catalog : Array (Supplied ctx)} (selected : Choices catalog) :
    Work (Array ((input : Supplied ctx) ×
      Sealed (ReadOperands.suppliedInfer (reader := reader) (m := .raw) input))) := do
  Work.spend (selected.size + 1)
  let indices := selected.indices
  let mut read := #[⟨latest, ← readSuppliedInfer reader .raw latest⟩]
  for index in indices do
    let fact := catalog[index]
    read := read.push ⟨fact, ← readSuppliedInfer reader .raw fact⟩
  return read

/-- The bounds belong to the particular language and telescope that classified
the occurrences. A consumer queries membership while visiting the ambient
declarations in order to form the restriction. -/
structure Citations (language : Language I u) (ctx : Ctx I u s) where
  private mk ::
  private locals : Std.HashSet BinderId
  private globals : Lean.NameSet

/-- Empty citation set for the current language and context. -/
def Citations.empty {language : Language I u} {ctx : Ctx I u s} : Citations language ctx := ⟨{}, {}⟩

/-- Returns `true` if the local binder `id` (witnessed to be in scope `s`) is in `cited`. -/
def Citations.containsLocal {language : Language I u} {ctx : Ctx I u s} {id : BinderId}
    (cited : Citations language ctx) (_ : At id s) := cited.locals.contains id

/-- Returns `true` if global declaration `g` is in `cited`. -/
def Citations.containsGlobal {language : Language I u} {ctx : Ctx I u s}
    (cited : Citations language ctx) (g : Global I) := cited.globals.contains g.header.name

/-- Inserts a local binder at `pos` into `cited`, refusing if it is not an undefined proposition
assumption in `ctx`. -/
def Citations.addFact {language : Language I u} {ctx : Ctx I u s} {id : BinderId}
    (cited : Citations language ctx) (pos : At id s) : Work (Citations language ctx) := do
  let .assumption .proposition _ ← ctx.lookup pos | refuse "a supplied bracket requires a fact"
  return {cited with locals := cited.locals.insert id}

/-- Collect the undefined facts and the results outside the base that occur in one elaborated
bracket (CloserInstance.factsExact and resultsExact). The returned proof's uses
come from the same occurrence reading. -/
def Citations.occurring (language : Language I u) (reader : Reader I u) (ctx : Ctx I u s)
    (term : Tm I u s) : Work (Citations language ctx) := do
  let uses ← language.occurrencesIn reader ctx term
  let mut locals : Std.HashSet BinderId := {}
  for ref in uses.locals do
    Work.spend
    if let .assumption .proposition _ ← ctx.lookup ref.pos then locals := locals.insert ref.id
  let mut globals : Lean.NameSet := {}
  for g in uses.globals do
    Work.spend
    if ← language.resultOutsideBase g then globals := globals.insert g.header.name
  return ⟨locals, globals⟩

/-- Combine brackets that were read in the same language and telescope. -/
def Citations.union {language : Language I u} {ctx : Ctx I u s}
    (a b : Citations language ctx) : Work (Citations language ctx) := do
  Work.spend (1 + b.locals.size)
  let mut locals := a.locals
  for id in b.locals do locals := locals.insert id
  let mut globals := a.globals
  for name in b.globals do
    Work.spend
    globals := globals.insert name
  return ⟨locals, globals⟩

/-- Credit uses introduction positions for the facts and the real signature's
result identities. Both come from the classified occurrences. -/
def Citations.required {language : Language I u} {ctx : Ctx I u s}
    (cited : Citations language ctx) : Work (Array Nat × Array (Global I)) := do
  let mut facts := #[]
  let mut i := 0
  Work.spend s.length
  -- `Scope` puts the newest binder at the head, so `s.reverse` walks binders in introduction order.
  for id in s.reverse do
    if cited.locals.contains id then facts := facts.push i
    i := i + 1
  let mut results := #[]
  for name in cited.globals do results := results.push (← I.resolve name)
  return (facts, results)

end ArtaEngine.Rules

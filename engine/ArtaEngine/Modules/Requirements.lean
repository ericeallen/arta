module
public import ArtaEngine.Modules.DependencyOrder

public section
/-! # Residual premises and conjecture tracing

Propagate unresolved citation holes (residuals) and conjectural declarations bottom-up over an
acyclic `SiteGraph` (`DependencyReport.trace`), and rank candidate book linkages by remaining
obligations (`BookRequirements.rank`, preferring empty internal residuals before fewer external
residuals). `CheckedInterfaces.subjectRequirements` verifies every checked declaration appears in
the site vector with matching conjecture status and includes unfilled internal holes as roots even
when unreferenced. -/
namespace ArtaEngine.Modules
open Lean

/-- Extract the owning publication name from a `CiteKey`. -/
private def publication (k : Arta.CiteKey) : Name :=
  match k with
  | .item source _ _ _ | .obligation source _ => source

/-- One vertex in a selected book linkage: either a declaration or a citation hole with its
prerequisites and optional resolved provider. -/
inductive SelectedSite (n : Nat) where
  | declaration (name : Name) (conjectural : Bool) (uses : Array (Fin n))
  | hole (key : Arta.CiteKey) (prerequisites : Array (Fin n)) (provider : Option (Fin n))

/-- Outgoing dependency indices of a `SelectedSite` (including a hole's chosen provider, if any). -/
def SelectedSite.needs {n} : SelectedSite n → Array (Fin n)
  | .declaration _ _ used => used
  | .hole _ requires provider => requires ++ provider.toList.toArray

/-- Human-readable label for a site, used in cycle diagnostics from `SiteGraph.order`. -/
def SelectedSite.label {n} : SelectedSite n → String
  | .declaration name _ _ => toString name
  | .hole (.item source kind number part) _ _ =>
    s!"{source} {kind} {number}{part.map (fun n => s!" {n}") |>.getD ""}"
  | .hole (.obligation source target) _ _ => s!"{source} {target}"

/-- Sets consist of original sites, so the same premise reached over a diamond
counts once. Distinct specializations get distinct residual entries at shaping. -/
structure Requirements (n : Nat) where
  residuals : List (Fin n) := []
  conjectures : List (Fin n) := []
  deriving BEq

/-- Union two requirement sets, keeping indices sorted and deduplicated. -/
private def merge {n : Nat} (a b : Requirements n) : Requirements n :=
  ⟨(a.residuals ++ b.residuals).eraseDups.mergeSort (· ≤ ·),
   (a.conjectures ++ b.conjectures).eraseDups.mergeSort (· ≤ ·)⟩

/-- Verified acyclic linkage paired with the transitive `Requirements` of every site. -/
structure DependencyReport (n : Nat) where
  private mk ::
  sites : Vector (SelectedSite n) n
  graph : SiteGraph n
  ordered : OrderedSites graph
  bySite : Vector (Requirements n) n

/-- Order `sites` acyclically and compute every site's transitive residual holes and conjectures. -/
def DependencyReport.trace {n : Nat} (sites : Vector (SelectedSite n) n) :
    Except AdmissionError (DependencyReport n) := do
  let graph : SiteGraph n := ⟨sites.map SelectedSite.label, sites.map SelectedSite.needs⟩
  let order ← graph.order
  let placements := (Array.finRange n).toList.mergeSort fun a b => order.ranks[a] ≤ order.ranks[b]
  let mut reports : Vector (Option (Requirements n)) n := Vector.replicate n none
  for i in placements do
    let localReq : Requirements n := match sites[i] with
      | .declaration _ true _ => {conjectures := [i]}
      | .declaration _ false _ | .hole _ _ (some _) => {}
      | .hole _ _ none => {residuals := [i]}
    let all ← graph.needs[i].foldlM (init := localReq) fun found j => do
      let some r := reports[j] | throw (.unavailable "missing an earlier requirements record")
      return merge found r
    reports := reports.set i (some all)
  let bySite ← reports.mapM fun
    | some r => pure r
    | none => throw (.unavailable "unvisited site")
  return ⟨sites, graph, order, bySite⟩

/-! ## Book-wide requirement summaries and linkage ranking -/

/-- Residual holes partitioned into `internal` (owned by this book's source) and `external` (owned
by other sources), together with all reachable `conjectures`. -/
structure BookRequirements (n : Nat) where
  internal : List (Fin n)
  external : List (Fin n)
  conjectures : List (Fin n)

/-- The caller supplies every in-scope theorem and the book's published source.
An unfilled obligation owned by this source has the same completeness effect
as an unproved named theorem. -/
def DependencyReport.forTheorems {n : Nat} (r : DependencyReport n)
    (published : Name) (theorems : List (Fin n)) : Except AdmissionError (BookRequirements n) := do
  let all := theorems.foldl (fun found i => merge found r.bySite[i]) {}
  let mut inside := []
  let mut outside := []
  for i in all.residuals do
    match r.sites[i] with
    | .hole k _ none =>
      if publication k == published then inside := i :: inside else outside := i :: outside
    | .hole _ _ (some _) | .declaration .. =>
      throw (.unavailable "inconsistent residual site")
  return ⟨inside.reverse, outside.reverse, all.conjectures⟩

/-- The first two components of the book-wide assignment ordering. The
candidate-by-candidate comparison breaks ties only within this rank. -/
def BookRequirements.rank {n : Nat} (r : BookRequirements n) : Nat × Nat :=
  (if r.internal.isEmpty then 0 else 1, r.external.length)

/-- True when linkage `a` strictly outranks `b` under `BookRequirements.rank`. -/
def BookRequirements.precedes {n : Nat} (a b : BookRequirements n) : Bool :=
  a.rank.1 < b.rank.1 || (a.rank.1 == b.rank.1 && a.rank.2 < b.rank.2)

/-- Combined book-wide requirements and per-declaration breakdown for the subject book. -/
structure SubjectRequirements (n : Nat) where
  book : BookRequirements n
  byDeclaration : Array (Name × Requirements n)

/-- Enumerate the subject's written and generated exports from the checked
interfaces, including a domain obligation with no kernel call site. -/
def CheckedInterfaces.subjectRequirements {n : Nat} (book : CheckedInterfaces) (links : DependencyReport n) :
    Except AdmissionError (SubjectRequirements n) := do
  let mut declarations : Std.HashMap Name (Fin n × Bool) := {}
  for i in Array.finRange n do
    if let .declaration name conjectural _ := links.sites[i] then
      if declarations.contains name then throw (.unavailable s!"duplicate link site for {name}")
      declarations := declarations.insert name (i, conjectural)
  let mut roots := []
  let mut reports := #[]
  for chapter in book.chapters do
    for decl in chapter.shape.declarations do
      let some (i, conjectural) := declarations[decl.name]?
        | throw (.unavailable s!"missing link site for {decl.name}")
      unless conjectural == (decl.kind == .conjecture) do
        throw (.unavailable s!"link inventory disagrees on conjecture {decl.name}")
      if chapter.shape.id.book == book.graph.subject.key then
        roots := i :: roots
        reports := reports.push (decl.name, links.bySite[i])
  -- The subject must also realize every residual of its own published source,
  -- including an imported statement-book obligation with no local callers.
  for i in Array.finRange n do
    if let .hole key _ none := links.sites[i] then
      if publication key == book.graph.subject.publishedSource then roots := i :: roots
  return ⟨← links.forTheorems book.graph.subject.publishedSource roots, reports⟩

/-- Project only the aggregate `BookRequirements` from `CheckedInterfaces.subjectRequirements`. -/
def CheckedInterfaces.requirements {n : Nat} (book : CheckedInterfaces) (links : DependencyReport n) :
    Except AdmissionError (BookRequirements n) :=
  (·.book) <$> book.subjectRequirements links

end ArtaEngine.Modules

module
public import ArtaEngine.Modules.Requirements

public section
/-! # Subject completeness and assumptions

Pin a caller's `RequestedBook` interpretation against the checked manifest closure and selected
linkage, producing a proof-carrying `SubjectAssumptions` certificate. Indexing `BookCompleteness`
by the requested `BookKind` ensures an `.ordinary` book with unfilled internal obligations is
certified `.incomplete` and can never be reported as a `.statementBook`. -/
namespace ArtaEngine.Modules
open Lean

/-- The caller fixes the subject and the requested interpretation of its holes. -/
structure RequestedBook where
  book : Name
  publishedSource : Name
  kind : BookKind

/-- This is an observation about residuals in the selected link graph, before either kernel tier. -/
inductive BookCompleteness {n : Nat} (declared : BookKind) (holes : BookRequirements n) : BookKind → Type where
  | complete (closed : holes.internal = []) : BookCompleteness declared holes .ordinary
  | incomplete (openHoles : holes.internal ≠ []) : BookCompleteness declared holes .ordinary
  | statementBook (designated : declared = .statementBook) : BookCompleteness declared holes .statementBook

/-- Verified identity, completeness classification, and per-declaration requirements for a
checked book and linkage under a caller's `RequestedBook` request. -/
structure SubjectAssumptions {n : Nat} (book : CheckedInterfaces) (links : DependencyReport n)
    (request : RequestedBook) where
  private mk ::
  requirements : BookRequirements n
  subject : book.graph.subject.key = request.book
  source : book.graph.subject.publishedSource = request.publishedSource
  completeness : BookCompleteness book.graph.subject.kind requirements request.kind
  /-- Each row names the actual written or generated declaration and carries its
  transitive residual and conjecture indices from the selected graph. -/
  byDeclaration : Array (Name × Requirements n)

/-- Classify `holes` under `requested`, refusing `.statementBook` unless `declared` matches. -/
private def interpret {n : Nat} (holes : BookRequirements n) :
    (declared requested : BookKind) → Except AdmissionError (BookCompleteness declared holes requested)
  | _, .ordinary =>
    if h : holes.internal = [] then pure (.complete h) else pure (.incomplete h)
  | .statementBook, .statementBook => pure (.statementBook rfl)
  | .ordinary, .statementBook => throw (.refused "the requested subject is not designated as a statement book")

/-- Pin the caller's interpretation to the subject that supplied the interfaces. -/
def checkSubject {n : Nat} (book : CheckedInterfaces) (links : DependencyReport n) (request : RequestedBook) :
    Except AdmissionError (SubjectAssumptions book links request) := do
  if subject : book.graph.subject.key = request.book then
    if source : book.graph.subject.publishedSource = request.publishedSource then
      let records ← book.subjectRequirements links
      return ⟨records.book, subject, source, ← interpret records.book book.graph.subject.kind request.kind,
        records.byDeclaration⟩
    else throw (.refused "the requested published source differs from the manifest")
  else throw (.refused "the requested book differs from the manifest")

end ArtaEngine.Modules

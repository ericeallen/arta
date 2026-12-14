module
public import ArtaReader.Precedence
public import ArtaReader.Template
public import ArtaReader.Tokens
public import ArtaReader.BookPattern
public import ArtaReader.Admission

/-!
# Book Notation Tables and Admitted Spacing Masks

Connects book-declared `Pattern` shapes to their kernel `Meaning` (either a checked `Template` or
an application of a preceding structure field) and manages the immutable `BookTable` used by the
parser.

**Design choices:**
- **Precomputed spacing masks (R4).** When `BookTable.declare` adds a row, `lexicalMasks` tests
  every inter-piece space/no-space bitmask against double-parenthesized operand representatives
  (`((z))`) using the lexer (`Tokens.read`), storing only the gap masks that lex back to the exact
  expected token roles. Both the parser (`Parser.lean`) and grouped-operand verification
  (`Grouped.lean`) reuse these masks.
- **Persistent functional updates.** `BookTable.declare` checks the owner name and the pattern's
  rules, runs grammar admission (`Admission.declare`) on the table with the new row, extends the
  parser's precedence, and computes the spacing masks before returning a new `BookTable`, leaving the
  previous table untouched on refusal.
-/

public section
namespace ArtaReader
open Lean

/-- A defining item can already apply one of its preceding data fields. Its
position counts from the outside, so extending the context preserves it. -/
inductive Meaning (arity : Nat) where
  | operation (t : Template arity)
  | priorField (position : Nat) (order : List (Fin arity))

@[expose] def Meaning.At (m : Meaning n) (Γ : Binders) : Type :=
  match m with
  | .operation _ => PUnit
  | .priorField pos _ => { i : DataRef Γ // Γ.length - (i.val.val+1) = pos }

def Meaning.resolve : (m : Meaning n) → (Γ : Binders) → Read (m.At Γ)
  | .operation _, _ => return ⟨⟩
  | .priorField pos _, Γ => do
    if h : Γ.length - (pos+1) < Γ.length then
      let i : Var Γ := ⟨Γ.length - (pos+1), h⟩
      if visible : (Γ.get i).visible && (Γ.get i).role == .data then
        if eq : Γ.length - (i.val+1) = pos then return ⟨⟨i, visible⟩, eq⟩
    throw "preceding data field outside its telescope"

def Meaning.apply {m : Type → Type} [Monad m] [MonadExceptOf String m]
    [MonadLiftT Read m] [MonadLiftT Search m] [MonadLiftT SearchWork m]
    (context : m (Context Γ)) : (meaning : Meaning n) → meaning.At Γ → Option (Term Γ) →
    (Fin n → Option (Term Γ) → m (Term Γ)) → (Fin n → Bool) →
    (resolve : Option (Context Γ → Template.TemplateInstance Γ m) := none) → m (Term Γ × Bool)
  | .operation t, _, want, read, needsType, resolve => t.apply context want read needsType resolve
  | .priorField _ order, ref, _, read, _, _ => do
    let value ← order.foldlM (init := Term.var ref.val.val) fun f j => do
      let .forallE _ d _ _ := unwrapType (← (← context).typeOf f) | throw "expected function field"
      (← context).apply f #[← read j (some d)]
    return (value, false)

/-- One declared book notation row pairing its qualified owner, surface `Pattern`, precedence
`Group`, and elaboration `Meaning`. -/
structure BookRow where
  owner : Name
  pattern : Pattern
  group : Group
  meaning : Meaning pattern.arity

/-- The token that selects an ordinary row. A generator has its own header parser. -/
def BookRow.head? (r : BookRow) : Option Grammar.Head :=
  match r.pattern with
  | .pieces (.literal s role :: _) => some (.initial (.token s role))
  | .pieces (.field _ :: .literal s role :: _) => some (.afterHole (.token s role))
  | .pieces _ | .big .. => none

structure Representative where
  text : String
  tokens : List (String × TokenRole)

namespace Representative

/-- The mark is data in the temporary admission context. It has no reserved
source spelling. The lexer sees the same parentheses as at an ordinary use. -/
def marked (n : String) (grouped : Bool) : Representative :=
  if grouped then ⟨"((" ++ n ++ "))", [("(", .opening), ("(", .opening), (n, .word), (")", .closing), (")", .closing)]⟩
  else ⟨n, [(n, .word)]⟩

def pieces (ps : List Piece) (names : List Name) (grouped : Bool) : List Representative :=
  match ps with
  | [] => []
  | .literal s r :: rest => ⟨s, [(s, r)]⟩ :: pieces rest names grouped
  | .field _ :: rest =>
    match names with
    | n :: more => marked n.toString grouped :: pieces rest more grouped
    | [] => []

def literal (s : String) (r : TokenRole) : Representative := ⟨s, [(s, r)]⟩

def generator (symbol : String) (form : DomainForm) (index : Name) (names : List Name)
    (grouped : Bool) : Read (List Representative) := do
  let head : Representative := ⟨symbol ++ "[", [(symbol, if ["∑", "∏"].contains symbol then .separator else .leading), ("[", .opening)]⟩
  let ending := literal "]" .closing
  let tail ← match form, names.map (fun n => marked n.toString grouped) with
    | .collection, [source, body] => pure [source, ending, body]
    | .interval, [lower, upper, body] => pure [lower, literal ":" .separator, upper, ending, body]
    | _, _ => throw "wrong number of generator fields"
  return head :: literal index.toString .word :: literal "←" .separator :: tail

def forPattern (p : Pattern) (names : List Name) (grouped : Bool) (binder : Name) : Read (List Representative) :=
  match p with
  | .pieces ps => return pieces ps names grouped
  | .big symbol form => generator symbol form binder names grouped

/-- A mask has exactly one bit per inter-piece boundary. The generator's
symbol and tight opening bracket are one fixed piece. -/
def spelling (parts : List Representative) (gaps : List Bool) : Read String := do
  let first :: rest := parts | throw "empty notation representative"
  unless rest.length == gaps.length do throw "wrong number of inter-piece gaps"
  return (rest.zip gaps).foldl (init := first.text) fun text (p, gap) =>
    text ++ (if gap then " " else "") ++ p.text

end Representative

/-- Immutable table of admitted book rows, their combined `Precedence` order, and the vector of
admitted inter-piece spacing masks (`spacings[i]` for `rows[i]`). -/
structure BookTable where
  private mk ::
  rows : List BookRow
  order : Precedence
  spacings : Vector (List (List Bool)) rows.length
  /-- The admission of the fixed table with `rows`. With no rows it is the fixed table's own
  (`Admission.fixedAdmitted`), taken at the first declaration. -/
  private admitted : Option Admission.Admitted

namespace BookTable
def empty : BookTable := ⟨[], .fixed, #v[], none⟩

def operators (t : BookTable) : List String := t.rows.flatMap fun r =>
  match r.pattern with
  | .big s _ => [s]
  | .pieces ps => ps.filterMap fun
    | .literal s role => if role.isSymbol then some s else none
    | _ => none

def generators (t : BookTable) : List String := t.rows.filterMap fun r =>
  match r.pattern with | .big s _ => some s | .pieces _ => none

def words (t : BookTable) : List String := (t.rows.flatMap fun r =>
  match r.pattern with
  | .big .. => []
  | .pieces ps => ps.filterMap fun | .literal s .word => some s | _ => none).eraseDups

def compounds (t : BookTable) := t.words.filter (·.contains '-')

def vocabulary (t : BookTable) := ((t.words.flatMap (·.splitOn "-")).filter fun s =>
  !Lexicon.reserved s && s != "a").eraseDups

def readsRoles (t : BookTable) (text : String) (expected : List (String × TokenRole)) : SearchWork Bool := do
  let trial ← (Tokens.read text t.operators t.generators t.compounds).run
  return trial.toOption.any fun choices => choices.any fun xs => xs.map (fun x => (x.text, x.role)) == expected

private def lexicalMasks (t : BookTable) (p : Pattern) : Search (List (List Bool)) := do
  let parts ← Representative.forPattern p (List.replicate p.arity `z) true `k
  let expected := parts.flatMap (·.tokens)
  let masks ← enumerate (parts.length - 1) [] fun gaps => do
    t.readsRoles (← Representative.spelling parts gaps) expected
  if masks.isEmpty then throw "R4: no admitted spacing for the grouped operands"
  return masks
where
  enumerate (n : Nat) (rev : List Bool) (accepted : List Bool → Search Bool) : Search (List (List Bool)) := do
    Search.step
    match n with
    | 0 => let gaps := rev.reverse; return if ← accepted gaps then [gaps] else []
    | k+1 => return (← enumerate k (false :: rev) accepted) ++ (← enumerate k (true :: rev) accepted)

/-- Declarations are immutable. Failure cannot install half a table; the caller still owns the
preceding value. A row the author must change is refused, with admission's problems; a disagreement
among the engine's own tables gets no verdict. -/
def declare (t : BookTable) (r : BookRow) (span : OperandSpan) (groups : List (Group × Association))
    (edges : List (Group × Group)) : FormulaRead BookTable := do
  if r.owner.isAnonymous || (`Arta).isPrefixOf r.owner || privateHostName r.owner then
    throw (.refused "reserved row owner")
  Lexicon.owner r.owner
  Admission.checkPattern r.pattern
  let some prior := t.admitted <|> Admission.fixedAdmitted.get
    | throw (.noVerdict "the fixed notation table failed admission")
  let admitted ← match ← Admission.declare prior r.owner span r.pattern r.group
      (groups.map fun (g, a) => (Grammar.GroupId.ofGroup g, a))
      (edges.map fun (high, low) => (Grammar.GroupId.ofGroup high, Grammar.GroupId.ofGroup low)) with
    | .ok admitted => pure admitted
    | .error ps => throw (.refused (Admission.describe ps))
  -- Admission's G1, G2 and A6 refuse every declaration the parser's precedence would.
  let order ← match t.order.extend groups edges with
    | .ok order => pure order
    | .error why => throw (.noVerdict s!"precedence disagrees with admission: {why}")
  let rows := t.rows ++ [r]
  let proposed : BookTable := ⟨rows, order, Vector.replicate rows.length [], some admitted⟩
  let spacings ← Vector.ofFnM fun i => lexicalMasks proposed (rows.get i).pattern
  return {proposed with spacings}

end BookTable
end ArtaReader

import ArtaCore.Raw
import ArtaCore.Input.SentenceRules
import ArtaCore.Input.PhraseGrammar
import Corpus.Axler.Ch6B

/-!
Library-owned raw syntax permission for the five-proof pilot. This table is
written from declarations in the imported grammar; it is never extended from
syntax encountered in a book or from a successful elaboration.

Provenance (paths are relative to the repository, except Lean's pinned sources):
* Lean Init/Notation.lean:284–296,375–406: arithmetic, order, equality,
  conjunction, disjunction and negation.
* Lean Init/Core.lean:197,878: iff and disequality.
* Mathlib/Data/Nat/Notation.lean:16: the natural-number type notation `ℕ`, used by induction.
* Lean Init/NotationExtra.lean:89: existential quantification.
* Lean Init/Tactics.lean:2562: the `‹_›` quotation notation; Raw.lean resolves it
  by exact telescope lookup before host reading.
* Lean Lean/Parser/Term.lean:885 and Term/Basic.lean:118: named arguments
  and the ordinary term hole. Universal binders are already in rootRawKinds.
* ArtaReader/Notation.lean:378: ArtaReader's multiplication dot.
* Mathlib/Algebra/BigOperators/Group/Finset/Defs.lean:111–119,181:
  the finite-sum notation and its binder grammar.
* Mathlib/Analysis/Normed/Group/Defs.lean:80: norm bars.
* Corpus/Axler/Ch6A.lean:309–314, through
  ArtaReader/Structures.lean:488–501 and its two notationCommand calls: the
  inner-product notation is declared inside the structure and again outside;
  Lean assigns the second declaration the deterministic `_1` suffix.
* ArtaReader/Phrases.lean: `phraseBodyFn`, `phrase` and `expandPhrase`, with
  ArtaReader/Pattern.lean's `argumentNode`: imported phrase declarations supply
  the predicate and named-hole metadata kinds. PhraseGrammar freezes this
  table here, after the corpus imports, before any book is inspected.

Unnamed notation kinds below use Lean's deterministic generated names:
Lean/Elab/Syntax.lean:334–356 concatenates the category, tokens and holes;
lines 420–435 prefix the declaring namespace. These spellings are derived from
those declarations, not from parsing the pilot inputs. Parent compilation and
raw-reader tests must still verify the pinned parser implements this table.

Named projections do not have a separate syntax kind: both `.1` and `.symm`
use Lean.Parser.Term.proj (Term.lean:911), whose field is a fieldIdx or rawIdent.
The kind is already in rootRawKinds. Raw checks the receiver of a named selector; the kernel checks the resolved
projection in the signature. Dotted locals such as i.val resolve as local
projections. Named argument labels and anonymous lambda
binders similarly require their own structural treatment beyond kind permission.
-/
namespace ArtaCore.Input
open Lean

/-- Fixed declaration metadata of phrases supplied by this module's imports. -/
def pilotPhraseKinds : NameSet := frozen_imported_phrase_kinds

/-- Imported notation permissions; none permits tactic or executable syntax. -/
def pilotRawKinds : NameSet :=
  ([`«term_+_», `«term_-_», `«term_^_»,
    `«term-_», `«term_•_»,
    `«term_≤_», `«term_≥_», `«term_<_», `«term_=_», `«term_≠_»,
    `«term_∧_», `«term_∨_», `«term_↔_», `«term¬_», `«term∃_,_», `Mathlib.Notation.«term∃!_,_», `«term‹_›»,
    `Arta.«term_⋅_»,
    `BigOperators.bigsum, `BigOperators.bigOpBinder,
    `BigOperators.bigOpBinderParenthesized, `BigOperators.bigOpBinderCollection,
    `BigOperators.bigOpBinders,
    `«termℕ», `«term‖_‖», `Corpus.Axler.«term⟪_,_⟫», `Corpus.Axler.«term⟪_,_⟫_1»,
    `Lean.Parser.Term.namedArgument, `Lean.Parser.Term.hole] : List Name).foldl
      (fun kinds kind => kinds.insert kind) (rootRawKinds ++ pilotPhraseKinds)

/- Named arguments, anonymous binders, local projections and ordinary term holes
are checked structurally by Raw.lean. The parser retains the source spellings. -/

end ArtaCore.Input

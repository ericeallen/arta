import ArtaCore.Input.Grammar
import ArtaCore.Input.ReadingDeclarations

/-! The imported grammar grants readings, including their words and named
holes. A late alias for an existing predicate cannot grant a new spelling by
reusing that predicate's already permitted syntax kinds. -/
namespace ArtaCore.Input
open Lean Meta Elab Term

private def phrasePartExpression : Arta.Pattern.PhrasePart → Expr
  | .word text => mkApp (mkConst ``Arta.Pattern.PhrasePart.word) (toExpr text)
  | .hole name => mkApp (mkConst ``Arta.Pattern.PhrasePart.hole) (toExpr name)

private def phrasePartsExpression (parts : Array Arta.Pattern.PhrasePart) : MetaM Expr :=
  mkArrayLit (mkConst ``Arta.Pattern.PhrasePart) (parts.toList.map phrasePartExpression)

elab "frozen_imported_phrase_readings" : term => do
  let environment ← getEnv
  let globalEntries := (Arta.Phrases.phraseExtension.getState environment).toArray.flatMap (·.2)
  let scopedEntries := (Arta.Phrases.phraseExtension.ext.getState environment).scopedEntries.map.toList
    |>.toArray.flatMap (fun entry => entry.2.toArray)
  let values ← (globalEntries ++ scopedEntries).toList.eraseDups.mapM fun phrase => do
    return mkApp4 (mkConst ``Arta.Phrases.Phrase.mk) (toExpr phrase.constant)
      (toExpr phrase.negated) (toExpr phrase.subject) (← phrasePartsExpression phrase.parts)
  mkArrayLit (mkConst ``Arta.Phrases.Phrase) values

elab "frozen_imported_noun_readings" : term => do
  let environment ← getEnv
  let globalEntries := Arta.Definitions.nounExtension.getState environment
  let scopedEntries := (Arta.Definitions.nounExtension.ext.getState environment).scopedEntries.map.toList
    |>.toArray.flatMap (fun entry => entry.2.toArray)
  let values ← (globalEntries ++ scopedEntries).toList.eraseDups.mapM fun noun => do
    return mkAppN (mkConst ``Arta.Definitions.Noun.mk) #[toExpr noun.constant, toExpr noun.subject,
      toExpr noun.article, ← phrasePartsExpression noun.parts, toExpr noun.noun, toExpr noun.plural]
  mkArrayLit (mkConst ``Arta.Definitions.Noun) values

/-- Complete imported declarations, fixed before an author's input is parsed. -/
def frozenPhraseDeclarations : Array Arta.Phrases.Phrase := frozen_imported_phrase_readings

def frozenNounDeclarations : Array Arta.Definitions.Noun := frozen_imported_noun_readings

def frozenReadings : ReadingDeclarations :=
  .ofImported frozenPhraseDeclarations frozenNounDeclarations

abbrev frozenNounReadings := frozenReadings.nounForms
abbrev frozenBeReadings := frozenReadings.afterBe
abbrev frozenNounBinderReadings := frozenReadings.binders

def authenticateFrozenNoun (stx : Syntax) : TermElabM Unit := frozenReadings.checkNoun stx

def authenticateFrozenReadings (stx : Syntax) : TermElabM Unit := frozenReadings.check stx

end ArtaCore.Input

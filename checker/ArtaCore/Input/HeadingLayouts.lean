import ArtaCore.Input.HeadingSyntax
import ArtaReader.Binders
import ArtaReader.Pattern

/-! Original-source word and hole matching. The release supplies every allowed
layout, including the expanded variants of a phrase, as ordinary data. -/
namespace ArtaCore.Input
open Lean Elab Term

open scoped HeadingWire

namespace HeadingWire
scoped instance : ToJson Arta.Pattern.PhrasePart where
  toJson
    | .word word => .str word
    | .hole name => toJson name

scoped instance : FromJson Arta.Pattern.PhrasePart where
  fromJson?
    | .str word => pure (.word word)
    | name => Arta.Pattern.PhrasePart.hole <$> fromJson? name

end HeadingWire

structure PhraseLayout where
  constant : Name
  negated : Bool
  subject : Name
  parts : Array Arta.Pattern.PhrasePart
  deriving ToJson, FromJson

structure NounLayout where
  constant : Name
  plural : Bool
  parts : Array Arta.Pattern.PhrasePart
  deriving ToJson, FromJson

structure BinderLayout extends NounLayout where
  article : String
  before : Array Arta.Pattern.PhrasePart
  after : Array Arta.Pattern.PhrasePart
  deriving ToJson, FromJson

structure HeadingLayouts where
  phrases : Array PhraseLayout
  afterBe : Array NounLayout
  binders : Array BinderLayout
  deriving Inhabited, ToJson, FromJson

private def originalRange (stx : Syntax) : Bool :=
  match stx.getPos?, stx.getTailPos? with
  | some first, some last => first < last
  | _, _ => false

private def emptyMetadata (kind : Name) : Syntax → Bool
  | .node .none actual children => actual == kind && children.isEmpty
  | _ => false

private def argumentMetadata (constant : Name) (holes : Array Name) : Syntax → Bool
  | .node .none actual children =>
    actual == constant && children.size == holes.size &&
      (holes.zip children).all fun (name, child) => emptyMetadata name child
  | _ => false

private def originalWord (word : String) : Syntax → Bool
  | .atom (.original ..) actual => actual == word
  | _ => false

/-- Match word and hole positions separately: a word cannot stand for a
written implicit argument, and every hole remains original term syntax. -/
private def partsMatch (parts : Array Arta.Pattern.PhrasePart) (stx : Array Syntax) : Bool :=
  parts.size == stx.size && (parts.zip stx).all fun (part, child) =>
    match part with
    | .word word => originalWord word child
    | .hole _ => !child.isAtom && originalRange child

private def phraseMatches (stx : Syntax) (reading : PhraseLayout) : Bool :=
  stx.getNumArgs == 4 && originalRange stx[0] &&
    argumentMetadata reading.constant (#[reading.subject] ++ Arta.Pattern.phraseHoles reading.parts)
      stx[1] &&
    emptyMetadata (if reading.negated then `Arta.Phrases.negated else nullKind) stx[2] &&
    stx[3].isOfKind nullKind && partsMatch reading.parts stx[3].getArgs

private def nounPhraseMatches (stx : Syntax) (reading : NounLayout) : Bool :=
  stx.getNumArgs == 3 &&
    argumentMetadata reading.constant (Arta.Pattern.phraseHoles reading.parts) stx[0] &&
    emptyMetadata (if reading.plural then `plural else `singular) stx[1] &&
    stx[2].isOfKind nullKind && partsMatch reading.parts stx[2].getArgs

private def determinerMatches (stx : Syntax) (reading : BinderLayout) : Bool :=
  if !stx.isOfKind nullKind then false
  else if stx.getNumArgs == 0 then true
  else !reading.plural && stx.getNumArgs == 1 &&
    [reading.article, "every", "each"].any (originalWord · stx[0])

private def nounFirstMatches (stx : Syntax) (reading : BinderLayout) : Bool :=
  stx.getNumArgs == 6 && determinerMatches stx[0] reading &&
    argumentMetadata reading.constant (Arta.Pattern.phraseHoles reading.parts) stx[1] &&
    emptyMetadata (if reading.plural then `plural else `singular) stx[2] &&
    stx[3].isOfKind nullKind && partsMatch reading.before stx[3].getArgs &&
    stx[5].isOfKind nullKind && partsMatch reading.after stx[5].getArgs

/-- Authenticate a noun's original spelling and hole layout before computing
its application. This does not elaborate its holes or assert its condition. -/
def HeadingLayouts.checkNoun (decls : HeadingLayouts) (stx : Syntax) : TermElabM Unit := do
  if stx.isOfKind Arta.Binders.nounFirstKind then
    unless decls.binders.any (nounFirstMatches stx) do
      throwError "frozen reading: noun spelling or argument layout is not imported"
  else if stx.isOfKind Arta.Binders.nounBeKind then
    unless stx.getNumArgs == 3 && originalWord "be" stx[1] &&
        stx[2].isOfKind `Arta.Structures.nounPhrase &&
        decls.afterBe.any (nounPhraseMatches stx[2]) do
      throwError "frozen reading: noun spelling or argument layout is not imported"
  else
    throwError "frozen reading: expected original noun binding syntax"
  let some group := Arta.Binders.nounGroup? stx
    | throwError "frozen reading: malformed noun binding"
  unless !group.names.isEmpty && group.names.all (fun name => name.raw.isIdent && originalRange name) do
    throwError "frozen reading: noun binding has no original variable names"
  if let some error := Arta.Binders.nounNumberError? group then throwError "{error}"

/-- Check the source tree before phrase or noun macros expand. The table is
never extended from this tree or from the current author's registry entries. -/
partial def HeadingLayouts.check (decls : HeadingLayouts) (stx : Syntax) : TermElabM Unit := do
  if stx.isOfKind `Arta.Phrases.phrase then
    unless decls.phrases.any (phraseMatches stx) do
      throwError "frozen reading: phrase spelling or argument layout is not imported"
  else if stx.isOfKind Arta.Binders.nounFirstKind || stx.isOfKind Arta.Binders.nounBeKind then
    decls.checkNoun stx
  else if stx.isOfKind `Arta.Structures.nounPhrase then
    unless decls.afterBe.any (nounPhraseMatches stx) do
      throwError "frozen reading: noun spelling or argument layout is not imported"
  for child in stx.getArgs do decls.check child

end ArtaCore.Input

import ArtaReader.Phrases
import ArtaCore.Raw

/-! Freeze imported phrase syntax permissions when the library grammar is compiled.
The result is ordinary interface data; checking a book never extends it. -/
namespace ArtaCore.Input
open Lean Elab Term

/-- Read declaration metadata, never example syntax or an elaborated formula.
The phrase parser carries the predicate and its argument names as empty syntax
nodes (`Arta.Pattern.argumentNode`). Their kinds therefore need permission too.
Scope and ambiguity remain the imported phrase reader's responsibility; expanded
constants and arguments still pass Raw's signature and kernel checks. -/
elab "frozen_imported_phrase_kinds" : term => do
  let env ← getEnv
  let globalPhrases := (Arta.Phrases.phraseExtension.getState env).toArray.flatMap (·.2)
  let scopedPhrases := (Arta.Phrases.phraseExtension.ext.getState env).scopedEntries.map.toList
    |>.toArray.flatMap (fun entry => entry.2.toArray)
  let initial := [`Arta.Phrases.phrase, Arta.Phrases.negatedKind]
  let names := (globalPhrases ++ scopedPhrases).foldl (init := initial) fun names phrase =>
    names ++ [phrase.constant, phrase.subject] ++
      (Arta.Pattern.phraseHoles phrase.parts).toList
  let names := names.eraseDups.mergeSort (fun a b => a.toString ≤ b.toString)
  return mkApp (mkConst ``NameSet.ofList) (toExpr names)

end ArtaCore.Input

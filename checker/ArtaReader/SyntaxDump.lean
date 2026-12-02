import Lean
import ArtaReader.Sentence

/-!
# Parse trees, written out

With `arta.syntaxDump` set to a directory, every command whose proof is a `by` block writes
each sentence of the block, one JSON record a line, to `<directory>/<module>.<line>.jsonl`, a
file of its own, since Lean elaborates commands in parallel: the module, where the sentence
begins and ends, its kind, and its parse tree written out (`render`). Two dumps of the
same files, made before and after a change to ArtaReader's grammar, show every sentence whose
parse the change altered (`scripts/compare_parses.py`); `draft_book.py --syntax DIRECTORY`
makes one for a book. The directory should start empty.
-/

namespace Arta

open Lean Elab Command

register_option arta.syntaxDump : String := {
  defValue := ""
  descr := "a directory into which each proof's sentences are written with their parse trees"
}

/-- `stx` written out: a node as its kind and children, an atom as its text, quoted, and an
identifier as its name, so that two trees are the same parse exactly when they are written
the same. -/
partial def render : Syntax → String
  | .missing => "<missing>"
  | .atom _ text => text.trimAscii.toString.quote
  | .ident _ raw _ _ => raw.toString
  | .node _ kind args => "(" ++ kind.toString ++ args.foldl (· ++ " " ++ render ·) "" ++ ")"

/-- The sentences of the outermost `by` blocks in `stx`: each element of the block's tactic
sequence. The blocks inside a sentence, as in a justification, are part of its tree. -/
partial def blockSentences (stx : Syntax) : Array Syntax :=
  if stx.getKind == ``Lean.Parser.Term.byTactic then
    let seq := stx[1][0]
    let items := if seq.getKind == ``Lean.Parser.Tactic.tacticSeq1Indented then seq[0].getSepArgs
      else if seq.getKind == ``Lean.Parser.Tactic.tacticSeqBracketed then seq[1].getSepArgs
      else #[]
    items.flatMap scopedItems
  else stx.getArgs.flatMap blockSentences

/-- Write the sentences of the command `stx` to the dump, if one is asked for. -/
def dumpSentences (stx : Syntax) : CommandElabM Unit := do
  let directory := arta.syntaxDump.get (← getOptions)
  if directory.isEmpty then return
  let sentences := blockSentences stx
  if sentences.isEmpty then return
  let fileMap ← getFileMap
  let module ← getMainModule
  let at_ (pos : String.Pos.Raw) : String :=
    let p := fileMap.toPosition pos
    s!"{p.line}:{p.column}"
  let lines := sentences.filterMap fun sentence => do
    let start ← sentence.getPos?
    let stop ← sentence.getTailPos?
    some <| Json.compress <| json% {
      "module": $(module.toString), "start": $(at_ start), "end": $(at_ stop),
      "kind": $(sentence.getKind.toString), "tree": $(render sentence) }
  let line := (stx.getPos?.map (fileMap.toPosition · |>.line)).getD 0
  IO.FS.createDirAll directory
  IO.FS.writeFile (System.FilePath.mk directory / s!"{module}.{line}.jsonl")
    (String.join (lines.toList.map (· ++ "\n")))

/-- `dumpSentences`, after each command. -/
def syntaxDumpLinter : Linter where
  run := dumpSentences
  name := `arta.syntaxDump

initialize addLinter syntaxDumpLinter

end Arta

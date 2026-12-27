import ArtaCore.Input.Closers
import ArtaCore.Input.Parser

/-!
What an indexed manuscript can use, in Markdown: the closers of its justifications, the sentences of
its proof, and the forms that it leaves out of them. `arta-lean dev mode-m-summary` prints it, for the
documentation to copy. The text is made here, where the reader's own tables are, when this module is
compiled. The command reads it from the build, since the reader imports the command's library.
-/
namespace ArtaCore.Input
open Lean Elab Command

private def code (text : String) : String := "`" ++ text.replace "|" "\\|" ++ "`"

/-- Every sentence that the vocabulary documents, by the form its docstring shows first, and whether
the indexed reader reads it. -/
private def sentenceRows (env : Environment) : IO (List String) := do
  let commands := (Parser.parserExtension.getState env).categories.find? `command
  let forms := (← ArtaCli.documentedForms env).filter fun (kind, _) =>
    !commands.any (·.kinds.contains kind)
  forms.toList.mapM fun (kind, doc) => do
    let some form := (doc.splitOn "`")[1]?
      | throw <| IO.userError s!"the docstring of {kind} shows no form"
    let read := Parser.indexedSentences.contains kind
    return s!"| {code form} | {if read then "read" else "not read"} |"

private def summaryOf (env : Environment) : IO String := do
  let closers := generalClosers.toList.map (code <| toString <| ·.name.getString!)
  let refused := Parser.OutsideForm.all.map fun form => s!"| {form.entry.form} | {form.entry.row} |"
  return "\n".intercalate <| [
    "## Closers", "",
    "An indexed manuscript justifies a step by a term, a tuple or one of these closers, written " ++
      "without `by`: " ++ ", ".intercalate closers ++ ".", "",
    "## Forms", "",
    "| Sentence | In an indexed manuscript |", "|---|---|"] ++ (← sentenceRows env) ++ ["",
    "An indexed manuscript also refuses these forms, in the headings and sentences that it reads:", "",
    "| Refused | Where |", "|---|---|"] ++ refused ++ [""]

run_cmd do
  let summary ← liftIO <| summaryOf (← getEnv)
  elabCommand (← `(def $(mkIdent `modeMSummary) : String := $(quote summary)))

end ArtaCore.Input

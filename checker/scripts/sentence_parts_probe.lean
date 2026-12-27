import ArtaCli
import ArtaReader.Certify.SentenceParts

/-!
Driver for the tests of `ArtaReader.Certify.SentenceParts`.

Runs ONLY the syntactic proof-sentence extractor (`Arta.Certify.SentenceParts.extractCommand`),
never `ArtaCli.RenderDocument`, never slot elaboration, and never certification.

Usage:
  lake env lean --run scripts/sentence_parts_probe.lean [--parse-only] FILE...
-/

open Lean Elab Command
open Arta.Certify (Span)
open Arta.Certify.Core (FormulaRole)
open Arta.Certify.SentenceParts

private def sliceText (source : String) (sp : Span) : String :=
  String.Pos.Raw.extract source ⟨sp.start⟩ ⟨sp.stop⟩

private def roleStr : FormulaRole → String
  | .statement => "statement"
  | .value => "value"
  | .type => "type"
  | .justification => "justification"
  | .fact => "fact"
  | .judgment => "judgment"
  | .inducted => "inducted"

private def originStr : FormulaOrigin → String
  | .coreSlot => "coreSlot"
  | .sizeOf => "sizeOf"
  | .uniqueType => "uniqueType"
  | .uniquePredicate => "uniquePredicate"
  | .casePattern => "casePattern"
  | .eachDefineDomain => "eachDefineDomain"
  | .claimBinding => "claimBinding"
  | .multiChooseDomain => "multiChooseDomain"
  | .multiGeneralizedDomain => "multiGeneralizedDomain"
  | .caseBindingDomain => "caseBindingDomain"

private def phraseKindStr : PhraseKind → String
  | .phrase _ => "phrase"
  | .word _ => "word"
  | .lead _ => "lead"
  | .relation _ => "relation"
  | .punct _ => "punct"
  | .binderComma => "binderComma"
  | .label => "label"
  | .heading => "heading"
  | .operationPhrase => "operationPhrase"
  | .dropped => "dropped"

private def refusalReasonStr : RefusalReason → String
  | .coreGap => "coreGap"
  | .coreUnread => "coreUnread"
  | .tokenProblem => "tokenProblem"
  | .tokenGap => "tokenGap"

private def spanJson (sp : Span) : Json :=
  json% [$(sp.start), $(sp.stop)]

private def joinPhraseSpans (source : String) (spans : List Span) : String :=
  match spans with
  | [] => ""
  | first :: rest =>
    let (_, acc) := rest.foldl (init := (first, sliceText source first)) fun (prev, s) cur =>
      let piece := sliceText source cur
      let sep := if prev.stop == cur.start then "" else " "
      (cur, s ++ sep ++ piece)
    acc

private partial def outcomeJson (source : String) : SentenceOutcome → Json
  | .refused r =>
    let (extJson, txt) := match r.extent? with
      | some sp => (spanJson sp, sliceText source sp)
      | none => (Json.null, "")
    json% {
      "status": "refused",
      "form": $(r.form.toString),
      "extent": $(extJson),
      "text": $(txt),
      "reason": $(refusalReasonStr r.reason),
      "why": $(r.why)
    }
  | .ok s =>
    let (extJson, txt) := match s.extent? with
      | some sp => (spanJson sp, sliceText source sp)
      | none => (Json.null, "")
    let formulasJson := s.formulas.map fun f =>
      let (fStart, fStop, fText) := match f.span? with
        | some sp => (sp.start, sp.stop, sliceText source sp)
        | none => (0, 0, "")
      json% {
        "text": $(fText),
        "start": $(fStart),
        "stop": $(fStop),
        "role": $(roleStr f.role),
        "origin": $(originStr f.origin),
        "hasCoreSlot": $(f.slot?.isSome),
        "hasSyntax": $(!f.stx.isMissing)
      }
    let bindersJson := s.binders.map fun b =>
      let (bStart, bStop, bText) := match b.span? with
        | some sp => (sp.start, sp.stop, sliceText source sp)
        | none => (0, 0, "")
      json% {
        "name": $(b.name.toString),
        "text": $(bText),
        "start": $(bStart),
        "stop": $(bStop),
        "hasSyntax": $(!b.stx.isMissing)
      }
    let phrasesJson := s.phrases.map fun p =>
      let pieceTexts := p.spans.map (sliceText source)
      json% {
        "kind": $(phraseKindStr p.kind),
        "text": $(joinPhraseSpans source p.spans),
        "pieces": $(pieceTexts),
        "spans": $(p.spans.map spanJson)
      }
    let citationsJson := s.citations.map fun c =>
      let (cStart, cStop, cText) := match c.span? with
        | some sp => (sp.start, sp.stop, sliceText source sp)
        | none => (0, 0, "")
      json% {
        "text": $(cText),
        "resolved": $(c.resolved.toString),
        "start": $(cStart),
        "stop": $(cStop)
      }
    let childrenJson := s.children.map (outcomeJson source)
    json% {
      "status": "ok",
      "form": $(s.form.toString),
      "innerForms": $(s.innerForms.map (·.toString)),
      "extent": $(extJson),
      "text": $(txt),
      "frameOnly": $(s.frameOnly),
      "formulas": $(formulasJson),
      "binders": $(bindersJson),
      "phrases": $(phrasesJson),
      "citations": $(citationsJson),
      "hasNestedBlock": $(s.nestedBlock?.isSome),
      "children": $(childrenJson)
    }

private def proofJson (source : String) (p : ProofExtraction) : Json :=
  json% {
    "name": $(p.name.toString),
    "start": $(p.start),
    "stop": $(p.stop),
    "sentences": $(p.sentences.map (outcomeJson source))
  }

private partial def runCommands (parseOnly : Bool)
    (proofsRef : IO.Ref (Array ProofExtraction))
    (messages : IO.Ref MessageLog) : Frontend.FrontendM Unit := do
  let (cmd, parsed) ← ArtaCli.parseNextCommand
  messages.modify (· ++ parsed)
  if parseOnly && ArtaCli.declares cmd then
    let found ← Frontend.runCommandElabM (Command.liftCoreM (extractCommand cmd))
    proofsRef.modify (· ++ found)
  else
    let logged ← Frontend.runCommandElabM
      (Lean.Elab.Tactic.GuardMsgs.runAndCollectMessages cmd)
    Frontend.setMessages logged
    let found ← Frontend.runCommandElabM (Command.liftCoreM (extractCommand cmd))
    proofsRef.modify (· ++ found)
  unless Parser.isTerminalCommand cmd do
    runCommands parseOnly proofsRef messages

private def probeFile (parseOnly : Bool) (file : String) : IO Json := do
  let path := System.FilePath.mk file
  let setup ← ArtaCli.interpretedFileSetup path
  let snapshot ← ArtaCli.SourceSnapshot.read path
  let source := snapshot.sourceFile.normalized
  let proofsRef ← IO.mkRef #[]
  let { messages, .. } ← ArtaCli.elaborateWith path setup (input? := some snapshot.sourceFile.raw)
    (runCommands parseOnly proofsRef)
  let errors := (messages.toList.filter (·.severity == .error)).length
  let proofs ← proofsRef.get
  return json% {
    "file": $(file),
    "parseOnly": $(parseOnly),
    "errors": $(errors),
    "proofs": $(proofs.map (proofJson source))
  }

unsafe def main (args : List String) : IO UInt32 := do
  let (parseOnly, files) := match args with
    | "--parse-only" :: rest => (true, rest)
    | rest => (false, rest)
  if files.isEmpty then
    IO.eprintln "usage: sentence_parts_probe.lean [--parse-only] FILE..."
    return 2
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let mut results : Array Json := #[]
  for f in files do
    results := results.push (← probeFile parseOnly f)
  IO.println (Json.arr results).compress
  return 0

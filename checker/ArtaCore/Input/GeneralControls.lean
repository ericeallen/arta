import ArtaCore.Input.Run

/-! Regression controls for the library registry, input-driven production and
independent checking. Interfaces come from statements, library policy and named
input lemmas; none is inferred from a produced term. -/
namespace Mathlib.Tactic.Ring
theorem injectedAfterLibrary : True := True.intro
end Mathlib.Tactic.Ring

namespace ArtaCore.Input.GeneralControls
open Lean Meta Elab Term Command

axiom hiddenProposition : Prop
@[simp] axiom hiddenResult : hiddenProposition

private def parseType (text : String) : TermElabM Expr := do
  let stx ← match Parser.runParserCategory (← getEnv) `term text with
    | .ok s => pure s
    | .error e => throwError "{e}"
  instantiateMVars (← elabTermAndSynthesize stx none)

private def test (name : Name) (statement : String) (premises : Array String)
    (expectedError : Option String := none)
    (replayRefusals : Array (Array String × String) := #[]) : TermElabM Unit := do
  let env ← getEnv
  let statement ← parseType statement
  let roots := constants statement ++ (#[``Nat.zero_add] ++ generalInterfaceSeeds).foldl (·.insert ·) {}
  let interface ← interfaceFromRoots env roots (generalClosers) #[]
  forallTelescope statement fun _ goal => do
    let ctx ← getLCtx
    let c : Context := {
      interface := interface
      signature := interface.signature
      telescope := ctx
      leaves := #[]
      producer := some (produceGeneral env) }
    let error ← try
      let (_, produced) ← (checkCloser c name premises goal).run {}
      let leaves := produced.generatedLeaves.map fun (path, term) => {path, term : Leaf}
      -- Keep the witness fixed. A new search could use the extra credit or fail
      -- before the independent check ever sees the missing one.
      let replay := fun credits => (checkProducedJustification {c with leaves, producer := none}
        (.closer name credits) goal).run {}
      discard <| replay premises
      for (credits, expected) in replayRefusals do
        let refusal ← try
          discard <| replay credits
          pure none
        catch ex => pure (some (← ex.toMessageData.toString))
        let some message := refusal | throwError "replay unexpectedly accepted {credits}"
        unless message.startsWith expected do throwError "wrong replay refusal: {message}"
        logInfo m!"REPLAY REFUSED {name} {credits}: {expected}"
      pure none
    catch ex => pure (some (← ex.toMessageData.toString))
    match expectedError, error with
    | none, none => logInfo m!"GENERAL PASS {name} {premises}"
    | some expected, some actual =>
      unless (actual.splitOn expected).length > 1 do throwError "wrong refusal: {actual}"
      logInfo m!"GENERAL REFUSED {name}: {expected}"
    | none, some error => throwError "general closer {name} failed: {error}"
    | some _, none => throwError "general closer {name} unexpectedly accepted"

elab "#general_controls" : command => liftTermElabM do
  let library := generalClosers
  if library.any (fun c => c.theory.contains ``Mathlib.Tactic.Ring.injectedAfterLibrary) then
    throwError "author declaration enlarged a library theory"
  logInfo "GENERAL REGISTRY remains fixed after an author extends a tactic namespace"
  unless library.size == 9 do throwError "registry must declare exactly nine general closers"
  for closer in library do
    unless closer.theory.toList.eraseDups.length == closer.theory.size do
      throwError "duplicate result in library theory {closer.name}"
    if closer.theory.any (fun n => (`Corpus).isPrefixOf n) then throwError "pilot theorem in closer theory"
    logInfo m!"LIBRARY THEORY {closer.name}: {closer.theory.size}"
  test `rw "∀ (x y : Nat) (h : x = y), x + 1 = y + 1" #["h"]
  test `rw "∀ (a b : Nat) (other : a = b), a + 2 = b + 2" #["other"]
  test `rw "∀ (x y : Nat) (h : 0 + x = y), x = y" #["Nat.zero_add", "h"]
  test `«simp only» "∀ (x : Nat), 0 + x = x" #["Nat.zero_add"]
  test `ring "∀ (x y : Int), (x + y)^2 = x^2 + 2*x*y + y^2" #[]
  test `linarith "∀ (a b : Rat) (h : a ≤ b), a + 1 ≤ b + 1" #["h"]
  let credit := "‹2 < re s›"
  test `linarith "∀ (s : ℂ) (h : 2 < re s) (unused : 3 < re s), 1 < re s" #[credit]
    (replayRefusals := #[(#[], "fact or variable outside telescope:"),
                         (#[credit, "unused"], "cited fact does not occur:")])
  test `nlinarith "∀ (x : Rat), 0 ≤ x^2 + 1" #[]
  test `omega "∀ (a b : Nat) (h : a ≤ b), a + 1 ≤ b + 1" #["h"]
  test `norm_num "(2 : Rat) + 3 = 5" #[]
  test `trans "∀ (a b c : Nat) (h : a = b) (k : b = c), a = c" #["h", "k"]
  test `absurd "∀ (p : Prop) (h : p) (k : ¬p), False" #["h", "k"]
  test `rw "∀ (x y : Nat) (h : x = y), x + 1 = y + 1" #[] (some "rw needs")
  test `omega "∀ (a b : Nat) (h : a ≤ b), a + 1 ≤ b + 1" #[] (some "omega")
  test `«simp only» "hiddenProposition" #[] (some "simp")
  test `«simp only» "∀ (p : Prop) (h : p), (0 : Nat) = 0" #["h"] (some "cited fact does not occur")

open Complex (re) in
#general_controls
end ArtaCore.Input.GeneralControls

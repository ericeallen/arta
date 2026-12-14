import ConLeche.Cached.Decls
import ConLeche.Frontend.Prelude

/-! # Challenge-solution provider checker

Verify that a provider's solution wire stream type-checks under ConLeche and discharges every
designated theorem header in its challenge stream. `checkProvider` checks independent declaration
counts, confirms the challenge's justifiable headers match `p.designated` without duplicates, and
requires every designated header to appear as a `.thmDecl` in `solution`, returning a
`CheckedProvider` carrying `solutionChecked` and `challengeChecked` for model soundness. -/
namespace ArtaModules
open ConLeche ConLeche.Cached

/-- The counts come from Arta's format decoder on the same frozen inputs. -/
structure ProviderRequest where
  challenge : ByteArray
  challengeCount : Nat
  solution : ByteArray
  solutionCount : Nat
  designated : Array Name

/-- Verified challenge and solution streams together with ConLeche's check equalities. -/
structure CheckedProvider where
  private mk ::
  challenge : Array Declaration
  solution : Array Declaration
  headers : Array Name
  solutionEnv : Env
  challengeEnv : Env
  solutionChecked : checkDecls .verified natOpPinSets maxNatSizeDefault solution = .ok solutionEnv
  challengeChecked : checkChallenge .verified natOpPinSets maxNatSizeDefault solution challenge = .ok challengeEnv

/-- Parse a ConLeche wire stream and verify its declaration count matches `expected` (> 0). -/
private def counted (bytes : ByteArray) (expected : Nat) : Except CheckError (Array Declaration) := do
  let raw ← (Frontend.parseBytes bytes).mapError Prod.fst
  if expected == 0 || raw.decls.size != expected then throw (.internal "independent wire count differs")
  return raw.decls

/-- The two premises of con-leche's solution theorem, with the justified statements
bound to the shaped headers and to real theorem implementations in the solution. -/
def checkProvider (p : ProviderRequest) : Except CheckError CheckedProvider := do
  let pre ← Frontend.builtinPreludeE.mapError (fun _ => .internal "pinned prelude did not decode")
  let challenge := Frontend.preparePrelude pre (← counted p.challenge p.challengeCount)
  let solution := Frontend.preparePrelude pre (← counted p.solution p.solutionCount)
  let headers := challenge.filterMap fun d => (justifiable (sideRecord d)).map (·.name)
  unless headers.size == p.designated.size && p.designated.toList.eraseDups == p.designated.toList &&
      p.designated.all headers.contains do throw (.invalid "justified headers differ from the designation")
  for n in headers do
    unless solution.any (fun | .thmDecl cv _ => cv.name == n | _ => false) do
      throw (.invalid s!"missing theorem implementation for {n}")
  match hs : checkDecls .verified natOpPinSets maxNatSizeDefault solution with
  | .error (e, _) => throw e
  | .ok s =>
    match hc : checkChallenge .verified natOpPinSets maxNatSizeDefault solution challenge with
    | .error (e, _) => throw e
    | .ok c => return ⟨challenge, solution, headers, s, c, hs, hc⟩

end ArtaModules

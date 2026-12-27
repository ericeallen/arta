import ArtaCore.Input.ParserRun

/-! Names a text chooses or cites, read as binders.

* an induction arm's case binders were never checked as chosen names, `Case hypothesis + 1`, and
  were not in scope, so `, and call this ihk` inside `Case k + 1` passed;
* a dotted name was checked whole, `, and call this this.left`, though the reader resolves its
  first component, `this`;
* a variable a proof's `Let` introduces stands under a ticket, so `By r` passed over it to reach a
  result `r`.

Each is refused when the proof is parsed; the controls parse. -/
namespace ArtaCore.Input.NameControls
open Lean Meta Elab Term Command

namespace Results
/-- A result named as a proof's variable will be. -/
theorem r : (0 : Nat) = 0 := rfl
end Results

private def refuses (label fragment : String) (action : TermElabM Unit) : TermElabM Unit := do
  let saved ← Term.saveState
  let failure ← try action; pure none catch e => pure (some (← e.toMessageData.toString))
  saved.restore (restoreInfo := true)
  match failure with
  | some message =>
    if message.contains fragment then logInfo m!"NAME_REFUSED/{label}: {fragment}"
    else logError m!"{label}: expected {fragment}, got {message}"
  | none => logError m!"{label}: accepted, expected {fragment}"

private def accepts (label : String) (action : TermElabM Unit) : TermElabM Unit := do
  let saved ← Term.saveState
  let failure ← try action; pure none catch e => pure (some (← e.toMessageData.toString))
  saved.restore (restoreInfo := true)
  match failure with
  | some message => logError m!"{label}: refused: {message}"
  | none => logInfo m!"NAME_ACCEPTED/{label}"

private def induction (arm body : String) : String :=
  s!"Theorem names\n  Then ∀ n : ℕ, n = n\nProof\n  Let n ∈ ℕ\n  We use induction on n\n  Case 0\n    Then 0 = 0 := Eq.refl 0\n  Case {arm}\n{body}"

elab "#name_controls" : command => liftTermElabM do
  let ambient ← getEnv
  let roots := NameSet.ofList [``Nat.recAux, ``Nat.rec, ``Nat.strongRecOn,
    ``Nat, ``Eq, ``Eq.refl, ``HAdd.hAdd, ``instHAdd, ``OfNat.ofNat,
    ``instOfNatNat, ``instAddNat, ``congrArg, ``Rule.note, ``Results.r]
  let signature ← match closure ambient roots with
    | .ok signature => pure signature
    | .error message => throwError "{message}"
  let interface : Interface := {
    ambient, signature, base := signature
    results := signature, rawKinds := pilotRawKinds,
    eliminators := Parser.inductionEliminators }
  let allEq ← withLocalDeclD `n (Lean.mkConst ``Nat) fun n => do mkForallFVars #[n] (← mkEq n n)
  let parse := fun (source : String) => do discard <| Parser.parseProof source (some (interface, allEq))
  let step := "    Then n + 1 = n + 1 := Eq.refl (n + 1)\n"
  accepts "control: `Case n + 1`" (parse (induction "n + 1" step))
  withLocalDeclD `k (Lean.mkConst ``Nat) fun _ => do
    refuses "a case field repeats an unconsumed variable" "earlier binder `k`"
      (parse (induction "k + 1" "    Then k + 1 = k + 1 := Eq.refl (k + 1)\n"))
  -- An induction on n goes on with n beside aₙ, as before it, and no other sentence binds n there.
  let beside (sentences : String) :=
    s!"Theorem beside\n  Then ∀ n : ℕ, n = n\nProof\n  Let n ∈ ℕ\n  Let aₙ = 0\n{sentences}"
  let cases (field : String) := s!"  Case 0\n    Then 0 = 0 := Eq.refl 0\n  Case {field} + 1\n    Then {field} + 1 = {field} + 1 := congrArg Nat.succ ih\n"
  accepts "`Case n + 1` of an induction on n beside aₙ" (parse (beside ("  We use induction on n\n" ++ cases "n")))
  accepts "control: `Case k + 1` there" (parse (beside ("  We use induction on n\n" ++ cases "k")))
  accepts "strong induction on n beside aₙ" (parse (beside "  We use strong induction on n\n  Then n = n := Eq.refl n\n"))
  refuses "`Case n + 1` of an induction on m beside aₙ" "aₙ already has a meaning here, and n does not change it"
    (parse ("Theorem beside\n  Then ∀ n : ℕ, n = n\nProof\n  Let m ∈ ℕ\n  Let aₙ = 0\n  We use induction on m\n" ++ cases "n"))
  refuses "`Case hypothesis + 1`" "reserved name" (parse (induction "hypothesis + 1"
    "    Then hypothesis + 1 = hypothesis + 1 := Eq.refl (hypothesis + 1)\n"))
  refuses "`, and call this ihk` inside `Case k + 1`" "reserved name" (parse (induction "k + 1"
    "    We have 0 = 0, and call this ihk\n      := Eq.refl 0\n    By ihk, k + 1 = k + 1 := congrArg (fun _ ↦ k + 1) ihk\n"))
  let zeroEq ← mkEq (mkNatLit 0) (mkNatLit 0)
  let parseZero := fun (source : String) => do discard <| Parser.parseProof source (some (interface, zeroEq))
  refuses "`, and call this this.left`" "reserved name" (parseZero
    "Theorem dotted\n  Then 0 = 0\nProof\n  We have 0 = 0, and call this this.left\n    := Eq.refl 0\n  By this.left, 0 = 0, as desired\n    := this.left\n")
  accepts "control: `, and call this h.left`" (parseZero
    "Theorem dottedc\n  Then 0 = 0\nProof\n  We have 0 = 0, and call this h.left\n    := Eq.refl 0\n  By h.left, 0 = 0, as desired\n    := h.left\n")
  let adjacent (first second : String) :=
    s!"Theorem adjacent\n  Then 0 = 0\nProof\n  {first}\n  {second}\n  Then 0 = 0 := Eq.refl 0\n"
  refuses "a definition reuses a fact" "earlier binder `h`" (parseZero
    (adjacent "We have 0 = 0, and call this h := Eq.refl 0" "Let h = 3"))
  refuses "a label reuses a definition equation" "earlier binder `x_def`" (parseZero
    (adjacent "Let x = 0" "We have 0 = 0, and call this x_def := Eq.refl 0"))
  refuses "a phrase repeats an in-scope phrase" "choose a new name" (parseZero
    (adjacent "We have 0 = 0, and call this the zero hypothesis := Eq.refl 0"
      "We have 0 = 0, and call this the zero hypothesis := Eq.refl 0"))
  refuses "an induction expression names an earlier definition" "earlier binder `m`" (parseZero
    (adjacent "Let m = 0" "We use strong induction on m = 1"))
  refuses "a definition of the subscript of a name in scope" "aₙ already has a meaning here, and n does not change it" (parseZero
    (adjacent "Let aₙ = 0" "Let n = 0"))
  accepts "control: the subscript first, then the name" (parseZero (adjacent "Let n = 0" "Let aₙ = 0"))
  -- An unnamed value passes over a letter that a name in scope has below the line, as over one in scope.
  let unnamed (first last : String) := parseZero
    s!"Theorem unnamed\n  Then 0 = 0\nProof\n  Let {first} = 0\n  We use strong induction on 0 + 0\n  Let {last} = 0\n  Then 0 = 0 := Eq.refl 0\n"
  accepts "an unnamed value beside aₙ" (unnamed "aₙ" "c")
  for (first, value) in [("aₙ", "m"), ("n", "m"), ("b", "n")] do
    refuses s!"the value beside {first} is {value}" s!"the earlier binder `{value}` is still in scope" (unnamed first value)
  let strong (target body : String) := s!"Theorem strong_names\n  Then 0 = 0\nProof\n  We use strong induction on {target}\n{body}\n"
  let byRefl := "  Then 0 = 0 := Eq.refl 0"
  for target in ["this = 0", "hypothesis = 0"] do
    refuses s!"reserved strong induction value {target}" "reserved name" (parseZero (strong target byRefl))
  refuses "strong induction value shadows a global result" "cannot cite the variable"
    (parseZero (strong "r = 0" "  By r, 0 = 0 := Results.r"))
  refuses "reserved name inside the arm" "reserved name"
    (parseZero (strong "r = 0" "  Let ihr = 0\n  Then 0 = 0 := Eq.refl 0"))
  let nested (v : String) := induction "k + 1"
    s!"    We have k = k, and call this hk := ih\n    We use strong induction on {v} = 0 + 0\n    By hk, k + 1 = k + 1 := And.left (And.intro (congrArg Nat.succ hk) ih)\n"
  for v in ["n", "m"] do
    accepts s!"inner induction on {v}" (parse (nested v))
  accepts "let reuses a consumed target" (parse (induction "k + 1"
    "    Let n = k\n    By n_def, k + 1 = k + 1 := And.left (And.intro (congrArg Nat.succ ih) n_def)\n"))
  refuses "the arm's own field is still in scope" "earlier binder `k`" (parse (nested "k"))
  let allZero ← withLocalDeclD `r (Lean.mkConst ``Nat) fun r => mkForallFVars #[r] zeroEq
  refuses "`By r` past the variable `r` to the result `r`" "cannot cite the variable" (do
    discard <| Parser.parseProof
      "Theorem cites\n  Then ∀ r : ℕ, 0 = 0\nProof\n  Let r : ℕ\n  By r, 0 = 0, as desired\n    := Results.r\n"
      (some (interface, allZero)))

  let inArm (target first second : String) :=
    s!"Theorem names\n  Then ∀ {target} : ℕ, 0 = 0\nProof\n  Let {target} ∈ ℕ\n  We use induction on {target}\n  Case 0\n{first}\n  Case k + 1\n{second}\n"
  let successor := "    Then 0 = 0 := ih"
  let runArm (source : String) (book : Interface := interface) := do
    Parser.parseProof source (some (book, allZero))
  refuses "a consumed r still denotes the arm's variable" "cannot cite the variable"
    (discard <| runArm (inArm "r" "    By r, 0 = 0 := Results.r" successor))
  accepts "the global result is visible without a local r"
    (discard <| runArm (inArm "n" "    By r, 0 = 0 := Results.r" successor))
  let withRing := {interface with closers := #[{name := `ring, theory := #[]}]}
  for (name, isTerm) in [("ring", true), ("n", false)] do
    let parsed ← runArm (inArm name "    Then 0 = 0 := ring" successor) withRing
    let .let _ _ (.cases _ _ _ _ arms) := parsed.proof.tree | throwError "missing the induction"
    let .show _ _ just := arms[0]!.2.2 | throwError "missing the base case"
    if (just matches .term "ring") == isTerm then
      logInfo m!"NAME_ACCEPTED/ring in the base case of induction on {name}"
    else logError m!"wrong binding for ring in induction on {name}"
  let notPremise := "    Suppose not, and call this h\n    By h, 0 = 0 := h"
  refuses "a consumed not remains a data variable" "type expected, got\n  (not : ℕ)"
    (discard <| runArm (inArm "not" notPremise successor))
  refuses "without the variable the fixed phrase names nothing" "names nothing"
    (discard <| runArm (inArm "n" notPremise successor))

open Results in
#name_controls

end ArtaCore.Input.NameControls

import Lean

/-!
# A goal as the text writes it

"Then φ k, as desired" closes the goal "there exists k such that φ k" where the text has a k: the letter
of the ∃ says which object the claim is about (the Definition, §6.5). The letter is that of the statement
or the claim that writes the ∃ itself (`ownWords`). A definition gives none. A proof cannot be asked for it. The
kernel reads no name of a bound variable, and takes one proposition for another that it converts to, so a goal
as a proof records it can write any letter, itself or by a definition of its own choice.

The walk of a proof (`ArtaReader.Validate`) therefore keeps, beside the goal that the proof records, the
goal that the text writes, and reads the letters of that one. It is made of the text's words alone, and of
what the text says of the variables that they name (`Said`): nothing of the recorded goal enters it.
-/

namespace Arta

open Lean Meta

/-- `a`, in a goal as the text writes it, where the proof chose `a`. Nothing that reads a letter unfolds this,
so no ∃ that `a` writes gives one; the goal is still the same proposition. -/
@[irreducible] def notWritten.{u} {α : Sort u} (a : α) : α := a

/-- `e`, of the type `type`, as a value that the proof chose (`notWritten`). -/
def mkNotWritten (type e : Expr) : MetaM Expr :=
  return mkApp2 (mkConst ``notWritten [← getLevel type]) type e

/-- The type of a variable, or a proposition, of which the text does not say what it is. -/
opaque Unsaid.{u} : Sort u

/-- What the text says of a variable that it introduces. Its words are read where each variable is what the text says
it is, and so are these. -/
structure Said where
  /-- The variable's type, where the walk can read it in the text. -/
  type? : Option Expr := none
  /-- What the variable is, where the text says so: the value of a definition, or the one that a case gives. -/
  value? : Option Expr := none
  /-- What the proof has for the variable here, where the text gives it no value, and the proof has replaced it. -/
  recorded? : Option Expr := none
  deriving Inhabited

/-- The variable's type where the text's words are read. -/
def Said.type (said : Said) : Expr := said.type?.getD (mkConst ``Unsaid [.one])

/-! ## The letters

A claim's own words write an ∃ where it stands in what they claim, behind "for every", "if", "and" and the like: not where
a definition writes it, nor in an argument of one. The binder of such an ∃ has a name of its own form in a written goal, put
there as the claim is read, and nowhere else (`Goal.stated`). So whatever a step brings into the goal afterwards, by unfolding
a definition or by putting a value for a variable, has no letter. -/

/-- The name of an ∃'s binder in a written goal that says of its letter `x` whether a claim's own words write it. No text
can write this name. -/
private def saidLetter (x : Name) (own : Bool) : Name := .num (.str x "claimed") own.toNat

/-- What `saidLetter` says by the name `binder`, if it says something. -/
private def saidLetter? : Name → Option (Name × Bool)
  | .num (.str x "claimed") own => some (x, own == 1)
  | _ => none

/-- The letter that a claim's own words write for an ∃, whose binder has the name `binder` in a written goal. -/
def letterOf? (binder : Name) : Option Name := do
  let (x, own) ← saidLetter? binder
  guard own
  return x

/-- Whether `e` is `∃ x : τ, ·` or `∃! x : τ, ·` without its property. -/
private def bindsExistential (e : Expr) : Bool := e.isAppOfArity ``Exists 1 || e.isAppOfArity `ExistsUnique 1

/-- `e` where the binder of each ∃ is `rename` of what it was. -/
private partial def renamingLetters (rename : Name → Name) (e : Expr) : Expr :=
  e.replace fun
    | .app ex (.lam x type body bi) =>
      if bindsExistential ex then
        some (.app (renamingLetters rename ex) (.lam (rename x) (renamingLetters rename type) (renamingLetters rename body) bi))
      else none
    | _ => none

/-- `e`, a claim in the text's words, where each ∃ that these write themselves has its letter (`letterOf?`). -/
partial def ownWords (e : Expr) : Expr :=
  match e with
  | .mdata data body => .mdata data (ownWords body)
  | .forallE x type body bi => .forallE x type (ownWords body) bi
  | .lam x type body bi => .lam x type (ownWords body) bi
  | .app f a =>
    if bindsExistential f then
      match a with
      | .lam x type body bi => .app f (.lam (if (saidLetter? x).isSome then x else saidLetter x true) type (ownWords body) bi)
      | _ => e
    -- "And", "if and only if", and the list of conditions that are equivalent or form a chain (`Conditions`).
    else if e.isAppOfArity ``And 2 || e.isAppOfArity ``Iff 2 || e.isAppOfArity ``List.cons 3 then
      .app (.app f.appFn! (ownWords f.appArg!)) (ownWords a)
    else if e.isAppOfArity `Arta.Equivalent 1 || e.isAppOfArity `Arta.Implications 1 then .app f (ownWords a)
    else e
  | _ => e

/-- `e`, a written goal, for the words of a claim that say it again, as "the desired result" does: an ∃ in it that has no
letter gets none where these words are read as a claim (`ownWords`), since they do not write it. -/
def otherWords (e : Expr) : Expr :=
  renamingLetters (fun x => if (saidLetter? x).isSome then x else saidLetter x false) e

/-- `e`, a written goal, for any other words that say it, as those of a definition's value. These claim nothing, so no ∃ in
it has a letter there. -/
def noLetters (e : Expr) : Expr :=
  renamingLetters (fun x => saidLetter (((saidLetter? x).map (·.1)).getD x) false) e

/-- `e`, a written goal, with the names that the words and the definitions write. -/
def plainWords (e : Expr) : Expr := renamingLetters (fun x => ((saidLetter? x).map (·.1)).getD x) e

/-- The goal that the walk of a proof is at.

Whoever makes one says what the text writes there. So a place where the walk takes a goal from the proof
cannot take the proof's letters with it. -/
structure Goal where
  private mk ::
  /-- The goal as the proof records it. -/
  recorded : Expr
  /-- The goal as the text writes it: the same proposition, in the text's words. None where the walk does not
  know it. Its variables are those of the text, each of which is what the text says of it (`Said`), whatever the
  proof has for it here. -/
  written? : Option Expr
  deriving Inhabited

/-- What reads no letter reads the goal as the proof records it. -/
instance : Coe Goal Expr := ⟨Goal.recorded⟩

namespace Goal

/-- The goal that the proof records as `recorded` and the text writes as `written?`. -/
def of (recorded : Expr) (written? : Option Expr) : Goal := { recorded, written? }

/-- The goal that the proof records as `recorded` and a statement or a claim of the text states, in the words `written?`: only
these give the letters of an ∃. -/
def stated (recorded : Expr) (written? : Option Expr) : Goal := .of recorded (written?.map ownWords)

/-- The same goal, as the proof records it next. -/
def restated (goal : Goal) (recorded : Expr) : Goal := { goal with recorded }

end Goal

end Arta

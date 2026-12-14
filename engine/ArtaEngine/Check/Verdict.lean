module

public section
/-! The public outcomes of a check, each said once. A check ends in one of three ways: this module
gives each its word and its exit status, and every record, label and driver takes them from here.
It imports nothing but `Init`, so that a driver outside the trusted runtime compiles the same file. -/
namespace ArtaEngine.Check

/-- The whole public vocabulary of outcomes. A verdict is what is left of a result when its value
and its cause are forgotten. -/
inductive Verdict where
  | accepted | refused | noVerdict
  deriving DecidableEq, Repr

/-- The word a verdict prints. -/
def Verdict.word : Verdict → String
  | .accepted => "accepted"
  | .refused => "refused"
  | .noVerdict => "no verdict"

/-- The process status of a verdict. No other status is a verdict. -/
def Verdict.exit : Verdict → UInt32
  | .accepted => 0
  | .refused => 1
  | .noVerdict => 2

def Verdict.all : List Verdict := [.accepted, .refused, .noVerdict]

theorem Verdict.mem_all (v : Verdict) : v ∈ Verdict.all := by cases v <;> decide

/-- The verdict an Arta process reported: its word and a newline as the whole of its standard
output, with that word's own status. Anything else is no report, which its reader takes as no
verdict. -/
def Verdict.ofReport (status : UInt32) (stdout : String) : Option Verdict :=
  Verdict.all.find? fun v => v.exit == status && stdout == v.word ++ "\n"

/-- How an acceptance is qualified: outright, relative to the holes it cites, against a statement
book, or by the modular tier pending replay. -/
inductive Qualification where
  | unconditional | relative | statementBook | modular
  deriving DecidableEq, Repr

/-- What follows the word `accepted` in the public label of a qualified acceptance. -/
def Qualification.suffix : Qualification → String
  | .unconditional => ""
  | .relative => ", relative to these holes"
  | .statementBook => " (statement book)"
  | .modular => " (modular), pending replay"

def Qualification.all : List Qualification := [.unconditional, .relative, .statementBook, .modular]

theorem Qualification.mem_all (q : Qualification) : q ∈ Qualification.all := by cases q <;> decide

/-- The stages of a check, in running order. A check that stops names the stage it stopped in. -/
inductive Stage where
  | arguments | installation | statementInput | shape | target | challenge | display
  | proofInput | proofText | kernel | page | policy | driver
  deriving DecidableEq, Repr

def Stage.label : Stage → String
  | .arguments => "arguments"
  | .installation => "installation"
  | .statementInput => "statement input"
  | .shape => "statement shaping"
  | .target => "target"
  | .challenge => "challenge"
  | .display => "statement display"
  | .proofInput => "proof input"
  | .proofText => "proof text"
  | .kernel => "kernel"
  | .page => "statement page"
  | .policy => "unconditional replay"
  | .driver => "driver"

def Stage.all : List Stage :=
  [.arguments, .installation, .statementInput, .shape, .target, .challenge, .display,
   .proofInput, .proofText, .kernel, .page, .policy, .driver]

theorem Stage.mem_all (s : Stage) : s ∈ Stage.all := by cases s <;> decide

end ArtaEngine.Check

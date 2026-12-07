import Init

namespace Arta.Kernel

/-- The only public verdicts. An interrupted run has no completed verdict record. -/
inductive Verdict where
  | accepted
  | refused (reason : String)
  | noVerdict (reason : String)
  deriving Repr, BEq

inductive Checker where
  | agua | ron | leche
  deriving BEq

def Checker.label : Checker → String
  | .agua => "con-agua"
  | .ron => "con-ron"
  | .leche => "con-leche"

private def outcomeLine (checker : Checker) (line : String) : Bool :=
  let body := (line.dropPrefix (checker.label ++ ": ")).toString
  ["accept", "accepted", "rejected", "invalid", "declined", "not implemented yet",
   "error", "exhausted", "INTERNAL PANIC"].any fun t =>
    body == t || body.startsWith (t ++ ":") || body.startsWith (t ++ " ")

def verifiedDeclarationCount (checker : Checker) (out : IO.Process.Output) : Option Nat := do
  let pre := checker.label ++ ": accepted "
  let post := " declarations (--verified)\n"
  guard (checker != .agua && out.exitCode == 0 && out.stdout.startsWith pre && out.stdout.endsWith post)
  let digits := (out.stdout.dropPrefix pre |>.dropSuffix post).toString
  let n ← digits.toNat?
  guard (n > 0 && toString n == digits)
  return n

private def splitLast (s delimiter : String) : Option (String × String) :=
  match (s.splitOn delimiter).reverse with
  | last :: left@(_ :: _) => some (delimiter.intercalate left.reverse, last)
  | _ => none

private def verifiedMessage (checker : Checker) (line : String) : Option String := do
  let (body, time) ← splitLast line " (--verified)"
  unless time.isEmpty do
    guard (time.startsWith " t=" && time.endsWith "s")
    let [sec, ms] := (time.dropPrefix " t=" |>.dropSuffix "s").toString.splitOn "." | none
    guard (sec.toNat?.isSome && ms.length == (if checker == .leche then 1 else 3) && ms.toNat?.isSome)
  return body

/-- A verified diagnostic can end with a fold position. Delimiters inside a quoted
    declaration name are part of the name. Consume the complete location if present. -/
private def withoutLocation (msg : String) : Option String := Id.run do
  let mut quoted := false
  for ⟨p, h⟩ in msg.positions do
    match p.get h with
    | '«' => quoted := true
    | '»' => quoted := false
    | ' ' =>
      let tail := msg.sliceFrom p
      if !quoted && tail.startsWith " [at " then
        unless tail.endsWith "]" do return none
        let loc := (tail.dropPrefix " [at " |>.dropSuffix "]").toString
        if loc.startsWith "fold position " then
          unless (loc.dropPrefix "fold position ").toString.toNat?.isSome do return none
        else
          let some (decl, digits) := splitLast loc ", fold position " | return none
          unless digits.toNat?.isSome do return none
          unless ["def ", "thm ", "theorem ", "axiom ", "opaque ", "inductive ", "quot "].any
              (fun kind => decl.startsWith kind && !(decl.dropPrefix kind).isEmpty) do return none
        return some (msg.sliceTo p).toString
    | _ => pure ()
  return some msg

private def reasons : List (String × String) :=
  (include_str "checker-reasons.tsv").splitOn "\n" |>.filterMap fun row =>
    match row.splitOn "\t" with
    | [kind, reason] => some (kind, reason)
    | _ => none

/-- The assembly prints literal ellipses. The verified second checkers fill the same
    diagnostic templates with the actual declaration names. Match all fixed parts in order. -/
private def templateMatches (pattern msg : String) : Bool :=
  match pattern.splitOn "…" with
  | [] => false
  | [whole] => msg == whole
  | first :: rest => msg.startsWith first && finish rest (msg.dropPrefix first).toString
where
  finish : List String → String → Bool
    | [], tail => tail.isEmpty
    | [last], tail => tail.endsWith last
    | part :: rest, tail =>
      match tail.splitOn part with
      | _ :: second :: more => finish rest (part.intercalate (second :: more))
      | _ => false

/-- The vendored checkers print a few frontend and certificate diagnostics differently
    from con-agua's fixed strings. Keep the tagged variants explicit. -/
private def verifiedReasons (checker : Checker) : List (String × String) :=
  [("reject", "type mismatch in declaration"), ("reject", "type mismatch"), ("reject", "unknown constant …")] ++
  match checker with
  | .ron => [("decline", "unsupported Nat.div/mod spelling: no pin variant matched"),
      ("decline", "application type mismatch"),
      -- sum_install.rs pads these two literal messages before the fold location.
      ("reject", "direct sum: invalid constructor return type" ++ "  "),
      ("reject", "direct sum: large eliminator with a non-propositional field" ++ String.ofList (List.replicate 13 ' '))]
  | .leche => [("decline", "nonstandard structural Nat operation (…)"),
      ("decline", "a declaration at a literal's name with another shape (…)"),
      ("decline", "unsupported Nat.div/mod spelling (…: no pin variant matched — …)"),
      ("reject", "duplicate declaration …"), ("reject", "type mismatch in definition …")]
  | .agua => []

private def knownReason (checker : Checker) (code : UInt32) (msg : String) : Bool :=
  let kind := if code == 1 then "reject" else "decline"
  if checker == .agua then (msg.isEmpty && code == 1) || reasons.contains (kind, msg)
  else
    (withoutLocation msg).any fun body =>
      (verifiedReasons checker ++ reasons).any fun (k, pattern) => k == kind && templateMatches pattern body

/-- The typed modular checker reports some arithmetic resource limits as invalid input.
    Its input classification must use the same pinned diagnostic inventory as replay. -/
def checkerResourceLimit (msg : String) : Bool :=
  reasons.any fun (kind, pattern) => kind == "resource" && templateMatches pattern msg

def checkerDeclines (checker : Checker) (msg : String) : Bool := knownReason checker 2 msg

def checkerVerdict (checker : Checker) (out : IO.Process.Output) : Verdict := Id.run do
  let who := checker.label
  let diagnostic := if checker == .agua then out.stdout else out.stderr
  let lines := (diagnostic.dropSuffix "\n").toString.splitOn "\n"
  let line := lines.getLast!
  let other := if checker == .agua then out.stderr else out.stdout
  let unknown := Verdict.noVerdict s!"{who} exited {out.exitCode}: {line} {out.stderr.trimAsciiEnd}"
  if out.exitCode == 0 then
    let ok := if checker == .agua then out.stdout == "accept\n" else (verifiedDeclarationCount checker out).isSome
    let contradictory := (out.stderr.splitOn "\n").any (outcomeLine checker)
    return if ok && !contradictory then .accepted else unknown
  unless diagnostic.endsWith "\n" do return unknown
  if (other.splitOn "\n").any (outcomeLine checker) || lines.dropLast.any (outcomeLine checker) ||
      (checker == .agua && lines.length != 1) then return unknown
  let labels := match checker, out.exitCode with
    | .agua, 1 => ["rejected"]
    | .agua, 2 => ["declined"]
    | _, 1 => ["invalid", "rejected"]
    | .ron, 2 => ["declined"]
    | .leche, 2 => ["declined", "not implemented yet"]
    | _, _ => []
  let some body := if checker == .agua then some line else verifiedMessage checker line | return unknown
  let checkerPrefix := if checker == .agua then "" else who ++ ": "
  for label in labels do
    let tag := checkerPrefix ++ label
    if body == tag || body.startsWith (tag ++ ": ") then
      let reason := if body == tag then "" else (body.dropPrefix (tag ++ ": ")).toString
      if knownReason checker out.exitCode reason then return .refused s!"{who}: {line}"
  return unknown

def crossCheck (primary second : Verdict) : Verdict :=
  match primary, second with
  | .refused veto, .noVerdict why | .noVerdict why, .refused veto =>
    .noVerdict (why ++ "\nchecker veto: " ++ veto)
  | .noVerdict why, _ | _, .noVerdict why => .noVerdict why
  | .accepted, .accepted => .accepted
  | .refused why, .accepted | .accepted, .refused why => .refused ("checker disagreement: " ++ why)
  | .refused why, .refused _ => .refused why

end Arta.Kernel

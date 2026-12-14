import Init

/-! # External kernel checker verdict classification

Classify raw subprocess outputs from the three independent kernel checkers (`con-agua`, `con-ron`,
and `con-leche`) into `accepted`, `refused`, or `noVerdict`, and combine two checker verdicts via
`crossCheck`.

**Fail-closed refusal matching.** Only an exact exit-0 acceptance line with no contradictory outcome
line on the other stream yields `.accepted`. A non-zero exit yields `.refused` only when its exit
code, label, and diagnostic match a pinned template from `checker-reasons.tsv` or `verifiedReasons`
(after stripping any `(--verified) t=…s` suffix and `[at …, fold position N]` location). Crashes,
resource limits, truncated output, or unknown errors become `.noVerdict` so operational failures
never look like mathematical rejections.

**Cross-check discipline (`crossCheck`).** Both checkers must return `.accepted` for an overall
`.accepted`. Any `.noVerdict` dominates `.accepted` and `.refused` (appending the veto when paired
with `.refused`), while `.accepted` against `.refused` reports a checker disagreement refusal.

**One decoder.** `decodeReply` reads a checker's output once into a `Reply`, which names the
inventory template a refusal or decline matched; `checkerVerdict` and the negative probe read that
value, and no consumer matches a checker's wording itself. The inventory is con-agua's
`scripts/reasons.tsv` at fa516c1d5fa4 (checker-reasons.tsv's header) with the variants
`verifiedReasons` lists for the vendored con-ron and con-leche.

**Parts.** `Verdict` and `Checker` define the output and checker enums; `Reply` is a decoded reply;
`verifiedDeclarationCount`, `withoutLocation`, `templateMatches`, `knownReason`,
`checkerResourceLimit`, `checkerDeclines`, `decodeReply`, `checkerVerdict` and
`negativeProbeVerdict` parse and classify outputs; `crossCheck` combines two verdicts.
-/
namespace Arta.Kernel

/-- The only public verdicts. An interrupted run has no completed verdict record. -/
inductive Verdict where
  | accepted
  | refused (reason : String)
  | noVerdict (reason : String)
  deriving Repr, BEq

/-- The three external kernel checkers supported by the Arta kernel driver. -/
inductive Checker where
  | agua | ron | leche
  deriving BEq

/-- One checker reply, decoded once by `decodeReply`. -/
inductive Reply where
  /-- Exit 0 with the acceptance line; con-ron and con-leche also state how many declarations they
  verified, con-agua does not. -/
  | accepted (declarations : Option Nat)
  /-- Exit 1 with a refusal whose reason matched `template` in the inventory; con-agua's bare
  `rejected` states no reason. -/
  | refused (template : Option String) (line : String)
  /-- Exit 2 with a decline whose reason matched `template`. -/
  | declined (template : String) (line : String)
  /-- Any other output: the adapter does not know it, so it decides nothing. -/
  | unrecognized (why : String)
  deriving Repr, BEq

/-- Executable / diagnostic prefix label for each checker. -/
def Checker.label : Checker → String
  | .agua => "con-agua"
  | .ron => "con-ron"
  | .leche => "con-leche"

/-- True when `line` looks like a checker outcome line (checks for contradictory stderr/stdout). -/
private def outcomeLine (checker : Checker) (line : String) : Bool :=
  let body := (line.dropPrefix (checker.label ++ ": ")).toString
  ["accept", "accepted", "rejected", "invalid", "declined", "not implemented yet",
   "error", "exhausted", "INTERNAL PANIC"].any fun t =>
    body == t || body.startsWith (t ++ ":") || body.startsWith (t ++ " ")

/-- Extract the positive declaration count from a `con-ron`/`con-leche` exit-0 acceptance line. -/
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

/-- The inventory template that `msg` matches for `checker` at exit `code`: `some none` for con-agua's
bare rejection, `none` for an unknown reason. -/
private def knownReason (checker : Checker) (code : UInt32) (msg : String) : Option (Option String) :=
  let kind := if code == 1 then "reject" else "decline"
  if checker == .agua then
    if msg.isEmpty && code == 1 then some none
    else if reasons.contains (kind, msg) then some (some msg) else none
  else do
    let body ← withoutLocation msg
    let (_, pattern) ← (verifiedReasons checker ++ reasons).find? fun (k, pattern) =>
      k == kind && templateMatches pattern body
    return some pattern

/-- The typed modular checker reports some arithmetic resource limits as invalid input.
    Its input classification must use the same pinned diagnostic inventory as replay. -/
def checkerResourceLimit (msg : String) : Bool :=
  reasons.any fun (kind, pattern) => kind == "resource" && templateMatches pattern msg

/-- True when `msg` matches a pinned decline reason (exit code 2) for `checker`. -/
def checkerDeclines (checker : Checker) (msg : String) : Bool := (knownReason checker 2 msg).isSome

/-- Decode one external checker's exit status, stdout, and stderr. -/
def decodeReply (checker : Checker) (out : IO.Process.Output) : Reply := Id.run do
  let who := checker.label
  let diagnostic := if checker == .agua then out.stdout else out.stderr
  let lines := (diagnostic.dropSuffix "\n").toString.splitOn "\n"
  let line := lines.getLast!
  let other := if checker == .agua then out.stderr else out.stdout
  let unknown := Reply.unrecognized s!"{who} exited {out.exitCode}: {line} {out.stderr.trimAsciiEnd}"
  if out.exitCode == 0 then
    let count := verifiedDeclarationCount checker out
    let ok := if checker == .agua then out.stdout == "accept\n" else count.isSome
    let contradictory := (out.stderr.splitOn "\n").any (outcomeLine checker)
    return if ok && !contradictory then .accepted count else unknown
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
      match knownReason checker out.exitCode reason, out.exitCode == 1 with
      | some template, true => return .refused template line
      | some (some template), false => return .declined template line
      | _, _ => pure ()
  return unknown

/-- The public verdict of a decoded reply: a refusal and a decline both refuse, naming the line. -/
def Reply.verdict (checker : Checker) : Reply → Verdict
  | .accepted _ => .accepted
  | .refused _ line | .declined _ line => .refused s!"{checker.label}: {line}"
  | .unrecognized why => .noVerdict why

/-- Classify one external checker's exit status, stdout, and stderr into a public `Verdict`. -/
def checkerVerdict (checker : Checker) (out : IO.Process.Output) : Verdict :=
  (decodeReply checker out).verdict checker

/-- The inventory row the negative probe's refusal must match. -/
def typeMismatchInTheorem : String := "type mismatch in theorem"
-- A checker revision that rewords this row stops the build here, not the probe at run time.
#guard reasons.contains ("reject", typeMismatchInTheorem)

/-- The negative probe's verdict on con-agua's output for the extended export: a refusal for a type
mismatch in the theorem confirms the comparison is negative; acceptance refutes it; any other reply
decides nothing. -/
def negativeProbeVerdict (tested : IO.Process.Output) : Verdict :=
  match decodeReply .agua tested with
  | .accepted _ => .refused "the proposed negative comparison succeeded"
  | .refused (some template) _ =>
    if template == typeMismatchInTheorem then .accepted
    else .noVerdict s!"unlocated negative probe rejection: {tested.stdout}"
  | .refused none _ | .declined _ _ => .noVerdict s!"unlocated negative probe rejection: {tested.stdout}"
  | .unrecognized why => .noVerdict why

/-- Combine the `primary` and `second` checkers' verdicts: require both `.accepted`, let any
`.noVerdict` dominate, and flag `.accepted` vs `.refused` as a checker disagreement. -/
def crossCheck (primary second : Verdict) : Verdict :=
  match primary, second with
  | .refused veto, .noVerdict why | .noVerdict why, .refused veto =>
    .noVerdict (why ++ "\nchecker veto: " ++ veto)
  | .noVerdict why, _ | _, .noVerdict why => .noVerdict why
  | .accepted, .accepted => .accepted
  | .refused why, .accepted | .accepted, .refused why => .refused ("checker disagreement: " ++ why)
  | .refused why, .refused _ => .refused why

end Arta.Kernel

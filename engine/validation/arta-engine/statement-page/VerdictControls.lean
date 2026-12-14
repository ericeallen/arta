import ArtaEngine.Check.Result

/-! The public verdict table, read from its one definition: each verdict's word and exit status,
the qualified labels, the stage labels in running order, the reading of a reported verdict, and
the class `Result.verdict` keeps. A changed word or status, or a fourth verdict, changes a row. -/
open ArtaEngine.Check

#guard Verdict.all.map (fun v => (v.word, v.exit)) ==
  [("accepted", 0), ("refused", 1), ("no verdict", 2)]

#guard Qualification.all.map (Verdict.accepted.word ++ ·.suffix) ==
  ["accepted", "accepted, relative to these holes", "accepted (statement book)",
   "accepted (modular), pending replay"]

#guard Stage.all.map Stage.label ==
  ["arguments", "installation", "statement input", "statement shaping", "target", "challenge",
   "statement display", "proof input", "proof text", "kernel", "statement page",
   "unconditional replay", "driver"]

-- A report is a word with its own status and one newline, and nothing else.
#guard Verdict.all.all fun v => Verdict.ofReport v.exit (v.word ++ "\n") == some v
#guard Verdict.ofReport 0 "refused\n" == none
#guard Verdict.ofReport 1 "accepted\n" == none
#guard Verdict.ofReport 2 "accepted\n" == none
#guard Verdict.ofReport 3 "accepted\n" == none
#guard Verdict.ofReport 0 "accepted" == none
#guard Verdict.ofReport 0 "accepted\n\n" == none
#guard Verdict.ofReport 0 "accepted\r\n" == none

#guard Result.verdict (.ok () : ArtaEngine.Core.Result Unit) == .accepted
#guard Result.verdict (.refused ⟨"why"⟩ : ArtaEngine.Core.Result Unit) == .refused
#guard Result.verdict (.unavailable .exhausted : ArtaEngine.Core.Result Unit) == .noVerdict
#guard Result.verdict (ArtaEngine.Core.Result.ofEngine (.refused ⟨"why"⟩ : ArtaEngine.Core.Result Unit)) == .noVerdict

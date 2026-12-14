import Verdict

/-! Controls for the decoded checker reply. The adapter decodes each reply once and
names the inventory row a refusal or decline matched; the negative probe reads that row, never the
checker's wording. A checker revision that rewords the probe's row fails the build at
`typeMismatchInTheorem` in Verdict.lean, where the row is named. -/

open Arta.Kernel

private def result (exitCode : UInt32) (stdout := "") (stderr := "") : IO.Process.Output :=
  { exitCode, stdout, stderr }

-- The decoded reply: the acceptance count, and the inventory row each refusal or decline matched.
#guard decodeReply .agua (result 0 "accept\n") == .accepted none
#guard decodeReply .ron (result 0 "con-ron: accepted 21 declarations (--verified)\n") == .accepted (some 21)
#guard decodeReply .agua (result 1 "rejected: type mismatch in theorem\n") ==
  .refused (some typeMismatchInTheorem) "rejected: type mismatch in theorem"
#guard decodeReply .agua (result 1 "rejected\n") == .refused none "rejected"
#guard decodeReply .agua (result 2 "declined: direct structure: binder domain mismatch\n") ==
  .declined "direct structure: binder domain mismatch" "declined: direct structure: binder domain mismatch"
#guard decodeReply .ron (result 1 "" "con-ron: rejected: unknown constant Book.fuel (--verified)\n") ==
  .refused (some "unknown constant …") "con-ron: rejected: unknown constant Book.fuel (--verified)"
#guard decodeReply .agua (result 1 "rejected: theorem type mismatch\n") matches .unrecognized _

-- The probe accepts the refusal for its row only; acceptance refutes the comparison.
#guard negativeProbeVerdict (result 1 "rejected: type mismatch in theorem\n") == .accepted
#guard negativeProbeVerdict (result 0 "accept\n") == .refused "the proposed negative comparison succeeded"
#guard negativeProbeVerdict (result 1 "rejected: type mismatch in definition\n") ==
  .noVerdict "unlocated negative probe rejection: rejected: type mismatch in definition\n"
#guard negativeProbeVerdict (result 1 "rejected\n") == .noVerdict "unlocated negative probe rejection: rejected\n"
#guard negativeProbeVerdict (result 2 "declined: direct structure: binder domain mismatch\n") ==
  .noVerdict "unlocated negative probe rejection: declined: direct structure: binder domain mismatch\n"
-- Wording the inventory does not hold is a reply the adapter does not know: no verdict.
#guard negativeProbeVerdict (result 1 "rejected: theorem type mismatch\n") matches .noVerdict _

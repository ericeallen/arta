module
import ArtaEngine.Closer.Wire.Rows
import FixtureView

/-! The closer's rows reply path at its bounds: the frame's payload bound (`Frame.replyLimit`), the
arena's row bound (65,536 bytes), and the witness decode's depth limit (`Codec.depthLimit`). The
rows are replies with deep application, binder, and universe chains, and frames at the payload bound
and one byte over it. Each row runs `Wire.reply` and then `Wire.withWitness`, which also decodes the
leaf that `Wire.decodeWitness` defers, as the assemblers behind `PreparedRows.withReply` do; the
depth limit is checked when the leaf is decoded. A row runs under a per-request allowance of
1,048,576 units, and again without a tight allowance, so that a bound, not the allowance, is seen to
refuse. `check.sh` runs this on guarded stacks, and a run fails when its stack's high-water mark
exceeds a quarter of the stack.

Stack assumption: the rows path is budgeted for 8 MiB stacks, as `Codec.depthLimit`'s note states (a
quarter of 8,372,224 bytes). `ReplyBounds all` runs every row and must stay within a quarter of that
stack. `ReplyBounds refused` runs only the rows a bound refuses before any deep traversal, and must
stay within a quarter of 1 MiB. An admitted decode near the depth limit (1,000 deep here) needs more
than a quarter of 1 MiB, so `ReplyBounds refused` includes no admitted deep terms.

Known defect, pinned at its current behavior. `readJson`'s pre-scan runs `for` over a `String.Slice`
in `Work`, which takes core's generic loop rather than a constant-stack `Work` loop, and costs 32
bytes of stack per byte of the row. `ReplyBounds pinned` reads one row at the arena's row bound: it
gives no verdict, and `check.sh` asserts that its stack high-water mark exceeds a quarter of 8 MiB. -/
open ArtaEngine.Core ArtaEngine.Closer

private def need {α : Type} (what : String) (r : Result (α × Nat)) : IO α := do
  match r with
  | .ok (v, _) => return v
  | .refused why => throw (IO.userError s!"{what}: refused {why.message}")
  | .unavailable why => throw (IO.userError s!"{what}: unavailable {reprStr why}")

private def nameRow : String := r#"{"in":1,"str":{"pre":0,"str":"x"}}"#

/-- `λ x : Prop, x x … x`, the application chain `depth` deep, in export rows. -/
private def applications (depth : Nat) : Array String × Nat := Id.run do
  let mut rows := #[nameRow, r#"{"ie":0,"sort":0}"#, r#"{"bvar":0,"ie":1}"#]
  for i in [0:depth] do
    rows := rows.push s!"\{\"app\":\{\"arg\":1,\"fn\":{i + 1}},\"ie\":{i + 2}}"
  rows := rows.push s!"\{\"ie\":{depth + 2},\"lam\":\{\"binderInfo\":\"default\",\"body\":{depth + 1},\"name\":1,\"type\":0}}"
  return (rows, depth + 2)

/-- `λ x : Prop, … λ x : Prop, x`, the binder chain `depth` deep. -/
private def binders (depth : Nat) : Array String × Nat := Id.run do
  let mut rows := #[nameRow, r#"{"ie":0,"sort":0}"#, r#"{"bvar":0,"ie":1}"#]
  for i in [0:depth] do
    rows := rows.push s!"\{\"ie\":{i + 2},\"lam\":\{\"binderInfo\":\"default\",\"body\":{i + 1},\"name\":1,\"type\":0}}"
  return (rows, depth + 1)

/-- `λ x : Sort (succ^depth 0), x`, the universe chain `depth` deep. -/
private def universes (depth : Nat) : Array String × Nat := Id.run do
  let mut rows := #[nameRow]
  for i in [0:depth] do
    rows := rows.push s!"\{\"il\":{i + 1},\"succ\":{i}}"
  rows := rows ++ #[s!"\{\"ie\":0,\"sort\":{depth}}", r#"{"bvar":0,"ie":1}"#,
    r#"{"ie":2,"lam":{"binderInfo":"default","body":1,"name":1,"type":0}}"#]
  return (rows, 2)

private def witness (term : Array String × Nat) : ByteArray :=
  Frame.join (Frame.Reply.encode (.witness #[] ⟨term.1.size, term.2⟩)) term.1

/-- A well-formed witness frame of exactly `size` bytes: the one-deep application chain, and name rows
that share the padding equally. One row per 2,048 bytes keeps each name within its bound. -/
private def frameOfSize (size : Nat) (singleRow := false) : IO ByteArray := do
  let pads := if singleRow then 1 else max 1 ((size + 2047) / 2048)
  let (rows, root) := applications 1
  let frame (fill : Nat → Nat) := Frame.join (Frame.Reply.encode (.witness #[] ⟨rows.size + pads, root⟩))
    (rows ++ (Array.range pads).map fun i =>
      s!"\{\"in\":{i + 2},\"str\":\{\"pre\":0,\"str\":\"{"".pushn 'a' (fill i)}\"}}")
  let room := size - (frame fun _ => 0).size
  let bytes := frame fun i => room / pads + if i < room % pads then 1 else 0
  unless bytes.size == size do
    throw (IO.userError s!"requested a {size}-byte frame, constructed {bytes.size} bytes")
  return bytes

private def allowance : Nat := 1048576

private def describe {α : Type} (fuel : Nat) : Result (α × Nat) → String
  | .ok (_, left) => s!"decoded with {fuel - left} units"
  | .refused why => s!"refused: {why.message}"
  | .unavailable why => s!"no verdict: {reprStr why}"

private def decoded {α : Type} : Result (α × Nat) → Bool
  | .ok _ => true
  | _ => false

private def exhausted {α : Type} : Result (α × Nat) → Bool
  | .unavailable .exhausted => true
  | _ => false

private def oversized {α : Type} : Result (α × Nat) → Bool
  | .unavailable (.engine "oversized closer frame") => true
  | _ => false

/-- One reply, what it must give under the per-request allowance and without one, and whether a
bound refuses it before any deep traversal. -/
private structure Row where
  name : String
  bytes : Unit → IO ByteArray
  /-- A fixed budget verdict for a depth or arena test. For payload tests the budget verdict
  depends on the configured byte limit and the cost of decoding the constructed frame. -/
  allowed : Option (Result (Unit × Nat) → Bool) := none
  unbounded : Result (Unit × Nat) → Bool
  refused : Bool

private def rows : List Row :=
  [("applications", applications), ("binders", binders), ("universes", universes)].flatMap
    (fun (shape, term) =>
      [{ name := s!"{shape} 1,000 deep", bytes := fun _ => pure <| witness (term 1000), allowed := some decoded,
         unbounded := decoded, refused := false },
       { name := s!"{shape} 1,025 deep", bytes := fun _ => pure <| witness (term 1025), allowed := some exhausted,
         unbounded := exhausted, refused := true }]) ++
  [25000, 80000].map (fun depth =>
    { name := s!"applications {depth} deep", bytes := fun _ => pure <| witness (applications depth),
      allowed := some exhausted, unbounded := exhausted, refused := true }) ++
  [{ name := "a frame of exactly the payload bound",
     bytes := fun _ => frameOfSize Frame.replyLimit, unbounded := decoded,
     refused := false },
   { name := "a frame one byte over the payload bound",
     bytes := fun _ => frameOfSize (Frame.replyLimit + 1), unbounded := oversized,
     refused := true }] ++
  -- The arena's row bound is reachable inside the frame only when there is room for an
  -- oversized row, its newline, and the witness. At smaller limits both frame-bound rows run.
  (if Frame.replyLimit > 65536 + 1 + (witness (applications 1)).size then
    [{ name := "a frame of exactly the payload bound with one oversized padding row",
       bytes := fun _ => frameOfSize Frame.replyLimit true, allowed := some exhausted, unbounded := exhausted,
       refused := true }]
   else [])

/-- The known defect above: one name row of exactly the arena's row bound, which the name bound
refuses only after `readJson` has scanned it. -/
private def pinnedRows : List Row :=
  [{ name := "a row of exactly the arena's row bound", allowed := some exhausted, unbounded := exhausted,
     refused := false, bytes := fun _ =>
       let (rows, root) := applications 1
       let line (fill : Nat) := s!"\{\"in\":2,\"str\":\{\"pre\":0,\"str\":\"{"".pushn 'a' fill}\"}}"
       let row := line (65536 - (line 0).utf8ByteSize)
       pure <| Frame.join (Frame.Reply.encode (.witness #[] ⟨rows.size + 1, root⟩)) (rows.push row) }]

public def main (args : List String) : IO UInt32 := do
  let chosen ← match args with
    | ["all"] => pure rows
    | ["refused"] => pure (rows.filter (·.refused))
    | ["pinned"] => pure pinnedRows
    | _ => throw (IO.userError "usage: ReplyBounds (all | refused | pinned)")
  let host ← need "host" <| (← FixtureKernel.host (Frame.exportText #[
    r#"{"in":1,"str":{"pre":0,"str":"True"}}"#, r#"{"ie":0,"sort":0}"#,
    r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}"#]) 10000).run 500000
  let foundation ← need "empty" <| (← FixtureKernel.foundation (Frame.exportText #[])).run 10000
  let k ← need "kernel" <| (← Kernel.install foundation host (fun _ => .host) (fun _ => false)).run 500000
  let slot := BinderId.made `Book.t `s []
  let decode (bytes : ByteArray) : Work Unit := do
    let .witness aux leaf ← Wire.reply bytes allowance | Work.engineFault "not a witness"
    Wire.withWitness k.interface #[] slot [] aux leaf fun _ _ _ => pure ()
  for size in [1000, 1001] do
    let frame ← frameOfSize size
    unless (Frame.split 1000 frame).isOk == (size == 1000) do
      throw (IO.userError s!"unexpected framing verdict for {size} bytes at a 1000-byte limit")
  let mut failures := 0
  for row in chosen do
    let bytes ← row.bytes ()
    let highFuel := 2 ^ 40
    let full := (decode bytes).run highFuel
    -- The frame reader charges the payload before parsing. A successful full decode also
    -- measures the fuel the bounded run needs, including work after parsing the frame.
    let needFuel := match full with
      | .ok (_, left) => highFuel - left
      | _ => 1 + bytes.size
    let bounded := row.allowed.getD (if needFuel > allowance then exhausted else row.unbounded)
    for (fuel, r, expected) in [(allowance, (decode bytes).run allowance, bounded),
                                (highFuel, full, row.unbounded)] do
      let ok := expected r
      IO.println s!"{if ok then "PASS" else "FAIL"} {row.name}, {bytes.size} bytes, allowance {fuel}: {describe fuel r}"
      unless ok do failures := failures + 1
  IO.println s!"failures {failures}"
  return if failures == 0 then 0 else 1

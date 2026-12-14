import Lean.Data.Json.Printer
import Lean.Data.Json.FromToJson.Basic
import ArtaReader.Export
import ArtaReader.Canonical

/-! # External-checker replay of canonical key agreements

Append reflexivity theorems (`Arta.KeyAgreement.<n>`) proving forward and reverse agreement between
a raw instance and its elected canonical key onto an admitted `ExportPrefix` without rewriting
earlier cells (`appendWitnesses`), then verify the extended stream with an external kernel checker
(`replay`). Only exit `0` with `"accept\n"` and empty stderr builds a `CheckedPrefix` (re-decoded
via `readPrefix`); only exit `1` with an exact theorem/application type-mismatch yields `.refused`;
everything else yields `.noVerdict`. -/
namespace ArtaKeys
open Lean ArtaReader ArtaReader.Canonical

/-! ## Append-only JSONL export writer -/

/-- Incremental export-table state initialized from an existing `ExportPrefix`. -/
private structure Writer where
  names : Std.HashMap Name Nat
  levels : Std.HashMap Level Nat
  nextExpr : Nat
  suffix : Array String := #[]

private abbrev Emit := StateT Writer Read

private def record (j : Json) : Emit Unit :=
  modify fun s => {s with suffix := s.suffix.push (j.compress ++ "\n")}

private def nameId (n : Name) : Emit Nat := do
  if let some i := (← get).names[n]? then return i
  let (tag, v) ← match n with
    | .anonymous => return 0
    | .str p s => pure ("str", Json.mkObj [("pre", ← nameId p), ("str", s)])
    | .num p i => pure ("num", Json.mkObj [("pre", ← nameId p), ("i", i)])
  let i := (← get).names.size
  modify fun w => {w with names := w.names.insert n i}
  record (Json.mkObj [("in", i), (tag, v)])
  return i

private def levelId (l : Level) : Emit Nat := do
  if let some i := (← get).levels[l]? then return i
  let (tag, v) ← match l with
    | .zero => return 0
    | .succ u => pure ("succ", toJson (← levelId u))
    | .param n => pure ("param", toJson (← nameId n))
    | .max a b | .imax a b =>
      pure (if l matches .max .. then "max" else "imax", toJson [← levelId a, ← levelId b])
    | .mvar _ => throw "unresolved universe in reflexivity obligation"
  let i := (← get).levels.size
  modify fun w => {w with levels := w.levels.insert l i}
  record (Json.mkObj [("il", i), (tag, v)])
  return i

private def termId (e : Term Γ) : Emit Nat := do
  let (tag, v) ← match e with
    | .var i => pure ("bvar", toJson i.val)
    | .const n us => pure ("const", Json.mkObj [("name", ← nameId n), ("us", toJson (← us.mapM levelId))])
    | .sort u => pure ("sort", toJson (← levelId u))
    | .lit (.natVal n) => pure ("natVal", Json.str (toString n))
    | .lit (.strVal s) => pure ("strVal", Json.str s)
    | .app f a _ => pure ("app", Json.mkObj [("fn", ← termId f), ("arg", ← termId a)])
    | .lam b t body bi | .forallE b t body bi =>
      let mode := match bi with
        | .default => "default" | .implicit => "implicit"
        | .strictImplicit => "strictImplicit" | .instImplicit => "instImplicit"
      pure (if e matches .lam .. then "lam" else "forallE", Json.mkObj
        [("name", ← nameId b.name), ("type", ← termId t), ("body", ← termId body), ("binderInfo", mode)])
    | .letE b t val body nd => pure ("letE", Json.mkObj
        [("name", ← nameId b.name), ("type", ← termId t), ("value", ← termId val),
         ("body", ← termId body), ("nondep", nd)])
    | .proj n i b => pure ("proj", Json.mkObj [("typeName", ← nameId n), ("idx", i), ("struct", ← termId b)])
  let i := (← get).nextExpr
  modify fun w => {w with nextExpr := i + 1}
  record (Json.mkObj [("ie", i), (tag, v)])
  return i

private def emitDecl (n : Name) (r : ReflDecl) : Emit Unit := do
  let i ← nameId n
  record (Json.mkObj [("thm", Json.mkObj [("name", i), ("all", toJson [i]),
    ("levelParams", toJson (← r.levelParams.mapM nameId)), ("type", ← termId r.type), ("value", ← termId r.value)])])

/-- Only the writer chooses declaration identities. Preserve the original bytes
and table offsets, even if an input stream has repeated expression cells. -/
def appendWitnesses (p : ExportPrefix) (bytes : ByteArray) (ds : Array ReflDecl) : Read ByteArray := do
  let init : Writer := {names := Std.HashMap.ofList p.names.toList.zipIdx,
                        levels := Std.HashMap.ofList p.levels.toList.zipIdx, nextExpr := p.exprCount}
  unless init.names.size == p.names.size && init.levels.size == p.levels.size do
    throw "duplicate name or level cells in the admitted prefix"
  let mut w := init
  let mut ordinal := p.names.foldl (init := 0) fun i n =>
    match n with
    | .num ns k => if ns == `Arta.KeyAgreement then max i (k + 1) else i
    | _ => i
  for d in ds do
    let n := Name.num `Arta.KeyAgreement ordinal
    ordinal := ordinal + 1
    w := (← (emitDecl n d).run w).2
  let sep := if bytes[bytes.size - 1]? == some 10 then "" else "\n"
  return bytes ++ (sep ++ String.join w.suffix.toList).toUTF8

/-! ## Verified prefix snapshots and checker replay -/

/-- Only a complete positive verdict on the private snapshot constructs this
value. Read back the actual theorem records from the bytes sent to the checker. -/
structure CheckedPrefix where
  private mk ::
  private data : ExportPrefix
  bytes : ByteArray

/-- Declared constant signatures decoded from the verified export prefix. -/
def CheckedPrefix.signatures (p : CheckedPrefix) := p.data.sigs

/-- Reflexivity declarations decoded from the exact bytes the checker accepted. -/
def CheckedPrefix.witnesses (p : CheckedPrefix) := p.data.reflDecls

/-- Succeed iff both `a.forward` and `a.reverse` appear in `p`'s checker-verified witnesses. -/
def CheckedPrefix.requireAgreement (p : CheckedPrefix) (a : Agreement) : Check Unit := do
  unless p.witnesses.contains a.forward && p.witnesses.contains a.reverse do
    throw (.refused s!"missing checked agreement between {a.raw} and {a.elected}")

/-- Finalize a `KeyPlan` into a canonical `Key` using `p.requireAgreement` as the oracle. -/
def CheckedPrefix.key (p : CheckedPrefix) (draft : KeyPlan Γ) : Check (Key Γ) :=
  draft.checkWith p.requireAgreement

/-- Write `bytes` to a temporary file, invoke `checker`, and return a `CheckedPrefix` on exact
acceptance, `.refused` on a theorem/application type mismatch, or `.noVerdict` otherwise. -/
def replay (checker : System.FilePath) (bytes : ByteArray) : IO (Check CheckedPrefix) :=
  IO.FS.withTempFile fun h path => do
    h.write bytes
    h.flush
    let result ← IO.Process.output {cmd := checker.toString, args := #[path.toString]}
    if result.exitCode == 0 && result.stdout == "accept\n" && result.stderr.isEmpty then
      return .ok ⟨← IO.ofExcept (readPrefix bytes), bytes⟩
    let typeRejections := ["rejected: type mismatch in theorem\n", "rejected: application type mismatch\n"]
    if result.exitCode == 1 && typeRejections.contains result.stdout && result.stderr.isEmpty then
      return .error (.refused "verified checker rejected reflexivity")
    return .error (.noVerdict s!"verified checker exit {result.exitCode}: {result.stdout}{result.stderr}")

/-- Append `ds` to `p` and replay the resulting export through `checker`. -/
def CheckedPrefix.extend (p : CheckedPrefix) (checker : System.FilePath) (ds : Array ReflDecl) :
    IO (Check CheckedPrefix) := do
  match appendWitnesses p.data p.bytes ds with
  | .ok bytes => replay checker bytes
  | .error why => return .error (.noVerdict why)

/-- Extend an already verified prefix with both directions of one agreement.
A rejected extension leaves the entire original prefix available to the caller.
An incomplete checker run never establishes a disagreement. -/
def CheckedPrefix.checkAgreement (p : CheckedPrefix) (checker : System.FilePath) (a : Agreement) :
    IO (Check CheckedPrefix) := do
  if (p.requireAgreement a).isOk then return .ok p
  let records := #[a.forward, a.reverse].filter (!p.witnesses.contains ·)
  match ← p.extend checker records with
  | .ok checked => return checked.requireAgreement a *> .ok checked
  | .error (.refused why) => return .error (.refused s!"{why} between {a.raw} and {a.elected}")
  | .error (.noVerdict why) => return .error (.noVerdict why)

end ArtaKeys

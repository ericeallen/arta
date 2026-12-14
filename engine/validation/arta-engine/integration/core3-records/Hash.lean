module
import all ArtaEngine.Core.Types
import all ArtaEngine.Core.Codec
import Lean.Data.Json.Parser
import ArtaEngine.Core.Interface
import ArtaEngine.Closer.Frame

/-! Canonical term hashing for recorded Core terms.

    lean --run Hash.lean IN.jsonl OUT.jsonl

A recorded term can be given as a witness stream of export rows; here the Core arena reads the
stream (`Arena.read`) and decodes its root (`Arena.witness`) in a `Frozen` interface made of the
stream's headers, under the universe parameters recorded with it. `termDigest` hashes a Core `Tm`:

    termDigest ps e = SHA-256 of (L₁ ++ "\n" ++ … ++ Lₙ ++ "\n" ++ "root " ++ r ++ "\n")

where `Codec.encode ps e = ⟨r, #[L₁, …, Lₙ]⟩`, the codec's own lines with cells numbered afresh
for the term (`Codec.lean`, "Each serialized unit starts with fresh arena numbering"), and `r`
in decimal. `hintless` is the same digest of `e.stripHints`, which forgets binder names and
binder kinds. The `--joined` mode reads the worker frame, plus the prepared slot's K and R, and
uses the same hash.

Every JSON object of IN with a `stream` field is replaced by `{sha256, hintless, lines,
mdataStripped}`, or by `{error}` with the reason the term could not be read; everything else is
copied. -/
open Lean (Json Name NameMap toJson)
open ArtaEngine.Closer
open ArtaEngine.Core

/-- The recorded hash of one Core term. -/
def termDigest {I : Frozen} {u : Nat} {s : Scope} (ps : Vector Name u) (e : Tm I u s) :
    Work (String × Nat) := do
  let encoded ← Codec.encode ps e
  let text := String.join (encoded.lines.toList.map (· ++ "\n")) ++ s!"root {encoded.root}\n"
  return ((← Digest.compute text.toUTF8).hex, encoded.lines.size)

private def nameOf (j : Json) : Except String Name := do
  (← j.getArr?).foldlM (init := .anonymous) fun n c =>
    match c with
    | .str s => pure (.str n s)
    | .num _ => do pure (.num n (← c.getNat?))
    | _ => throw "invalid name component"

private def frozenOf (headers : Array Header) : Frozen :=
  ⟨.ofList (headers.toList.map fun h => (h.name, h)), none⟩

private def headerOf (j : Json) : Except String Header := do
  let fields := (j.getObjValAs? Nat "fields").toOption
  return { name := ← nameOf (← j.getObjVal? "name"), arity := ← j.getObjValAs? Nat "arity", fields }

private def limit : Limit → String
  | .exhausted => "exhausted"
  | .source m | .process m | .engine m => m

private def termHashes {I : Frozen} {u : Nat} {s : Scope} (ps : Vector Name u)
    (e : Tm I u s) (mdataStripped := false) : Work Json := do
  let (exact, count) ← termDigest ps e
  let (hintless, _) ← termDigest ps (← e.stripHints)
  return Json.mkObj [("sha256", exact), ("hintless", hintless), ("lines", toJson count),
    ("mdataStripped", toJson mdataStripped)]

private def hashStream (j : Json) : Except String Json := do
  let lines ← j.getObjValAs? (Array String) "stream"
  let root ← j.getObjValAs? Nat "root"
  let ps ← (← (← j.getObjVal? "levelParams").getArr?).mapM nameOf
  let I := frozenOf (← (← (← j.getObjVal? "headers").getArr?).mapM headerOf)
  if lines.isEmpty then throw "empty stream"
  let work : Work Json := do
    let arena ← Arena.read .witness (2 ^ 62) (String.intercalate "\n" lines.toList)
    let e ← arena.witness I ps `core3Record .closer [] root
    termHashes ⟨ps, rfl⟩ e ((j.getObjValAs? Bool "mdataStripped").toOption.getD false)
  match work.run (10 ^ 18) with
  | .ok (hashes, _) => return hashes
  | .refused w => throw s!"refused: {w.message}"
  | .unavailable w => throw s!"unavailable: {limit w}"

private partial def walk (j : Json) : Json :=
  match j with
  | .obj kvs =>
    if kvs.contains "stream" then
      match hashStream j with
      | .ok h => h
      | .error e => Json.mkObj [("error", Json.str e)]
    else Json.mkObj (kvs.foldl (fun acc k v => acc.push (k, walk v)) #[]).toList
  | .arr xs => .arr (xs.map walk)
  | _ => j

private def checked {α : Type} (act : Work α) : IO α := do
  match act.run 10000000000 with
  | .ok (v,_) => return v
  | .unavailable why => throw (IO.userError (reprStr why))
  | .refused why => throw (IO.userError why.message)

private def hashEntry (I : Frozen) (arena : Arena .declarations) (head : Name) : Work Json := do
  let d ← arena.recordView head
  let fields := [("levelParams",toJson (d.levelParams.map toString))]
  let hashType (name : Name) := do
    let ⟨u,t⟩ ← arena.declaration I name .type
    if h : d.levelParams.size = u then termHashes ⟨d.levelParams,h⟩ t
    else refuse "unexpected universe count in family"
  match d.kind with
  | .postulate false => return Json.mkObj (fields ++ [("kind",Json.str "symbol"),("names",toJson #[toString head]),
        ("types",.arr #[← hashType head])])
  | .inductive params _ _ all .. =>
    let mut names := #[]
    let mut typed := #[]
    for t in all do
      let .inductive _ _ _ _ cs .. := (← arena.recordView t).kind | refuse "wrong family member"
      names := names ++ #[t,t.str "rec"] ++ cs
      typed := typed ++ #[t] ++ cs
    return Json.mkObj (fields ++ [("kind",Json.str "family"),("names",toJson (names.map toString)),
      ("numParams",toJson params),("typedNames",toJson (typed.map toString)),("types",.arr (← typed.mapM hashType))])
  | _ => refuse "expected a bodyless symbol or an inductive"

private structure CachedUnit where
  rows : Array String
  arena : Arena .declarations
  summary : Json

private def prefixNames {I : Frozen} {u : Nat} :
    (remaining : Nat) → {s : Scope} → Tm I u s → Work (List String)
  | 0, _, _ => pure []
  | n+1, _, e => do
    match ← e.installLayer with
    | .bind .pi _ h _ body | .letE _ h _ _ _ body => return h.name.toString :: (← prefixNames n body)
    | _ => refuse "a recorded local has no binder in the claim"

/-- A worker unit's headers join the request's interface as they join a view's, by the same
operation. This tool has no kernel, so it reserves each name in the interface alone. -/
private def withUnit (I : Frozen) (a : Arena .declarations) : Work Frozen := do
  let headers ← Frozen.viewEntryHeaders a 0 0 0
  return (← (Inclusion.identity I).adjoinUnit headers fun J name =>
    J.reserve name s!"worker header repeated at {name}").val

private def digestRequest (host : Frozen) (bytes : ByteArray) (cache : NameMap CachedUnit)
    (credit : Json) (recordedTag : String) :
    IO (Json × NameMap CachedUnit) := do
  let (line,rows) ← IO.ofExcept (Frame.split Frame.requestLimit bytes)
  let frame ← IO.ofExcept (Frame.Request.read line)
  let mut cur := (⟨rows,0⟩ : Frame.Cursor)
  let mut I := host
  let mut seen := cache
  let mut units := #[]
  for unit in frame.units do
    let (block, rest) ← IO.ofExcept (cur.take unit.rows)
    cur := rest
    let some n := unit.header.names[0]? | throw (IO.userError "empty header")
    if let some c := seen.find? n then
      unless c.rows == block do throw (IO.userError s!"worker header varied within the chapter at {n}")
      I ← checked (withUnit I c.arena)
      units := units.push c.summary
    else
      let a ← checked (Arena.read .declarations 20000000 (Frame.exportText block))
      I ← checked (withUnit I a)
      let summary ← checked (hashEntry I a n)
      seen := seen.insert n ⟨block,a,summary⟩
      units := units.push summary
  let root (r : Frame.Root) (cursor : Frame.Cursor) := do
    let (block,rest) ← IO.ofExcept (cursor.take r.rows)
    let t ← checked do
      let a ← Arena.read .witness 20000000 (Frame.exportText block)
      a.witness I frame.levels `site .closer [] r.index
    return (t,rest)
  let (claim,rest) ← root frame.claim cur
  cur := rest
  let names ← checked (prefixNames frame.locals.size claim)
  let (tag,h,phi,bracketRoots) := match frame.call with
    | .evident h phi => (Tag.evident, some h, phi, #[])
    | .brackets tag rs => (tag.val, none, #[], rs)
  unless Tag.ofString? recordedTag == some tag do
    throw (IO.userError s!"recorded tag {recordedTag} differs from request code {tag.code}")
  let mut brackets := #[]
  for r in bracketRoots do
    let (value,rest) ← root r cur
    brackets := brackets.push (← checked (termHashes frame.levels.toVector value))
    cur := rest
  for r in frame.dictionaries do
    let (_,rest) ← root r cur
    cur := rest
  IO.ofExcept cur.finish
  let labels ← units.mapM fun entry => IO.ofExcept (entry.getObjValAs? (Array String) "names")
  return (Json.mkObj [("interface", .arr units), ("interfaceNames", toJson labels.flatten),
    ("claim", ← checked (termHashes frame.levels.toVector claim)), ("brackets", .arr brackets),
    ("tag", toJson recordedTag), ("universes", toJson frame.levels.size),
    ("levelParams", toJson (frame.levels.map toString)), ("contextNames", toJson names),
    ("roles", toJson (frame.locals.map fun l => match l.role with
      | .dataVar => "data" | .fact => "fact" | .definition => "define")),
    ("dictionaries", toJson frame.dictionaries.size), ("evidentFact", toJson h), ("phi", toJson phi),
    ("K", ← IO.ofExcept (credit.getObjVal? "K")), ("R", ← IO.ofExcept (credit.getObjVal? "R"))], seen)

private def digestJoined (hostPath records requests output : System.FilePath) (key : String) : IO Unit := do
  let hostText ← IO.FS.readFile hostPath
  let hostArena ← checked (Arena.read .declarations 10000000 hostText)
  -- The recorded host stands in for its own foundation, pinned to its own digest: this tool
  -- hashes requests that were already checked, and admits what they were checked against.
  let receive ← Artifact.receive hostText.toUTF8
  let foundation ← checked (do
    let record ← receive
    Foundation.read record (← Work.parse (Pin.ofRecord record.digest.hex)))
  let host ← checked (Frozen.ofArena hostArena foundation (fun _ => .host) (fun _ => false))
  let mut cache : NameMap CachedUnit := {}
  let out ← IO.FS.Handle.mk output .write
  for line in ← IO.FS.lines records do
    let row ← IO.ofExcept (Json.parse line)
    let packet ← IO.ofExcept (row.getObjValAs? String key)
    let expected ← IO.ofExcept (row.getObjVal? "request")
    let tag ← IO.ofExcept (expected.getObjValAs? String "tag")
    let credit ← IO.ofExcept (Json.parse (← IO.FS.readFile (requests / s!"{packet}.credit.json")))
    let (actual,next) ← digestRequest host (← IO.FS.readBinFile (requests / s!"{packet}.request")) cache credit tag
    cache := next
    out.putStrLn (row.setObjVal! "request" actual).compress
    out.flush
    IO.println s!"{packet}: {cache.size} distinct headers"
    (← IO.getStdout).flush

public def main (argv : List String) : IO UInt32 := do
  if let ["--joined", host, records, requests, output, key] := argv then
    digestJoined host records requests output key
    return 0
  let [input, output] := argv | IO.eprintln "usage: Hash.lean IN.jsonl OUT.jsonl | --joined HOST RECORDS REQUESTS OUT KEY"; return 64
  let rows := ((← IO.FS.readFile input).splitOn "\n").filter (!·.isEmpty)
  let h ← IO.FS.Handle.mk output .write
  for row in rows do
    h.putStrLn (walk (← IO.ofExcept (Json.parse row))).compress
  IO.println s!"hashed {rows.length} rows"
  return 0

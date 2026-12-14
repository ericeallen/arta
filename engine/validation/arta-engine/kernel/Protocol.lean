import Verdict
import RecordFixture
import LeanExport.Parse

open Arta.Kernel ArtaEngine.Core ArtaEngine.Kernel.Comparator

private def result (exitCode : UInt32) (stdout := "") (stderr := "") : IO.Process.Output :=
  { exitCode, stdout, stderr }

#guard checkerVerdict .agua (result 0 "accept\n") == .accepted
#guard checkerVerdict .agua (result 0 "accept") matches .noVerdict _
#guard checkerVerdict .agua (result 3 "exhausted\n") matches .noVerdict _
#guard checkerVerdict .agua (result 3 "ok 5\n") matches .noVerdict _
#guard checkerVerdict .agua (result 137 "accept\n") matches .noVerdict _
#guard checkerVerdict .agua (result 1 "rejected\n") matches .refused _
#guard checkerVerdict .agua (result 2 "declined: nested positivity: fuel\n") matches .noVerdict _
#guard checkerVerdict .ron (result 1 "" "con-ron: rejected: unknown constant Book.fuel (--verified)\n")
  matches .refused _
#guard checkerVerdict .ron (result 1 "" "con-ron: rejected: unknown constant Book.«out of memory» (--verified)\n")
  matches .refused _
#guard checkerVerdict .leche (result 1 "" "con-leche: invalid: unknown constant Book.«x (--verified) y» [at theorem T, fold position 2] (--verified) t=0.1s\n")
  matches .refused _
#guard checkerVerdict .ron (result 1 "" "con-ron: rejected: type mismatch [at nonsense] (--verified)\n")
  matches .noVerdict _
#guard checkerVerdict .ron (result 1 "" "con-ron: rejected: type mismatch [at thm T, fold position x] (--verified)\n")
  matches .noVerdict _
#guard checkerVerdict .ron (result 1 "" "con-ron: rejected: type mismatch [at thm Book.«a [at b», fold position 3] (--verified)\n")
  matches .refused _
#guard checkerVerdict .leche (result 1 "" "INTERNAL PANIC: out of memory\n") matches .noVerdict _
#guard checkerVerdict .ron (result 0 "con-ron: accepted 21 declarations (--verified)\n") == .accepted
#guard checkerVerdict .ron (result 1 "" "con-ron: rejected: type mismatch (--verified) t=3.845s\n") matches .refused _
#guard checkerVerdict .ron (result 1 "" "con-ron: rejected: type mismatch (--verified) t=bad\n") matches .noVerdict _
#guard checkerVerdict .ron (result 0 "con-ron: accepted 0 declarations (--verified)\n") matches .noVerdict _
#guard checkerVerdict .ron (result 1 "" "con-ron: rejected: type mismatch (--verified)") matches .noVerdict _
#guard checkerVerdict .ron (result 0 "con-ron: accepted 21 declarations (--trusted)\n")
  matches .noVerdict _
#guard match crossCheck (.refused "first") (.noVerdict "second") with
  | .noVerdict s => s.contains "first" && s.contains "second"
  | _ => false
#guard crossCheck .accepted (.refused "second") matches .refused _
#guard crossCheck (.refused "first") .accepted matches .refused _

-- Each alternate reference has exactly one changed definition and the same theorem.
-- The comparison must reject even when that theorem does not mention the definition.
open Lean in
private def checkPrimitiveReference : IO Unit := do
  let proof ← IO.FS.withFile ".cache/arta-kernel/fixtures/valid.ndjson" .read fun h =>
    LeanExport.parseStream (.ofHandle h)
  let some t := proof.constMap[`KernelTest.first]? | throw (IO.userError "missing theorem")
  let targets := #[t.name]
  for name in #[`Nat.bitwise, `String.ofList, `Char.ofNat] do
    let some (.defnInfo info) := proof.constMap[name]? | throw (IO.userError s!"missing {name}")
    let .forallE arg type _ bi := info.type | throw (IO.userError s!"expected a function at {name}")
    -- An eta-equivalent alternative suffices: full comparison checks the stored body.
    let value := Expr.lam arg type (.app info.value (.bvar 0)) bi
    let original ← RecordFixture.arena [t, .defnInfo info]
    IO.ofExcept (← RecordFixture.compare original original targets)
    let changed ← RecordFixture.arena [t, .defnInfo {info with value}]
    let .error why ← RecordFixture.compare changed original targets
      | throw (IO.userError s!"comparison overlooked {name}")
    unless why.contains name.toString do throw (IO.userError why)
  let some (.axiomInfo template) := proof.constMap[`propext]? | throw (IO.userError "missing propext")
  let foundation ← RecordFixture.installedFoundation
  for name in #[`KernelTest.extraAssumption, `sorryAx, `Lean.trustCompiler, `Lean.reduceNat,
      `Lean.reduceBool, `Lean.ofReduceNat, `Lean.ofReduceBool] do
    let extra ← RecordFixture.arena [t, .axiomInfo {template with name}]
    let .refused why := (RecordFixture.scan foundation extra).run 10000
      | throw (IO.userError s!"comparison admitted {name}")
    unless why.message.contains name.toString do throw (IO.userError why.message)
  -- An axiom is admitted by its record, never by its name. The exporter's own row for `propext`
  -- is the foundation's record; the same name over another type is not.
  let .ok _ := (RecordFixture.scan foundation (← RecordFixture.arena [t, .axiomInfo template])).run 10000
    | throw (IO.userError "comparison refused the foundation's own propext")
  let forged ← RecordFixture.arena [t, .axiomInfo {template with type := t.type}]
  let .refused why := (RecordFixture.scan foundation forged).run 10000
    | throw (IO.userError "comparison admitted another record under the name propext")
  unless why.message == "unpermitted axiom propext" do throw (IO.userError why.message)

#eval checkPrimitiveReference

open Lean in
private def checkRecords : IO Unit := do
  let env ← IO.FS.withFile ".cache/arta-kernel/fixtures/valid.ndjson" .read fun h =>
    LeanExport.parseStream (.ofHandle h)
  let expect (description : String) (b : Bool) : IO Unit := do
    unless b do throw (IO.userError description)
  let some (.defnInfo d) := env.constMap[`KernelTest.flag]? | throw (IO.userError "missing flag")
  let low := ConstantInfo.defnInfo {d with hints := .regular 1}
  expect "ignoring regular hint height" (← RecordFixture.same low (.defnInfo {d with hints := .regular 9}) .openProof)
  expect "changing the hint kind" (!(← RecordFixture.same low (.defnInfo {d with hints := .abbrev}) .openProof))
  let bound := Expr.bvar 0
  let value := Expr.letE `local d.type d.value bound false
  let subj := ConstantInfo.defnInfo {d with value}
  expect "let dependency flag" (!(← RecordFixture.same subj
    (.defnInfo {d with value := .letE `local d.type d.value bound true}) .openProof))
  let fn := ConstantInfo.defnInfo {d with value := .lam `x d.type bound .default}
  expect "binder spelling and kernel visibility" (← RecordFixture.same fn
    (.defnInfo {d with value := .lam `y d.type bound .implicit}) .openProof)
  expect "de Bruijn indices" (!(← RecordFixture.same fn
    (.defnInfo {d with value := .lam `x d.type (.bvar 1) .default}) .openProof))
  let some (.thmInfo t) := env.constMap[`KernelTest.first]? | throw (IO.userError "missing first")
  let hole := ConstantInfo.axiomInfo {toConstantVal := t.toConstantVal, isUnsafe := false}
  let opq := ConstantInfo.opaqueInfo {toConstantVal := t.toConstantVal, value := t.value, isUnsafe := false}
  expect "closing a proof hole with a theorem" (← RecordFixture.same hole (.thmInfo t) .openProof)
  expect "a proof hole cannot fix an assembly" (!(← RecordFixture.same hole (.thmInfo t) .exact))
  expect "a hole must be discharged" (!(← RecordFixture.same hole hole .openProof))
  expect "an opaque cannot close a proof hole" (!(← RecordFixture.same hole opq .openProof))
  expect "a definition cannot close a proof hole" (!(← RecordFixture.same hole (.defnInfo {d with
    toConstantVal := t.toConstantVal, value := t.value}) .openProof))
  let some (.axiomInfo ax) := env.constMap[`propext]? | throw (IO.userError "missing propext")
  expect "permitted axiom with another type" (!(← RecordFixture.same (.axiomInfo ax) (.axiomInfo {ax with type := t.type}) .exact))
  let otherProof := {t with value := .app (.const `id [.zero]) t.value}
  expect "theorem hole accepts another proof" (← RecordFixture.same (.thmInfo t) (.thmInfo otherProof) .openProof)
  expect "theorem membership differs" (!(← RecordFixture.same (.thmInfo t) (.thmInfo {t with all := []}) .openProof))
  expect "assembly must match in full" (!(← RecordFixture.same (.thmInfo t) (.thmInfo otherProof) .exact))

#eval checkRecords

#guard checkerVerdict .agua (result 2 "declined\n") matches .noVerdict _
#guard checkerVerdict .agua (result 1 "rejected: unknown reason\n") matches .noVerdict _
#guard checkerVerdict .ron (result 2 "" "con-ron: declined: undocumented result (--verified)\n") matches .noVerdict _
#guard checkerVerdict .ron (result 0 "con-ron: accepted 23 declarations (--verified)\n"
  "con-ron: rejected: type mismatch (--verified)\n") matches .noVerdict _
#guard checkerVerdict .agua (result 1 "accept\nrejected\n") matches .noVerdict _
#guard checkerVerdict .ron (result 1 ""
  "con-ron: accepted 23 declarations (--verified)\ncon-ron: rejected: type mismatch (--verified)\n") matches .noVerdict _

private def header := r#"{"meta":{"format":{"version":"3.1.0"}}}"#

/-- The two sides use independently numbered export tables. A second type in the mutual block
gives the original inductive a different, well-formed membership list. -/
private def unit (paramName := "u") (level := 1) (k := false) (rhs := 1) (fields := 1)
    (mutualGroup := false) : IO Export := do
  let all := if mutualGroup then #[1, 5] else #[1]
  let ind (n : Nat) (ctors : Array Nat) := json% {"name": $n, "levelParams": [4], "type": 1,
    "all": $all, "ctors": $ctors, "isUnsafe": false, "numParams": 0, "numIndices": 0,
    "numNested": 0, "isRec": false, "isReflexive": false}
  let recursor (n : Nat) (rules : Array Lean.Json) := json% {"name": $n, "levelParams": [4],
    "type": $level, "all": $all, "isUnsafe": false, "numParams": 0, "numIndices": 0,
    "numMotives": 1, "numMinors": 1, "k": $k, "rules": $rules}
  let ctor := json% {"name": 2, "levelParams": [4], "type": 1, "isUnsafe": false,
    "numParams": 0, "numFields": $fields, "cidx": 0, "induct": 1}
  let recs := #[recursor 3 #[json% {"ctor": 2, "nfields": 1, "rhs": $rhs}]]
  let types := #[ind 1 #[2]]
  let types := if mutualGroup then types.push (ind 5 #[]) else types
  let recs := if mutualGroup then recs.push (recursor 6 #[]) else recs
  let row := json% {"inductive": {"types": $types, "ctors": [$ctor], "recs": $recs}}
  RecordFixture.read ("\n".intercalate [header, r#"{"in":1,"str":{"pre":0,"str":"B"}}"#,
    r#"{"in":2,"str":{"pre":1,"str":"mk"}}"#, r#"{"in":3,"str":{"pre":1,"str":"rec"}}"#,
    (json% {"in": 4, "str": {"pre": 0, "str": $paramName}}).compress,
    r#"{"in":5,"str":{"pre":0,"str":"C"}}"#, r#"{"in":6,"str":{"pre":5,"str":"rec"}}"#,
    r#"{"il":1,"param":4}"#, r#"{"ie":0,"sort":0}"#, r#"{"ie":1,"sort":1}"#, row.compress])

private def checkInductives : IO Unit := do
  let original ← unit
  for (what, n, other, expected) in [
      ("renaming the universe telescope", `B.rec, ← unit (paramName := "v"), true),
      ("changing the universe arguments", `B.rec, ← unit (level := 0), false),
      ("changing a recursor flag", `B.rec, ← unit (k := true), false),
      ("changing a recursor rule", `B.rec, ← unit (rhs := 0), false),
      ("changing inductive membership", `B, ← unit (mutualGroup := true), false),
      ("changing a constructor field count", `B.mk, ← unit (fields := 2), false)] do
    unless (← RecordFixture.checked (original.sameRecord other n .exact)) == expected do
      throw (IO.userError what)

#eval checkInductives

private def checkExpressionInventory : IO Unit := do
  for (name, cell) in [(`Lean.reduceNat, r#"{"const":{"name":2,"us":[]},"ie":1}"#),
      (`sorryAx, r#"{"ie":1,"proj":{"idx":0,"struct":0,"typeName":2}}"#)] do
    let prefixRows := if name == `sorryAx then [r#"{"in":1,"str":{"pre":0,"str":"unused"}}"#,
      r#"{"in":2,"str":{"pre":0,"str":"sorryAx"}}"#] else
      [r#"{"in":1,"str":{"pre":0,"str":"Lean"}}"#, r#"{"in":2,"str":{"pre":1,"str":"reduceNat"}}"#]
    let rows := header :: prefixRows ++ [r#"{"bvar":0,"ie":0}"#, cell]
    let text := "\n".intercalate rows
    let .refused r := (readExport text).run 10000 | throw (IO.userError "unused wire cell was skipped")
    unless r.message.contains name.toString do throw (IO.userError r.message)
    let decl := r#"{"thm":{"all":[1],"levelParams":[],"name":1,"type":0,"value":1}}"#
    let a ← RecordFixture.read (text ++ "\n" ++ decl)
    unless (← RecordFixture.checked (a.references a.declarations[0]! .value)).contains name do
      throw (IO.userError "expression reference was skipped")

#eval checkExpressionInventory

private def checkWireSchema : IO Unit := do
  let read (row : String) := (readExport ("\n".intercalate [header,
    r#"{"in":1,"str":{"pre":0,"str":"Flag"}}"#, r#"{"ie":0,"sort":0}"#, row])).run 10000
  let reject (row why : String) := do
    let .refused actual := read row | throw (IO.userError s!"wire decoder accepted a record requiring {why}")
    unless actual.message.contains why do throw (IO.userError actual.message)
  reject r#"{"ie":1,"mdata":{"data":{},"expr":0}}"# "mdata"
  -- A key spelled with an escape is not the exporter's form, so it never reaches the schema.
  -- The row above is the same metadata as the exporter would write it.
  reject r#"{"m\u0064ata":{"expr":0,"data":{}},"ie":1}"# "exporter's form"
  reject r#"{"in":2,"str":{"pre":0,"str":"Other","unused":1}}"# "fields"
  reject r#"{"ie":1,"sort":0,"\u0073ort":0}"# "duplicate"
  reject r#"{"opaque":{"all":[1],"levelParams":[],"name":1,"type":0,"value":0}}"# "fields"
  reject r#"{"inductive":{"ctors":[],"recs":[],"types":[]}}"# "inconsistent inductive declaration unit"
  let .refused _ := (readExport r#"{"meta":{"extra":true,"format":{"version":"3.1.0"}}}"#).run 10000
    | throw (IO.userError "wire decoder accepted an unknown header field")
  let .ok (env, _) := read r#"{"opaque":{"all":[1],"isUnsafe":false,"levelParams":[],"name":1,"type":0,"value":0}}"#
    | throw (IO.userError "complete opaque record failed decoding")
  unless env.declarations == #[`Flag] do throw (IO.userError "wrong opaque declaration")

#eval checkWireSchema

/-- Both a used and an orphan index are ordinary arena data during comparison. -/
private def checkLargeIndex : IO Unit := do
  for value in [0, 1] do
    let decl := json% {"thm": {"name": 1, "levelParams": [], "type": 0, "value": $value, "all": [1]}}
    let rows := [header, r#"{"in":1,"str":{"pre":0,"str":"T"}}"#,
      r#"{"ie":0,"sort":0}"#, r#"{"bvar":1048575,"ie":1}"#, decl.compress]
    let a ← RecordFixture.checked (readExport ("\n".intercalate rows))
    IO.ofExcept (← RecordFixture.compare a a #[`T])

#eval checkLargeIndex

-- The pinned foundation through its two readers. Core's arena reads the bytes for the engine,
-- and the distribution's own reader gives offline admission the same axioms as kernel records.
-- The two must name the same axioms and hold the same records: Core admits each record of the
-- distribution's reading, written back by the distribution's exporter. A foundation that restates
-- or reflags an axiom, or drops one, must make them differ.
open Lean in
private def checkFoundationReaders : IO Unit := do
  let foundation ← RecordFixture.installedFoundation
  let text ← IO.FS.readFile ".cache/arta-kernel/bin/foundation.ndjson"
  let native (text : String) : IO (Array AxiomVal) := do
    let stream ← IO.mkRef ({ data := text.toUTF8 } : IO.FS.Stream.Buffer)
    let parsed ← LeanExport.parseStream (.ofBuffer stream)
    return parsed.constOrder.filterMap fun n =>
      match (parsed.constMap[n]? : Option ConstantInfo) with
      | some (.axiomInfo a) => some a
      | _ => none
  let arena ← RecordFixture.read text
  let mut postulates := #[]
  for n in arena.declarations do
    if (← RecordFixture.checked (arena.recordView n)).kind matches .postulate _ then
      postulates := postulates.push n
  let axioms ← native text
  unless axioms.map (·.name) == postulates && postulates.size == 3 do
    throw (IO.userError s!"the readers name {axioms.map (·.name)} and {postulates}")
  let admitted (a : AxiomVal) : IO Bool := do
    RecordFixture.checked (foundation.admits (← RecordFixture.arena [.axiomInfo a]) a.name)
  for a in axioms do
    unless ← admitted a do throw (IO.userError s!"the readers differ on {a.name}")
  -- Mutants of the foundation's text, each changing its first axiom row alone.
  let rows := text.splitOn "\n"
  let some first := rows.findIdx? (·.startsWith "{\"axiom\":") | throw (IO.userError "no axiom row")
  let body ← IO.ofExcept ((Json.parse rows[first]!).bind (·.getObjVal? "axiom"))
  let withRow (replacement : List String) : String :=
    "\n".intercalate (rows.take first ++ replacement ++ rows.drop (first + 1))
  let changed (field : String) (value : Json) : String :=
    withRow [(Json.mkObj [("axiom", body.setObjVal! field value)]).compress]
  for (label, mutant) in [("restated", changed "type" (toJson (0 : Nat))), ("reflagged", changed "isUnsafe" (toJson true))] do
    let read ← native mutant
    unless read.map (·.name) == postulates do throw (IO.userError s!"the {label} foundation names {read.map (·.name)}")
    for a in read do
      let answer ← admitted a
      unless answer == (a.name != postulates[0]!) do
        throw (IO.userError s!"Core's answer for {a.name} of the {label} foundation is {answer}")
  if (← native (withRow [])).map (·.name) == postulates then
    throw (IO.userError "a foundation without its first axiom keeps the same names")
  IO.println "The foundation's two readers agree on its three axioms, and differ on a restated, reflagged or dropped one."

#eval checkFoundationReaders

open Lean in
private def checkAgreementUnit : IO Unit := do
  let foundation ← RecordFixture.installedFoundation
  let baseText ← IO.FS.readFile ".cache/arta-kernel/bin/foundation.ndjson"
  let lines := (baseText.trimAsciiEnd.toString).splitOn "\n"
  let mut nIn := 0
  let mut nIl := 0
  let mut nIe := 0
  for line in lines.drop 1 do
    let j ← IO.ofExcept (Json.parse line)
    if (j.getObjVal? "in").isOk then nIn := nIn + 1
    else if (j.getObjVal? "il").isOk then nIl := nIl + 1
    else if (j.getObjVal? "ie").isOk then nIe := nIe + 1
  -- Append names: Book, Book.H, Ref, Ref.P, _arta_reference, _arta_reference.Book, _arta_reference.Book.H, Eq, Eq.refl, Nat, Nat.zero, Ref.A, Ref.Undeclared
  let iBook := nIn + 1
  let iBookH := nIn + 2
  let iRef := nIn + 3
  let iRefP := nIn + 4
  let iAgreePre := nIn + 5
  let iAgreeBook := nIn + 6
  let iAgreeH := nIn + 7
  let iEq := nIn + 8
  let iEqRefl := nIn + 9
  let iNat := nIn + 10
  let iNatZero := nIn + 11
  let iRefA := nIn + 12
  let iRefUndeclared := nIn + 13
  let nameRows := [
    (json% {"in": $iBook, "str": {"pre": 0, "str": "Book"}}).compress,
    (json% {"in": $iBookH, "str": {"pre": $iBook, "str": "H"}}).compress,
    (json% {"in": $iRef, "str": {"pre": 0, "str": "Ref"}}).compress,
    (json% {"in": $iRefP, "str": {"pre": $iRef, "str": "P"}}).compress,
    (json% {"in": $iAgreePre, "str": {"pre": 0, "str": "_arta_reference"}}).compress,
    (json% {"in": $iAgreeBook, "str": {"pre": $iAgreePre, "str": "Book"}}).compress,
    (json% {"in": $iAgreeH, "str": {"pre": $iAgreeBook, "str": "H"}}).compress,
    (json% {"in": $iEq, "str": {"pre": 0, "str": "Eq"}}).compress,
    (json% {"in": $iEqRefl, "str": {"pre": $iEq, "str": "refl"}}).compress,
    (json% {"in": $iNat, "str": {"pre": 0, "str": "Nat"}}).compress,
    (json% {"in": $iNatZero, "str": {"pre": $iNat, "str": "zero"}}).compress,
    (json% {"in": $iRefA, "str": {"pre": $iRef, "str": "A"}}).compress,
    (json% {"in": $iRefUndeclared, "str": {"pre": $iRef, "str": "Undeclared"}}).compress
  ]
  let lOne := nIl + 1
  let levelRows := [(json% {"il": $lOne, "succ": 0}).compress]
  -- Expressions: Prop, Eq.{1}, Nat, Nat.zero, Eq.{1} Nat Nat.zero Nat.zero (T), Ref.P, Eq.{1} Prop T Ref.P, Eq.refl.{1} Prop T,
  -- plus Ref.A, Eq.{1} Prop Ref.A Ref.P, Eq.refl.{1} Prop Ref.A, Ref.Undeclared.
  let eProp := nIe
  let eEq1 := nIe + 1
  let eNat := nIe + 2
  let eNatZero := nIe + 3
  let eEqNat := nIe + 4
  let eEqNatZ := nIe + 5
  let eT := nIe + 6
  let eRefP := nIe + 7
  let eEqProp := nIe + 8
  let eEqPropT := nIe + 9
  let eAgreeTy := nIe + 10
  let eRefl1 := nIe + 11
  let eReflProp := nIe + 12
  let eAgreeVal := nIe + 13
  let eRefA := nIe + 14
  let eEqPropA := nIe + 15
  let eAgreeTyA := nIe + 16
  let eAgreeValA := nIe + 17
  let eRefUndeclared := nIe + 18
  let exprRows := [
    (json% {"ie": $eProp, "sort": 0}).compress,
    (json% {"ie": $eEq1, "const": {"name": $iEq, "us": [$lOne]}}).compress,
    (json% {"ie": $eNat, "const": {"name": $iNat, "us": []}}).compress,
    (json% {"ie": $eNatZero, "const": {"name": $iNatZero, "us": []}}).compress,
    (json% {"ie": $eEqNat, "app": {"fn": $eEq1, "arg": $eNat}}).compress,
    (json% {"ie": $eEqNatZ, "app": {"fn": $eEqNat, "arg": $eNatZero}}).compress,
    (json% {"ie": $eT, "app": {"fn": $eEqNatZ, "arg": $eNatZero}}).compress,
    (json% {"ie": $eRefP, "const": {"name": $iRefP, "us": []}}).compress,
    (json% {"ie": $eEqProp, "app": {"fn": $eEq1, "arg": $eProp}}).compress,
    (json% {"ie": $eEqPropT, "app": {"fn": $eEqProp, "arg": $eT}}).compress,
    (json% {"ie": $eAgreeTy, "app": {"fn": $eEqPropT, "arg": $eRefP}}).compress,
    (json% {"ie": $eRefl1, "const": {"name": $iEqRefl, "us": [$lOne]}}).compress,
    (json% {"ie": $eReflProp, "app": {"fn": $eRefl1, "arg": $eProp}}).compress,
    (json% {"ie": $eAgreeVal, "app": {"fn": $eReflProp, "arg": $eT}}).compress,
    (json% {"ie": $eRefA, "const": {"name": $iRefA, "us": []}}).compress,
    (json% {"ie": $eEqPropA, "app": {"fn": $eEqProp, "arg": $eRefA}}).compress,
    (json% {"ie": $eAgreeTyA, "app": {"fn": $eEqPropA, "arg": $eRefP}}).compress,
    (json% {"ie": $eAgreeValA, "app": {"fn": $eReflProp, "arg": $eRefA}}).compress,
    (json% {"ie": $eRefUndeclared, "const": {"name": $iRefUndeclared, "us": []}}).compress
  ]
  let declH := (json% {"axiom": {"isUnsafe": false, "levelParams": [], "name": $iBookH, "type": $eT}}).compress
  let declRef := (json% {"def": {"all": [$iRefP], "hints": "abbrev", "levelParams": [], "name": $iRefP, "safety": "safe", "type": $eProp, "value": $eT}}).compress
  let declAgree := (json% {"thm": {"all": [$iAgreeH], "levelParams": [], "name": $iAgreeH, "type": $eAgreeTy, "value": $eAgreeVal}}).compress
  let declRefAlias := (json% {"def": {"all": [$iRefA], "hints": "abbrev", "levelParams": [], "name": $iRefA, "safety": "safe", "type": $eProp, "value": $eRefP}}).compress
  let declRefDangling := (json% {"def": {"all": [$iRefA], "hints": "abbrev", "levelParams": [], "name": $iRefA, "safety": "safe", "type": $eProp, "value": $eRefUndeclared}}).compress
  let declRefSelf := (json% {"def": {"all": [$iRefA], "hints": "abbrev", "levelParams": [], "name": $iRefA, "safety": "safe", "type": $eProp, "value": $eRefA}}).compress
  let declHAlias := (json% {"axiom": {"isUnsafe": false, "levelParams": [], "name": $iBookH, "type": $eRefA}}).compress
  let declAgreeAlias := (json% {"thm": {"all": [$iAgreeH], "levelParams": [], "name": $iAgreeH, "type": $eAgreeTyA, "value": $eAgreeValA}}).compress
  let mkArena (extra : List String) : IO Export := do
    let text := "\n".intercalate (lines ++ nameRows ++ levelRows ++ exprRows ++ extra) ++ "\n"
    RecordFixture.checked (readExport text)
  let challenge ← mkArena [declH]
  let refExport ← mkArena [declRef]
  let refWithoutR ← mkArena []
  let extended ← mkArena [declRef, declAgree]
  let extendedWithH ← mkArena [declH, declRef, declAgree]
  let refOutOfOrder ← mkArena [declRefAlias, declRef]
  let refInOrder ← mkArena [declRef, declRefAlias]
  let refDangling ← mkArena [declRefDangling, declRef]
  let refSelf ← mkArena [declRefSelf, declRef]
  let challengeAlias ← mkArena [declRef, declRefAlias, declHAlias]
  let extendedAlias ← mkArena [declRef, declRefAlias, declAgreeAlias]
  let refDigest ← RecordFixture.checked (refExport.declHash `Ref.P)
  let refSha := String.ofList (List.replicate 64 'a')
  let otherSha := String.ofList (List.replicate 64 'b')
  let badHash := (if refDigest.hex.startsWith "0" then "1" else "0") ++ (refDigest.hex.drop 1).toString
  let mkReg (hash sha : String) (lvls : Nat) : IO ReferenceRegistry := do
    let j := json% {"entries": [{"key": "unit:H", "heading": ["Book", "H"], "reference": ["Ref", "P"],
      "declHash": $hash, "levels": $lvls, "exportSha256": $sha}]}
    RecordFixture.checked (readRegistry j)
  let heads ← RecordFixture.checked (readHeadings (json% [{"theorem": ["Book", "H"]}]))
  let roots := [`Eq, `propext, `Classical.choice, `Quot.sound]
  let runCheckWith (reg : ReferenceRegistry) (chA refA extA : Export) :=
    (checkAgreement roots foundation heads reg chA refA extA refSha).run 1000000000
  let runCheck (reg : ReferenceRegistry) (refA extA : Export) :=
    runCheckWith reg challenge refA extA
  let goodReg ← mkReg refDigest.hex refSha 0
  -- Positive control: matching declHash and exportSha256 passes.
  let .ok _ := runCheck goodReg refExport extended
    | throw (IO.userError "checkAgreement rejected a valid unit agreement")
  let expectRefused (label : String) (res : Result (Report × Nat)) (needle : String) : IO Unit := do
    let .refused r := res | throw (IO.userError s!"{label}: expected refusal containing {needle}")
    unless r.message.contains needle do
      throw (IO.userError s!"{label}: expected {needle}, got {r.message}")
  -- A declHash mismatch is refused even when exportSha256 matches.
  expectRefused "bad declHash" (runCheck (← mkReg badHash refSha 0) refExport extended)
    "pinned reference declaration hash differs"
  expectRefused "bad exportSha256" (runCheck (← mkReg refDigest.hex otherSha 0) refExport extended)
    "reference export SHA-256 differs from registry pin"
  expectRefused "bad levels" (runCheck (← mkReg refDigest.hex refSha 1) refExport extended)
    "universe arity differs from registry pin"
  expectRefused "missing reference" (runCheck goodReg refWithoutR extended)
    "pinned reference absent from reference export"
  expectRefused "extended keeps H" (runCheck goodReg refExport extendedWithH)
    "unpermitted axiom"
  -- A refExport not in dependency order must be refused fail-closed,
  -- including when an out-of-order alias before R would otherwise bypass the reach check.
  expectRefused "out-of-order refExport reach bypass"
    (runCheckWith goodReg challengeAlias refOutOfOrder extendedAlias)
    "reference export is not in dependency order: Ref.A depends on Ref.P"
  expectRefused "out-of-order refExport"
    (runCheck goodReg refOutOfOrder extended)
    "reference export is not in dependency order: Ref.A depends on Ref.P"
  expectRefused "dangling refExport dependency"
    (runCheck goodReg refDangling extended)
    "reference export is not in dependency order: Ref.A depends on Ref.Undeclared"
  expectRefused "self-referential refExport declaration"
    (runCheck goodReg refSelf extended)
    "reference export is not in dependency order: Ref.A depends on Ref.A"
  let .ok _ := runCheck goodReg refInOrder extended
    | throw (IO.userError "checkAgreement rejected valid in-order refExport with post-R alias")
  expectRefused "in-order refExport post-R alias still caught by reach check"
    (runCheckWith goodReg challengeAlias refInOrder extendedAlias)
    "mentions its own reference"
  IO.println "Agreement unit controls passed (valid, bad declHash, bad exportSha256, bad levels, missing reference, retained axiom H, refExport dependency order)."

#eval checkAgreementUnit

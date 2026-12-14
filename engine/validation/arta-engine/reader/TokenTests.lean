import ArtaReader.Parser

open Lean ArtaReader

private def tokenRoles (s : String) : Except Search.Failure (List (String × TokenRole)) := Search.evaluate do
  let [ts] ← Tokens.read s ["◇", "◇◇"] | throw "expected one lexical assignment"
  return ts.map fun t => (t.text, t.role)

#guard tokenRoles "a -b" matches .error (.grammar _)
#guard tokenRoles "a ≤-b" matches .error (.grammar _)
#guard tokenRoles "a | b" matches .error (.grammar _)
#guard tokenRoles "||v||" matches .error (.grammar _)
#guard (tokenRoles "‖re ‖v‖‖").toOption == some
  [("‖", .opening), ("re", .word), ("‖", .opening), ("v", .word), ("‖", .closing), ("‖", .closing)]
#guard (tokenRoles "‖v‖²").toOption == some [("‖", .opening), ("v", .word), ("‖", .closing), ("²", .superscript)]
#guard (tokenRoles "a ⋅ -b").toOption == some [("a", .word), ("⋅", .binary), ("-", .leading), ("b", .word)]
#guard (tokenRoles "T*").toOption == some [("T", .word), ("*", .trailing)]
#guard (tokenRoles "a◇◇b").toOption == some [("a", .word), ("◇◇", .binary), ("b", .word)]
#guard tokenRoles "a◇◇◇b" matches .error (.grammar _)

private def compounds := Tokens.read "finite-dimensional-space" [] [] ["finite-dimensional", "finite-dimensional-space"]
#guard Search.evaluate compounds 1 matches .error .exhausted
#guard (Search.evaluate compounds 2).toOption.any fun readings => readings.length == 2

private def nestedNorm : Except Search.Failure String := Search.evaluate do
  let s : Scope := {opens := [.alias `re `RCLike.re]}
  return (← parse s [{name := `v}] "‖re ‖v‖‖").formula.parenthesized

#guard nestedNorm.toOption == some "‖(re ‖v‖)‖"

-- Measure just the unique reading, as distinct from declaring the table or
-- checking every parenthesis insertion. Both have their own work to do.
private def readsWithin (rows : List BookRow) (text : String) (units : Nat) : Bool :=
  let Γ := [`f, `v, `P, `Q, `R, `S].map fun n => ({name := n} : Binder)
  match FormulaRead.result (rows.foldlM (fun t r => t.declare r default [] []) BookTable.empty) with
  | .error _ => false
  | .ok table => (Search.evaluate (parseReading {} Γ text table) units).isOk

private def stopRow (owner : Name) (pieces : List Piece) (band : Band := .addition) : BookRow :=
  let pat := Pattern.pieces pieces
  ⟨owner, pat, .fixed band, .priorField 0 (List.finRange pat.arity)⟩

private def fieldStops (n : Nat) : Bool :=
  let f := Piece.field .term
  let wrap := stopRow `Book.wrap [.literal "wrap" .word, f, .literal "⟦" .opening, f, .literal "⟧" .closing]
  -- A3b forbids a row head that also separates the fields of wrap.
  let pair := stopRow `Book.pair [.literal "⟬" .opening, f, .literal "," .separator, f, .literal "⟭" .closing]
  let norm := stopRow `Book.norm [.literal "‖" .opening, f, .literal "," .separator, f, .literal "‖" .closing]
  let pack := stopRow `Book.pack [.literal "pack" .word, f] .application
  let copies s := String.join (List.replicate n s)
  let args := copies " ⟬P, Q⟭"
  let bars := copies " ‖v‖"
  let nested := String.join (List.replicate (n - 1) "wrap f ") ++ "wrap P" ++ copies " ⟦Q⟧"
  readsWithin [] ("‖f" ++ bars ++ "‖") (3 * n + 3) &&
  readsWithin [norm] ("‖P, f" ++ bars ++ "‖") (6 * n + 7) &&
  readsWithin [wrap, pair] ("wrap f" ++ args ++ " ⟦R⟧") (8 * n + 10) &&
  readsWithin [wrap] nested (7 * n) &&
  readsWithin [wrap, pack] ("wrap " ++ copies "pack " ++ "P ⟦Q⟧") (4 * n + 7) &&
  readsWithin [wrap, pair] ("wrap ⟬f" ++ args ++ ", R⟭ ⟦S⟧") (5 * n + 16)

#guard fieldStops 8
#guard fieldStops 16

-- Lean's native grouping and the independent reader must choose the same children.
example (P Q R : Prop) : (P ∧ Q ∨ R) = ((P ∧ Q) ∨ R) := rfl

private def conjunctionFirst : Except Search.Failure Bool := Search.evaluate do
  let tree ← parse {} [{name := `R}, {name := `Q}, {name := `P}] "P ∧ Q ∨ R"
  return match tree.formula with
    | .binary .or (.binary .and (.var p) (.var q)) (.var r) =>
      p.val.val == 2 && q.val.val == 1 && r.val.val == 0
    | _ => false

#guard conjunctionFirst.toOption == some true

private def callReading (s : String) : Option String := do
  let Γ := [`f, `g, `x, `y, `T].map fun n => ({ name := n } : Binder)
  return (← (Search.evaluate (parse {} Γ s)).toOption).formula.parenthesized

#guard callReading "f(x,y)" == some "f(x, y)"
#guard callReading "f((x,y))" == some "f((x, y))"
#guard callReading "g x(T)" == some "(g x(T))"
#guard callReading "g (x(T))" == callReading "g x(T)"
#guard callReading "(g x)(T)" == some "(g x)(T)"

-- Fixed openers at e92dccc76. Only the tight parenthesis starts a call.
#guard callReading "f(x)" == some "f(x)"
#guard callReading "f (x)" == some "(f x)"
#guard ["[x]", "⟨x⟩", "{1, …, 2}", "‖x‖"].all fun arg =>
  callReading ("f " ++ arg) == some ("(f " ++ arg ++ ")") &&
  (Search.evaluate (parse {} [{name := `f}, {name := `x}] ("f" ++ arg)) matches .error (.grammar _))

private def minusAfter (text : String) : Option TokenRole := do
  let [ts] ← (Search.evaluate (Tokens.read text ["⊕"] ["⊕"])).toOption | none
  return (← ts.find? (·.text == "-")).role

#guard minusAfter "⊕[k ← S] -f k" == some .leading
#guard minusAfter "⊕[j ← T] ⊕[k ← S] -f j k" == some .leading
#guard minusAfter "U⊕[v] - w" == some .binary
#guard minusAfter "U⊕[v ← ] - w" == some .binary
#guard minusAfter "U⊕[v ← a:] - w" == some .binary

private def commentGap : Except Search.Failure Bool := Search.evaluate do
  let text := "f/- α /- nested -/\n -/x"
  let [ts] ← Tokens.read text | throw "expected one tokenization"
  let [f, x] := ts | throw "comment entered the token stream"
  return f.text == "f" && f.gapAfter && x.gapBefore && x.line == 2 && x.column == 3 &&
    x.startByte + 1 == text.utf8ByteSize

#guard commentGap.toOption == some true

private def diagnostic (s why : String) : Bool :=
  match Search.evaluate (Tokens.read s) with
  | .error (.grammar e) => e.contains why
  | .error .exhausted | .ok _ => false

#guard diagnostic ("x -- " ++ String.singleton (Char.ofNat 0x202e) ++ "\n y") "bidi control"
#guard diagnostic ("x /- " ++ String.singleton (Char.ofNat 0xe01ef) ++ " -/ y") "default-ignorable"
#guard diagnostic ("x /- " ++ String.singleton (Char.ofNat 0xfeff) ++ " -/ y") "byte-order mark"
#guard diagnostic "x /- unfinished" "unclosed block comment"
#guard diagnostic "x -- γ\r∧ y" "byte 7: bare carriage return"
#guard diagnostic ("x -- γ" ++ String.singleton (Char.ofNat 0x2028) ++ "∧ y") "byte 7: Unicode line separator"
#guard diagnostic ("x -- γ" ++ String.singleton (Char.ofNat 0x2029) ++ "∧ y") "byte 7: Unicode line separator"
#guard diagnostic "x -- γ\r" "byte 7: bare carriage return"
#guard (Search.evaluate (Tokens.read "x -- γ\r\n∧ y")).toOption.any fun readings =>
  match readings with
  | [[_, op, _]] => op.text == "∧" && op.startByte == 9 && op.line == 2 && op.column == 0
  | _ => false

private def fileBOM : Except Search.Failure Bool := Search.evaluate do
  let src ← SourceText.decode ((String.singleton (Char.ofNat 0xfeff) ++ "α").toUTF8)
  let [[t]] ← Tokens.readSource src | throw "expected one file token"
  return t.text == "α" && t.startByte == 3 && t.endByte == 5 && t.column == 0

#guard fileBOM.toOption == some true
#guard (SourceText.decode ⟨#[0xc0, 0xaf]⟩).isOk == false
#guard (SourceText.decode ⟨#[0xe2, 0x82]⟩).isOk == false
#guard diagnostic ("x -- " ++ String.singleton (Char.ofNat 0x7f)) "disallowed control"

#guard callReading "x²(T)" == some "(x²)(T)"
#guard callReading "x⁻¹(T)" == some "(x⁻¹)(T)"
#guard callReading "f x⁻¹" == callReading "f (x⁻¹)"
#guard callReading "-x²" != callReading "(-x)²"

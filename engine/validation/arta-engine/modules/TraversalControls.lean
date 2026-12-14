import ArtaEngine.Modules.Interface

open Lean ArtaEngine.Modules

private def exhausted {α : Type} (result : Except AdmissionError α) (reason : String) : Except String Unit :=
  match result with
  | .error (.unavailable actual) => unless actual == reason do throw actual
  | .error (.refused detail) => throw s!"budget exhaustion became a refusal: {detail}"
  | .ok _ => throw s!"expected no verdict: {reason}"

private def encode (term : Expr) (budget : Nat) (conventions : Bool) :=
  (Encoding.expr [`u] conventions term budget).run (ByteArray.empty.push 255)

private def threshold (term : Expr) (count : Nat) (reason : String) : Except String Unit := do
  unless ← (termScoped [`u] 0 term count).mapError AdmissionError.message do throw "valid term failed scope"
  exhausted (termScoped [`u] 0 term (count - 1)) reason
  for conventions in [false, true] do
    let (_, bytes) ← (encode term count conventions).mapError AdmissionError.message
    unless bytes[0]? == some 255 && bytes.size > 1 do throw "encoding lost its prefix or term"
    exhausted (encode term (count - 1) conventions) reason

-- Every admitted expression and universe constructor occurs here. Only the
-- outer binder is a source parameter. The binder inside the result is local.
private def sample : Expr :=
  .forallE `outer (.sort (.imax (.succ .zero) (.param `u)))
    (.letE `x (.const `Types.T [.max (.param `u) .zero])
      (.lit (.strVal "α"))
      (.lam `f (.bvar 1) (.app (.proj `Data.Payload 2 (.bvar 0)) (.lit (.natVal 42))) .strictImplicit)
      true) .instImplicit

private def checks : Except String Unit := do
  let names := [Name.anonymous, `u, `v, Name.num `u 1]
  for first in names do
    for second in names do
      for params in [[], [first], [first, second], [first, second, first]] do
        let index := UniverseParams.ofList params
        unless index.distinct == (params.eraseDups == params && !params.contains Name.anonymous) do
          throw "universe parameter validity changed"
        for name in names do
          unless index.position? name == params.idxOf? name do throw "universe parameter position changed"
  let termLimit := "term traversal budget exhausted"
  let levelLimit := "universe traversal budget exhausted"
  threshold sample 11 termLimit
  threshold (.lit (.natVal 0)) 1 termLimit
  let leaf := Expr.lit (.natVal 1)
  let tree := (List.range 5).foldl (fun t _ => mkApp t t) leaf
  threshold tree 63 termLimit
  let large := (List.range 16).foldl (fun t _ => mkApp t t) leaf
  exhausted (termScoped [] 0 large 63) termLimit
  exhausted (encode large 63 false) termLimit

  -- Reusing a universe under two different nodes spends both occurrences.
  let u := Level.max (.param `u) .zero
  threshold (.app (.sort u) (.const `C [u])) 6 levelLimit
  let shared := (List.range 14).foldl (fun l _ => Level.imax l l) (.param `u)
  exhausted (termScoped [`u] 0 (.sort shared) 63) levelLimit
  exhausted (encode (.sort shared) 63 true) levelLimit

  let lit := Expr.lit (.natVal 0)
  let localRef := Expr.bvar 0
  for bad in [Expr.forallE `x localRef lit .default, .lam `x localRef lit .implicit,
      .letE `x localRef lit lit false, .letE `x lit localRef lit true,
      .app (.lam `x lit localRef .default) localRef, .const .anonymous [],
      .proj .anonymous 0 lit, .sort (.param `outside), .mdata {} lit,
      .fvar ⟨`x⟩, .mvar ⟨`x⟩] do
    unless (termScoped [] 0 bad 16) matches .ok false do throw "invalid scope received the wrong judgment"
  unless (termScoped [] 1 (.letE `x localRef localRef (.bvar 1) false) 4) matches .ok true do
    throw "lost the enclosing citation telescope"
  let shape ← ChapterShape.fixture
  let d := (← shape.select none).toDeclarationReading
  let shapeWith := fun params type => ChapterShape.ofReadings shape.id shape.namespaceRoot shape.publishedSource
    shape.bookKind shape.source shape.imports shape.scopes
    #[{d with record := .theoremHeader ⟨d.name, params, type⟩ [d.name], parameterCount := 1}]
  -- The actual constructor uses the installation limit. Each doubling adds just one DAG node.
  let beyondDefault := (List.range (ArtaEngine.Structural.termBudget.log2 + 1)).foldl (fun t _ => mkApp t t) leaf
  exhausted (shapeWith [`u] beyondDefault) termLimit
  exhausted ((Encoding.expr [] false beyondDefault).run ByteArray.empty) termLimit
  -- A malformed universe list must not mask a traversal limit.
  for params in [[`u, `u], [Name.anonymous], [`u, Name.anonymous]] do
    exhausted (shapeWith params beyondDefault) termLimit
    let .error (.refused why) := shapeWith params sample | throw "invalid universes in a small header"
    unless why == s!"unscoped declaration header {d.name}" do throw why
  let rebuilt ← (shapeWith [`u] sample).mapError AdmissionError.message
  let iface ← (ChapterInterface.extract rebuilt).mapError AdmissionError.message
  unless iface.canonicalBytes.size == 266 &&
      iface.hash.hex == "0506155a1529a5c68cf8d4861c8e70a2c5f40e02369e917e9d86849d66c03278" do
    throw "the version-3 interface bytes changed"

private def heading (name : Name) (params : List Name) (type : Expr) (span : Span) (parameterCount := 0) :
    DeclarationReading :=
  { record := .theoremHeader ⟨name, params, type⟩ [name], kind := .theoremHeading, parameterCount,
    origin := .written span }

private def frozen (text : String) : Except String SourceSnapshot :=
  SourceSnapshot.freeze text.toUTF8 (Digest.ofBytes text.toUTF8)

private def shape (source : SourceSnapshot) (scopes : Array ChapterScope) (readings : Array DeclarationReading) :
    Except String ChapterShape :=
  (ChapterShape.ofReadings ⟨`Book, `Chapter⟩ `Root `RootSource .ordinary source #[] scopes readings).mapError
    AdmissionError.message

private def oneScope : Array ChapterScope := #[⟨0, `Root, #[], #[], #[]⟩]

private def named (stem : String) (i salt : Nat) : Name := `Root ++ Name.mkSimple s!"{stem}{i}_{salt}"

/-- Row 39: one declaration with `n` universe parameters, each used once in its header, shaped and
encoded. -/
private def universes (salt n : Nat) : Except String Nat := do
  let text := "Theorem t\n"
  let params := (List.range n).map fun i => Name.mkSimple s!"u{i}_{salt}"
  let level := params.foldr (fun p l => Level.max (.param p) l) .zero
  let type := Expr.forallE `outer (.sort level) (.lit (.natVal 0)) .default
  let s ← shape (← frozen text) oneScope #[heading (named "t" 0 salt) params type ⟨0, text.utf8ByteSize - 1⟩ 1]
  let iface ← (ChapterInterface.extract s).mapError AdmissionError.message
  return iface.canonicalBytes.size

/-- Row 40, first half: `n` scopes and `n` declarations, one per line. -/
private def scopes (salt n : Nat) : Except String Nat := do
  let text := String.join (List.replicate n "x\n")
  let scopes := (List.range n).toArray.map fun i => ({ fromByte := 2 * i, namespaceName := `Root } : ChapterScope)
  let readings := (List.range n).toArray.map fun i => heading (named "d" i salt) [] (.sort .zero) ⟨2 * i, 2 * i + 1⟩
  return (← shape (← frozen text) scopes readings).declarations.size

/-- Row 40, second half: `n` written readings, then a written owner whose span holds `n` generated
declarations. -/
private def owners (salt n : Nat) : Except String Nat := do
  let text := String.join (List.replicate (2 * n + 1) "x\n")
  let written := (List.range n).toArray.map fun i => heading (named "w" i salt) [] (.sort .zero) ⟨2 * i, 2 * i + 1⟩
  let owner := named "owner" 0 salt
  let generated := (List.range n).toArray.map fun j =>
    let span : Span := ⟨2 * (n + j), 2 * (n + j) + 1⟩
    { heading (named "g" j salt) [] (.sort .zero) span with origin := .generated owner span }
  let all := written.push (heading owner [] (.sort .zero) ⟨2 * n, 4 * n - 1⟩) ++ generated
  return (← shape (← frozen text) oneScope all).declarations.size

/-- A source span can start exactly at a scope boundary or in its interior. -/
private def scopePositions : Except String Unit := do
  let source ← frozen "x\nx\nx\nx\nx\n"
  let starts := #[0, 4, 8].map fun offset => ({ fromByte := offset, namespaceName := `Root } : ChapterScope)
  let readings := (Array.range 5).map fun i => heading (named "d" i 0) [] (.sort .zero) ⟨2*i, 2*i+1⟩
  let chapter ← shape source starts readings
  unless chapter.declarations.map (·.scope.val) == #[0, 0, 1, 1, 2] do throw "wrong scopes at source boundaries"

/-- One run's time. The clock reading salts every name, so no run reuses another's work. -/
private def timed (case : Nat → Nat → Except String Nat) (n : Nat) : IO Nat := do
  let start ← IO.monoNanosNow
  match case start n with
  | .ok _ => pure ()
  | .error e => throw (IO.userError s!"case failed at {n}: {e}")
  return (← IO.monoNanosNow) - start

/-- Sixteen times the input is about 22 times the work for an ordered index and 256 times for a
quadratic scan. Compare the least of five interleaved runs to tolerate scheduler noise. -/
private def curve (label : String) (case : Nat → Nat → Except String Nat) : IO Unit := do
  let n := 256
  let mut small := 0
  let mut large := 0
  for run in [0:5] do
    let a ← timed case n
    let b ← timed case (16 * n)
    small := if run == 0 then a else min small a
    large := if run == 0 then b else min large b
  let ratio := large.toFloat / small.toFloat
  IO.println s!"{label}: N={n} {small / 1000} µs, 16N={16 * n} {large / 1000} µs, ratio {ratio}"
  unless ratio ≤ 64.0 do throw (IO.userError s!"{label} exceeded the scaling limit of 64")

def main : IO Unit := do
  IO.ofExcept checks
  curve "universe parameters" universes
  IO.ofExcept scopePositions
  curve "scope starts" scopes
  curve "generating declarations" owners
  IO.println "Scope and canonical encoding passed exact occurrence limits, shared term and universe DAGs, and the version-3 byte check."

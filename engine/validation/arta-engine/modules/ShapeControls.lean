import ArtaEngine.Modules.Interface

open Lean ArtaEngine.Modules

private def refused {α : Type} (result : Except String α) (expected : String) : Except String Unit :=
  match result with
  | .ok _ => .error s!"accepted a case requiring '{expected}'"
  | .error detail => unless detail.contains expected do throw s!"expected '{expected}', got '{detail}'"

private def refusedReading {α : Type} (r : Except AdmissionError α) (expected : String) : Except String Unit :=
  match r with
  | .error (.refused detail) => unless detail.contains expected do throw detail
  | .error (.unavailable detail) => throw s!"expected refusal, got no verdict: {detail}"
  | .ok _ => throw s!"expected refusal: {expected}"

private def checks : Except String Unit := do
  let vectors := [
    ("", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
    ("abc", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
    (String.ofList (List.replicate 28 'α'), "3d091ef3e16445e9a671329a3a6d7461be2e612534b371385f0bba912b7b33ff"),
    (String.ofList (List.replicate 64 'x'), "7ce100971f64e7001e8fe5a51973ecdfe1ced42befe7ee8d5fd6219506b5393c")]
  for (data, expected) in vectors do
    unless (Digest.ofBytes data.toUTF8).hex == expected do throw "SHA-256 test vector differs"
  let s ← ChapterShape.fixture
  let heading ← s.select none
  let record := heading.toDeclarationReading
  let recreate := ChapterShape.ofReadings s.id s.namespaceRoot s.publishedSource s.bookKind s.source s.imports
  unless heading.name == `Pilot.identity && s.source.sha256.hex ==
      "08637788599cd1f6e09511049d066519aa32c98e835b050aa1b14f142f64348d" do throw "wrong fixture"
  unless (← heading.origin.span.text s.source) ++ "\n" == s.source.text do throw "wrong heading span"
  refused (s.select (some `Elsewhere.identity)) "exactly one"
  refused (SourceSnapshot.freeze (s.source.bytes.push 0x20) s.source.sha256) "SHA-256 differs"
  let bad : ByteArray := ⟨#[0xc0, 0x80]⟩
  refused (SourceSnapshot.freeze bad (Digest.ofBytes bad)) "not UTF-8"
  let arrows := "→".toUTF8
  let multibyte ← SourceSnapshot.freeze arrows (Digest.ofBytes arrows)
  refused (Span.text ⟨1, 3⟩ multibyte) "UTF-8 source span"
  refused (Span.text ⟨0, 4⟩ multibyte) "UTF-8 source span"
  refusedReading (recreate #[] #[record]) "initial scope"
  refusedReading (recreate (s.scopes ++ s.scopes) #[record]) "scope position"
  refusedReading (recreate s.scopes #[record, record]) "duplicate"
  refusedReading (recreate s.scopes #[{ record with kind := .definition }]) "inconsistent declaration"
  refusedReading (recreate s.scopes #[{ record with parameterCount := 3 }]) "exceed the header telescope"
  let interfaceWith := fun (localName parameter : Lean.Name) (info : Lean.BinderInfo) => do
    let prop := Lean.Expr.sort .zero
    let domain := Lean.Expr.forallE localName prop prop info
    let type := Lean.Expr.forallE `f domain (.forallE parameter prop domain .implicit) .default
    let decl := {record with parameterCount := 2, record := .theoremHeader ⟨record.name, [], type⟩ [record.name]}
    (recreate s.scopes #[decl] >>= Encoding.interface).mapError AdmissionError.message
  let original ← interfaceWith `localVar `second .default
  unless original == (← interfaceWith `another `second .instImplicit) &&
      original != (← interfaceWith `localVar `renamed .default) do
    throw "an inner binder displaced the second parameter's calling convention"
  refusedReading (recreate s.scopes #[{ record with origin := .generated `Pilot.absent ⟨0, 1⟩ }]) "missing generating"
  let ownPin := ⟨s.id, s.source.sha256⟩
  refusedReading (ChapterShape.ofReadings s.id s.namespaceRoot s.publishedSource s.bookKind s.source
    #[ownPin] s.scopes #[record]) "self import"
  let escaped := {record with record := .theoremHeader ⟨record.name, [], .bvar 0⟩ [record.name]}
  refusedReading (recreate s.scopes #[escaped]) "unscoped declaration"
  let foreign := {record with record := .theoremHeader ⟨`Other.t, [], record.type⟩ [`Other.t]}
  refusedReading (recreate s.scopes #[foreign]) "foreign declaration"
  let loose : CitationUse := {
    key := .item `PilotSource `Theorem `two none, levelParams := [], levels := [], prerequisites := #[],
    signature := .result (.bvar 0), site := record.origin.span }
  refusedReading (recreate s.scopes #[{record with dependencies := {holes := #[loose]}}]) "unscoped citation"
  let premise : CitationPremise :=
    ⟨.obligation `External `Support.domain, [.zero], .notion (.sort (.succ .zero)) (.const `Predicate [])⟩
  let dependent : CitationUse := {
    key := .item `PilotSource `Theorem `three none, levelParams := [], levels := [], prerequisites := #[premise],
    signature := .result (.bvar 0), site := record.origin.span }
  let withHole := fun (use : CitationUse) => recreate s.scopes #[{record with dependencies := {holes := #[use]}}]
  let h1 ← (withHole dependent >>= ChapterInterface.extract).mapError AdmissionError.message
  let twice := #[dependent, {dependent with site := ⟨0, 1⟩}]
  let repeated ← (recreate s.scopes #[{record with dependencies := {holes := twice}}] >>=
    ChapterInterface.extract).mapError AdmissionError.message
  unless repeated.canonicalBytes == h1.canonicalBytes do throw "two sites for one citation changed the interface"
  let alternate := {premise with key := .obligation `External `Another.domain}
  let h2 ← (withHole {dependent with prerequisites := #[alternate]} >>= ChapterInterface.extract).mapError AdmissionError.message
  unless h1.hash != h2.hash do throw "a prerequisite lost its key"
  let otherLevel := {premise with levels := [.succ .zero]}
  let h3 ← (withHole {dependent with prerequisites := #[otherLevel]} >>= ChapterInterface.extract).mapError AdmissionError.message
  unless h1.hash != h3.hash do throw "a prerequisite lost its levels"
  refusedReading (withHole {dependent with prerequisites := #[{premise with signature := .result (.bvar 0)}]})
    "unscoped citation signature"
  refusedReading (withHole {dependent with prerequisites := #[{premise with levels := [.param `unknown]}]})
    "invalid citation identity or universes"
  refusedReading (withHole {dependent with key := .obligation .anonymous `Support.domain})
    "invalid citation identity or universes"
  let auxiliary := {record with
    record := .theoremHeader ⟨`Pilot.field, [], record.type⟩ [`Pilot.field]
    kind := .proofField
    origin := .generated record.name ⟨0, 1⟩}
  let extended ← (recreate s.scopes #[auxiliary, record]).mapError AdmissionError.message
  unless extended.declarations.size == 2 && extended.headings.size == 1 do throw "generated heading selected"
  let empty ← (recreate s.scopes #[]).mapError AdmissionError.message
  refused (empty.select none) "exactly one"
  -- Scopes with pinned rows and heading titles encode in the interface.
  let rowScope := #[⟨0, s.namespaceRoot, #[], #[], #[`Axler.orthogonal]⟩]
  let rowShape ← (recreate rowScope #[record]).mapError AdmissionError.message
  let rowIface ← (Encoding.interface rowShape).mapError AdmissionError.message
  let baseIface ← (Encoding.interface s).mapError AdmissionError.message
  unless rowIface != baseIface do throw "scope rows did not enter the canonical interface"
  let twoRowsA ← (recreate #[⟨0, s.namespaceRoot, #[], #[], #[`Axler.orthogonal, `Axler.inner]⟩] #[record]).mapError AdmissionError.message
  let twoRowsB ← (recreate #[⟨0, s.namespaceRoot, #[], #[], #[`Axler.inner, `Axler.orthogonal]⟩] #[record]).mapError AdmissionError.message
  unless (← (Encoding.interface twoRowsA).mapError AdmissionError.message) !=
      (← (Encoding.interface twoRowsB).mapError AdmissionError.message) do
    throw "scope row order did not enter the canonical interface"
  let withDigest ← (ChapterShape.ofReadings s.id s.namespaceRoot s.publishedSource s.bookKind s.source s.imports
    rowScope #[record] (some (Digest.ofBytes "row-a".toUTF8))).mapError AdmissionError.message
  let otherDigest ← (ChapterShape.ofReadings s.id s.namespaceRoot s.publishedSource s.bookKind s.source s.imports
    rowScope #[record] (some (Digest.ofBytes "row-b".toUTF8))).mapError AdmissionError.message
  unless (← (Encoding.interface withDigest).mapError AdmissionError.message) !=
      (← (Encoding.interface otherDigest).mapError AdmissionError.message) do
    throw "pinned rows digest did not enter the canonical interface"
  refusedReading (recreate #[⟨0, s.namespaceRoot, #[], #[], #[.anonymous]⟩] #[record]) "invalid or duplicate row owner"
  refusedReading (recreate #[⟨0, s.namespaceRoot, #[], #[], #[`Axler.orthogonal, `Axler.orthogonal]⟩] #[record]) "invalid or duplicate row owner"
  let retitled ← (recreate s.scopes #[{record with title := some "0 = 1"}]).mapError AdmissionError.message
  let untitled ← (recreate s.scopes #[{record with title := none}]).mapError AdmissionError.message
  unless (← (Encoding.interface retitled).mapError AdmissionError.message) != baseIface &&
      (← (Encoding.interface untitled).mapError AdmissionError.message) != baseIface do
    throw "heading title did not enter the canonical interface"

def main : IO Unit := do
  IO.ofExcept checks
  IO.println "Chapter shape controls passed (source pins, UTF-8 spans, scope, declaration ownership, rows, titles and heading selection)."

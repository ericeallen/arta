module
public import ArtaReader.Lexicon

/-!
# Source Text Screening

First gate on raw source text before lexing. Rejects invalid UTF-8, bidirectional-override controls
(Trojan Source), Unicode line separators (`U+2028`, `U+2029`), bare carriage returns, C0/C1 control
characters outside tab/LF/CR, misplaced byte-order marks, and all 4,174 Unicode 16.0.0
`Default_Ignorable_Code_Point` scalars so visually hidden characters cannot alter how a source
file is parsed.
-/

public section
namespace ArtaReader

/-- Validated source retains every original byte offset, including an optional
initial BOM. Formula slices cannot claim a new file's BOM privilege. -/
structure SourceText where
  private mk ::
  contents : String
  firstByte : Nat

namespace SourceText

-- Unicode 16.0.0, DerivedCoreProperties.txt, Default_Ignorable_Code_Point.
-- Adjacent intervals are coalesced. The 17 intervals contain all 4,174 scalars.
private def defaultIgnorable : List (Nat × Nat) :=
  [(0xad, 0xad), (0x34f, 0x34f), (0x61c, 0x61c), (0x115f, 0x1160),
   (0x17b4, 0x17b5), (0x180b, 0x180f), (0x200b, 0x200f), (0x202a, 0x202e),
   (0x2060, 0x206f), (0x3164, 0x3164), (0xfe00, 0xfe0f), (0xfeff, 0xfeff),
   (0xffa0, 0xffa0), (0xfff0, 0xfff8), (0x1bca0, 0x1bca3), (0x1d173, 0x1d17a),
   (0xe0000, 0xe0fff)]

private def bidi (n : Nat) : Bool :=
  n == 0x061c || n == 0x200e || n == 0x200f ||
    (0x202a ≤ n && n ≤ 0x202e) || (0x2066 ≤ n && n ≤ 0x2069)

private def screen (text : String) (initialBOM : Bool) : Read SourceText := do
  let bom := text.startsWith (String.singleton (Char.ofNat 0xfeff)) && initialBOM
  let contents := if bom then (text.drop 1).toString else text
  let firstByte := if bom then 3 else 0
  check contents.toList firstByte
  return ⟨contents, firstByte⟩
where
  check : List Char → Nat → Read Unit
  | [], _ => pure ()
  | c :: rest, pos => do
    let n := c.toNat
    if n == 0xfeff then throw s!"byte {pos}: misplaced byte-order mark"
    if bidi n then throw s!"byte {pos}: bidi control"
    if c == '\r' && rest.head? != some '\n' then throw s!"byte {pos}: bare carriage return"
    if n == 0x2028 || n == 0x2029 then throw s!"byte {pos}: Unicode line separator"
    if (n < 32 && ![9, 10, 13].contains n) || (0x7f ≤ n && n ≤ 0x9f) then
      throw s!"byte {pos}: disallowed control character"
    if n ≥ 0xad && defaultIgnorable.any (fun (lo, hi) => lo ≤ n && n ≤ hi) then
      throw s!"byte {pos}: default-ignorable Unicode character"
    check rest (pos + c.utf8Size)

/-- Screens an already-decoded formula slice, rejecting any BOM (only whole files allow an
initial BOM). -/
def fragment (text : String) : Read SourceText := screen text false

/-- Decodes raw UTF-8 `bytes` of a whole source file and screens them, permitting and stripping a
single leading UTF-8 BOM while recording its 3-byte offset in `firstByte`. -/
def decode (bytes : ByteArray) : Read SourceText := do
  let some text := String.fromUTF8? bytes | throw "invalid UTF-8 in book source"
  screen text true

end SourceText
end ArtaReader

module
public import ArtaEngine.Core.Digest

/-! The two ways bytes enter, one type each.

An author's text is a `Source`. How it was saved is not what it says, so its one edge removes a
leading byte-order mark and the carriage return of each CR LF pair before anything reads or
hashes it. The edge also keeps where each was, so that a place in the text is named to its author
by its byte in the file as saved. A machine's record is an `Artifact`: an export, a manifest, a submitted solution. Its
bytes are its identity, so its edge keeps every one of them, and a `Pin` is compared with
nothing else. A compiler draws the same line: its lexer normalizes the source program, and an
object or interface file trusted by hash is read as bytes. -/

public section
namespace ArtaEngine.Core

/-- An author's text in its one saved form: no byte-order mark and no carriage return. Its
identity is that text. What the edge dropped is kept beside it, only to name places in the file. -/
structure Source where
  private mk ::
  bytes : ByteArray
  digest : Digest
  /-- The bytes of a byte-order mark before the text in the file: three or none. -/
  private markBytes : Nat
  /-- The offsets, in the kept text and ascending, of the newlines that had a carriage return
  before them in the file. -/
  private returns : Array Nat

/-- Run an outer driver's computation with its single allowance. -/
def Source.drive {α : Type} (fuel : Nat) (act : Work α) : IO (Result (α × Nat)) :=
  pure (Work.run fuel act)

private def markAt (raw : ByteArray) (i : Nat) : Bool :=
  if h : i + 2 < raw.size then raw[i] == 0xef && raw[i + 1] == 0xbb && raw[i + 2] == 0xbf else false

private def newlineAt (raw : ByteArray) (i : Nat) : Bool :=
  if h : i < raw.size then raw[i] == 0x0a else false

/-- The text that received bytes say, or the first byte that is neither text nor a record of
how the text was saved.

One byte-order mark at byte 0 and the carriage return of each CR LF pair are dropped. A mark
anywhere else and a carriage return that no newline follows are the author's defects, refused at
their offsets in the received bytes. So the kept bytes hold neither a mark nor a carriage return,
and receiving them again returns them unchanged. A mark's three bytes never occur inside another
UTF-8 character, so none of this needs decoding. A text with nothing to drop keeps its buffer. -/
private def withoutPresentation (raw : ByteArray) : Except String (ByteArray × Nat × Array Nat) := do
  let start := if markAt raw 0 then 3 else 0
  let mut kept := raw
  let mut copying := false
  let mut returns := #[]
  for h : i in [start:raw.size] do
    let byte := raw[i]'h.upper
    if markAt raw i then throw s!"byte {i}: misplaced byte-order mark"
    if byte == 0x0d then
      unless newlineAt raw (i + 1) do throw s!"byte {i}: bare carriage return"
      unless copying do
        kept := raw.extract start i
        copying := true
      -- The newline that follows is the next kept byte.
      returns := returns.push kept.size
    else if copying then kept := kept.push byte
  return (if copying || start == 0 then kept else raw.extract start raw.size, start, returns)

/-- The one edge an author's text enters by, from a file or a stream. Every received byte costs
one unit, kept or dropped, and the source one more. The balance must cover that whole cost
before a byte is read: a short allowance buys no scan, and it gives no verdict even for a text
that the scan would refuse. -/
def Source.receive (bytes : ByteArray) : IO (Work Source) :=
  pure do
    Work.require (bytes.size + 1)
    match withoutPresentation bytes with
    | .error defect => refuse defect
    | .ok (kept, markBytes, returns) =>
      Work.spend (bytes.size - kept.size)
      return ⟨kept, ← Digest.compute kept, markBytes, returns⟩

/-- How many of these ascending offsets are at most `bound`, by bisection of `[low, high)`. Each
step shrinks the interval, so its length is fuel enough. -/
private def countAtMost (offsets : Array Nat) (bound : Nat) : (fuel low high : Nat) → Nat
  | 0, low, _ => low
  | fuel + 1, low, high =>
    if low < high then
      let middle := (low + high) / 2
      if offsets.getD middle 0 ≤ bound then countAtMost offsets bound fuel (middle + 1) high
      else countAtMost offsets bound fuel low middle
    else low

/-- The offset in the file, as its author saved it, of the kept byte at this offset: the kept
offset, the mark's bytes, and one for each carriage return dropped at or before it. The end of
the text maps to the end of the file. -/
def Source.fileOffset (source : Source) (kept : Nat) : Nat :=
  kept + source.markBytes + countAtMost source.returns kept source.returns.size 0 source.returns.size

/-- A half-open span of the kept text, as the bytes of the file that hold it. The end is one past
the span's last byte, so a carriage return after that byte is outside the span. -/
def Source.fileSpan (source : Source) (start stop : Nat) : Nat × Nat :=
  (source.fileOffset start, if start < stop then source.fileOffset (stop - 1) + 1 else source.fileOffset start)

/-- A machine's record, exactly as received. Nothing is removed and nothing is refused: the
digest is of every byte, so two records with one digest are one record. -/
structure Artifact where
  private mk ::
  bytes : ByteArray
  digest : Digest

/-- The one edge a record enters by, from a file or a stream. Every byte costs one unit, and
the record one more. -/
def Artifact.receive (bytes : ByteArray) : IO (Work Artifact) :=
  pure do return ⟨bytes, ← Digest.compute bytes⟩

/-- The SHA-256 that the build recorded for one installed file. The pin record is the build's:
the startup compiles it in and is the only caller of `Pin.ofRecord`, so no other trusted module
can state what a file's bytes should be. -/
structure Pin where
  private mk ::
  private sha256 : String

/-- One line of the pin record: 64 lowercase hexadecimal digits. -/
def Pin.ofRecord (record : String) : Except String Pin :=
  let hex := record.trimAscii.toString
  if hex.length == 64 && hex.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) then .ok ⟨hex⟩
  else .error "a pin is 64 lowercase hexadecimal digits"

/-- These are the bytes the build pinned. Only a record has this question: a source's digest is
of its text, which several files can save. -/
def Artifact.matches (artifact : Artifact) (pin : Pin) : Bool := artifact.digest.hex == pin.sha256

/-- A half-open byte span of one source, in its kept text. `Source.fileSpan` names it in the file. -/
structure Slice where
  source : Source
  start : Nat
  stop : Nat
  ordered : start ≤ stop
  inBounds : stop ≤ source.bytes.size

def Source.slice (source : Source) (start stop : Nat) : Work Slice := do
  Work.spend
  if h : start ≤ stop then
    if k : stop ≤ source.bytes.size then return ⟨source, start, stop, h, k⟩
  refuse "slice outside the source"

def Slice.bytes (s : Slice) : Work ByteArray := do
  Work.spend (1 + (s.stop - s.start))
  return s.source.bytes.extract s.start s.stop

/-- Read at most one byte past the allowance, using bounded chunks even for large fuel, and
hand the file's bytes to the edge for their kind. -/
private def loadThrough {α : Type} (receive : ByteArray → IO (Work α)) (path : System.FilePath)
    (fuel : Nat) : IO (Result (α × Nat)) := do
  if fuel == 0 then return .unavailable .exhausted
  try
    let stream ← IO.FS.Handle.mk path .read
    let mut bytes := ByteArray.empty
    repeat
      let block ← stream.read (min 65536 (fuel - bytes.size)).toUSize
      if block.isEmpty then break
      bytes := bytes ++ block
      if bytes.size ≥ fuel then return .unavailable .exhausted
    Source.drive fuel (← receive bytes)
  catch e => return .unavailable (.source e.toString)

/-- An author's text from a file, through `Source.receive`. -/
def Source.load (path : System.FilePath) (fuel : Nat) : IO (Result (Source × Nat)) :=
  loadThrough Source.receive path fuel

/-- A record from a file, through `Artifact.receive`: the digest is of the file's bytes. -/
def Artifact.load (path : System.FilePath) (fuel : Nat) : IO (Result (Artifact × Nat)) :=
  loadThrough Artifact.receive path fuel

end ArtaEngine.Core

module

public section
/-! # Module digests

Self-contained FIPS 180-4 SHA-256 digests for `ArtaEngine.Modules`. Unlike `Core.Digest` (which runs
inside the fuel-metered `Core.Work` monad), this module has no `Core` import or step budget and also
provides `Digest.parse` to validate externally supplied 64-character lowercase hex digests behind a
`private mk ::` constructor. -/
namespace ArtaEngine.Modules

/-- A validated 64-character lowercase hexadecimal SHA-256 digest. -/
structure Digest where
  private mk ::
  hex : String
  deriving BEq, Repr

/-- Validate an externally supplied 64-character lowercase hex SHA-256 digest. -/
def Digest.parse (hex : String) : Except String Digest := do
  unless hex.length == 64 && hex.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
    throw "expected a lowercase SHA-256 digest"
  return ⟨hex⟩

private def roundConstants : Vector UInt32 64 := #v[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

private def ror (x n : UInt32) := (x >>> n) ||| (x <<< (32 - n))

private structure State where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32

private def State.compress (initial : State) (byte : Fin 64 → UInt8) : State := Id.run do
  let mut words : Vector UInt32 64 := .replicate 64 0
  let mut s := initial
  for hi : i in [:64] do
    have hr : i < 64 := hi.upper
    let word := if first : i < 16 then Id.run do
      let mut w : UInt32 := 0
      for hj : j in [:4] do
        have h : j < 4 := hj.upper
        w := (w <<< 8) ||| (byte ⟨4*i+j, by omega⟩).toUInt32
      return w
    else Id.run do
      let x := words[i - 15]
      let y := words[i - 2]
      return words[i - 16] + (ror x 7 ^^^ ror x 18 ^^^ (x >>> 3)) +
        words[i - 7] + (ror y 17 ^^^ ror y 19 ^^^ (y >>> 10))
    words := words.set i word
    let t := s.h + (ror s.e 6 ^^^ ror s.e 11 ^^^ ror s.e 25) +
      ((s.e &&& s.f) ^^^ (~~~s.e &&& s.g)) + roundConstants[i] + word
    let u := (ror s.a 2 ^^^ ror s.a 13 ^^^ ror s.a 22) +
      ((s.a &&& s.b) ^^^ (s.a &&& s.c) ^^^ (s.b &&& s.c))
    s := ⟨t + u, s.a, s.b, s.c, s.d + t, s.e, s.f, s.g⟩
  return ⟨initial.a + s.a, initial.b + s.b, initial.c + s.c, initial.d + s.d,
          initial.e + s.e, initial.f + s.f, initial.g + s.g, initial.h + s.h⟩

/-- Compute the SHA-256 digest of `bytes` and format it as 64 lowercase hex characters. -/
def Digest.ofBytes (bytes : ByteArray) : Digest := Id.run do
  -- Append 0x80, zero padding, and the 64-bit big-endian bit length to fill 64-byte blocks.
  let blocks := (bytes.size + 72) / 64
  let paddedByte (i : Nat) : UInt8 :=
    if h : i < bytes.size then bytes[i]
    else if i == bytes.size then 0x80
    else if i < blocks * 64 - 8 then 0
    else ((bytes.size * 8) >>> (8 * (blocks * 64 - 1 - i))).toUInt8
  let mut s : State := ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
                        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩
  for block in [:blocks] do s := s.compress fun i => paddedByte (block * 64 + i)
  let mut hex := ""
  for word in #[s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h] do
    for i in [:8] do
      let digit := ((word >>> (4 * (7-i)).toUInt32) &&& 15).toNat
      hex := hex.push (Char.ofNat (if digit < 10 then 48 + digit else 87 + digit))
  return ⟨hex⟩

end ArtaEngine.Modules

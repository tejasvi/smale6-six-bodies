import Lean

/-!
# Big Nat literals without the quadratic numeral decoder (`NatLit.lean`)

`natfile% "path"` reads little-endian bytes and `nathex% "digits"` reads a hexadecimal string. Both build the
number by divide and conquer and elaborate to a raw literal (`mkRawNatLit`), so the kernel sees a plain Nat
literal. The elaborator is outside the trusted base: the kernel checks every statement that uses the literal.
-/

open Lean Elab Term

namespace NatLit

/-- little-endian bytes `[lo, hi)` of `b` as a Nat. -/
partial def ofBytesLE (b : ByteArray) (lo hi : Nat) : Nat :=
  if hi ≤ lo then 0
  else if hi - lo ≤ 32 then Id.run do
    let mut acc : Nat := 0
    let mut i := hi
    while lo < i do
      i := i - 1
      acc := acc * 256 + (b.get! i).toNat
    return acc
  else
    let mid := lo + (hi - lo) / 2
    ofBytesLE b lo mid + (ofBytesLE b mid hi <<< (8 * (mid - lo)))

def hexVal (c : UInt8) : Nat :=
  if c ≤ 57 then (c - 48).toNat else if c ≤ 70 then (c - 55).toNat else (c - 87).toNat

/-- big-endian hex digits `[lo, hi)` of `s` as a Nat. -/
partial def ofHex (s : ByteArray) (lo hi : Nat) : Nat :=
  if hi ≤ lo then 0
  else if hi - lo ≤ 64 then Id.run do
    let mut acc : Nat := 0
    for i in [lo:hi] do
      acc := acc * 16 + hexVal (s.get! i)
    return acc
  else
    let mid := lo + (hi - lo) / 2
    (ofHex s lo mid <<< (4 * (hi - mid))) + ofHex s mid hi

elab "natfile% " p:str : term => do
  let bytes ← IO.FS.readBinFile p.getString
  return mkRawNatLit (ofBytesLE bytes 0 bytes.size)

elab "nathex% " s:str : term => do
  let b := s.getString.toUTF8
  return mkRawNatLit (ofHex b 0 b.size)

end NatLit

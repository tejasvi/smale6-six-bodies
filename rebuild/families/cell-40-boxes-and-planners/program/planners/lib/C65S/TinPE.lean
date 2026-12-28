import K40SZ.TinP1

set_option autoImplicit false

/-!
# `C65S.TinPE` (chart65pp2, 2026-12-24): the box test of the leaf at the centre `u = 0` of the charts 3 and 0 WITH the knowledge of the curve C2 (integers only)

`K40SZ.tnB` asks for `ξ ^ 2 <= 9 / 10`, or `b2 = true`, or `s <= 1 / 3`. **`tnBE ce`**: with the knowledge `K40W.NoC2E ce`, `1 <= ce <= 11`, none of the three is needed: only `η <= 1 / 4` and `ξ <= 1`; without that knowledge as `K40SZ.tnB`. Proof: `C65S.TinVE`.
-/

namespace C65S.KE

open K40W K40W.Flt

/-- the conditions on the mass box; answer: `eta >= i / 2 ^ k` -/
def tnBE (ce : ℕ) (b2 : Bool) (B : MBox) : Option (ℕ × ℕ) :=
  bif (Nat.ble 1 ce && Nat.ble ce 11) && (Nat.ble (Nat.mul 4 (Nat.succ B.i2)) (Nat.shiftLeft 1 B.k2) && Nat.ble (Nat.succ B.i1) (Nat.shiftLeft 1 B.k1)) then some (B.k2, B.i2) else K40SZ.tnB b2 B

end C65S.KE

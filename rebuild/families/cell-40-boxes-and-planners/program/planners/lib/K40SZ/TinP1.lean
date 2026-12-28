import K40W.MassV1
import K40W.ANodeV1

set_option autoImplicit false

/-!
# `K40SZ.TinP1` (stripLow1, 2026-12-24): the leaf at the centre `u = 0` of the charts 3 and 0 (letter `X3` tiny): the program (integers only)

`sqU`: `|u| ^ 2 4 ^ k` on a square; `tnT`: `|u| <= i / (4 2 ^ k)` and `|u| <= i / (4 2 ^ k) |v|`; `tnB`: the conditions on the mass box and `eta >= i / 2 ^ k`; **`tnL`**: the leaf (number 16519). Proof: `K40SZ.TinV2`.
-/

namespace K40SZ

open PT PT.L35 K40W K40W.Flt

/-- `|u| ^ 2 4 ^ k` on the square is at most this -/
def sqU (n : Nk) : ℕ := Nat.add (Nat.mul (Nat.succ (adf (Nat.succ (Nat.mul 2 n.X)) (Nat.shiftLeft 1 n.k))) (Nat.succ (adf (Nat.succ (Nat.mul 2 n.X)) (Nat.shiftLeft 1 n.k))))
  (Nat.mul (Nat.succ (adf (Nat.succ (Nat.mul 2 n.Y)) (Nat.shiftLeft 1 n.k))) (Nat.succ (adf (Nat.succ (Nat.mul 2 n.Y)) (Nat.shiftLeft 1 n.k))))

/-- `|u| <= i / (4 2 ^ k)` and `|u| <= i / (4 2 ^ k) |v|` on the square -/
def tnT (k i l1 l2 : ℕ) (n : Nk) : Bool :=
  Nat.ble (Nat.shiftLeft (sqU n) (Nat.add (Nat.mul 2 k) 4)) (Nat.shiftLeft (Nat.mul i i) (Nat.mul 2 n.k)) &&
    Nat.ble (Nat.mul 20 (Nat.shiftLeft (Nat.shiftLeft (sqU n) (Nat.add (Nat.mul 2 k) 4)) 20))
      (Nat.mul 11 (Nat.mul (Nat.shiftLeft (Nat.mul i i) (Nat.mul 2 n.k)) (Nat.add (Nat.mul (adf l1 8192) (adf l1 8192)) (Nat.mul (adf l2 8192) (adf l2 8192)))))

/-- the conditions on the mass box; answer: `eta >= i / 2 ^ k` -/
def tnB (b2 : Bool) (B : MBox) : Option (ℕ × ℕ) :=
  bif (Nat.ble (Nat.mul 4 (Nat.succ B.i2)) (Nat.shiftLeft 1 B.k2) && Nat.ble (Nat.succ B.i1) (Nat.shiftLeft 1 B.k1)) &&
    (b2 || (Nat.ble (Nat.mul 10 (Nat.mul (Nat.succ B.i1) (Nat.succ B.i1))) (Nat.mul 9 (Nat.shiftLeft 1 (Nat.mul 2 B.k1))) || Nat.ble (Nat.mul 3 (Nat.succ B.i3)) (Nat.shiftLeft 1 B.k3))) then some (B.k2, B.i2) else none

/-- **the leaf** -/
def tnL (g3 : Option (ℕ × ℕ)) (c : Fin 6) (l1 l2 : ℕ) (n : Nk) : Bool := match g3 with
  | none => false
  | some p => (Nat.beq c.val 0 || Nat.beq c.val 3) && tnT p.1 p.2 l1 l2 n

end K40SZ

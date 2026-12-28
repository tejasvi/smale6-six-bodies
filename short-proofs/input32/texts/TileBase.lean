import TileLetters
import PTMSemSym_v1
import PTMOps_v1
noncomputable section

set_option autoImplicit false

/-! # TileBase: the letters of a tile read out of the list `l` of its unknowns and the list `w` of its pins

`tlP`: position tiles, the pins are T, v and the small numbers themselves. `tlR`: response tiles, the pins are T, v and the
`b` with `value = base + c^3 b`. `xn`: the nine unknowns after the 15 letters. -/

namespace P32T
open P32L Complex

/-- the letters of a position tile -/
noncomputable def tlP (l w : List ℂ) : TL ℂ where
  S := l.getD 0 0
  c := l.getD 1 0
  t := l.getD 2 0
  u := l.getD 3 0
  x12 := l.getD 4 0
  x13 := l.getD 5 0
  x02 := l.getD 6 0
  x03 := l.getD 7 0
  y2 := l.getD 8 0
  y3 := l.getD 9 0
  J := l.getD 10 0
  y0h := l.getD 11 0
  y1h := l.getD 12 0
  rr := l.getD 13 0
  mh := l.getD 14 0
  T := w.getD 0 0
  v := w.getD 1 0
  L := w.getD 2 0
  R := w.getD 3 0
  mu := w.getD 4 0
  y0 := w.getD 5 0
  y1 := w.getD 6 0
  eJ := w.getD 7 0
  N1 := w.getD 8 0
  Mp := w.getD 9 0
  Y1S := w.getD 10 0
  s2c := w.getD 11 0
  s3c := w.getD 12 0
  t2c := w.getD 13 0
  t3c := w.getD 14 0

/-- the letters of a response tile -/
noncomputable def tlR (l w : List ℂ) : TL ℂ where
  S := l.getD 0 0
  c := l.getD 1 0
  t := l.getD 2 0
  u := l.getD 3 0
  x12 := l.getD 4 0
  x13 := l.getD 5 0
  x02 := l.getD 6 0
  x03 := l.getD 7 0
  y2 := l.getD 8 0
  y3 := l.getD 9 0
  J := l.getD 10 0
  y0h := l.getD 11 0
  y1h := l.getD 12 0
  rr := l.getD 13 0
  mh := l.getD 14 0
  T := w.getD 0 0
  v := w.getD 1 0
  L := 1 + (l.getD 1 0)^3 * w.getD 2 0
  R := 1 + (l.getD 1 0)^3 * w.getD 3 0
  mu := 1 + (l.getD 1 0)^3 * w.getD 4 0
  y0 := 1 + (l.getD 1 0)^3 * w.getD 5 0
  y1 := 1 + (l.getD 1 0)^3 * w.getD 6 0
  eJ := 1 + (l.getD 1 0)^3 * w.getD 7 0
  N1 := 1 + (l.getD 1 0)^3 * w.getD 8 0
  Mp := 2 + (l.getD 1 0)^3 * w.getD 9 0
  Y1S := 1 + (l.getD 1 0)^3 * w.getD 10 0
  s2c := w.getD 13 0
  s3c := w.getD 14 0
  t2c := w.getD 15 0
  t3c := w.getD 16 0

/-- the light masses `l2, l3` of a response tile -/
noncomputable def lt2 (l w : List ℂ) : ℂ := (l.getD 1 0)^3 * w.getD 11 0
noncomputable def lt3 (l w : List ℂ) : ℂ := (l.getD 1 0)^3 * w.getD 12 0

/-- the split unknowns of a response tile -/
noncomputable def xn (l : List ℂ) : Xn ℂ := ⟨l.getD 15 0, l.getD 16 0, l.getD 17 0, l.getD 18 0, l.getD 19 0, l.getD 20 0, l.getD 21 0, l.getD 22 0, l.getD 23 0⟩

theorem fP0 (l w : List ℂ) : l.getD 0 0 = (tlP l w).S := rfl
theorem fP1 (l w : List ℂ) : l.getD 1 0 = (tlP l w).c := rfl
theorem fP2 (l w : List ℂ) : l.getD 2 0 = (tlP l w).t := rfl
theorem fP3 (l w : List ℂ) : l.getD 3 0 = (tlP l w).u := rfl
theorem fP4 (l w : List ℂ) : l.getD 4 0 = (tlP l w).x12 := rfl
theorem fP5 (l w : List ℂ) : l.getD 5 0 = (tlP l w).x13 := rfl
theorem fP6 (l w : List ℂ) : l.getD 6 0 = (tlP l w).x02 := rfl
theorem fP7 (l w : List ℂ) : l.getD 7 0 = (tlP l w).x03 := rfl
theorem fP8 (l w : List ℂ) : l.getD 8 0 = (tlP l w).y2 := rfl
theorem fP9 (l w : List ℂ) : l.getD 9 0 = (tlP l w).y3 := rfl
theorem fP10 (l w : List ℂ) : l.getD 10 0 = (tlP l w).J := rfl
theorem fP11 (l w : List ℂ) : l.getD 11 0 = (tlP l w).y0h := rfl
theorem fP12 (l w : List ℂ) : l.getD 12 0 = (tlP l w).y1h := rfl
theorem fP13 (l w : List ℂ) : l.getD 13 0 = (tlP l w).rr := rfl
theorem fP14 (l w : List ℂ) : l.getD 14 0 = (tlP l w).mh := rfl
theorem pP0 (l w : List ℂ) : w.getD 0 0 = (tlP l w).T := rfl
theorem pP1 (l w : List ℂ) : w.getD 1 0 = (tlP l w).v := rfl
theorem pP2 (l w : List ℂ) : w.getD 2 0 = (tlP l w).L := rfl
theorem pP3 (l w : List ℂ) : w.getD 3 0 = (tlP l w).R := rfl
theorem pP4 (l w : List ℂ) : w.getD 4 0 = (tlP l w).mu := rfl
theorem pP5 (l w : List ℂ) : w.getD 5 0 = (tlP l w).y0 := rfl
theorem pP6 (l w : List ℂ) : w.getD 6 0 = (tlP l w).y1 := rfl
theorem pP7 (l w : List ℂ) : w.getD 7 0 = (tlP l w).eJ := rfl
theorem pP8 (l w : List ℂ) : w.getD 8 0 = (tlP l w).N1 := rfl
theorem pP9 (l w : List ℂ) : w.getD 9 0 = (tlP l w).Mp := rfl
theorem pP10 (l w : List ℂ) : w.getD 10 0 = (tlP l w).Y1S := rfl
theorem pP11 (l w : List ℂ) : w.getD 11 0 = (tlP l w).s2c := rfl
theorem pP12 (l w : List ℂ) : w.getD 12 0 = (tlP l w).s3c := rfl
theorem pP13 (l w : List ℂ) : w.getD 13 0 = (tlP l w).t2c := rfl
theorem pP14 (l w : List ℂ) : w.getD 14 0 = (tlP l w).t3c := rfl
theorem fR0 (l w : List ℂ) : l.getD 0 0 = (tlR l w).S := rfl
theorem fR1 (l w : List ℂ) : l.getD 1 0 = (tlR l w).c := rfl
theorem fR2 (l w : List ℂ) : l.getD 2 0 = (tlR l w).t := rfl
theorem fR3 (l w : List ℂ) : l.getD 3 0 = (tlR l w).u := rfl
theorem fR4 (l w : List ℂ) : l.getD 4 0 = (tlR l w).x12 := rfl
theorem fR5 (l w : List ℂ) : l.getD 5 0 = (tlR l w).x13 := rfl
theorem fR6 (l w : List ℂ) : l.getD 6 0 = (tlR l w).x02 := rfl
theorem fR7 (l w : List ℂ) : l.getD 7 0 = (tlR l w).x03 := rfl
theorem fR8 (l w : List ℂ) : l.getD 8 0 = (tlR l w).y2 := rfl
theorem fR9 (l w : List ℂ) : l.getD 9 0 = (tlR l w).y3 := rfl
theorem fR10 (l w : List ℂ) : l.getD 10 0 = (tlR l w).J := rfl
theorem fR11 (l w : List ℂ) : l.getD 11 0 = (tlR l w).y0h := rfl
theorem fR12 (l w : List ℂ) : l.getD 12 0 = (tlR l w).y1h := rfl
theorem fR13 (l w : List ℂ) : l.getD 13 0 = (tlR l w).rr := rfl
theorem fR14 (l w : List ℂ) : l.getD 14 0 = (tlR l w).mh := rfl
theorem pR0 (l w : List ℂ) : w.getD 0 0 = (tlR l w).T := rfl
theorem pR1 (l w : List ℂ) : w.getD 1 0 = (tlR l w).v := rfl
theorem pR13 (l w : List ℂ) : w.getD 13 0 = (tlR l w).s2c := rfl
theorem pR14 (l w : List ℂ) : w.getD 14 0 = (tlR l w).s3c := rfl
theorem pR15 (l w : List ℂ) : w.getD 15 0 = (tlR l w).t2c := rfl
theorem pR16 (l w : List ℂ) : w.getD 16 0 = (tlR l w).t3c := rfl
theorem fx15 (l : List ℂ) : l.getD 15 0 = (xn l).U1 := rfl
theorem fx16 (l : List ℂ) : l.getD 16 0 = (xn l).U2 := rfl
theorem fx17 (l : List ℂ) : l.getD 17 0 = (xn l).L1 := rfl
theorem fx18 (l : List ℂ) : l.getD 18 0 = (xn l).L2 := rfl
theorem fx19 (l : List ℂ) : l.getD 19 0 = (xn l).W := rfl
theorem fx20 (l : List ℂ) : l.getD 20 0 = (xn l).G := rfl
theorem fx21 (l : List ℂ) : l.getD 21 0 = (xn l).Q := rfl
theorem fx22 (l : List ℂ) : l.getD 22 0 = (xn l).oA := rfl
theorem fx23 (l : List ℂ) : l.getD 23 0 = (xn l).oB := rfl

section
variable {K : Type*} [Field K]
theorem un_W (p : Pt K) (x : Xn K) : (un p x).W = x.W := rfl
theorem un_G (p : Pt K) (x : Xn K) : (un p x).G = x.G := rfl
theorem un_Q (p : Pt K) (x : Xn K) : (un p x).Q = x.Q := rfl
end

/-! constants of the programs -/

section
variable {SC : ℕ} {one : ℤ}

theorem c_k (h : (one : ℂ) = 2 ^ SC) (k : ℤ) : (((PT.imul k one : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * I) / 2 ^ SC = (k : ℂ) := by
  have h2 : (2 : ℂ) ^ SC ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [PTM.imul_eq, Int.cast_mul, h, Int.cast_zero, zero_mul, add_zero, mul_div_assoc, div_self h2, mul_one]

theorem c_one (h : (one : ℂ) = 2 ^ SC) : ((one : ℂ) + ((0 : ℤ) : ℂ) * I) / 2 ^ SC = 1 := by
  have h2 : (2 : ℂ) ^ SC ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [h, Int.cast_zero, zero_mul, add_zero, div_self h2]

theorem c_I (h : (one : ℂ) = 2 ^ SC) : (((0 : ℤ) : ℂ) + (one : ℂ) * I) / 2 ^ SC = I := by
  have h2 : (2 : ℂ) ^ SC ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [h, Int.cast_zero, zero_add, mul_comm, mul_div_assoc, div_self h2, mul_one]

theorem c_mone (h : (one : ℂ) = 2 ^ SC) : (((PT.ineg one : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * I) / 2 ^ SC = -1 := by
  have h2 : (2 : ℂ) ^ SC ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [PTM.ineg_eq, Int.cast_neg, h, Int.cast_zero, zero_mul, add_zero, neg_div, div_self h2]

theorem c_z : (((0 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * I) / 2 ^ SC = 0 := by
  rw [Int.cast_zero, zero_mul, add_zero, zero_div]

end

end P32T

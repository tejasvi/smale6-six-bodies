import TileBase
import NearHom
noncomputable section

set_option autoImplicit false

/-! # TileBaseN: the letters of a tile in the parameters `(x, r)`: `v = x^2`, `S = r x`, `T` is unknown 0

`tlN`: the letters. `xnN`: the split unknowns 15 to 21. `ndN`, `n2N`: first and second order data of `NearDefs` (unknown 22 is `wo`, 23 to 27 the second order, 28 is `q8`). -/

namespace P32T
open P32L Complex

noncomputable def tlN (l w : List ℂ) : TL ℂ :=
  { tlR l w with T := l.getD 0 0, S := w.getD 1 0 * w.getD 0 0, v := w.getD 0 0 * w.getD 0 0 }
noncomputable def xnN (l : List ℂ) : Xn ℂ := ⟨l.getD 15 0, l.getD 16 0, l.getD 17 0, l.getD 18 0, l.getD 19 0, l.getD 20 0, l.getD 21 0, 0, 0⟩
noncomputable def ndN (l w : List ℂ) : P32N.Nd ℂ where
  toPt := (tlN l w).toPt
  y0 := (tlN l w).y0
  y1 := (tlN l w).y1
  y2 := (tlN l w).y2
  y3 := (tlN l w).y3
  M := (tlN l w).Mp
  g0 := F0 (tlN l w)
  g1 := F1 (tlN l w)
  g2 := F2 (tlN l w)
  g3 := F3 (tlN l w)
  Uh := (xnN l).U1 + l.getD 22 0 * (tlN l w).S * (xnN l).U2
  Lh := (xnN l).L1 + l.getD 22 0 * (tlN l w).S * (xnN l).L2
  W := (xnN l).W
  G := (xnN l).G
  Q := (xnN l).Q
  wo := l.getD 22 0
noncomputable def n2N (l : List ℂ) : P32N.N2 ℂ := ⟨l.getD 23 0, l.getD 24 0, l.getD 25 0, l.getD 26 0, l.getD 27 0⟩

section
variable (l w : List ℂ)
theorem fN0 : l.getD 0 0 = (tlN l w).T := rfl
theorem fN1 : l.getD 1 0 = (tlN l w).c := rfl
theorem fN2 : l.getD 2 0 = (tlN l w).t := rfl
theorem fN3 : l.getD 3 0 = (tlN l w).u := rfl
theorem fN4 : l.getD 4 0 = (tlN l w).x12 := rfl
theorem fN5 : l.getD 5 0 = (tlN l w).x13 := rfl
theorem fN6 : l.getD 6 0 = (tlN l w).x02 := rfl
theorem fN7 : l.getD 7 0 = (tlN l w).x03 := rfl
theorem fN8 : l.getD 8 0 = (tlN l w).y2 := rfl
theorem fN9 : l.getD 9 0 = (tlN l w).y3 := rfl
theorem fN10 : l.getD 10 0 = (tlN l w).J := rfl
theorem fN11 : l.getD 11 0 = (tlN l w).y0h := rfl
theorem fN12 : l.getD 12 0 = (tlN l w).y1h := rfl
theorem fN13 : l.getD 13 0 = (tlN l w).rr := rfl
theorem fN14 : l.getD 14 0 = (tlN l w).mh := rfl
theorem pN13 : w.getD 13 0 = (tlN l w).s2c := rfl
theorem pN14 : w.getD 14 0 = (tlN l w).s3c := rfl
theorem pN15 : w.getD 15 0 = (tlN l w).t2c := rfl
theorem pN16 : w.getD 16 0 = (tlN l w).t3c := rfl
theorem tlN_S : (tlN l w).S = w.getD 1 0 * w.getD 0 0 := rfl
theorem tlN_v : (tlN l w).v = w.getD 0 0 * w.getD 0 0 := rfl
theorem fy15 : l.getD 15 0 = (xnN l).U1 := rfl
theorem fy16 : l.getD 16 0 = (xnN l).U2 := rfl
theorem fy17 : l.getD 17 0 = (xnN l).L1 := rfl
theorem fy18 : l.getD 18 0 = (xnN l).L2 := rfl
theorem fy19 : l.getD 19 0 = (xnN l).W := rfl
theorem fy20 : l.getD 20 0 = (xnN l).G := rfl
theorem fy21 : l.getD 21 0 = (xnN l).Q := rfl
theorem ndN_pt : (ndN l w).toPt = (tlN l w).toPt := rfl
theorem ndN_y0 : (ndN l w).y0 = (tlN l w).y0 := rfl
theorem ndN_y1 : (ndN l w).y1 = (tlN l w).y1 := rfl
theorem ndN_y2 : (ndN l w).y2 = (tlN l w).y2 := rfl
theorem ndN_y3 : (ndN l w).y3 = (tlN l w).y3 := rfl
theorem ndN_M : (ndN l w).M = (tlN l w).Mp := rfl
theorem ndN_g0 : (ndN l w).g0 = F0 (tlN l w) := rfl
theorem ndN_g1 : (ndN l w).g1 = F1 (tlN l w) := rfl
theorem ndN_g2 : (ndN l w).g2 = F2 (tlN l w) := rfl
theorem ndN_g3 : (ndN l w).g3 = F3 (tlN l w) := rfl
theorem ndN_Uh : (ndN l w).Uh = (xnN l).U1 + l.getD 22 0 * (tlN l w).S * (xnN l).U2 := rfl
theorem ndN_Lh : (ndN l w).Lh = (xnN l).L1 + l.getD 22 0 * (tlN l w).S * (xnN l).L2 := rfl
theorem ndN_W : (ndN l w).W = (xnN l).W := rfl
theorem ndN_G : (ndN l w).G = (xnN l).G := rfl
theorem ndN_Q : (ndN l w).Q = (xnN l).Q := rfl
theorem ndN_wo : (ndN l w).wo = l.getD 22 0 := rfl
theorem n2N_U : (n2N l).Ut = l.getD 23 0 := rfl
theorem n2N_L : (n2N l).Lt = l.getD 24 0 := rfl
theorem n2N_W : (n2N l).Wt = l.getD 25 0 := rfl
theorem n2N_G : (n2N l).Gt = l.getD 26 0 := rfl
theorem n2N_Q : (n2N l).Qt = l.getD 27 0 := rfl
end

end P32T

import StripUniq
import TileLetters

set_option autoImplicit false

/-! # StripUniqQ (INPUT 32, the strip): S6, the 15 equations of a position tile have one solution in the window

For the same `T v L R mu y0 y1 eJ N1 Mp Y1S` and signs: `S c` are linear, then `pos_unique`, then `y2 y3` by the squares,
`J` and `y0h` are linear, and `(y1h, rr, mh)` solve a linear system with nonzero determinant (`hat_unique`). -/

namespace P32S

open P32T P32L

/-- the three hats: the difference of two solutions is 0 -/
theorem hat_unique {y0 y1 mu Y a1 ar am b1 br bm e f g : ℝ} (y0p : 0 < y0) (y1p : 0 < y1) (mup : 0 < mu) (Yp : 0 < Y)
    (h12 : a1*(1+y1) + (ar - e)*y1^2 = 0) (k12 : b1*(1+y1) + (br - e)*y1^2 = 0)
    (h13 : ar*mu*y0 + am*y0 + f = a1 + g) (k13 : br*mu*y0 + bm*y0 + f = b1 + g)
    {f' g' : ℝ} (h14 : ar*y0 + f' = am*Y + a1 + g') (k14 : br*y0 + f' = bm*Y + b1 + g') :
    a1 = b1 ∧ ar = br ∧ am = bm := by
  have d12 : (a1-b1)*(1+y1) = -((ar-br)*y1^2) := by linear_combination h12 - k12
  have d13 : (ar-br)*(mu*y0) + (am-bm)*y0 = a1 - b1 := by linear_combination h13 - k13
  have d14 : (ar-br)*y0 = (am-bm)*Y + (a1-b1) := by linear_combination h14 - k14
  have hD : 0 < (mu*y0*Y + y0^2)*(1+y1) + y1^2*(Y+y0) := by positivity
  have h0 : ((mu*y0*Y + y0^2)*(1+y1) + y1^2*(Y+y0))*(ar-br) = 0 := by
    linear_combination (Y*(1+y1))*d13 + (y0*(1+y1))*d14 + (Y+y0)*d12
  have hr : ar - br = 0 := (mul_eq_zero.mp h0).resolve_left hD.ne'
  rw [hr] at d12 d13
  have h1 : a1 - b1 = 0 := by
    have : (a1-b1)*(1+y1) = 0 := by rw [d12]; ring
    exact (mul_eq_zero.mp this).resolve_right (by linarith)
  have hm : am - bm = 0 := by
    have : (am-bm)*y0 = 0 := by rw [h1] at d13; linarith
    exact (mul_eq_zero.mp this).resolve_right y0p.ne'
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **S6**: two solutions of the 15 equations with the same data are equal. -/
theorem posF_unique {q q' : TL ℝ} (h : ∀ i < 15, posF q i = 0) (h' : ∀ i < 15, posF q' i = 0)
    (eT : q.T = q'.T) (ev : q.v = q'.v) (eL : q.L = q'.L) (eR : q.R = q'.R) (emu : q.mu = q'.mu) (ey0 : q.y0 = q'.y0)
    (ey1 : q.y1 = q'.y1) (eeJ : q.eJ = q'.eJ) (eN1 : q.N1 = q'.N1) (eMp : q.Mp = q'.Mp) (eY : q.Y1S = q'.Y1S)
    (es2 : q.s2c = q'.s2c) (es3 : q.s3c = q'.s3c) (et2 : q.t2c = q'.t2c) (et3 : q.t3c = q'.t3c)
    (hv0 : 0 ≤ q.v) (hv1 : q.v ≤ 9/100) (hL : 99/100 ≤ q.L) (hR0 : 99/100 ≤ q.R) (hR1 : q.R ≤ 101/100)
    (y0p : 0 < q.y0) (y1p : 0 < q.y1) (mup : 0 < q.mu) (Yp : 0 < q.Y1S) (eJp : 0 < q.eJ)
    (ht0 : 59/100 ≤ q.t) (ht1 : q.t ≤ 71/100) (ht0' : 59/100 ≤ q'.t) (ht1' : q'.t ≤ 71/100)
    (hu0 : -3/100 ≤ q.u) (hu1 : q.u ≤ 1/10) (hu0' : -3/100 ≤ q'.u) (hu1' : q'.u ≤ 1/10)
    (p12 : 0 < q.x12) (p13 : 0 < q.x13) (p02 : 0 < q.x02) (p03 : 0 < q.x03) (p2 : 0 < q.y2) (p3 : 0 < q.y3)
    (p12' : 0 < q'.x12) (p13' : 0 < q'.x13) (p02' : 0 < q'.x02) (p03' : 0 < q'.x03) (p2' : 0 < q'.y2)
    (p3' : 0 < q'.y3) : q = q' := by
  rcases q with ⟨⟨S, c, v, L, R, t, u, x12, x13, x02, x03, J⟩, T, y2, y3, y0h, y1h, rr, mh, mu, y0, y1, eJ, N1, Mp, Y,
    s2, s3, t2, t3⟩
  rcases q' with ⟨⟨S', c', v', L', R', t', u', x12', x13', x02', x03', J'⟩, T', y2', y3', y0h', y1h', rr', mh', mu', y0',
    y1', eJ', N1', Mp', Y', s2', s3', t2', t3'⟩
  dsimp only at eT ev eL eR emu ey0 ey1 eeJ eN1 eMp eY es2 es3 et2 et3
  subst eT ev eL eR emu ey0 ey1 eeJ eN1 eMp eY es2 es3 et2 et3
  dsimp only at hv0 hv1 hL hR0 hR1 y0p y1p mup Yp eJp
  dsimp only at ht0 ht1 ht0' ht1' hu0 hu1 hu0' hu1'
  dsimp only at p12 p13 p02 p03 p2 p3
  dsimp only at p12' p13' p02' p03' p2' p3'
  have f0 : (1+T^2)*S - 2*T = 0 := h 0 (by norm_num)
  have g0 : (1+T^2)*S' - 2*T = 0 := h' 0 (by norm_num)
  have f1 : (1+T^2)*c - (1-T^2) = 0 := h 1 (by norm_num)
  have g1 : (1+T^2)*c' - (1-T^2) = 0 := h' 1 (by norm_num)
  have hT : (1+T^2) ≠ 0 := by positivity
  have eS : S = S' := mul_left_cancel₀ hT (by linear_combination f0 - g0)
  have ec : c = c' := mul_left_cancel₀ hT (by linear_combination f1 - g1)
  subst eS ec
  have sc : S^2 + c^2 = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hT)
    linear_combination ((1+T^2)*S + 2*T)*f0 + ((1+T^2)*c + (1-T^2))*f1
  have hP : Pos S c v L R t u x12 x13 x02 x03 :=
    ⟨sub_eq_zero.mp (h 2 (by norm_num)), sub_eq_zero.mp (h 3 (by norm_num)), sub_eq_zero.mp (h 4 (by norm_num)),
      sub_eq_zero.mp (h 5 (by norm_num)), sub_eq_zero.mp (h 6 (by norm_num)), sub_eq_zero.mp (h 7 (by norm_num))⟩
  have hP' : Pos S c v L R t' u' x12' x13' x02' x03' :=
    ⟨sub_eq_zero.mp (h' 2 (by norm_num)), sub_eq_zero.mp (h' 3 (by norm_num)), sub_eq_zero.mp (h' 4 (by norm_num)),
      sub_eq_zero.mp (h' 5 (by norm_num)), sub_eq_zero.mp (h' 6 (by norm_num)), sub_eq_zero.mp (h' 7 (by norm_num))⟩
  obtain ⟨et, eu, e12, e13, e02, e03⟩ := pos_unique hP hP' sc hv0 hv1 hL hR0 hR1 ht0 ht1 ht0' ht1' hu0 hu1 hu0' hu1' p12 p13
    p02 p03 p12' p13' p02' p03'
  subst et eu e12 e13 e02 e03
  have f8 : y2^2*(N1 + Mp*(t - u*(1+S))) - 1 = 0 := h 8 (by norm_num)
  have g8 : y2'^2*(N1 + Mp*(t - u*(1+S))) - 1 = 0 := h' 8 (by norm_num)
  have f9 : y3^2*(N1 + Mp*(t + v*(1+S))) - 1 = 0 := h 9 (by norm_num)
  have g9 : y3'^2*(N1 + Mp*(t + v*(1+S))) - 1 = 0 := h' 9 (by norm_num)
  have ey2 : y2 = y2' := sq_unique p2 p2' (sub_eq_zero.mp f8) (sub_eq_zero.mp g8)
  have ey3 : y3 = y3' := sq_unique p3 p3' (sub_eq_zero.mp f9) (sub_eq_zero.mp g9)
  have f10 : J*(1+t)*eJ - 1 = 0 := h 10 (by norm_num)
  have g10 : J'*(1+t)*eJ - 1 = 0 := h' 10 (by norm_num)
  have eJJ : J = J' := by
    have hne : (1+t)*eJ ≠ 0 := (mul_pos (by linarith) eJp).ne'
    exact mul_right_cancel₀ hne (by linear_combination f10 - g10)
  subst ey2 ey3 eJJ
  have f11 : y0h*(1+y0) + (v*(x13^3-L)*J*(1+(t - u*(1+S))) + u*(x12^3-L)*J*(1+(t + v*(1+S))))*y0^2 = 0 := h 11 (by norm_num)
  have g11 : y0h'*(1+y0) + (v*(x13^3-L)*J*(1+(t - u*(1+S))) + u*(x12^3-L)*J*(1+(t + v*(1+S))))*y0^2 = 0 :=
    h' 11 (by norm_num)
  have e0h : y0h = y0h' := mul_right_cancel₀ (show (1+y0) ≠ 0 by linarith) (by linear_combination f11 - g11)
  subst e0h
  have f12 : y1h*(1+y1) + (rr - (v*(x13^3-L)*J*(t - u*(1+S)) + u*(x12^3-L)*J*(t + v*(1+S))))*y1^2 = 0 := h 12 (by norm_num)
  have g12 : y1h'*(1+y1) + (rr' - (v*(x13^3-L)*J*(t - u*(1+S)) + u*(x12^3-L)*J*(t + v*(1+S))))*y1^2 = 0 :=
    h' 12 (by norm_num)
  have f13 : rr*mu*y0 + mh*y0 + y0h - (y1h + (s2*(v*(x13^3-L)*J*y2) + s3*(u*(x12^3-L)*J*y3))) = 0 := h 13 (by norm_num)
  have g13 : rr'*mu*y0 + mh'*y0 + y0h - (y1h' + (s2*(v*(x13^3-L)*J*y2) + s3*(u*(x12^3-L)*J*y3))) = 0 := h' 13 (by norm_num)
  have f14 : rr*y0 + y0h - (mh*Y + y1h + (t2*(v*(x13^3-L)*J*y2) + t3*(u*(x12^3-L)*J*y3))) = 0 := h 14 (by norm_num)
  have g14 : rr'*y0 + y0h - (mh'*Y + y1h' + (t2*(v*(x13^3-L)*J*y2) + t3*(u*(x12^3-L)*J*y3))) = 0 := h' 14 (by norm_num)
  obtain ⟨e1, er, em⟩ := hat_unique y0p y1p mup Yp f12 g12 (sub_eq_zero.mp f13) (sub_eq_zero.mp g13) (sub_eq_zero.mp f14)
    (sub_eq_zero.mp g14)
  subst e1 er em
  rfl

end P32S

#print axioms P32S.posF_unique

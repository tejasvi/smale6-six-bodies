import CA

set_option autoImplicit false

/-!
# CB.lean: `chart1_link : Chart1Link`

`quot`: the difference quotients of `chA`. `ka_eq`: `1/K` is the larger root of the quadratic equation (the derivative at `1/K` is a positive multiple of
`(B2 - B3) (E (B2 + B3) + 4 nu^2 B2 B3)`). `test0_no`: the root free tests fail at a kite.
-/

namespace KSL

open KS

/-! ### the difference quotients -/

theorem quot {T s ta tb a2 b2 u2 a3 b3 u3 : ℝ} {x y : SBody ℝ} {c : SChA ℝ} (ha2 : 0 < a2) (ha3 : 0 < a3) (hx : PB T a2 b2 u2 x) (hy : PB T a3 b3 u3 y) (ex : Ebody s ta x) (ey : Ebody s tb y)
    (e : EchA s ta tb x y c) : (tb - ta) * c.dt = x.i - y.i ∧ (tb - ta) * c.jt = x.J - y.J ∧ (tb - ta) * c.dis = x.i ^ 2 - y.i ^ 2 := by
  have hq : (tb - ta) * c.q23 = y.q - x.q := by rw [e.q23, e.sab, e.ab, ey.q, ex.q, ey.z, ey.st, ex.z, ex.st]; ring
  have rx : 0 < x.rr := pos_l ha2 (by rw [mul_comm, hx.rr]; exact one_pos)
  have ry : 0 < y.rr := pos_l ha3 (by rw [mul_comm, hy.rr]; exact one_pos)
  have hs : x.rr * x.rr + x.rr * y.rr + y.rr * y.rr ≠ 0 := by positivity
  have hir : c.ir * (x.rr * x.rr + x.rr * y.rr + y.rr * y.rr) = 1 := by rw [e.ir]; exact inv_mul_cancel₀ hs
  have hdr : (tb - ta) * c.dr = y.rr - x.rr := by
    rw [e.dr]; linear_combination c.ir * hq - c.ir * hy.rr3 + c.ir * hx.rr3 + (y.rr - x.rr) * hir
  have hD : y.D - x.D = (tb - ta) * c.sab := by rw [ey.D, ex.D, ey.z, ey.st, ex.z, ex.st, e.sab, e.ab]; ring
  have hLa : y.La - x.La = (tb - ta) * (2 * s - c.sab) := by rw [ey.La, ex.La, ey.z, ey.st, ex.z, ex.st, e.sab, e.ab]; ring
  have hde : (tb - ta) * c.de = y.e - x.e := by
    rw [e.de, ey.e, ex.e]
    linear_combination (y.rr * y.iD) * hx.gD - (x.rr * x.iD) * hy.gD + (x.D * x.iD * y.iD) * hdr + (x.rr * x.iD * y.iD) * hD
  have hdee : (tb - ta) * c.dee = y.ee - x.ee := by rw [e.dee, ey.ee, ex.ee]; linear_combination (x.e + y.e) * hde
  have hdt : (tb - ta) * c.dt = x.i - y.i := by rw [e.dt, ex.i, ey.i]; linear_combination (2 * ta) * hdee
  refine ⟨hdt, ?_, ?_⟩
  · rw [e.jt, ex.J, ey.J]; linear_combination -x.La * hdee + y.ee * hLa
  · rw [e.dis]; linear_combination (x.i + y.i) * hdt

/-! ### the root `ka` -/

/-- `w * w^(-1/2)` for `w` a square -/
theorem mul_isq {w r : ℝ} (hr : 0 < r) (h : w = r ^ 2) : w * (Real.sqrt w)⁻¹ = r := by
  rw [h, Real.sqrt_sq hr.le, sq, mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]

theorem ka_eq {s ta tb E κ B2 B3 n : ℝ} {x y : SBody ℝ} {c : SChA ℝ} (e : EchA s ta tb x y c) (hΔ : 0 < tb - ta) (hE : c.E = E) (E0 : 0 < E) (b2 : 0 < B2) (b3 : 0 < B3) (d : 0 < B2 - B3) (n0 : 0 < n)
    (hi2 : x.i = B2 - 2 * κ) (hi3 : y.i = B3 - 2 * κ) (hJ2 : x.J = n * B2 ^ 2 + E * κ) (hJ3 : y.J = n * B3 ^ 2 + E * κ) (hdt : (tb - ta) * c.dt = x.i - y.i)
    (hjt : (tb - ta) * c.jt = x.J - y.J) (hdis : (tb - ta) * c.dis = x.i ^ 2 - y.i ^ 2) (h2 : 0 < c.c2) : c.ka = κ := by
  rw [hi2, hi3] at hdt hdis
  rw [hJ2, hJ3] at hjt
  have root : c.c2 * κ ^ 2 + c.c1 * κ + c.c0 = 0 := by
    apply mul_left_cancel₀ hΔ.ne'
    rw [e.c2, e.c1, e.c0, hE, hi3, hJ3]
    linear_combination (4 * κ ^ 2 + 4 * κ * (B3 - 2 * κ) + (B3 - 2 * κ) ^ 2) * hjt + (4 * κ ^ 2 * E - 4 * κ * (n * B3 ^ 2 + E * κ)) * hdt + (κ * E - (n * B3 ^ 2 + E * κ)) * hdis
  have hr : 0 < 2 * c.c2 * κ + c.c1 := by
    apply pos_l hΔ
    have h1 : (tb - ta) * (2 * c.c2 * κ + c.c1) = (B2 - B3) * (E * (B2 + B3) + 4 * n * B2 * B3) := by
      rw [e.c2, e.c1, hE, hi3, hJ3]
      linear_combination (8 * κ + 4 * (B3 - 2 * κ)) * hjt + (8 * κ * E - 4 * (n * B3 ^ 2 + E * κ)) * hdt + E * hdis
    rw [h1]; positivity
  have hrt : c.rt = 2 * c.c2 * κ + c.c1 := by
    rw [e.rt]; apply mul_isq hr
    rw [e.di]; linear_combination -(4 * c.c2) * root
  have h3 : 2 * c.c2 * (2 * c.c2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  rw [e.ka, hrt]; linear_combination κ * h3

/-! ### `ta`, `tb` -/

theorem ta_mul {k : KD} (h : 0 < k.a2) : k.ta * (k.T * k.a2) = k.b2 := div_mul_cancel₀ _ (mul_ne_zero k.hT h.ne')
theorem tb_mul {k : KD} (h : 0 < k.a3) : k.tb * (k.T * k.a3) = k.b3 := div_mul_cancel₀ _ (mul_ne_zero k.hT h.ne')
theorem ta_neg {k : KD} (h : Tyr k) : k.ta < 0 := by
  have h1 := ta_mul h.a2
  have h2 : 0 < k.T ^ 2 * k.a2 := mul_pos (by have := k.hT; positivity) h.a2
  apply neg_l h2
  have h3 : k.T ^ 2 * k.a2 * k.ta = k.T * k.b2 := by linear_combination k.T * h1
  rw [h3]; exact h.b2
theorem tb_pos {k : KD} (h : Tyr k) : 0 < k.tb := by
  have h1 := tb_mul h.a3
  have h2 : 0 < k.T ^ 2 * k.a3 := mul_pos (by have := k.hT; positivity) h.a3
  apply pos_l h2
  have h3 : k.T ^ 2 * k.a3 * k.tb = k.T * k.b3 := by linear_combination k.T * h1
  rw [h3]; exact h.b3
/-- `tb < 1/3` -/
theorem tb_lt {k : KD} (h : Tyr k) : 0 < 1 - 3 * k.tb := by
  have h1 := tb_mul h.a3
  have h2 : 0 < k.T ^ 2 * k.a3 := mul_pos (by have := k.hT; positivity) h.a3
  apply pos_l h2
  have h3 : k.T ^ 2 * k.a3 * (1 - 3 * k.tb) = k.T ^ 2 * k.a3 - 3 * (k.T * k.b3) := by linear_combination -(3 * k.T) * h1
  rw [h3]; linarith [h.t3]

/-- `1/K > 1/4` -/
theorem ka_gt {k : KD} (h : k.K < 4) : 1 / 4 < k.K⁻¹ := by
  rw [← one_div]; exact one_div_lt_one_div_of_lt k.K_pos h

/-! ### the root free tests -/

theorem poly_eq {s t : ℝ} {x : SBody ℝ} {p : SPoly ℝ} (ex : Ebody s t x) (e : Epoly s t p) : p.q = x.q ∧ p.D = x.D ∧ p.La = x.La := by
  have h1 : p.st = x.st := by rw [e.st, ex.st]
  have h2 : p.z = x.z := by rw [e.z, ex.z, h1]
  exact ⟨by rw [e.q, ex.q, h2], by rw [e.D, ex.D, h2], by rw [e.La, ex.La, h1, h2]⟩

/-- `J > E/4` excludes the test `pj > 0` -/
theorem pj_neg {T a b u t : ℝ} {x : SBody ℝ} {p : SPoly ℝ} (h : PB T a b u x) (ex : Ebody (T * T) t x) (e : Epoly (T * T) t p) (hJ : (1 + T ^ 2) / 4 < x.J) : p.pj < 0 := by
  obtain ⟨h1, h2, h3⟩ := poly_eq ex e
  have hD2 : 0 < x.D ^ 2 := pow_pos h.D0 2
  have heD : x.e * x.D = x.rr := by rw [ex.e]; linear_combination x.rr * h.gD
  have hJD : x.J * x.D ^ 2 = x.rr ^ 2 * x.La := by rw [ex.J, ex.ee]; linear_combination ((x.e * x.D + x.rr) * x.La) * heD
  have hW : p.W = (1 + T ^ 2) * x.D ^ 2 := by rw [e.W, h2]; ring
  have hW0 : 0 < p.W := by rw [hW]; positivity
  have h4 : p.W < 4 * (x.rr ^ 2 * x.La) := by
    rw [hW, ← hJD]
    have h5 := mul_lt_mul_of_pos_right hJ hD2
    linarith
  have h5 := pow_lt_pow_left₀ h4 hW0.le (n := 3) (by norm_num)
  have h6 : (4 * (x.rr ^ 2 * x.La)) ^ 3 = 64 * (x.q * x.q * (x.La * x.La * x.La)) := by
    rw [← h.rr3]; ring
  rw [h6] at h5
  rw [e.pj, h1, h3]
  linarith

theorem q_pos {T a b u : ℝ} {x : SBody ℝ} (ha : 0 < a) (h : PB T a b u x) : 0 < x.q := pos_l (pow_pos ha 3) (by rw [h.q]; exact one_pos)

/-- `|Ph02| >= 9/16` excludes the test `corn > 0` -/
theorem corn_np {T a b u t : ℝ} {x : SBody ℝ} {p : SPoly ℝ} {c : SCorn ℝ} (ha : 0 < a) (h : PB T a b u x) (ex : Ebody (T * T) t x) (e : Epoly (T * T) t p) (ec : Ecorn p c)
    (hp : (9 / 16) ^ 2 ≤ a ^ 2 + b ^ 2) : ¬ 0 < c.c := by
  obtain ⟨h1, h2, -⟩ := poly_eq ex e
  intro h0
  have h3 : x.D * a ^ 2 = a ^ 2 + b ^ 2 := by rw [ex.D]; linear_combination h.z
  have h4 : c.c * a ^ 6 = ((9 / 16) ^ 2) ^ 3 - (a ^ 2 + b ^ 2) ^ 3 := by
    rw [ec.c, h1, h2, ← h3]; linear_combination (531441 / 16777216 * (a ^ 3 * x.q + 1)) * h.q
  have h5 := mul_pos h0 (pow_pos ha 6)
  have h6 := pow_le_pow_left₀ (by norm_num) hp 3
  rw [h4] at h5; linarith

/-! ### chart 1 -/

theorem chart1_link : Chart1Link := by
  intro k hT hp
  obtain ⟨xi, h⟩ := facts (br_of_tyr hT)
  have t2 := ta_mul hT.a2
  have t3 := tb_mul hT.a3
  have hN2 : 0 < k.a2 ^ 2 + k.b2 ^ 2 := by have := hT.a2; positivity
  have PX := body_ok hT.a2 k.hT t2 k.c2r k.c2i (body_E (k.T * k.T) k.ta)
  have PY := body_ok hT.a3 k.hT t3 k.c3r k.c3i (body_E (k.T * k.T) k.tb)
  obtain ⟨n, n0, i2, i3, J2, J3, hS⟩ := ij_vals h PX.i PX.J PY.i PY.J
  have hκ := ka_gt hT.hK
  have hE4 : k.E / 4 < k.E * k.K⁻¹ := by have := mul_lt_mul_of_pos_left hκ h.E0; linarith
  have hn2 : 0 < n * k.B2 ^ 2 := mul_pos n0 (pow_pos h.B2 2)
  have hn3 : 0 < n * k.B3 ^ 2 := mul_pos n0 (pow_pos h.B3 2)
  constructor
  · have hp2 : (9 / 16 : ℝ) ^ 2 ≤ k.a2 ^ 2 + k.b2 ^ 2 := by
      have h1 := pow_le_pow_left₀ (by norm_num) hp 2
      unfold KD.pp at h1; rwa [Real.sq_sqrt hN2.le] at h1
    intro H
    have H' : (poly numR (k.T * k.T) k.ta).q < 0 ∨ (0 < (corn numR (poly numR (k.T * k.T) k.ta)).c ∨ ((poly numR (k.T * k.T) k.tb).q < 0 ∨
      (0 < (poly numR (k.T * k.T) k.tb).pj ∨ 0 < (poly numR (k.T * k.T) k.ta).pj))) := H
    have EX := body_E (k.T * k.T) k.ta
    have EY := body_E (k.T * k.T) k.tb
    rcases H' with H1 | H1 | H1 | H1 | H1
    · rw [(poly_eq EX (poly_E _ _)).1] at H1; exact absurd H1 (not_lt.mpr (q_pos hT.a2 PX).le)
    · exact corn_np hT.a2 PX EX (poly_E _ _) (corn_E _) hp2 H1
    · rw [(poly_eq EY (poly_E _ _)).1] at H1; exact absurd H1 (not_lt.mpr (q_pos hT.a3 PY).le)
    · have hJ : (1 + k.T ^ 2) / 4 < (body numR (k.T * k.T) k.tb).J := by rw [J3]; change k.E / 4 < _; linarith
      exact absurd H1 (not_lt.mpr (pj_neg PY EY (poly_E _ _) hJ).le)
    · have hJ : (1 + k.T ^ 2) / 4 < (body numR (k.T * k.T) k.ta).J := by rw [J2]; change k.E / 4 < _; linarith
      exact absurd H1 (not_lt.mpr (pj_neg PX EX (poly_E _ _) hJ).le)
  · intro x y c hx hy hc h2
    have ex : Ebody (k.T * k.T) k.ta x := by rw [hx]; exact body_E _ _
    have ey : Ebody (k.T * k.T) k.tb y := by rw [hy]; exact body_E _ _
    have e : EchA (k.T * k.T) k.ta k.tb x y c := by rw [hc]; exact chA_E _ _ _ _ _
    rw [← hx] at PX i2 J2
    rw [← hy] at PY i3 J3
    obtain ⟨q1, q2, q3⟩ := quot hT.a2 hT.a3 PX PY ex ey e
    have hE : c.E = k.E := by rw [e.E]; unfold KD.E; ring
    have hΔ : 0 < k.tb - k.ta := by linarith [ta_neg hT, tb_pos hT]
    have ka := ka_eq e hΔ hE h.E0 h.B2 h.B3 h.d n0 i2 i3 J2 J3 q1 q2 q3 h2
    have B2 : c.B2 = k.B2 := by rw [e.B2, ka, i2]; ring
    have B3 : c.B3 = k.B3 := by rw [e.B3, ka, i3]; ring
    have d : c.d = k.B2 - k.B3 := by rw [e.d, e.De, q1, i2, i3]; ring
    have S22 : c.S22 = k.S22 := by rw [e.S22, hE, ka, J2, hS]; ring
    obtain ⟨r2, l2, et2⟩ := k5_vals hT.a2 t2 PX ex (bodyE_E x k.ta)
    obtain ⟨r3, l3, et3⟩ := k5_vals hT.a3 t3 PY ey (bodyE_E y k.tb)
    rw [i2] at et2
    rw [i3] at et3
    refine ⟨⟨rfl, ?_, hE, PX.u, PY.u, ?_, B2, B3, d, S22, ?_, S22, PX.w, PY.w⟩, ⟨r2, l2, r3, l3, ?_, ?_⟩⟩
    · change k.T * k.T = k.T ^ 2; ring
    · change c.ka = 1 / k.K; rw [ka, one_div]
    · change Real.sqrt c.S22 = Real.sqrt k.S22; rw [S22]
    · rw [div_eq_mul_inv 2 k.K]; exact et2
    · rw [div_eq_mul_inv 2 k.K]; exact et3

end KSL

#print axioms KSL.chart1_link

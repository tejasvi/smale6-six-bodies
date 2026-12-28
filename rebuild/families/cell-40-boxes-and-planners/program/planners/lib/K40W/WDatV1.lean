import K40F.FreeV1
import K40COV.RowsV1

set_option autoImplicit false

/-!
# `K40W.WDatV1` (k40Leaf1, 2026-12-23): all that a datum gives, in one record of plain numbers

Step 1 of the Lean side of a leaf of the direct exclusion for cell 40 (inputs `hK40BNC2`, `hGapEQ3NC2`). Only finished theorems are joined, nothing is derived from the datum again:
the reduced numbers `EdgeDat` (`K40F.FreeV1`), the rows `L`, `C` of the curve parameter `s` (`K40COV.RowsV1`), the full Hoelder inequality.
* `SignRow.swap`: the K3 row with `τ` is the K3 row with `1 / τ` and the opposite signs, so `t >= 1` may be assumed; then `(1 + s) ^ 2 < 2` (no reflection of the finished cover is needed);
* `HoelV x y φ V t`: the Hoelder inequality with `φ = m5 / m1`, `V = e ^ 3 / m1 ^ 5`;
* `WDat x y s b2 b3 w2 w3 r`: the record; `t ^ 3 * (2 s) = 1 - s ^ 2` unless `s = 0` and the pattern is `(-,-)` (the K3 root `1 + w2 + w3 = 0`);
* **`wDat_of_datum`**: every datum whose star cubes are not all equal gives a `WDat` with `x = m2 / m1`, `y = m3 / m1`.
-/

namespace K40W

open K40F K40COV K40A K40A3 RGC.K40B RGC.K40B.Chart RGC.K40B.Curve Smale6AllMasses.Open34Closures.C146Open

/-! ## 1. the K3 row with `t >= 1` -/

theorem sign_mul {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) : a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

theorem sign_sq {a : ℝ} (ha : a = 1 ∨ a = -1) : a ^ 2 = 1 := by rcases ha with rfl | rfl <;> norm_num

/-- **the K3 row with `τ` is the K3 row with `1 / τ`**, all signs reversed -/
theorem swap_row {w2 w3 : ℂ} {s1 s2 s3 τ : ℝ} (hτ : τ ≠ 0) (h : SignRow w2 w3 s1 s2 s3 τ) :
    SignRow (((s1 * s2 : ℝ) : ℂ) * w2) (((s1 * s3 : ℝ) : ℂ) * w3) (-s1) (-s2) (-s3) (1 / τ) where
  h1 := neg_sign h.h1
  h2 := neg_sign h.h2
  h3 := neg_sign h.h3
  row := by
    have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
    have q1 : (s1 : ℂ) ^ 2 = 1 := by exact_mod_cast sign_sq h.h1
    have q2 : (s2 : ℂ) ^ 2 = 1 := by exact_mod_cast sign_sq h.h2
    have q3 : (s3 : ℂ) ^ 2 = 1 := by exact_mod_cast sign_sq h.h3
    have hr := h.row
    push_cast at hr ⊢
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp
    linear_combination (-(s1 : ℂ) * Complex.I) * hr + ((s1 : ℂ) ^ 2 * (τ : ℂ) + (s1 : ℂ) * (s2 : ℂ) * (τ : ℂ) * w2 + (s1 : ℂ) * (s3 : ℂ) * (τ : ℂ) * w3) * hI -
      (τ : ℂ) * q1 - (s1 : ℂ) * w2 * Complex.I * q2 - (s1 : ℂ) * w3 * Complex.I * q3

/-- **the K3 row of a datum with `t' >= 1`**, where `t'` is `t` or `1 / t` -/
theorem datum_row_ge (H : C146RegBNon64LeadData) : ∃ (r2 r3 : ℂ) (s1 s2 s3 t : ℝ), 1 < t ∧ t + 1 / t = H.t + 1 / H.t ∧ r2 ≠ 0 ∧ r3 ≠ 0 ∧
    r2 ^ 2 = H.Z2 / H.Z1 ∧ r3 ^ 2 = H.Z3 / H.Z1 ∧
    SignRow (((H.m2 / H.m1 : ℝ) : ℂ) / r2) (((H.m3 / H.m1 : ℝ) : ℂ) / r3) s1 s2 s3 (1 / t ^ 3) := by
  obtain ⟨r2, r3, s1, s2, s3, n2, n3, h2, h3, hr⟩ := datum_row H
  have ht := H.ht_pos
  rcases lt_or_gt_of_ne H.ht_ne1 with hlt | hgt
  · have e1 : 1 / (1 / H.t ^ 3) = 1 / (1 / H.t) ^ 3 := by field_simp
    have hs := swap_row (one_div_pos.mpr (pow_pos ht 3)).ne' hr
    rw [e1] at hs
    have q12 : ((s1 * s2 : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast sign_sq (sign_mul hr.h1 hr.h2)
    have q13 : ((s1 * s3 : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast sign_sq (sign_mul hr.h1 hr.h3)
    have g12 : ((s1 * s2 : ℝ) : ℂ) ≠ 0 := fun h0 => by rw [h0] at q12; norm_num at q12
    have g13 : ((s1 * s3 : ℝ) : ℂ) ≠ 0 := fun h0 => by rw [h0] at q13; norm_num at q13
    have k (g r z : ℂ) (hg : g ^ 2 = 1) (g0 : g ≠ 0) (r0 : r ≠ 0) : g * (z / r) = z / (g * r) := by
      have e : g * (z / r) * (g * r) = g ^ 2 * (z / r * r) := by ring
      rw [eq_div_iff (mul_ne_zero g0 r0), e, hg, one_mul, div_mul_cancel₀ _ r0]
    rw [k _ _ _ q12 g12 n2, k _ _ _ q13 g13 n3] at hs
    refine ⟨((s1 * s2 : ℝ) : ℂ) * r2, ((s1 * s3 : ℝ) : ℂ) * r3, -s1, -s2, -s3, 1 / H.t, (one_lt_div ht).mpr hlt, ?_, mul_ne_zero g12 n2, mul_ne_zero g13 n3, ?_, ?_, hs⟩
    · rw [one_div_one_div]; ring
    · rw [mul_pow, q12, one_mul, h2]
    · rw [mul_pow, q13, one_mul, h3]
  · exact ⟨r2, r3, s1, s2, s3, H.t, hgt, rfl, n2, n3, h2, h3, hr⟩

/-! ## 2. the rows `L`, `C` with the link between `s` and `t` -/

/-- the case that has no link between `s` and `t`: the K3 root `1 + w2 + w3 = 0`, entered as `s = 0` in the pattern `(-,-)` -/
def SLink (s t : ℝ) (b2 b3 : Bool) : Prop := t ^ 3 * (2 * s) = 1 - s ^ 2 ∨ (s = 0 ∧ b2 = false ∧ b3 = false)

/-- `A3` from the row `C` -/
theorem A3_of_rowC {x y : ℝ} {w2 w3 A2 A3 : ℂ} (hy : (y : ℂ) ≠ 0) (n2 : w2 ≠ 0) (n3 : w3 ≠ 0) (hc : 1 + (x : ℂ) * A2 + (y : ℂ) * A3 = 0) (hA : A2 = (x : ℂ) ^ 2 / w2 ^ 2)
    (hC : RowC (x : ℂ) (y : ℂ) w2 w3) : A3 = (y : ℂ) ^ 2 / w3 ^ 2 := by
  unfold RowC at hC
  have e2 : A2 * w2 ^ 2 = (x : ℂ) ^ 2 := by rw [hA]; field_simp
  rw [eq_div_iff (pow_ne_zero 2 n3)]
  refine mul_left_cancel₀ hy (mul_right_cancel₀ (pow_ne_zero 2 n2) ?_)
  linear_combination w2 ^ 2 * w3 ^ 2 * hc - (x : ℂ) * w3 ^ 2 * e2 - hC

/-- **the rows of a datum with first sign `+` and `t > 1`**, with the link between `s` and `t` -/
theorem rows_link {x y : ℝ} {A2 A3 r2 r3 : ℂ} {s2 s3 t : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (ht : 1 < t) (n2 : r2 ≠ 0) (n3 : r3 ≠ 0) (h2 : r2 ^ 2 = A2) (h3 : r3 ^ 2 = A3)
    (hc : 1 + (x : ℂ) * A2 + (y : ℂ) * A3 = 0) (h : SignRow ((x : ℂ) / r2) ((y : ℂ) / r3) 1 s2 s3 (1 / t ^ 3)) :
    ∃ (b2 b3 : Bool) (s : ℝ) (w2 w3 : ℂ), Rows x y b2 b3 s w2 w3 ∧ (1 + s) ^ 2 < 2 ∧ SLink s t b2 b3 ∧ A2 = (x : ℂ) ^ 2 / w2 ^ 2 ∧ A3 = (y : ℂ) ^ 2 / w3 ^ 2 := by
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
  have t3 : 1 < t ^ 3 := one_lt_pow₀ ht (by norm_num)
  have t30 : t ^ 3 ≠ 0 := by positivity
  have hτ : 0 < 1 / t ^ 3 := by positivity
  have hC := rowC_of_center h2 h3 n2 n3 hc
  have w2n : (x : ℂ) / r2 ≠ 0 := div_ne_zero hx' n2
  have w3n : (y : ℂ) / r3 ≠ 0 := div_ne_zero hy' n3
  have a2 := A2_of_w hx' n2 h2
  have a3 := A3_of_rowC hy' w2n w3n hc a2 hC
  obtain ⟨b2, e2⟩ := exists_sgR h.h2
  obtain ⟨b3, e3⟩ := exists_sgR h.h3
  subst e2 e3
  by_cases hb : (b2 && b3) = false
  · obtain ⟨s, h0, h1, hs⟩ := exists_half hτ
    have hs' : t ^ 3 * (2 * s) = 1 - s ^ 2 := by
      rw [← hs, ← mul_assoc, mul_one_div, div_self t30, one_mul]
    have hlow : (1 + s) ^ 2 < 2 := by nlinarith
    exact ⟨b2, b3, s, _, _, ⟨hb, h0.le, h1, rowL_of_signRow hs h, hC, w2n, w3n⟩, hlow, Or.inl hs', a2, a3⟩
  · obtain ⟨rfl, rfl⟩ : b2 = true ∧ b3 = true := by cases b2 <;> cases b3 <;> simp_all
    refine ⟨false, false, 0, _, _, ⟨rfl, le_rfl, one_pos, ?_, hC, w2n, w3n⟩, by norm_num, Or.inr ⟨rfl, rfl, rfl⟩, a2, a3⟩
    have hF : (1 : ℂ) + ((1 * (1 / t ^ 3) : ℝ) : ℂ) * Complex.I ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.zero_re] at this
      norm_num at this
    have e1 : sgR true = 1 := rfl
    have hr := h.row
    rw [e1] at hr
    have hsum : 1 + (x : ℂ) / r2 + (y : ℂ) / r3 = 0 := by
      refine mul_right_cancel₀ hF ?_
      rw [zero_mul, ← hr]; ring
    unfold RowL
    rw [kapP_zero_sq, Kc_zero, mul_one, mul_one]
    exact hsum

/-! ## 3. the reduced numbers with the energy and the full Hoelder inequality -/

/-- the Hoelder inequality of a datum with masses `1, x, y`, `φ = m5 / m1`, `V = e ^ 3 / m1 ^ 5`, `sg = t + 1 / t`: factors `K = 1 + sg ^ 3`, `P = sg ^ 4 + sg ^ 3` -/
def HoelV (x y φ V t : ℝ) : Prop :=
  (x + y + x * y + (1 + (t + 1 / t) ^ 3) * (1 + x + y) * φ + ((t + 1 / t) ^ 4 + (t + 1 / t) ^ 3) * φ ^ 2) ^ 3 ≤ (1 + x + y + (1 + (t + 1 / t) ^ 3) * φ) * V

theorem hoelV_of_datum (H : C146RegBNon64LeadData) : HoelV (H.m2 / H.m1) (H.m3 / H.m1) (H.m5 / H.m1) (H.e ^ 3 / H.m1 ^ 5) H.t := by
  have h1 := H.hm1
  have h := (c146_regB_non64_holderE_exact_s H).2.2.2.1
  unfold HoelV
  obtain ⟨K, hK⟩ : ∃ K, K = 1 + (H.t + 1 / H.t) ^ 3 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (H.t + 1 / H.t) ^ 4 + (H.t + 1 / H.t) ^ 3 := ⟨_, rfl⟩
  have h' : (H.m1 * H.m2 + H.m1 * H.m3 + H.m2 * H.m3 + K * (H.m1 + H.m2 + H.m3) * H.m5 + P * H.m5 ^ 2) ^ 3 ≤ (H.m1 + H.m2 + H.m3 + K * H.m5) * H.e ^ 3 := by
    rw [hK, hP]; exact h
  rw [← hK, ← hP]
  have hl : (H.m2 / H.m1 + H.m3 / H.m1 + H.m2 / H.m1 * (H.m3 / H.m1) + K * (1 + H.m2 / H.m1 + H.m3 / H.m1) * (H.m5 / H.m1) + P * (H.m5 / H.m1) ^ 2) ^ 3 =
      (H.m1 * H.m2 + H.m1 * H.m3 + H.m2 * H.m3 + K * (H.m1 + H.m2 + H.m3) * H.m5 + P * H.m5 ^ 2) ^ 3 / H.m1 ^ 6 := by field_simp
  have hr : (1 + H.m2 / H.m1 + H.m3 / H.m1 + K * (H.m5 / H.m1)) * (H.e ^ 3 / H.m1 ^ 5) = (H.m1 + H.m2 + H.m3 + K * H.m5) * H.e ^ 3 / H.m1 ^ 6 := by field_simp
  rw [hl, hr]
  exact div_le_div_of_nonneg_right h' (by positivity)

/-- **every datum with unequal star cubes in reduced numbers**, with `f = m5 / m1` and the energy `V = e ^ 3 / m1 ^ 5` (`K40F.edgeDat_of_datum` with these two values kept) -/
theorem edgeDat_full (H : C146RegBNon64LeadData) (hs : ¬ K40A.StarEq H) :
    ∃ r : RedN ℂ, r.N = H.Z2 / H.Z1 ∧ r.F = H.Z3 / H.Z1 ∧ EdgeDat (H.m2 / H.m1) (H.m3 / H.m1) r ∧ r.f = ((H.m5 / H.m1 : ℝ) : ℂ) ∧
      ((H.e ^ 3 / H.m1 ^ 5 : ℝ) : ℂ) = r.l ^ 2 * (1 - r.y + ((H.m2 / H.m1 : ℝ) : ℂ) * r.N * (r.x - r.y)) ^ 3 := by
  obtain ⟨c, v, k0, hc, hc3, hcusp, hcub⟩ := datum_cub H
  have hr := redO_ok hcusp.core hcusp.f_lam
  obtain ⟨g1, g2⟩ := generic_red hcusp.core hcusp.f_lam hcusp.hx (K40A.datum_generic H hs hc)
  have hv : v ≠ 0 := fun h0 => by have := hcusp.vk; rw [h0] at this; exact zero_ne_one this
  have hd := rdatum_at H hc hc3 hr
  refine ⟨redO (oldOf H c), rfl, rfl, ⟨⟨_, _, hd⟩, g1, g2, ?_, fun c1 c2 c3 hreg => cusp_lin2_reg hcusp hreg⟩, hd.2.2.1, hd.2.2.2.hVE⟩
  obtain ⟨t, hL, d, hne⟩ := fold_lin hcusp.core hcusp.f_lam hcusp.ker hv hcusp.hy
  obtain ⟨e1, e2⟩ := cubic_red hcusp.core hcusp.f_lam hcusp.ker hcub d
  exact ⟨t, _, hL, hne, e1, e2⟩

/-! ## 4. the record -/

/-- **all that is known of a datum, in plain numbers**: masses `1, x, y`, curve parameter `s` with the sign pattern `(+, b2, b3)`, the numbers `w2, w3` of the K3 row, the reduced
numbers `r` with `r.N = A2 = x ^ 2 / w2 ^ 2`, `r.F = A3 = y ^ 2 / w3 ^ 2`, and the full Hoelder inequality for the `t` that belongs to `s` -/
structure WDat (x y s : ℝ) (b2 b3 : Bool) (w2 w3 : ℂ) (r : RedN ℂ) : Prop where
  rows : Rows x y b2 b3 s w2 w3
  low : (1 + s) ^ 2 < 2
  edge : EdgeDat x y r
  hN : r.N = (x : ℂ) ^ 2 / w2 ^ 2
  hF : r.F = (y : ℂ) ^ 2 / w3 ^ 2
  hoel : ∃ φ V t : ℝ, r.f = (φ : ℂ) ∧ (V : ℂ) = r.l ^ 2 * (1 - r.y + (x : ℂ) * r.N * (r.x - r.y)) ^ 3 ∧ 0 < φ ∧ 0 < V ∧ 1 < t ∧ SLink s t b2 b3 ∧ HoelV x y φ V t

/-- the same from a sign row with first sign `+` -/
theorem wDat_of_row (H : C146RegBNon64LeadData) (hs : ¬ K40A.StarEq H) {r2 r3 : ℂ} {s2 s3 t : ℝ} (ht : 1 < t) (hts : t + 1 / t = H.t + 1 / H.t) (n2 : r2 ≠ 0) (n3 : r3 ≠ 0)
    (h2 : r2 ^ 2 = H.Z2 / H.Z1) (h3 : r3 ^ 2 = H.Z3 / H.Z1)
    (h : SignRow (((H.m2 / H.m1 : ℝ) : ℂ) / r2) (((H.m3 / H.m1 : ℝ) : ℂ) / r3) 1 s2 s3 (1 / t ^ 3)) :
    ∃ (b2 b3 : Bool) (s : ℝ) (w2 w3 : ℂ) (r : RedN ℂ), WDat (H.m2 / H.m1) (H.m3 / H.m1) s b2 b3 w2 w3 r := by
  have hx : H.m2 / H.m1 ≠ 0 := (div_pos H.hm2 H.hm1).ne'
  have hy : H.m3 / H.m1 ≠ 0 := (div_pos H.hm3 H.hm1).ne'
  obtain ⟨b2, b3, s, w2, w3, R, hlow, hl, a2, a3⟩ := rows_link hx hy ht n2 n3 h2 h3 (FEND.lead_center_A H) h
  obtain ⟨r, e2, e3, hE, hf, hV⟩ := edgeDat_full H hs
  refine ⟨b2, b3, s, w2, w3, r, R, hlow, hE, e2.trans a2, e3.trans a3, H.m5 / H.m1, H.e ^ 3 / H.m1 ^ 5, t, hf, hV, div_pos H.hm5 H.hm1,
    div_pos (pow_pos H.he_pos 3) (pow_pos H.hm1 5), ht, hl, ?_⟩
  have k := hoelV_of_datum H
  unfold HoelV at k ⊢
  rw [hts]
  exact k

/-- **every datum whose star cubes are not all equal gives a `WDat`** over its mass ratios (for itself or for its complex conjugate) -/
theorem wDat_of_datum (H : C146RegBNon64LeadData) (hs : ¬ K40A.StarEq H) :
    ∃ (b2 b3 : Bool) (s : ℝ) (w2 w3 : ℂ) (r : RedN ℂ), WDat (H.m2 / H.m1) (H.m3 / H.m1) s b2 b3 w2 w3 r := by
  obtain ⟨r2, r3, s1, s2, s3, t, ht, hts, n2, n3, h2, h3, hr⟩ := datum_row_ge H
  rcases hr.h1 with rfl | rfl
  · exact wDat_of_row H hs ht hts n2 n3 h2 h3 hr
  · have e := hr.conj
    rw [neg_neg, map_div₀, map_div₀, Complex.conj_ofReal, Complex.conj_ofReal] at e
    refine wDat_of_row (conj_lead H) (fun h => hs (starEq_conj h)) ht hts ((map_ne_zero (starRingEnd ℂ)).mpr n2) ((map_ne_zero (starRingEnd ℂ)).mpr n3) ?_ ?_ e
    · rw [← map_pow, h2, map_div₀]; rfl
    · rw [← map_pow, h3, map_div₀]; rfl

end K40W

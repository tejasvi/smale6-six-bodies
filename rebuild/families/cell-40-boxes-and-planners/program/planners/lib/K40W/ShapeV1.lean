import K40W.ChartV1

set_option autoImplicit false

/-!
# `K40W.ShapeV1` (k40Leaf1, 2026-12-23): every datum in one of the three shape charts

Step 3 of the Lean side of a leaf (cell 40), the join.
* `HoelQ x y q E t`: the full Hoelder inequality in `q = 1 / m5` and `E = V / m5 ^ 2`; `hoelQ_of_V`;
* `ShapePt`: a datum in the chart with the smallest edge at `j`: the shape `k` with `‖k‖ <= 1`, `‖k‖ ^ 2 <= ‖1 + k ^ 2‖`, the root letter `W` with positive real part, the sign `sg` of the chart, and
  the tests for every choice of the light root letters `ρ`; the `X` are not 0, so the `ρ` exist;
* `Link`: the shape in terms of the heights and cubes of any scale; `shapePt_link`, `shapePt_of_rel`: from the relations (any scale) with the smallest edge at `j`;
* **`WDat.shape`**: every `WDat` with positive masses is a `ShapePt` in one of the three charts, for given root letters `α1, α2, α3`; the order of the letters is the cyclic one.
-/

namespace K40W

open K40F K40COV

/-! ## 1. Hoelder in `q = 1 / m5` -/

/-- the full Hoelder inequality in `q = m1 / m5`, `E = V / m5 ^ 2` -/
def HoelQ (x y q E t : ℝ) : Prop :=
  ((x + y + x * y) * q ^ 2 + (1 + (t + 1 / t) ^ 3) * (1 + x + y) * q + ((t + 1 / t) ^ 4 + (t + 1 / t) ^ 3)) ^ 3 ≤ ((1 + x + y) * q + (1 + (t + 1 / t) ^ 3)) * q ^ 3 * E

theorem hoelQ_of_V {x y φ V t : ℝ} (hφ : 0 < φ) (h : HoelV x y φ V t) : HoelQ x y (1 / φ) (V / φ ^ 2) t := by
  unfold HoelV at h
  unfold HoelQ
  obtain ⟨K, hK⟩ : ∃ K, K = 1 + (t + 1 / t) ^ 3 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (t + 1 / t) ^ 4 + (t + 1 / t) ^ 3 := ⟨_, rfl⟩
  rw [← hK, ← hP] at h ⊢
  have e1 : ((x + y + x * y) * (1 / φ) ^ 2 + K * (1 + x + y) * (1 / φ) + P) ^ 3 = (1 / φ) ^ 6 * (x + y + x * y + K * (1 + x + y) * φ + P * φ ^ 2) ^ 3 := by field_simp
  have e2 : ((1 + x + y) * (1 / φ) + K) * (1 / φ) ^ 3 * (V / φ ^ 2) = (1 / φ) ^ 6 * ((1 + x + y + K * φ) * V) := by field_simp
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-! ## 2. a datum in a chart -/

/-- **a datum in the shape chart** with the smallest edge at `j` -/
structure ShapePt (mj mp mq Aj Ap Aq αj αp αq k W : ℂ) (sg : Bool) (q E : ℝ) : Prop where
  k_ne : k ≠ 0
  k_le : ‖k‖ ≤ 1
  k_low : ‖k‖ ^ 2 ≤ ‖1 + k ^ 2‖
  hW : W ^ 2 * (1 + k ^ 2) = 1
  W_re : 0 < W.re
  Xj_ne : Xj Aj Ap Aq αj αp αq k (sgn sg * Complex.I) W ≠ 0
  Xp_ne : Xp Aj Ap Aq αj αp αq k (sgn sg * Complex.I) W ≠ 0
  Xq_ne : Xq Aj Ap Aq αj αp αq k (sgn sg * Complex.I) W ≠ 0
  tests : ∀ ij ip iq iM ρj ρp ρq : ℂ, Aj * ij = 1 → Ap * ip = 1 → Aq * iq = 1 → mj * mp * mq * iM = 1 →
    ρj ^ 2 * Xj Aj Ap Aq αj αp αq k (sgn sg * Complex.I) W ^ 3 = 1 → ρp ^ 2 * Xp Aj Ap Aq αj αp αq k (sgn sg * Complex.I) W ^ 3 = 1 →
    ρq ^ 2 * Xq Aj Ap Aq αj αp αq k (sgn sg * Complex.I) W ^ 3 = 1 →
    ∃ u1 u2 : Bool, Tests mj mp mq Aj Ap Aq ij ip iq iM αj αp αq k W (sgn sg * Complex.I) ρj ρp ρq u1 u2 q E

/-- where `‖z‖ <= ‖1 + z‖`, the real part of `1 + z` is positive -/
theorem re_pos_of_norm {z : ℂ} (h : ‖z‖ ≤ ‖1 + z‖) : 0 < (1 + z).re := by
  have h2 := pow_le_pow_left₀ (norm_nonneg z) h 2
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at h2
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im] at h2 ⊢
  nlinarith

/-- the root letter `W` with positive real part -/
theorem exists_W {z : ℂ} (h : 0 < (1 + z).re) : ∃ W : ℂ, W ^ 2 * (1 + z) = 1 ∧ 0 < W.re := by
  have h0 : (1 + z) ≠ 0 := fun h1 => by rw [h1] at h; simp at h
  obtain ⟨W, hW⟩ := IsAlgClosed.exists_pow_nat_eq ((1 + z)⁻¹) (n := 2) (by norm_num)
  have e : W ^ 2 * (1 + z) = 1 := by rw [hW, inv_mul_cancel₀ h0]
  have hr : W.re ≠ 0 := fun h1 => by
    have k := congrArg Complex.re e
    simp only [pow_two, Complex.mul_re, Complex.mul_im, h1, Complex.one_re] at k
    nlinarith [mul_nonneg (mul_self_nonneg W.im) h.le]
  rcases lt_or_gt_of_ne hr with hn | hp
  · exact ⟨-W, by rw [neg_sq]; exact e, by rw [Complex.neg_re]; linarith⟩
  · exact ⟨W, e, hp⟩

/-- **the shape in terms of the heights and cubes of any scale** -/
structure Link (cj cp cq Gj Gp Gq αj αp αq k W : ℂ) (sg : Bool) : Prop where
  sq : k ^ 2 * (cq - cj) = cp - cq
  cu : k ^ 3 * (αp * Gj) = αj * Gp
  si : Gq * αp = sG αq (sgn sg * Complex.I) W * Gp

section Cx

variable {mj mp mq Aj Ap Aq cj cp cq Gj Gp Gq tj tp tq th αj αp αq : ℂ} {φ V : ℝ}

/-- a height is not 0 -/
theorem c_ne {t A c m : ℂ} (h : t ^ 2 * (A * c ^ 3) = m ^ 2) (hm : m ≠ 0) : c ≠ 0 := fun h0 => by
  rw [h0] at h; exact pow_ne_zero 2 hm (by rw [← h]; ring)

/-- **the relations with the smallest edge at `j` give a datum in the chart `j`**, with the link to the heights and cubes -/
theorem shapePt_link (r : Rel mj mp mq Aj Ap Aq cj cp cq Gj Gp Gq tj tp tq (φ : ℂ) th (V : ℂ)) (hφ : 0 < φ) (hN : NN Aj Ap Aq Gj Gp Gq ≠ 0) (hmj : mj ≠ 0) (hmp : mp ≠ 0)
    (hmq : mq ≠ 0) (h1 : ‖cp - cq‖ ≤ ‖cq - cj‖) (h2 : ‖cp - cq‖ ≤ ‖cj - cp‖) (hαj : αj ^ 2 * (Ap - Aq) ^ 3 = 1) (hαp : αp ^ 2 * (Aq - Aj) ^ 3 = 1)
    (hαq : αq ^ 2 * (Aj - Ap) ^ 3 = 1) : ∃ (k W : ℂ) (sg : Bool), ShapePt mj mp mq Aj Ap Aq αj αp αq k W sg (1 / φ) (V / φ ^ 2) ∧ Link cj cp cq Gj Gp Gq αj αp αq k W sg := by
  have n2 := e_ne r.g2
  have n2' : 0 < ‖cq - cj‖ := norm_pos_iff.mpr n2
  obtain ⟨k, hk, hk2, hW⟩ := exists_shape r hαj hαp hαq
  have e1 : ‖k‖ ^ 2 * ‖cq - cj‖ = ‖cp - cq‖ := by rw [← norm_pow, ← norm_mul, hk2]
  have e2 : ‖1 + k ^ 2‖ * ‖cq - cj‖ = ‖cj - cp‖ := by
    rw [← norm_mul, ← norm_neg (cj - cp)]; congr 1; linear_combination hk2
  have hle : ‖k‖ ^ 2 ≤ 1 := by
    refine le_of_mul_le_mul_right ?_ n2'
    rw [e1, one_mul]; exact h1
  have hlow : ‖k‖ ^ 2 ≤ ‖1 + k ^ 2‖ := by
    refine le_of_mul_le_mul_right ?_ n2'
    rw [e1, e2]; exact h2
  obtain ⟨W, hW1, hW2⟩ := exists_W (z := k ^ 2) (re_pos_of_norm (by rw [norm_pow]; exact hlow))
  obtain ⟨sg, ρ, σ, hρσ, S⟩ := hW W hW1
  have hσ : σ ≠ 0 := fun h => by rw [h, mul_zero] at hρσ; exact zero_ne_one hρσ
  have hN' : NN Aj Ap Aq (σ ^ 3 * Gj) (σ ^ 3 * Gp) (σ ^ 3 * Gq) ≠ 0 := by
    have e : NN Aj Ap Aq (σ ^ 3 * Gj) (σ ^ 3 * Gp) (σ ^ 3 * Gq) = σ ^ 3 * NN Aj Ap Aq Gj Gp Gq := by unfold NN; ring
    rw [e]; exact mul_ne_zero (pow_ne_zero 3 hσ) hN
  have A0 {t A c m : ℂ} (h : t ^ 2 * (A * c ^ 3) = m ^ 2) (hm : m ≠ 0) : A ≠ 0 := fun h0 => by
    rw [h0] at h; exact pow_ne_zero 2 hm (by rw [← h]; ring)
  have X0 {c z A X : ℂ} (h : c * z = A * X) (hc : c ≠ 0) (hz : z ≠ 0) : X ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at h; exact mul_ne_zero hc hz h
  refine ⟨k, W, sg, ⟨hk, (sq_le_one_iff₀ (norm_nonneg k)).mp hle, hlow, hW1, hW2, X0 S.cj' (c_ne S.rel.s1 hmj) (mul_ne_zero (pow_ne_zero 3 hk) hN'),
    X0 S.cp' (c_ne S.rel.s2 hmp) (mul_ne_zero hk hN'), X0 S.cq' (c_ne S.rel.s3 hmq) (mul_ne_zero hk hN'), ?_⟩, hk2, ?_, ?_⟩
  rotate_left
  · rw [← S.gj, ← S.gp]; ring
  · rw [← S.gp, ← S.gq]; ring
  intro ij ip iq iM ρj ρp ρq a1 a2 a3 a4 a5 a6 a7
  exact S.tests hφ.ne' hN' hk a1 a2 a3 a4 a5 a6 a7

/-- the same without the link -/
theorem shapePt_of_rel (r : Rel mj mp mq Aj Ap Aq cj cp cq Gj Gp Gq tj tp tq (φ : ℂ) th (V : ℂ)) (hφ : 0 < φ) (hN : NN Aj Ap Aq Gj Gp Gq ≠ 0) (hmj : mj ≠ 0) (hmp : mp ≠ 0)
    (hmq : mq ≠ 0) (h1 : ‖cp - cq‖ ≤ ‖cq - cj‖) (h2 : ‖cp - cq‖ ≤ ‖cj - cp‖) (hαj : αj ^ 2 * (Ap - Aq) ^ 3 = 1) (hαp : αp ^ 2 * (Aq - Aj) ^ 3 = 1)
    (hαq : αq ^ 2 * (Aj - Ap) ^ 3 = 1) : ∃ (k W : ℂ) (sg : Bool), ShapePt mj mp mq Aj Ap Aq αj αp αq k W sg (1 / φ) (V / φ ^ 2) := by
  obtain ⟨k, W, sg, h, -⟩ := shapePt_link r hφ hN hmj hmp hmq h1 h2 hαj hαp hαq
  exact ⟨k, W, sg, h⟩

end Cx

/-! ## 3. every datum -/

/-- the relations of a `WDat` (scale 1) with a nonzero `N` -/
theorem WDat.rel {x y s : ℝ} {b2 b3 : Bool} {w2 w3 : ℂ} {r : RedN ℂ} (h : WDat x y s b2 b3 w2 w3 r) (hx : 0 < x) (_hy : 0 < y) :
    ∃ (φ V t : ℝ) (c1 c2 c3 G1 G2 G3 t1 t2 t3 th : ℂ), 0 < φ ∧ 0 < V ∧ 1 < t ∧ SLink s t b2 b3 ∧ HoelV x y φ V t ∧
      Rel 1 (x : ℂ) (y : ℂ) 1 r.N r.F c1 c2 c3 G1 G2 G3 t1 t2 t3 (φ : ℂ) th (V : ℂ) ∧ NN 1 r.N r.F G1 G2 G3 ≠ 0 := by
  obtain ⟨φ, V, t, hf, hV, hφ, hV0, ht, hl, hH⟩ := h.hoel
  obtain ⟨f', V', hnu, hphi, -, hD⟩ := h.edge.rdat
  have hok := h.edge.ok
  change Red r.nu r.phi r.f r.l r.N r.F r.x r.y r.a r.b r.g r.h r.k at hok
  rw [hnu, hphi, hf] at hok
  have R := rel_of_red (V := (V : ℂ)) hok hV (ρ := 1) (σ := 1) (one_mul 1)
  refine ⟨φ, V, t, _, _, _, _, _, _, _, _, _, _, hφ, hV0, ht, hl, hH, R, fun hN => ?_⟩
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hφ' : (φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hφ.ne'
  have hN0 : r.N ≠ 0 := fun h0 => by have := hok.N_unit; rw [h0, zero_mul] at this; exact zero_ne_one this
  have k := R.F3
  rw [hN, mul_zero] at k
  have k' : (φ : ℂ) * ((x : ℂ) * (r.N * (r.h - 1))) = 0 := by linear_combination -k
  exact h.edge.star.1 (sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp k').resolve_left hφ')).resolve_left hx')).resolve_left hN0))

/-- **every datum is in one of the three shape charts**, for given root letters `α1, α2, α3` of the three heavy edges -/
theorem WDat.shape {x y s : ℝ} {b2 b3 : Bool} {w2 w3 : ℂ} {r : RedN ℂ} (h : WDat x y s b2 b3 w2 w3 r) (hx : 0 < x) (hy : 0 < y) {α1 α2 α3 : ℂ}
    (h1 : α1 ^ 2 * (r.N - r.F) ^ 3 = 1) (h2 : α2 ^ 2 * (r.F - 1) ^ 3 = 1) (h3 : α3 ^ 2 * (1 - r.N) ^ 3 = 1) :
    ∃ q E t : ℝ, 0 < q ∧ 0 < E ∧ 1 < t ∧ SLink s t b2 b3 ∧ HoelQ x y q E t ∧
      ((∃ (k W : ℂ) (sg : Bool), ShapePt 1 (x : ℂ) (y : ℂ) 1 r.N r.F α1 α2 α3 k W sg q E) ∨ (∃ (k W : ℂ) (sg : Bool), ShapePt (x : ℂ) (y : ℂ) 1 r.N r.F 1 α2 α3 α1 k W sg q E) ∨
        (∃ (k W : ℂ) (sg : Bool), ShapePt (y : ℂ) 1 (x : ℂ) r.F 1 r.N α3 α1 α2 k W sg q E)) := by
  obtain ⟨φ, V, t, c1, c2, c3, G1, G2, G3, t1, t2, t3, th, hφ, hV, ht, hl, hH, R, hN⟩ := h.rel hx hy
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  refine ⟨1 / φ, V / φ ^ 2, t, one_div_pos.mpr hφ, div_pos hV (pow_pos hφ 2), ht, hl, hoelQ_of_V hφ hH, ?_⟩
  rcases le_total ‖c2 - c3‖ ‖c3 - c1‖ with a | a
  · rcases le_total ‖c2 - c3‖ ‖c1 - c2‖ with b | b
    · exact Or.inl (shapePt_of_rel R hφ hN one_ne_zero hx' hy' a b h1 h2 h3)
    · exact Or.inr (Or.inr (shapePt_of_rel R.cyc.cyc hφ (by rw [NN_cyc, NN_cyc]; exact hN) hy' one_ne_zero hx' b (b.trans a) h3 h1 h2))
  · rcases le_total ‖c3 - c1‖ ‖c1 - c2‖ with b | b
    · exact Or.inr (Or.inl (shapePt_of_rel R.cyc hφ (by rw [NN_cyc]; exact hN) hx' hy' one_ne_zero b a h2 h3 h1))
    · exact Or.inr (Or.inr (shapePt_of_rel R.cyc.cyc hφ (by rw [NN_cyc, NN_cyc]; exact hN) hy' one_ne_zero hx' (b.trans a) b h3 h1 h2))

end K40W

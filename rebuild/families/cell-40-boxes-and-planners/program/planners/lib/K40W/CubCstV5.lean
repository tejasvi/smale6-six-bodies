import K40W.CubCstV4
import K40W.ClsV1

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# `K40W.CubCstV5` (k40Leaf1, 2026-12-23): both records of a chart from the constants of a mass box

* `MR2.Ok.vl`: the registers of `massG` hold the values of the free numbers;
* `cub2`: the record `MB2` of the chart `c`; **`cub2_ok`**: `PT.T2c.InB2` with powers of two as factors;
* `cub1`: the record `MB1` of test T1 from the same constants (no inverse, no product more than needed); **`cub1_ok`**: `CubOk`;
* `gLow`, `hnum`: a lower bound of `t + 1 / t` and the numbers of the Hoelder test from the box; **`hnum_ok`**, **`gLow_ok`**.
-/

namespace K40W.Flt

open PT PT.L35 K40W RGC.K40B.Curve K40F K40COV

theorem MR2.Ok.vl {P : Type} {μ : P → ℕ → ℂ} {R : MR2} {v : MW} (O : R.Ok μ v) : R.Vl μ v.x v.y v.w2 v.w3 v.z2 v.z3 v.A2 v.A3 (v.r1 ^ 3) (v.r2 ^ 3) (v.r3 ^ 3) := by
  obtain ⟨⟨h1, h2, h3, nx, ny, n2, n3⟩, hw2, hw3, hj2, hj3, hA2, hA3, hi2, hi3, hz2, hz3, hu2, hu3, ha1, ha2, ha3, hl1, hl2, hl3, hv1, hv2, hv3, hn2, hn3, hq12, hq13, hq21, hq23, hq31, hq32, hc12, hc13, hc21, hc23, hc31, hc32, hA23, he2, he3, hf23, hf32⟩ := O
  have a2 : v.A2 ≠ 0 := by unfold MW.A2; positivity
  have a3 : v.A3 ≠ 0 := by unfold MW.A3; positivity
  constructor <;> first | assumption | (unfold MW.z2; field_simp) | (unfold MW.z3; field_simp)

/-- the factor of a group as a real number -/
noncomputable def pw (q : ℕ) : ℝ := 2 ^ q / 2 ^ 30
theorem pw_pos (q : ℕ) : 0 < pw q := by unfold pw; positivity
theorem pw_c (q : ℕ) : ((pw q : ℝ) : ℂ) = 2 ^ q / 2 ^ 30 := by unfold pw; push_cast; rfl

theorem pw_w {qw qa qt qP qD : ℕ} (h : qw + (qa + 30) = qt + (qP + qD)) : pw qt * (pw qP * pw qD / pw qa) = pw qw := by
  have e : (2 : ℝ) ^ qw * (2 ^ qa * 2 ^ 30) = 2 ^ qt * (2 ^ qP * 2 ^ qD) := by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, h]
  have p : (2 : ℝ) ^ qa ≠ 0 := by positivity
  unfold pw
  field_simp
  field_simp at e
  linarith

section Prg

variable {A : Type}

/-- the record of T2 for the chart `c` -/
def cub2 (c : Fin 6) (H : HNum) (R : MR2) (K : T2c.MB2 → Option A) : Option A := cub2G H (sP1 c R) (sP2 c R) (sP3 c R) (sD0 c R) (sD1 c R) (sap c R) (saq c R) (saj c R) (slp c R) (slq c R) (slj c R) (snp c R) (snq c R) (snj c R) (sCp c R) (sEp c R) (sWp c R) (sCq c R) (sEq c R) (sWq c R) (sCj c R) (sEj c R) (sWj c R) K

theorem cub2_ok {c : Fin 6} {H : HNum} {R : MR2} {K : T2c.MB2 → Option A} {r : A} (h : cub2 c H R K = some r) : ∃ (M : T2c.MB2) (κ : T2c.Scl), K M = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo L35.y (μ p)) → ∀ (v : MW) (S N g : ℝ), R.Ok μ v → H.Ok S N g → ∀ p,
      T2c.InB2 M (μ p) (ccOf c v.x v.y v.w2 v.w3 v.z2 v.z3 v.A2 v.A3) (oI c * oP c (v.r1 ^ 3) (v.r2 ^ 3) (v.r3 ^ 3)) (oI c * oQ c (v.r1 ^ 3) (v.r2 ^ 3) (v.r3 ^ 3)) (oI c * oJ c (v.r1 ^ 3) (v.r2 ^ 3) (v.r3 ^ 3)) κ S N g := by
  unfold cub2 at h
  obtain ⟨M, qP, qD, qa, ql, qn, qtp, qtq, qtj, qwp, qwq, qwj, hK, sc, HR⟩ := cub2G_ok h
  obtain ⟨⟨s1, s2, s3, s4, s5, s6⟩, w1, w2, w3, b1, b2p, b2q, b2j⟩ := sc
  refine ⟨M, ⟨pw qP, pw qD, pw qa, pw ql, pw qn, pw qtp, pw qtq, pw qtj⟩, hK, fun μ hμ v S N g O HH p => ?_⟩
  have V := O.vl
  have G := O.good
  have a2 := V.nA2; have a3 := V.nA3
  have r := HR μ hμ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (sP1_ok hμ V c) (sP2_ok hμ V c) (sP3_ok hμ V c) (sD0_ok hμ V c) (sD1_ok hμ V c) (sap_ok hμ V c) (saq_ok hμ V c) (saj_ok hμ V c) (slp_ok hμ V c) (slq_ok hμ V c) (slj_ok hμ V c) (snp_ok hμ V c) (snq_ok hμ V c) (snj_ok hμ V c) (sCp_ok hμ V c) (sEp_ok hμ V c) (sWp_ok hμ V c) (sCq_ok hμ V c) (sEq_ok hμ V c) (sWq_ok hμ V c) (sCj_ok hμ V c) (sEj_ok hμ V c) (sWj_ok hμ V c) p
  obtain ⟨C, hC⟩ : ∃ C, C = ccOf c v.x v.y v.w2 v.w3 v.z2 v.z3 v.A2 v.A3 := ⟨_, rfl⟩
  rw [← hC] at r ⊢
  have one1 : (1 : ℂ) ≠ 0 := one_ne_zero
  have nA : C.Ap ≠ 0 ∧ C.Aq ≠ 0 ∧ C.Aj ≠ 0 := by
    rw [hC]; fin_cases c <;> exact ⟨by assumption, by assumption, by assumption⟩
  have nM : C.M ≠ 0 := by rw [hC]; exact mul_ne_zero G.nx G.ny
  -- the exponents
  have E (q : ℕ) : (0 : ℝ) < 2 ^ q := by positivity
  have hb2 {qt b : ℕ} (e : 2 * (qt + ql) + 3 * qn + b = 310) : (2 : ℝ) ^ 100 = pw qt ^ 2 * pw ql ^ 2 * pw qn ^ 3 * 2 ^ b := by
    have e1 : (2 : ℝ) ^ 310 = (2 ^ qt) ^ 2 * (2 ^ ql) ^ 2 * (2 ^ qn) ^ 3 * 2 ^ b := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← e]; congr 1; ring
    have e2 : pw qt ^ 2 * pw ql ^ 2 * pw qn ^ 3 * 2 ^ b = (2 ^ qt) ^ 2 * (2 ^ ql) ^ 2 * (2 ^ qn) ^ 3 * 2 ^ b / 2 ^ 210 := by unfold pw; ring
    rw [e2, ← e1, eq_div_iff (by positivity), ← pow_add]
  have hb1 : pw qP * pw qD * 2 ^ 40 = pw qa * pw ql * 2 ^ M.b1 := by
    have e1 : (2 : ℝ) ^ qa * 2 ^ ql * 2 ^ M.b1 = 2 ^ qP * 2 ^ qD * 2 ^ 40 := by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, b1]
    have e2 : pw qa * pw ql * 2 ^ M.b1 = 2 ^ qa * 2 ^ ql * 2 ^ M.b1 / 2 ^ 60 := by unfold pw; ring
    have e3 : pw qP * pw qD * 2 ^ 40 = 2 ^ qP * 2 ^ qD * 2 ^ 40 / 2 ^ 60 := by unfold pw; ring
    rw [e2, e3, e1]
  refine ⟨⟨⟨pw_pos _, pw_pos _, pw_pos _, pw_pos _⟩, pw_pos _, pw_pos _, pw_pos _, pw_pos _⟩, ⟨nM, nA⟩, ?_, by rw [s1]; exact HH.S0, by rw [s2]; exact HH.K0, by rw [s3]; exact HH.K1, by rw [s4]; exact HH.M0, by rw [s5]; exact HH.M1,
    by rw [s6]; exact HH.P0, hb1, hb2 b2p, hb2 b2q, hb2 b2j⟩
  have c1 : ((pw qtp : ℝ) : ℂ) * (((pw qP : ℝ) : ℂ) * ((pw qD : ℝ) : ℂ) / ((pw qa : ℝ) : ℂ)) = 2 ^ qwp / 2 ^ 30 := by rw [← pw_c, ← pw_w w1]; push_cast; ring
  have c2 : ((pw qtq : ℝ) : ℂ) * (((pw qP : ℝ) : ℂ) * ((pw qD : ℝ) : ℂ) / ((pw qa : ℝ) : ℂ)) = 2 ^ qwq / 2 ^ 30 := by rw [← pw_c, ← pw_w w2]; push_cast; ring
  have c3 : ((pw qtj : ℝ) : ℂ) * (((pw qP : ℝ) : ℂ) * ((pw qD : ℝ) : ℂ) / ((pw qa : ℝ) : ℂ)) = 2 ^ qwj / 2 ^ 30 := by rw [← pw_c, ← pw_w w3]; push_cast; ring
  rw [mul_neg, mul_neg] at r
  dsimp only
  rw [c1, c2, c3]
  simp only [pw_c]
  exact r

/-! ## the record of T1 from the same constants -/

/-- the record `MB1` from its registers: minus the weights, `1 / wJ`, `1 / wP`, `Q1 .. Q6` -/
def cub1G (lc1 lc2 ys : ℕ) (wp wq iJ iP q1 q2 q3 q4 q5 q6 : FR) (K : T1b.MB1 → Option A) : Option A :=
  mulF (ngF wp) iJ fun g0 => mulF (ngF wq) iJ fun g1 => toR 30 g0 fun G0 => toR 30 g1 fun G1 =>
  frc (mn (mn (mn q1.q q2.q) (mn q3.q q4.q)) (mn q5.q q6.q)) fun q => toR q q1 fun Q1 => toR q q2 fun Q2 => toR q q3 fun Q3 => toR q q4 fun Q4 => toR q q5 fun Q5 => toR q q6 fun Q6 =>
  mulF wq iP fun ka => rghF ka fun k1 k2 d =>
    K ⟨G0.a, G0.b, G0.m, G1.a, G1.b, G1.m, Q1.a, Q1.b, Q1.m, Q2.a, Q2.b, Q2.m, Q3.a, Q3.b, Q3.m, Q4.a, Q4.b, Q4.m, Q5.a, Q5.b, Q5.m, Q6.a, Q6.b, Q6.m, lc1, lc2, ys, k1, k2, d⟩

theorem cub1G_ok {lc1 lc2 ys : ℕ} {wp wq iJ iP q1 q2 q3 q4 q5 q6 : FR} {K : T1b.MB1 → Option A} {r : A} (h : cub1G lc1 lc2 ys wp wq iJ iP q1 q2 q3 q4 q5 q6 K = some r) :
    ∃ (M : T1b.MB1) (s : ℂ), K M = some r ∧ M.lc1 = lc1 ∧ M.lc2 = lc2 ∧ s ≠ 0 ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo L35.y (μ p)) → ∀ fwp fwq fiJ fiP f1 f2 f3 f4 f5 f6 : P → ℂ, HolF μ wp fwp → HolF μ wq fwq → HolF μ iJ fiJ → HolF μ iP fiP →
      HolF μ q1 f1 → HolF μ q2 f2 → HolF μ q3 f3 → HolF μ q4 f4 → HolF μ q5 f5 → HolF μ q6 f6 → ∀ p,
        T1b.InB M (μ p) (-fwp p * fiJ p) (-fwq p * fiJ p) (s * f1 p) (s * f2 p) (s * f3 p) (s * f4 p) (s * f5 p) (s * f6 p) ∧
        ‖fwq p * fiP p * 2 ^ 10 - ((((M.kc1 : ℤ) - 65536 : ℤ) : ℂ) + (((M.kc2 : ℤ) - 65536 : ℤ) : ℂ) * Complex.I)‖ ≤ M.dk := by
  unfold cub1G at h
  obtain ⟨g0, h, H3⟩ := mulF_ok h
  obtain ⟨g1, h, H5⟩ := mulF_ok h
  obtain ⟨G0, h, e0, H6⟩ := toR_ok h
  obtain ⟨G1, h, e1, H7⟩ := toR_ok h
  obtain ⟨q, hq⟩ : ∃ q, q = mn (mn (mn q1.q q2.q) (mn q3.q q4.q)) (mn q5.q q6.q) := ⟨_, rfl⟩
  rw [← hq, frc_eq] at h
  obtain ⟨Q1, h, g1', L1⟩ := toR_ok h
  obtain ⟨Q2, h, g2, L2⟩ := toR_ok h
  obtain ⟨Q3, h, g3, L3⟩ := toR_ok h
  obtain ⟨Q4, h, g4, L4⟩ := toR_ok h
  obtain ⟨Q5, h, g5, L5⟩ := toR_ok h
  obtain ⟨Q6, h, g6, L6⟩ := toR_ok h
  obtain ⟨ka, h, N2⟩ := mulF_ok h
  obtain ⟨k1, k2, d, h, N3⟩ := rghF_ok h
  have h2 : (2 : ℂ) ^ 30 ≠ 0 := pow_ne_zero _ two_ne_zero
  refine ⟨_, 2 ^ q / 2 ^ 30, h, rfl, rfl, div_ne_zero (pow_ne_zero _ two_ne_zero) h2, fun μ hμ fwp fwq fiJ fiP f1 f2 f3 f4 f5 f6 swp swq siJ siP s1 s2 s3 s4 s5 s6 p => ?_⟩
  have t6 := (H6 _ hμ _ (H3 _ hμ _ _ (ngF_ok hμ swp) siJ)) p
  have t7 := (H7 _ hμ _ (H5 _ hμ _ _ (ngF_ok hμ swq) siJ)) p
  have v1 := (L1 _ hμ _ s1).at30 p
  have v2 := (L2 _ hμ _ s2).at30 p
  have v3 := (L3 _ hμ _ s3).at30 p
  have v4 := (L4 _ hμ _ s4).at30 p
  have v5 := (L5 _ hμ _ s5).at30 p
  have v6 := (L6 _ hμ _ s6).at30 p
  have u2 := N3 _ hμ _ (N2 _ hμ _ _ swq siP) p
  rw [e0] at t6; rw [e1] at t7
  rw [g1'] at v1; rw [g2] at v2; rw [g3] at v3; rw [g4] at v4; rw [g5] at v5; rw [g6] at v6
  exact ⟨⟨t6.1, t7.1, v1.1, v2.1, v3.1, v4.1, v5.1, v6.1, t7.2, v1.2, v2.2, v3.2, v4.2, v5.2, v6.2⟩, u2⟩

/-- the record of T1 for the chart `c` -/
def cub1 (c : Fin 6) (lc1 lc2 ys : ℕ) (R : MR2) (K : T1b.MB1 → Option A) : Option A :=
  cub1G lc1 lc2 ys (oP c oneF R.w2 R.w3) (oQ c oneF R.w2 R.w3) (oJ c oneF R.j2 R.j3) (oP c oneF R.j2 R.j3) (sQ1 c R) (sQ2 c R) (sQ3 c R) (sQ4 c R) (sQ5 c R) (sQ6 c R) K

theorem oP_inv (c : Fin 6) (a b : ℂ) : oP c 1 a⁻¹ b⁻¹ = (oP c 1 a b)⁻¹ := by fin_cases c <;> first | rfl | exact inv_one.symm
theorem oJ_inv (c : Fin 6) (a b : ℂ) : oJ c 1 a⁻¹ b⁻¹ = (oJ c 1 a b)⁻¹ := by fin_cases c <;> first | rfl | exact inv_one.symm

/-- **the record of T1** as in `K40W.CubCstV2` -/
theorem cub1_ok {c : Fin 6} {lc1 lc2 ys : ℕ} {R : MR2} {K : T1b.MB1 → Option A} {r : A} (h : cub1 c lc1 lc2 ys R K = some r) : ∃ (M : T1b.MB1) (s : ℂ), K M = some r ∧ M.lc1 = lc1 ∧ M.lc2 = lc2 ∧ s ≠ 0 ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo L35.y (μ p)) → ∀ v : MW, R.Ok μ v → ∀ p, CubOk c M s (μ p) v.A2 v.A3 v.w2 v.w3 (v.r1 ^ 3) (v.r2 ^ 3) (v.r3 ^ 3) := by
  unfold cub1 at h
  obtain ⟨M, s, hK, l1, l2, hs, H⟩ := cub1G_ok h
  refine ⟨M, s, hK, l1, l2, hs, fun μ hμ v O p => ?_⟩
  have V := O.vl
  have o1 := oneF_ok hμ
  obtain ⟨g1, g4⟩ := H _ hμ _ _ _ _ _ _ _ _ _ _ (oP_hol c o1 O.hw2 O.hw3) (oQ_hol c o1 O.hw2 O.hw3) (oJ_hol c o1 O.hj2 O.hj3) (oP_hol c o1 O.hj2 O.hj3) (sQ1_ok hμ V c) (sQ2_ok hμ V c) (sQ3_ok hμ V c) (sQ4_ok hμ V c)
    (sQ5_ok hμ V c) (sQ6_ok hμ V c) p
  have n2 := O.good.n2
  have n3 := O.good.n3
  have one1 : (1 : ℂ) ≠ 0 := one_ne_zero
  have nJ : wJ c v.w2 v.w3 ≠ 0 := by fin_cases c <;> assumption
  have nP : wP c v.w2 v.w3 ≠ 0 := by fin_cases c <;> assumption
  rw [oP_inv, ← oP_w, ← oQ_w] at g4
  rw [oJ_inv, ← oP_w, ← oQ_w, ← oJ_w] at g1
  refine ⟨g1, nJ, nP, fun κ hκ => ?_⟩
  have e : κ = wQ c v.w2 v.w3 * (wP c v.w2 v.w3)⁻¹ := by rw [← hκ]; field_simp
  rw [e]; exact g4

end Prg

end K40W.Flt

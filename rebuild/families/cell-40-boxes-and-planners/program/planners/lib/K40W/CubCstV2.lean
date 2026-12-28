import K40W.CubCstV1
import K40W.TwoV1
import PT.T1bs

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# `K40W.CubCstV2` (k40Leaf1, 2026-12-23): the record `MB1` of the evaluation `ev1` from the registers of a mass box

* `oPf, oQf, oJf`: a register chosen by the chart (as `oP, oQ, oJ`); `to30`: six registers at one common scale;
* `cubF c lc1 lc2 w R`: `MB1` for the chart `c` and the rough value `(lc1 - 8192, lc2 - 8192) / 2 ^ 10` of the cube root `L`;
* **`cubF_ok`**: at every point: `PT.T1b.InB` with `G0 = - wP / wJ`, `G1 = - wQ / wJ`, `Q_k = s * (products of α and A)` with ONE factor `s ≠ 0` for the box, and the rough value of `κ`.
-/

namespace K40W.Flt

open PT PT.L35 K40W RGC.K40B.Curve

section Sel

variable {P : Type} {μ : P → ℕ → ℂ}

theorem oP_hol (c : Fin 6) {x1 x2 x3 : FR} {f1 f2 f3 : P → ℂ} (h1 : HolF μ x1 f1) (h2 : HolF μ x2 f2) (h3 : HolF μ x3 f3) : HolF μ (oP c x1 x2 x3) (fun p => oP c (f1 p) (f2 p) (f3 p)) := by
  fin_cases c <;> assumption
theorem oQ_hol (c : Fin 6) {x1 x2 x3 : FR} {f1 f2 f3 : P → ℂ} (h1 : HolF μ x1 f1) (h2 : HolF μ x2 f2) (h3 : HolF μ x3 f3) : HolF μ (oQ c x1 x2 x3) (fun p => oQ c (f1 p) (f2 p) (f3 p)) := by
  fin_cases c <;> assumption
theorem oJ_hol (c : Fin 6) {x1 x2 x3 : FR} {f1 f2 f3 : P → ℂ} (h1 : HolF μ x1 f1) (h2 : HolF μ x2 f2) (h3 : HolF μ x3 f3) : HolF μ (oJ c x1 x2 x3) (fun p => oJ c (f1 p) (f2 p) (f3 p)) := by
  fin_cases c <;> assumption

theorem oP_mulA (c : Fin 6) (r1 r2 r3 A2 A3 : ℂ) : oP c r1 (A2 * r2) (A3 * r3) = oP c r1 r2 r3 * oP c 1 A2 A3 := by
  fin_cases c
  · exact (mul_one r1).symm
  · exact (mul_one r1).symm
  · exact mul_comm A2 r2
  · exact mul_comm A2 r2
  · exact mul_comm A3 r3
  · exact mul_comm A3 r3
theorem oQ_mulA (c : Fin 6) (r1 r2 r3 A2 A3 : ℂ) : oQ c r1 (A2 * r2) (A3 * r3) = oQ c r1 r2 r3 * oQ c 1 A2 A3 := by
  fin_cases c
  · exact mul_comm A3 r3
  · exact mul_comm A2 r2
  · exact (mul_one r1).symm
  · exact mul_comm A3 r3
  · exact mul_comm A2 r2
  · exact (mul_one r1).symm
theorem oJ_mulA (c : Fin 6) (r1 r2 r3 A2 A3 : ℂ) : oJ c r1 (A2 * r2) (A3 * r3) = oJ c r1 r2 r3 * oJ c 1 A2 A3 := by
  fin_cases c
  · exact mul_comm A2 r2
  · exact mul_comm A3 r3
  · exact mul_comm A3 r3
  · exact (mul_one r1).symm
  · exact (mul_one r1).symm
  · exact mul_comm A2 r2

/-- the same digits read at the scale 30: the value times `2 ^ q / 2 ^ 30` -/
theorem HolF.at30 {x : FR} {f : P → ℂ} (h : HolF μ x f) : ∀ p, Rg y (μ p) 1 30 x.a x.b x.m (2 ^ x.q / 2 ^ 30 * f p) ∧ Nat.land x.m WM = 0 := fun p =>
  ⟨(h p).1.cast (by have : (2 : ℂ) ^ 30 ≠ 0 := pow_ne_zero _ two_ne_zero; field_simp), (h p).2⟩

end Sel

section Prg

variable {A : Type}

/-- the smaller number -/
def mn (a b : ℕ) : ℕ := bsel (Nat.ble a b) a b

/-- the record of the evaluation `ev1` from the registers in the order of the chart -/
def cubG (lc1 lc2 ys : ℕ) (wp wq wj Ap Aq Aj gp gq gj : FR) (K : T1b.MB1 → Option A) : Option A :=
  invF wj fun iJ => subF zeF wp fun np => mulF np iJ fun g0 => subF zeF wq fun nq => mulF nq iJ fun g1 => toF 30 g0 fun G0 => toF 30 g1 fun G1 =>
  mulF gp Aj fun q1 => mulF gp Aq fun q2 => mulF gq Ap fun q3 => mulF gq Aj fun q4 => mulF gj Aq fun q5 => mulF gj Ap fun q6 =>
  frc (mn (mn (mn q1.q q2.q) (mn q3.q q4.q)) (mn q5.q q6.q)) fun q => toF q q1 fun Q1 => toF q q2 fun Q2 => toF q q3 fun Q3 => toF q q4 fun Q4 => toF q q5 fun Q5 => toF q q6 fun Q6 =>
  invF wp fun iP => mulF wq iP fun ka => rghF ka fun k1 k2 d =>
    K ⟨G0.a, G0.b, G0.m, G1.a, G1.b, G1.m, Q1.a, Q1.b, Q1.m, Q2.a, Q2.b, Q2.m, Q3.a, Q3.b, Q3.m, Q4.a, Q4.b, Q4.m, Q5.a, Q5.b, Q5.m, Q6.a, Q6.b, Q6.m, lc1, lc2, ys, k1, k2, d⟩

/-- the record of the evaluation `ev1` -/
def cubF (c : Fin 6) (lc1 lc2 ys : ℕ) (w : FR) (R : MR) (K : T1b.MB1 → Option A) : Option A :=
  fcF (oP c oneF w R.w3) fun wp => fcF (oQ c oneF w R.w3) fun wq => fcF (oJ c oneF w R.w3) fun wj =>
  fcF (oP c oneF R.A2 R.A3) fun Ap => fcF (oQ c oneF R.A2 R.A3) fun Aq => fcF (oJ c oneF R.A2 R.A3) fun Aj =>
  fcF (oP c R.l1 R.g2 R.g3) fun gp => fcF (oQ c R.l1 R.g2 R.g3) fun gq => fcF (oJ c R.l1 R.g2 R.g3) fun gj => cubG lc1 lc2 ys wp wq wj Ap Aq Aj gp gq gj K

/-- the same with free registers -/
theorem cubG_ok {lc1 lc2 ys : ℕ} {wp wq wj Ap Aq Aj gp gq gj : FR} {K : T1b.MB1 → Option A} {r : A} (h : cubG lc1 lc2 ys wp wq wj Ap Aq Aj gp gq gj K = some r) :
    ∃ (M : T1b.MB1) (s : ℂ), K M = some r ∧ M.lc1 = lc1 ∧ M.lc2 = lc2 ∧ s ≠ 0 ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ fwp fwq fwj fAp fAq fAj fgp fgq fgj : P → ℂ, HolF μ wp fwp → HolF μ wq fwq → HolF μ wj fwj → HolF μ Ap fAp → HolF μ Aq fAq → HolF μ Aj fAj →
      HolF μ gp fgp → HolF μ gq fgq → HolF μ gj fgj → ∀ p,
        T1b.InB M (μ p) (-fwp p * (fwj p)⁻¹) (-fwq p * (fwj p)⁻¹) (s * (fgp p * fAj p)) (s * (fgp p * fAq p)) (s * (fgq p * fAp p)) (s * (fgq p * fAj p)) (s * (fgj p * fAq p)) (s * (fgj p * fAp p)) ∧
        fwj p ≠ 0 ∧ fwp p ≠ 0 ∧ ‖fwq p * (fwp p)⁻¹ * 2 ^ 10 - ((((M.kc1 : ℤ) - 65536 : ℤ) : ℂ) + (((M.kc2 : ℤ) - 65536 : ℤ) : ℂ) * Complex.I)‖ ≤ M.dk := by
  unfold cubG at h
  obtain ⟨iJ, h, H1⟩ := invF_ok h
  obtain ⟨np, h, H2⟩ := subF_ok h
  obtain ⟨g0, h, H3⟩ := mulF_ok h
  obtain ⟨nq, h, H4⟩ := subF_ok h
  obtain ⟨g1, h, H5⟩ := mulF_ok h
  obtain ⟨G0, h, e0, H6⟩ := toF_ok h
  obtain ⟨G1, h, e1, H7⟩ := toF_ok h
  obtain ⟨q1, h, K1⟩ := mulF_ok h
  obtain ⟨q2, h, K2⟩ := mulF_ok h
  obtain ⟨q3, h, K3⟩ := mulF_ok h
  obtain ⟨q4, h, K4⟩ := mulF_ok h
  obtain ⟨q5, h, K5⟩ := mulF_ok h
  obtain ⟨q6, h, K6⟩ := mulF_ok h
  rw [frc_eq] at h
  obtain ⟨q, hq⟩ : ∃ q, q = mn (mn (mn q1.q q2.q) (mn q3.q q4.q)) (mn q5.q q6.q) := ⟨_, rfl⟩
  rw [← hq] at h
  obtain ⟨Q1, h, f1, L1⟩ := toF_ok h
  obtain ⟨Q2, h, f2, L2⟩ := toF_ok h
  obtain ⟨Q3, h, f3, L3⟩ := toF_ok h
  obtain ⟨Q4, h, f4, L4⟩ := toF_ok h
  obtain ⟨Q5, h, f5, L5⟩ := toF_ok h
  obtain ⟨Q6, h, f6, L6⟩ := toF_ok h
  obtain ⟨iP, h, N1⟩ := invF_ok h
  obtain ⟨ka, h, N2⟩ := mulF_ok h
  obtain ⟨k1, k2, d, h, N3⟩ := rghF_ok h
  have h2 : (2 : ℂ) ^ 30 ≠ 0 := pow_ne_zero _ two_ne_zero
  refine ⟨_, 2 ^ q / 2 ^ 30, h, rfl, rfl, div_ne_zero (pow_ne_zero _ two_ne_zero) h2, fun μ hμ fwp fwq fwj fAp fAq fAj fgp fgq fgj swp swq swj sAp sAq sAj sgp sgq sgj p => ?_⟩
  obtain ⟨n1, t1⟩ := H1 _ hμ _ swj
  have t3 := H3 _ hμ _ _ (H2 _ hμ _ _ (zeF_ok hμ) swp) t1
  have t5 := H5 _ hμ _ _ (H4 _ hμ _ _ (zeF_ok hμ) swq) t1
  have t6 := (H6 _ hμ _ t3) p
  have t7 := (H7 _ hμ _ t5) p
  have v1 := (L1 _ hμ _ (K1 _ hμ _ _ sgp sAj)).at30 p
  have v2 := (L2 _ hμ _ (K2 _ hμ _ _ sgp sAq)).at30 p
  have v3 := (L3 _ hμ _ (K3 _ hμ _ _ sgq sAp)).at30 p
  have v4 := (L4 _ hμ _ (K4 _ hμ _ _ sgq sAj)).at30 p
  have v5 := (L5 _ hμ _ (K5 _ hμ _ _ sgj sAq)).at30 p
  have v6 := (L6 _ hμ _ (K6 _ hμ _ _ sgj sAp)).at30 p
  obtain ⟨n2, u1⟩ := N1 _ hμ _ swp
  have u2 := N3 _ hμ _ (N2 _ hμ _ _ swq u1) p
  rw [e0] at t6; rw [e1] at t7
  rw [f1] at v1; rw [f2] at v2; rw [f3] at v3; rw [f4] at v4; rw [f5] at v5; rw [f6] at v6
  refine ⟨⟨?_, ?_, v1.1, v2.1, v3.1, v4.1, v5.1, v6.1, t7.2, v1.2, v2.2, v3.2, v4.2, v5.2, v6.2⟩, n1 p, n2 p, u2⟩
  · rw [neg_eq_zero_sub]; exact t6.1
  · rw [neg_eq_zero_sub]; exact t7.1

/-- **what the record satisfies** for one chart, at one point of the parameters `(π p)` -/
structure CubOk (c : Fin 6) (M : T1b.MB1) (s : ℂ) (μ : ℕ → ℂ) (A2 A3 w2 w3 α1 α2 α3 : ℂ) : Prop where
  inB : T1b.InB M μ (-wP c w2 w3 * (wJ c w2 w3)⁻¹) (-wQ c w2 w3 * (wJ c w2 w3)⁻¹) (s * (oP c α1 α2 α3 * oP c 1 A2 A3 * oJ c 1 A2 A3)) (s * (oP c α1 α2 α3 * oP c 1 A2 A3 * oQ c 1 A2 A3))
    (s * (oQ c α1 α2 α3 * oQ c 1 A2 A3 * oP c 1 A2 A3)) (s * (oQ c α1 α2 α3 * oQ c 1 A2 A3 * oJ c 1 A2 A3)) (s * (oJ c α1 α2 α3 * oJ c 1 A2 A3 * oQ c 1 A2 A3)) (s * (oJ c α1 α2 α3 * oJ c 1 A2 A3 * oP c 1 A2 A3))
  wJ_ne : wJ c w2 w3 ≠ 0
  wP_ne : wP c w2 w3 ≠ 0
  kap : ∀ κ : ℂ, wP c w2 w3 * κ = wQ c w2 w3 → ‖κ * 2 ^ 10 - ((((M.kc1 : ℤ) - 65536 : ℤ) : ℂ) + (((M.kc2 : ℤ) - 65536 : ℤ) : ℂ) * Complex.I)‖ ≤ M.dk

theorem cubF_ok {c : Fin 6} {lc1 lc2 ys : ℕ} {w : FR} {R : MR} {K : T1b.MB1 → Option A} {r : A} (h : cubF c lc1 lc2 ys w R K = some r) : ∃ (M : T1b.MB1) (s : ℂ), K M = some r ∧ M.lc1 = lc1 ∧ M.lc2 = lc2 ∧ s ≠ 0 ∧
    ∀ {P : Type} (π : P → Pnt) (X Y : P → ℝ) (w2 w3 r1 r2 r3 : P → ℂ), HolF (fun p => (π p).mu) w w2 → R.Ok (fun p => (π p).mu) X Y w2 w3 r1 r2 r3 →
      ∀ p, CubOk c M s (π p).mu (((X p ^ 2 : ℝ) : ℂ) ^ 2 / w2 p ^ 2) (((Y p ^ 2 : ℝ) : ℂ) ^ 2 / w3 p ^ 2) (w2 p) (w3 p) (r1 p ^ 3) (r2 p ^ 3) (r3 p ^ 3) := by
  unfold cubF at h
  rw [fcF_eq, fcF_eq, fcF_eq, fcF_eq, fcF_eq, fcF_eq, fcF_eq, fcF_eq, fcF_eq] at h
  obtain ⟨M, s, hK, l1, l2, hs, H⟩ := cubG_ok h
  refine ⟨M, s, hK, l1, l2, hs, fun π X Y w2 w3 r1 r2 r3 hw O p => ?_⟩
  have hμ (p) : Mo L35.y (π p).mu := (π p).mo
  have o1 := oneF_ok hμ
  obtain ⟨g1, g2, g3, g4⟩ := H _ hμ _ _ _ _ _ _ _ _ _ (oP_hol c o1 hw O.hw3) (oQ_hol c o1 hw O.hw3) (oJ_hol c o1 hw O.hw3) (oP_hol c o1 O.hA2 O.hA3) (oQ_hol c o1 O.hA2 O.hA3) (oJ_hol c o1 O.hA2 O.hA3)
    (oP_hol c O.hl1 O.hg2 O.hg3) (oQ_hol c O.hl1 O.hg2 O.hg3) (oJ_hol c O.hl1 O.hg2 O.hg3) p
  -- the products in the order of the chart
  rw [oP_mulA, oQ_mulA, oJ_mulA] at g1
  refine ⟨?_, by rw [oJ_w]; exact g2, by rw [oP_w]; exact g3, fun κ hκ => ?_⟩
  · rw [oP_w, oQ_w, oJ_w]; exact g1
  · have e : κ = oQ c 1 (w2 p) (w3 p) * (oP c 1 (w2 p) (w3 p))⁻¹ := by
      rw [← oQ_w, ← hκ, oP_w]
      have := g3
      field_simp
    rw [e]; exact g4

end Prg

end K40W.Flt

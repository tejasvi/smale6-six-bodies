import FGRA833.B2T.CoreB2TV1
import FGRPN1.ECB.B2TV1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! # FGRA833.B2T.LinkB2TV1 (fgrAlphaX1, 2026-12-23; by plan): the HALF of a join for ONE certified cell of chart B2T12

From `FGRA833.B2T.core` (Krawczyk on fourteen rows with parameter discs + e3NbrT1's `ballFibreB`) to fgrPN1's cell layer `FGRPN1.ECB.B2T`:
* the branch: `M^2 = m3 x3` and the sign test `Re (M conj s) > 0` on the disc of `M` give `dlS s x3 = M / sqrt m3`, so `D1S s rho x = M^3 = D`
  (principal root `Complex.pow_cpow_nat_inv`, no per-cell branch table);
* the ten rows give `u = PhiZ s rho x` component by component; the two auxiliary rows give `E3MK.Aux` (fgrPN1's `ident10`, `ident11`);
* `Z10 rho u` then gives the chart rows (`rows_of_z10`), `T.zero`, and fgrPN1's `fwdZ` gives `Psi s r0 v0 (rho, u) = (psiZ rho, x) ∈ KZ T`;
* **`half_cell`**: `u` is the cell's branch (`ChartCell.eq_br`) and `(rho, u)` lies in the tube `EscBranch.tube (MTZ T) ∅ br`
  (= fgrVchart1's `tubeZ d` for a leaf `d` with this cell).  Standard axioms only. -/

namespace FGRA833.B2T

open PTJH RouteD PK2.RG NKTube NKTube.DC NKTube.DC10 FGRPN1.ECB.B2T

noncomputable section

/-- the chart point of a mass point as three reals -/
def rZ (ρ : Fin 3 → ℝ) : ℕ → ℝ := fun b => if b = 0 then wR ρ else if b = 1 then rhoR ρ else mu3R ρ

theorem pR_rZ (ρ : Fin 3 → ℝ) : E3SWP.BB.pR (rZ ρ) = psiZ ρ := by
  funext b
  by_cases h0 : b = 0
  · subst h0; simp [E3SWP.BB.pR, rZ, psiZ]
  by_cases h1 : b = 1
  · subst h1; simp [E3SWP.BB.pR, rZ, psiZ]
  by_cases h2 : b = 2
  · subst h2; simp [E3SWP.BB.pR, rZ, psiZ]
  · have h3 : ¬ b < 3 := by omega
    simp [E3SWP.BB.pR, rZ, psiZ, h0, h1, h2, h3]

/-- **checked root enclosure**: `0 ≤ t`, `t ^ n = A` and `(c / 2^384) ^ n ≤ A ≤ ((c + 1) / 2^384) ^ n` give `|t - c / 2^384| ≤ 1 / 2^384` -/
theorem encl_root (t A : ℝ) (n : ℕ) (hn : n ≠ 0) (ht : 0 ≤ t) (hA : t ^ n = A) (c : ℤ) (hc : 0 ≤ c)
    (h1 : ((c : ℝ) / SC) ^ n ≤ A) (h2 : A ≤ (((c : ℝ) + 1) / SC) ^ n) : |t - (c : ℝ) / SC| ≤ ((1 : ℕ) : ℝ) / SC := by
  have hS : (0 : ℝ) < SC := by exact_mod_cast SC_pos
  have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
  have hlo : 0 ≤ (c : ℝ) / SC := div_nonneg hc' hS.le
  have hhi : 0 ≤ ((c : ℝ) + 1) / SC := div_nonneg (by linarith) hS.le
  have l : (c : ℝ) / SC ≤ t := by
    by_contra hlt
    push_neg at hlt
    have := pow_lt_pow_left₀ hlt ht hn
    linarith
  have u : t ≤ ((c : ℝ) + 1) / SC := by
    by_contra hlt
    push_neg at hlt
    have := pow_lt_pow_left₀ hlt hhi hn
    linarith
  have e : ((c : ℝ) + 1) / SC = (c : ℝ) / SC + 1 / SC := by ring
  rw [abs_le, Nat.cast_one]
  constructor
  · have : (0 : ℝ) < 1 / SC := by positivity
    linarith
  · linarith

theorem rZ0 (ρ : Fin 3 → ℝ) : rZ ρ 0 = wR ρ := by simp [rZ]
theorem rZ1 (ρ : Fin 3 → ℝ) : rZ ρ 1 = rhoR ρ := by simp [rZ]
theorem rZ2 (ρ : Fin 3 → ℝ) : rZ ρ 2 = mu3R ρ := by simp [rZ]

/-- **the half for one cell of chart B2T12** -/
theorem half_cell {s r0 v0 : ℂ} {T : PTube1} (hcz : CellOKZ s r0 v0 T) (hr0 : r0 ≠ 0) (hv0 : v0 ≠ 0)
    {cc hh : ℤ × ℤ × ℤ} (hc : OKC T cc hh) (hal : T.al = 0)
    (cW : ℤ) (dW : ℕ) (cR : ℤ) (dR : ℕ) (cC : ℤ) (dC : ℕ) (K : PZ) (D : PTJH.PK)
    (hD : D.check = true) (hr : D.rows = rowsB2T) (hpd : D.pd = parD cW dW cR dR cC dC K)
    (hbox : E3SWP.BB.ballBTest T hh 384 (qOf cW cR cC) (dOf dW dR dC) D.cr D.ci D.r D.r = true)
    (sa sb : ℚ) (hs : s = ((sa : ℝ) : ℂ) + ((sb : ℝ) : ℂ) * Complex.I) (a b : ℤ) (den : ℕ) (hden : 0 < den)
    (hsa : sa = (a : ℚ) / den) (hsb : sb = (b : ℚ) / den)
    (hsg : (|a| + |b|) * ((D.r.getD 13 0 : ℕ) : ℤ) < D.cr.getD 13 0 * a + D.ci.getD 13 0 * b)
    (ρ : Fin 3 → ℝ) (hρ : MOB ρ)
    (h0 : |wR ρ - (cW : ℝ) / SC| ≤ (dW : ℝ) / SC) (h1 : |rhoR ρ - (cR : ℝ) / SC| ≤ (dR : ℝ) / SC)
    (h2 : |mu3R ρ - (cC : ℝ) / SC| ≤ (dC : ℝ) / SC)
    (u : Fin 10 → ℂ) (hu : u ∈ discs K.ctr K.radR) (hz : Z10 ρ u) :
    Psi s r0 v0 (ρ, u) ∈ KZ T ∧ u = (chartCell hcz hr0 hv0).br ρ ∧
      ((ρ, u) : (Fin 3 → ℝ) × (Fin 10 → ℂ)) ∈ C143CORNR.NK.EscBranch.tube (MTZ T) ∅ (chartCell hcz hr0 hv0).br := by
  obtain ⟨x, hTc, -, dd, mm, hm, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩ :=
    core T hc hal hcz.hN cW dW cR dR cC dC K D hD hr hpd hbox (rZ ρ) (by rw [rZ0]; exact h0) (by rw [rZ1]; exact h1)
      (by rw [rZ2]; exact h2) u hu
  rw [pR_rZ] at hTc
  have c0 : ((rZ ρ 0 : ℝ) : ℂ) = psiZ ρ 0 := by rw [rZ0, psiZ0]
  have c1 : ((rZ ρ 1 : ℝ) : ℂ) = psiZ ρ 1 := by rw [rZ1, psiZ1]
  have c2 : ((rZ ρ 2 : ℝ) : ℂ) = psiZ ρ 2 := by rw [rZ2, psiZ2]
  rw [c0] at e0 e2 e3 e4 e5 e6 e7 e8 e13
  rw [c1] at e2 e4 e13
  rw [c2] at e4 e5 e7 e13
  set p := psiZ ρ with hp
  obtain ⟨hn0, hn1, hn2⟩ := psiZ_ne hρ
  have hg : GOKZ s r0 v0 (p, x) := hcz.good _ hTc
  have hs0 : s ≠ 0 := hg.s0
  -- nonzero coordinates
  have hx3 : x 3 ≠ 0 := by
    intro h
    have k := hg.P
    simp only [h, zero_div, Complex.zero_re, lt_irrefl] at k
  have hx1 : x 1 ≠ 0 := by
    intro h
    apply hg.V.ne
    show x 1 / v0 = 0
    rw [h, zero_div]
  have hx0' : xM p x 0 ≠ 0 := by
    intro h
    apply hg.r.ne
    show xM p x 0 / r0 = 0
    rw [h, zero_div]
  have hmm : mm ≠ 0 := by
    intro h
    rw [h] at e13
    apply hx3
    rw [← e13]; ring
  have hdd : dd ≠ 0 := by rw [e12]; exact pow_ne_zero 3 hmm
  -- the coordinates of xM with a division
  set y1 := xM p x 1 with hy1d
  set y3 := xM p x 3 with hy3d
  set y4 := xM p x 4 with hy4d
  have hy1 : y1 * (p 1 ^ 4 * p 0 ^ 2) = x 1 := by
    rw [hy1d, xM1]; exact div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero 4 hn1) (pow_ne_zero 2 hn0))
  have hy3 : y3 * p 0 = x 3 * p 1 ^ 4 := by
    rw [hy3d, xM3]; exact div_mul_cancel₀ _ hn0
  have hy4 : y4 * p 0 ^ 3 = x 4 := by
    rw [hy4d, xM4]; exact div_mul_cancel₀ _ (pow_ne_zero 3 hn0)
  have hy1n : y1 ≠ 0 := by
    intro h; apply hx1; rw [← hy1, h, zero_mul]
  have hy3n : y3 ≠ 0 := by
    intro h
    have k : x 3 * p 1 ^ 4 = 0 := by rw [← hy3, h, zero_mul]
    exact (mul_ne_zero hx3 (pow_ne_zero 4 hn1)) k
  -- the mass relation `mu3^3 rho^6 w2^4 rho_2 = 1`
  have hρ2 : (0 : ℝ) < ρ 2 := by linarith [hρ.h2]
  have hq := real_q hρ
  have hq' : mu3R ρ ^ 3 * rhoR ρ ^ 6 * wR ρ ^ 4 * ρ 2 = 1 := by
    rw [hq]; show (ρ 2)⁻¹ * ρ 2 = 1; exact inv_mul_cancel₀ hρ2.ne'
  have hqC : p 2 ^ 3 * p 1 ^ 6 * p 0 ^ 4 * ((ρ 2 : ℝ) : ℂ) = 1 := by
    rw [hp, psiZ0, psiZ1, psiZ2]; exact_mod_cast hq'
  -- the branch: `dlS s (xM p x 3) = mm / sqrt (ρ 2)`, so `D1S = mm ^ 3 = dd`
  set σ : ℝ := Real.sqrt (ρ 2) with hσ
  have hσpos : 0 < σ := Real.sqrt_pos.mpr hρ2
  have hσ2 : ((σ : ℝ) : ℂ) ^ 2 = ((ρ 2 : ℝ) : ℂ) := by rw [← Complex.ofReal_pow, hσ, Real.sq_sqrt hρ2.le]
  have hσc : ((σ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσpos.ne'
  set L : ℂ := mm / ((σ : ℝ) : ℂ) with hL
  have hL2 : L ^ 2 = y3 := by
    have k : mm ^ 2 * p 0 = x 3 * p 1 ^ 4 * ((ρ 2 : ℝ) : ℂ) := by
      linear_combination (p 1 ^ 4 * ((ρ 2 : ℝ) : ℂ)) * e13 - (mm ^ 2 * p 0) * hqC
    rw [hL, div_pow, hσ2, div_eq_iff (Complex.ofReal_ne_zero.mpr hρ2.ne')]
    apply mul_right_cancel₀ hn0
    linear_combination k - ((ρ 2 : ℝ) : ℂ) * hy3
  have hsg' : 0 < mm.re * a + mm.im * b := re_lin_pos _ _ _ a b hsg mm hm
  have hre : 0 < (L / s).re := by
    have hsre : s.re = sa := by rw [hs]; simp
    have hsim : s.im = sb := by rw [hs]; simp
    have hN : 0 < Complex.normSq s := Complex.normSq_pos.mpr hs0
    have e : L / s = (mm / s) / ((σ : ℝ) : ℂ) := by rw [hL]; ring
    rw [e, Complex.div_ofReal_re, Complex.div_re, hsre, hsim]
    apply div_pos _ hσpos
    have hd : (0 : ℝ) < den := by exact_mod_cast hden
    have k : mm.re * (sa : ℝ) / Complex.normSq s + mm.im * (sb : ℝ) / Complex.normSq s =
        (mm.re * a + mm.im * b) / (den * Complex.normSq s) := by
      rw [hsa, hsb]; push_cast; field_simp
    rw [k]
    exact div_pos hsg' (mul_pos hd hN)
  have harg1 : -(Real.pi / ((2 : ℕ) : ℝ)) < (L / s).arg := by
    have := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
    have := (abs_lt.mp this).1
    norm_num; linarith
  have harg2 : (L / s).arg ≤ Real.pi / ((2 : ℕ) : ℝ) := by
    have := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
    have := (abs_lt.mp this).2
    norm_num; linarith
  have hdl : E3MK.dlS s y3 = L := by
    have e : y3 / s ^ 2 = (L / s) ^ 2 := by rw [div_pow, hL2]
    rw [E3MK.dlS, e, Complex.pow_cpow_nat_inv (by norm_num) harg1 harg2]
    field_simp
  have hD1 : E3MK.D1S s ρ (xM p x) = dd := by
    show ((E3MK.SS ρ : ℝ) : ℂ) * E3MK.dlS s (xM p x 3) ^ 3 = dd
    rw [← hy3d, hdl, e12, hL, E3MK.SS, ← hσ, Complex.ofReal_pow]
    field_simp
  -- `u = PhiZ s ρ x`
  have hPP : E3MK.psiP ρ = pM p := (pM_psiZ hρ).symm
  have hPhi : PhiZ s ρ x = u := by
    funext k
    fin_cases k
    · show xM p x 0 ^ 3 * E3MK.D1S s ρ (xM p x) = u 0
      rw [hD1, xM0]; linear_combination -e0
    · show E3MK.D1S s ρ (xM p x) = u 1
      rw [hD1]; exact e1.symm
    · show E3MK.v3 (E3MK.psiP ρ) (xM p x) * E3MK.D1S s ρ (xM p x) = u 2
      rw [hD1, hPP, E3MK.v3, E3MK.mm, pM1, xM2]; linear_combination -e2
    · show xM p x 4 / E3MK.D1S s ρ (xM p x) = u 3
      rw [hD1, ← hy4d, div_eq_iff hdd]
      apply mul_right_cancel₀ (pow_ne_zero 3 hn0)
      linear_combination hy4 - e3
    · show E3MK.psiP ρ 2 ^ 2 * xM p x 9 / (xM p x 0 ^ 2 * xM p x 3 ^ 2) = u 4
      rw [← hy3d, div_eq_iff (mul_ne_zero (pow_ne_zero 2 hx0') (pow_ne_zero 2 hy3n)), hPP, pM2, xM9, xM0]
      apply mul_right_cancel₀ (pow_ne_zero 2 hn0)
      linear_combination -(p 1 ^ 8) * e4 - u 4 * (x 0 * p 0 ^ 2 - 1) ^ 2 * (y3 * p 0 + x 3 * p 1 ^ 4) * hy3
    · show E3MK.psiP ρ 2 ^ 2 * xM p x 10 / (xM p x 0 ^ 2 * (E3MK.mm (E3MK.psiP ρ) * xM p x 1) ^ 2 * xM p x 3 ^ 2) = u 5
      have hmmP : E3MK.mm (E3MK.psiP ρ) ≠ 0 := by
        rw [hPP, E3MK.mm, pM1]
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hn1) (pow_ne_zero 2 hn0)) (mul_ne_zero (pow_ne_zero 3 hn1) (pow_ne_zero 2 hn0))
      rw [← hy1d, ← hy3d, div_eq_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx0') (pow_ne_zero 2 (mul_ne_zero hmmP hy1n)))
        (pow_ne_zero 2 hy3n)), hPP, E3MK.mm, pM2, pM1, xM10, xM0]
      apply mul_right_cancel₀ (pow_ne_zero 2 hn0)
      linear_combination -(p 1 ^ 12 * p 0 ^ 4) * e5
        - u 5 * (x 0 * p 0 ^ 2 - 1) ^ 2 * ((p 1 ^ 3 * p 0 ^ 2 * (p 1 ^ 3 * p 0 ^ 2) * y1) * (y3 * p 0) + (p 1 ^ 2 * p 0 ^ 2 * x 1) * (x 3 * p 1 ^ 4))
          * (p 1 ^ 3 * p 0 ^ 2 * (p 1 ^ 3 * p 0 ^ 2) * y1) * hy3
        - u 5 * (x 0 * p 0 ^ 2 - 1) ^ 2 * ((p 1 ^ 3 * p 0 ^ 2 * (p 1 ^ 3 * p 0 ^ 2) * y1) * (y3 * p 0) + (p 1 ^ 2 * p 0 ^ 2 * x 1) * (x 3 * p 1 ^ 4))
          * (x 3 * p 1 ^ 4) * (p 1 ^ 2 * p 0 ^ 2) * hy1
    · show xM p x 5 = u 6
      rw [xM5]; linear_combination -e6
    · show E3MK.psiP ρ 2 ^ 2 * xM p x 11 / ((E3MK.mm (E3MK.psiP ρ) * xM p x 1) ^ 2 * xM p x 3 ^ 2) = u 7
      have hmmP : E3MK.mm (E3MK.psiP ρ) ≠ 0 := by
        rw [hPP, E3MK.mm, pM1]
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hn1) (pow_ne_zero 2 hn0)) (mul_ne_zero (pow_ne_zero 3 hn1) (pow_ne_zero 2 hn0))
      rw [← hy1d, ← hy3d, div_eq_iff (mul_ne_zero (pow_ne_zero 2 (mul_ne_zero hmmP hy1n)) (pow_ne_zero 2 hy3n)), hPP, E3MK.mm, pM2, pM1,
        xM11]
      apply mul_right_cancel₀ (pow_ne_zero 2 hn0)
      linear_combination -(p 1 ^ 12 * p 0 ^ 4) * e7
        - u 7 * ((p 1 ^ 3 * p 0 ^ 2 * (p 1 ^ 3 * p 0 ^ 2) * y1) * (y3 * p 0) + (p 1 ^ 2 * p 0 ^ 2 * x 1) * (x 3 * p 1 ^ 4))
          * (p 1 ^ 3 * p 0 ^ 2 * (p 1 ^ 3 * p 0 ^ 2) * y1) * hy3
        - u 7 * ((p 1 ^ 3 * p 0 ^ 2 * (p 1 ^ 3 * p 0 ^ 2) * y1) * (y3 * p 0) + (p 1 ^ 2 * p 0 ^ 2 * x 1) * (x 3 * p 1 ^ 4))
          * (x 3 * p 1 ^ 4) * (p 1 ^ 2 * p 0 ^ 2) * hy1
    · show xM p x 5 + xM p x 4 * xM p x 6 = u 8
      rw [← hy4d, xM5, xM6]; linear_combination -e8 + p 0 ^ 2 * x 6 * hy4
    · show xM p x 7 = u 9
      rw [xM7]; exact e9.symm
  -- the two auxiliary rows
  have hA : E3MK.Aux ρ (xM p x) := by
    have r10 : row p x 10 = 0 := e10
    have r11 : row p x 11 = 0 := e11
    have i10 := ident10 (X := x) hn0 hn1 hn2
    have i11 := ident11 (X := x) hn0 hn1 hn2
    rw [r10, mul_zero, mul_one] at i10
    rw [r11, mul_zero, mul_one] at i11
    refine ⟨?_, ?_⟩
    · rw [hPP]; exact i10
    · rw [hPP]; exact i11
  have hZ : Z10 ρ (PhiZ s ρ x) := by rw [hPhi]; exact hz
  have hzero : T.zero (p, x) := (hcz.zrow _ _).mpr (rows_of_z10 hρ hg hA hZ)
  obtain ⟨-, hPsi, -⟩ := fwdZ hcz hr0 hv0 hρ hTc hzero
  rw [hPhi] at hPsi
  have hK : Psi s r0 v0 (ρ, u) ∈ KZ T := by rw [hPsi]; exact ⟨hTc, hzero⟩
  have hM : ρ ∈ MTZ T \ (∅ : Set (Fin 3 → ℝ)) := ⟨⟨hρ, T.proj hcz.ok _ hTc⟩, fun h => h⟩
  have hbr := (chartCell hcz hr0 hv0).eq_br hM hz hK
  refine ⟨hK, hbr, ?_⟩
  have hb := C143CORNR.NK.EscBranch.branch_mem (b := (chartCell hcz hr0 hv0).br) hM
  rw [← hbr] at hb
  exact hb

end

end FGRA833.B2T

#print axioms FGRA833.B2T.half_cell
#print axioms FGRA833.B2T.encl_root

import MainDefs
import LinRows
import StripDefs

set_option autoImplicit false
set_option linter.unusedVariables false

/-! # RowsMain (INPUT 32): the full proof's `K4LinRowZ`, `K4LinRowW` in units (STRIP.md, sections 0 and 8)

`row_units`: a solution of the rows of the full proof with right side `ka * m'_i * F i` is, in units, a solution of the rows of LinRows with right side
`- sum_j m'_j (F i - F j)`, and `L * sum m' al = sum m' F`.  `InUnits`: the full proof's variables are `g * aa`, `h * bb`, `P0 * xx`, `m 1 * mm`.
`units_of_main`: this holds for the core of `CoreLinkF` with `Rel` and `Strip`. -/

namespace P32L
open Smale6AllMasses.Class127Dziobek

/-! ## the rows, for any positions -/
section
variable {m : Fin 4 → ℝ} {Z W : Fin 4 → ℂ} {Pc : Fin 4 → Fin 4 → ℂ} {mm a b : Fin 4 → ℂ} {x : Fin 4 → Fin 4 → ℂ} {L P0 g h m1 : ℂ}

theorem row_units (hxs : ∀ i j, x i j = x j i) (hm : ∀ k, (m k : ℂ) = m1 * mm k) (h1 : m1 ≠ 0) (hmm : ∀ k, mm k ≠ 0)
    (hZ : ∀ i j, Z i - Z j = g * (a i - a j)) (hW : ∀ i j, W i - W j = h * (b i - b j)) (hP : ∀ i j, i ≠ j → Pc i j = P0 * x i j)
    (hgh : P0 ^ 2 * (g * h) = 1) (hM : P0 ^ 3 * L * (m1 * (mm 0 + mm 1 + mm 2 + mm 3)) = 1)
    {dz dw al be F : Fin 4 → ℂ} {ga ka : ℂ} (hka : ka ≠ 0) (hz : ∀ i, dz i = ga * g * al i) (hw : ∀ i, dw i = ga * h * be i)
    (hs : ga * g * m1 = L * ka) (hr : ∀ i, K4LinRowZ m Z W Pc dz dw i = ka * mm i * F i) :
    (∀ i, ∑ j, mm j * pr L (x i j) (a i - a j) (b i - b j) (al i - al j) (be i - be j) = -∑ j, mm j * (F i - F j)) ∧
      L * (mm 0 * al 0 + mm 1 * al 1 + mm 2 * al 2 + mm 3 * al 3) = mm 0 * F 0 + mm 1 * F 1 + mm 2 * F 2 + mm 3 * F 3 := by
  obtain ⟨t, ht⟩ : ∃ t : Fin 4 → Fin 4 → ℂ, ∀ i j, t i j = pr 0 (x i j) (a i - a j) (b i - b j) (al i - al j) (be i - be j) := ⟨_, fun _ _ => rfl⟩
  have tself : ∀ i, t i i = 0 := fun i => by rw [ht, pr_self]
  have tanti : ∀ i j, t i j = -t j i := fun i j => by rw [ht, ht, hxs j i]; unfold pr; ring
  have term : ∀ i j, (if j = i then 0 else (m i : ℂ) * (m j : ℂ) * (Pc i j ^ 3 * (dz i - dz j)
      - 3 / 2 * Pc i j ^ 5 * ((dz i - dz j) * (W i - W j) + (Z i - Z j) * (dw i - dw j)) * (Z i - Z j)))
      = m1 * mm i * (m1 * mm j) * (ga * g * P0 ^ 3) * t i j := by
    intro i j
    by_cases hij : j = i
    · subst hij; rw [ite_eq_left rfl, tself, mul_zero]
    · rw [ite_eq_right hij, hP i j (Ne.symm hij), hZ, hW, hz i, hz j, hw i, hw j, hm i, hm j, ht]; unfold pr
      linear_combination (-(3 / 2) * (m1 * mm i * (m1 * mm j)) * x i j ^ 5 * ga * g * P0 ^ 3
        * ((b i - b j) * (al i - al j) + (a i - a j) * (be i - be j)) * (a i - a j)) * hgh
  have star : ∀ i, L * (al i - m1 * P0 ^ 3 * (mm 0 * t i 0 + mm 1 * t i 1 + mm 2 * t i 2 + mm 3 * t i 3)) = F i := by
    intro i
    have e := hr i
    unfold K4LinRowZ at e
    rw [Finset.sum_congr rfl (fun j _ => term i j), Fin.sum_univ_four, hz i, hm i] at e
    apply mul_left_cancel₀ (mul_ne_zero hka (hmm i))
    linear_combination e - (mm i * (al i - m1 * P0 ^ 3 * (mm 0 * t i 0 + mm 1 * t i 1 + mm 2 * t i 2 + mm 3 * t i 3))) * hs
  have s0 := star 0; have s1 := star 1; have s2 := star 2; have s3 := star 3
  rw [tself] at s0 s1 s2 s3
  have hsum : L * (mm 0 * al 0 + mm 1 * al 1 + mm 2 * al 2 + mm 3 * al 3) = mm 0 * F 0 + mm 1 * F 1 + mm 2 * F 2 + mm 3 * F 3 := by
    linear_combination mm 0 * s0 + mm 1 * s1 + mm 2 * s2 + mm 3 * s3
      + L * (m1 * P0 ^ 3) * (mm 0 * mm 1 * tanti 0 1 + mm 0 * mm 2 * tanti 0 2 + mm 0 * mm 3 * tanti 0 3 + mm 1 * mm 2 * tanti 1 2 + mm 1 * mm 3 * tanti 1 3
        + mm 2 * mm 3 * tanti 2 3)
  refine ⟨fun i => ?_, hsum⟩
  have hp : ∀ j, pr L (x i j) (a i - a j) (b i - b j) (al i - al j) (be i - be j) = t i j - L * (al i - al j) := fun j => by rw [ht]; unfold pr; ring
  rw [Finset.sum_congr rfl (fun j _ => by rw [hp j]), Fin.sum_univ_four, Fin.sum_univ_four]
  linear_combination (-(mm 0 + mm 1 + mm 2 + mm 3)) * star i + hsum
    - (mm 0 * t i 0 + mm 1 * t i 1 + mm 2 * t i 2 + mm 3 * t i 3) * hM

/-- the two rows are the same function with the two coordinates exchanged -/
theorem rowW_swap (m : Fin 4 → ℝ) (Z W : Fin 4 → ℂ) (Pc : Fin 4 → Fin 4 → ℂ) (dz dw : Fin 4 → ℂ) (i : Fin 4) :
    K4LinRowW m Z W Pc dz dw i = K4LinRowZ m W Z Pc dw dz i := by
  unfold K4LinRowW K4LinRowZ
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : j = i
  · rw [ite_eq_left hij, ite_eq_left hij]
  · rw [ite_eq_right hij, ite_eq_right hij]; ring
end

/-! ## the full proof's variables in units -/

theorem Pt.xx_symm {K : Type*} [Field K] (p : Pt K) (i j : Fin 4) : p.xx i j = p.xx j i := by
  fin_cases i <;> fin_cases j <;> rfl

structure InUnits (p : Pt ℂ) (m : Fin 4 → ℝ) (Z W : Fin 4 → ℂ) (Pc : Fin 4 → Fin 4 → ℂ) (P0 g h : ℂ) : Prop where
  good : Good p
  m1 : (m 1 : ℂ) ≠ 0
  hm : ∀ k, (m k : ℂ) = (m 1 : ℂ) * p.mm k
  hmm : ∀ k, p.mm k ≠ 0
  hZ : ∀ i j, Z i - Z j = g * (p.aa i - p.aa j)
  hW : ∀ i j, W i - W j = h * (p.bb i - p.bb j)
  hP : ∀ i j, i ≠ j → Pc i j = P0 * p.xx i j
  hgh : P0 ^ 2 * (g * h) = 1
  hM : P0 ^ 3 * p.L * ((m 1 : ℂ) * (p.mm 0 + p.mm 1 + p.mm 2 + p.mm 3)) = 1

namespace InUnits
variable {p : Pt ℂ} {m : Fin 4 → ℝ} {Z W : Fin 4 → ℂ} {Pc : Fin 4 → Fin 4 → ℂ} {P0 g h : ℂ}

theorem g0 (U : InUnits p m Z W Pc P0 g h) : g ≠ 0 := by
  intro h0; have := U.hgh; rw [h0, zero_mul, mul_zero] at this; exact zero_ne_one this
theorem h0 (U : InUnits p m Z W Pc P0 g h) : h ≠ 0 := by
  intro h0; have := U.hgh; rw [h0, mul_zero, mul_zero] at this; exact zero_ne_one this
theorem L0 (U : InUnits p m Z W Pc P0 g h) : p.L ≠ 0 := by
  intro h0; have := U.hM; rw [h0, mul_zero, zero_mul] at this; exact zero_ne_one this

/-- **the rows of the full proof in units**: the displacement is `ga * g * al`, `ga * h * be`, right sides `kz * m' * F` and `kw * m' * F'`. -/
theorem rows (U : InUnits p m Z W Pc P0 g h) {dz dw al be F F' : Fin 4 → ℂ} {ga kz kw : ℂ} (hkz : kz ≠ 0) (hkw : kw ≠ 0)
    (hz : ∀ i, dz i = ga * g * al i) (hw : ∀ i, dw i = ga * h * be i) (hsz : ga * g * (m 1 : ℂ) = p.L * kz) (hsw : ga * h * (m 1 : ℂ) = p.L * kw)
    (hrZ : ∀ i, K4LinRowZ m Z W Pc dz dw i = kz * p.mm i * F i) (hrW : ∀ i, K4LinRowW m Z W Pc dz dw i = kw * p.mm i * F' i) :
    (∀ i, rowA p al be i = -∑ j, p.mm j * (F i - F j)) ∧ (∀ i, rowB p al be i = -∑ j, p.mm j * (F' i - F' j)) ∧
      p.L * (p.R * al 0 + al 1 + p.l2 * al 2 + p.l3 * al 3) = p.R * F 0 + F 1 + p.l2 * F 2 + p.l3 * F 3 ∧
      p.L * (p.R * be 0 + be 1 + p.l2 * be 2 + p.l3 * be 3) = p.R * F' 0 + F' 1 + p.l2 * F' 2 + p.l3 * F' 3 := by
  obtain ⟨A1, A2⟩ := row_units (Pt.xx_symm p) U.hm U.m1 U.hmm U.hZ U.hW U.hP U.hgh U.hM hkz hz hw hsz hrZ
  have hgh' : P0 ^ 2 * (h * g) = 1 := by rw [mul_comm h g]; exact U.hgh
  obtain ⟨B1, B2⟩ := row_units (Pt.xx_symm p) U.hm U.m1 U.hmm U.hW U.hZ U.hP hgh' U.hM hkw hw hz hsw (fun i => by rw [← rowW_swap]; exact hrW i)
  simp only [Pt.mm0, Pt.mm1, Pt.mm2, Pt.mm3, one_mul] at A2 B2
  exact ⟨A1, B1, A2, B2⟩
end InUnits

/-! ## the letters as complex numbers -/

/-- the position letters as complex numbers -/
noncomputable def Pt.toC (p : Pt ℝ) : Pt ℂ := ⟨p.S, p.c, p.v, p.L, p.R, p.t, p.u, p.x12, p.x13, p.x02, p.x03, p.J⟩

section
variable (p : Pt ℝ)
theorem toC_om : p.toC.om = (p.om : ℂ) := by simp only [Pt.toC, Pt.om, Pt.rho]; push_cast; ring
theorem toC_l2 : p.toC.l2 = (p.l2 : ℂ) := by simp only [Pt.toC, Pt.l2, Pt.om, Pt.rho, Pt.ve2, Pt.a13]; push_cast; ring
theorem toC_l3 : p.toC.l3 = (p.l3 : ℂ) := by simp only [Pt.toC, Pt.l3, Pt.om, Pt.rho, Pt.ue3, Pt.a12]; push_cast; ring
theorem toC_a2 : p.toC.a2 = (p.a2 : ℂ) := by simp only [Pt.toC, Pt.a2]; push_cast; ring
theorem toC_a3 : p.toC.a3 = (p.a3 : ℂ) := by simp only [Pt.toC, Pt.a3]; push_cast; ring
theorem toC_b2 : p.toC.b2 = (p.b2 : ℂ) := by simp only [Pt.toC, Pt.b2]; push_cast; ring
theorem toC_b3 : p.toC.b3 = (p.b3 : ℂ) := by simp only [Pt.toC, Pt.b3]; push_cast; ring
theorem toC_R : p.toC.R = (p.R : ℂ) := rfl
theorem toC_L : p.toC.L = (p.L : ℂ) := rfl
theorem toC_mm (k : Fin 4) : p.toC.mm k = (p.mm k : ℂ) := by
  fin_cases k
  · rfl
  · show (1 : ℂ) = ((1 : ℝ) : ℂ); rw [Complex.ofReal_one]
  · exact toC_l2 p
  · exact toC_l3 p
theorem toC_aa (k : Fin 4) : p.toC.aa k = (p.aa k : ℂ) := by
  fin_cases k
  · show (-1 : ℂ) = ((-1 : ℝ) : ℂ); push_cast; ring
  · show (0 : ℂ) = ((0 : ℝ) : ℂ); rw [Complex.ofReal_zero]
  · exact toC_a2 p
  · exact toC_a3 p
theorem toC_bb (k : Fin 4) : p.toC.bb k = (p.bb k : ℂ) := by
  fin_cases k
  · show (-1 : ℂ) = ((-1 : ℝ) : ℂ); push_cast; ring
  · show (0 : ℂ) = ((0 : ℝ) : ℂ); rw [Complex.ofReal_zero]
  · exact toC_b2 p
  · exact toC_b3 p
end

section
variable {T S c v L R l2 l3 t u x12 x13 x02 x03 J : ℝ}

/-- the letters of the strip as one point -/
def ptR (S c v L R t u x12 x13 x02 x03 J : ℝ) : Pt ℝ := ⟨S, c, v, L, R, t, u, x12, x13, x02, x03, J⟩

theorem strip_l2 (h : P32S.Strip T S c v L R l2 l3 t u x12 x13 x02 x03 J) : (ptR S c v L R t u x12 x13 x02 x03 J).l2 = l2 := h.hl2.symm
theorem strip_l3 (h : P32S.Strip T S c v L R l2 l3 t u x12 x13 x02 x03 J) : (ptR S c v L R t u x12 x13 x02 x03 J).l3 = l3 := h.hl3.symm

theorem good_of_strip (h : P32S.Strip T S c v L R l2 l3 t u x12 x13 x02 x03 J) : Good (ptR S c v L R t u x12 x13 x02 x03 J).toC := by
  have hv := h.v0
  have hu := h.u0
  have ht := h.t0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (t : ℂ) * ((x12 : ℂ) ^ 3 - (L : ℂ)) = (1 + (t : ℂ)) * (R : ℂ) * ((L : ℂ) + (x02 : ℂ) ^ 3); exact_mod_cast h.pos.E1
  · show (t : ℂ) * ((x13 : ℂ) ^ 3 - (L : ℂ)) = (1 + (t : ℂ)) * (R : ℂ) * ((L : ℂ) - (x03 : ℂ) ^ 3); exact_mod_cast h.pos.E2
  · show (J : ℂ) * (1 + (t : ℂ)) * (1 + (L : ℂ) * (((u : ℂ) + (v : ℂ)) ^ 3 * (c : ℂ) ^ 3)) = 1; exact_mod_cast h.hJ
  · show (S : ℂ) ≠ 0; exact_mod_cast h.S0
  · show (c : ℂ) ≠ 0; exact_mod_cast h.c0.ne'
  · show (u : ℂ) + (v : ℂ) ≠ 0; exact_mod_cast (add_pos hu hv).ne'
  · show (t : ℂ) ≠ 0; exact_mod_cast (show t ≠ 0 by linarith)

/-- **the core of `CoreLinkF` in units** -/
theorem units_of_main {A B m : Fin 4 → ℝ} {P : Fin 4 → Fin 4 → ℝ} {lam : ℝ} {Z W : Fin 4 → ℂ} {Pc : Fin 4 → Fin 4 → ℂ} {a b : ℂ} {s : ℝ}
    (hs : P32S.Strip T S c v L R l2 l3 t u x12 x13 x02 x03 J) (hr : P32S.Rel A B m P lam S c v L R l2 l3 t u x12 x13 x02 x03)
    (hlam : lam = 1 / (m 0 + m 1 + m 2 + m 3)) (hsym : ∀ k l, P k l = P l k) (hcore : Complex4BodyCore m Z W Pc)
    (ha : a ≠ 0) (hb : b ≠ 0) (haZ : ∀ k, a * Z k = (A k : ℂ)) (hs1 : s = 1 ∨ s = -1) (hbW : ∀ k, (s : ℂ) * b * W k = (B k : ℂ))
    (hPc : ∀ i j, i ≠ j → Pc i j = (P i j : ℂ)) :
    InUnits (ptR S c v L R t u x12 x13 x02 x03 J).toC m Z W Pc (P 0 1) (((A 1 - A 0 : ℝ) : ℂ) / a) (((B 1 - B 0 : ℝ) : ℂ) / ((s : ℂ) * b)) := by
  obtain ⟨hmp, -, hdist, -, -⟩ := hcore
  have hv := hs.v0
  have hu := hs.u0
  have sb : (s : ℂ) * b ≠ 0 := by
    refine mul_ne_zero ?_ hb
    rcases hs1 with h | h <;> rw [h] <;> norm_num
  have m1p := hmp 1
  have hA : ∀ k, A k = A 1 + (A 1 - A 0) * (ptR S c v L R t u x12 x13 x02 x03 J).aa k := by
    intro k
    fin_cases k
    · show A 0 = A 1 + (A 1 - A 0) * (-1); ring
    · show A 1 = A 1 + (A 1 - A 0) * 0; ring
    · exact hr.A2
    · exact hr.A3
  have hB : ∀ k, B k = B 1 + (B 1 - B 0) * (ptR S c v L R t u x12 x13 x02 x03 J).bb k := by
    intro k
    fin_cases k
    · show B 0 = B 1 + (B 1 - B 0) * (-1); ring
    · show B 1 = B 1 + (B 1 - B 0) * 0; ring
    · exact hr.B2
    · exact hr.B3
  have hmr : ∀ k, m k = m 1 * (ptR S c v L R t u x12 x13 x02 x03 J).mm k := by
    intro k
    fin_cases k
    · show m 0 = m 1 * R; rw [hr.m0]; ring
    · show m 1 = m 1 * 1; ring
    · show m 2 = m 1 * (ptR S c v L R t u x12 x13 x02 x03 J).l2; rw [strip_l2 hs, hr.m2]; ring
    · show m 3 = m 1 * (ptR S c v L R t u x12 x13 x02 x03 J).l3; rw [strip_l3 hs, hr.m3]; ring
  have hmm : ∀ k, (ptR S c v L R t u x12 x13 x02 x03 J).mm k ≠ 0 := by
    intro k h0
    have h1 := hmr k
    rw [h0, mul_zero] at h1
    exact (hmp k).ne' h1
  have P23 : P 2 3 = P 0 1 * (-((u + v) * c)⁻¹) := by
    have h1 := hr.P23
    have h2 : (u + v) * c ≠ 0 := mul_ne_zero (add_pos hu hv).ne' hs.c0.ne'
    apply mul_right_cancel₀ h2
    rw [h1, mul_assoc, neg_mul, inv_mul_cancel₀ h2]; ring
  have hPr : ∀ i j, i ≠ j → P i j = P 0 1 * (ptR S c v L R t u x12 x13 x02 x03 J).xx i j := by
    have key : ∀ i j, i < j → P i j = P 0 1 * (ptR S c v L R t u x12 x13 x02 x03 J).xx i j := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      · show P 0 1 = P 0 1 * 1; ring
      · show P 0 2 = P 0 1 * (-x02); rw [hr.P02]; ring
      · exact hr.P03
      · exact hr.P12
      · exact hr.P13
      · exact P23
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · rw [hsym i j, Pt.xx_symm]; exact key j i h
  have hZ : ∀ i j, Z i - Z j = ((A 1 - A 0 : ℝ) : ℂ) / a * ((ptR S c v L R t u x12 x13 x02 x03 J).toC.aa i - (ptR S c v L R t u x12 x13 x02 x03 J).toC.aa j) := by
    intro i j
    rw [toC_aa, toC_aa]
    have e1 : a * Z i - a * Z j = ((A 1 - A 0 : ℝ) : ℂ) * (((ptR S c v L R t u x12 x13 x02 x03 J).aa i : ℂ) - ((ptR S c v L R t u x12 x13 x02 x03 J).aa j : ℂ)) := by
      rw [haZ, haZ, hA i, hA j]; push_cast; ring
    field_simp; linear_combination e1
  have hW : ∀ i j, W i - W j = ((B 1 - B 0 : ℝ) : ℂ) / ((s : ℂ) * b) * ((ptR S c v L R t u x12 x13 x02 x03 J).toC.bb i - (ptR S c v L R t u x12 x13 x02 x03 J).toC.bb j) := by
    intro i j
    rw [toC_bb, toC_bb]
    have e1 : (s : ℂ) * b * W i - (s : ℂ) * b * W j = ((B 1 - B 0 : ℝ) : ℂ) * (((ptR S c v L R t u x12 x13 x02 x03 J).bb i : ℂ) - ((ptR S c v L R t u x12 x13 x02 x03 J).bb j : ℂ)) := by
      rw [hbW, hbW, hB i, hB j]; push_cast; ring
    rw [div_mul_eq_mul_div, eq_div_iff sb]; linear_combination e1
  refine ⟨good_of_strip hs, by exact_mod_cast m1p.ne', ?_, ?_, hZ, hW, ?_, ?_, ?_⟩
  · intro k; rw [toC_mm]; exact_mod_cast hmr k
  · intro k; rw [toC_mm]; exact_mod_cast hmm k
  · intro i j hij
    have e1 : (ptR S c v L R t u x12 x13 x02 x03 J).toC.xx i j = ((ptR S c v L R t u x12 x13 x02 x03 J).xx i j : ℂ) := by
      fin_cases i <;> fin_cases j <;>
        simp [Pt.xx, Pt.toC, Pt.y23, Pt.rho]
    rw [hPc i j hij, e1]; exact_mod_cast hPr i j hij
  · have e := hdist 0 1 (by decide)
    rw [hPc 0 1 (by decide), hZ 0 1, hW 0 1] at e
    simp only [Pt.aa0, Pt.aa1, Pt.bb0, Pt.bb1] at e
    linear_combination e
  · simp only [toC_mm]
    have h1 : (m 0 + m 1 + m 2 + m 3) ≠ 0 := by have := hmp 0; have := hmp 2; have := hmp 3; positivity
    have h2 : P 0 1 ^ 3 * L * (m 1 * ((ptR S c v L R t u x12 x13 x02 x03 J).mm 0 + (ptR S c v L R t u x12 x13 x02 x03 J).mm 1
        + (ptR S c v L R t u x12 x13 x02 x03 J).mm 2 + (ptR S c v L R t u x12 x13 x02 x03 J).mm 3)) = 1 := by
      have h3 : lam * (m 0 + m 1 + m 2 + m 3) = 1 := by rw [hlam]; field_simp
      rw [hr.hlam] at h3
      linear_combination h3 - L * P 0 1 ^ 3 * (hmr 0 + hmr 1 + hmr 2 + hmr 3)
    show ((P 0 1 : ℝ) : ℂ) ^ 3 * (L : ℂ) * _ = 1
    exact_mod_cast h2
end

end P32L

#print axioms P32L.InUnits.rows
#print axioms P32L.units_of_main

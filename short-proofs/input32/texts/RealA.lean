import First
import RealDefs

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! # RealA (INPUT 32): tools for the real classes

`mu_one`; `real_of_unique`: a displacement with real right sides is real when the linear layer has one solution; `rows_of_univ`: the full proof's
`Universal4BodyLinSysGen` is `K4LinRowZ`, `K4LinRowW`; the pairs of T4 and of the second order sources in units; `RC`: the facts of a real class
(`n5 = n0`, `W5 = -W0`, `Z5 = -Z0`) in units, over `ℂ`. -/

namespace P32L
open Complex Smale6AllMasses.Class127Dziobek Smale6AllMasses.Class127Asym

/-- equal signs in E1 and E2: `mu = 1` -/
theorem mu_one {R l2 l3 a2 a3 mu y0 y1 y2 y3 s2 s3 : ℝ} (hC : Cls R l2 l3 a2 a3 mu y0 y1 y2 y3 s2 s3 s2 s3) (hR : 0 < R) : mu = 1 := by
  have m0 := hC.mup
  have h3 : (mu - 1) * ((mu + 1) * (R * y0)) = 0 := by linear_combination mu * hC.E1 - hC.E2
  rcases mul_eq_zero.mp h3 with h | h
  · linarith
  · exact absurd h (mul_pos (by linarith) (mul_pos hR hC.y0p)).ne'

/-! ## rows: casts and differences -/

theorem rowA_cast (p : Pt ℝ) (al be : Fin 4 → ℝ) (i : Fin 4) : rowA p.toC (fun k => (al k : ℂ)) (fun k => (be k : ℂ)) i = ((rowA p al be i : ℝ) : ℂ) := by
  unfold rowA; rw [ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [toC_xx, toC_mm, toC_L, toC_aa, toC_aa, toC_bb, toC_bb]; unfold pr; push_cast; ring

theorem rowB_cast (p : Pt ℝ) (al be : Fin 4 → ℝ) (i : Fin 4) : rowB p.toC (fun k => (al k : ℂ)) (fun k => (be k : ℂ)) i = ((rowB p al be i : ℝ) : ℂ) := by
  unfold rowB; rw [ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [toC_xx, toC_mm, toC_L, toC_aa, toC_aa, toC_bb, toC_bb]; unfold pr; push_cast; ring

section
variable {K : Type*} [Field K]
theorem rowA_sub (p : Pt K) (al be al' be' : Fin 4 → K) (i : Fin 4) :
    rowA p (fun k => al k - al' k) (fun k => be k - be' k) i = rowA p al be i - rowA p al' be' i := by
  unfold rowA; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold pr; ring
theorem rowB_sub (p : Pt K) (al be al' be' : Fin 4 → K) (i : Fin 4) :
    rowB p (fun k => al k - al' k) (fun k => be k - be' k) i = rowB p al be i - rowB p al' be' i := by
  unfold rowB; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold pr; ring
end

/-- **real right sides, one solution: the displacement is real** -/
theorem real_of_unique {p : Pt ℝ} (hg : Good p.toC) (hN : 1 + p.toC.l2 * (1 + p.toC.a2) + p.toC.l3 * (1 + p.toC.a3) ≠ 0) (hM : p.toC.R + 1 + p.toC.l2 + p.toC.l3 ≠ 0)
    (hu : ∀ z : Un ℂ, Lin p.toC ⟨0, 0, 0, 0, 0⟩ z → z = ⟨0, 0, 0, 0, 0⟩) {al be : Fin 4 → ℂ} {ra rb : Fin 4 → ℝ} {ca cb : ℝ}
    (hA : ∀ i, rowA p.toC al be i = (ra i : ℂ)) (hB : ∀ i, rowB p.toC al be i = (rb i : ℂ)) (h0 : al 0 = 0)
    (sa : p.toC.R * al 0 + al 1 + p.toC.l2 * al 2 + p.toC.l3 * al 3 = (ca : ℂ)) (sb : p.toC.R * be 0 + be 1 + p.toC.l2 * be 2 + p.toC.l3 * be 3 = (cb : ℂ)) :
    ∃ ar br : Fin 4 → ℝ, (∀ i, al i = (ar i : ℂ)) ∧ (∀ i, be i = (br i : ℂ)) := by
  have hc := cj_conj
  have fR : starRingEnd ℂ p.toC.R = p.toC.R := hc.real p.R
  have f2 : starRingEnd ℂ p.toC.l2 = p.toC.l2 := by rw [toC_l2, hc.real]
  have f3 : starRingEnd ℂ p.toC.l3 = p.toC.l3 := by rw [toC_l3, hc.real]
  have dA : ∀ i, rowA p.toC (fun k => al k - starRingEnd ℂ (al k)) (fun k => be k - starRingEnd ℂ (be k)) i = (fun _ => (0 : ℂ)) i := fun i => by
    rw [rowA_sub, rowA_map p hc, hA i, hc.real, sub_self]
  have dB : ∀ i, rowB p.toC (fun k => al k - starRingEnd ℂ (al k)) (fun k => be k - starRingEnd ℂ (be k)) i = (fun _ => (0 : ℂ)) i := fun i => by
    rw [rowB_sub, rowB_map p hc, hB i, hc.real, sub_self]
  have kin := kin_letters hg (fun k => al k - starRingEnd ℂ (al k)) (fun k => be k - starRingEnd ℂ (be k))
  have lin := lin_of_kin hg kin dA dB
  simp only [sub_zero, add_zero, zero_div] at lin
  rw [hu _ lin] at kin
  have sa' := congrArg (starRingEnd ℂ) sa
  rw [map_add, map_add, map_add, map_mul, map_mul, map_mul, fR, f2, f3, hc.real] at sa'
  have sb' := congrArg (starRingEnd ℂ) sb
  rw [map_add, map_add, map_add, map_mul, map_mul, map_mul, fR, f2, f3, hc.real] at sb'
  have fin := zero_of_kin hg kin (by show al 0 - starRingEnd ℂ (al 0) = 0; rw [h0, map_zero, sub_zero]) (by linear_combination sa - sa') (by linear_combination sb - sb') hN hM
  exact ⟨fun i => (al i).re, fun i => (be i).re, fun i => (conj_eq_iff_re.mp (sub_eq_zero.mp (fin i).1).symm).symm,
    fun i => (conj_eq_iff_re.mp (sub_eq_zero.mp (fin i).2).symm).symm⟩

/-! ## the second order system of the full proof -/

theorem rows_of_univ {m : Fin 4 → ℝ} {Z W : Fin 4 → ℂ} {Pc : Fin 4 → Fin 4 → ℂ} (hc : Complex4BodyCore m Z W Pc) {dz dw ra rb : Fin 4 → ℂ}
    (h : Universal4BodyLinSysGen (m 0) (m 1) (m 2) (m 3) (Z 0) (Z 1) (Z 2) (Z 3) (W 0) (W 1) (W 2) (W 3) (Pc 0 1) (Pc 0 2) (Pc 0 3) (Pc 1 2) (Pc 1 3) (Pc 2 3)
      (ra 0) (ra 1) (ra 2) (ra 3) (rb 0) (rb 1) (rb 2) (rb 3) (dz 0) (dz 1) (dz 2) (dz 3) (dw 0) (dw 1) (dw 2) (dw 3)) :
    (∀ i, K4LinRowZ m Z W Pc dz dw i = ra i) ∧ (∀ i, K4LinRowW m Z W Pc dz dw i = rb i) := by
  obtain ⟨-, hsym, hd, -, -⟩ := hc
  obtain ⟨z0, z1, z2, z3, w0, w1, w2, w3⟩ := h
  have d01 := hd 0 1 (by decide); have d02 := hd 0 2 (by decide); have d03 := hd 0 3 (by decide)
  have d12 := hd 1 2 (by decide); have d13 := hd 1 3 (by decide); have d23 := hd 2 3 (by decide)
  have e10 := hsym 1 0; have e20 := hsym 2 0; have e30 := hsym 3 0; have e21 := hsym 2 1; have e31 := hsym 3 1; have e32 := hsym 3 2
  unfold univPairZ at z0 z1 z2 z3
  unfold univPairW at w0 w1 w2 w3
  constructor
  · intro i
    fin_cases i
    · show K4LinRowZ m Z W Pc dz dw 0 = ra 0
      rw [← z0]; unfold K4LinRowZ; rw [Fin.sum_univ_four]; simp only [Fin.isValue, reduceIte, one_ne_zero, zero_ne_one, Fin.reduceEq]
      linear_combination (3 / 2 * m 0 * m 1 * Pc 0 1 ^ 3 * (dz 0 - dz 1)) * d01 + (3 / 2 * m 0 * m 2 * Pc 0 2 ^ 3 * (dz 0 - dz 2)) * d02
        + (3 / 2 * m 0 * m 3 * Pc 0 3 ^ 3 * (dz 0 - dz 3)) * d03
    · show K4LinRowZ m Z W Pc dz dw 1 = ra 1
      rw [← z1]; unfold K4LinRowZ; rw [Fin.sum_univ_four]; simp only [Fin.isValue, reduceIte, one_ne_zero, zero_ne_one, Fin.reduceEq]; rw [e10]
      linear_combination (3 / 2 * m 1 * m 0 * Pc 0 1 ^ 3 * (dz 1 - dz 0)) * d01 + (3 / 2 * m 1 * m 2 * Pc 1 2 ^ 3 * (dz 1 - dz 2)) * d12
        + (3 / 2 * m 1 * m 3 * Pc 1 3 ^ 3 * (dz 1 - dz 3)) * d13
    · show K4LinRowZ m Z W Pc dz dw 2 = ra 2
      rw [← z2]; unfold K4LinRowZ; rw [Fin.sum_univ_four]; simp only [Fin.isValue, reduceIte, one_ne_zero, zero_ne_one, Fin.reduceEq]; rw [e20, e21]
      linear_combination (3 / 2 * m 2 * m 0 * Pc 0 2 ^ 3 * (dz 2 - dz 0)) * d02 + (3 / 2 * m 2 * m 1 * Pc 1 2 ^ 3 * (dz 2 - dz 1)) * d12
        + (3 / 2 * m 2 * m 3 * Pc 2 3 ^ 3 * (dz 2 - dz 3)) * d23
    · show K4LinRowZ m Z W Pc dz dw 3 = ra 3
      rw [← z3]; unfold K4LinRowZ; rw [Fin.sum_univ_four]; simp only [Fin.isValue, reduceIte, one_ne_zero, zero_ne_one, Fin.reduceEq]; rw [e30, e31, e32]
      linear_combination (3 / 2 * m 3 * m 0 * Pc 0 3 ^ 3 * (dz 3 - dz 0)) * d03 + (3 / 2 * m 3 * m 1 * Pc 1 3 ^ 3 * (dz 3 - dz 1)) * d13
        + (3 / 2 * m 3 * m 2 * Pc 2 3 ^ 3 * (dz 3 - dz 2)) * d23
  · intro i
    fin_cases i
    · show K4LinRowW m Z W Pc dz dw 0 = rb 0
      rw [← w0]; unfold K4LinRowW; rw [Fin.sum_univ_four]; simp only [Fin.isValue, reduceIte, one_ne_zero, zero_ne_one, Fin.reduceEq]
      linear_combination (3 / 2 * m 0 * m 1 * Pc 0 1 ^ 3 * (dw 0 - dw 1)) * d01 + (3 / 2 * m 0 * m 2 * Pc 0 2 ^ 3 * (dw 0 - dw 2)) * d02
        + (3 / 2 * m 0 * m 3 * Pc 0 3 ^ 3 * (dw 0 - dw 3)) * d03
    · show K4LinRowW m Z W Pc dz dw 1 = rb 1
      rw [← w1]; unfold K4LinRowW; rw [Fin.sum_univ_four]; simp only [Fin.isValue, reduceIte, one_ne_zero, zero_ne_one, Fin.reduceEq]; rw [e10]
      linear_combination (3 / 2 * m 1 * m 0 * Pc 0 1 ^ 3 * (dw 1 - dw 0)) * d01 + (3 / 2 * m 1 * m 2 * Pc 1 2 ^ 3 * (dw 1 - dw 2)) * d12
        + (3 / 2 * m 1 * m 3 * Pc 1 3 ^ 3 * (dw 1 - dw 3)) * d13
    · show K4LinRowW m Z W Pc dz dw 2 = rb 2
      rw [← w2]; unfold K4LinRowW; rw [Fin.sum_univ_four]; simp only [Fin.isValue, reduceIte, one_ne_zero, zero_ne_one, Fin.reduceEq]; rw [e20, e21]
      linear_combination (3 / 2 * m 2 * m 0 * Pc 0 2 ^ 3 * (dw 2 - dw 0)) * d02 + (3 / 2 * m 2 * m 1 * Pc 1 2 ^ 3 * (dw 2 - dw 1)) * d12
        + (3 / 2 * m 2 * m 3 * Pc 2 3 ^ 3 * (dw 2 - dw 3)) * d23
    · show K4LinRowW m Z W Pc dz dw 3 = rb 3
      rw [← w3]; unfold K4LinRowW; rw [Fin.sum_univ_four]; simp only [Fin.isValue, reduceIte, one_ne_zero, zero_ne_one, Fin.reduceEq]; rw [e30, e31, e32]
      linear_combination (3 / 2 * m 3 * m 0 * Pc 0 3 ^ 3 * (dw 3 - dw 0)) * d03 + (3 / 2 * m 3 * m 1 * Pc 1 3 ^ 3 * (dw 3 - dw 1)) * d13
        + (3 / 2 * m 3 * m 2 * Pc 2 3 ^ 3 * (dw 3 - dw 2)) * d23

/-! ## the pairs in units -/
section
variable {g h P0 ch x a b al be al2 be2 : ℂ}

theorem ratio (hg : g ≠ 0) {y : ℂ} (hy : a * y = 1) (c al : ℂ) : c * g * al / (g * a) = c * (al * y) := by
  have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one hy
  rw [div_eq_iff (mul_ne_zero hg ha)]; linear_combination (-(c * g * al)) * hy

theorem quart_units (hg : g ≠ 0) (hh : h ≠ 0) (hab : x ^ 2 * (a * b) = 1) :
    dzPairQuarticT4 (g * a) (h * b) (P0 * x) (ch * g * al) (ch * h * be) (ch ^ 2 * g * al2) (ch ^ 2 * h * be2)
      = ch ^ 4 * P0 * (x * (3/4 * ((5 * (al * b * x ^ 2) ^ 2 + 2 * (al * b * x ^ 2) * (be * a * x ^ 2) + (be * a * x ^ 2) ^ 2) * (al2 * b * x ^ 2)
          + ((al * b * x ^ 2) ^ 2 + 2 * (al * b * x ^ 2) * (be * a * x ^ 2) + 5 * (be * a * x ^ 2) ^ 2) * (be2 * a * x ^ 2))
        - 1/16 * (35 * (al * b * x ^ 2) ^ 4 + 20 * (al * b * x ^ 2) ^ 3 * (be * a * x ^ 2) + 18 * (al * b * x ^ 2) ^ 2 * (be * a * x ^ 2) ^ 2
          + 20 * (al * b * x ^ 2) * (be * a * x ^ 2) ^ 3 + 35 * (be * a * x ^ 2) ^ 4))) := by
  have r1 := ratio (a := a) hg (y := b * x ^ 2) (by linear_combination hab) ch al
  have r2 := ratio (a := b) hh (y := a * x ^ 2) (by linear_combination hab) ch be
  have r3 := ratio (a := a) hg (y := b * x ^ 2) (by linear_combination hab) (ch ^ 2) al2
  have r4 := ratio (a := b) hh (y := a * x ^ 2) (by linear_combination hab) (ch ^ 2) be2
  simp only [dzPairQuarticT4]
  rw [r1, r2, r3, r4]; ring

theorem quadZ_units (hg : g ≠ 0) (hh : h ≠ 0) (hab : x ^ 2 * (a * b) = 1) :
    dzPairQuadZ2 (g * a) (h * b) (P0 * x) (ch * g * al) (ch * h * be)
      = ch ^ 2 * P0 ^ 3 * g * (x ^ 3 * a * (3/8 * (al * b * x ^ 2) ^ 2 + 3/4 * (al * b * x ^ 2) * (be * a * x ^ 2) + 15/8 * (be * a * x ^ 2) ^ 2)) := by
  have r1 := ratio (a := a) hg (y := b * x ^ 2) (by linear_combination hab) ch al
  have r2 := ratio (a := b) hh (y := a * x ^ 2) (by linear_combination hab) ch be
  unfold dzPairQuadZ2
  rw [r1, r2]; ring

theorem quadW_units (hg : g ≠ 0) (hh : h ≠ 0) (hab : x ^ 2 * (a * b) = 1) :
    dzPairQuadW2 (g * a) (h * b) (P0 * x) (ch * g * al) (ch * h * be)
      = ch ^ 2 * P0 ^ 3 * h * (x ^ 3 * b * (15/8 * (al * b * x ^ 2) ^ 2 + 3/4 * (al * b * x ^ 2) * (be * a * x ^ 2) + 3/8 * (be * a * x ^ 2) ^ 2)) := by
  have r1 := ratio (a := a) hg (y := b * x ^ 2) (by linear_combination hab) ch al
  have r2 := ratio (a := b) hh (y := a * x ^ 2) (by linear_combination hab) ch be
  unfold dzPairQuadW2
  rw [r1, r2]; ring
end

/-- an antisymmetric pair sum is 0 -/
theorem anti_sum {K : Type*} [Field K] (m : Fin 4 → K) (T : Fin 4 → Fin 4 → K) (h : ∀ i j, T i j = -T j i) (h0 : ∀ i, T i i = 0) :
    m 0 * (∑ j, m j * T 0 j) + m 1 * (∑ j, m j * T 1 j) + m 2 * (∑ j, m j * T 2 j) + m 3 * (∑ j, m j * T 3 j) = 0 := by
  simp only [Fin.sum_univ_four, h0]
  linear_combination m 0 * m 1 * h 0 1 + m 0 * m 2 * h 0 2 + m 0 * m 3 * h 0 3 + m 1 * m 2 * h 1 2 + m 1 * m 3 * h 1 3 + m 2 * m 3 * h 2 3

/-! ## the facts of a real class in units -/

section
variable {K : Type*} (y0 y1 y2 y3 s2 s3 : K) [Field K]
theorem w1_0 : w1 y0 y1 y2 y3 s2 s3 0 = y0 := rfl
theorem w1_1 : w1 y0 y1 y2 y3 s2 s3 1 = y1 := rfl
theorem w1_2 : w1 y0 y1 y2 y3 s2 s3 2 = s2*y2 := rfl
theorem w1_3 : w1 y0 y1 y2 y3 s2 s3 3 = s3*y3 := rfl
theorem w3_0 : w3 y0 y1 y2 y3 s2 s3 0 = y0^3 := rfl
theorem w3_1 : w3 y0 y1 y2 y3 s2 s3 1 = y1^3 := rfl
theorem w3_2 : w3 y0 y1 y2 y3 s2 s3 2 = s2*y2^3 := rfl
theorem w3_3 : w3 y0 y1 y2 y3 s2 s3 3 = s3*y3^3 := rfl
theorem e3_0 : e3 y0 y1 y2 y3 s2 s3 0 = -y0^3 := rfl
theorem e3_1 : e3 y0 y1 y2 y3 s2 s3 1 = y1^3 := rfl
theorem e3_2 : e3 y0 y1 y2 y3 s2 s3 2 = s2*y2^3 := rfl
theorem e3_3 : e3 y0 y1 y2 y3 s2 s3 3 = s3*y3^3 := rfl
theorem w5_0 : w5 y0 y1 y2 y3 s2 s3 0 = y0^5 := rfl
theorem w5_1 : w5 y0 y1 y2 y3 s2 s3 1 = y1^5 := rfl
theorem w5_2 : w5 y0 y1 y2 y3 s2 s3 2 = s2*y2^5 := rfl
theorem w5_3 : w5 y0 y1 y2 y3 s2 s3 3 = s3*y3^5 := rfl
theorem e5_0 : e5 y0 y1 y2 y3 s2 s3 0 = -y0^5 := rfl
theorem e5_1 : e5 y0 y1 y2 y3 s2 s3 1 = y1^5 := rfl
theorem e5_2 : e5 y0 y1 y2 y3 s2 s3 2 = s2*y2^5 := rfl
theorem e5_3 : e5 y0 y1 y2 y3 s2 s3 3 = s3*y3^5 := rfl
theorem w7_0 : w7 y0 y1 y2 y3 s2 s3 0 = y0^7 := rfl
theorem w7_1 : w7 y0 y1 y2 y3 s2 s3 1 = y1^7 := rfl
theorem w7_2 : w7 y0 y1 y2 y3 s2 s3 2 = s2*y2^7 := rfl
theorem w7_3 : w7 y0 y1 y2 y3 s2 s3 3 = s3*y3^7 := rfl
end

/-- a real class of `CoreLinkF` in units, all over `ℂ`; `r = a / La`, `k = (2 n0)^(1/3) P0` -/
structure RC (p : Pt ℂ) (y0 y1 y2 y3 s2 s3 k : ℂ) (n0 : ℝ) (m : Fin 4 → ℝ) (Z W : Fin 4 → ℂ) (Pc : Fin 4 → Fin 4 → ℂ) (W0 Z0 : ℂ) (D0 D5 : Fin 4 → ℂ)
    (P0 g h c r e : ℂ) : Prop where
  U : InUnits p m Z W Pc P0 g h
  dist : ∀ i j, i ≠ j → Pc i j ^ 2 * (Z i - Z j) * (W i - W j) = 1
  e2 : e ^ 2 = 1
  W0ne : W0 ≠ 0
  n0ne : (n0 : ℂ) ≠ 0
  c0 : c ≠ 0
  M0 : p.Mp ≠ 0
  gr : g * r = p.Mp
  csq : c ^ 2 * W0 = -r
  hk3 : k ^ 3 = 2 * n0 * P0 ^ 3
  hk2 : k ^ 2 = 4 * (Z0 * W0) * P0 ^ 2
  iZ0 : (Z 0)⁻¹ = -y0 ^ 2 * r
  iZ1 : (Z 1)⁻¹ = y1 ^ 2 * r
  iZ2 : (Z 2)⁻¹ = y2 ^ 2 * r
  iZ3 : (Z 3)⁻¹ = y3 ^ 2 * r
  hs2 : s2 ^ 2 = 1
  hs3 : s3 ^ 2 = 1
  hW : ∀ i, W i * p.Mp = h * p.nb i
  D00 : D0 0 = -(e * (I * c * y0))
  D50 : D5 0 = -(c * y0)
  D01 : D0 1 = c * y1
  D51 : D5 1 = e * (I * c * y1)
  D02 : D0 2 = s2 * (c * y2)
  D52 : D5 2 = e * s2 * (I * c * y2)
  D03 : D0 3 = s3 * (c * y3)
  D53 : D5 3 = e * s3 * (I * c * y3)
  T1 : p.R * y0 = y1 + s2 * p.l2 * y2 + s3 * p.l3 * y3

namespace RC
variable {p : Pt ℂ} {y0 y1 y2 y3 s2 s3 k : ℂ} {n0 : ℝ} {m : Fin 4 → ℝ} {Z W : Fin 4 → ℂ} {Pc : Fin 4 → Fin 4 → ℂ} {W0 Z0 : ℂ} {D0 D5 : Fin 4 → ℂ} {P0 g h c r e : ℂ}

section
variable (H : RC p y0 y1 y2 y3 s2 s3 k n0 m Z W Pc W0 Z0 D0 D5 P0 g h c r e)
include H

theorem rE : r = p.Mp * P0 ^ 2 * h := by linear_combination (P0 ^ 2 * h) * H.gr - r * H.U.hgh
theorem R3 : P0 ^ 3 * p.L * ((m 1 : ℂ) * p.Mp) = 1 := by
  have h1 := H.U.hM; simp only [Pt.mm0, Pt.mm1, Pt.mm2, Pt.mm3] at h1; unfold Pt.Mp; exact h1
theorem om3 : (1 + e * I) ^ 3 = -2 * (1 - e * I) := by
  linear_combination (3 * I ^ 2 + e * I ^ 3) * H.e2 + (3 + e * I) * I_sq
theorem omb0 : (1 - e * I) ≠ 0 := by
  intro h0
  have h1 : (1 - e * I) * (1 + e * I) = 2 := by linear_combination (-I ^ 2) * H.e2 - I_sq
  rw [h0, zero_mul] at h1; exact two_ne_zero h1.symm
theorem csq' : c ^ 2 = -(p.Mp * P0 ^ 2 * h) * W0⁻¹ := by
  rw [← H.rE]; have := H.csq; have h0 := H.W0ne; field_simp; linear_combination this

theorem Wi (i : Fin 4) : W i = h * p.nb i * p.Mp⁻¹ := by rw [← H.hW i, mul_assoc, mul_inv_cancel₀ H.M0, mul_one]

theorem xab {i j : Fin 4} (hij : i ≠ j) : p.xx i j ^ 2 * ((p.aa i - p.aa j) * (p.bb i - p.bb j)) = 1 := by
  have h1 := H.dist i j hij
  rw [H.U.hP i j hij, H.U.hZ i j, H.U.hW i j] at h1
  linear_combination h1 - (p.xx i j ^ 2 * ((p.aa i - p.aa j) * (p.bb i - p.bb j))) * H.U.hgh

/-! ### the scale of the displacement -/
variable {ch : ℂ} (hch : ch * h = p.L * n0 * c * r * (1 + e * I))
include hch

theorem ch1 : ch = p.L * n0 * c * p.Mp * P0 ^ 2 * (1 + e * I) := by
  apply mul_right_cancel₀ H.U.h0; rw [hch, H.rE]; ring
theorem ch3 : ch ^ 3 = 2 * (1 - e * I) * p.L ^ 3 * n0 ^ 3 * c * p.Mp ^ 4 * P0 ^ 8 * h * W0⁻¹ := by
  rw [H.ch1 hch]
  linear_combination (p.L ^ 3 * n0 ^ 3 * c ^ 3 * p.Mp ^ 3 * P0 ^ 6) * H.om3 - (2 * (1 - e * I) * p.L ^ 3 * n0 ^ 3 * c * p.Mp ^ 3 * P0 ^ 6) * H.csq'
theorem ch2 : (1 + e * I) * ch ^ 2 = 2 * (1 - e * I) * p.L ^ 2 * n0 ^ 2 * p.Mp ^ 3 * P0 ^ 6 * h * W0⁻¹ := by
  rw [H.ch1 hch]
  linear_combination (p.L ^ 2 * n0 ^ 2 * c ^ 2 * p.Mp ^ 2 * P0 ^ 4) * H.om3 - (2 * (1 - e * I) * p.L ^ 2 * n0 ^ 2 * p.Mp ^ 2 * P0 ^ 4) * H.csq'
theorem ch0 : ch ≠ 0 := by
  rw [H.ch1 hch]
  have h1 := H.U.L0; have h2 := H.n0ne; have h3 := H.c0; have h4 := H.M0
  have h5 : P0 ≠ 0 := by intro h0; have := H.U.hgh; rw [h0] at this; norm_num at this
  have h6 : (1 + e * I) ≠ 0 := by intro h0; have := H.om3; rw [h0] at this; exact H.omb0 (by linear_combination (1/2) * this)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4) (pow_ne_zero 2 h5)) h6
end

section
variable (H : RC p y0 y1 y2 y3 s2 s3 k n0 m Z W Pc W0 Z0 D0 D5 P0 g h c r e)
include H

/-- the right side of the first order: `bBr k = m1 n0 c r (1 + e I) m'_k s_k y_k^3` -/
theorem bB (i : Fin 4) : C127Asm.bBr n0 n0 m Z D0 D5 i = (m 1 : ℂ) * n0 * c * r * (1 + e * I) * p.mm i * w3 y0 y1 y2 y3 s2 s3 i := by
  unfold C127Asm.bBr
  rw [H.U.hm i, div_eq_mul_inv]
  fin_cases i
  · show (m 1 : ℂ) * p.mm 0 * (n0 * D0 0 + n0 * D5 0) * (Z 0)⁻¹ = _ * p.mm 0 * w3 y0 y1 y2 y3 s2 s3 0
    rw [H.iZ0, H.D00, H.D50, w3_0]; ring
  · show (m 1 : ℂ) * p.mm 1 * (n0 * D0 1 + n0 * D5 1) * (Z 1)⁻¹ = _ * p.mm 1 * w3 y0 y1 y2 y3 s2 s3 1
    rw [H.iZ1, H.D01, H.D51, w3_1]; ring
  · show (m 1 : ℂ) * p.mm 2 * (n0 * D0 2 + n0 * D5 2) * (Z 2)⁻¹ = _ * p.mm 2 * w3 y0 y1 y2 y3 s2 s3 2
    rw [H.iZ2, H.D02, H.D52, w3_2]; ring
  · show (m 1 : ℂ) * p.mm 3 * (n0 * D0 3 + n0 * D5 3) * (Z 3)⁻¹ = _ * p.mm 3 * w3 y0 y1 y2 y3 s2 s3 3
    rw [H.iZ3, H.D03, H.D53, w3_3]; ring

end
end RC
end P32L

#print axioms P32L.mu_one
#print axioms P32L.real_of_unique
#print axioms P32L.rows_of_univ
#print axioms P32L.quart_units
#print axioms P32L.RC.ch3
#print axioms P32L.RC.bB

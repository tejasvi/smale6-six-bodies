import RowsMain
import T1Cls

set_option autoImplicit false
set_option linter.unusedVariables false

/-! # First (INPUT 32): the first order in the letters, STRIP.md sections 8 and 9

`aug_of_unique`: uniqueness of the linear layer gives `AugInjCore`.  `first_of_rows`: a displacement `(dz, dw)` with the first order rows and
`sum b dz = 0` gives a solution of `Lin` with right side `rhs1` and `HH = 0`.  `first_order`: the theorem for the tiles, from `CoreLinkF`. -/

namespace P32L
open Complex Smale6AllMasses.Class127Dziobek

/-! ## AugInjCore -/
section
variable {p : Pt ℂ} {m : Fin 4 → ℝ} {Z W : Fin 4 → ℂ} {Pc : Fin 4 → Fin 4 → ℂ} {P0 g h : ℂ}

theorem aug_of_unique (U : InUnits p m Z W Pc P0 g h) (hN : 1 + p.l2 * (1 + p.a2) + p.l3 * (1 + p.a3) ≠ 0) (hM : p.R + 1 + p.l2 + p.l3 ≠ 0)
    (hu : ∀ z : Un ℂ, Lin p ⟨0, 0, 0, 0, 0⟩ z → z = ⟨0, 0, 0, 0, 0⟩) (b : Fin 4 → ℂ) : C127Asm.AugInjCore m Z W Pc b := by
  intro dz dw hd0 hrZ hrW _
  have g0 := U.g0
  have h0 := U.h0
  have L0 := U.L0
  have m1 := U.m1
  obtain ⟨hA, hB, ca, cb⟩ := U.rows (dz := dz) (dw := dw) (al := fun i => dz i / g) (be := fun i => dw i / h) (F := fun _ => 0) (F' := fun _ => 0) (ga := 1)
    (kz := g * m 1 / p.L) (kw := h * m 1 / p.L) (div_ne_zero (mul_ne_zero g0 m1) L0) (div_ne_zero (mul_ne_zero h0 m1) L0)
    (fun i => by field_simp) (fun i => by field_simp) (by field_simp) (by field_simp) (fun i => by rw [hrZ i, mul_zero]) (fun i => by rw [hrW i, mul_zero])
  simp only [sub_zero, mul_zero, Finset.sum_const_zero, neg_zero, add_zero] at hA hB ca cb
  have kin := kin_letters U.good (fun i => dz i / g) (fun i => dw i / h)
  have lin := lin_of_kin U.good kin (pa := fun _ => 0) (pb := fun _ => 0) hA hB
  simp only [sub_zero, add_zero, zero_div] at lin
  rw [hu _ lin] at kin
  have fin := zero_of_kin U.good kin (by show dz 0 / g = 0; rw [hd0, zero_div]) ((mul_eq_zero.mp ca).resolve_left L0) ((mul_eq_zero.mp cb).resolve_left L0) hN hM
  intro i
  obtain ⟨e1, e2⟩ := fin i
  exact ⟨(div_eq_zero_iff.mp e1).resolve_right g0, (div_eq_zero_iff.mp e2).resolve_right h0⟩
end

/-! ## conjugation -/
section
variable (p : Pt ℝ) {ph : ℂ →+* ℂ} (hph : Cj ph)

theorem toC_xx (i j : Fin 4) : p.toC.xx i j = (p.xx i j : ℂ) := by
  fin_cases i <;> fin_cases j <;> simp [Pt.xx, Pt.toC, Pt.y23, Pt.rho]

theorem pr_map (L x a b X Y : ℂ) : ph (pr L x a b X Y) = pr (ph L) (ph x) (ph a) (ph b) (ph X) (ph Y) := by
  simp only [pr, map_sub, map_mul, map_pow, map_add, map_div₀, map_ofNat]

include hph in
theorem rowA_map (al be : Fin 4 → ℂ) (i : Fin 4) : rowA p.toC (fun k => ph (al k)) (fun k => ph (be k)) i = ph (rowA p.toC al be i) := by
  unfold rowA; rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, pr_map, toC_xx, toC_mm, toC_L, toC_aa, toC_aa, toC_bb, toC_bb, map_sub, map_sub, map_sub, map_sub,
    hph.real, hph.real, hph.real, hph.real, hph.real, hph.real, hph.real]

include hph in
theorem rowB_map (al be : Fin 4 → ℂ) (i : Fin 4) : rowB p.toC (fun k => ph (al k)) (fun k => ph (be k)) i = ph (rowB p.toC al be i) := by
  unfold rowB; rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, pr_map, toC_xx, toC_mm, toC_L, toC_aa, toC_aa, toC_bb, toC_bb, map_sub, map_sub, map_sub, map_sub,
    hph.real, hph.real, hph.real, hph.real, hph.real, hph.real, hph.real]
end

/-! ## the first order -/

/-- `sum m' f N = 0`: T1 in the letters `f` -/
theorem T1_ff {R l2 l3 a2 a3 mu y0 y1 y2 y3 s2 s3 t2 t3 : ℝ} (hC : Cls R l2 l3 a2 a3 mu y0 y1 y2 y3 s2 s3 t2 t3) :
    (R : ℂ) * ff mu y0 y1 y2 y3 s2 s3 t2 t3 0 * -(1 + (l2 : ℂ) * (1 + a2) + (l3 : ℂ) * (1 + a3)) + ff mu y0 y1 y2 y3 s2 s3 t2 t3 1 * ((R : ℂ) - l2 * a2 - l3 * a3)
      + (l2 : ℂ) * ff mu y0 y1 y2 y3 s2 s3 t2 t3 2 * (((R : ℂ) - l2 * a2 - l3 * a3) + ((R : ℂ) + 1 + l2 + l3) * a2)
      + (l3 : ℂ) * ff mu y0 y1 y2 y3 s2 s3 t2 t3 3 * (((R : ℂ) - l2 * a2 - l3 * a3) + ((R : ℂ) + 1 + l2 + l3) * a3) = 0 := by
  have e0 : (y0 : ℂ) ^ 2 * (1 + (l2 : ℂ) * (1 + a2) + (l3 : ℂ) * (1 + a3)) = 1 := by exact_mod_cast hC.e0
  have e1 : (y1 : ℂ) ^ 2 * ((R : ℂ) - l2 * a2 - l3 * a3) = 1 := by exact_mod_cast hC.e1
  have e2 : (y2 : ℂ) ^ 2 * (((R : ℂ) - l2 * a2 - l3 * a3) + ((R : ℂ) + 1 + l2 + l3) * a2) = 1 := by exact_mod_cast hC.e2
  have e3 : (y3 : ℂ) ^ 2 * (((R : ℂ) - l2 * a2 - l3 * a3) + ((R : ℂ) + 1 + l2 + l3) * a3) = 1 := by exact_mod_cast hC.e3
  have E1 : (mu : ℂ) * R * y0 = y1 + s2 * l2 * y2 + s3 * l3 * y3 := by exact_mod_cast hC.E1
  have E2 : (R : ℂ) * y0 = mu * (y1 + t2 * l2 * y2 + t3 * l3 * y3) := by exact_mod_cast hC.E2
  show (R : ℂ) * (((mu : ℂ) + I) * (y0 : ℂ) ^ 3) * _ + ((1 + I * (mu : ℂ)) * (y1 : ℂ) ^ 3) * _ + (l2 : ℂ) * (((s2 : ℂ) + I * (mu : ℂ) * (t2 : ℂ)) * (y2 : ℂ) ^ 3) * _
    + (l3 : ℂ) * (((s3 : ℂ) + I * (mu : ℂ) * (t3 : ℂ)) * (y3 : ℂ) ^ 3) * _ = 0
  linear_combination (-(R * ((mu : ℂ) + I) * y0)) * e0 + ((1 + I * (mu : ℂ)) * y1) * e1 + (l2 * ((s2 : ℂ) + I * mu * t2) * y2) * e2
    + (l3 * ((s3 : ℂ) + I * mu * t3) * y3) * e3 - E1 - I * E2

/-- the three right sides `ph_0, ph_2, ph_3` of a class -/
noncomputable def Q0 (R l2 l3 : ℝ) (f : Fin 4 → ℂ) : ℂ := ph0 (l2 : ℂ) (l3 : ℂ) (f 0) (f 1) (f 2) (f 3)
noncomputable def Q2 (R l2 l3 : ℝ) (f : Fin 4 → ℂ) : ℂ := ph2 (R : ℂ) (l3 : ℂ) (f 0) (f 1) (f 2) (f 3)
noncomputable def Q3 (R l2 l3 : ℝ) (f : Fin 4 → ℂ) : ℂ := ph3 (R : ℂ) (l2 : ℂ) (f 0) (f 1) (f 2) (f 3)

/-- **a first order displacement in the letters**: `(dz, dw)` with the rows of the full proof, right side `bB k = kap m'_k ph (f_k)`, and `sum bB dz = 0` -/
theorem first_of_rows {p : Pt ℝ} {m : Fin 4 → ℝ} {Z W : Fin 4 → ℂ} {Pc : Fin 4 → Fin 4 → ℂ} {P0 g h kap : ℂ} (U : InUnits p.toC m Z W Pc P0 g h)
    {ph : ℂ →+* ℂ} (hph : Cj ph) (hkap : kap ≠ 0) {bB f dz dw : Fin 4 → ℂ} (hb : ∀ k, bB k = kap * p.toC.mm k * ph (f k))
    (hT : p.toC.R * f 0 * -(1 + p.toC.l2 * (1 + p.toC.a2) + p.toC.l3 * (1 + p.toC.a3)) + f 1 * (p.toC.R - p.toC.l2 * p.toC.a2 - p.toC.l3 * p.toC.a3)
      + p.toC.l2 * f 2 * ((p.toC.R - p.toC.l2 * p.toC.a2 - p.toC.l3 * p.toC.a3) + (p.toC.R + 1 + p.toC.l2 + p.toC.l3) * p.toC.a2)
      + p.toC.l3 * f 3 * ((p.toC.R - p.toC.l2 * p.toC.a2 - p.toC.l3 * p.toC.a3) + (p.toC.R + 1 + p.toC.l2 + p.toC.l3) * p.toC.a3) = 0)
    (hrZ : ∀ i, K4LinRowZ m Z W Pc dz dw i = 0) (hrW : ∀ i, K4LinRowW m Z W Pc dz dw i = bB i)
    (hH : bB 0 * dz 0 + bB 1 * dz 1 + bB 2 * dz 2 + bB 3 * dz 3 = 0) :
    ∃ (z : Un ℂ) (ga : ℂ) (al be : Fin 4 → ℂ) (th la U1 W1 V1 : ℂ), ga ≠ 0 ∧ ga * h * (m 1 : ℂ) = p.toC.L * kap ∧ (∀ i, dz i = ga * g * ph (al i)) ∧
      (∀ i, dw i = ga * h * ph (be i)) ∧ Kin p.toC al be z th la U1 W1 V1 ∧ p.toC.R * al 0 + al 1 + p.toC.l2 * al 2 + p.toC.l3 * al 3 = 0 ∧
      p.toC.L * (p.toC.R * be 0 + be 1 + p.toC.l2 * be 2 + p.toC.l3 * be 3) = p.toC.R * f 0 + f 1 + p.toC.l2 * f 2 + p.toC.l3 * f 3 ∧
      Lin p.toC (rhs1 p.toC.om (ph0 p.toC.l2 p.toC.l3 (f 0) (f 1) (f 2) (f 3)) (ph2 p.toC.R p.toC.l3 (f 0) (f 1) (f 2) (f 3)) (ph3 p.toC.R p.toC.l2 (f 0) (f 1) (f 2) (f 3))) z ∧
      HH p.toC z (ph0 p.toC.l2 p.toC.l3 (f 0) (f 1) (f 2) (f 3)) (ph2 p.toC.R p.toC.l3 (f 0) (f 1) (f 2) (f 3)) (ph3 p.toC.R p.toC.l2 (f 0) (f 1) (f 2) (f 3)) = 0 := by
  have g0 := U.g0
  have h0 := U.h0
  have L0 := U.L0
  have m1 := U.m1
  obtain ⟨ga, hga⟩ : ∃ ga, ga = p.toC.L * kap / (h * m 1) := ⟨_, rfl⟩
  have ga0 : ga ≠ 0 := by rw [hga]; exact div_ne_zero (mul_ne_zero L0 hkap) (mul_ne_zero h0 m1)
  have hgh : ga * h * (m 1 : ℂ) = p.toC.L * kap := by rw [hga]; field_simp
  -- al, be = conjugates of the scaled displacement
  obtain ⟨al, hal⟩ : ∃ al : Fin 4 → ℂ, ∀ i, al i = ph (dz i / (ga * g)) := ⟨_, fun _ => rfl⟩
  obtain ⟨be, hbe⟩ : ∃ be : Fin 4 → ℂ, ∀ i, be i = ph (dw i / (ga * h)) := ⟨_, fun _ => rfl⟩
  have hdz : ∀ i, dz i = ga * g * ph (al i) := fun i => by rw [hal, hph.invol]; field_simp
  have hdw : ∀ i, dw i = ga * h * ph (be i) := fun i => by rw [hbe, hph.invol]; field_simp
  obtain ⟨hA, hB, ca, cb⟩ := U.rows (dz := dz) (dw := dw) (al := fun i => ph (al i)) (be := fun i => ph (be i)) (F := fun _ => 0) (F' := fun i => ph (f i)) (ga := ga)
    (kz := ga * g * m 1 / p.toC.L) (kw := kap) (div_ne_zero (mul_ne_zero (mul_ne_zero ga0 g0) m1) L0) hkap hdz hdw (by field_simp) hgh
    (fun i => by rw [hrZ i, mul_zero]) (fun i => by rw [hrW i, hb i])
  simp only [sub_zero, mul_zero, Finset.sum_const_zero, neg_zero, add_zero] at hA ca
  have hmm : ∀ k, ph (p.toC.mm k) = p.toC.mm k := fun k => by rw [toC_mm, hph.real]
  have fR : ph p.toC.R = p.toC.R := hmm 0
  have f2 : ph p.toC.l2 = p.toC.l2 := hmm 2
  have f3 : ph p.toC.l3 = p.toC.l3 := hmm 3
  have fL : ph p.toC.L = p.toC.L := hph.real p.L
  have pinj : ∀ {x y : ℂ}, ph x = ph y → x = y := fun {x y} hxy => by rw [← hph.invol x, hxy, hph.invol]
  -- the rows and sums for (al, be)
  have hA' : ∀ i, rowA p.toC al be i = (fun _ => (0 : ℂ)) i := fun i => pinj (by rw [← rowA_map p hph, hA i, map_zero])
  have hB' : ∀ i, rowB p.toC al be i = (fun i => -∑ j, p.toC.mm j * (f i - f j)) i := fun i => pinj (by
    rw [← rowB_map p hph, hB i, map_neg, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_sub, hmm])
  have ca' : p.toC.R * al 0 + al 1 + p.toC.l2 * al 2 + p.toC.l3 * al 3 = 0 := pinj (by
    rw [map_add, map_add, map_add, map_mul, map_mul, map_mul, fR, f2, f3, map_zero]; exact (mul_eq_zero.mp ca).resolve_left L0)
  have cb' : p.toC.L * (p.toC.R * be 0 + be 1 + p.toC.l2 * be 2 + p.toC.l3 * be 3) = p.toC.R * f 0 + f 1 + p.toC.l2 * f 2 + p.toC.l3 * f 3 := pinj (by
    simp only [map_add, map_mul, fR, f2, f3, fL]; exact cb)
  have cf : p.toC.R * f 0 * al 0 + f 1 * al 1 + p.toC.l2 * f 2 * al 2 + p.toC.l3 * f 3 * al 3 = 0 := pinj (by
    simp only [map_add, map_mul, fR, f2, f3, map_zero]
    apply mul_left_cancel₀ (mul_ne_zero hkap (mul_ne_zero ga0 g0))
    rw [hb 0, hb 1, hb 2, hb 3, hdz 0, hdz 1, hdz 2, hdz 3] at hH
    simp only [Pt.mm0, Pt.mm1, Pt.mm2, Pt.mm3] at hH
    linear_combination hH)
  have kin := kin_letters U.good al be
  have lin := lin_of_kin U.good kin hA' hB'
  refine ⟨_, ga, al, be, _, _, _, _, _, ga0, hgh, hdz, hdw, kin, ca', cb', ?_, ?_⟩
  · convert lin using 1
    simp only [rhs1, Fin.sum_univ_four, Pt.mm0, Pt.mm1, Pt.mm2, Pt.mm3, ph0, ph2, ph3, sub_self, mul_zero, one_mul, zero_add, add_zero, zero_sub, neg_neg]
  · refine HH_of_kin U.good kin (q1 := p.toC.R * (f 1 - f 0) + p.toC.l2 * (f 1 - f 2) + p.toC.l3 * (f 1 - f 3)) ?_ ?_ ?_
    · unfold ph0 ph2 ph3
      linear_combination (p.toC.R + 1 + p.toC.l2 + p.toC.l3) * cf - (p.toC.R * f 0 + f 1 + p.toC.l2 * f 2 + p.toC.l3 * f 3) * ca'
    · unfold ph0 ph2 ph3; ring
    · unfold ph0 ph2 ph3; linear_combination hT

/-! ## from `CoreLinkF` -/

/-- all that `CoreLinkF` gives, in units: `p` the position letters, `n0, n5` the binary masses, `c, nu, e` the roots (`e = -1`: the conjugated class),
`Z k = La N_k / a`, `W k = h Nb_k / M'`, `bBr k = kap m'_k ph (f_k)`. Everything for T3 and T4 is taken from here. -/
structure LinkD (p : Pt ℝ) (m : Fin 4 → ℝ) (P0 mu y0 y1 y2 y3 s2 s3 t2 t3 : ℝ) (n0 n5 nu e La en : ℝ) (Z W : Fin 4 → ℂ) (Pc : Fin 4 → Fin 4 → ℂ)
    (W0 W5 a g h c kap Z0 Z5 P05 : ℂ) (D0 D5 : Fin 4 → ℂ) (ph : ℂ →+* ℂ) : Prop where
  germ : GBC127A1.TH3.GermCore127F n0 n5 m Z W Pc W0 W5 D0 D5 Z0 Z5 P05 en
  cls : Cls p.R p.l2 p.l3 p.a2 p.a3 mu y0 y1 y2 y3 s2 s3 t2 t3
  units : InUnits p.toC m Z W Pc P0 g h
  P0p : 0 < P0
  cj : Cj ph
  phI : ph I = (e : ℂ) * I
  he : e = 1 ∨ e = -1
  kap0 : kap ≠ 0
  kapE : kap = (m 1 : ℂ) * n0 * c * a / La
  bB : ∀ k, C127Asm.bBr n0 n5 m Z D0 D5 k = kap * p.toC.mm k * ph (ff mu y0 y1 y2 y3 s2 s3 t2 t3 k)
  nu0 : 0 < nu
  hnu : nu ^ 2 = n5 / n0
  hmu : mu = nu ^ 3
  c0 : c ≠ 0
  csq : c ^ 2 * ((La : ℂ) * W0) = -a
  a0 : a ≠ 0
  La0 : 0 < La
  gE : g * a = (La : ℂ) * ((p.R + 1 + p.l2 + p.l3 : ℝ) : ℂ)
  root : RootF D0 D5 c nu e y0 y1 y2 y3 s2 s3 t2 t3
  hZ : ∀ k, a * Z k = ((La * NN p.R p.l2 p.l3 p.a2 p.a3 k : ℝ) : ℂ)
  hWk : ∀ k, W k * ((p.R + 1 + p.l2 + p.l3 : ℝ) : ℂ) = h * ((NN p.R p.l2 p.l3 p.b2 p.b3 k : ℝ) : ℂ)

/-- the centre of mass of the second coordinate is 0 as well -/
theorem cmW_zero {m : Fin 4 → ℝ} {Z W : Fin 4 → ℂ} {Pc : Fin 4 → Fin 4 → ℂ} (hc : Complex4BodyCore m Z W Pc) :
    (m 0 : ℂ) * W 0 + (m 1 : ℂ) * W 1 + (m 2 : ℂ) * W 2 + (m 3 : ℂ) * W 3 = 0 := by
  obtain ⟨-, hsym, -, -, hW⟩ := hc
  have h0 := hW 0; have h1 := hW 1; have h2 := hW 2; have h3 := hW 3
  rw [Fin.sum_univ_four] at h0 h1 h2 h3
  simp only [Fin.isValue, reduceIte, one_ne_zero, zero_ne_one, Fin.reduceEq] at h0 h1 h2 h3
  rw [hsym 1 0] at h1
  rw [hsym 2 0, hsym 2 1] at h2
  rw [hsym 3 0, hsym 3 1, hsym 3 2] at h3
  linear_combination h0 + h1 + h2 + h3

section
variable {T S c v L R l2 l3 t u x12 x13 x02 x03 J : ℝ}

theorem a3_pos (hs : P32S.Strip T S c v L R l2 l3 t u x12 x13 x02 x03 J) : 0 < t + v*(1+S) := by
  have h1 := hs.t0
  have h2 : S^2 < 1 := by have := hs.sc; have := pow_pos hs.c0 2; linarith
  have h3 := (abs_lt.mp ((sq_lt_one_iff_abs_lt_one S).mp h2)).1
  have h4 : 0 < v*(1+S) := mul_pos hs.v0 (by linarith)
  linarith

/-- **the full proof's data in units** -/
theorem link_of_main {A B m : Fin 4 → ℝ} {P : Fin 4 → Fin 4 → ℝ} {lam c0 : ℝ}
    (hs : P32S.Strip T S c v L R l2 l3 t u x12 x13 x02 x03 J) (hr : P32S.Rel A B m P lam S c v L R l2 l3 t u x12 x13 x02 x03)
    (hlam : lam = 1 / (m 0 + m 1 + m 2 + m 3)) (hD : C127Asm.MinkChainData C127Asm.epsMT_pmmppp A B m P lam c0) (hC : MinkK2.Vx.CoreLinkF A B m P c0)
    (hA1 : C127Asm.mBarA m A < A 1) :
    ∃ mu y0 y1 y2 y3 s2 s3 t2 t3 : ℝ, Cls R l2 l3 (t - u*(1+S)) (t + v*(1+S)) mu y0 y1 y2 y3 s2 s3 t2 t3 ∧
      ∃ (n0 n5 nu e La en : ℝ) (Z W : Fin 4 → ℂ) (Pc : Fin 4 → Fin 4 → ℂ) (W0 W5 a g h cc kap Z0 Z5 P05 : ℂ) (D0 D5 : Fin 4 → ℂ) (ph : ℂ →+* ℂ),
        LinkD (ptR S c v L R t u x12 x13 x02 x03 J) m (P 0 1) mu y0 y1 y2 y3 s2 s3 t2 t3 n0 n5 nu e La en Z W Pc W0 W5 a g h cc kap Z0 Z5 P05 D0 D5 ph := by
  obtain ⟨n0, n5, Z, W, Pc, W0, W5, D0, D5, Z0, Z5, P05, en, a, b, sg, ka, hF, ha, hb, haZ, hsg, hka, hc0, hbW, hPc⟩ := hC
  have hG : C127Asm.GermCore127 n0 n5 m Z W Pc W0 W5 D0 D5 := by obtain ⟨h, -⟩ := hF; exact h
  obtain ⟨h01, h12, h23, hmp, hc0p, hsym, -, heps, -⟩ := hD
  have hcore : Complex4BodyCore m Z W Pc := by obtain ⟨-, -, h, -⟩ := hG; exact h
  have hn0 : 0 < n0 := by obtain ⟨h, -⟩ := hG; exact h
  have hP0 : 0 < P 0 1 := by
    have h1 := heps 0 1 (by decide)
    have h2 : C127Asm.epsMT_pmmppp 0 1 = 1 := rfl
    rwa [h2, one_mul] at h1
  have U := units_of_main hs hr hlam hsym hcore ha hb haZ hsg hbW hPc
  have a3p := a3_pos hs
  have a2p : 0 < t - u*(1+S) := hs.a2p
  have l2p := hs.l2p
  have l3p := hs.l3p
  have R0 : 0 < R := by linarith [hs.R0]
  have M0 : 0 < R + 1 + l2 + l3 := by linarith
  have sb : (sg : ℂ) * b ≠ 0 := by
    refine mul_ne_zero ?_ hb
    rcases hsg with h | h <;> rw [h] <;> norm_num
  obtain ⟨mu, y0, y1, y2, y3, s2, s3, t2, t3, nu, e, cc, hCls, nup, hnu, hmu, he, hcc, hcsq, hRt, hZ⟩ :=
    t1_roots hG ha haZ hA1 h01 hr.A2 hr.A3 hr.m0 hr.m2 hr.m3 hs.R1 l2p l3p hs.l2le hs.l3le a2p a3p
  have La0 : 0 < (A 1 - A 0) / (R + 1 + l2 + l3) := div_pos (by linarith) M0
  obtain ⟨ph, kap, hph, hI, hkap, hkE, hbB⟩ := bBr_eq hn0 (hmp 1) hr.m0 hr.m2 hr.m3 ha La0 hCls hnu hmu he hcc hRt hZ
  -- the second coordinate
  have hcB : m 0 * B 0 + m 1 * B 1 + m 2 * B 2 + m 3 * B 3 = 0 := by
    have h1 := cmW_zero hcore
    have e1 : (m 0 : ℂ) * (B 0 : ℂ) + (m 1 : ℂ) * (B 1 : ℂ) + (m 2 : ℂ) * (B 2 : ℂ) + (m 3 : ℂ) * (B 3 : ℂ) = 0 := by
      rw [← hbW 0, ← hbW 1, ← hbW 2, ← hbW 3]; linear_combination (sg * b) * h1
    exact_mod_cast e1
  have hB := A_units M0.ne' (hmp 1).ne' hcB hr.B2 hr.B3 hr.m0 hr.m2 hr.m3
  have e2 : (ptR S c v L R t u x12 x13 x02 x03 J).l2 = l2 := strip_l2 hs
  have e3 : (ptR S c v L R t u x12 x13 x02 x03 J).l3 = l3 := strip_l3 hs
  have MC : ((R + 1 + l2 + l3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast M0.ne'
  refine ⟨mu, y0, y1, y2, y3, s2, s3, t2, t3, hCls, n0, n5, nu, e, (A 1 - A 0) / (R + 1 + l2 + l3), en, Z, W, Pc, W0, W5, a, _, _, cc, kap, Z0, Z5, P05, D0, D5, ph,
    ⟨hF, ?_, U, hP0, hph, hI, he, hkap, hkE, ?_, nup, hnu, hmu, hcc, hcsq, ha, La0, ?_, hRt, ?_, ?_⟩⟩
  · rw [e2, e3]; exact hCls
  · intro k; rw [hbB k, toC_mm]
    congr 3
    fin_cases k
    · rfl
    · rfl
    · exact e2.symm
    · exact e3.symm
  · rw [e2, e3]
    show ((A 1 - A 0 : ℝ) : ℂ) / a * a = (((A 1 - A 0) / (R + 1 + l2 + l3) : ℝ) : ℂ) * ((R + 1 + l2 + l3 : ℝ) : ℂ)
    rw [div_mul_cancel₀ _ ha, ← ofReal_mul, div_mul_cancel₀ _ M0.ne']
  · rw [e2, e3]; exact hZ
  · rw [e2, e3]
    intro k
    show W k * ((R + 1 + l2 + l3 : ℝ) : ℂ) = ((B 1 - B 0 : ℝ) : ℂ) / ((sg : ℂ) * b) * ((NN R l2 l3 (t - u*(1-S)) (t + v*(1-S)) k : ℝ) : ℂ)
    have h1 : (sg : ℂ) * b * W k = (((B 1 - B 0) / (R + 1 + l2 + l3) * NN R l2 l3 (t - u*(1-S)) (t + v*(1-S)) k : ℝ) : ℂ) := by rw [hbW k, ← hB k]
    rw [div_mul_eq_mul_div, eq_div_iff sb]
    have h2 : (((B 1 - B 0) / (R + 1 + l2 + l3) * NN R l2 l3 (t - u*(1-S)) (t + v*(1-S)) k : ℝ) : ℂ) * ((R + 1 + l2 + l3 : ℝ) : ℂ)
        = ((B 1 - B 0 : ℝ) : ℂ) * ((NN R l2 l3 (t - u*(1-S)) (t + v*(1-S)) k : ℝ) : ℂ) := by
      rw [← ofReal_mul, ← ofReal_mul]; congr 1; field_simp
    linear_combination ((R + 1 + l2 + l3 : ℝ) : ℂ) * h1 + h2
end

/-- numbers of `p` that are not 0 -/
theorem cls_ne {p : Pt ℝ} {mu y0 y1 y2 y3 s2 s3 t2 t3 : ℝ} (hc : Cls p.R p.l2 p.l3 p.a2 p.a3 mu y0 y1 y2 y3 s2 s3 t2 t3) (hM : 0 < p.R + 1 + p.l2 + p.l3) :
    1 + p.toC.l2 * (1 + p.toC.a2) + p.toC.l3 * (1 + p.toC.a3) ≠ 0 ∧ p.toC.R + 1 + p.toC.l2 + p.toC.l3 ≠ 0 := by
  rw [toC_l2, toC_l3, toC_a2, toC_a3, toC_R]
  constructor
  · have h1 : 1 + p.l2 * (1 + p.a2) + p.l3 * (1 + p.a3) ≠ 0 := by
      intro h; have := hc.e0; rw [h, mul_zero] at this; exact zero_ne_one this
    exact_mod_cast h1
  · exact_mod_cast hM.ne'

theorem T1_link {p : Pt ℝ} {mu y0 y1 y2 y3 s2 s3 t2 t3 : ℝ} (hc : Cls p.R p.l2 p.l3 p.a2 p.a3 mu y0 y1 y2 y3 s2 s3 t2 t3) :
    p.toC.R * ff mu y0 y1 y2 y3 s2 s3 t2 t3 0 * -(1 + p.toC.l2 * (1 + p.toC.a2) + p.toC.l3 * (1 + p.toC.a3))
      + ff mu y0 y1 y2 y3 s2 s3 t2 t3 1 * (p.toC.R - p.toC.l2 * p.toC.a2 - p.toC.l3 * p.toC.a3)
      + p.toC.l2 * ff mu y0 y1 y2 y3 s2 s3 t2 t3 2 * ((p.toC.R - p.toC.l2 * p.toC.a2 - p.toC.l3 * p.toC.a3) + (p.toC.R + 1 + p.toC.l2 + p.toC.l3) * p.toC.a2)
      + p.toC.l3 * ff mu y0 y1 y2 y3 s2 s3 t2 t3 3 * ((p.toC.R - p.toC.l2 * p.toC.a2 - p.toC.l3 * p.toC.a3) + (p.toC.R + 1 + p.toC.l2 + p.toC.l3) * p.toC.a3) = 0 := by
  rw [toC_l2, toC_l3, toC_a2, toC_a3, toC_R]; exact T1_ff hc

section
variable {T S c v L R l2 l3 t u x12 x13 x02 x03 J : ℝ}

/-- **L5**: the theorem that the tile side takes -/
theorem first_order {A B m : Fin 4 → ℝ} {P : Fin 4 → Fin 4 → ℝ} {lam c0 : ℝ}
    (hs : P32S.Strip T S c v L R l2 l3 t u x12 x13 x02 x03 J) (hr : P32S.Rel A B m P lam S c v L R l2 l3 t u x12 x13 x02 x03)
    (hlam : lam = 1 / (m 0 + m 1 + m 2 + m 3)) (hD : C127Asm.MinkChainData C127Asm.epsMT_pmmppp A B m P lam c0) (hC : MinkK2.Vx.CoreLinkF A B m P c0)
    (hA1 : C127Asm.mBarA m A < A 1) :
    ∃ mu y0 y1 y2 y3 s2 s3 t2 t3 : ℝ, Cls R l2 l3 (t - u*(1+S)) (t + v*(1+S)) mu y0 y1 y2 y3 s2 s3 t2 t3 ∧
      ((∀ z : Un ℂ, Lin (ptR S c v L R t u x12 x13 x02 x03 J).toC ⟨0, 0, 0, 0, 0⟩ z → z = ⟨0, 0, 0, 0, 0⟩) →
        ∃ z : Un ℂ,
          Lin (ptR S c v L R t u x12 x13 x02 x03 J).toC (rhs1 (ptR S c v L R t u x12 x13 x02 x03 J).toC.om (Q0 R l2 l3 (ff mu y0 y1 y2 y3 s2 s3 t2 t3))
            (Q2 R l2 l3 (ff mu y0 y1 y2 y3 s2 s3 t2 t3)) (Q3 R l2 l3 (ff mu y0 y1 y2 y3 s2 s3 t2 t3))) z ∧
          HH (ptR S c v L R t u x12 x13 x02 x03 J).toC z (Q0 R l2 l3 (ff mu y0 y1 y2 y3 s2 s3 t2 t3)) (Q2 R l2 l3 (ff mu y0 y1 y2 y3 s2 s3 t2 t3))
            (Q3 R l2 l3 (ff mu y0 y1 y2 y3 s2 s3 t2 t3)) = 0) := by
  obtain ⟨mu, y0, y1, y2, y3, s2, s3, t2, t3, hCls, n0, n5, nu, e, La, en, Z, W, Pc, W0, W5, a, g, h, cc, kap, Z0, Z5, P05, D0, D5, ph, K⟩ :=
    link_of_main hs hr hlam hD hC hA1
  refine ⟨mu, y0, y1, y2, y3, s2, s3, t2, t3, hCls, fun hu => ?_⟩
  have e2 := strip_l2 hs
  have e3 := strip_l3 hs
  have M0 : 0 < (ptR S c v L R t u x12 x13 x02 x03 J).R + 1 + (ptR S c v L R t u x12 x13 x02 x03 J).l2 + (ptR S c v L R t u x12 x13 x02 x03 J).l3 := by
    rw [e2, e3]; show 0 < R + 1 + l2 + l3; have := hs.R0; have := hs.l2p; have := hs.l3p; linarith
  obtain ⟨hN, hM⟩ := cls_ne K.cls M0
  obtain ⟨⟨-, -, -, -, -, -, -, -, hHc⟩, -⟩ := K.germ
  obtain ⟨dz, dw, -, hrZ, hrW, hH⟩ := hHc (aug_of_unique K.units hN hM hu _)
  obtain ⟨z, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlin, hhh⟩ := first_of_rows K.units K.cj K.kap0 K.bB (T1_link K.cls) hrZ hrW hH
  rw [toC_l2, toC_l3, e2, e3] at hlin hhh
  exact ⟨z, hlin, hhh⟩
end

end P32L

#print axioms P32L.aug_of_unique
#print axioms P32L.first_of_rows
#print axioms P32L.link_of_main
#print axioms P32L.first_order

import WTube
import HpureVirialExterior_v1
noncomputable section

set_option autoImplicit false

/-!
# WKill.lean: the exclusions of the tile test are sound (kinds 0, 5, 3 and the flag `ns`)

All statements are at real base points `b ∈ PR` (two real parameters `|u|, |v| ≤ 1`).

* `killOk_sound`: kinds 0 and 5. No solution of the kite equations with positive masses in scope (`KiteSol`, `InScope`)
  has its seven numbers in the tube. For such a solution `n = t e` with a real `t ≥ 0`, so `n conj e` is real and not
  negative, and `Re ((p + i q) n conj e) < 0` with `p ≥ 0` is impossible.
* `nzOk_sound`: `d0 ≠ 0` and `d1 ≠ 0` on the tube.
* `E7_sg`: the mirror image `sg z` of a zero with `d0, d1 ≠ 0` is a zero.
* `mirOk_sound`: kind 3. The mirror image of the zero lies in the tube of the zero, hence is the zero, hence `W2`, `W3` are
  real.
-/

namespace F7W

open PTM PT PTM.Kill Finset Complex HpureVirialExterior

/-! ## Real base points -/

/-- the base point of the two parameters -/
noncomputable def bp (u v : ℝ) : ℕ → ℂ := fun i => if i = 0 then (u : ℂ) else if i = 1 then (v : ℂ) else 0

def PR : Set (ℕ → ℂ) := {b | ∃ u v : ℝ, |u| ≤ 1 ∧ |v| ≤ 1 ∧ b = bp u v}

theorem PR_sub : PR ⊆ PD 2 := by
  rintro b ⟨u, v, hu, hv, rfl⟩ i hi
  interval_cases i
  · simpa [bp] using hu
  · simpa [bp] using hv

theorem PR_real : ∀ b ∈ PR, ∀ i < 2, (b i).im = 0 := by
  rintro b ⟨u, v, -, -, rfl⟩ i hi
  interval_cases i <;> simp [bp]

section general

variable {n : ℕ} {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)} {P : Set (ℕ → ℂ)}

theorem tail_re_real_le (K : Finset (Fin n → ℕ)) (cr ci : (Fin n → ℕ) → ℤ) {b : ℕ → ℂ} (hb : b ∈ PD n)
    (hre : ∀ i < n, (b i).im = 0) :
    |(∑ a ∈ K, cz (cr a) (ci a) * monoV a b).re| ≤ ((∑ a ∈ K, (cr a).natAbs : ℕ) : ℝ) := by
  rw [Complex.re_sum, Nat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun a _ => ?_))
  have h1 : (cz (cr a) (ci a) * monoV a b).re = (cr a : ℝ) * (monoV a b).re := by
    rw [Complex.mul_re, cz_re, cz_im, monoV_im_real a hre]
    ring
  have h2 : |(monoV a b).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (monoV_norm_le a hb)
  rw [h1, abs_mul, Nat.cast_natAbs, Int.cast_abs]
  calc |(cr a : ℝ)| * |(monoV a b).re| ≤ |(cr a : ℝ)| * 1 := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = |(cr a : ℝ)| := mul_one _

/-- the real part at a real base point: digit 0 of the real numbers and the sum of the others -/
theorem re_near (D : DigitFacts ly L R) (hP : P ⊆ PD n) (hreal : ∀ b ∈ P, ∀ i < n, (b i).im = 0) {M : CM}
    {f : (ℕ → ℂ) → ℂ} (hM : Holds L P M f) (hL : M.L < ly.HALF) :
    ∀ b ∈ P, |(f b).re - (dig0 ly M.re : ℝ) / 2 ^ L.SC| ≤
      ((l1N ly M.re - (dig0 ly M.re).natAbs + M.e : ℕ) : ℝ) / 2 ^ L.SC := by
  obtain ⟨cr, ci, d0r, -, lr, -, he⟩ := holds_decode D hM hL
  have hsum : (cr 0).natAbs + ∑ a ∈ L.K.erase 0, (cr a).natAbs = ∑ a ∈ L.K, (cr a).natAbs :=
    Finset.add_sum_erase L.K (fun a => (cr a).natAbs) D.h0
  have hrest : ∑ a ∈ L.K, (cr a).natAbs - (cr 0).natAbs = ∑ a ∈ L.K.erase 0, (cr a).natAbs := by omega
  intro b hb
  have he' := he b hb
  rw [pval_split0 L.SC D.h0 cr ci b] at he'
  have hT := tail_re_real_le (L.K.erase 0) cr ci (hP hb) (hreal b hb)
  rw [d0r, lr, hrest]
  have hQ : (0 : ℝ) < 2 ^ L.SC := by positivity
  have h1 := (Complex.abs_re_le_norm _).trans he'
  have e : ((cz (cr 0) (ci 0) + ∑ a ∈ L.K.erase 0, cz (cr a) (ci a) * monoV a b) / 2 ^ L.SC : ℂ).re =
      ((cr 0 : ℝ) + (∑ a ∈ L.K.erase 0, cz (cr a) (ci a) * monoV a b).re) / 2 ^ L.SC := by
    have h2 : (2 : ℂ) ^ L.SC = ((2 ^ L.SC : ℝ) : ℂ) := by push_cast; rfl
    rw [h2, Complex.div_ofReal_re, Complex.add_re, cz_re]
  rw [Complex.sub_re, e] at h1
  have h3 : (f b).re - (cr 0 : ℝ) / 2 ^ L.SC =
      ((f b).re - ((cr 0 : ℝ) + (∑ a ∈ L.K.erase 0, cz (cr a) (ci a) * monoV a b).re) / 2 ^ L.SC) +
        (∑ a ∈ L.K.erase 0, cz (cr a) (ci a) * monoV a b).re / 2 ^ L.SC := by ring
  rw [h3]
  refine (abs_add_le _ _).trans ?_
  have h4 : |(∑ a ∈ L.K.erase 0, cz (cr a) (ci a) * monoV a b).re / 2 ^ L.SC| ≤
      ((∑ a ∈ L.K.erase 0, (cr a).natAbs : ℕ) : ℝ) / 2 ^ L.SC := by
    rw [abs_div, abs_of_pos hQ]
    gcongr
  have h5 : ((∑ a ∈ L.K.erase 0, (cr a).natAbs + M.e : ℕ) : ℝ) / 2 ^ L.SC =
      ((∑ a ∈ L.K.erase 0, (cr a).natAbs : ℕ) : ℝ) / 2 ^ L.SC + (M.e : ℝ) / 2 ^ L.SC := by
    rw [Nat.cast_add, add_div]
  rw [h5]
  linarith

theorem reNegR_sound (D : DigitFacts ly L R) (hP : P ⊆ PD n) (hreal : ∀ b ∈ P, ∀ i < n, (b i).im = 0) {M : CM}
    {f : (ℕ → ℂ) → ℂ} (hM : Holds L P M f) (hok : reNegR ly M = true) : ∀ b ∈ P, (f b).re < 0 := by
  simp only [reNegR, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq, Nat.sub_eq, natAbsI_eq, ile_eq, decide_eq_true_eq] at hok
  obtain ⟨hL, h0, hlt⟩ := hok
  intro b hb
  have h1 := (abs_le.mp (re_near D hP hreal hM hL b hb)).2
  have hQ : (0 : ℝ) < 2 ^ L.SC := by positivity
  have h2 : ((l1N ly M.re - (dig0 ly M.re).natAbs + M.e : ℕ) : ℝ) < ((dig0 ly M.re).natAbs : ℝ) := by exact_mod_cast hlt
  have h3 : ((dig0 ly M.re).natAbs : ℝ) = -(dig0 ly M.re : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact abs_of_nonpos (by exact_mod_cast h0)
  have h4 : ((l1N ly M.re - (dig0 ly M.re).natAbs + M.e : ℕ) : ℝ) / 2 ^ L.SC < -(dig0 ly M.re : ℝ) / 2 ^ L.SC := by
    rw [← h3]
    exact div_lt_div_of_pos_right h2 hQ
  have h5 : -(dig0 ly M.re : ℝ) / 2 ^ L.SC = -((dig0 ly M.re : ℝ) / 2 ^ L.SC) := neg_div _ _
  linarith

theorem holds_rot {M : CM} {f : (ℕ → ℂ) → ℂ} (p : ℕ) (q : ℤ) (hM : Holds L P M f) :
    Holds L P (rot p q M) (fun b => ((p : ℂ) + (q : ℂ) * I) * f b) := by
  refine holds_congr (holds_add (holds_smul (Int.ofNat p) hM) (holds_smul q (holds_timesI hM))) (fun b _ => ?_)
  rw [Int.ofNat_eq_natCast, Int.cast_natCast]
  ring

end general

section two

variable {ly : Lay} {L : SL 2} {R : Finset (Fin 2 → ℕ)}

theorem X2_bp (L : SL 2) (T : WTile) (u v : ℝ) :
    X2 L T (bp u v) = ((((T.x2c : ℝ) + T.hw2 * u) / 2 ^ L.SC : ℝ) : ℂ) := by
  simp [X2, bp]

theorem X3_bp (L : SL 2) (T : WTile) (u v : ℝ) :
    X3 L T (bp u v) = ((((T.x3c : ℝ) + T.hw3 * v) / 2 ^ L.SC : ℝ) : ℂ) := by
  simp [X3, bp]

/-- `z` lies in the tube of the tile over the base point `b` -/
def InT (ly : Lay) (L : SL 2) (T : WTile) (b : ℕ → ℂ) (z : Fin 7 → ℂ) : Prop :=
  ∀ i : Fin 7, ‖z i - cenT ly L T b i‖ ≤ (T.rad.getD i 0 : ℝ) / 2 ^ L.SC

/-- a program over the tube: the models of the nodes hold functions with the values of the nodes at `(b, z)` -/
theorem prog_tube (D : DigitFacts ly L R) {P : Set (ℕ → ℂ)} (hP : P ⊆ PD 2) (T : WTile)
    (hcen : (mkAll ly T.cen).2 = true) (hlen : T.cen.length = 7) (hrad : T.rad.length = 7) (Kp : List Node)
    (hWF : ProgWF 2 Kp)
    (hr : (evalP ly Kp (List.zipWith adde (mkAll ly T.cen).1 T.rad) (pinsOf ly T.x2c T.hw2 T.x3c T.hw3) []).2 = true)
    {b : ℕ → ℂ} (hb : b ∈ P) {z : Fin 7 → ℂ} (hz : InT ly L T b z) :
    ∃ g : ℕ → (ℕ → ℂ) → ℂ,
      (∀ k, Holds L P (nodeAt (evalP ly Kp (List.zipWith adde (mkAll ly T.cen).1 T.rad)
        (pinsOf ly T.x2c T.hw2 T.x3c T.hw3) []).1 k) (g k)) ∧
      ∀ k, g k b = semAt L.SC b (List.ofFn z) (pnv (X2 L T b) (X3 L T b)) Kp k :=
  (evalJ_tube evalPSoundSpec_closed D hP Kp 7 (mkAll ly T.cen).1 T.rad (pinsOf ly T.x2c T.hw2 T.x3c T.hw3) []
    (fun b => pnv (X2 L T b) (X3 L T b)) hWF (pins_hold D P T) hrad (by rw [mkAll_length]; exact hlen)
    (cenL ly L T.cen) (cenL_holds D P T.cen hcen) (fun r => ⟨_, by rw [List.getD_nil]; exact holds_zero L P⟩) hr b hb z
    (fun j => hz j)).2

theorem hone_of (D : DigitFacts ly L R) : ((Int.ofNat ly.ONE : ℤ) : ℂ) = 2 ^ L.SC := by
  rw [Int.ofNat_eq_natCast, D.hONE]
  norm_num

/-! ## Kinds 0 and 5 -/

/-- numerator and denominator of the exclusion of `kind` and `which` -/
noncomputable def nV (kind which : ℕ) (x y : ℂ) (z : Fin 7 → ℂ) : ℂ :=
  cond (Nat.beq kind 0)
    (cond (Nat.beq which 0) (2 * ((z 1 - y) * (iBv x y z - Nv x y z)))
      (cond (Nat.beq which 1) (2 * ((x - z 0) * (iBv x y z - Nv x y z)))
        (x * (4 * (d1v x y z * (iBv x y z * z 4 ^ 3 - Nv x y z))) - (2 * ((x - z 0) * (iBv x y z - Nv x y z))) * (y - x))))
    (cond (Nat.beq which 0) ((z 1 - y) * (1 - z 5 ^ 3))
      (cond (Nat.beq which 1) ((x - z 0) * (1 - z 3 ^ 3))
        (x * (2 * (d1v x y z * (z 4 ^ 3 - z 6 ^ 3))) - ((x - z 0) * (1 - z 3 ^ 3)) * (y - x))))

noncomputable def eV (kind which : ℕ) (x y : ℂ) (z : Fin 7 → ℂ) : ℂ :=
  cond (Nat.beq kind 0)
    (cond (Nat.beq which 0) (4 * (d1v x y z * (iBv x y z * z 2 ^ 3 - Nv x y z)))
      (4 * (d1v x y z * (iBv x y z * z 4 ^ 3 - Nv x y z))))
    (cond (Nat.beq which 0) (2 * (d1v x y z * (z 2 ^ 3 - z 6 ^ 3))) (2 * (d1v x y z * (z 4 ^ 3 - z 6 ^ 3))))

theorem wf_KP (kind which : ℕ) (one : ℤ) : ProgWF 2 (KP kind which one) := by
  unfold KP
  cases Nat.beq kind 0 <;> cases Nat.beq which 0 <;> cases Nat.beq which 1 <;> exact progWF_of_b rfl

theorem sem_KP {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (kind which : ℕ) (b : ℕ → ℂ) (x y : ℂ) (z : Fin 7 → ℂ) :
    semAt SC b (List.ofFn z) (pnv x y) (KP kind which one) ((KO kind which).getD 0 0) = nV kind which x y z ∧
      semAt SC b (List.ofFn z) (pnv x y) (KP kind which one) ((KO kind which).getD 1 0) = eV kind which x y z := by
  unfold KP KO nV eV
  cases Nat.beq kind 0 <;> cases Nat.beq which 0 <;> cases Nat.beq which 1
  · exact ⟨sem_K52n h b x y z, sem_K52e h b x y z⟩
  · exact ⟨sem_K51n h b x y z, sem_K51e h b x y z⟩
  · exact ⟨sem_K50n h b x y z, sem_K50e h b x y z⟩
  · exact ⟨sem_K50n h b x y z, sem_K50e h b x y z⟩
  · exact ⟨sem_K02n h b x y z, sem_K02e h b x y z⟩
  · exact ⟨sem_K01n h b x y z, sem_K01e h b x y z⟩
  · exact ⟨sem_K00n h b x y z, sem_K00e h b x y z⟩
  · exact ⟨sem_K00n h b x y z, sem_K00e h b x y z⟩

/-- the number test of the exclusion -/
theorem killOk_neg (D : DigitFacts ly L R) (T : WTile) (hcen : (mkAll ly T.cen).2 = true) (hlen : T.cen.length = 7)
    (hrad : T.rad.length = 7) (h : killOk ly T (pinsOf ly T.x2c T.hw2 T.x3c T.hw3) = true) {b : ℕ → ℂ} (hb : b ∈ PR)
    {z : Fin 7 → ℂ} (hz : InT ly L T b z) :
    ((((T.p : ℂ) + (T.q : ℂ) * I)) * (nV T.kind T.which (X2 L T b) (X3 L T b) z *
      (starRingEnd ℂ) (eV T.kind T.which (X2 L T b) (X3 L T b) z))).re < 0 := by
  simp only [killOk, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨g, hg, hgv⟩ := prog_tube D PR_sub T hcen hlen hrad _ (wf_KP _ _ _) h1 hb hz
  have hm := holds_mul D PR_sub (hg ((KO T.kind T.which).getD 0 0)) (holds_conjR PR_real (hg ((KO T.kind T.which).getD 1 0))) h2
  have h4 := reNegR_sound D PR_sub PR_real (holds_rot T.p T.q hm) h3 b hb
  obtain ⟨s1, s2⟩ := sem_KP (hone_of D) T.kind T.which b (X2 L T b) (X3 L T b) z
  rw [hgv, hgv, s1, s2] at h4
  exact h4

/-- the seven numbers of a solution -/
def kv (s : KiteSol) : Fin 7 → ℂ := ![s.W2, s.W3, s.v02, s.v12, s.v03, s.v13, s.v23]

theorem kv_iB (s : KiteSol) : iBv s.x2 s.x3 (kv s) = I * s.B := rfl
theorem kv_d0 (s : KiteSol) : d0v s.x2 s.x3 (kv s) = s.d0 := rfl
theorem kv_d1 (s : KiteSol) : d1v s.x2 s.x3 (kv s) = s.d1 := rfl

/-- `N = y (d1 - d0)` -/
theorem kv_N (s : KiteSol) : Nv s.x2 s.x3 (kv s) = s.y * (I * s.B) := by
  have h1 : (s.a - s.y) * s.d1 = (s.b - s.y) * s.d0 := s.hR1
  have h2 : s.d1 - s.d0 = I * s.B := by
    unfold KiteSol.d1 KiteSol.d0
    ring
  show s.d1 * s.a - s.d0 * s.b = _
  rw [← h2]
  linear_combination h1

theorem kv_m2 (s : KiteSol) : (s.M2 : ℂ) * s.d1 * (s.a - s.y) = (s.W3 - s.x3) * (1 - s.y) := s.hM2
theorem kv_m3 (s : KiteSol) : (s.M3 : ℂ) * s.d1 * (s.c - s.y) = (s.x2 - s.W2) * (1 - s.y) := s.hM3

theorem one_sub_y_ne (s : KiteSol) (hsc : s.InScope) : (1 : ℂ) - s.y ≠ 0 := by
  intro h0
  have hm := kv_m2 s
  rw [h0, mul_zero] at hm
  have hM2 : (s.M2 : ℂ) ≠ 0 := by exact_mod_cast hsc.2.2.1.ne'
  exact mul_ne_zero (mul_ne_zero hM2 s.hd1_ne) s.hay_ne hm

/-- the relation without `B` and `y` for body 2 -/
theorem kv_r2 (s : KiteSol) (hsc : s.InScope) : (s.M2 : ℂ) * (s.d1 * (s.a - s.e)) = (s.W3 - s.x3) * (1 - s.d) := by
  have h1 := one_sub_y_ne s hsc
  have h2 : (s.a - s.y) * (s.d - s.y) = (s.e - s.y) * (1 - s.y) := s.hR3
  have h3 := kv_m2 s
  refine mul_right_cancel₀ h1 ?_
  linear_combination (1 - s.d) * h3 + (s.M2 : ℂ) * s.d1 * h2

/-- the relation without `B` and `y` for body 3 -/
theorem kv_r3 (s : KiteSol) (hsc : s.InScope) : (s.M3 : ℂ) * (s.d1 * (s.c - s.e)) = (s.x2 - s.W2) * (1 - s.b) := by
  have h1 := one_sub_y_ne s hsc
  have r1 : (s.a - s.y) * s.d1 = (s.b - s.y) * s.d0 := s.hR1
  have r2 : (s.c - s.y) * s.d1 = (s.d - s.y) * s.d0 := s.hR2
  have h2 : (s.a - s.y) * (s.d - s.y) = (s.e - s.y) * (1 - s.y) := s.hR3
  have hsw : (s.b - s.y) * (s.c - s.y) = (s.a - s.y) * (s.d - s.y) := by
    refine mul_right_cancel₀ (mul_ne_zero s.hd0_ne s.hd1_ne : s.d0 * s.d1 ≠ 0) ?_
    linear_combination (s.b - s.y) * s.d0 * r2 - (s.d - s.y) * s.d0 * r1
  have h3 := kv_m3 s
  refine mul_right_cancel₀ h1 ?_
  linear_combination (1 - s.b) * h3 + (s.M3 : ℂ) * s.d1 * (hsw + h2)

/-- for a solution in scope the numerator is a nonnegative multiple of the denominator -/
theorem ratio (s : KiteSol) (hsc : s.InScope) (kind which : ℕ) :
    ∃ t : ℝ, 0 ≤ t ∧ nV kind which s.x2 s.x3 (kv s) = (t : ℂ) * eV kind which s.x2 s.x3 (kv s) := by
  obtain ⟨-, -, hM2, hM3, hgap⟩ := id hsc
  have g3 : 0 ≤ s.x2 - s.M3 / 2 * (s.x3 - s.x2) := by linarith
  have a2 := kv_m2 s
  have a3 := kv_m3 s
  have b2 := kv_r2 s hsc
  have b3 := kv_r3 s hsc
  have z0 : kv s 0 = s.W2 := rfl
  have z1 : kv s 1 = s.W3 := rfl
  have z2 : kv s 2 ^ 3 = s.a := rfl
  have z3 : kv s 3 ^ 3 = s.b := rfl
  have z4 : kv s 4 ^ 3 = s.c := rfl
  have z5 : kv s 5 ^ 3 = s.d := rfl
  have z6 : kv s 6 ^ 3 = s.e := rfl
  unfold nV eV
  rw [kv_N, kv_iB, kv_d1, z0, z1, z2, z3, z4, z5, z6]
  cases Nat.beq kind 0 <;> cases Nat.beq which 0 <;> cases Nat.beq which 1
  · refine ⟨_, g3, ?_⟩
    simp only [cond_false]
    push_cast
    linear_combination ((s.x3 : ℂ) - s.x2) * b3
  · refine ⟨s.M3 / 2, by linarith, ?_⟩
    simp only [cond_false, cond_true]
    push_cast
    linear_combination -b3
  · refine ⟨s.M2 / 2, by linarith, ?_⟩
    simp only [cond_false, cond_true]
    push_cast
    linear_combination -b2
  · refine ⟨s.M2 / 2, by linarith, ?_⟩
    simp only [cond_false, cond_true]
    push_cast
    linear_combination -b2
  · refine ⟨_, g3, ?_⟩
    simp only [cond_false, cond_true]
    push_cast
    linear_combination (2 * (I * s.B) * ((s.x3 : ℂ) - s.x2)) * a3
  · refine ⟨s.M3 / 2, by linarith, ?_⟩
    simp only [cond_false, cond_true]
    push_cast
    linear_combination (-2 * (I * s.B)) * a3
  · refine ⟨s.M2 / 2, by linarith, ?_⟩
    simp only [cond_true]
    push_cast
    linear_combination (-2 * (I * s.B)) * a2
  · refine ⟨s.M2 / 2, by linarith, ?_⟩
    simp only [cond_true]
    push_cast
    linear_combination (-2 * (I * s.B)) * a2

/-- **Kinds 0 and 5.** No solution in scope has its seven numbers in the tube. -/
theorem killOk_sound (D : DigitFacts ly L R) (T : WTile) (hcen : (mkAll ly T.cen).2 = true) (hlen : T.cen.length = 7)
    (hrad : T.rad.length = 7) (h : killOk ly T (pinsOf ly T.x2c T.hw2 T.x3c T.hw3) = true) {b : ℕ → ℂ} (hb : b ∈ PR)
    {z : Fin 7 → ℂ} (hz : InT ly L T b z) (s : KiteSol) (hsc : s.InScope) (hx : (s.x2 : ℂ) = X2 L T b)
    (hy : (s.x3 : ℂ) = X3 L T b) (hs : kv s = z) : False := by
  have h1 := killOk_neg D T hcen hlen hrad h hb hz
  obtain ⟨t, ht, hr⟩ := ratio s hsc T.kind T.which
  rw [← hx, ← hy, ← hs, hr] at h1
  have e : ((T.p : ℂ) + (T.q : ℂ) * I) * ((t : ℂ) * eV T.kind T.which s.x2 s.x3 (kv s) *
      (starRingEnd ℂ) (eV T.kind T.which s.x2 s.x3 (kv s))) =
      ((T.p * (t * normSq (eV T.kind T.which s.x2 s.x3 (kv s))) : ℝ) : ℂ) +
        ((T.q * (t * normSq (eV T.kind T.which s.x2 s.x3 (kv s))) : ℝ) : ℂ) * I := by
    have h2 := Complex.mul_conj (eV T.kind T.which s.x2 s.x3 (kv s))
    push_cast
    linear_combination ((T.p : ℂ) + (T.q : ℂ) * I) * (t : ℂ) * h2
  rw [e, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero] at h1
  have h3 : 0 ≤ (T.p : ℝ) * (t * normSq (eV T.kind T.which s.x2 s.x3 (kv s))) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg ht (normSq_nonneg _))
  linarith

/-! ## The flag `ns`: `d0 ≠ 0`, `d1 ≠ 0` -/

theorem nzOk_sound (D : DigitFacts ly L R) (T : WTile) (hcen : (mkAll ly T.cen).2 = true) (hlen : T.cen.length = 7)
    (hrad : T.rad.length = 7) (h : nzOk ly T (pinsOf ly T.x2c T.hw2 T.x3c T.hw3) = true) {b : ℕ → ℂ} (hb : b ∈ PR)
    {z : Fin 7 → ℂ} (hz : InT ly L T b z) : d0v (X2 L T b) (X3 L T b) z ≠ 0 ∧ d1v (X2 L T b) (X3 L T b) z ≠ 0 := by
  simp only [nzOk, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨g, hg, hgv⟩ := prog_tube D PR_sub T hcen hlen hrad _ (progWF_of_b rfl) h1 hb hz
  have hQ : (0 : ℝ) < ((1 : ℕ) : ℝ) / 2 ^ L.SC := by positivity
  have l1 := loOk_sound D PR_sub (hg _) h2 b hb
  have l2 := loOk_sound D PR_sub (hg _) h3 b hb
  rw [hgv] at l1 l2
  have s1 : semAt L.SC b (List.ofFn z) (pnv (X2 L T b) (X3 L T b)) (D01P (Int.ofNat ly.ONE)) (D01O.getD 0 0) = _ :=
    sem_D0 (hone_of D) b (X2 L T b) (X3 L T b) z
  have s2 : semAt L.SC b (List.ofFn z) (pnv (X2 L T b) (X3 L T b)) (D01P (Int.ofNat ly.ONE)) (D01O.getD 1 0) = _ :=
    sem_D1 (hone_of D) b (X2 L T b) (X3 L T b) z
  rw [s1] at l1
  rw [s2] at l2
  constructor
  · intro h0
    rw [h0, mul_zero, norm_zero] at l1
    linarith
  · intro h0
    rw [h0, mul_zero, norm_zero] at l2
    linarith

/-! ## The mirror image -/

/-- the mirror image -/
noncomputable def sg (z : Fin 7 → ℂ) : Fin 7 → ℂ :=
  ![(starRingEnd ℂ) (z 0), (starRingEnd ℂ) (z 1), (starRingEnd ℂ) (z 3), (starRingEnd ℂ) (z 2), (starRingEnd ℂ) (z 5),
    (starRingEnd ℂ) (z 4), (starRingEnd ℂ) (z 6)]

theorem iBv_sg (x y : ℝ) (z : Fin 7 → ℂ) : iBv x y (sg z) = -(starRingEnd ℂ) (iBv x y z) := by
  show I * ((y : ℂ) * (starRingEnd ℂ) (z 0) - (x : ℂ) * (starRingEnd ℂ) (z 1)) = _
  simp only [iBv, map_mul, map_sub, Complex.conj_I, Complex.conj_ofReal]
  ring

theorem d0v_sg (x y : ℝ) (z : Fin 7 → ℂ) : d0v x y (sg z) = (starRingEnd ℂ) (d1v x y z) := by
  unfold d0v d1v
  rw [iBv_sg]
  show ((starRingEnd ℂ) (z 0) - (starRingEnd ℂ) (z 1) - (x : ℂ) + (y : ℂ) - -(starRingEnd ℂ) (iBv x y z)) / 2 = _
  simp only [map_div₀, map_sub, map_add, Complex.conj_ofReal, map_ofNat]
  ring

theorem d1v_sg (x y : ℝ) (z : Fin 7 → ℂ) : d1v x y (sg z) = (starRingEnd ℂ) (d0v x y z) := by
  unfold d0v d1v
  rw [iBv_sg]
  show ((starRingEnd ℂ) (z 0) - (starRingEnd ℂ) (z 1) - (x : ℂ) + (y : ℂ) + -(starRingEnd ℂ) (iBv x y z)) / 2 = _
  simp only [map_div₀, map_sub, map_add, Complex.conj_ofReal, map_ofNat]
  ring

theorem d1_sub_d0 (x y : ℂ) (z : Fin 7 → ℂ) : d1v x y z - d0v x y z = iBv x y z := by
  unfold d1v d0v
  ring

/-- the mirror image of a zero with `d0, d1 ≠ 0` is a zero -/
theorem E7_sg (x y : ℝ) (z : Fin 7 → ℂ) (h : ∀ i < 7, E7 x y z i = 0) (h0 : d0v x y z ≠ 0) (h1 : d1v x y z ≠ 0) :
    ∀ i < 7, E7 x y (sg z) i = 0 := by
  have e0 : z 2 ^ 2 * ((I - x) * (I - z 0)) + 4 = 0 := h 0 (by norm_num)
  have e1 : z 3 ^ 2 * ((-I - x) * (-I - z 0)) + 4 = 0 := h 1 (by norm_num)
  have e2 : z 4 ^ 2 * ((I - y) * (I - z 1)) + 4 = 0 := h 2 (by norm_num)
  have e3 : z 5 ^ 2 * ((-I - y) * (-I - z 1)) + 4 = 0 := h 3 (by norm_num)
  have e4 : z 6 ^ 2 * (((x : ℂ) - y) * (z 0 - z 1)) + 4 = 0 := h 4 (by norm_num)
  have e5 : d1v x y z * (z 2 ^ 3 - z 4 ^ 3) - d0v x y z * (z 3 ^ 3 - z 5 ^ 3) = 0 := h 5 (by norm_num)
  have e6 : iBv x y z * (z 2 ^ 3 * z 5 ^ 3 - z 6 ^ 3) - Nv x y z * (z 2 ^ 3 + z 5 ^ 3 - z 6 ^ 3 - 1) = 0 := h 6 (by norm_num)
  intro i hi
  interval_cases i
  · show (starRingEnd ℂ) (z 3) ^ 2 * ((I - x) * (I - (starRingEnd ℂ) (z 0))) + 4 = 0
    have hc := congrArg (starRingEnd ℂ) e1
    simp only [map_add, map_mul, map_pow, map_sub, map_neg, Complex.conj_I, Complex.conj_ofReal, map_ofNat, map_zero] at hc
    linear_combination hc
  · show (starRingEnd ℂ) (z 2) ^ 2 * ((-I - x) * (-I - (starRingEnd ℂ) (z 0))) + 4 = 0
    have hc := congrArg (starRingEnd ℂ) e0
    simp only [map_add, map_mul, map_pow, map_sub, Complex.conj_I, Complex.conj_ofReal, map_ofNat, map_zero] at hc
    linear_combination hc
  · show (starRingEnd ℂ) (z 5) ^ 2 * ((I - y) * (I - (starRingEnd ℂ) (z 1))) + 4 = 0
    have hc := congrArg (starRingEnd ℂ) e3
    simp only [map_add, map_mul, map_pow, map_sub, map_neg, Complex.conj_I, Complex.conj_ofReal, map_ofNat, map_zero] at hc
    linear_combination hc
  · show (starRingEnd ℂ) (z 4) ^ 2 * ((-I - y) * (-I - (starRingEnd ℂ) (z 1))) + 4 = 0
    have hc := congrArg (starRingEnd ℂ) e2
    simp only [map_add, map_mul, map_pow, map_sub, Complex.conj_I, Complex.conj_ofReal, map_ofNat, map_zero] at hc
    linear_combination hc
  · show (starRingEnd ℂ) (z 6) ^ 2 * (((x : ℂ) - y) * ((starRingEnd ℂ) (z 0) - (starRingEnd ℂ) (z 1))) + 4 = 0
    have hc := congrArg (starRingEnd ℂ) e4
    simp only [map_add, map_mul, map_pow, map_sub, Complex.conj_ofReal, map_ofNat, map_zero] at hc
    linear_combination hc
  · show d1v x y (sg z) * ((starRingEnd ℂ) (z 3) ^ 3 - (starRingEnd ℂ) (z 5) ^ 3) -
      d0v x y (sg z) * ((starRingEnd ℂ) (z 2) ^ 3 - (starRingEnd ℂ) (z 4) ^ 3) = 0
    rw [d0v_sg, d1v_sg]
    have hc := congrArg (starRingEnd ℂ) e5
    simp only [map_sub, map_mul, map_pow, map_zero] at hc
    linear_combination -hc
  · -- the last equation in terms of b and c in place of a and d
    have hb := d1_sub_d0 x y z
    have hN : Nv x y z = d1v x y z * z 2 ^ 3 - d0v x y z * z 3 ^ 3 := rfl
    have alt : iBv x y z * (z 3 ^ 3 * z 4 ^ 3 - z 6 ^ 3) - Nv x y z * (z 3 ^ 3 + z 4 ^ 3 - z 6 ^ 3 - 1) = 0 := by
      refine (mul_eq_zero.mp (?_ : d0v x y z * d1v x y z * _ = 0)).resolve_left (mul_ne_zero h0 h1)
      rw [hN, ← hb] at e6 ⊢
      linear_combination (d1v x y z * d0v x y z * (z 2 ^ 3 - z 3 ^ 3) + d0v x y z * (z 3 ^ 3 * (d1v x y z - d0v x y z) -
        (d1v x y z * z 2 ^ 3 - d0v x y z * z 3 ^ 3)) - d1v x y z * (z 2 ^ 3 * (d1v x y z - d0v x y z) -
        (d1v x y z * z 2 ^ 3 - d0v x y z * z 3 ^ 3))) * e5 + d0v x y z * d1v x y z * e6
    show iBv x y (sg z) * ((starRingEnd ℂ) (z 3) ^ 3 * (starRingEnd ℂ) (z 4) ^ 3 - (starRingEnd ℂ) (z 6) ^ 3) -
      (d1v x y (sg z) * (starRingEnd ℂ) (z 3) ^ 3 - d0v x y (sg z) * (starRingEnd ℂ) (z 2) ^ 3) *
        ((starRingEnd ℂ) (z 3) ^ 3 + (starRingEnd ℂ) (z 4) ^ 3 - (starRingEnd ℂ) (z 6) ^ 3 - 1) = 0
    rw [iBv_sg, d0v_sg, d1v_sg]
    have hc := congrArg (starRingEnd ℂ) alt
    rw [hN] at hc
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_zero] at hc
    linear_combination -hc

/-- the mirror image of a point within the inner radii lies in the tube -/
theorem mirOk_sound (D : DigitFacts ly L R) (T : WTile) (hcen : (mkAll ly T.cen).2 = true) (h : mirOk ly T = true)
    {b : ℕ → ℂ} (hb : b ∈ PR) {z : Fin 7 → ℂ}
    (hz : ∀ i : Fin 7, ‖z i - cenT ly L T b i‖ ≤ (T.inr.getD i 0 : ℝ) / 2 ^ L.SC) : InT ly L T b (sg z) := by
  have key : ∀ (i j : Fin 7), (norm ly (sub (conjR ((mkAll ly T.cen).1.getD i zero)) ((mkAll ly T.cen).1.getD j zero))).2 = true →
      hi (norm ly (sub (conjR ((mkAll ly T.cen).1.getD i zero)) ((mkAll ly T.cen).1.getD j zero))).1 + T.inr.getD i 0 ≤
        T.rad.getD j 0 → ‖(starRingEnd ℂ) (z i) - cenT ly L T b j‖ ≤ (T.rad.getD j 0 : ℝ) / 2 ^ L.SC := by
    intro i j h1 h2
    have h3 := holds_norm D (holds_sub (holds_conjR PR_real (cenL_holds D PR T.cen hcen i)) (cenL_holds D PR T.cen hcen j)) h1
    have h4 := hi_spec h3 PR_sub b hb
    have h5 : ‖(starRingEnd ℂ) (z i) - (starRingEnd ℂ) (cenL ly L T.cen i b)‖ ≤ (T.inr.getD i 0 : ℝ) / 2 ^ L.SC := by
      rw [← map_sub, Complex.norm_conj]
      exact hz i
    have h6 : ((hi (norm ly (sub (conjR ((mkAll ly T.cen).1.getD i zero)) ((mkAll ly T.cen).1.getD j zero))).1 +
        T.inr.getD i 0 : ℕ) : ℝ) ≤ ((T.rad.getD j 0 : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h6
    calc ‖(starRingEnd ℂ) (z i) - cenT ly L T b j‖ ≤ ‖(starRingEnd ℂ) (z i) - (starRingEnd ℂ) (cenL ly L T.cen i b)‖ +
          ‖(starRingEnd ℂ) (cenL ly L T.cen i b) - cenL ly L T.cen j b‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (T.inr.getD i 0 : ℝ) / 2 ^ L.SC + _ := add_le_add h5 h4
      _ = ((hi (norm ly (sub (conjR ((mkAll ly T.cen).1.getD i zero)) ((mkAll ly T.cen).1.getD j zero))).1 : ℝ) +
            (T.inr.getD i 0 : ℝ)) / 2 ^ L.SC := by ring
      _ ≤ (T.rad.getD j 0 : ℝ) / 2 ^ L.SC := div_le_div_of_nonneg_right h6 (by positivity)
  simp only [mirOk, List.all_cons, List.all_nil, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq, and_true] at h
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := h
  intro i
  fin_cases i
  · exact key 0 0 c0.1 c0.2
  · exact key 1 1 c1.1 c1.2
  · exact key 3 2 c2.1 c2.2
  · exact key 2 3 c3.1 c3.2
  · exact key 5 4 c4.1 c4.2
  · exact key 4 5 c5.1 c5.2
  · exact key 6 6 c6.1 c6.2

end two

end F7W

#print axioms F7W.killOk_sound
#print axioms F7W.nzOk_sound
#print axioms F7W.E7_sg
#print axioms F7W.mirOk_sound

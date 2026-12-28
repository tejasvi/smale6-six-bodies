import L4
import MD3

set_option autoImplicit false

/-!
# T4A.lean: the pair terms of the order four condition in the frame

`Cx x y = x + i y`. `qz_pair`, `qw_pair`, `qt_pair`: the terms `qzP`, `qwP`, `qtP` of the full proof for a pair with `s P = Ph`, `Z = c M zeta`, `W = c' M omega` and
the ratios `dz / Z = theta r`, `dw / W = theta sigma`, `ez / Z = theta^2 / 8 e`, `ew / W = theta^2 / 8 f`.
`rhsZ2_cs`, `rhsW2_cs`: the forcing of the second solution is conjugate symmetric. `rhsZ2_i`, `rhsW2_i`: its values as sums of three pairs.
-/

namespace KST.Ty

open KSM KS KSB

/-! ### complex numbers as pairs -/

/-- `x + i y` -/
noncomputable def Cx (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * Complex.I

theorem cx_mul (a b c d : ℝ) : Cx a b * Cx c d = Cx (a * c - b * d) (a * d + b * c) := by
  unfold Cx; push_cast; linear_combination ((b : ℂ) * d) * Complex.I_sq
theorem cx_add (a b c d : ℝ) : Cx a b + Cx c d = Cx (a + c) (b + d) := by unfold Cx; push_cast; ring
theorem cx_sub (a b c d : ℝ) : Cx a b - Cx c d = Cx (a - c) (b - d) := by unfold Cx; push_cast; ring
theorem cx_smul (r a b : ℝ) : (r : ℂ) * Cx a b = Cx (r * a) (r * b) := by unfold Cx; push_cast; ring
theorem cx_conj (a b : ℝ) : starRingEnd ℂ (Cx a b) = Cx a (-b) := by
  unfold Cx; rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
theorem cx_two (a b : ℝ) : Cx a b + starRingEnd ℂ (Cx a b) = ((2 * a : ℝ) : ℂ) := by rw [cx_conj]; unfold Cx; push_cast; ring
theorem cx_zero (a : ℝ) : Cx a 0 = (a : ℂ) := by unfold Cx; push_cast; ring

/-! ### one pair -/

theorem qz_neg (Z W P a b : ℂ) : qzP (-Z) (-W) P (-a) (-b) = -qzP Z W P a b := by unfold qzP; rw [neg_div_neg_eq, neg_div_neg_eq]; ring
theorem qw_neg (Z W P a b : ℂ) : qwP (-Z) (-W) P (-a) (-b) = -qwP Z W P a b := by unfold qwP; rw [neg_div_neg_eq, neg_div_neg_eq]; ring

theorem qz_pair {m0 M c s θ : ℝ} {P Ph Z W a b ζ r σ : ℂ} (hs : s ≠ 0) (hs3 : s ^ 3 = m0 * M) (hP : (s : ℂ) * P = Ph) (hZ : Z = (c : ℂ) * M * ζ)
    (hr : a / Z = θ * r) (hσ : b / W = θ * σ) :
    (m0 : ℂ) * qzP Z W P a b = ((c * (θ ^ 2 / 8) : ℝ) : ℂ) * (Ph ^ 3 * (ζ * (((3 : ℝ) : ℂ) * (r * r) + ((6 : ℝ) : ℂ) * (r * σ) + ((15 : ℝ) : ℂ) * (σ * σ)))) := by
  have hs3C : (s : ℂ) ^ 3 = m0 * M := by exact_mod_cast hs3
  have h3 : (s : ℂ) ^ 3 ≠ 0 := pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hs)
  apply mul_left_cancel₀ h3
  unfold qzP
  rw [hr, hσ, ← hP, hZ]
  push_cast
  linear_combination -((s : ℂ) ^ 3 * P ^ 3 * c * ζ * (θ : ℂ) ^ 2 / 8 * (3 * r ^ 2 + 6 * r * σ + 15 * σ ^ 2)) * hs3C

theorem qw_pair {m0 M c' s θ : ℝ} {P Ph Z W a b ω r σ : ℂ} (hs : s ≠ 0) (hs3 : s ^ 3 = m0 * M) (hP : (s : ℂ) * P = Ph) (hW : W = (c' : ℂ) * M * ω)
    (hr : a / Z = θ * r) (hσ : b / W = θ * σ) :
    (m0 : ℂ) * qwP Z W P a b = ((c' * (θ ^ 2 / 8) : ℝ) : ℂ) * (Ph ^ 3 * (ω * (((15 : ℝ) : ℂ) * (r * r) + ((6 : ℝ) : ℂ) * (r * σ) + ((3 : ℝ) : ℂ) * (σ * σ)))) := by
  have hs3C : (s : ℂ) ^ 3 = m0 * M := by exact_mod_cast hs3
  have h3 : (s : ℂ) ^ 3 ≠ 0 := pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hs)
  apply mul_left_cancel₀ h3
  unfold qwP
  rw [hr, hσ, ← hP, hW]
  push_cast
  linear_combination -((s : ℂ) ^ 3 * P ^ 3 * c' * ω * (θ : ℂ) ^ 2 / 8 * (15 * r ^ 2 + 6 * r * σ + 3 * σ ^ 2)) * hs3C

/-- the bracket of the order four pair term, grouped as in the program -/
noncomputable def qX (r σ e f : ℂ) : ℂ :=
  ((3 : ℝ) : ℂ) * ((((5 : ℝ) : ℂ) * (r * r) + ((2 : ℝ) : ℂ) * (r * σ) + σ * σ) * e * ((1 / 2 : ℝ) : ℂ)) +
      ((3 : ℝ) : ℂ) * ((r * r + ((2 : ℝ) : ℂ) * (r * σ) + ((5 : ℝ) : ℂ) * (σ * σ)) * f * ((1 / 2 : ℝ) : ℂ)) -
    (((35 : ℝ) : ℂ) * (r * r) + ((20 : ℝ) : ℂ) * (r * σ) + ((18 : ℝ) : ℂ) * (σ * σ)) * (r * r) - (((20 : ℝ) : ℂ) * (r * σ) + ((35 : ℝ) : ℂ) * (σ * σ)) * (σ * σ)

theorem qt_pair {s θ : ℝ} {P Ph Z W a b e f r σ x y : ℂ} (hP : (s : ℂ) * P = Ph) (hr : a / Z = θ * r) (hσ : b / W = θ * σ) (hx : e / Z = ((θ ^ 2 / 8 : ℝ) : ℂ) * x)
    (hy : f / W = ((θ ^ 2 / 8 : ℝ) : ℂ) * y) : (s : ℂ) * qtP Z W P a b e f = ((θ ^ 4 / 16 : ℝ) : ℂ) * (Ph * qX r σ x y) := by
  unfold qtP qX
  rw [hr, hσ, hx, hy, ← hP]
  push_cast
  ring

/-! ### conjugate symmetry -/

theorem qz_conj (Z W P a b : ℂ) : starRingEnd ℂ (qzP Z W P a b) = qzP (starRingEnd ℂ Z) (starRingEnd ℂ W) (starRingEnd ℂ P) (starRingEnd ℂ a) (starRingEnd ℂ b) := by
  unfold qzP; simp only [map_mul, map_add, map_pow, map_div₀, map_ofNat]
theorem qw_conj (Z W P a b : ℂ) : starRingEnd ℂ (qwP Z W P a b) = qwP (starRingEnd ℂ Z) (starRingEnd ℂ W) (starRingEnd ℂ P) (starRingEnd ℂ a) (starRingEnd ℂ b) := by
  unfold qwP; simp only [map_mul, map_add, map_pow, map_div₀, map_ofNat]
theorem qt_conj (Z W P a b e f : ℂ) : starRingEnd ℂ (qtP Z W P a b e f) =
    qtP (starRingEnd ℂ Z) (starRingEnd ℂ W) (starRingEnd ℂ P) (starRingEnd ℂ a) (starRingEnd ℂ b) (starRingEnd ℂ e) (starRingEnd ℂ f) := by
  unfold qtP; simp only [map_mul, map_add, map_sub, map_pow, map_div₀, map_ofNat, map_one]

section sym

variable {m : Fin 4 → ℝ} {Z W dz dw b : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ}

theorem rhsZ2_cs (hm : ∀ i, m (Equiv.swap 0 1 i) = m i) (hZ : ∀ i, Z (Equiv.swap 0 1 i) = starRingEnd ℂ (Z i)) (hW : ∀ i, W (Equiv.swap 0 1 i) = starRingEnd ℂ (W i))
    (hP : ∀ i j, i ≠ j → P (Equiv.swap 0 1 i) (Equiv.swap 0 1 j) = starRingEnd ℂ (P i j)) (hdz : ∀ i, dz (Equiv.swap 0 1 i) = starRingEnd ℂ (dz i))
    (hdw : ∀ i, dw (Equiv.swap 0 1 i) = starRingEnd ℂ (dw i)) (i : Fin 4) : starRingEnd ℂ (rhsZ2 m Z W P dz dw (Equiv.swap 0 1 i)) = rhsZ2 m Z W P dz dw i := by
  unfold rhsZ2
  rw [map_sum, ← Equiv.sum_comp (Equiv.swap (0 : Fin 4) 1)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : j = i
  · rw [ite_eq_left hij, ite_eq_left (by rw [hij]), map_zero]
  · rw [ite_eq_right hij, ite_eq_right (fun h => hij ((Equiv.swap (0 : Fin 4) 1).injective h))]
    simp only [map_mul, qz_conj, map_sub, Complex.conj_ofReal, hm, hZ, hW, hdz, hdw, hP i j (Ne.symm hij), Complex.conj_conj]

theorem rhsW2_cs (hm : ∀ i, m (Equiv.swap 0 1 i) = m i) (hZ : ∀ i, Z (Equiv.swap 0 1 i) = starRingEnd ℂ (Z i)) (hW : ∀ i, W (Equiv.swap 0 1 i) = starRingEnd ℂ (W i))
    (hP : ∀ i j, i ≠ j → P (Equiv.swap 0 1 i) (Equiv.swap 0 1 j) = starRingEnd ℂ (P i j)) (hdz : ∀ i, dz (Equiv.swap 0 1 i) = starRingEnd ℂ (dz i))
    (hdw : ∀ i, dw (Equiv.swap 0 1 i) = starRingEnd ℂ (dw i)) (hb : ∀ i, starRingEnd ℂ (b (Equiv.swap 0 1 i)) = b i) (i : Fin 4) :
    starRingEnd ℂ (rhsW2 m Z W P b dz dw (Equiv.swap 0 1 i)) = rhsW2 m Z W P b dz dw i := by
  unfold rhsW2
  rw [map_sub, map_sum, ← Equiv.sum_comp (Equiv.swap (0 : Fin 4) 1)]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    by_cases hij : j = i
    · rw [ite_eq_left hij, ite_eq_left (by rw [hij]), map_zero]
    · rw [ite_eq_right hij, ite_eq_right (fun h => hij ((Equiv.swap (0 : Fin 4) 1).injective h))]
      simp only [map_mul, qw_conj, map_sub, Complex.conj_ofReal, hm, hZ, hW, hdz, hdw, hP i j (Ne.symm hij), Complex.conj_conj]
  · simp only [map_mul, map_div₀, map_ofNat, hb, hdz, hZ, Complex.conj_conj]

end sym

/-! ### the three rows -/

section rows

variable (m0 m2 m3 : ℝ) (Z W : Fin 4 → ℂ) (P : Fin 4 → Fin 4 → ℂ) (b dz dw : Fin 4 → ℂ)

/-- the pair terms of the rows Z and W -/
noncomputable abbrev z2p (i j : Fin 4) : ℂ := qzP (Z i - Z j) (W i - W j) (P i j) (dz i - dz j) (dw i - dw j)
noncomputable abbrev w2p (i j : Fin 4) : ℂ := qwP (Z i - Z j) (W i - W j) (P i j) (dz i - dz j) (dw i - dw j)

theorem z2p_symm (hs : ∀ i j, P i j = P j i) (i j : Fin 4) : z2p Z W P dz dw i j = -z2p Z W P dz dw j i := by
  unfold z2p; rw [hs i j, ← qz_neg, neg_sub, neg_sub, neg_sub, neg_sub]
theorem w2p_symm (hs : ∀ i j, P i j = P j i) (i j : Fin 4) : w2p Z W P dz dw i j = -w2p Z W P dz dw j i := by
  unfold w2p; rw [hs i j, ← qw_neg, neg_sub, neg_sub, neg_sub, neg_sub]

theorem rhsZ2_0 : rhsZ2 ![m0, m0, m2, m3] Z W P dz dw 0 =
    (m0 : ℂ) * (m0 * z2p Z W P dz dw 0 1) + (m0 : ℂ) * (m2 * z2p Z W P dz dw 0 2) + (m0 : ℂ) * (m3 * z2p Z W P dz dw 0 3) := by
  unfold rhsZ2
  rw [Fin.sum_univ_four, ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
  show 0 + (m0 : ℂ) * (m0 : ℂ) * _ + (m0 : ℂ) * (m2 : ℂ) * _ + (m0 : ℂ) * (m3 : ℂ) * _ = _
  ring

theorem rhsZ2_2 (hs : ∀ i j, P i j = P j i) : rhsZ2 ![m0, m0, m2, m3] Z W P dz dw 2 =
    -((m2 : ℂ) * (m0 * z2p Z W P dz dw 0 2)) - (m2 : ℂ) * (m0 * z2p Z W P dz dw 1 2) + (m2 : ℂ) * (m3 * z2p Z W P dz dw 2 3) := by
  have e0 := z2p_symm Z W P dz dw hs 2 0
  have e1 := z2p_symm Z W P dz dw hs 2 1
  unfold rhsZ2
  rw [Fin.sum_univ_four, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by decide)]
  show (m2 : ℂ) * (m0 : ℂ) * z2p Z W P dz dw 2 0 + (m2 : ℂ) * (m0 : ℂ) * z2p Z W P dz dw 2 1 + 0 + (m2 : ℂ) * (m3 : ℂ) * z2p Z W P dz dw 2 3 = _
  rw [e0, e1]; ring

theorem rhsZ2_3 (hs : ∀ i j, P i j = P j i) : rhsZ2 ![m0, m0, m2, m3] Z W P dz dw 3 =
    -((m3 : ℂ) * (m0 * z2p Z W P dz dw 0 3)) - (m3 : ℂ) * (m0 * z2p Z W P dz dw 1 3) - (m3 : ℂ) * (m2 * z2p Z W P dz dw 2 3) := by
  have e0 := z2p_symm Z W P dz dw hs 3 0
  have e1 := z2p_symm Z W P dz dw hs 3 1
  have e2 := z2p_symm Z W P dz dw hs 3 2
  unfold rhsZ2
  rw [Fin.sum_univ_four, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
  show (m3 : ℂ) * (m0 : ℂ) * z2p Z W P dz dw 3 0 + (m3 : ℂ) * (m0 : ℂ) * z2p Z W P dz dw 3 1 + (m3 : ℂ) * (m2 : ℂ) * z2p Z W P dz dw 3 2 + 0 = _
  rw [e0, e1, e2]; ring

theorem rhsW2_0 : rhsW2 ![m0, m0, m2, m3] Z W P b dz dw 0 =
    (m0 : ℂ) * (m0 * w2p Z W P dz dw 0 1) + (m0 : ℂ) * (m2 * w2p Z W P dz dw 0 2) + (m0 : ℂ) * (m3 * w2p Z W P dz dw 0 3) - 3 / 2 * (b 0 * (dz 0 / Z 0)) := by
  unfold rhsW2
  rw [Fin.sum_univ_four, ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
  show 0 + (m0 : ℂ) * (m0 : ℂ) * _ + (m0 : ℂ) * (m2 : ℂ) * _ + (m0 : ℂ) * (m3 : ℂ) * _ - _ = _
  ring

theorem rhsW2_2 (hs : ∀ i j, P i j = P j i) : rhsW2 ![m0, m0, m2, m3] Z W P b dz dw 2 =
    -((m2 : ℂ) * (m0 * w2p Z W P dz dw 0 2)) - (m2 : ℂ) * (m0 * w2p Z W P dz dw 1 2) + (m2 : ℂ) * (m3 * w2p Z W P dz dw 2 3) - 3 / 2 * (b 2 * (dz 2 / Z 2)) := by
  have e0 := w2p_symm Z W P dz dw hs 2 0
  have e1 := w2p_symm Z W P dz dw hs 2 1
  unfold rhsW2
  rw [Fin.sum_univ_four, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by decide)]
  show (m2 : ℂ) * (m0 : ℂ) * w2p Z W P dz dw 2 0 + (m2 : ℂ) * (m0 : ℂ) * w2p Z W P dz dw 2 1 + 0 + (m2 : ℂ) * (m3 : ℂ) * w2p Z W P dz dw 2 3 - _ = _
  rw [e0, e1]; ring

theorem rhsW2_3 (hs : ∀ i j, P i j = P j i) : rhsW2 ![m0, m0, m2, m3] Z W P b dz dw 3 =
    -((m3 : ℂ) * (m0 * w2p Z W P dz dw 0 3)) - (m3 : ℂ) * (m0 * w2p Z W P dz dw 1 3) - (m3 : ℂ) * (m2 * w2p Z W P dz dw 2 3) - 3 / 2 * (b 3 * (dz 3 / Z 3)) := by
  have e0 := w2p_symm Z W P dz dw hs 3 0
  have e1 := w2p_symm Z W P dz dw hs 3 1
  have e2 := w2p_symm Z W P dz dw hs 3 2
  unfold rhsW2
  rw [Fin.sum_univ_four, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
  show (m3 : ℂ) * (m0 : ℂ) * w2p Z W P dz dw 3 0 + (m3 : ℂ) * (m0 : ℂ) * w2p Z W P dz dw 3 1 + (m3 : ℂ) * (m2 : ℂ) * w2p Z W P dz dw 3 2 + 0 - _ = _
  rw [e0, e1, e2]; ring

end rows

end KST.Ty

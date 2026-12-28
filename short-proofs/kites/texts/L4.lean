import L3

set_option autoImplicit false

/-!
# L4.lean: from conjugate symmetric solutions to all complex solutions

`cs v = conj (v o swap 0 1)`. A solution of the linear rows is `v1 + i v2` with `v1, v2` conjugate symmetric, `v1` has the forcing, `v2` has none.
* `lin_inj`: `D3 /= 0`: the homogeneous rows have only the scaling `(t Z, -t W)`.
* `form_value`: `(sum b'_k dz_k) D3 = cst * H (f, f')` with `cst > 0`.
-/

namespace KSB

open KS KSM

/-! ### the conjugation -/

/-- conjugation with exchange of the bodies 0 and 1 -/
noncomputable def cs (f : Fin 4 → ℂ) : Fin 4 → ℂ := fun i => starRingEnd ℂ (f (Equiv.swap 0 1 i))

theorem rowZ_lin (m : Fin 4 → ℝ) (Z W : Fin 4 → ℂ) (P : Fin 4 → Fin 4 → ℂ) (a b : ℂ) (f f' g g' : Fin 4 → ℂ) (i : Fin 4) :
    K4LinRowZ m Z W P (fun i => a * f i + b * g i) (fun i => a * f' i + b * g' i) i = a * K4LinRowZ m Z W P f f' i + b * K4LinRowZ m Z W P g g' i := by
  unfold K4LinRowZ
  rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
  have h : ∀ x y s t u : ℂ, u = s + t → x + y - u = x - s + (y - t) := by intro x y s t u h; rw [h]; ring
  have h2 : (m i : ℂ) * (a * f i + b * g i) = a * ((m i : ℂ) * f i) + b * ((m i : ℂ) * g i) := by ring
  rw [h2]
  apply h
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs
  · ring
  · ring

theorem rowW_lin (m : Fin 4 → ℝ) (Z W : Fin 4 → ℂ) (P : Fin 4 → Fin 4 → ℂ) (a b : ℂ) (f f' g g' : Fin 4 → ℂ) (i : Fin 4) :
    K4LinRowW m Z W P (fun i => a * f i + b * g i) (fun i => a * f' i + b * g' i) i = a * K4LinRowW m Z W P f f' i + b * K4LinRowW m Z W P g g' i := by
  rw [linW_eq, linW_eq, linW_eq]; exact rowZ_lin m W Z P a b f' f g' g i

theorem rowZ_cs {m : Fin 4 → ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} (hm : ∀ i, m (Equiv.swap 0 1 i) = m i)
    (hZ : ∀ i, Z (Equiv.swap 0 1 i) = starRingEnd ℂ (Z i)) (hW : ∀ i, W (Equiv.swap 0 1 i) = starRingEnd ℂ (W i))
    (hP : ∀ i j, i ≠ j → P (Equiv.swap 0 1 i) (Equiv.swap 0 1 j) = starRingEnd ℂ (P i j)) (f f' : Fin 4 → ℂ) (i : Fin 4) :
    K4LinRowZ m Z W P (cs f) (cs f') i = starRingEnd ℂ (K4LinRowZ m Z W P f f' (Equiv.swap 0 1 i)) := by
  rw [← linZ_perm Z W P f f' (Equiv.swap 0 1) hm i]
  unfold K4LinRowZ cs
  rw [map_sub, map_mul, map_sum, Complex.conj_ofReal]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = i
  · rw [if_pos hj, if_pos hj, map_zero]
  · rw [if_neg hj, if_neg hj]
    have hij : i ≠ j := fun h => hj h.symm
    simp only [map_mul, map_sub, map_add, map_pow, Complex.conj_ofReal, hZ, hW, hP i j hij, Complex.conj_conj, map_div₀, map_ofNat]

variable {k : KD} {m0 c c' s : ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ}

theorem four (p : Fin 4 → Prop) (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) : ∀ i, p i := by
  intro i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
  rcases hi with rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem frame_Z (h : Frame k m0 c c' s Z W P) : ∀ i, Z (Equiv.swap 0 1 i) = starRingEnd ℂ (Z i) := by
  apply four
  · rw [s01_0, h.hZ0, h.hZ1]; simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]; ring
  · rw [s01_1, h.hZ0, h.hZ1]; simp only [map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I]; ring
  · rw [s01_2, h.hZ2]; simp only [map_mul, Complex.conj_ofReal]
  · rw [s01_3, h.hZ3]; simp only [map_mul, Complex.conj_ofReal]

theorem frame_W (h : Frame k m0 c c' s Z W P) : ∀ i, W (Equiv.swap 0 1 i) = starRingEnd ℂ (W i) := by
  apply four
  · rw [s01_0, h.hW0, h.hW1]; simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]; ring
  · rw [s01_1, h.hW0, h.hW1]; simp only [map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I]; ring
  · rw [s01_2, h.hW2]; simp only [map_mul, Complex.conj_ofReal]
  · rw [s01_3, h.hW3]; simp only [map_mul, Complex.conj_ofReal]

theorem frame_P (h : Frame k m0 c c' s Z W P) : ∀ i j, i ≠ j → P (Equiv.swap 0 1 i) (Equiv.swap 0 1 j) = starRingEnd ℂ (P i j) := by
  have hs : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.hq.ne'
  have p01 : P 0 1 = starRingEnd ℂ (P 0 1) := by
    apply mul_left_cancel₀ hs
    have := congrArg (starRingEnd ℂ) h.hP01
    rw [map_mul, Complex.conj_ofReal, Complex.conj_ofReal] at this
    rw [this, h.hP01]
  have p23 : P 2 3 = starRingEnd ℂ (P 2 3) := by
    apply mul_left_cancel₀ hs
    have := congrArg (starRingEnd ℂ) h.hP23
    rw [map_mul, Complex.conj_ofReal, Complex.conj_ofReal] at this
    rw [this, h.hP23]
  have p12 : P 1 2 = starRingEnd ℂ (P 0 2) := by
    apply mul_left_cancel₀ hs
    have := congrArg (starRingEnd ℂ) h.hP02
    rw [map_mul, Complex.conj_ofReal, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I] at this
    rw [this, h.hP12]; ring
  have p13 : P 1 3 = starRingEnd ℂ (P 0 3) := by
    apply mul_left_cancel₀ hs
    have := congrArg (starRingEnd ℂ) h.hP03
    rw [map_mul, Complex.conj_ofReal, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I] at this
    rw [this, h.hP13]; ring
  have key : ∀ i : Fin 4, ∀ j : Fin 4, i ≠ j → P (Equiv.swap 0 1 i) (Equiv.swap 0 1 j) = starRingEnd ℂ (P i j) := by
    apply four (fun i => ∀ j : Fin 4, i ≠ j → P (Equiv.swap 0 1 i) (Equiv.swap 0 1 j) = starRingEnd ℂ (P i j))
    · apply four (fun j => (0 : Fin 4) ≠ j → P (Equiv.swap 0 1 0) (Equiv.swap 0 1 j) = starRingEnd ℂ (P 0 j))
      · exact fun h => absurd rfl h
      · intro _; rw [s01_0, s01_1, h.hsym 1 0]; exact p01
      · intro _; rw [s01_0, s01_2]; exact p12
      · intro _; rw [s01_0, s01_3]; exact p13
    · apply four (fun j => (1 : Fin 4) ≠ j → P (Equiv.swap 0 1 1) (Equiv.swap 0 1 j) = starRingEnd ℂ (P 1 j))
      · intro _; rw [s01_0, s01_1, h.hsym 1 0]; exact p01
      · exact fun h => absurd rfl h
      · intro _; rw [s01_1, s01_2, p12, Complex.conj_conj]
      · intro _; rw [s01_1, s01_3, p13, Complex.conj_conj]
    · apply four (fun j => (2 : Fin 4) ≠ j → P (Equiv.swap 0 1 2) (Equiv.swap 0 1 j) = starRingEnd ℂ (P 2 j))
      · intro _; rw [s01_2, s01_0, h.hsym 2 1, h.hsym 2 0]; exact p12
      · intro _; rw [s01_2, s01_1, h.hsym 2 1, h.hsym 2 0, p12, Complex.conj_conj]
      · exact fun h => absurd rfl h
      · intro _; rw [s01_2, s01_3]; exact p23
    · apply four (fun j => (3 : Fin 4) ≠ j → P (Equiv.swap 0 1 3) (Equiv.swap 0 1 j) = starRingEnd ℂ (P 3 j))
      · intro _; rw [s01_3, s01_0, h.hsym 3 1, h.hsym 3 0]; exact p13
      · intro _; rw [s01_3, s01_1, h.hsym 3 1, h.hsym 3 0, p13, Complex.conj_conj]
      · intro _; rw [s01_3, s01_2, h.hsym 3 2]; exact p23
      · exact fun h => absurd rfl h
  exact key

/-- **splitting**: every solution is `v1 + i v2` with conjugate symmetric `v1` (forcing `b`) and `v2` (no forcing) -/
theorem split (h : Frame k m0 c c' s Z W P) {dz dw b : Fin 4 → ℂ} (hb : ∀ i, starRingEnd ℂ (b (Equiv.swap 0 1 i)) = b i)
    (hZ : ∀ i, K4LinRowZ ![m0, m0, m0 * k.m, m0 * k.n] Z W P dz dw i = 0) (hW : ∀ i, K4LinRowW ![m0, m0, m0 * k.m, m0 * k.n] Z W P dz dw i = b i) :
    ∃ dz1 dw1 dz2 dw2 : Fin 4 → ℂ, (∀ i, dz i = dz1 i + Complex.I * dz2 i) ∧ (∀ i, dw i = dw1 i + Complex.I * dw2 i) ∧
      (dz1 1 = starRingEnd ℂ (dz1 0) ∧ (dz1 2).im = 0 ∧ (dz1 3).im = 0) ∧ (dw1 1 = starRingEnd ℂ (dw1 0) ∧ (dw1 2).im = 0 ∧ (dw1 3).im = 0) ∧
      (dz2 1 = starRingEnd ℂ (dz2 0) ∧ (dz2 2).im = 0 ∧ (dz2 3).im = 0) ∧ (dw2 1 = starRingEnd ℂ (dw2 0) ∧ (dw2 2).im = 0 ∧ (dw2 3).im = 0) ∧
      (∀ i, K4LinRowZ ![m0, m0, m0 * k.m, m0 * k.n] Z W P dz1 dw1 i = 0) ∧ (∀ i, K4LinRowW ![m0, m0, m0 * k.m, m0 * k.n] Z W P dz1 dw1 i = b i) ∧
      (∀ i, K4LinRowZ ![m0, m0, m0 * k.m, m0 * k.n] Z W P dz2 dw2 i = 0) ∧ (∀ i, K4LinRowW ![m0, m0, m0 * k.m, m0 * k.n] Z W P dz2 dw2 i = 0) := by
  have hm := mass_s01 m0 (m0 * k.m) (m0 * k.n)
  have hcZ : ∀ i, K4LinRowZ ![m0, m0, m0 * k.m, m0 * k.n] Z W P (cs dz) (cs dw) i = 0 := by
    intro i; rw [rowZ_cs hm (frame_Z h) (frame_W h) (frame_P h), hZ, map_zero]
  have hcW : ∀ i, K4LinRowW ![m0, m0, m0 * k.m, m0 * k.n] Z W P (cs dz) (cs dw) i = b i := by
    intro i; rw [linW_eq, rowZ_cs hm (frame_W h) (frame_Z h) (frame_P h), ← linW_eq, hW, hb]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have sym1 : ∀ f : Fin 4 → ℂ, (fun i => (1 / 2 : ℂ) * f i + (1 / 2 : ℂ) * cs f i) 1 = starRingEnd ℂ ((fun i => (1 / 2 : ℂ) * f i + (1 / 2 : ℂ) * cs f i) 0) ∧
      ((fun i => (1 / 2 : ℂ) * f i + (1 / 2 : ℂ) * cs f i) 2).im = 0 ∧ ((fun i => (1 / 2 : ℂ) * f i + (1 / 2 : ℂ) * cs f i) 3).im = 0 := by
    intro f
    simp only [cs, s01_0, s01_1, s01_2, s01_3]
    refine ⟨?_, ?_, ?_⟩
    · simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_conj]; ring
    · rw [← Complex.conj_eq_iff_im]; simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_conj]; ring
    · rw [← Complex.conj_eq_iff_im]; simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_conj]; ring
  have sym2 : ∀ f : Fin 4 → ℂ, (fun i => (-Complex.I / 2 : ℂ) * f i + (Complex.I / 2 : ℂ) * cs f i) 1 = starRingEnd ℂ ((fun i => (-Complex.I / 2 : ℂ) * f i + (Complex.I / 2 : ℂ) * cs f i) 0) ∧
      ((fun i => (-Complex.I / 2 : ℂ) * f i + (Complex.I / 2 : ℂ) * cs f i) 2).im = 0 ∧ ((fun i => (-Complex.I / 2 : ℂ) * f i + (Complex.I / 2 : ℂ) * cs f i) 3).im = 0 := by
    intro f
    simp only [cs, s01_0, s01_1, s01_2, s01_3]
    refine ⟨?_, ?_, ?_⟩
    · simp only [map_add, map_mul, map_div₀, map_neg, map_ofNat, Complex.conj_conj, Complex.conj_I]; ring
    · rw [← Complex.conj_eq_iff_im]; simp only [map_add, map_mul, map_div₀, map_neg, map_ofNat, Complex.conj_conj, Complex.conj_I]; ring
    · rw [← Complex.conj_eq_iff_im]; simp only [map_add, map_mul, map_div₀, map_neg, map_ofNat, Complex.conj_conj, Complex.conj_I]; ring
  refine ⟨fun i => (1 / 2 : ℂ) * dz i + (1 / 2 : ℂ) * cs dz i, fun i => (1 / 2 : ℂ) * dw i + (1 / 2 : ℂ) * cs dw i,
    fun i => (-Complex.I / 2 : ℂ) * dz i + (Complex.I / 2 : ℂ) * cs dz i, fun i => (-Complex.I / 2 : ℂ) * dw i + (Complex.I / 2 : ℂ) * cs dw i,
    fun i => ?_, fun i => ?_, sym1 dz, sym1 dw, sym2 dz, sym2 dw, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · linear_combination (dz i / 2 - cs dz i / 2) * hI2
  · linear_combination (dw i / 2 - cs dw i / 2) * hI2
  · rw [rowZ_lin, hZ, hcZ]; ring
  · rw [rowW_lin, hW, hcW]; ring
  · rw [rowZ_lin, hZ, hcZ]; ring
  · rw [rowW_lin, hW, hcW]; ring

end KSB

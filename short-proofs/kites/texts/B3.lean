import B2

set_option autoImplicit false

/-!
# B3.lean: the class EE, the full proof's numbers `A0`, `C0` and `EEReg1`

With `e = al0 s0` (`e = 1` iff `al0 Re y0 > 0`): `A0 = e m0 c' r Abr s2 s3` (`c' < 0`), `C0 = e m0 r^3 Cbr s2 s3`, `Cbr = 2 cr + s2 m y2^3 + s3 n y3^3`.
`Cbr_neg`: `Cbr < 0` for the sign patterns (-,-), (+,-) with `z3 <= z2`, (-,+) with `z2 <= z3` (in the full proof: `kite_ResEE_C0_neg_of_com`).
`reg_frame`: then `0 <= Abr` gives `EEReg1`.
-/

namespace KSB

open KS KSM

/-- the bracket of the full proof's `C0` -/
noncomputable def Cbr (K : KT) (s2 s3 : ℝ) : ℝ := 2 * K.cr + s2 * (K.m * K.y2 ^ 3) + s3 * (K.n * K.y3 ^ 3)

/-- the sign patterns with `C0 < 0` from the centre of mass alone -/
def Pat (K : KT) (s2 s3 : ℝ) : Prop :=
  (s2 = -1 ∧ s3 = -1) ∨ (s2 = 1 ∧ s3 = -1 ∧ K.toKD.z3 ≤ K.toKD.z2) ∨ (s2 = -1 ∧ s3 = 1 ∧ K.toKD.z2 ≤ K.toKD.z3)

theorem pq_lt (K : KT) : K.p ^ 2 < K.q ^ 2 := by
  have h1 : (K.p ^ 2 + K.q ^ 2) ^ 2 * K.toKD.z0 = K.p ^ 2 - K.q ^ 2 := by
    linear_combination (K.p ^ 2 - K.q ^ 2) * K.hpr + 2 * K.p * K.q * K.hpi
  have h2 : 2 * K.toKD.z0 + K.m * K.toKD.z2 + K.n * K.toKD.z3 = 0 := by unfold KD.z0 KD.z2 KD.z3; ring
  have h3 : 0 < K.m * K.toKD.z2 := mul_pos K.hm K.kz2
  have h4 : 0 < K.n * K.toKD.z3 := mul_pos K.hn K.kz3
  have h5 : K.toKD.z0 < 0 := by linarith
  have h6 : 0 < (K.p ^ 2 + K.q ^ 2) ^ 2 := by have := K.hp; positivity
  have h7 := mul_neg_of_pos_of_neg h6 h5
  linarith

theorem cr_neg (K : KT) : K.cr < 0 := by
  have h1 := pq_lt K
  have h2 : K.cr = K.p * (K.p ^ 2 - 3 * K.q ^ 2) := by unfold KT.cr; ring
  rw [h2]
  exact mul_neg_of_pos_of_neg K.hp (by nlinarith only [h1, sq_nonneg K.p])

theorem Cbr_neg (K : KT) {s2 s3 : ℝ} (h : K.EE s2 s3) (hs : Pat K s2 s3) : Cbr K s2 s3 < 0 := by
  have hc := cr_neg K
  have hp := K.hp
  have hm := K.hm
  have hn := K.hn
  have h2 := K.hy2
  have h3 := K.hy3
  unfold KT.EE at h
  unfold Cbr
  have key : ∀ {m n a b z w : ℝ}, 0 < m → 0 < a → 0 < b → 0 < w → a ^ 2 * z = 1 → b ^ 2 * w = 1 → w ≤ z → m * a < n * b → m * a ^ 3 < n * b ^ 3 := by
    intro m n a b z w hm ha hb hw haz hbw hwz hab
    have h1 : a ^ 2 ≤ b ^ 2 := by
      have h5 : a ^ 2 * w ≤ a ^ 2 * z := mul_le_mul_of_nonneg_left hwz (sq_nonneg a)
      have h6 : a ^ 2 * w ≤ b ^ 2 * w := by linarith
      exact le_of_mul_le_mul_right h6 hw
    have h7 : m * a * a ^ 2 ≤ m * a * b ^ 2 := mul_le_mul_of_nonneg_left h1 (mul_pos hm ha).le
    have h8 : m * a * b ^ 2 < n * b * b ^ 2 := mul_lt_mul_of_pos_right hab (by positivity)
    calc m * a ^ 3 = m * a * a ^ 2 := by ring
      _ ≤ m * a * b ^ 2 := h7
      _ < n * b * b ^ 2 := h8
      _ = n * b ^ 3 := by ring
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hz⟩ | ⟨rfl, rfl, hz⟩
  · have h4 : 0 < K.m * K.y2 ^ 3 := by positivity
    have h5 : 0 < K.n * K.y3 ^ 3 := by positivity
    linarith
  · have h4 := key (n := K.n) hm h2 h3 K.kz3 K.hy2s K.hy3s hz (by linarith)
    linarith
  · have h4 := key (n := K.m) hn h3 h2 K.kz2 K.hy3s K.hy2s hz (by linarith)
    linarith

/-! ### the full proof's numbers in the frame -/

variable {K : KT} {m0 c c' s r σ0 σ2 σ3 : ℝ} {Z W y : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ}

theorem yz_val (h : Frame K.toKD m0 c c' s Z W P) (hrc : r ^ 2 * c = 1) (hR : Roots K r σ0 σ2 σ3 y) :
    y 0 / Z 0 = ((σ0 * r ^ 3 : ℝ) : ℂ) * ((K.cr : ℂ) + (K.ci : ℂ) * Complex.I) ∧ y 1 / Z 1 = ((σ0 * r ^ 3 : ℝ) : ℂ) * ((K.cr : ℂ) - (K.ci : ℂ) * Complex.I) ∧
    y 2 / Z 2 = ((σ2 * r ^ 3 * K.y2 ^ 3 : ℝ) : ℂ) ∧ y 3 / Z 3 = ((σ3 * r ^ 3 * K.y3 ^ 3 : ℝ) : ℂ) := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
  have hrC : (r : ℂ) ^ 2 * c = 1 := by exact_mod_cast hrc
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.hc.ne'
  have hrt := KT_root K
  have hrt' : ((K.p : ℂ) - (K.q : ℂ) * Complex.I) ^ 2 * ((K.toKD.z0 : ℂ) - (K.toKD.M : ℂ) * Complex.I) = 1 := by
    have h1 := congrArg (starRingEnd ℂ) hrt
    simp only [map_mul, map_pow, map_add, Complex.conj_ofReal, Complex.conj_I, map_one] at h1
    linear_combination h1
  have hy2C : (K.y2 : ℂ) ^ 2 * K.toKD.z2 = 1 := by exact_mod_cast K.hy2s
  have hy3C : (K.y3 : ℂ) ^ 2 * K.toKD.z3 = 1 := by exact_mod_cast K.hy3s
  have crC : (K.cr : ℂ) = (K.p : ℂ) ^ 3 - 3 * K.p * (K.q : ℂ) ^ 2 := by unfold KT.cr; push_cast; ring
  have ciC : (K.ci : ℂ) = 3 * (K.p : ℂ) ^ 2 * K.q - (K.q : ℂ) ^ 3 := by unfold KT.ci; push_cast; ring
  have c3 : (K.cr : ℂ) + (K.ci : ℂ) * Complex.I = ((K.p : ℂ) + (K.q : ℂ) * Complex.I) ^ 3 := by
    rw [crC, ciC]; linear_combination (-3 * (K.p : ℂ) * (K.q : ℂ) ^ 2) * hI2 - ((K.q : ℂ) ^ 3) * hI3
  have c3' : (K.cr : ℂ) - (K.ci : ℂ) * Complex.I = ((K.p : ℂ) - (K.q : ℂ) * Complex.I) ^ 3 := by
    rw [crC, ciC]; linear_combination (-3 * (K.p : ℂ) * (K.q : ℂ) ^ 2) * hI2 + ((K.q : ℂ) ^ 3) * hI3
  have hz0 : Z 0 ≠ 0 := by
    intro h1; rw [h.hZ0] at h1
    have h2 := (mul_eq_zero.mp h1).resolve_left hcC
    rw [h2, mul_zero] at hrt; exact zero_ne_one hrt
  have hz1 : Z 1 ≠ 0 := by
    intro h1; rw [h.hZ1] at h1
    have h2 := (mul_eq_zero.mp h1).resolve_left hcC
    rw [h2, mul_zero] at hrt'; exact zero_ne_one hrt'
  have hz2 : Z 2 ≠ 0 := by
    intro h1; rw [h.hZ2] at h1
    have h2 := (mul_eq_zero.mp h1).resolve_left hcC
    rw [h2, mul_zero] at hy2C; exact zero_ne_one hy2C
  have hz3 : Z 3 ≠ 0 := by
    intro h1; rw [h.hZ3] at h1
    have h2 := (mul_eq_zero.mp h1).resolve_left hcC
    rw [h2, mul_zero] at hy3C; exact zero_ne_one hy3C
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_eq_iff hz0, c3, hR.h0, h.hZ0]; push_cast
    linear_combination -((σ0 : ℂ) * r * (K.p + K.q * Complex.I)) * hrC - ((σ0 : ℂ) * r * (r ^ 2 * c) * (K.p + K.q * Complex.I)) * hrt
  · rw [div_eq_iff hz1, c3', hR.h1, h.hZ1]; push_cast
    linear_combination -((σ0 : ℂ) * r * (K.p - K.q * Complex.I)) * hrC - ((σ0 : ℂ) * r * (r ^ 2 * c) * (K.p - K.q * Complex.I)) * hrt'
  · rw [div_eq_iff hz2, hR.h2, h.hZ2]; push_cast
    linear_combination -((σ2 : ℂ) * r * K.y2) * hrC - ((σ2 : ℂ) * r * (r ^ 2 * c) * K.y2) * hy2C
  · rw [div_eq_iff hz3, hR.h3, h.hZ3]; push_cast
    linear_combination -((σ3 : ℂ) * r * K.y3) * hrC - ((σ3 : ℂ) * r * (r ^ 2 * c) * K.y3) * hy3C

/-- `A0 = e m0 c' r Abr`, `e = al0 s0` -/
theorem A0_val (h : Frame K.toKD m0 c c' s Z W P) (hR : Roots K r σ0 σ2 σ3 y) {a : Fin 4 → ℝ} (ha0 : a 0 = 1 ∨ a 0 = -1) :
    2 * m0 * a 0 * (W 0 * y 0).re + m0 * K.m * a 2 * (W 2).re * (y 2).re + m0 * K.n * a 3 * (W 3).re * (y 3).re =
      a 0 * σ0 * (m0 * c' * r * K.Abr (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3))) := by
  have e0 : (W 0 * y 0).re = c' * σ0 * r * (K.toKD.w0 * K.p - K.toKD.M * K.q) := by
    rw [h.hW0, hR.h0]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have e2 : (W 2).re = c' * K.toKD.w2 := by rw [h.hW2]; simp
  have e3 : (W 3).re = c' * K.toKD.w3 := by rw [h.hW3]; simp
  have f2 : (y 2).re = σ2 * r * K.y2 := by rw [hR.h2]; simp
  have f3 : (y 3).re = σ3 * r * K.y3 := by rw [hR.h3]; simp
  have s0 := sgn_sq hR.h0s
  have A0 := sgn_sq ha0
  rw [e0, e2, e3, f2, f3]
  unfold KT.Abr
  linear_combination -(m0 * c' * r * (a 2 * σ2 * (K.m * K.toKD.w2 * K.y2) + a 3 * σ3 * (K.n * K.toKD.w3 * K.y3))) * (σ0 * σ0 * A0 + s0)

/-- `C0 = e m0 r^3 Cbr` -/
theorem C0_val (h : Frame K.toKD m0 c c' s Z W P) (hrc : r ^ 2 * c = 1) (hR : Roots K r σ0 σ2 σ3 y) {a : Fin 4 → ℝ} (ha0 : a 0 = 1 ∨ a 0 = -1) :
    2 * m0 * a 0 * (y 0 / Z 0).re + m0 * K.m * a 2 * ((y 2).re / (Z 2).re) + m0 * K.n * a 3 * ((y 3).re / (Z 3).re) =
      a 0 * σ0 * (m0 * r ^ 3 * Cbr K (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3))) := by
  obtain ⟨q0, -, -, -⟩ := yz_val h hrc hR
  have e0 : (y 0 / Z 0).re = σ0 * r ^ 3 * K.cr := by
    rw [q0]; simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have z2 : (Z 2).re = c * K.toKD.z2 := by rw [h.hZ2]; simp
  have z3 : (Z 3).re = c * K.toKD.z3 := by rw [h.hZ3]; simp
  have f2 : (y 2).re = σ2 * r * K.y2 := by rw [hR.h2]; simp
  have f3 : (y 3).re = σ3 * r * K.y3 := by rw [hR.h3]; simp
  have n2 : c * K.toKD.z2 ≠ 0 := mul_ne_zero h.hc.ne' (ne_of_gt K.kz2)
  have n3 : c * K.toKD.z3 ≠ 0 := mul_ne_zero h.hc.ne' (ne_of_gt K.kz3)
  have q2 : (y 2).re / (Z 2).re = σ2 * r ^ 3 * K.y2 ^ 3 := by
    rw [f2, z2, div_eq_iff n2]
    linear_combination -(σ2 * r * K.y2) * hrc - (σ2 * r * (r ^ 2 * c) * K.y2) * K.hy2s
  have q3 : (y 3).re / (Z 3).re = σ3 * r ^ 3 * K.y3 ^ 3 := by
    rw [f3, z3, div_eq_iff n3]
    linear_combination -(σ3 * r * K.y3) * hrc - (σ3 * r * (r ^ 2 * c) * K.y3) * K.hy3s
  have s0 := sgn_sq hR.h0s
  have A0 := sgn_sq ha0
  rw [e0, q2, q3]
  unfold Cbr
  linear_combination -(m0 * r ^ 3 * (a 2 * σ2 * (K.m * K.y2 ^ 3) + a 3 * σ3 * (K.n * K.y3 ^ 3))) * (σ0 * σ0 * A0 + s0)

/-- **B3 in the frame**: `0 <= Abr` and `Cbr < 0` give `EEReg1` -/
theorem reg_frame (h : Frame K.toKD m0 c c' s Z W P) (hr0 : 0 < r) (hrc : r ^ 2 * c = 1) (hR : Roots K r σ0 σ2 σ3 y) {a : Fin 4 → ℝ} (ha0 : a 0 = 1 ∨ a 0 = -1)
    (hA : 0 ≤ K.Abr (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3))) (hC : Cbr K (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3)) < 0) :
    EEReg1 ![m0, m0, m0 * K.m, m0 * K.n] Z W y a := by
  have e1 := A0_val h hR ha0
  have e2 := C0_val h hrc hR ha0
  have hm0 := h.hm0
  have hc' := h.hc'
  have s0 := sgn_sq hR.h0s
  have A0 := sgn_sq ha0
  change 0 ≤ (2 * m0 * a 0 * (W 0 * y 0).re + m0 * K.m * a 2 * (W 2).re * (y 2).re + m0 * K.n * a 3 * (W 3).re * (y 3).re) *
      (2 * m0 * a 0 * (y 0 / Z 0).re + m0 * K.m * a 2 * ((y 2).re / (Z 2).re) + m0 * K.n * a 3 * ((y 3).re / (Z 3).re)) ∧
    ((2 * m0 * a 0 * (W 0 * y 0).re + m0 * K.m * a 2 * (W 2).re * (y 2).re + m0 * K.n * a 3 * (W 3).re * (y 3).re) ≠ 0 ∨
      (2 * m0 * a 0 * (y 0 / Z 0).re + m0 * K.m * a 2 * ((y 2).re / (Z 2).re) + m0 * K.n * a 3 * ((y 3).re / (Z 3).re)) ≠ 0)
  rw [e1, e2]
  set A := K.Abr (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3))
  set C := Cbr K (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3))
  constructor
  · have h1 : a 0 * σ0 * (m0 * c' * r * A) * (a 0 * σ0 * (m0 * r ^ 3 * C)) = m0 ^ 2 * r ^ 4 * ((-c') * A * (-C)) := by
      linear_combination (m0 ^ 2 * r ^ 4 * c' * A * C) * (σ0 * σ0 * A0 + s0)
    rw [h1]
    exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by linarith) hA) (by linarith))
  · right
    have h2 : a 0 * σ0 ≠ 0 := by
      intro h3
      have h4 : a 0 * σ0 * (a 0 * σ0) = 1 := by linear_combination σ0 * σ0 * A0 + s0
      rw [h3] at h4; norm_num at h4
    exact mul_ne_zero h2 (mul_ne_zero (by positivity) hC.ne)

end KSB

#print axioms KSB.Cbr_neg
#print axioms KSB.reg_frame

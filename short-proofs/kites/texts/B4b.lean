import B3
import B4a

set_option autoImplicit false

/-!
# B4b.lean: forcings built from the square roots `y`, and the form `HH`

`Sgn`: `b_k = m_k (A_k + i B_k) y_k / Z_k` with real `A0, B0, A2, A3` (all forcings of the full proof have this shape).
`val_HH`: `(sum b'_k dz_k) D3 = cst * kap * kap' * HH u w` if the reduced numbers of `b, b'` are `kap u`, `kap' w`.
-/

namespace KSB

open KS KSM

variable {K : KT} {m0 c c' s r σ0 σ2 σ3 : ℝ} {Z W y : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ}

/-- a forcing `b_k = m_k (A_k + i B_k) y_k / Z_k` -/
structure Sgn (K : KT) (m0 : ℝ) (Z y : Fin 4 → ℂ) (A0 B0 A2 A3 : ℝ) (b : Fin 4 → ℂ) : Prop where
  h0 : b 0 = (m0 : ℂ) * ((A0 : ℂ) + (B0 : ℂ) * Complex.I) * (y 0 / Z 0)
  h1 : b 1 = (m0 : ℂ) * ((A0 : ℂ) - (B0 : ℂ) * Complex.I) * (y 1 / Z 1)
  h2 : b 2 = ((m0 * K.m : ℝ) : ℂ) * (A2 : ℂ) * (y 2 / Z 2)
  h3 : b 3 = ((m0 * K.n : ℝ) : ℂ) * (A3 : ℂ) * (y 3 / Z 3)

theorem sv_of_sgn (h : Frame K.toKD m0 c c' s Z W P) (hrc : r ^ 2 * c = 1) (hR : Roots K r σ0 σ2 σ3 y) {A0 B0 A2 A3 : ℝ} {b : Fin 4 → ℂ}
    (hb : Sgn K m0 Z y A0 B0 A2 A3 b) :
    SV K.toKD m0 (σ0 * r ^ 3 * (A0 * K.cr - B0 * K.ci)) (σ0 * r ^ 3 * (A0 * K.ci + B0 * K.cr)) (A2 * σ2 * r ^ 3 * K.y2 ^ 3) (A3 * σ3 * r ^ 3 * K.y3 ^ 3) b := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  obtain ⟨q0, q1, q2, q3⟩ := yz_val h hrc hR
  constructor
  · rw [hb.h0, q0]; push_cast; linear_combination ((m0 : ℂ) * σ0 * r ^ 3 * B0 * K.ci) * hI2
  · rw [hb.h1, q1]; push_cast; linear_combination ((m0 : ℂ) * σ0 * r ^ 3 * B0 * K.ci) * hI2
  · rw [hb.h2, q2]; push_cast; ring
  · rw [hb.h3, q3]; push_cast; ring

theorem tor_of_sgn (h : Frame K.toKD m0 c c' s Z W P) (hR : Roots K r σ0 σ2 σ3 y) {A0 B0 A2 A3 : ℝ} {b : Fin 4 → ℂ}
    (hb : Sgn K m0 Z y A0 B0 A2 A3 b) (ht : 2 * σ0 * (A0 * K.p - B0 * K.q) + A2 * σ2 * (K.m * K.y2) + A3 * σ3 * (K.n * K.y3) = 0) :
    b 0 * Z 0 + b 1 * Z 1 + b 2 * Z 2 + b 3 * Z 3 = 0 := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hn := Z_ne h
  have htC : 2 * (σ0 : ℂ) * (A0 * K.p - B0 * K.q) + A2 * σ2 * (K.m * K.y2) + A3 * σ3 * (K.n * K.y3) = 0 := by exact_mod_cast ht
  rw [hb.h0, hb.h1, hb.h2, hb.h3, mul_assoc _ (y 0 / Z 0), mul_assoc _ (y 1 / Z 1), mul_assoc _ (y 2 / Z 2), mul_assoc _ (y 3 / Z 3),
    div_mul_cancel₀ _ (hn 0), div_mul_cancel₀ _ (hn 1), div_mul_cancel₀ _ (hn 2), div_mul_cancel₀ _ (hn 3), hR.h0, hR.h1, hR.h2, hR.h3]
  push_cast
  linear_combination ((m0 : ℂ) * r) * htC + (2 * (m0 : ℂ) * σ0 * r * B0 * K.q) * hI2

theorem HH_scale (K : KT) (a b : ℝ) (u w : ℝ × ℝ × ℝ) {x0 x2 x3 z0 z2 z3 : ℝ} (e0 : x0 = a * u.1) (e2 : x2 = a * u.2.1) (e3 : x3 = a * u.2.2)
    (f0 : z0 = b * w.1) (f2 : z2 = b * w.2.1) (f3 : z3 = b * w.2.2) :
    K.toKD.H (K.toKD.M * x2 - (2 * x0 + K.m * x2 + K.n * x3)) (K.toKD.M * x3 - (2 * x0 + K.m * x2 + K.n * x3))
      (K.toKD.M * z2 - (2 * z0 + K.m * z2 + K.n * z3)) (K.toKD.M * z3 - (2 * z0 + K.m * z2 + K.n * z3)) = a * b * K.HH u w := by
  subst e0 e2 e3 f0 f2 f3
  unfold KT.HH KT.f2 KT.f3 KD.H
  ring

theorem HH_symm (K : KT) (u w : ℝ × ℝ × ℝ) : K.HH u w = K.HH w u := by
  unfold KT.HH KD.H; ring

/-- **B4b** in the numbers of `KF`: the value of the form -/
theorem val_HH (h : Frame K.toKD m0 c c' s Z W P) (hD : K.toKD.D3 ≠ 0) (hrc : r ^ 2 * c = 1) (hR : Roots K r σ0 σ2 σ3 y)
    {A0 B0 A2 A3 A0' B0' A2' A3' : ℝ} {b b' dz dw : Fin 4 → ℂ} (hb : Sgn K m0 Z y A0 B0 A2 A3 b) (hb' : Sgn K m0 Z y A0' B0' A2' A3' b')
    (ht : 2 * σ0 * (A0' * K.p - B0' * K.q) + A2' * σ2 * (K.m * K.y2) + A3' * σ3 * (K.n * K.y3) = 0)
    (hZ : ∀ i, K4LinRowZ ![m0, m0, m0 * K.m, m0 * K.n] Z W P dz dw i = 0) (hW : ∀ i, K4LinRowW ![m0, m0, m0 * K.m, m0 * K.n] Z W P dz dw i = b i)
    {κ κ' : ℝ} {u w : ℝ × ℝ × ℝ} (e0 : σ0 * r ^ 3 * (A0 * K.cr - B0 * K.ci) = κ * u.1) (e2 : A2 * σ2 * r ^ 3 * K.y2 ^ 3 = κ * u.2.1) (e3 : A3 * σ3 * r ^ 3 * K.y3 ^ 3 = κ * u.2.2)
    (f0 : σ0 * r ^ 3 * (A0' * K.cr - B0' * K.ci) = κ' * w.1) (f2 : A2' * σ2 * r ^ 3 * K.y2 ^ 3 = κ' * w.2.1) (f3 : A3' * σ3 * r ^ 3 * K.y3 ^ 3 = κ' * w.2.2) :
    (b' 0 * dz 0 + b' 1 * dz 1 + b' 2 * dz 2 + b' 3 * dz 3) * (K.toKD.D3 : ℂ) = ((cst K.toKD m0 c c' * (κ * κ' * K.HH u w) : ℝ) : ℂ) := by
  have h1 := form_value h hD (sv_of_sgn h hrc hR hb) (sv_of_sgn h hrc hR hb') (tor_of_sgn h hR hb' ht) hZ hW
  rw [HH_scale K κ κ' u w e0 e2 e3 f0 f2 f3] at h1
  exact h1

/-- the form vanishes with the sum -/
theorem HH_zero {κ κ' v : ℝ} {S : ℂ} (h : Frame K.toKD m0 c c' s Z W P) (hD : K.toKD.D3 ≠ 0) (hk : κ ≠ 0) (hk' : κ' ≠ 0) (hS : S.re = 0)
    (e : S * (K.toKD.D3 : ℂ) = ((cst K.toKD m0 c c' * (κ * κ' * v) : ℝ) : ℂ)) : v = 0 := by
  have h1 := congrArg Complex.re e
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hS, zero_mul] at h1
  have h2 := (mul_eq_zero.mp h1.symm).resolve_left (cst_pos h hD).ne'
  exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero hk hk')

end KSB

#print axioms KSB.val_HH

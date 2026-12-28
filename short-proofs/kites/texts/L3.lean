import L2

set_option autoImplicit false

/-!
# L3.lean: a conjugate symmetric solution of the full proof's linear rows is a vector with `KD.Rows`

`rows_of_main`: homogeneous rows Z, rows W = `(m0 (b0r + i b0i), .., m0 m b2, m0 n b3)`. `form_sym`: the value of the form (Cramer), `homog_sym`: no forcing.
-/

namespace KSB

open KS KSM

variable {k : KD} {m0 c c' s : ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ}

/-! ### the frame gives the data of L2 -/

theorem half_Z (h : Frame k m0 c c' s Z W P) : Half c (2 + k.m + k.n) k.x2 k.x3 Z := by
  have e0 : (k.z0 : ℂ) = -((k.m : ℂ) * k.x2 + k.n * k.x3) := by unfold KD.z0; push_cast; ring
  have e2 : (k.z2 : ℂ) = 2 * (k.x2 : ℂ) + k.n * (k.x2 - k.x3) := by unfold KD.z2; push_cast; ring
  have e3 : (k.z3 : ℂ) = 2 * (k.x3 : ℂ) - k.m * (k.x2 - k.x3) := by unfold KD.z3; push_cast; ring
  have eM : (k.M : ℂ) = 2 + k.m + k.n := by unfold KD.M; push_cast; ring
  constructor
  · rw [h.hZ0, h.hZ1, eM]; push_cast; ring
  · rw [h.hZ0, h.hZ2, e0, e2, eM]; push_cast; ring
  · rw [h.hZ0, h.hZ3, e0, e3, eM]; push_cast; ring
  · rw [h.hZ1, h.hZ2, e0, e2, eM]; push_cast; ring
  · rw [h.hZ1, h.hZ3, e0, e3, eM]; push_cast; ring
  · rw [h.hZ2, h.hZ3, e2, e3]; push_cast; ring

theorem half_W (h : Frame k m0 c c' s Z W P) : Half c' (2 + k.m + k.n) k.W2 k.W3 W := by
  have e0 : (k.w0 : ℂ) = -((k.m : ℂ) * k.W2 + k.n * k.W3) := by unfold KD.w0; push_cast; ring
  have e2 : (k.w2 : ℂ) = 2 * (k.W2 : ℂ) + k.n * (k.W2 - k.W3) := by unfold KD.w2; push_cast; ring
  have e3 : (k.w3 : ℂ) = 2 * (k.W3 : ℂ) - k.m * (k.W2 - k.W3) := by unfold KD.w3; push_cast; ring
  have eM : (k.M : ℂ) = 2 + k.m + k.n := by unfold KD.M; push_cast; ring
  constructor
  · rw [h.hW0, h.hW1, eM]; push_cast; ring
  · rw [h.hW0, h.hW2, e0, e2, eM]; push_cast; ring
  · rw [h.hW0, h.hW3, e0, e3, eM]; push_cast; ring
  · rw [h.hW1, h.hW2, e0, e2, eM]; push_cast; ring
  · rw [h.hW1, h.hW3, e0, e3, eM]; push_cast; ring
  · rw [h.hW2, h.hW3, e2, e3]; push_cast; ring

theorem pairs_of (h : Frame k m0 c c' s Z W P) : Pairs s k.pi k.g k.a2 k.b2 k.a3 k.b3 P :=
  ⟨h.hP01, h.hP23, h.hP02, h.hP12, h.hP03, h.hP13, h.hsym⟩

theorem M_pos (k : KD) : 0 < 2 + k.m + k.n := by linarith [k.hm, k.hn]

theorem exists_halfD {c M : ℝ} (hcM : c * M ≠ 0) {dz : Fin 4 → ℂ} (h1 : dz 1 = starRingEnd ℂ (dz 0)) (h2 : (dz 2).im = 0) (h3 : (dz 3).im = 0) :
    ∃ d0 q d2 d3 : ℝ, HalfD c M d0 q d2 d3 dz := by
  have key : ∀ x : ℝ, c * M * (x / (c * M)) = x := fun x => by rw [mul_comm, div_mul_cancel₀ x hcM]
  refine ⟨(dz 0).re / (c * M), (dz 0).im / (c * M), (dz 2).re / (c * M), (dz 3).re / (c * M), ?_, ?_, ?_, ?_⟩
  · apply Complex.ext
    · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      linear_combination -key (dz 0).re
    · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      linear_combination -key (dz 0).im
  · rw [h1]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re]
      linear_combination -key (dz 0).re
    · simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_im]
      linear_combination key (dz 0).im
  · apply Complex.ext
    · simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      linear_combination -key (dz 2).re
    · simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, h2]; ring
  · apply Complex.ext
    · simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      linear_combination -key (dz 3).re
    · simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, h3]; ring

/-- the vector of a displacement -/
noncomputable def XV (k : KD) (a b q a' b' q' : ℝ) : KD.Vec where
  e01 := -6 * k.pi ^ 5 * (q + q') / k.K
  r02 := 3 * (KD.p5r k.a2 k.b2 * -(k.W2 * a + q + k.x2 * a' + q') - KD.p5i k.a2 k.b2 * (a - k.W2 * q + a' - k.x2 * q')) / (2 * k.K)
  j02 := 3 * (KD.p5r k.a2 k.b2 * (a - k.W2 * q + a' - k.x2 * q') + KD.p5i k.a2 k.b2 * -(k.W2 * a + q + k.x2 * a' + q')) / (2 * k.K)
  r03 := 3 * (KD.p5r k.a3 k.b3 * -(k.W3 * b + q + k.x3 * b' + q') - KD.p5i k.a3 k.b3 * (b - k.W3 * q + b' - k.x3 * q')) / (2 * k.K)
  j03 := 3 * (KD.p5r k.a3 k.b3 * (b - k.W3 * q + b' - k.x3 * q') + KD.p5i k.a3 k.b3 * -(k.W3 * b + q + k.x3 * b' + q')) / (2 * k.K)
  e23 := 3 * k.g ^ 5 * ((k.W2 - k.W3) * (b - a) + (k.x2 - k.x3) * (b' - a')) / (2 * k.K)
  eps := 0
  om := (((k.X2 * b - k.X3 * a) / (k.X2 - k.X3) - k.T * q) - ((k.Y2 * b' - k.Y3 * a') / (k.Y2 - k.Y3) - k.T * q')) / ((k.X2 - k.Y2) * k.B3)
  al := ((k.X2 * b - k.X3 * a) / (k.X2 - k.X3) - k.T * q) -
    k.X2 * k.B3 * ((((k.X2 * b - k.X3 * a) / (k.X2 - k.X3) - k.T * q) - ((k.Y2 * b' - k.Y3 * a') / (k.Y2 - k.Y3) - k.T * q')) / ((k.X2 - k.Y2) * k.B3))

theorem isX_XV (hB3 : k.B3 ≠ 0) (a b q a' b' q' : ℝ) : k.IsX (XV k a b q a' b' q') a b q a' b' q' := by
  have hK := k.K_pos.ne'
  have hX := k.X23_ne
  have hY := k.Y23_ne
  have hXY : k.X2 - k.Y2 ≠ 0 := by
    have h : k.X2 - k.Y2 = k.x2 - k.W2 := by unfold KD.X2 KD.Y2; ring
    rw [h]; exact k.d2_ne
  have e1 : ∀ x : ℝ, k.K * (x / k.K) = x := fun x => by field_simp
  have e2 : ∀ x : ℝ, 2 * k.K * (x / (2 * k.K)) = x := fun x => by field_simp
  obtain ⟨Dz, hDz⟩ : ∃ D, D = (k.X2 * b - k.X3 * a) / (k.X2 - k.X3) - k.T * q := ⟨_, rfl⟩
  obtain ⟨Dw, hDw⟩ : ∃ D, D = (k.Y2 * b' - k.Y3 * a') / (k.Y2 - k.Y3) - k.T * q' := ⟨_, rfl⟩
  have f1 : (k.X2 - k.X3) * Dz = k.X2 * b - k.X3 * a - k.T * q * (k.X2 - k.X3) := by rw [hDz]; field_simp
  have f2 : (k.Y2 - k.Y3) * Dw = k.Y2 * b' - k.Y3 * a' - k.T * q' * (k.Y2 - k.Y3) := by rw [hDw]; field_simp
  have f3 : (k.X2 - k.Y2) * k.B3 * ((Dz - Dw) / ((k.X2 - k.Y2) * k.B3)) = Dz - Dw := by field_simp
  have g1 : k.dZ (XV k a b q a' b' q') = Dz := by
    simp only [KD.dZ, XV]; rw [← hDz, ← hDw]; ring
  have g2 : k.dW (XV k a b q a' b' q') = Dw := by
    simp only [KD.dW, XV]; rw [← hDz, ← hDw]; linear_combination -f3
  exact ⟨e1 _, e2 _, e2 _, e2 _, e2 _, e2 _, by rw [g1]; exact f1, by rw [g2]; exact f2⟩

theorem ev_of {x : KD.Vec} {a b q a' b' q' : ℝ} (h : k.IsX x a b q a' b' q') :
    EV k.K k.pi k.g k.a2 k.b2 k.a3 k.b3 k.x2 k.x3 k.W2 k.W3 x.e01 x.r02 x.j02 x.r03 x.j03 x.e23 a b q a' b' q' :=
  ⟨h.e01, h.r02, h.j02, h.r03, h.j03, h.e23⟩

theorem re_im_eq {a b x y : ℝ} (h : (a : ℂ) + (b : ℂ) * Complex.I = (x : ℂ) + (y : ℂ) * Complex.I) : a = x ∧ b = y := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at hr hi
  exact ⟨by linarith, by linarith⟩

/-- **the full proof's linear rows for a conjugate symmetric displacement are the rows of L1** -/
theorem rows_of_main (h : Frame k m0 c c' s Z W P) {dz dw : Fin 4 → ℂ} {d0 q d2 d3 d0' q' d2' d3' : ℝ}
    (hdz : HalfD c (2 + k.m + k.n) d0 q d2 d3 dz) (hdw : HalfD c' (2 + k.m + k.n) d0' q' d2' d3' dw)
    {x : KD.Vec} (hx : k.IsX x (d0 - d2) (d0 - d3) q (d0' - d2') (d0' - d3') q')
    (hZ : ∀ i, K4LinRowZ ![m0, m0, m0 * k.m, m0 * k.n] Z W P dz dw i = 0) {br bi b2 b3 : ℝ}
    (hW0 : K4LinRowW ![m0, m0, m0 * k.m, m0 * k.n] Z W P dz dw 0 = (m0 : ℂ) * ((br : ℂ) + (bi : ℂ) * Complex.I))
    (hW2 : K4LinRowW ![m0, m0, m0 * k.m, m0 * k.n] Z W P dz dw 2 = ((m0 * k.m * b2 : ℝ) : ℂ))
    (hW3 : K4LinRowW ![m0, m0, m0 * k.m, m0 * k.n] Z W P dz dw 3 = ((m0 * k.n * b3 : ℝ) : ℂ)) :
    2 * d0 + k.m * d2 + k.n * d3 = 0 ∧ 2 * d0' + k.m * d2' + k.n * d3' = (2 * br + k.m * b2 + k.n * b3) / (c' * k.M) ∧
    k.Rows x ((k.M * b2 - (2 * br + k.m * b2 + k.n * b3)) / (c' * k.M)) ((k.M * b3 - (2 * br + k.m * b2 + k.n * b3)) / (c' * k.M)) (bi / c') := by
  have hm0 := h.hm0.ne'
  have hM := M_pos k
  have hs := h.hq.ne'
  have hK := k.K_pos.ne'
  have hc := h.hc.ne'
  have hc' := h.hc'.ne
  have hm := k.hm.ne'
  have hn := k.hn.ne'
  have eM : k.M = 2 + k.m + k.n := rfl
  have hs3 : s ^ 3 = m0 * (2 + k.m + k.n) := h.hq3
  have hcc : c * c' * (k.K * (2 + k.m + k.n) ^ 2) = -s ^ 2 := h.hcc
  have hcc2 : c' * c * (k.K * (2 + k.m + k.n) ^ 2) = -s ^ 2 := by rw [mul_comm c' c]; exact hcc
  -- rows Z
  obtain ⟨z0, -, z2, z3⟩ := rowZ_real hm0 hM.ne' hs hK hs3 hcc k.c2r k.c2i k.c3r k.c3i (pairs_of h) (half_Z h) (half_W h) hdz hdw (ev_of hx)
  obtain ⟨w0, -, w2, w3⟩ := rowZ_real hm0 hM.ne' hs hK hs3 hcc2 k.c2r k.c2i k.c3r k.c3i (pairs_of h) (half_W h) (half_Z h) hdw hdz (ev_of hx).symm
  rw [hZ] at z0 z2 z3
  rw [← linW_eq, hW0] at w0
  rw [← linW_eq, hW2] at w2
  rw [← linW_eq, hW3] at w3
  have z0' := (mul_eq_zero.mp z0.symm).resolve_left (Complex.ofReal_ne_zero.mpr (mul_ne_zero hm0 hc))
  have z2' := Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp z2.symm).resolve_left (Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero hm0 hm) hc)))
  have z3' := Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp z3.symm).resolve_left (Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero hm0 hn) hc)))
  obtain ⟨A0r, A0i⟩ := re_im_eq (x := 0) (y := 0) (by rw [z0']; simp)
  have B0 : br = c' * ((2 + k.m + k.n) * d0' - k.m * ((1 + k.u) * (d0' - d2') - k.u * k.T * q' - (x.r02 * k.W2 + x.j02)) - k.n * ((1 + k.v) * (d0' - d3') - k.v * k.T * q' - (x.r03 * k.W3 + x.j03))) ∧ bi = c' * ((2 + k.m + k.n) * q' - 2 * (k.pi ^ 3 * q' + x.e01) - k.m * ((1 + k.u) * q' + k.u * k.T * (d0' - d2') + (x.r02 - x.j02 * k.W2)) - k.n * ((1 + k.v) * q' + k.v * k.T * (d0' - d3') + (x.r03 - x.j03 * k.W3))) := by
    apply re_im_eq
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hm0)
    rw [w0]; push_cast; ring
  have B2 : b2 = c' * ((2 + k.m + k.n) * d2' + 2 * ((1 + k.u) * (d0' - d2') - k.u * k.T * q' - (x.r02 * k.W2 + x.j02)) - k.n * (k.g ^ 3 * (d2' - d3') + x.e23 * (k.W2 - k.W3))) := by
    have h1 : ((m0 * k.m * b2 : ℝ) : ℂ) = ((m0 * k.m * c' * ((2 + k.m + k.n) * d2' + 2 * ((1 + k.u) * (d0' - d2') - k.u * k.T * q' - (x.r02 * k.W2 + x.j02)) - k.n * (k.g ^ 3 * (d2' - d3') + x.e23 * (k.W2 - k.W3))) : ℝ) : ℂ) := by rw [w2]; push_cast; ring
    have h2 := Complex.ofReal_injective h1
    apply mul_left_cancel₀ (mul_ne_zero hm0 hm)
    rw [h2, mul_assoc]
  have B3 : b3 = c' * ((2 + k.m + k.n) * d3' + 2 * ((1 + k.v) * (d0' - d3') - k.v * k.T * q' - (x.r03 * k.W3 + x.j03)) + k.m * (k.g ^ 3 * (d2' - d3') + x.e23 * (k.W2 - k.W3))) := by
    have h1 : ((m0 * k.n * b3 : ℝ) : ℂ) = ((m0 * k.n * c' * ((2 + k.m + k.n) * d3' + 2 * ((1 + k.v) * (d0' - d3') - k.v * k.T * q' - (x.r03 * k.W3 + x.j03)) + k.m * (k.g ^ 3 * (d2' - d3') + x.e23 * (k.W2 - k.W3))) : ℝ) : ℂ) := by rw [w3]; push_cast; ring
    have h2 := Complex.ofReal_injective h1
    apply mul_left_cancel₀ (mul_ne_zero hm0 hn)
    rw [h2, mul_assoc]
  have hS : 2 * d0 + k.m * d2 + k.n * d3 = 0 := by
    apply mul_left_cancel₀ hM.ne'
    linear_combination 2 * A0r + k.m * z2' + k.n * z3'
  have hS' : 2 * br + k.m * b2 + k.n * b3 = c' * k.M * (2 * d0' + k.m * d2' + k.n * d3') := by
    rw [B0.1, B2, B3, eM]; ring
  have hMn : k.M ≠ 0 := by rw [eM]; exact hM.ne'
  have F2 : (k.M * b2 - (2 * br + k.m * b2 + k.n * b3)) / (c' * k.M) = ((2 + k.m + k.n) * d2' + 2 * ((1 + k.u) * (d0' - d2') - k.u * k.T * q' - (x.r02 * k.W2 + x.j02)) - k.n * (k.g ^ 3 * (d2' - d3') + x.e23 * (k.W2 - k.W3))) - (2 * d0' + k.m * d2' + k.n * d3') := by
    rw [hS', B2]; field_simp
  have F3 : (k.M * b3 - (2 * br + k.m * b2 + k.n * b3)) / (c' * k.M) = ((2 + k.m + k.n) * d3' + 2 * ((1 + k.v) * (d0' - d3') - k.v * k.T * q' - (x.r03 * k.W3 + x.j03)) + k.m * (k.g ^ 3 * (d2' - d3') + x.e23 * (k.W2 - k.W3))) - (2 * d0' + k.m * d2' + k.n * d3') := by
    rw [hS', B3]; field_simp
  have F0 : bi / c' = (2 + k.m + k.n) * q' - 2 * (k.pi ^ 3 * q' + x.e01) - k.m * ((1 + k.u) * q' + k.u * k.T * (d0' - d2') + (x.r02 - x.j02 * k.W2)) - k.n * ((1 + k.v) * q' + k.v * k.T * (d0' - d3') + (x.r03 - x.j03 * k.W3)) := by
    rw [B0.2]; field_simp
  rw [F2, F3, F0]
  have rX2 : k.n * k.t3 * (k.X2 - k.X3) = -(2 * k.u * k.X2) := by rw [k.X23]; exact k.r2z
  have rX3 : k.m * k.t3 * (k.X2 - k.X3) = 2 * k.v * k.X3 := by rw [k.X23]; exact k.r3z
  have rY2 : k.n * k.t3 * (k.Y2 - k.Y3) = -(2 * k.u * k.Y2) := by rw [k.Y23]; exact k.r2w
  have rY3 : k.m * k.t3 * (k.Y2 - k.Y3) = 2 * k.v * k.Y3 := by rw [k.Y23]; exact k.r3w
  have hg : k.g ^ 3 = k.t3 + 1 := by unfold KD.t3; ring
  have hp : k.pi ^ 3 = k.t0 + 1 := by unfold KD.t0; ring
  refine ⟨hS, by rw [hS']; field_simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ k.X23_ne
    linear_combination -(k.X2 - k.X3) * z2' + (k.X2 - k.X3) * hS - (d2 - d3) * rX2 - 2 * k.u * hx.dz - (k.X2 - k.X3) * k.n * (d2 - d3) * hg
  · apply mul_left_cancel₀ k.X23_ne
    linear_combination -(k.X2 - k.X3) * z3' + (k.X2 - k.X3) * hS + (d2 - d3) * rX3 - 2 * k.v * hx.dz + (k.X2 - k.X3) * k.m * (d2 - d3) * hg
  · linear_combination -A0i - 2 * q * hp + q * k.t0E - (q + k.T * (d0 - d2)) * k.mu_rr - (q + k.T * (d0 - d3)) * k.nv_rr +
      (q + k.T * (k.dZ x + k.T * q)) * k.rr_t0 - k.T * k.rr * hx.dz - 2 * k.t0 / k.E * q * k.hE
  · apply mul_left_cancel₀ k.Y23_ne
    linear_combination -(d2' - d3') * rY2 - 2 * k.u * hx.dw - (k.Y2 - k.Y3) * k.n * (d2' - d3') * hg
  · apply mul_left_cancel₀ k.Y23_ne
    linear_combination (d2' - d3') * rY3 - 2 * k.v * hx.dw + (k.Y2 - k.Y3) * k.m * (d2' - d3') * hg
  · linear_combination -2 * q' * hp + q' * k.t0E - (q' + k.T * (d0' - d2')) * k.mu_ss - (q' + k.T * (d0' - d3')) * k.nv_ss +
      (q' + k.T * (k.dW x + k.T * q')) * k.ss_t0 - k.T * k.ss * hx.dw - 2 * k.t0 / k.E * q' * k.hE

end KSB

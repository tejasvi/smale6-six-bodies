import PartA7

set_option autoImplicit false

/-! # PartA8 (INPUT 32, part A): the strip closed to a small box, and the mean of `B`

Two more triangle facts, `α0 d02 ≤ d13` and `α0 d03 ≤ d13` (body 1 is a mean of 0, 2, 3 and `d12 < d13`), bound `V` and
`W` from below by `α0^3 Y`.  With the numbers of `Red.final`: `r = d12/d01 ≤ .635`, `s = d13/d01 ≥ .681`,
`.3817 ≤ al0 ≤ 7/17`.  `Hyp.box` states this in the variables of the full proof. -/

namespace P32A

section
variable {e x y z v w E X Y Z V W a b c a' b' c' α0 α2 α3 μ1 μ2 μ3 T : ℝ}

namespace Core
variable (h : Core e x y z v w E X Y Z V W a b c a' b' c' α0 α2 α3 μ1 μ2 μ3 T)
include h

/-- the core is symmetric in the two null axes -/
theorem swap : Core e x y z v w E X Y Z V W a' b' c' a b c α0 α2 α3 μ1 μ2 μ3 T :=
  { e0 := h.e0, x0 := h.x0, y0 := h.y0, z0 := h.z0, v0 := h.v0, w0 := h.w0
    hE := h.hE, hX := h.hX, hY := h.hY, hZ := h.hZ, hV := h.hV, hW := h.hW
    a0 := h.a0', b0 := h.b0', bc := h.bc', a0' := h.a0, b0' := h.b0, bc' := h.bc
    g01 := by rw [mul_comm]; exact h.g01
    g12 := by rw [mul_comm]; exact h.g12
    g13 := by rw [mul_comm]; exact h.g13
    g23 := by rw [mul_comm]; exact h.g23
    g02 := by rw [mul_comm]; exact h.g02
    g03 := by rw [mul_comm]; exact h.g03
    al0 := h.al0, al2 := h.al2, al3 := h.al3, als := h.als, bar := h.bar', bar' := h.bar
    m1 := h.m1, m2 := h.m2, m3 := h.m3, T0 := h.T0
    d01 := h.d01, d12 := h.d12, d13 := h.d13, d02 := h.d02, d03 := h.d03, d23 := h.d23 }

theorem al_ab : α0*(a+b) ≤ c := by
  calc α0*(a+b) = (α0+α2)*b + α3*c := by rw [mul_add, h.bar]; ring
    _ ≤ (α0+α2)*c + α3*c := by have := mul_lt_mul_of_pos_left h.bc (add_pos h.al0 h.al2); linarith
    _ = (α0+α2+α3)*c := by ring
    _ = c := by rw [h.als, one_mul]
theorem al_ac : α0*(a+c) ≤ c := by
  calc α0*(a+c) = α2*b + (α0+α3)*c := by rw [mul_add, h.bar]; ring
    _ ≤ α2*c + (α0+α3)*c := by have := mul_lt_mul_of_pos_left h.bc h.al2; linarith
    _ = (α0+α2+α3)*c := by ring
    _ = c := by rw [h.als, one_mul]

theorem v_le : α0*v ≤ y := by
  have h3 : (α0*v)^2 ≤ y^2 := by
    calc (α0*v)^2 = (α0*(a+b))*(α0*(a'+b')) := by rw [mul_pow, ← h.g02]; ring
      _ ≤ c*c' := mul_le_mul h.al_ab h.swap.al_ab (mul_pos h.al0 (add_pos h.a0' h.b0')).le h.c0.le
      _ = y^2 := h.g13
  exact (pow_le_pow_iff_left₀ (mul_pos h.al0 h.v0).le h.y0.le two_ne_zero).mp h3
theorem w_le : α0*w ≤ y := by
  have h3 : (α0*w)^2 ≤ y^2 := by
    calc (α0*w)^2 = (α0*(a+c))*(α0*(a'+c')) := by rw [mul_pow, ← h.g03]; ring
      _ ≤ c*c' := mul_le_mul h.al_ac h.swap.al_ac (mul_pos h.al0 (add_pos h.a0' h.c0')).le h.c0.le
      _ = y^2 := h.g13
  exact (pow_le_pow_iff_left₀ (mul_pos h.al0 h.w0).le h.y0.le two_ne_zero).mp h3

theorem Y0 : 0 < Y := inv_pos_of h.y0 h.hY

/-- `α0^3 Y ≤ V` -/
theorem V_ge : α0^3*Y ≤ V := by
  have h1 : (α0*v)^3 ≤ y^3 := pow_le_pow_left₀ (mul_pos h.al0 h.v0).le h.v_le 3
  have h2 : (α0^3*Y)*v^3 ≤ V*v^3 := by
    rw [h.hV, ← h.hY]
    calc α0^3*Y*v^3 = Y*(α0*v)^3 := by ring
      _ ≤ Y*y^3 := mul_le_mul_of_nonneg_left h1 h.Y0.le
  exact le_of_mul_le_mul_right h2 (pow_pos h.v0 3)
/-- `α0^3 Y ≤ W` -/
theorem W_ge : α0^3*Y ≤ W := by
  have h1 : (α0*w)^3 ≤ y^3 := pow_le_pow_left₀ (mul_pos h.al0 h.w0).le h.w_le 3
  have h2 : (α0^3*Y)*w^3 ≤ W*w^3 := by
    rw [h.hW, ← h.hY]
    calc α0^3*Y*w^3 = Y*(α0*w)^3 := by ring
      _ ≤ Y*y^3 := mul_le_mul_of_nonneg_left h1 h.Y0.le
  exact le_of_mul_le_mul_right h2 (pow_pos h.w0 3)

end Core
end

/-- lower end of `s` -/
theorem box_s {α μ s t : ℝ} (h1 : 3817/10000 ≤ α) (hμ : 399/400 ≤ μ) (hs : 0 < s) (ht0 : 0 < t) (ht : t ≤ 1)
    (h : α^3 + μ*α ≤ t*s^3*(1+μ*α)) : 681/1000 ≤ s := by
  by_contra hc
  push Not at hc
  have h3 : s^3 ≤ (681/1000)^3 := pow_le_pow_left₀ hs.le hc.le 3
  have hs3 : 0 < s^3 := pow_pos hs 3
  have h4 : t*s^3 ≤ (681/1000)^3 := by nlinarith
  have h5 : (3817/10000:ℝ)^3 ≤ α^3 := pow_le_pow_left₀ (by norm_num) h1 3
  have h6 : (399/400:ℝ)*(3817/10000) ≤ μ*α := mul_le_mul hμ h1 (by norm_num) (by linarith)
  have h7 : t*s^3*(1+μ*α) ≤ (681/1000)^3*(1+μ*α) := mul_le_mul_of_nonneg_right h4 (by linarith)
  norm_num at h3 h4 h5 h6 h7
  linarith

/-- upper end of `r` (`u = α/s`; tangent of `u^3` at `10/17`) -/
theorem box_r {u μ r s t : ℝ} (hu : 0 < u) (hs : 0 < s) (hus : u*(1+s) ≤ 1) (hs7 : s ≤ 7/10) (hμ0 : 0 < μ)
    (hμ : μ ≤ 10011/10000) (ht0 : 624/625 ≤ t) (_ht1 : t ≤ 1) (_hr : 0 < r)
    (h : r^3*(t*(1+μ*(u*s)) + u^3) ≤ μ*(u*s)) : r ≤ 635/1000 := by
  by_contra hc
  push Not at hc
  have h3 : (635/1000:ℝ)^3 ≤ r^3 := pow_le_pow_left₀ (by norm_num) hc.le 3
  have hp : 0 < u*s := mul_pos hu hs
  have hq : 0 < t*(1+μ*(u*s)) + u^3 := by positivity
  have h4 : (635/1000:ℝ)^3*(t*(1+μ*(u*s)) + u^3) ≤ μ*(u*s) := (mul_le_mul_of_nonneg_right h3 hq.le).trans h
  -- tangent line of the cube
  have h5 : 3*(10/17)^2*u - 2*(10/17)^3 ≤ u^3 := by
    nlinarith [mul_nonneg (show 0 ≤ u + 2*(10/17) by linarith) (sq_nonneg (u - 10/17))]
  have h6 : u*s ≤ 7/10*u := by nlinarith
  have h7 : u*s ≤ 1 - u := by linarith
  have h8 : μ*(u*s) ≤ 10011/10000*(u*s) := mul_le_mul_of_nonneg_right hμ hp.le
  have h9 : t*(1+μ*(u*s)) = t + t*(μ*(u*s)) := by ring
  have h10 : 624/625*(μ*(u*s)) ≤ t*(μ*(u*s)) := mul_le_mul_of_nonneg_right ht0 (mul_pos hμ0 hp).le
  norm_num at h3 h4 h5
  nlinarith

section
variable {e x y z v w E X Y Z V W a b c a' b' c' α0 α2 α3 μ1 μ2 μ3 T : ℝ}

/-- the small box in the units of the core -/
theorem Core.box (h : Core e x y z v w E X Y Z V W a b c a' b' c' α0 α2 α3 μ1 μ2 μ3 T)
    (f1 : 247/400 ≤ x/e) (f2 : y/e ≤ 7/10) (f4 : 624/625 ≤ e^3) (f5 : 399/400 ≤ μ1) (f6 : μ1 ≤ 10011/10000) :
    3817/10000 ≤ α0 ∧ α0 ≤ 7/17 ∧ 681/1000 ≤ y/e ∧ x/e ≤ 635/1000 := by
  have he := h.e0
  have he' := he.ne'
  obtain ⟨r, hr⟩ : ∃ r, r = x/e := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = y/e := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = e^3 := ⟨_, rfl⟩
  have xr : x = e*r := by rw [hr]; field_simp
  have ys : y = e*s := by rw [hs]; field_simp
  rw [← hr] at f1 ⊢
  rw [← hs] at f2 ⊢
  rw [← ht] at f4
  have r0 : 0 < r := by linarith
  have s0 : 0 < s := by rw [hs]; exact div_pos h.y0 he
  have t0 : 0 < t := by linarith
  have t1 : t ≤ 1 := by rw [ht]; exact pow_le_one₀ he.le h.e1.le
  have hX : X*(t*r^3) = 1 := by rw [ht, ← mul_pow, ← xr]; exact h.hX
  have hY : Y*(t*s^3) = 1 := by rw [ht, ← mul_pow, ← ys]; exact h.hY
  have a0 := h.al0
  have a1 : 0 < 1 - α0 := by have := h.als; have := h.al2; have := h.al3; linarith
  have g1 : (1-α0)*r ≤ α0 := by
    have h1 := h.al_lower
    rw [xr] at h1
    exact le_of_mul_le_mul_left (show e*((1-α0)*r) ≤ e*α0 by linarith) he
  have g2 : α0 ≤ (1-α0)*s := by
    have h1 := h.al_upper
    rw [ys] at h1
    exact le_of_mul_le_mul_left (show e*α0 ≤ e*((1-α0)*s) by linarith) he
  have low : 3817/10000 ≤ α0 := by
    have := mul_le_mul_of_nonneg_left f1 a1.le
    linarith
  have up : α0 ≤ 7/17 := by
    have := mul_le_mul_of_nonneg_left f2 a1.le
    linarith
  have ts0 : 0 < t*s^3 := by positivity
  have tr0 : 0 < t*r^3 := by positivity
  refine ⟨low, up, ?_, ?_⟩
  · apply box_s low f5 s0 t0 t1
    have h1 := h.mass1_Y
    have h2 := h.W_ge
    have h3 : (α0^3 + μ1*α0)*Y ≤ 1 + μ1*α0 := by linarith
    calc α0^3 + μ1*α0 = ((α0^3 + μ1*α0)*Y)*(t*s^3) := by rw [mul_assoc, hY, mul_one]
      _ ≤ (1+μ1*α0)*(t*s^3) := mul_le_mul_of_nonneg_right h3 ts0.le
      _ = t*s^3*(1+μ1*α0) := by ring
  · have eu : α0 = α0/s*s := by field_simp
    refine box_r (u := α0/s) (div_pos a0 s0) s0 ?_ f2 h.m1 f6 f4 t1 r0 ?_
    · rw [div_mul_eq_mul_div, div_le_one s0]; linarith
    · rw [← eu]
      have h1 := h.mass1_X
      have h2 := h.V_ge
      have h3 : 1 + μ1*α0 + α0^3*Y ≤ μ1*α0*X := by linarith
      have h4 : t*s^3*Y = 1 := by rw [mul_comm]; exact hY
      have h5 : (α0/s)^3 = α0^3*Y*t := by
        rw [div_pow, div_eq_iff (pow_pos s0 3).ne']
        linear_combination (-(α0^3))*h4
      calc r^3*(t*(1+μ1*α0) + (α0/s)^3) = (1 + μ1*α0 + α0^3*Y)*(t*r^3) := by rw [h5]; ring
        _ ≤ (μ1*α0*X)*(t*r^3) := mul_le_mul_of_nonneg_right h3 tr0.le
        _ = μ1*α0*(X*(t*r^3)) := by ring
        _ = μ1*α0 := by rw [hX, mul_one]

end

section
variable {A B m : Fin 4 → ℝ} {P : Fin 4 → Fin 4 → ℝ} {lam c0 sig : ℝ}

/-- **The small box**: `r = d12/d01 ≤ .635`, `s = d13/d01 ≥ .681`, `al0` in `[.3817, 7/17]`. -/
theorem Hyp.box (h : Hyp A B m P lam c0 sig) :
    Q A B 1 2 ≤ (635/1000)^2 * Q A B 0 1 ∧ (681/1000)^2 * Q A B 0 1 ≤ Q A B 1 3 ∧
      3817/10000 ≤ al A B 0 ∧ al A B 0 ≤ 7/17 := by
  obtain ⟨l, hl, hl3⟩ := exists_cbrt h.lam0
  have C := h.core hl hl3
  obtain ⟨p1, p2, p3, q, R⟩ := h.red hl hl3
  obtain ⟨f1, f2, -, f4, f5, f6, -, -, -⟩ := R.final
  obtain ⟨g1, g2, g3, g4⟩ := C.box f1 f2 f4 f5 f6
  have hκ : 0 < c0/l^2 := div_pos h.c0pos (by positivity)
  have hc0 := h.c0pos
  have he := C.e0
  have hx := C.x0
  have hy := C.y0
  have q01 : Q A B 0 1 = c0/l^2*(l/P 0 1)^2 := by rw [← C.g01]; unfold Q; field_simp
  have q12 : Q A B 1 2 = c0/l^2*(l/P 1 2)^2 := by rw [← C.g12]; unfold Q; field_simp
  have q13 : Q A B 1 3 = c0/l^2*(l/P 1 3)^2 := by rw [← C.g13]; unfold Q; field_simp
  rw [le_div_iff₀ he] at g3
  rw [div_le_iff₀ he] at g4
  refine ⟨?_, ?_, g1, g2⟩
  · rw [q01, q12]
    calc c0/l^2*(l/P 1 2)^2 ≤ c0/l^2*(635/1000*(l/P 0 1))^2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le g4 2) hκ.le
      _ = _ := by ring
  · rw [q01, q13]
    calc (681/1000)^2*(c0/l^2*(l/P 0 1)^2) = c0/l^2*(681/1000*(l/P 0 1))^2 := by ring
      _ ≤ c0/l^2*(l/P 1 3)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) g3 2) hκ.le

/-- step 3 on the second axis: `mean of B < B 1` and `B 0 < mean of B`. -/
theorem Hyp.meanB (h : Hyp A B m P lam c0 sig) : mBarA m B < B 1 ∧ B 0 < mBarA m B := by
  obtain ⟨l, hl, hl3⟩ := exists_cbrt h.lam0
  have C := (h.core hl hl3).swap
  have m0 := h.mpos 0
  have m1 := h.mpos 1
  have m2 := h.mpos 2
  have m3 := h.mpos 3
  have hκ : 0 < c0/l^2 := div_pos h.c0pos (by positivity)
  obtain ⟨c0', c1', -, -⟩ := centred (A := B) h.mpos
  have F0 : 0 < m 0/(m 0+m 1+m 2+m 3) := by positivity
  have b01 : 0 < B 1 - B 0 := sub_pos.mpr (h.Blt (by decide) h.A01)
  have b12 : 0 < B 2 - B 1 := sub_pos.mpr (h.Blt (by decide) h.A12)
  have b13 : 0 < B 3 - B 1 := sub_pos.mpr (h.Blt (by decide) (h.A12.trans h.A23))
  have hN0 : 0 < m 1/m 0*(B 1-B 0) + m 2/m 0*((B 1-B 0)+(B 2-B 1)) + m 3/m 0*((B 1-B 0)+(B 3-B 1)) := by positivity
  have hN1 : 0 < (B 1-B 0) - m 2/m 0*(B 2-B 1) - m 3/m 0*(B 3-B 1) := by
    have h1 := mul_pos hκ C.N1_pos
    have h2 : c0/l^2*((B 1-B 0)/(c0/l^2) - m 2/m 0*((B 2-B 1)/(c0/l^2)) - m 3/m 0*((B 3-B 1)/(c0/l^2))) =
        (B 1-B 0) - m 2/m 0*(B 2-B 1) - m 3/m 0*(B 3-B 1) := by
      have := hκ.ne'
      generalize c0/l^2 = κ at this ⊢
      field_simp <;> ring
    rwa [h2] at h1
  have g0 := mul_pos F0 hN0
  have g1 := mul_pos F0 hN1
  exact ⟨by linarith, by linarith⟩

end

/-- **Part A with the small box** (all of `partA` and the four other ends): `d12/d01` in `[.6175, .635]`, `d13/d01` in
`[.681, .7]`, `P01^3/lam` in `(1, 1+1/624]`, `m1/m0` in `[.9975, 1.0011]`, `m2/m0 ≤ .00075`, `m3/m0 ≤ .00082`. -/
theorem partA_box (A B m : Fin 4 → ℝ) (P : Fin 4 → Fin 4 → ℝ) (lam c0 sig : ℝ)
    (hD : MinkChainData epsMT_pmmppp A B m P lam c0) (hlam : lam = 1 / (m 0 + m 1 + m 2 + m 3)) (hT : T1Poly m A)
    (hDz : ∀ k l, k ≠ l → m k * m l * (P k l ^ 3 - lam) = sig * Del A B k * Del A B l) (hsig : sig < 0)
    (hty : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ 0 < e * Del A B 0 ∧ 0 < -(e * Del A B 1) ∧ 0 < e * Del A B 2 ∧
      0 < e * Del A B 3) :
    ((247/400)^2 * Q A B 0 1 ≤ Q A B 1 2 ∧ Q A B 1 2 ≤ (635/1000)^2 * Q A B 0 1) ∧
      ((681/1000)^2 * Q A B 0 1 ≤ Q A B 1 3 ∧ Q A B 1 3 ≤ (7/10)^2 * Q A B 0 1) ∧
      (lam < P 0 1 ^ 3 ∧ P 0 1 ^ 3 ≤ (1 + 1/624) * lam) ∧
      (399/400 * m 0 ≤ m 1 ∧ m 1 ≤ 10011/10000 * m 0 ∧ m 2 ≤ 3/4000 * m 0 ∧ m 3 ≤ 41/50000 * m 0) ∧
      (3817/10000 ≤ al A B 0 ∧ al A B 0 ≤ 7/17) ∧
      (mBarA m A < A 1 ∧ A 0 < mBarA m A ∧ mBarA m B < B 1 ∧ B 0 < mBarA m B) := by
  have H := hyp_of hD hlam hT hDz hsig hty
  obtain ⟨⟨h1, h2, -⟩, h3, h4, h5, h6⟩ := H.main
  obtain ⟨b1, b2, b3, b4⟩ := H.box
  obtain ⟨c1, c2⟩ := H.meanB
  exact ⟨⟨h1, b1⟩, ⟨b2, h2⟩, h3, h4, ⟨b3, b4⟩, h5, h6, c1, c2⟩

/-- **Bridge to the full proof**: the hypotheses of `CaseOnF epsMT_pmmppp 1 (-1) 1 1 (-1)` in their text, for any function `D`
that equals `Del A B` (the full proof's `C127Asm.Del A B`), give the inner form `Hyp`.  `T1Poly`, `mBarA`, `epsMT_pmmppp` have the text
of the full proof, so its terms are accepted as they are. -/
theorem hyp_of_main {A B m : Fin 4 → ℝ} {P : Fin 4 → Fin 4 → ℝ} {lam c0 sig : ℝ} {D : Fin 4 → ℝ}
    (hDel : ∀ k, D k = Del A B k) (h01 : A 0 < A 1) (h12 : A 1 < A 2) (h23 : A 2 < A 3) (hm : ∀ k, 0 < m k)
    (hc0 : 0 < c0) (hQ : ∀ k l, k ≠ l → P k l ^ 2 * ((A k - A l) * (B k - B l)) = c0)
    (heps : ∀ k l, k ≠ l → 0 < epsMT_pmmppp k l * P k l) (hlam : lam = 1 / (m 0 + m 1 + m 2 + m 3)) (hT : T1Poly m A)
    (hDz : ∀ k l, k ≠ l → m k * m l * (P k l ^ 3 - lam) = sig * D k * D l)
    (hty : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < ε * 1 * D 0 ∧ 0 < ε * (-1) * D 1 ∧ 0 < ε * 1 * D 2 ∧ 0 < ε * 1 * D 3)
    (hsK : 0 < (-1) * sig) : Hyp A B m P lam c0 sig := by
  have hD : D = Del A B := funext hDel
  subst hD
  obtain ⟨s01, s02, s03, s12, s13, s23⟩ := eps_signs heps
  obtain ⟨e, he, t0, t1, t2, t3⟩ := hty
  exact ⟨h01, h12, h23, hm, hc0, hQ, s01, s02, s03, s12, s13, s23, hlam, hT, hDz, by linarith,
    ⟨e, he, by linarith, by linarith, by linarith, by linarith⟩⟩

end P32A

#print axioms P32A.hyp_of_main
#print axioms P32A.Hyp.box
#print axioms P32A.Hyp.meanB
#print axioms P32A.partA_box

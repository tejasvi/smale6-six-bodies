import RB

set_option autoImplicit false

/-!
# RC.lean: the relations of the program vanish at a kite with the T1 relation

`g1_zero .. g8_zero` (mode 3): `t3 = n y3` (relations 2, 8: up to the sign) and `G = 0`. `pw_of`: the masses of `prW` (`w = 1 / n`), `w1_zero .. w8_zero` (mode 4): `G = 0`.
`g9_lt`, `w9_lt`, `hol_neg` (relation 9): `G > 0` says `m y2 + 2 p - 2 q < n y3`, and `Hc < 0` by HoldC.
-/

namespace KSL

open KS

/-! ### mode 3 -/

theorem G0 (k : KT) {t : ℝ} (h : t = (k.n * k.y3) ^ 2) : k.n ^ 2 - k.toKD.z3 * t = 0 := by
  rw [h]; linear_combination -(k.n ^ 2) * k.hy3s

variable {k : KT} {f : SPrF ℝ} {j : SPrK ℝ} {a : SPrM ℝ} {r : SPrR ℝ}

theorem t3_1 (h : k.EE 1 (-1)) : 2 * k.p + k.m * k.y2 = k.n * k.y3 := by unfold KT.EE at h; linarith
theorem t3_2 (h : k.EE (-1) (-1) ∨ k.EE (-1) 1) : 2 * k.p - k.m * k.y2 = k.n * k.y3 ∨ 2 * k.p - k.m * k.y2 = -(k.n * k.y3) := by
  unfold KT.EE at h
  rcases h with h | h
  · left; linarith
  · right; linarith
theorem t3_7 (h : k.Anti 1 (-1)) : -(2 * k.q) + k.m * k.y2 = k.n * k.y3 := by unfold KT.Anti at h; linarith
theorem t3_8 (h : k.Anti (-1) (-1) ∨ k.Anti (-1) 1) : -(2 * k.q) - k.m * k.y2 = k.n * k.y3 ∨ -(2 * k.q) - k.m * k.y2 = -(k.n * k.y3) := by
  unfold KT.Anti at h
  rcases h with h | h
  · left; linarith
  · right; linarith
theorem sq_pm {x y : ℝ} (h : x = y ∨ x = -y) : x * x = y ^ 2 := by rcases h with h | h <;> rw [h] <;> ring
theorem s2_4 (h : k.OO) : (k.m * k.y2) * (k.m * k.y2) + -(2 * k.q) * -(2 * k.q) = (k.n * k.y3) ^ 2 := by unfold KT.OO at h; linear_combination h
theorem s2_5 (h : (k.n * k.y3) ^ 2 - (k.m * k.y2) ^ 2 + 4 * k.q ^ 2 = 0) : (k.m * k.y2) * (k.m * k.y2) - -(2 * k.q) * -(2 * k.q) = (k.n * k.y3) ^ 2 := by linear_combination -h
/-- the Mixed relation in the masses -/
theorem mx_z (h : k.Mx) : k.n ^ 2 * k.toKD.z2 = k.m ^ 2 * k.toKD.z3 := by
  unfold KT.Mx at h
  apply mul_left_cancel₀ (pow_pos k.hy2 2).ne'
  linear_combination k.n ^ 2 * k.hy2s - k.n ^ 2 * k.hy3s - (k.toKD.z3 * (k.m * k.y2 + k.n * k.y3)) * h

theorem g1_zero (h : k.EE 1 (-1)) (ha : PM k.toKD f j a) (hr : PR k r) {o : SG1 ℝ} (e : Eg1 a r o) : o.t3 = k.n * k.y3 ∧ o.G = 0 := by
  have h1 : o.t3 = k.n * k.y3 := by rw [e.t3, hr.R, hr.t2]; exact t3_1 h
  exact ⟨h1, by rw [e.G, ha.nn, ha.z3, h1]; exact G0 k (by ring)⟩
theorem g2_zero (h : k.EE (-1) (-1) ∨ k.EE (-1) 1) (ha : PM k.toKD f j a) (hr : PR k r) {o : SG2 ℝ} (e : Eg2 a r o) :
    (o.t3 = k.n * k.y3 ∨ o.t3 = -(k.n * k.y3)) ∧ o.G = 0 := by
  have h1 : o.t3 = k.n * k.y3 ∨ o.t3 = -(k.n * k.y3) := by rw [e.t3, hr.R, hr.t2]; exact t3_2 h
  exact ⟨h1, by rw [e.G, ha.nn, ha.z3]; exact G0 k (sq_pm h1)⟩
theorem g3_zero (h : k.Mx) (ha : PM k.toKD f j a) {o : SG3 ℝ} (e : Eg3 a o) : o.G = 0 := by
  rw [e.G, ha.nn, ha.z2, ha.z3, ha.m]; linear_combination mx_z h
theorem g4_zero (h : k.OO) (ha : PM k.toKD f j a) (hr : PR k r) {o : SG4 ℝ} (e : Eg4 a r o) : o.G = 0 := by
  rw [e.G, ha.nn, ha.z3, e.s2, hr.t2, hr.J]; exact G0 k (s2_4 h)
theorem g5_zero (h : (k.n * k.y3) ^ 2 - (k.m * k.y2) ^ 2 + 4 * k.q ^ 2 = 0) (ha : PM k.toKD f j a) (hr : PR k r) {o : SG5 ℝ} (e : Eg5 a r o) : o.G = 0 := by
  rw [e.G, ha.nn, ha.z3, e.s2, hr.t2, hr.J]; exact G0 k (s2_5 h)
theorem g7_zero (h : k.Anti 1 (-1)) (ha : PM k.toKD f j a) (hr : PR k r) {o : SG7 ℝ} (e : Eg7 a r o) : o.t3 = k.n * k.y3 ∧ o.G = 0 := by
  have h1 : o.t3 = k.n * k.y3 := by rw [e.t3, hr.J, hr.t2]; exact t3_7 h
  exact ⟨h1, by rw [e.G, ha.nn, ha.z3, h1]; exact G0 k (by ring)⟩
theorem g8_zero (h : k.Anti (-1) (-1) ∨ k.Anti (-1) 1) (ha : PM k.toKD f j a) (hr : PR k r) {o : SG8 ℝ} (e : Eg8 a r o) :
    (o.t3 = k.n * k.y3 ∨ o.t3 = -(k.n * k.y3)) ∧ o.G = 0 := by
  have h1 : o.t3 = k.n * k.y3 ∨ o.t3 = -(k.n * k.y3) := by rw [e.t3, hr.J, hr.t2]; exact t3_8 h
  exact ⟨h1, by rw [e.G, ha.nn, ha.z3]; exact G0 k (sq_pm h1)⟩

/-! ### mode 4: the masses with `w = 1 / n` -/

structure PW (k : KD) (a : SPrW ℝ) : Prop where
  w : a.w = k.n⁻¹
  mw : a.mw = k.m * k.n⁻¹
  m : a.m = k.m
  z3 : a.z3 = k.z3
  z2 : a.z2 = k.n⁻¹ * k.z2
  w3 : a.w3 = k.n⁻¹ ^ 3

theorem pw_of {k : KD} {xi S : ℝ} {q : SKit ℝ} {f : SPrF ℝ} {j : SPrK ℝ} {a : SPrW ℝ} (h : Fx k xi S) (hq : IsKit k q) (hf : PF k S f) (hj : PK k xi f j) (e : EprW q f j a) :
    PW k a := by
  have hn : k.n * k.n⁻¹ = 1 := mul_inv_cancel₀ k.hn.ne'
  have hEd : k.E * (k.B2 - k.B3) ≠ 0 := mul_ne_zero h.E0.ne' h.d.ne'
  have i1 : k.t0 * k.B2 * (k.t0 * k.B2)⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero h.t0.ne h.B2.ne')
  have i2 : k.u * k.B2 * (k.u * k.B2)⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero k.hu h.B2.ne')
  have i3 : k.u * (k.E * (k.B2 - k.B3)) * (k.u * (k.E * (k.B2 - k.B3)))⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero k.hu hEd)
  have hed : a.ed = k.E * (k.B2 - k.B3) := by rw [e.ed, hq.E, hq.d]
  have hmn : k.m * (k.u * k.B2) = -(k.n * (k.v * k.B3)) := by
    apply mul_right_cancel₀ hEd
    linear_combination k.B2 * h.mu + k.B3 * h.nv
  have w : a.w = k.n⁻¹ := by
    rw [e.w, hed, hf.t0, hq.v, hq.B2]
    linear_combination (-(1 / 2) * k.n⁻¹ * (k.t0 * k.B2)⁻¹) * h.nv + (1 / 2 * k.v * (k.E * (k.B2 - k.B3)) * (k.t0 * k.B2)⁻¹) * hn + k.n⁻¹ * i1
  have mw : a.mw = k.m * k.n⁻¹ := by
    rw [e.mw, hj.vB, hq.u, hq.B2]
    linear_combination (k.m * k.n⁻¹) * i2 - (k.n⁻¹ * (k.u * k.B2)⁻¹) * hmn + (k.v * k.B3 * (k.u * k.B2)⁻¹) * hn
  have m : a.m = k.m := by
    rw [e.m, hed, hf.t0, hq.u, hq.B3]
    linear_combination -(k.u * (k.E * (k.B2 - k.B3)))⁻¹ * h.mu + k.m * i3
  refine ⟨w, mw, m, ?_, ?_, ?_⟩
  · rw [e.z3, m, hj.x3, hj.L]; rfl
  · rw [e.z2, w, hj.x2, hj.L]; unfold KD.z2; linear_combination -(k.x2 - k.x3) * hn
  · rw [e.w3, w]; ring

/-- the numbers of the stages `w1 .. w8` -/
theorem wj {j : SPrK ℝ} {xi : ℝ} {a : SPrW ℝ} (hj : PK k.toKD xi f j) (ha : PW k.toKD a) {M c0 h ir rho y2 t2 hq : ℝ}
    (eM : M = 1 + 2 * a.w + a.mw) (ec : c0 = a.mw * j.x2 + j.x3) (eh : h = c0 * c0 + M * M) (ei : ir = (Real.sqrt h)⁻¹) (er : rho = h * ir) (ey : y2 = (Real.sqrt a.z2)⁻¹)
    (et : t2 = a.m * y2) (eq : hq = 1 / 2 * (rho + c0)) :
    ∃ s : ℝ, 0 < s ∧ s ^ 2 * k.n⁻¹ = 1 ∧ t2 = s * (k.m * k.y2) ∧ M * (Real.sqrt hq)⁻¹ * ir = s * (2 * k.p) ∧ 2 * (hq * (Real.sqrt hq)⁻¹ * ir) = s * -(2 * k.q) ∧
      4 * (hq * (ir * ir)) = s ^ 2 * (2 * k.q) ^ 2 := by
  have hn : k.n * k.n⁻¹ = 1 := mul_inv_cancel₀ k.hn.ne'
  have hs2 : Real.sqrt k.n ^ 2 * k.n⁻¹ = 1 := by rw [Real.sq_sqrt k.hn.le, hn]
  have hs0 : 0 < Real.sqrt k.n := Real.sqrt_pos.mpr k.hn
  have hc : c0 = -(k.n⁻¹ * k.toKD.z0) := by rw [ec, ha.mw, hj.x2, hj.x3]; unfold KD.z0; linear_combination -k.x3 * hn
  have hM : M = k.n⁻¹ * k.toKD.M := by rw [eM, ha.w, ha.mw]; unfold KD.M; linear_combination -hn
  have hy : y2 = Real.sqrt k.n * k.y2 := by
    rw [ey, ha.z2]; apply isq (mul_pos hs0 k.hy2)
    linear_combination (k.y2 ^ 2 * k.toKD.z2) * hs2 + k.hy2s
  exact ⟨Real.sqrt k.n, hs0, hs2, by rw [et, ha.m, hy]; ring, rj (k := k) (inv_pos.mpr k.hn) hs0 hs2 hc hM eh ei er eq⟩

theorem W0 (k : KT) {s t : ℝ} (hs : s ^ 2 * k.n⁻¹ = 1) (h : t = s ^ 2 * (k.n * k.y3) ^ 2) : 1 - k.n⁻¹ ^ 3 * (k.toKD.z3 * t) = 0 := by
  have hn : k.n * k.n⁻¹ = 1 := mul_inv_cancel₀ k.hn.ne'
  rw [h]
  linear_combination -((k.n * k.n⁻¹) ^ 2 * (k.y3 ^ 2 * k.toKD.z3)) * hs - (k.y3 ^ 2 * k.toKD.z3 * (k.n * k.n⁻¹ + 1)) * hn - k.hy3s

variable {xi : ℝ} {w : SPrW ℝ}

theorem w1_zero (h : k.EE 1 (-1)) (hj : PK k.toKD xi f j) (ha : PW k.toKD w) {o : SW1 ℝ} (e : Ew1 j w o) : o.G = 0 := by
  obtain ⟨s, -, hs, h2, h3, -, -⟩ := wj hj ha e.M e.c0 e.h e.ir e.rho e.y2 e.t2 e.hq
  rw [e.G, ha.w3, ha.z3, e.t3, e.y0, e.iq0, h3, h2]
  exact W0 k hs (by rw [← t3_1 h]; ring)
theorem w2_zero (h : k.EE (-1) (-1) ∨ k.EE (-1) 1) (hj : PK k.toKD xi f j) (ha : PW k.toKD w) {o : SW2 ℝ} (e : Ew2 j w o) : o.G = 0 := by
  obtain ⟨s, -, hs, h2, h3, -, -⟩ := wj hj ha e.M e.c0 e.h e.ir e.rho e.y2 e.t2 e.hq
  rw [e.G, ha.w3, ha.z3, e.t3, e.y0, e.iq0, h3, h2]
  exact W0 k hs (by rw [← sq_pm (t3_2 h)]; ring)
theorem w7_zero (h : k.Anti 1 (-1)) (hj : PK k.toKD xi f j) (ha : PW k.toKD w) {o : SW7 ℝ} (e : Ew7 j w o) : o.G = 0 := by
  obtain ⟨s, -, hs, h2, -, h3, -⟩ := wj hj ha e.M e.c0 e.h e.ir e.rho e.y2 e.t2 e.hq
  rw [e.G, ha.w3, ha.z3, e.t3, e.y0, e.iq0, h3, h2]
  exact W0 k hs (by rw [← t3_7 h]; ring)
theorem w8_zero (h : k.Anti (-1) (-1) ∨ k.Anti (-1) 1) (hj : PK k.toKD xi f j) (ha : PW k.toKD w) {o : SW8 ℝ} (e : Ew8 j w o) : o.G = 0 := by
  obtain ⟨s, -, hs, h2, -, h3, -⟩ := wj hj ha e.M e.c0 e.h e.ir e.rho e.y2 e.t2 e.hq
  rw [e.G, ha.w3, ha.z3, e.t3, e.y0, e.iq0, h3, h2]
  exact W0 k hs (by rw [← sq_pm (t3_8 h)]; ring)
theorem w4_zero (h : k.OO) (hj : PK k.toKD xi f j) (ha : PW k.toKD w) {o : SW4 ℝ} (e : Ew4 j w o) : o.G = 0 := by
  obtain ⟨s, -, hs, h2, -, -, h3⟩ := wj hj ha e.M e.c0 e.h e.ir e.rho e.y2 e.t2 e.hq
  rw [e.G, ha.w3, ha.z3, e.s2, h3, h2]
  exact W0 k hs (by rw [← s2_4 h]; ring)
theorem w5_zero (h : (k.n * k.y3) ^ 2 - (k.m * k.y2) ^ 2 + 4 * k.q ^ 2 = 0) (hj : PK k.toKD xi f j) (ha : PW k.toKD w) {o : SW5 ℝ} (e : Ew5 j w o) : o.G = 0 := by
  obtain ⟨s, -, hs, h2, -, -, h3⟩ := wj hj ha e.M e.c0 e.h e.ir e.rho e.y2 e.t2 e.hq
  have h4 : (-4 : ℝ) * (o.hq * (o.ir * o.ir)) = -(s ^ 2 * (2 * k.q) ^ 2) := by rw [← h3]; ring
  rw [e.G, ha.w3, ha.z3, e.s2, h4, h2]
  exact W0 k hs (by rw [← s2_5 h]; ring)
theorem w3_zero (h : k.Mx) (ha : PW k.toKD w) {o : SW3 ℝ} (e : Ew3 j w o) : o.G = 0 := by
  have hn : k.n * k.n⁻¹ = 1 := mul_inv_cancel₀ k.hn.ne'
  rw [e.G, ha.w3, ha.z3, ha.z2, ha.m]
  linear_combination (k.n⁻¹ ^ 3) * mx_z h - (k.n⁻¹ * k.toKD.z2 * (k.n * k.n⁻¹ + 1)) * hn

/-! ### relation 9 -/

theorem lt9 {t : ℝ} (ht : t = k.m * k.y2 + 2 * k.p - 2 * k.q) (h : k.toKD.z3 * t ^ 2 < k.n ^ 2) : k.m * k.y2 + 2 * k.p - 2 * k.q < k.n * k.y3 := by
  rw [← ht]
  have h1 : t ^ 2 < (k.n * k.y3) ^ 2 := by
    have h2 := mul_lt_mul_of_pos_left h (pow_pos k.hy3 2)
    have h3 : k.y3 ^ 2 * (k.toKD.z3 * t ^ 2) = t ^ 2 := by linear_combination t ^ 2 * k.hy3s
    rw [h3] at h2
    calc t ^ 2 < k.y3 ^ 2 * k.n ^ 2 := h2
      _ = (k.n * k.y3) ^ 2 := by ring
  exact lt_of_pow_lt_pow_left₀ 2 (mul_pos k.hn k.hy3).le h1

theorem g9_lt (ha : PM k.toKD f j a) (hr : PR k r) {o : SG9 ℝ} (e : Eg9 a r o) (h : 0 < o.G) : k.m * k.y2 + 2 * k.p - 2 * k.q < k.n * k.y3 := by
  rw [e.G, ha.nn, ha.z3] at h
  refine lt9 (t := o.t3) (by rw [e.t3, hr.R, hr.J, hr.t2]; ring) ?_
  rw [sq]; linarith

theorem w9_lt (hj : PK k.toKD xi f j) (ha : PW k.toKD w) {o : SW9 ℝ} (e : Ew9 j w o) (h : 0 < o.G) : k.m * k.y2 + 2 * k.p - 2 * k.q < k.n * k.y3 := by
  obtain ⟨s, -, hs, h2, h3, h4, -⟩ := wj hj ha e.M e.c0 e.h e.ir e.rho e.y2 e.t2 e.hq
  have hn : k.n * k.n⁻¹ = 1 := mul_inv_cancel₀ k.hn.ne'
  obtain ⟨t, ht⟩ : ∃ t, t = k.m * k.y2 + 2 * k.p - 2 * k.q := ⟨_, rfl⟩
  have h5 : o.t3 = s * t := by rw [e.t3, e.iq0, h3, h4, h2, ht]; ring
  rw [e.G, ha.w3, ha.z3, h5] at h
  refine lt9 (t := t) ht ?_
  have h6 : k.n ^ 2 * (1 - k.n⁻¹ ^ 3 * (k.toKD.z3 * (s * t * (s * t)))) = k.n ^ 2 - k.toKD.z3 * t ^ 2 := by
    linear_combination -(k.toKD.z3 * t ^ 2 * (k.n * k.n⁻¹) ^ 2) * hs - (k.toKD.z3 * t ^ 2 * (k.n * k.n⁻¹ + 1)) * hn
  have h7 := mul_pos (pow_pos k.hn 2) h
  rw [h6] at h7; linarith

theorem hol_neg {k : KD} {xi S : ℝ} {q : SKit ℝ} {f : SPrF ℝ} {j : SPrK ℝ} {a : SPrM ℝ} (hp : k.pi < 0) (h : Fx k xi S) (hq : IsKit k q) (hf : PF k S f) (ha : PM k f j a) {o : SHol ℝ}
    (e : Ehol q f a o) : o.Hc < 0 := by
  have hg : 0 < k.g := by linarith [h.g1]
  have hc : k.g * o.c = 1 := by
    rw [e.c, hq.d]
    apply mul_right_cancel₀ h.B2.ne'
    linear_combination h.gd + (k.g * (k.B2 - k.B3)) * hf.nu
  apply neg_l hg
  have h1 : k.g * o.Hc = 1 + 2 * k.m + 2 * k.n + k.m * k.n - (k.pi + 2 * k.m * k.a2 + 2 * k.n * k.a3 + k.m * k.n * k.g) := by
    rw [e.Hc, hf.iq, abs_of_neg hp, ha.m, ha.n, hq.a2, hq.a3]
    linear_combination (1 - k.pi + 2 * (k.m * (1 - k.a2)) + 2 * (k.n * (1 - k.a3)) + k.m * k.n) * hc
  rw [h1]; linarith [k.hH]

end KSL

#print axioms KSL.g9_lt
#print axioms KSL.w9_lt
#print axioms KSL.hol_neg
#print axioms KSL.g2_zero
#print axioms KSL.pw_of
#print axioms KSL.w1_zero
#print axioms KSL.w5_zero
#print axioms KSL.w3_zero

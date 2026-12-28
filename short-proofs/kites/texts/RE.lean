import RC
import RD

set_option autoImplicit false

/-!
# RE.lean: the last signs of the program at the end of a curve

`hh_eq`: the number `hh` of two forcings is a positive multiple of the form `HH`. `forc` of the relations 1, 2, 7, 8 is `n^3` times `bEE`, `bAnti`; `for3..` are `BMx`, `CMx`;
`for4..` are `n^3` times `BOO`, `COO`. `abr1`, `abr2` are `Abr`. `endE_..`, `endM_..`, `endO_..`: what the last tests say about the kite.
-/

namespace KSL

open KS

/-! ### the form of two forcings -/

/-- the numbers `x` of the program are `c` times the reduced forcing `u` -/
structure PH (k : KT) (x : SPhi ℝ) (c : ℝ) (u : ℝ × ℝ × ℝ) : Prop where
  a_ : x.a_ = c * k.f2 u.1 u.2.1 u.2.2 * k.toKD.B3
  b_ : x.b_ = c * k.f3 u.1 u.2.1 u.2.2 * k.toKD.B2

variable {k : KT} {q : SKit ℝ} {l : SKitE ℝ} {f : SPrF ℝ} {j : SPrK ℝ} {a : SPrM ℝ} {r : SPrR ℝ} {g : SForm ℝ} {c : SCol ℝ} {xi S : ℝ}

theorem ph_of (hq : IsKit k.toKD q) (ha : PM k.toKD f j a) {c0 c2 c3 s : ℝ} {x : SPhi ℝ} {u : ℝ × ℝ × ℝ} (e : Ephi q a c0 c2 c3 x)
    (h0 : c0 = s * u.1) (h2 : c2 = s * u.2.1) (h3 : c3 = s * u.2.2) : PH k x s u := by
  constructor
  · rw [e.a_, e.S, ha.M, ha.m, ha.n, hq.B3, h0, h2, h3]; unfold KT.f2; ring
  · rw [e.b_, e.S, ha.M, ha.m, ha.n, hq.B2, h0, h2, h3]; unfold KT.f3; ring
theorem pj_of (hq : IsKit k.toKD q) (ha : PM k.toKD f j a) {c2 c3 s : ℝ} {x : SPhj ℝ} {u : ℝ × ℝ × ℝ} (e : Ephj q a c2 c3 x)
    (h0 : 0 = u.1) (h2 : c2 = s * u.2.1) (h3 : c3 = s * u.2.2) : PH k (ph0 x) s u := by
  constructor
  · change x.a_ = _
    rw [e.a_, e.S, ha.M, ha.m, ha.n, hq.B3, ← h0, h2, h3]; unfold KT.f2; ring
  · change x.b_ = _
    rw [e.b_, e.S, ha.M, ha.m, ha.n, hq.B2, ← h0, h2, h3]; unfold KT.f3; ring

theorem hh_eq (h : Fx k.toKD xi S) (hc : PC k.toKD c) {x y : SPhi ℝ} {s t : ℝ} {u v : ℝ × ℝ × ℝ} (hx : PH k x s u) (hy : PH k y t v) {o : SHh ℝ} (e : Ehh c x y o) :
    k.toKD.K ^ 4 * k.toKD.t0 ^ 2 * o.H = s * t * (k.toKD.B2 * k.toKD.B3) ^ 2 * k.HH u v := by
  have h2 : k.toKD.B2 * k.toKD.B2⁻¹ = 1 := mul_inv_cancel₀ h.B2.ne'
  have h3 : k.toKD.B3 * k.toKD.B3⁻¹ = 1 := mul_inv_cancel₀ h.B3.ne'
  have e1 : k.HH u v = k.toKD.N k.toKD.F2 k.toKD.F2 * (k.f2 u.1 u.2.1 u.2.2 / k.toKD.B2) * (k.f2 v.1 v.2.1 v.2.2 / k.toKD.B2) +
      k.toKD.N k.toKD.F2 k.toKD.F3 * ((k.f2 u.1 u.2.1 u.2.2 / k.toKD.B2) * (k.f3 v.1 v.2.1 v.2.2 / k.toKD.B3) + (k.f3 u.1 u.2.1 u.2.2 / k.toKD.B3) * (k.f2 v.1 v.2.1 v.2.2 / k.toKD.B2)) +
      k.toKD.N k.toKD.F3 k.toKD.F3 * (k.f3 u.1 u.2.1 u.2.2 / k.toKD.B3) * (k.f3 v.1 v.2.1 v.2.2 / k.toKD.B3) := rfl
  rw [e1, hc.n22, hc.n23, hc.n33, e.H, hx.a_, hx.b_, hy.a_, hy.b_]
  generalize k.f2 u.1 u.2.1 u.2.2 = u2
  generalize k.f3 u.1 u.2.1 u.2.2 = u3
  generalize k.f2 v.1 v.2.1 v.2.2 = v2
  generalize k.f3 v.1 v.2.1 v.2.2 = v3
  have g2 : (k.toKD.B2 * k.toKD.B3) ^ 2 * ((u2 / k.toKD.B2) * (v2 / k.toKD.B2)) = u2 * v2 * k.toKD.B3 ^ 2 := by
    rw [div_eq_mul_inv, div_eq_mul_inv]; linear_combination (u2 * v2 * k.toKD.B3 ^ 2 * (k.toKD.B2 * k.toKD.B2⁻¹ + 1)) * h2
  have g3 : (k.toKD.B2 * k.toKD.B3) ^ 2 * ((u3 / k.toKD.B3) * (v3 / k.toKD.B3)) = u3 * v3 * k.toKD.B2 ^ 2 := by
    rw [div_eq_mul_inv, div_eq_mul_inv]; linear_combination (u3 * v3 * k.toKD.B2 ^ 2 * (k.toKD.B3 * k.toKD.B3⁻¹ + 1)) * h3
  have g23 : (k.toKD.B2 * k.toKD.B3) ^ 2 * ((u2 / k.toKD.B2) * (v3 / k.toKD.B3) + (u3 / k.toKD.B3) * (v2 / k.toKD.B2)) = (u2 * v3 + u3 * v2) * (k.toKD.B2 * k.toKD.B3) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    linear_combination ((u2 * v3 + u3 * v2) * (k.toKD.B2 * k.toKD.B3) * (k.toKD.B3 * k.toKD.B3⁻¹)) * h2 + ((u2 * v3 + u3 * v2) * (k.toKD.B2 * k.toKD.B3)) * h3
  linear_combination -(k.toKD.K ^ 4 * k.toKD.t0 ^ 2 * c.n22 * s * t) * g2 - (k.toKD.K ^ 4 * k.toKD.t0 ^ 2 * c.n23 * s * t) * g23 - (k.toKD.K ^ 4 * k.toKD.t0 ^ 2 * c.n33 * s * t) * g3

theorem Kt_ne (h : Fx k.toKD xi S) : k.toKD.K ^ 4 * k.toKD.t0 ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 4 h.K0.ne') (pow_ne_zero 2 h.t0.ne)

theorem hh_ne (h : Fx k.toKD xi S) (hc : PC k.toKD c) {x y : SPhi ℝ} {s t : ℝ} {u v : ℝ × ℝ × ℝ} (hx : PH k x s u) (hy : PH k y t v)
    (H : 0 < (hh numR c x y).H ∨ (hh numR c x y).H < 0) : k.HH u v ≠ 0 := by
  intro h1
  have h2 := hh_eq h hc hx hy (hh_E c x y)
  rw [h1, mul_zero] at h2
  have h3 := (mul_eq_zero.mp h2).resolve_left (Kt_ne h)
  rw [h3] at H
  exact H.elim (lt_irrefl 0) (lt_irrefl 0)

/-- the test `pat` -/
theorem pat_of (h : Fx k.toKD xi S) (hc : PC k.toKD c) {x y : SPhi ℝ} {s : ℝ} {u v : ℝ × ℝ × ℝ} (hx : PH k x s u) (hy : PH k y s v) (H : pat numR c x y) :
    k.HH u u ≠ k.HH v v ∨ k.HH u v ≠ 0 := by
  have H' : (0 < (hh numR c x x).H - (hh numR c y y).H ∨ (hh numR c x x).H - (hh numR c y y).H < 0) ∨ (0 < (hh numR c x y).H ∨ (hh numR c x y).H < 0) := H
  rcases H' with H1 | H1
  · left; intro h1
    have h2 := hh_eq h hc hx hx (hh_E c x x)
    have h3 := hh_eq h hc hy hy (hh_E c y y)
    have h4 : k.toKD.K ^ 4 * k.toKD.t0 ^ 2 * ((hh numR c x x).H - (hh numR c y y).H) = 0 := by rw [mul_sub, h2, h3, h1, sub_self]
    have h5 := (mul_eq_zero.mp h4).resolve_left (Kt_ne h)
    rw [h5] at H1
    exact H1.elim (lt_irrefl 0) (lt_irrefl 0)
  · right; exact hh_ne h hc hx hy H1

/-! ### `Abr` -/

theorem abr_W (h : Fx k.toKD xi S) (hq : IsKit k.toKD q) (hj : PK k.toKD xi f j) (ha : PM k.toKD f j a) {et W2 W3 dW w2 w3 w0 : ℝ}
    (e0 : et = j.A - j.xi) (e2 : W2 = et * q.B2 - q.T) (e3 : W3 = et * q.B3 - q.T) (e4 : dW = et * q.d) (e5 : w2 = 2 * W2 + a.n * dW) (e6 : w3 = 2 * W3 - a.m * dW)
    (e7 : w0 = a.m * W2 + a.n * W3) : w2 = k.toKD.w2 ∧ w3 = k.toKD.w3 ∧ w0 = -k.toKD.w0 := by
  have h2 : W2 = k.W2 := by rw [e2, e0, hj.A, hj.xi, hq.B2, hq.T, ← h.Y2]; unfold KD.Y2; ring
  have h3 : W3 = k.W3 := by rw [e3, e0, hj.A, hj.xi, hq.B3, hq.T, ← h.Y3]; unfold KD.Y3; ring
  have h4 : dW = k.W2 - k.W3 := by rw [e4, e0, hj.A, hj.xi, hq.d, h.LW]
  refine ⟨?_, ?_, ?_⟩
  · rw [e5, h2, h4, ha.n]; rfl
  · rw [e6, h3, h4, ha.m]; rfl
  · rw [e7, h2, h3, ha.m, ha.n]; unfold KD.w0; ring

theorem abr1_eq (h : Fx k.toKD xi S) (hq : IsKit k.toKD q) (hj : PK k.toKD xi f j) (ha : PM k.toKD f j a) (hr : PR k r) {t3 : ℝ} (ht : t3 = k.n * k.y3) {o : SAbr1 ℝ}
    (e : Eabr1 q j a r t3 o) : o.Ab = k.Abr 1 (-1) := by
  obtain ⟨h2, h3, h0⟩ := abr_W h hq hj ha e.et e.W2 e.W3 e.dW e.w2 e.w3 e.w0
  rw [e.Ab, h2, h3, h0, ha.M, hr.J, hr.R, hr.t2, ht]; unfold KT.Abr; ring
theorem abr2_eq (h : Fx k.toKD xi S) (hq : IsKit k.toKD q) (hj : PK k.toKD xi f j) (ha : PM k.toKD f j a) (hr : PR k r) {t3 : ℝ} (ht : t3 = k.n * k.y3) {o : SAbr2 ℝ}
    (e : Eabr2 q j a r t3 o) : o.Ab = k.Abr (-1) (-1) := by
  obtain ⟨h2, h3, h0⟩ := abr_W h hq hj ha e.et e.W2 e.W3 e.dW e.w2 e.w3 e.w0
  rw [e.Ab, h2, h3, h0, ha.M, hr.J, hr.R, hr.t2, ht]; unfold KT.Abr; ring

/-! ### the cubes of the roots -/

theorem pw_v (ha : PM k.toKD f j a) (hr : PR k r) {t3 : ℝ} (ht : t3 = k.n * k.y3) {o : SPw ℝ} (e : Epw a r t3 o) :
    o.cr = k.n ^ 3 * k.cr ∧ o.ci = k.n ^ 3 * k.ci ∧ o.c2 = k.n ^ 3 * k.y2 ^ 3 ∧ o.c3 = k.n ^ 3 * k.y3 ^ 3 := by
  have hp : o.p = k.p := by rw [e.p, hr.R]; ring
  have hq : o.q = k.q := by rw [e.q, hr.J]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e.cr, e.n3, e.pp, e.qq, hp, hq, ha.nn, ha.n]; unfold KT.cr; ring
  · rw [e.ci, e.n3, e.pp, e.qq, hp, hq, ha.nn, ha.n]; unfold KT.ci; ring
  · rw [e.c2, e.ny, ha.n, hr.y2]; ring
  · rw [e.c3, ht]; ring

theorem pw3_v (h : k.Mx) (ha : PM k.toKD f j a) (hr : PR k r) {o : SPw3 ℝ} (e : Epw3 a r o) :
    o.t3 = k.n * k.y3 ∧ o.cr = k.cr ∧ o.ci = k.ci ∧ o.c2 = k.y2 ^ 3 ∧ o.c3 = k.y3 ^ 3 := by
  have hn : k.n * k.n⁻¹ = 1 := mul_inv_cancel₀ k.hn.ne'
  have hp : o.p = k.p := by rw [e.p, hr.R]; ring
  have hq : o.q = k.q := by rw [e.q, hr.J]; ring
  have ht : r.t2 = k.n * k.y3 := by rw [hr.t2]; exact h
  have hy : o.y3 = k.y3 := by rw [e.y3, ht, ha.n]; linear_combination k.y3 * hn
  refine ⟨by rw [e.t3, ht], ?_, ?_, ?_, ?_⟩
  · rw [e.cr, e.pp, e.qq, hp, hq]; unfold KT.cr; ring
  · rw [e.ci, e.pp, e.qq, hp, hq]; unfold KT.ci; ring
  · rw [e.c2, hr.y2]; ring
  · rw [e.c3, hy]; ring

theorem pw4_v (h : k.OO) (ha : PM k.toKD f j a) (hr : PR k r) {o : SPw4 ℝ} (e : Epw4 a r o) :
    o.t3 = k.n * k.y3 ∧ o.cr = k.n ^ 3 * k.cr ∧ o.ci = k.n ^ 3 * k.ci ∧ o.c2 = k.n ^ 3 * k.y2 ^ 3 ∧ o.c3 = k.n ^ 3 * k.y3 ^ 3 := by
  have hp : o.p = k.p := by rw [e.p, hr.R]; ring
  have hq : o.q = k.q := by rw [e.q, hr.J]; ring
  have h0 : 0 < k.n * k.y3 := mul_pos k.hn k.hy3
  have ht : o.t3 = k.n * k.y3 := by
    have h1 : o.h = (k.n * k.y3) ^ 2 := by rw [e.h, hr.t2, hr.J]; exact s2_4 h
    rw [e.t3, h1, Real.sqrt_sq h0.le, sq, mul_assoc, mul_inv_cancel₀ h0.ne', mul_one]
  refine ⟨ht, ?_, ?_, ?_, ?_⟩
  · rw [e.cr, e.n3, e.pp, e.qq, hp, hq, ha.nn, ha.n]; unfold KT.cr; ring
  · rw [e.ci, e.n3, e.pp, e.qq, hp, hq, ha.nn, ha.n]; unfold KT.ci; ring
  · rw [e.c2, e.ny, ha.n, hr.y2]; ring
  · rw [e.c3, ht]; ring

/-! ### the ends of the classes EE and antiphase -/

theorem ny3 (k : KT) : 0 < k.n * k.y3 := mul_pos k.hn k.hy3

theorem endE_1 (h : Fx k.toKD xi S) (hq : IsKit k.toKD q) (hj : PK k.toKD xi f j) (ha : PM k.toKD f j a) (hr : PR k r) (hc : PC k.toKD c) (hE : k.EE 1 (-1)) (hz : Bool)
    (H : endE numR 1 hz q j a r g c) : 0 < k.Abr 1 (-1) ∧ (hz = true → k.HH (k.bEE 1 (-1)) (k.bEE 1 (-1)) ≠ 0) := by
  have ht := (g1_zero hE ha hr (g1_E a r)).1
  have H1 : 0 < (g1 numR a r).t3 ∧ (0 < (abr1 numR q j a r (g1 numR a r).t3).Ab ∧ cond hz (0 < (hh numR c (forc numR 1 q a (pw numR a r (g1 numR a r).t3)) (forc numR 1 q a (pw numR a r (g1 numR a r).t3))).H ∨
    (hh numR c (forc numR 1 q a (pw numR a r (g1 numR a r).t3)) (forc numR 1 q a (pw numR a r (g1 numR a r).t3))).H < 0) (0 < g.Dh)) := H
  obtain ⟨-, H2, H3⟩ := H1
  rw [ht] at H2 H3
  refine ⟨by rw [← abr1_eq h hq hj ha hr rfl (abr1_E q j a r _)]; exact H2, ?_⟩
  rintro rfl
  obtain ⟨v1, -, v3, v4⟩ := pw_v ha hr rfl (pw_E a r (k.n * k.y3))
  have hx : PH k (phi numR q a (pw numR a r (k.n * k.y3)).cr (pw numR a r (k.n * k.y3)).c2 (-(pw numR a r (k.n * k.y3)).c3)) (k.n ^ 3) (k.bEE 1 (-1)) :=
    ph_of hq ha (phi_E q a _ _ _) (by rw [v1]; rfl) (by rw [v3]; change _ = k.n ^ 3 * (1 * k.y2 ^ 3); ring) (by rw [v4]; change _ = k.n ^ 3 * (-1 * k.y3 ^ 3); ring)
  exact hh_ne h hc hx hx H3

theorem endE_2 (h : Fx k.toKD xi S) (hq : IsKit k.toKD q) (hj : PK k.toKD xi f j) (ha : PM k.toKD f j a) (hr : PR k r) (hc : PC k.toKD c) (hE : k.EE (-1) (-1) ∨ k.EE (-1) 1) (hz : Bool)
    (H : endE numR 2 hz q j a r g c) : k.EE (-1) (-1) ∧ 0 < k.Abr (-1) (-1) ∧ (hz = true → k.HH (k.bEE (-1) (-1)) (k.bEE (-1) (-1)) ≠ 0) := by
  have ht := (g2_zero hE ha hr (g2_E a r)).1
  have H1 : 0 < (g2 numR a r).t3 ∧ (0 < (abr2 numR q j a r (g2 numR a r).t3).Ab ∧ cond hz (0 < (hh numR c (forc numR 2 q a (pw numR a r (g2 numR a r).t3)) (forc numR 2 q a (pw numR a r (g2 numR a r).t3))).H ∨
    (hh numR c (forc numR 2 q a (pw numR a r (g2 numR a r).t3)) (forc numR 2 q a (pw numR a r (g2 numR a r).t3))).H < 0) (0 < g.Dh)) := H
  obtain ⟨H0, H2, H3⟩ := H1
  have ht : (g2 numR a r).t3 = k.n * k.y3 := by
    rcases ht with ht | ht
    · exact ht
    · rw [ht] at H0; linarith [ny3 k]
  have hE' : k.EE (-1) (-1) := by
    have h1 : 2 * k.p - k.m * k.y2 = k.n * k.y3 := by rw [← ht, (g2_E a r).t3, hr.R, hr.t2]
    unfold KT.EE; linarith
  rw [ht] at H2 H3
  refine ⟨hE', by rw [← abr2_eq h hq hj ha hr rfl (abr2_E q j a r _)]; exact H2, ?_⟩
  rintro rfl
  obtain ⟨v1, -, v3, v4⟩ := pw_v ha hr rfl (pw_E a r (k.n * k.y3))
  have hx : PH k (phi numR q a (pw numR a r (k.n * k.y3)).cr (-(pw numR a r (k.n * k.y3)).c2) (-(pw numR a r (k.n * k.y3)).c3)) (k.n ^ 3) (k.bEE (-1) (-1)) :=
    ph_of hq ha (phi_E q a _ _ _) (by rw [v1]; rfl) (by rw [v3]; change _ = k.n ^ 3 * (-1 * k.y2 ^ 3); ring) (by rw [v4]; change _ = k.n ^ 3 * (-1 * k.y3 ^ 3); ring)
  exact hh_ne h hc hx hx H3

theorem endE_7 (h : Fx k.toKD xi S) (hq : IsKit k.toKD q) (ha : PM k.toKD f j a) (hr : PR k r) (hc : PC k.toKD c) (hE : k.Anti 1 (-1)) (hz : Bool)
    (H : endE numR 7 hz q j a r g c) : hz = true → k.HH (k.bAnti 1 (-1)) (k.bAnti 1 (-1)) ≠ 0 := by
  have ht := (g7_zero hE ha hr (g7_E a r)).1
  have H1 : 0 < (g7 numR a r).t3 ∧ (0 < g.Dh ∧ cond hz (0 < (hh numR c (forc numR 7 q a (pw numR a r (g7 numR a r).t3)) (forc numR 7 q a (pw numR a r (g7 numR a r).t3))).H ∨
    (hh numR c (forc numR 7 q a (pw numR a r (g7 numR a r).t3)) (forc numR 7 q a (pw numR a r (g7 numR a r).t3))).H < 0) (0 < g.Dh)) := H
  obtain ⟨-, -, H3⟩ := H1
  rw [ht] at H3
  rintro rfl
  obtain ⟨-, v2, v3, v4⟩ := pw_v ha hr rfl (pw_E a r (k.n * k.y3))
  have hx : PH k (phi numR q a (pw numR a r (k.n * k.y3)).ci (-(pw numR a r (k.n * k.y3)).c2) (pw numR a r (k.n * k.y3)).c3) (k.n ^ 3) (k.bAnti 1 (-1)) :=
    ph_of hq ha (phi_E q a _ _ _) (by rw [v2]; rfl) (by rw [v3]; change _ = k.n ^ 3 * (-1 * k.y2 ^ 3); ring) (by rw [v4]; change _ = k.n ^ 3 * (-(-1) * k.y3 ^ 3); ring)
  exact hh_ne h hc hx hx H3

theorem endE_8 (h : Fx k.toKD xi S) (hq : IsKit k.toKD q) (ha : PM k.toKD f j a) (hr : PR k r) (hc : PC k.toKD c) (hE : k.Anti (-1) (-1) ∨ k.Anti (-1) 1) (hz : Bool)
    (H : endE numR 8 hz q j a r g c) : k.Anti (-1) (-1) ∧ (hz = true → k.HH (k.bAnti (-1) (-1)) (k.bAnti (-1) (-1)) ≠ 0) := by
  have ht := (g8_zero hE ha hr (g8_E a r)).1
  have H1 : 0 < (g8 numR a r).t3 ∧ (0 < g.Dh ∧ cond hz (0 < (hh numR c (forc numR 8 q a (pw numR a r (g8 numR a r).t3)) (forc numR 8 q a (pw numR a r (g8 numR a r).t3))).H ∨
    (hh numR c (forc numR 8 q a (pw numR a r (g8 numR a r).t3)) (forc numR 8 q a (pw numR a r (g8 numR a r).t3))).H < 0) (0 < g.Dh)) := H
  obtain ⟨H0, -, H3⟩ := H1
  have ht : (g8 numR a r).t3 = k.n * k.y3 := by
    rcases ht with ht | ht
    · exact ht
    · rw [ht] at H0; linarith [ny3 k]
  have hE' : k.Anti (-1) (-1) := by
    have h1 : -(2 * k.q) - k.m * k.y2 = k.n * k.y3 := by rw [← ht, (g8_E a r).t3, hr.J, hr.t2]
    unfold KT.Anti; linarith
  rw [ht] at H3
  refine ⟨hE', ?_⟩
  rintro rfl
  obtain ⟨-, v2, v3, v4⟩ := pw_v ha hr rfl (pw_E a r (k.n * k.y3))
  have hx : PH k (phi numR q a (pw numR a r (k.n * k.y3)).ci (pw numR a r (k.n * k.y3)).c2 (pw numR a r (k.n * k.y3)).c3) (k.n ^ 3) (k.bAnti (-1) (-1)) :=
    ph_of hq ha (phi_E q a _ _ _) (by rw [v2]; rfl) (by rw [v3]; change _ = k.n ^ 3 * (-(-1) * k.y2 ^ 3); ring) (by rw [v4]; change _ = k.n ^ 3 * (-(-1) * k.y3 ^ 3); ring)
  exact hh_ne h hc hx hx H3

/-! ### the class Mx -/

theorem mx_pat (h : Fx k.toKD xi S) (hq : IsKit k.toKD q) (ha : PM k.toKD f j a) (hr : PR k r) (hc : PC k.toKD c) {s2 s3 Pr b0 b2 b3 d2 d3 : ℝ} (hP : Pr = k.PreMx s2 s3)
    (h0 : b0 = -(r.J * k.cr) - Pr * k.ci) (h2 : b2 = -(s2 * (r.J * k.y2 ^ 3))) (h3 : b3 = -(s3 * (r.J * k.y3 ^ 3))) (e2 : d2 = Pr * k.y2 ^ 3) (e3 : d3 = -(Pr * k.y3 ^ 3))
    (H : pat numR c (phi numR q a b0 b2 b3) (ph0 (phj numR q a d2 d3))) :
    k.HH (k.BMx s2 s3) (k.BMx s2 s3) ≠ k.HH (k.CMx s2 s3) (k.CMx s2 s3) ∨ k.HH (k.BMx s2 s3) (k.CMx s2 s3) ≠ 0 := by
  have hx : PH k (phi numR q a b0 b2 b3) 1 (k.BMx s2 s3) :=
    ph_of hq ha (phi_E q a _ _ _) (by rw [h0, hP, hr.J]; change _ = 1 * (2 * k.q * k.cr - k.PreMx s2 s3 * k.ci); ring)
      (by rw [h2, hr.J]; change _ = 1 * (2 * k.q * s2 * k.y2 ^ 3); ring) (by rw [h3, hr.J]; change _ = 1 * (2 * k.q * s3 * k.y3 ^ 3); ring)
  have hy : PH k (ph0 (phj numR q a d2 d3)) 1 (k.CMx s2 s3) :=
    pj_of hq ha (phj_E q a _ _) rfl (by rw [e2, hP]; change _ = 1 * (k.PreMx s2 s3 * k.y2 ^ 3); ring) (by rw [e3, hP]; change _ = 1 * -(k.PreMx s2 s3 * k.y3 ^ 3); ring)
  exact pat_of h hc hx hy H

theorem endM_3 (h : Fx k.toKD xi S) (hq : IsKit k.toKD q) (ha : PM k.toKD f j a) (hr : PR k r) (hc : PC k.toKD c) (hE : k.Mx) (H : endM numR q a r c) :
    ∀ s2 s3 : ℝ, (s2 = 1 ∨ s2 = -1) → (s3 = 1 ∨ s3 = -1) →
      k.HH (k.BMx s2 s3) (k.BMx s2 s3) ≠ k.HH (k.CMx s2 s3) (k.CMx s2 s3) ∨ k.HH (k.BMx s2 s3) (k.CMx s2 s3) ≠ 0 := by
  obtain ⟨w, hw⟩ : ∃ w, w = pw3 numR a r := ⟨_, rfl⟩
  obtain ⟨v0, v1, v2, v3, v4⟩ := pw3_v hE ha hr (pw3_E a r)
  rw [← hw] at v0 v1 v2 v3 v4
  have H1 : endM numR q a r c = (pat numR c (phi numR q a (for3pp numR r w).b0 (for3pp numR r w).b2 (for3pp numR r w).b3) (ph0 (phj numR q a (for3pp numR r w).d2 (for3pp numR r w).d3)) ∧
    (pat numR c (phi numR q a (for3pm numR r w).b0 (for3pm numR r w).b2 (for3pm numR r w).b3) (ph0 (phj numR q a (for3pm numR r w).d2 (for3pm numR r w).d3)) ∧
    (pat numR c (phi numR q a (for3mp numR r w).b0 (for3mp numR r w).b2 (for3mp numR r w).b3) (ph0 (phj numR q a (for3mp numR r w).d2 (for3mp numR r w).d3)) ∧
    pat numR c (phi numR q a (for3mm numR r w).b0 (for3mm numR r w).b2 (for3mm numR r w).b3) (ph0 (phj numR q a (for3mm numR r w).d2 (for3mm numR r w).d3))))) := by rw [hw]; rfl
  rw [H1] at H
  obtain ⟨H2, H3, H4, H5⟩ := H
  intro s2 s3 h2 h3
  rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl
  · have e := for3pp_E r w
    exact mx_pat (Pr := (for3pp numR r w).Pr) h hq ha hr hc (by rw [e.Pr, hr.R, hr.t2, v0]; unfold KT.PreMx; ring) (by rw [e.b0, v1, v2]) (by rw [e.b2, v3]; ring) (by rw [e.b3, v4]; ring) (by rw [e.d2, v3]) (by rw [e.d3, v4]) H2
  · have e := for3pm_E r w
    exact mx_pat (Pr := (for3pm numR r w).Pr) h hq ha hr hc (by rw [e.Pr, hr.R, hr.t2, v0]; unfold KT.PreMx; ring) (by rw [e.b0, v1, v2]) (by rw [e.b2, v3]; ring) (by rw [e.b3, v4]; ring) (by rw [e.d2, v3]) (by rw [e.d3, v4]) H3
  · have e := for3mp_E r w
    exact mx_pat (Pr := (for3mp numR r w).Pr) h hq ha hr hc (by rw [e.Pr, hr.R, hr.t2, v0]; unfold KT.PreMx; ring) (by rw [e.b0, v1, v2]) (by rw [e.b2, v3]; ring) (by rw [e.b3, v4]; ring) (by rw [e.d2, v3]) (by rw [e.d3, v4]) H4
  · have e := for3mm_E r w
    exact mx_pat (Pr := (for3mm numR r w).Pr) h hq ha hr hc (by rw [e.Pr, hr.R, hr.t2, v0]; unfold KT.PreMx; ring) (by rw [e.b0, v1, v2]) (by rw [e.b2, v3]; ring) (by rw [e.b3, v4]; ring) (by rw [e.d2, v3]) (by rw [e.d3, v4]) H5

/-! ### the class OO -/

theorem oo_pat (h : Fx k.toKD xi S) (hq : IsKit k.toKD q) (ha : PM k.toKD f j a) (hr : PR k r) (hc : PC k.toKD c) {s2 s3 Sa b0 b2 b3 d0 d2 d3 : ℝ} (hP : Sa = k.SaOO s2 s3)
    (h0 : b0 = -(r.J * (k.n ^ 3 * k.ci))) (h2 : b2 = Sa * s2 * (k.n ^ 3 * k.y2 ^ 3)) (h3 : b3 = -(Sa * s3 * (k.n ^ 3 * k.y3 ^ 3)))
    (e0 : d0 = Sa * (k.n ^ 3 * k.ci)) (e2 : d2 = s2 * (r.J * (k.n ^ 3 * k.y2 ^ 3))) (e3 : d3 = s3 * (r.J * (k.n ^ 3 * k.y3 ^ 3)))
    (H : pat numR c (phi numR q a b0 b2 b3) (phi numR q a d0 d2 d3)) :
    k.HH (k.BOO s2 s3) (k.BOO s2 s3) ≠ k.HH (k.COO s2 s3) (k.COO s2 s3) ∨ k.HH (k.BOO s2 s3) (k.COO s2 s3) ≠ 0 := by
  have hx : PH k (phi numR q a b0 b2 b3) (k.n ^ 3) (k.BOO s2 s3) :=
    ph_of hq ha (phi_E q a _ _ _) (by rw [h0, hr.J]; change _ = k.n ^ 3 * (2 * k.q * k.ci); ring)
      (by rw [h2, hP]; change _ = k.n ^ 3 * (k.SaOO s2 s3 * s2 * k.y2 ^ 3); ring) (by rw [h3, hP]; change _ = k.n ^ 3 * -(k.SaOO s2 s3 * s3 * k.y3 ^ 3); ring)
  have hy : PH k (phi numR q a d0 d2 d3) (k.n ^ 3) (k.COO s2 s3) :=
    ph_of hq ha (phi_E q a _ _ _) (by rw [e0, hP]; change _ = k.n ^ 3 * (k.SaOO s2 s3 * k.ci); ring)
      (by rw [e2, hr.J]; change _ = k.n ^ 3 * -(2 * k.q * s2 * k.y2 ^ 3); ring) (by rw [e3, hr.J]; change _ = k.n ^ 3 * -(2 * k.q * s3 * k.y3 ^ 3); ring)
  exact pat_of h hc hx hy H

/-- both signs changed: `BOO` is the same, `COO` changes its sign -/
theorem oo_neg (k : KT) (s2 s3 : ℝ) : k.HH (k.BOO (-s2) (-s3)) (k.BOO (-s2) (-s3)) = k.HH (k.BOO s2 s3) (k.BOO s2 s3) ∧ k.HH (k.COO (-s2) (-s3)) (k.COO (-s2) (-s3)) = k.HH (k.COO s2 s3) (k.COO s2 s3) ∧
    k.HH (k.BOO (-s2) (-s3)) (k.COO (-s2) (-s3)) = -k.HH (k.BOO s2 s3) (k.COO s2 s3) := by
  have hS : k.SaOO (-s2) (-s3) = -k.SaOO s2 s3 := by unfold KT.SaOO; ring
  have hB : k.BOO (-s2) (-s3) = k.BOO s2 s3 := by
    unfold KT.BOO; rw [hS]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · change -k.SaOO s2 s3 * -s2 * k.y2 ^ 3 = k.SaOO s2 s3 * s2 * k.y2 ^ 3; ring
    · change -(-k.SaOO s2 s3 * -s3 * k.y3 ^ 3) = -(k.SaOO s2 s3 * s3 * k.y3 ^ 3); ring
  have hC : k.COO (-s2) (-s3) = (-(k.COO s2 s3).1, -(k.COO s2 s3).2.1, -(k.COO s2 s3).2.2) := by
    unfold KT.COO; rw [hS]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change -k.SaOO s2 s3 * k.ci = -(k.SaOO s2 s3 * k.ci); ring
    · change -(2 * k.q * -s2 * k.y2 ^ 3) = - -(2 * k.q * s2 * k.y2 ^ 3); ring
    · change -(2 * k.q * -s3 * k.y3 ^ 3) = - -(2 * k.q * s3 * k.y3 ^ 3); ring
  rw [hB, hC]
  refine ⟨rfl, ?_, ?_⟩
  · unfold KT.HH KT.f2 KT.f3 KD.H; try dsimp only
    ring
  · unfold KT.HH KT.f2 KT.f3 KD.H; try dsimp only
    ring

theorem endO_4 (h : Fx k.toKD xi S) (hq : IsKit k.toKD q) (ha : PM k.toKD f j a) (hr : PR k r) (hc : PC k.toKD c) (hE : k.OO) (H : endO numR q a r c) :
    ∀ s2 s3 : ℝ, (s2 = 1 ∨ s2 = -1) → (s3 = 1 ∨ s3 = -1) →
      k.HH (k.BOO s2 s3) (k.BOO s2 s3) ≠ k.HH (k.COO s2 s3) (k.COO s2 s3) ∨ k.HH (k.BOO s2 s3) (k.COO s2 s3) ≠ 0 := by
  obtain ⟨w, hw⟩ : ∃ w, w = pw4 numR a r := ⟨_, rfl⟩
  obtain ⟨v0, -, v2, v3, v4⟩ := pw4_v hE ha hr (pw4_E a r)
  rw [← hw] at v0 v2 v3 v4
  have H1 : endO numR q a r c = (pat numR c (phi numR q a (for4pp numR r w).b0 (for4pp numR r w).b2 (for4pp numR r w).b3) (phi numR q a (for4pp numR r w).d0 (for4pp numR r w).d2 (for4pp numR r w).d3) ∧
    pat numR c (phi numR q a (for4pm numR r w).b0 (for4pm numR r w).b2 (for4pm numR r w).b3) (phi numR q a (for4pm numR r w).d0 (for4pm numR r w).d2 (for4pm numR r w).d3)) := by rw [hw]; rfl
  rw [H1] at H
  obtain ⟨H2, H3⟩ := H
  have p1 : k.HH (k.BOO 1 1) (k.BOO 1 1) ≠ k.HH (k.COO 1 1) (k.COO 1 1) ∨ k.HH (k.BOO 1 1) (k.COO 1 1) ≠ 0 := by
    have e := for4pp_E r w
    exact oo_pat (Sa := (for4pp numR r w).Sa) h hq ha hr hc (by rw [e.Sa, hr.t2, v0]; unfold KT.SaOO; ring) (by rw [e.b0, v2]) (by rw [e.b2, v3]; ring) (by rw [e.b3, v4]; ring) (by rw [e.d0, v2]) (by rw [e.d2, v3]; ring)
      (by rw [e.d3, v4]; ring) H2
  have p2 : k.HH (k.BOO 1 (-1)) (k.BOO 1 (-1)) ≠ k.HH (k.COO 1 (-1)) (k.COO 1 (-1)) ∨ k.HH (k.BOO 1 (-1)) (k.COO 1 (-1)) ≠ 0 := by
    have e := for4pm_E r w
    exact oo_pat (Sa := (for4pm numR r w).Sa) h hq ha hr hc (by rw [e.Sa, hr.t2, v0]; unfold KT.SaOO; ring) (by rw [e.b0, v2]) (by rw [e.b2, v3]; ring) (by rw [e.b3, v4]; ring) (by rw [e.d0, v2]) (by rw [e.d2, v3]; ring)
      (by rw [e.d3, v4]; ring) H3
  intro s2 s3 h2 h3
  rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl
  · exact p1
  · exact p2
  · obtain ⟨u1, u2, u3⟩ := oo_neg k 1 (-1)
    rw [neg_neg] at u1 u2 u3
    rw [u1, u2, u3]
    exact p2.imp id neg_ne_zero.mpr
  · obtain ⟨u1, u2, u3⟩ := oo_neg k 1 1
    rw [u1, u2, u3]
    exact p1.imp id neg_ne_zero.mpr

end KSL

#print axioms KSL.endE_1
#print axioms KSL.endE_2
#print axioms KSL.endE_7
#print axioms KSL.endE_8
#print axioms KSL.endM_3
#print axioms KSL.endO_4

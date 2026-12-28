import PE
import RA

set_option autoImplicit false

/-!
# RB.lean: the first stages of the program at a kite

`pf`, `pfn`: `prF` (`pi > 0`) and `prFn` (`pi < 0`) give `F = 0`, `g3 = 1/g^3`; `pk`, `pkn`: `prK`, `prKn` give `xi, x2, x3, x2 - x3`; `pm`: `prM` gives the masses, `z2`, `z3`; `pr`: `prR` gives `y2`, `R = 2 p`, `J = -2 q`.
-/

namespace KSL

open KS

theorem br_of_tyr {k : KD} (h : Tyr k) : Br k := by
  refine ⟨h.hx, h.a2, h.u, h.v, h.b2, ?_⟩
  by_contra h1
  have h2 := h.hK
  unfold KD.K at h2
  nlinarith only [not_lt.mp h1, h2]

/-! ### `prF` -/

structure PF (k : KD) (S : ℝ) (f : SPrF ℝ) : Prop where
  iq : f.iq = 2 * |k.pi|
  K : f.K = k.K
  t0 : f.t0 = k.t0
  iB2 : f.iB2 = k.B2⁻¹
  nu : f.nu * k.B2 = S
  x : f.x * k.B2 = k.B2 - k.B3
  gx : k.g * (S * f.x) = 1
  ga2 : f.ga2 = (S * f.x) ^ 2
  g3' : f.g3 = S * f.x * f.ga2
  g3 : k.g ^ 3 * f.g3 = 1
  om : f.om = 1 - f.g3
  omg : f.om * k.g ^ 3 = k.g ^ 3 - 1
  om0 : 0 < f.om
  t0om : k.t0 * f.om = k.u * k.v * (k.E * f.g3)
  F : f.F = 0

theorem iq_eq {k : KD} {q : SKit ℝ} {iq K : ℝ} (hq : IsKit k q) (e : iq = (Real.sqrt q.ka)⁻¹) (eK : K = iq * iq) : iq = 2 * |k.pi| ∧ K = k.K := by
  have h0 : k.K = (2 * |k.pi|) ^ 2 := by unfold KD.K; rw [mul_pow, sq_abs]; ring
  have h2 : 0 < 2 * |k.pi| := by have := abs_pos.mpr k.pi_ne; linarith
  have h1 : 1 / k.K = ((2 * |k.pi|)⁻¹) ^ 2 := by rw [h0, one_div, inv_pow]
  have h3 : iq = 2 * |k.pi| := by rw [e, hq.ka, h1, Real.sqrt_sq (inv_pos.mpr h2).le, inv_inv]
  exact ⟨h3, by rw [eK, h3, h0]; ring⟩

theorem pf_of {k : KD} {xi : ℝ} {q : SKit ℝ} {f : SPrF ℝ} (h : Fx k xi (Real.sqrt k.S22)) (hq : IsKit k q) (iq : f.iq = 2 * |k.pi|) (K : f.K = k.K) (t0 : f.t0 = k.t0)
    (e1 : f.iB2 = q.B2⁻¹) (e2 : f.nu = q.S2 * f.iB2) (e3 : f.x = f.iB2 * q.d) (e4 : f.ga2 = q.Sq * (f.x * f.x)) (e5 : f.g3 = q.S2 * f.x * f.ga2) (e6 : f.om = 1 - f.g3)
    (e7 : f.F = f.t0 * f.om - q.u * q.v * (q.E * f.g3)) : PF k (Real.sqrt k.S22) f := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = Real.sqrt k.S22 := ⟨_, rfl⟩
  have hqS := hq.S2
  rw [← hS] at h hqS ⊢
  have iB : k.B2⁻¹ * k.B2 = 1 := inv_mul_cancel₀ h.B2.ne'
  have hg : 0 < k.g := by linarith [h.g1]
  have hg3 : 0 < k.g ^ 3 := pow_pos hg 3
  have iB2 : f.iB2 = k.B2⁻¹ := by rw [e1, hq.B2]
  have nu : f.nu * k.B2 = S := by rw [e2, hqS, iB2, mul_assoc, iB, mul_one]
  have x : f.x * k.B2 = k.B2 - k.B3 := by rw [e3, iB2, hq.d]; linear_combination (k.B2 - k.B3) * iB
  have gx : k.g * (S * f.x) = 1 := by
    apply mul_right_cancel₀ h.B2.ne'
    linear_combination h.gd + (k.g * S) * x
  have ga2 : f.ga2 = (S * f.x) ^ 2 := by rw [e4, hq.Sq, ← h.S2]; ring
  have g3' : f.g3 = S * f.x * f.ga2 := by rw [e5, hqS]
  have g3 : k.g ^ 3 * f.g3 = 1 := by
    have h1 : k.g ^ 3 * f.g3 = (k.g * (S * f.x)) ^ 3 := by rw [g3', ga2]; ring
    rw [h1, gx, one_pow]
  have om : f.om = 1 - f.g3 := e6
  have omg : f.om * k.g ^ 3 = k.g ^ 3 - 1 := by rw [om]; linear_combination -g3
  have om0 : 0 < f.om := by
    apply pos_l hg3
    have h1 : 1 < k.g ^ 3 := one_lt_pow₀ h.g1 (by norm_num)
    rw [mul_comm, omg]; linarith
  have h03 : k.t0 * (k.g ^ 3 - 1) = k.u * k.v * k.E := k.t03
  have h4 : k.t0 * f.om = k.u * k.v * (k.E * f.g3) := by
    apply mul_left_cancel₀ hg3.ne'
    linear_combination k.t0 * omg - (k.u * k.v * k.E) * g3 + h03
  exact ⟨iq, K, t0, iB2, nu, x, gx, ga2, g3', g3, om, omg, om0, h4, by rw [e7, t0, hq.u, hq.v, hq.E, h4, sub_self]⟩

theorem pf {k : KD} {xi : ℝ} {q : SKit ℝ} {f : SPrF ℝ} (hp : 0 < k.pi) (h : Fx k xi (Real.sqrt k.S22)) (hq : IsKit k q) (e : EprF q f) : PF k (Real.sqrt k.S22) f := by
  obtain ⟨h1, h2⟩ := iq_eq hq e.iq e.K
  exact pf_of h hq h1 h2 (by rw [e.t0, h2, h1, abs_of_pos hp]; unfold KD.K KD.t0; ring) e.iB2 e.nu e.x e.ga2 e.g3 e.om e.F

theorem pfn {k : KD} {xi : ℝ} {q : SKit ℝ} {f : SPrF ℝ} (hp : k.pi < 0) (h : Fx k xi (Real.sqrt k.S22)) (hq : IsKit k q) (e : EprFn q f) : PF k (Real.sqrt k.S22) f := by
  obtain ⟨h1, h2⟩ := iq_eq hq e.iq e.K
  exact pf_of h hq h1 h2 (by rw [e.t0, h2, h1, abs_of_neg hp]; unfold KD.K KD.t0; ring) e.iB2 e.nu e.x e.ga2 e.g3 e.om e.F

/-! ### `prK`, `prKn` -/

structure PK (k : KD) (xi : ℝ) (f : SPrF ℝ) (j : SPrK ℝ) : Prop where
  A : j.A = k.T * k.K
  xi : j.xi = xi
  X2 : j.X2 = k.X2
  X3 : j.X3 = k.X3
  x2 : j.x2 = k.x2
  x3 : j.x3 = k.x3
  L : j.L = k.x2 - k.x3
  gd : j.gd * (k.B2 - k.B3) = f.g3
  vB : j.vB = k.v * k.B3
  kz : j.kz = j.x3 * f.om - j.vB * (j.gd * j.L)

theorem xi_eq {k : KD} {xi S A n2 w rt : ℝ} (h : Fx k xi S) (hA : A = k.T * k.K) (hn : n2 = k.S22 * (k.B2⁻¹ * k.B2⁻¹)) (hw : w = A * A + 4 * (k.K * n2))
    (hr : rt = w * (Real.sqrt w)⁻¹) : 1 / 2 * (A + rt) = xi ∧ 2 * (k.K * n2 * (rt - A)⁻¹) = xi := by
  have h1 : k.B2 * k.B2⁻¹ = 1 := mul_inv_cancel₀ h.B2.ne'
  have hKn : k.K * n2 = xi * (xi - k.T * k.K) := by
    rw [hn]
    linear_combination (k.B2⁻¹ * k.B2⁻¹) * h.KS + (xi * (xi - k.T * k.K)) * (k.B2 * k.B2⁻¹ + 1) * h1
  have hw' : w = (2 * xi - k.T * k.K) ^ 2 := by rw [hw, hKn, hA]; ring
  have hs : 0 < 2 * xi - k.T * k.K := by linarith [h.xi0, h.et0]
  have hrt : rt = 2 * xi - k.T * k.K := by rw [hr, hw', Real.sqrt_sq hs.le, sq, mul_assoc, mul_inv_cancel₀ hs.ne', mul_one]
  have hs' : rt - A ≠ 0 := by rw [hrt, hA]; have := h.et0; intro h0; linarith
  constructor
  · rw [hrt, hA]; ring
  · rw [hKn, ← mul_assoc, ← div_eq_mul_inv, div_eq_iff hs', hrt, hA]; ring

theorem pk_of {k : KD} {xi : ℝ} {q : SKit ℝ} {f : SPrF ℝ} {j : SPrK ℝ} (h : Fx k xi (Real.sqrt k.S22)) (hq : IsKit k q) (hf : PF k (Real.sqrt k.S22) f)
    (A : j.A = k.T * k.K) (x : j.xi = xi) (X2 : j.X2 = j.xi * q.B2) (X3 : j.X3 = j.xi * q.B3) (x2 : j.x2 = j.X2 - q.T) (x3 : j.x3 = j.X3 - q.T)
    (L : j.L = j.xi * q.d) (gd : j.gd = f.ga2 * f.nu) (vB : j.vB = q.v * q.B3) (kz : j.kz = j.x3 * f.om - j.vB * (j.gd * j.L)) : PK k xi f j := by
  have hX2 : j.X2 = k.X2 := by rw [X2, x, hq.B2, h.X2]
  have hX3 : j.X3 = k.X3 := by rw [X3, x, hq.B3, h.X3]
  refine ⟨A, x, hX2, hX3, ?_, ?_, ?_, ?_, ?_, kz⟩
  · rw [x2, hX2, hq.T]; unfold KD.X2; ring
  · rw [x3, hX3, hq.T]; unfold KD.X3; ring
  · rw [L, x, hq.d, h.L]
  · rw [gd, hf.g3']; linear_combination -(f.ga2 * f.nu) * hf.x + (f.ga2 * f.x) * hf.nu
  · rw [vB, hq.v, hq.B3]

theorem pk {k : KD} {xi : ℝ} {q : SKit ℝ} {f : SPrF ℝ} {j : SPrK ℝ} (h : Fx k xi (Real.sqrt k.S22)) (hq : IsKit k q) (hf : PF k (Real.sqrt k.S22) f) (e : EprK q f j) :
    PK k xi f j := by
  have hA : j.A = k.T * k.K := by rw [e.A, hq.T, hf.K]
  have hn : j.n2 = k.S22 * (k.B2⁻¹ * k.B2⁻¹) := by rw [e.n2, hq.Sq, hf.iB2]
  have hx := (xi_eq h hA hn (by rw [e.w, hf.K]) e.rt).1
  exact pk_of h hq hf hA (by rw [e.xi]; exact hx) e.X2 e.X3 e.x2 e.x3 e.L e.gd e.vB e.kz

theorem pkn {k : KD} {xi : ℝ} {q : SKit ℝ} {f : SPrF ℝ} {j : SPrK ℝ} (h : Fx k xi (Real.sqrt k.S22)) (hq : IsKit k q) (hf : PF k (Real.sqrt k.S22) f) (e : EprKn q f j) :
    PK k xi f j := by
  have hA : j.A = k.T * k.K := by rw [e.A, hq.T, hf.K]
  have hn : j.n2 = k.S22 * (k.B2⁻¹ * k.B2⁻¹) := by rw [e.n2, hq.Sq, hf.iB2]
  have hx := (xi_eq h hA hn (by rw [e.w, hf.K]) e.rt).2
  exact pk_of h hq hf hA (by rw [e.xi, hf.K]; exact hx) e.X2 e.X3 e.x2 e.x3 e.L e.gd e.vB e.kz

/-! ### `prM` -/

structure PM (k : KD) (f : SPrF ℝ) (j : SPrK ℝ) (a : SPrM ℝ) : Prop where
  io : a.io = f.om⁻¹
  m : a.m = k.m
  n : a.n = k.n
  M : a.M = k.M
  z2 : a.z2 = k.z2
  z3 : a.z3 = k.z3
  nn : a.nn = k.n ^ 2
  kz : j.kz = f.om * k.z3 / 2

theorem pm {k : KD} {xi S : ℝ} {q : SKit ℝ} {f : SPrF ℝ} {j : SPrK ℝ} {a : SPrM ℝ} (h : Fx k xi S) (hq : IsKit k q) (hf : PF k S f) (hj : PK k xi f j) (e : EprM q f j a) :
    PM k f j a := by
  have hg : 0 < k.g := by linarith [h.g1]
  have hdg : (k.B2 - k.B3) * k.g ^ 3 ≠ 0 := mul_ne_zero h.d.ne' (pow_pos hg 3).ne'
  have io : f.om * f.om⁻¹ = 1 := mul_inv_cancel₀ hf.om0.ne'
  have hm : k.m * f.om = 2 * (k.v * k.B3) * j.gd := by
    apply mul_right_cancel₀ hdg
    linear_combination (k.m * (k.B2 - k.B3)) * hf.omg + h.md - (2 * (k.v * k.B3) * k.g ^ 3) * hj.gd - (2 * (k.v * k.B3)) * hf.g3
  have hn : k.n * f.om = -(2 * (k.u * k.B2) * j.gd) := by
    apply mul_right_cancel₀ hdg
    linear_combination (k.n * (k.B2 - k.B3)) * hf.omg + h.nd + (2 * (k.u * k.B2) * k.g ^ 3) * hj.gd + (2 * (k.u * k.B2)) * hf.g3
  have em : a.m = k.m := by
    rw [e.m, e.go, e.io, hj.vB]
    linear_combination -f.om⁻¹ * hm + k.m * io
  have en : a.n = k.n := by
    rw [e.n, e.go, e.io, hq.u, hq.B2]
    linear_combination -f.om⁻¹ * hn + k.n * io
  have ez3 : a.z3 = k.z3 := by rw [e.z3, em, hj.x3, hj.L]; rfl
  refine ⟨e.io, em, en, ?_, ?_, ez3, ?_, ?_⟩
  · rw [e.M, em, en]; rfl
  · rw [e.z2, en, hj.x2, hj.L]; rfl
  · rw [e.nn, en]; ring
  · rw [hj.kz, hj.x3, hj.L, hj.vB]; unfold KD.z3
    linear_combination ((k.x2 - k.x3) / 2) * hm

/-! ### `prR` -/

theorem roots_pq (k : KT) : ∃ ρ α : ℝ, 0 < ρ ∧ 0 < α ∧ ρ ^ 2 = k.toKD.z0 ^ 2 + k.toKD.M ^ 2 ∧ α ^ 2 = (ρ - k.toKD.z0) / 2 ∧ α = -(k.q * ρ) ∧ 2 * k.p * (α * ρ) = k.toKD.M := by
  have hM : 0 < k.toKD.M := by unfold KD.M; linarith [k.hm, k.hn]
  have h1 := k.hpr
  have h2 := k.hpi
  have hp := k.hp
  have hq := k.hq
  have hs : 0 < k.toKD.z0 ^ 2 + k.toKD.M ^ 2 := by positivity
  obtain ⟨ρ, h0, hr⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ^ 2 = k.toKD.z0 ^ 2 + k.toKD.M ^ 2 := ⟨Real.sqrt _, Real.sqrt_pos.mpr hs, Real.sq_sqrt hs.le⟩
  have e1 : (k.p ^ 2 - k.q ^ 2) * ρ ^ 2 = k.toKD.z0 := by rw [hr]; linear_combination k.toKD.z0 * h1 + k.toKD.M * h2
  have e2 : 2 * k.p * k.q * ρ ^ 2 = -k.toKD.M := by rw [hr]; linear_combination k.toKD.z0 * h2 - k.toKD.M * h1
  have e3 : ((k.p ^ 2 + k.q ^ 2) * ρ) ^ 2 = 1 ^ 2 := by
    apply mul_left_cancel₀ (pow_pos h0 2).ne'
    linear_combination ((k.p ^ 2 - k.q ^ 2) * ρ ^ 2 + k.toKD.z0) * e1 + (2 * k.p * k.q * ρ ^ 2 - k.toKD.M) * e2 - hr
  have e4 : (k.p ^ 2 + k.q ^ 2) * ρ = 1 := (pow_left_inj₀ (by positivity) zero_le_one two_ne_zero).mp e3
  refine ⟨ρ, -(k.q * ρ), h0, by linarith [mul_neg_of_neg_of_pos hq h0], hr, ?_, rfl, ?_⟩
  · linear_combination (ρ / 2) * e4 - e1 / 2
  · linear_combination -e2

/-- `x^(-1/2)` from its square -/
theorem isq {x y : ℝ} (hy : 0 < y) (h : y ^ 2 * x = 1) : (Real.sqrt x)⁻¹ = y := by
  have h1 : x = (y⁻¹) ^ 2 := by
    rw [inv_pow]; exact eq_inv_of_mul_eq_one_right h
  rw [h1, Real.sqrt_sq (inv_pos.mpr hy).le, inv_inv]

structure PR (k : KT) (r : SPrR ℝ) : Prop where
  y2 : r.y2 = k.y2
  t2 : r.t2 = k.m * k.y2
  R : r.R = 2 * k.p
  J : r.J = -(2 * k.q)

/-- the numbers of `prR`, the masses times a factor `w` (used with `w = 1` and `w = 1 / n`), `s ^ 2 * w = 1` -/
theorem rj {k : KT} {w s c0 M h ir rho hq : ℝ} (hw : 0 < w) (hs : 0 < s) (hsw : s ^ 2 * w = 1) (hc : c0 = -(w * k.toKD.z0)) (hM : M = w * k.toKD.M) (hh : h = c0 * c0 + M * M)
    (hir : ir = (Real.sqrt h)⁻¹) (hrho : rho = h * ir) (hhq : hq = 1 / 2 * (rho + c0)) :
    M * (Real.sqrt hq)⁻¹ * ir = s * (2 * k.p) ∧ 2 * (hq * (Real.sqrt hq)⁻¹ * ir) = s * -(2 * k.q) ∧ 4 * (hq * (ir * ir)) = s ^ 2 * (2 * k.q) ^ 2 := by
  obtain ⟨ρ, α, r0, a0, hr, ha, haq, hp⟩ := roots_pq k
  have rr : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ r0.ne'
  have aa : α * α⁻¹ = 1 := mul_inv_cancel₀ a0.ne'
  have e1 : h = (w * ρ) ^ 2 := by rw [hh, hc, hM]; linear_combination -(w ^ 2) * hr
  have ww : w * s ^ 2 = 1 := by linarith
  have e2 : ir = s ^ 2 * ρ⁻¹ := by
    rw [hir]; apply isq (by positivity)
    rw [e1]; linear_combination (w * s ^ 2 * (ρ * ρ⁻¹) + 1) * (w * s ^ 2 * rr + ww)
  have e3 : rho = w * ρ := by rw [hrho, e1, e2]; linear_combination (w * ρ) * (w * s ^ 2 * rr + ww)
  have e4 : hq = w * α ^ 2 := by rw [hhq, e3, hc, ha]; ring
  have e5 : (Real.sqrt hq)⁻¹ = s * α⁻¹ := by
    apply isq (by positivity)
    rw [e4]; linear_combination (α * α⁻¹ + 1) * (w * s ^ 2 * aa) + ww
  have h1 : 2 * k.p = k.toKD.M * (α⁻¹ * ρ⁻¹) := by
    linear_combination (α⁻¹ * ρ⁻¹) * hp - (2 * k.p) * (α * α⁻¹ * rr + aa)
  have h2 : -(2 * k.q) = 2 * (α * ρ⁻¹) := by
    linear_combination -(2 * ρ⁻¹) * haq + (2 * k.q) * rr
  refine ⟨?_, ?_, ?_⟩
  · rw [e5, e2, hM, h1]; linear_combination (k.toKD.M * s * α⁻¹ * ρ⁻¹) * ww
  · rw [e5, e2, e4, h2]; linear_combination (2 * s * α * ρ⁻¹) * (w * s ^ 2 * aa + ww)
  · have h3 : (2 * k.q) ^ 2 = (2 * (α * ρ⁻¹)) ^ 2 := by rw [← h2]; ring
    rw [e2, e4, h3]; linear_combination (4 * α ^ 2 * ρ⁻¹ ^ 2 * s ^ 2) * ww

theorem pr {k : KT} {xi : ℝ} {f : SPrF ℝ} {j : SPrK ℝ} {a : SPrM ℝ} {r : SPrR ℝ} (hj : PK k.toKD xi f j) (ha : PM k.toKD f j a) (e : EprR j a r) : PR k r := by
  have hc : r.c0 = -(1 * k.toKD.z0) := by rw [e.c0, ha.m, ha.n, hj.x2, hj.x3]; unfold KD.z0; ring
  have hM : a.M = 1 * k.toKD.M := by rw [ha.M, one_mul]
  obtain ⟨h1, h2, -⟩ := rj (k := k) one_pos one_pos (by norm_num) hc hM e.h e.ir e.rho e.hq
  have hy : r.y2 = k.y2 := by rw [e.y2, ha.z2]; exact isq k.hy2 k.hy2s
  refine ⟨hy, by rw [e.t2, ha.m, hy], ?_, ?_⟩
  · rw [e.R, e.iq0, h1, one_mul]
  · rw [e.J, e.iq0, h2, one_mul]

end KSL

#print axioms KSL.pf
#print axioms KSL.pk
#print axioms KSL.pkn
#print axioms KSL.pm
#print axioms KSL.pr

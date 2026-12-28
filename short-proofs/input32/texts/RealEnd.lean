import NearGoal
import FinalKit
import T4Sign
noncomputable section

set_option autoImplicit false
set_option linter.unusedVariables false

/-!
# RealEnd (INPUT 32): the end of the four real classes

`real_false`: a configuration `q` of a real class with the box fact `NearFact q` has no `RealOrd`.
The real letters `z, d, s` of `T4_near_real`, taken into ℂ and times `1 + I`, are the letters of the box: `y = (1+I) z` solves the linear layer `Ls q`,
`dC q y = (d.map ofRealHom).sc (1+I)`, `(s.map ofRealHom).sc ((1+I)^2)` solves `nearF = 0`. The box gives `q8 d s > 1/256`, `|rb1 d| ≤ 8`, `|e1 d| ≤ 40`,
and `T4_sign` ends it.  `real_first`: the first order alone, `Ls q y` with `H0 q y = 0`.  `mu_one`: `mu = 1` in a real class.
-/

namespace P32F
open P32T P32L Complex

/-! ## `Lin` under a ring hom and under scaling -/
section
variable {K L : Type*} [Field K] [Field L]
def unMap (f : K →+* L) (z : Un K) : Un L := ⟨f z.U, f z.La, f z.W, f z.G, f z.Q⟩
def rhMap (f : K →+* L) (r : Rhs K) : Rhs L := ⟨f r.r2, f r.r3, f r.n2, f r.n3, f r.z0⟩
def unSc (k : K) (z : Un K) : Un K := ⟨k * z.U, k * z.La, k * z.W, k * z.G, k * z.Q⟩
def rhSc (k : K) (r : Rhs K) : Rhs K := ⟨k * r.r2, k * r.r3, k * r.n2, k * r.n3, k * r.z0⟩

theorem lin_map (f : K →+* L) {p : Pt K} {r : Rhs K} {z : Un K} (h : Lin p r z) : Lin (P32T.ptMap f p) (rhMap f r) (unMap f z) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  constructor
  · have e := congrArg f h1
    simpa only [X2, K20, K21, Nu2, Vv, oL, Pt.a12, Pt.a02, Pt.ue3, Pt.om, Pt.rho, Pt.s2, P32T.ptMap, rhMap, unMap, map_add, map_sub, map_mul, map_neg,
      map_pow, map_one, map_ofNat] using e
  · have e := congrArg f h2
    simpa only [X3, K30, K31, Nu3, Vv, oL, Pt.a13, Pt.a03, Pt.ve2, Pt.om, Pt.rho, Pt.s3, P32T.ptMap, rhMap, unMap, map_add, map_sub, map_mul, map_neg,
      map_pow, map_one, map_ofNat] using e
  · have e := congrArg f h3
    simpa only [K20, K21, Nu2, Vv, oL, Pt.a12, Pt.ue3, Pt.om, Pt.rho, Pt.s2, P32T.ptMap, rhMap, unMap, map_add, map_sub, map_mul, map_neg,
      map_pow, map_one, map_ofNat] using e
  · have e := congrArg f h4
    simpa only [K30, K31, Nu3, Vv, oL, Pt.a13, Pt.ve2, Pt.om, Pt.rho, Pt.s3, P32T.ptMap, rhMap, unMap, map_add, map_sub, map_mul, map_neg,
      map_pow, map_one, map_ofNat] using e
  · have e := congrArg f h5
    simpa only [K20, K30, Nu2, Nu3, Vv, oL, Pt.a12, Pt.a13, Pt.a02, Pt.a03, Pt.ve2, Pt.ue3, Pt.om, Pt.rho, Pt.s2, Pt.s3, P32T.ptMap, rhMap, unMap,
      map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat] using e

theorem lin_sc (k : K) {p : Pt K} {r : Rhs K} {z : Un K} (h : Lin p r z) : Lin p (rhSc k r) (unSc k z) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only [X2, X3, K20, K21, K30, K31, Nu2, Nu3, Vv, oL] at h1 h2 h3 h4 h5
  constructor <;> simp only [X2, X3, K20, K21, K30, K31, Nu2, Nu3, Vv, oL, rhSc, unSc]
  · linear_combination k * h1
  · linear_combination k * h2
  · linear_combination k * h3
  · linear_combination k * h4
  · linear_combination k * h5

theorem HH_map (f : K →+* L) (p : Pt K) (z : Un K) (a b c : K) : HH (P32T.ptMap f p) (unMap f z) (f a) (f b) (f c) = f (HH p z a b c) := by
  simp only [HH, Vv, Pt.ve2, Pt.ue3, Pt.a12, Pt.a13, P32T.ptMap, unMap, map_add, map_sub, map_mul, map_pow]
theorem HH_sc (k : K) (p : Pt K) (z : Un K) (a b c : K) : HH p (unSc k z) (k * a) (k * b) (k * c) = k^2 * HH p z a b c := by
  simp only [HH, Vv, unSc]; ring

theorem rhs1_sc (f : K →+* L) (k : L) (o a b c : K) : rhSc k (rhMap f (rhs1 o a b c)) = rhs1 (f o) (k * f a) (k * f b) (k * f c) := by
  simp only [rhSc, rhMap, rhs1, map_div₀, map_neg, map_mul, map_ofNat, Rhs.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring
end

/-! ## The forcing of a real class: `1 + I` times the real one -/
section
variable {q : TL ℝ}

theorem mu_C (hmu : q.mu = 1) : (qC q).mu = 1 := by show ofRealHom q.mu = 1; rw [hmu, map_one]
theorem F0_eq (hmu : q.mu = 1) : F0 (qC q) = (1 + I) * ofRealHom (q.y0^3) := by
  unfold F0 f0; rw [mu_C hmu, map_pow]; rfl
theorem F1_eq (hmu : q.mu = 1) : F1 (qC q) = (1 + I) * ofRealHom (q.y1^3) := by
  unfold F1 f1; rw [mu_C hmu, map_pow, mul_one]; rfl
theorem F2_eq (hmu : q.mu = 1) (e : q.s2c = q.t2c) : F2 (qC q) = (1 + I) * ofRealHom (q.s2c * q.y2^3) := by
  have e1 : (qC q).t2c = ofRealHom q.s2c := by show ofRealHom q.t2c = _; rw [e]
  have e2 : (qC q).s2c = ofRealHom q.s2c := rfl
  have e3 : (qC q).y2 = ofRealHom q.y2 := rfl
  unfold F2 fk; rw [mu_C hmu, e1, e2, e3, map_mul, map_pow]; ring
theorem F3_eq (hmu : q.mu = 1) (e : q.s3c = q.t3c) : F3 (qC q) = (1 + I) * ofRealHom (q.s3c * q.y3^3) := by
  have e1 : (qC q).t3c = ofRealHom q.s3c := by show ofRealHom q.t3c = _; rw [e]
  have e2 : (qC q).s3c = ofRealHom q.s3c := rfl
  have e3 : (qC q).y3 = ofRealHom q.y3 := rfl
  unfold F3 fk; rw [mu_C hmu, e1, e2, e3, map_mul, map_pow]; ring

theorem m2C_eq : m2C q = ofRealHom q.l2 := by
  have e : q.l2 = q.c^3 * outF q 9 := by show _ = q.c^3 * (q.rho^2 * q.ve2); unfold Pt.l2 Pt.om; ring
  rw [e, map_mul, map_pow]; rfl
theorem m3C_eq : m3C q = ofRealHom q.l3 := by
  have e : q.l3 = q.c^3 * outF q 10 := by show _ = q.c^3 * (q.rho^2 * q.ue3); unfold Pt.l3 Pt.om; ring
  rw [e, map_mul, map_pow]; rfl
theorem om_C : (qC q).toPt.om = ofRealHom q.om := by
  show (P32T.ptMap ofRealHom q.toPt).om = ofRealHom q.om
  simp only [Pt.om, Pt.rho, P32T.ptMap, map_mul, map_pow, map_add]
theorem ve2_C : (qC q).toPt.ve2 = ofRealHom q.ve2 := by
  show (P32T.ptMap ofRealHom q.toPt).ve2 = ofRealHom q.ve2
  simp only [Pt.ve2, Pt.a13, P32T.ptMap, map_mul, map_pow, map_sub]
theorem ue3_C : (qC q).toPt.ue3 = ofRealHom q.ue3 := by
  show (P32T.ptMap ofRealHom q.toPt).ue3 = ofRealHom q.ue3
  simp only [Pt.ue3, Pt.a12, P32T.ptMap, map_mul, map_pow, map_sub]

/-- the three right sides of the linear layer are `1 + I` times the real ones -/
theorem ph_real (hq : Act q) (hmu : q.mu = 1) (e2 : q.s2c = q.t2c) (e3 : q.s3c = q.t3c) :
    (qC q).toPt.om * PH0 (qC q) = (1 + I) * ofRealHom (P32N.qq0 q.toPt q.y0 q.y1 q.y2 q.y3 q.s2c q.s3c) ∧
    PH2 (qC q) (m3C q) = (1 + I) * ofRealHom (P32N.qq2 q.toPt q.y0 q.y1 q.y2 q.y3 q.s2c q.s3c) ∧
    PH3 (qC q) (m2C q) = (1 + I) * ofRealHom (P32N.qq3 q.toPt q.y0 q.y1 q.y2 q.y3 q.s2c q.s3c) := by
  obtain ⟨-, -, o2, o3, o4, -, -, -, -⟩ := hq.outs
  have o2' : q.mu = 1 + q.c^3 * (q.rho^2 * q.mh) := o2
  have o3' : q.y0 = 1 + q.c^3 * (q.rho^2 * q.y0h) := o3
  have o4' : q.y1 = 1 + q.c^3 * (q.rho^2 * q.y1h) := o4
  have k0 : (qC q).toPt.om * (qC q).y0h = (qC q).y0 - 1 := by
    have h : q.om * q.y0h = q.y0 - 1 := by unfold Pt.om; linear_combination -o3'
    rw [om_C]; show ofRealHom q.om * ofRealHom q.y0h = ofRealHom q.y0 - 1; rw [← map_mul, h, map_sub, map_one]
  have k1 : (qC q).toPt.om * (qC q).y1h = (qC q).y1 - 1 := by
    have h : q.om * q.y1h = q.y1 - 1 := by unfold Pt.om; linear_combination -o4'
    rw [om_C]; show ofRealHom q.om * ofRealHom q.y1h = ofRealHom q.y1 - 1; rw [← map_mul, h, map_sub, map_one]
  have k2 : (qC q).toPt.om * (qC q).mh = (qC q).mu - 1 := by
    have h : q.om * q.mh = q.mu - 1 := by unfold Pt.om; linear_combination -o2'
    rw [om_C]; show ofRealHom q.om * ofRealHom q.mh = ofRealHom q.mu - 1; rw [← map_mul, h, map_sub, map_one]
  have k3 : (qC q).toPt.om * (qC q).toPt.ve2 = ofRealHom q.l2 := by rw [om_C, ve2_C, ← map_mul]; rfl
  have k4 : (qC q).toPt.om * (qC q).toPt.ue3 = ofRealHom q.l3 := by rw [om_C, ue3_C, ← map_mul]; rfl
  have h0 : (qC q).toPt.om * PH0 (qC q) = ph0 (ofRealHom q.l2) (ofRealHom q.l3) (F0 (qC q)) (F1 (qC q)) (F2 (qC q)) (F3 (qC q)) := ph0_alg k0 k1 k2 k3 k4
  have hR : (qC q).R = ofRealHom q.R := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [h0, F0_eq hmu, F1_eq hmu, F2_eq hmu e2, F3_eq hmu e3]
    simp only [P32N.qq0, ph0, map_add, map_sub, map_mul]; ring
  · unfold PH2; rw [m3C_eq, hR, F0_eq hmu, F1_eq hmu, F2_eq hmu e2, F3_eq hmu e3]
    simp only [P32N.qq2, ph2, map_add, map_sub, map_mul]; ring
  · unfold PH3; rw [m2C_eq, hR, F0_eq hmu, F1_eq hmu, F2_eq hmu e2, F3_eq hmu e3]
    simp only [P32N.qq3, ph3, map_add, map_sub, map_mul]; ring

/-- `(1 + I) z` solves the linear layer of the box -/
theorem ls_real (hq : Act q) (ho : q.om ≠ 0) (hmu : q.mu = 1) (e2 : q.s2c = q.t2c) (e3 : q.s3c = q.t3c) {z : Un ℝ}
    (h : Lin q.toPt (rhs1 q.om (P32N.qq0 q.toPt q.y0 q.y1 q.y2 q.y3 q.s2c q.s3c) (P32N.qq2 q.toPt q.y0 q.y1 q.y2 q.y3 q.s2c q.s3c)
      (P32N.qq3 q.toPt q.y0 q.y1 q.y2 q.y3 q.s2c q.s3c)) z) : Ls q (unSc (1 + I) (unMap ofRealHom z)) := by
  obtain ⟨p0, p2, p3⟩ := ph_real hq hmu e2 e3
  have hom : (qC q).toPt.om ≠ 0 := by rw [om_C]; exact (map_ne_zero ofRealHom).mpr ho
  have h1 := lin_sc (1 + I) (lin_map ofRealHom h)
  rw [rhs1_sc, ← p0, ← p2, ← p3, ← om_C, rhs_glue _ _ hom] at h1
  exact h1

/-- the complex data of the box are the real data of `T4_near_real`, taken into ℂ and times `1 + I` -/
theorem dC_eq (hmu : q.mu = 1) (hM : q.Mp = q.toPt.Mp) (e2 : q.s2c = q.t2c) (e3 : q.s3c = q.t3c) (z : Un ℝ) :
    dC q (unSc (1 + I) (unMap ofRealHom z)) = ((P32N.dOf q.toPt q.y0 q.y1 q.y2 q.y3 q.s2c q.s3c z).map ofRealHom).sc (1 + I) := by
  have hS : (qC q).S = ofRealHom q.S := rfl
  have hv : (qC q).v = ofRealHom q.v := rfl
  unfold dC P32N.Nd.sc P32N.Nd.map P32N.dOf
  simp only [P32N.Nd.mk.injEq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, F0_eq hmu, F1_eq hmu, F2_eq hmu e2, F3_eq hmu e3, ?_, ?_, rfl, rfl, rfl, ?_⟩
  · show ofRealHom q.Mp = ofRealHom q.toPt.Mp; rw [hM]
  · rw [hS, map_div₀]; show (1 + I) * ofRealHom z.U / ofRealHom q.S = _; ring
  · rw [hS, map_div₀]; show (1 + I) * ofRealHom z.La / ofRealHom q.S = _; ring
  · rw [hS, hv, map_div₀, map_pow]

/-! ## The bounds of `T4_sign` -/

theorem kap2 : (1 + I)^2 = 2 * I := by linear_combination I_sq
theorem kap4 : (1 + I)^4 = -4 := by linear_combination (I^2 + 4*I + 5) * I_sq
theorem norm_2I (x : ℝ) : ‖(2 * I) * ofRealHom x‖ = 2 * |x| := by
  show ‖(2 * I) * (x : ℂ)‖ = 2 * |x|
  rw [norm_mul, norm_mul, norm_I, norm_real, Real.norm_eq_abs, show ‖(2:ℂ)‖ = 2 by norm_num, mul_one]

/-- the cosine -/
theorem c_bounds {T S c : ℝ} (h : (1 + T^2)*c - (1 - T^2) = 0) (T0 : -1 ≤ T) (T1 : T ≤ 1) (c0 : c ≠ 0) (sc : S^2 + c^2 = 1) (S2 : S^2 ≤ 1042/10000) :
    0 < c ∧ 8/10 ≤ c^3 ∧ c^3 ≤ 1 := by
  have hT : T^2 ≤ 1 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - T) (by linarith : 0 ≤ 1 + T)]
  have hc : 0 < c := by
    rcases lt_trichotomy c 0 with h1 | h1 | h1
    · have h2 := mul_neg_of_pos_of_neg (by linarith [sq_nonneg T] : 0 < 1 + T^2) h1
      linarith
    · exact absurd h1 c0
    · exact h1
  have hc1 : c ≤ 1 := by
    by_contra h1
    push Not at h1
    have h2 := one_lt_pow₀ h1 two_ne_zero
    linarith [sq_nonneg S]
  have h1 : 8958/10000 ≤ c^2 := by linarith
  have h2 : (8958/10000)*(8958/10000) ≤ c^2*c^2 := mul_le_mul h1 h1 (by norm_num) (sq_nonneg c)
  have h3 : c^3*c ≤ c^3*1 := mul_le_mul_of_nonneg_left hc1 (pow_pos hc 3).le
  have h4 : c^2*c^2 = c^3*c := by ring
  refine ⟨hc, ?_, pow_le_one₀ hc.le hc1⟩
  rw [h4] at h2
  linarith

/-- `om = (u+v)^2 c^3` -/
theorem om_bounds {S c u v : ℝ} (hc : 0 < c) (c3 : 8/10 ≤ c^3) (c4 : c^3 ≤ 1) (u0 : 0 < u) (u1 : u ≤ 1/10) (v0 : 0 < v) (v1 : v ≤ 521/10000)
    (hw : S^2 ≤ 2*v) : 0 < (u+v)^2*c^3 ∧ (u+v)^2*c^3 ≤ 25/1000 ∧ S^6 ≤ 10*((u+v)^2*c^3) := by
  have r2 : (u+v)^2 ≤ (1521/10000)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h0 := mul_le_mul_of_nonneg_left c4 (sq_nonneg (u+v))
  have h1 : (S^2)^3 ≤ (2*v)^3 := pow_le_pow_left₀ (sq_nonneg S) hw 3
  have h2 : v^2*v ≤ v^2*(521/10000) := mul_le_mul_of_nonneg_left v1 (sq_nonneg v)
  have h3 : v^2 ≤ (u+v)^2 := pow_le_pow_left₀ v0.le (by linarith) 2
  have h4 : v^2*(8/10) ≤ (u+v)^2*c^3 := mul_le_mul h3 c3 (by norm_num) (sq_nonneg _)
  have e1 : (S^2)^3 = S^6 := by ring
  have e2 : (2*v)^3 = 8*(v^2*v) := by ring
  rw [e1, e2] at h1
  have h5 := sq_nonneg v
  refine ⟨mul_pos (pow_pos (by linarith) 2) (pow_pos hc 3), ?_, ?_⟩
  · norm_num at r2; linarith
  · linarith

/-- `x03^3 ≤ .512` -/
theorem x3_bound {t v S x : ℝ} (t0 : 59/100 ≤ t) (v0 : 0 < v) (v1 : v ≤ 521/10000) (S1 : S^2 ≤ 1) (x0 : 0 < x)
    (h : x^2*((1 + (t + v))^2 - (v*S)^2) = 1) : x^3 ≤ 512/1000 := by
  have h1 : v^2 ≤ (521/10000)^2 := pow_le_pow_left₀ v0.le v1 2
  have h2 := mul_le_mul_of_nonneg_left S1 (sq_nonneg v)
  have h3 : (159/100:ℝ)^2 ≤ (1 + (t + v))^2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have e : (v*S)^2 = v^2*S^2 := by ring
  norm_num at h1 h3
  have h4 : (2:ℝ) ≤ (1 + (t + v))^2 - (v*S)^2 := by rw [e]; linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg x)
  rw [h] at h5
  have h6 : x ≤ 8/10 := by
    by_contra hx
    push Not at hx
    have h7 := pow_lt_pow_left₀ hx (by norm_num) two_ne_zero
    norm_num at h7
    linarith
  have h8 := pow_le_pow_left₀ x0.le h6 3
  norm_num at h8
  linarith

/-- `y^2 N = 1` with `N ≥ 1`: a signed cube of `y` is at least `-1` -/
theorem ycube {y N s : ℝ} (hy : 0 < y) (hN : 1 ≤ N) (h : y^2*N = 1) (hs : Sg s) : -1 ≤ s*y^3 := by
  have h1 := mul_le_mul_of_nonneg_left hN (sq_nonneg y)
  have h2 : y ≤ 1 := by
    by_contra hx
    push Not at hx
    have h3 := one_lt_pow₀ hx two_ne_zero
    linarith
  have h3 : y^3 ≤ 1 := pow_le_one₀ hy.le h2
  have h4 : 0 < y^3 := pow_pos hy 3
  rcases hs with h5 | h5 <;> rw [h5] <;> linarith

/-- the four parts of the lower bound of `Gam` -/
theorem gam_bound {R y0 y1 l2 l3 w2 w3 : ℝ} (R0 : 998/1000 ≤ R) (y00 : 9982/10000 ≤ y0) (y10 : 9985/10000 ≤ y1) (l2p : 0 < l2) (l3p : 0 < l3)
    (l23 : l2 + l3 ≤ 71/10000) (z2 : -1 ≤ w2) (z3 : -1 ≤ w3) : 19/10 ≤ R*y0^3 + y1^3 + l2*w2 + l3*w3 := by
  have k2 := mul_le_mul_of_nonneg_left z2 l2p.le
  have k3 := mul_le_mul_of_nonneg_left z3 l3p.le
  have c0 : (9982/10000:ℝ)^3 ≤ y0^3 := pow_le_pow_left₀ (by norm_num) y00 3
  have c1 : (9985/10000:ℝ)^3 ≤ y1^3 := pow_le_pow_left₀ (by norm_num) y10 3
  have c2 : (998/1000:ℝ)*(9982/10000)^3 ≤ R*y0^3 := mul_le_mul R0 c0 (by norm_num) (by linarith)
  norm_num at c1 c2
  linarith

/-- the light masses are positive -/
theorem light_pos (hq : InC q) (S1 : q.S^2 ≤ 1) (hv' : q.v ≤ 521/10000) (om0 : 0 < q.om) (g : P32N.Geo q.toPt) : 0 < q.l2 ∧ 0 < q.l3 := by
  have L0 : 998/1000 ≤ q.L := hq.act.balls.1.1
  have R0 : 998/1000 ≤ q.R := hq.act.balls.2.1.1
  have J0 : 1 ≤ q.eJ := hq.act.balls.2.2.2.2.2.1.1
  have t0 := hq.act.t0
  have E1 : q.t * q.a12 = (1 + q.t) * q.R * q.a02 := g.good.E1
  have E2 : q.t * q.a13 = (1 + q.t) * q.R * q.a03 := g.good.E2
  have t0' : 0 < q.t := lt_of_lt_of_le (by norm_num) t0
  have tR : 0 < (1 + q.t) * q.R := mul_pos (by linarith) (lt_of_lt_of_le (by norm_num) R0)
  have h2 : 0 < q.a02 := by
    show 0 < q.L + q.x02^3
    have := pow_pos hq.act.x02p 3
    linarith
  have h3 : 0 < q.a03 := by
    show 0 < q.L - q.x03^3
    have := x3_bound t0 hq.v0 hv' S1 hq.act.x03p g.q03
    linarith
  have a12p : 0 < q.a12 := (pos_iff_pos_of_mul_pos (by rw [E1]; exact mul_pos tR h2 : 0 < q.t * q.a12)).mp t0'
  have a13p : 0 < q.a13 := (pos_iff_pos_of_mul_pos (by rw [E2]; exact mul_pos tR h3 : 0 < q.t * q.a13)).mp t0'
  have h1 : q.J * (1 + q.t) * q.eJ - 1 = 0 := hq.act.pos 10 (by norm_num)
  have h4 : ((1 + q.t) * q.eJ) * q.J = 1 := by linear_combination h1
  have Jp : 0 < q.J := (pos_iff_pos_of_mul_pos (by rw [h4]; exact one_pos : 0 < ((1 + q.t) * q.eJ) * q.J)).mp
    (mul_pos (by linarith) (lt_of_lt_of_le one_pos J0))
  exact ⟨mul_pos om0 (mul_pos (mul_pos hq.v0 a13p) Jp), mul_pos om0 (mul_pos (mul_pos hq.u0 a12p) Jp)⟩

/-- the numbers `N_2, N_3` are at least 1 -/
theorem N_ge {R l2 l3 a2 a3 a : ℝ} (R0 : 998/1000 ≤ R) (l2p : 0 < l2) (l3p : 0 < l3) (l23 : l2 + l3 ≤ 71/10000) (a21 : a2 ≤ 1) (a31 : a3 ≤ 1)
    (ha : 39/100 ≤ a) : 1 ≤ (R - l2*a2 - l3*a3) + (R + 1 + l2 + l3)*a := by
  have k2 := mul_le_mul_of_nonneg_left a21 l2p.le
  have k3 := mul_le_mul_of_nonneg_left a31 l3p.le
  have h1 : (199/100)*(39/100) ≤ (R + 1 + l2 + l3)*a := mul_le_mul (by linarith) ha (by norm_num) (by linarith)
  linarith

/-- the positions of the light bodies -/
theorem a_bounds {t u v S : ℝ} (t0 : 59/100 ≤ t) (t1 : t ≤ 71/100) (u0 : 0 < u) (u1 : u ≤ 1/10) (v0 : 0 < v) (v1 : v ≤ 521/10000) (S0 : -1 ≤ S) (S1 : S ≤ 1) :
    39/100 ≤ t - u*(1+S) ∧ t - u*(1+S) ≤ 1 ∧ 39/100 ≤ t + v*(1+S) ∧ t + v*(1+S) ≤ 1 := by
  have h1 : 0 ≤ u*(1+S) := mul_nonneg u0.le (by linarith)
  have h2 : u*(1+S) ≤ 1/10*2 := mul_le_mul u1 (by linarith) (by linarith) (by norm_num)
  have h3 : 0 ≤ v*(1+S) := mul_nonneg v0.le (by linarith)
  have h4 : v*(1+S) ≤ 521/10000*2 := mul_le_mul v1 (by linarith) (by linarith) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem real_bounds (hq : InC q) (hv : q.v ≤ 27263/524288) (hw : q.S^2 ≤ 2*q.v) (hM : q.Mp = q.toPt.Mp) (g : P32N.Geo q.toPt)
    (C : P32N.RCls q.toPt q.y0 q.y1 q.y2 q.y3 q.s2c q.s3c) :
    0 < q.om ∧ q.om ≤ 25/1000 ∧ q.S^6 ≤ 10*q.om ∧
      19/10 ≤ q.R*q.y0^3 + q.y1^3 + q.l2*(q.s2c*q.y2^3) + q.l3*(q.s3c*q.y3^3) := by
  have hv' : q.v ≤ 521/10000 := hv.trans (by norm_num)
  have S2 : q.S^2 ≤ 1042/10000 := by linarith
  have S1 : q.S^2 ≤ 1 := S2.trans (by norm_num)
  obtain ⟨hc, c3, c4⟩ := c_bounds (T := q.T) (S := q.S) (c := q.c) (hq.act.pos 1 (by norm_num)) hq.T0 hq.T1 g.good.c0 g.sc S2
  obtain ⟨om0, om1, hS6⟩ : 0 < q.om ∧ q.om ≤ 25/1000 ∧ q.S^6 ≤ 10*q.om := om_bounds hc c3 c4 hq.u0 hq.act.u1 hq.v0 hv' hw
  refine ⟨om0, om1, hS6, ?_⟩
  obtain ⟨l2p, l3p⟩ := light_pos hq S1 hv' om0 g
  have R0 : 998/1000 ≤ q.R := hq.act.balls.2.1.1
  have y00 : 9982/10000 ≤ q.y0 := hq.act.balls.2.2.2.1.1
  have y10 : 9985/10000 ≤ q.y1 := hq.act.balls.2.2.2.2.1.1
  have M1 : q.Mp ≤ 20051/10000 := hq.act.balls.2.2.2.2.2.2.2.1.2
  have hMp : q.Mp = q.R + 1 + q.l2 + q.l3 := hM
  have l23 : q.l2 + q.l3 ≤ 71/10000 := by linarith
  obtain ⟨s0, s1⟩ := abs_le.mp ((sq_le_one_iff_abs_le_one q.S).mp S1)
  obtain ⟨a20, a21, a30, a31⟩ := a_bounds hq.act.t0 hq.act.t1 hq.u0 hq.act.u1 hq.v0 hv' s0 s1
  exact gam_bound R0 y00 y10 l2p l3p l23 (ycube hq.act.y2p (N_ge R0 l2p l3p l23 a21 a31 a20) C.e2 hq.s2)
    (ycube hq.act.y3p (N_ge R0 l2p l3p l23 a21 a31 a30) C.e3 hq.s3)

/-- **N7, the end of the four real classes** -/
theorem real_false (hq : InC q) (e2 : q.s2c = q.t2c) (e3 : q.s3c = q.t3c) (hv : q.v ≤ 27263/524288) (hw : q.S^2 ≤ 2*q.v) (hB : NearFact q)
    (hmu : q.mu = 1) (hM : q.Mp = q.toPt.Mp) (g : P32N.Geo q.toPt) (C : P32N.RCls q.toPt q.y0 q.y1 q.y2 q.y3 q.s2c q.s3c)
    {k : ℝ} {al be al2 be2 : Fin 4 → ℝ} (hk : 0 < k) (h : RealOrd q.toPt q.y0 q.y1 q.y2 q.y3 q.s2c q.s3c k al be al2 be2) : False := by
  obtain ⟨⟨L0, L1⟩, ⟨R0, R1⟩, -, ⟨y00, y01⟩, -, -, -, ⟨M0, M1⟩, -⟩ := hq.act.balls
  obtain ⟨om0, om1, hS6, hG⟩ := real_bounds hq hv hw hM g C
  obtain ⟨z, hl, -, d, s, n, r, hd, hn, hr, hnr, hN, hT⟩ := P32N.T4_near_real g (by linarith : (0:ℝ) < q.L).ne' hk C h
  have hls := ls_real hq.act om0.ne' hmu e2 e3 hl
  have hdC := dC_eq hmu hM e2 e3 z
  rw [← hd] at hdC
  obtain ⟨b1, b2, b3⟩ := hB _ ((s.map ofRealHom).sc ((1 + I)^2)) hls (fun i hi => by
    rw [hdC, P32N.nearF_sc, P32N.nearF_map, (P32N.near_iff d s).mp hN i hi, map_zero, mul_zero])
  rw [hdC, P32N.q8_sc, P32N.q8_map, kap4] at b1
  rw [hdC, P32N.rb1_sc, P32N.rb1_map, kap2, norm_2I] at b2
  have e : P32N.e1a (dC q (unSc (1 + I) (unMap ofRealHom z))) + (1 + I) * P32N.e1b (dC q (unSc (1 + I) (unMap ofRealHom z))) = (2 * I) * ofRealHom (P32N.e1 d) := by
    rw [hdC, P32N.e1a_sc, P32N.e1b_sc, P32N.e1a_map, P32N.e1b_map, P32N.e1_eq, map_add, ← kap2]; ring
  rw [e, norm_2I] at b3
  have hq8 : 1/300 ≤ P32N.q8 d s := by
    have e1 : (64 * (-4 * ofRealHom (P32N.q8 d s)) + 1 : ℂ) = ((-256 * P32N.q8 d s + 1 : ℝ) : ℂ) := by
      show (64 * (-4 * ((P32N.q8 d s : ℝ) : ℂ)) + 1 : ℂ) = _
      push_cast; ring
    rw [e1, ofReal_re] at b1
    linarith
  have hMd : d.M = q.Mp := by rw [hd, hM]; rfl
  have hGd : P32N.Gam d = q.R*q.y0^3 + q.y1^3 + q.l2*(q.s2c*q.y2^3) + q.l3*(q.s3c*q.y3^3) := by rw [hd]; rfl
  have hLd : d.L = q.L := by rw [hd]; rfl
  have hRd : d.R = q.R := by rw [hd]; rfl
  have hyd : d.y0 = q.y0 := by rw [hd]; rfl
  have hod : d.om = q.om := by rw [hd]; rfl
  have hSd : d.S = q.S := by rw [hd]; rfl
  exact P32N.T4_sign (d := d) (s := s) (by rw [hLd]; exact L0) (by rw [hLd]; exact L1) (by rw [hRd]; exact R0) (by rw [hRd]; exact R1)
    (by rw [hyd]; linarith) (by rw [hyd]; exact y01) (by rw [hGd]; exact hG) (by rw [hod]; exact om0) (by rw [hod]; exact om1)
    (by rw [hMd]; linarith) (by rw [hMd]; linarith) (by linarith) (by linarith) hq8 (by rw [hSd]; exact hq.S0) (by rw [hSd, hod]; exact hS6)
    hn hr hnr rfl (hT _ rfl)

/-- the first order of a real class in the letters of the box: a solution of the linear layer with `H = 0` -/
theorem real_first (hq : InC q) (e2 : q.s2c = q.t2c) (e3 : q.s3c = q.t3c) (hmu : q.mu = 1) (hM : q.Mp = q.toPt.Mp) (g : P32N.Geo q.toPt)
    (C : P32N.RCls q.toPt q.y0 q.y1 q.y2 q.y3 q.s2c q.s3c) {k : ℝ} {al be al2 be2 : Fin 4 → ℝ} (hk : 0 < k)
    (h : RealOrd q.toPt q.y0 q.y1 q.y2 q.y3 q.s2c q.s3c k al be al2 be2) : ∃ y : Un ℂ, Ls q y ∧ H0 q y = 0 := by
  have L0 : 998/1000 ≤ q.L := hq.act.balls.1.1
  obtain ⟨z, hl, hh, -⟩ := P32N.T4_near_real g (by linarith : (0:ℝ) < q.L).ne' hk C h
  obtain ⟨p0, p2, p3⟩ := ph_real hq.act hmu e2 e3
  refine ⟨unSc (1 + I) (unMap ofRealHom z), ls_real hq.act (om_ne g.good) hmu e2 e3 hl, ?_⟩
  unfold H0
  rw [p0, p2, p3, HH_sc]
  have e : HH (qC q).toPt (unMap ofRealHom z) (ofRealHom (P32N.qq0 q.toPt q.y0 q.y1 q.y2 q.y3 q.s2c q.s3c))
      (ofRealHom (P32N.qq2 q.toPt q.y0 q.y1 q.y2 q.y3 q.s2c q.s3c)) (ofRealHom (P32N.qq3 q.toPt q.y0 q.y1 q.y2 q.y3 q.s2c q.s3c)) = _ :=
    HH_map ofRealHom q.toPt z _ _ _
  rw [e, hh, map_zero, mul_zero]

/-- in a real class T1 gives `mu = 1` -/
theorem mu_one (hq : InC q) (e2 : q.s2c = q.t2c) (e3 : q.s3c = q.t3c) : q.mu = 1 := by
  obtain ⟨-, ⟨R0, -⟩, -, ⟨y00, -⟩, -, -, -, -, ⟨Y0, -⟩⟩ := hq.act.balls
  obtain ⟨-, o1, o2, -, -, -, -, -, -⟩ := hq.act.outs
  have o1' : q.R = 1 + q.c^3 * (q.rho^2 * q.rr) := o1
  have o2' : q.mu = 1 + q.c^3 * (q.rho^2 * q.mh) := o2
  have h1 : q.rr * q.mu * q.y0 + q.mh * q.y0 + q.y0h - (q.y1h + (q.s2c * (q.ve2 * q.y2) + q.s3c * (q.ue3 * q.y3))) = 0 := hq.act.pos 13 (by norm_num)
  have h2 : q.rr * q.y0 + q.y0h - (q.mh * q.Y1S + q.y1h + (q.t2c * (q.ve2 * q.y2) + q.t3c * (q.ue3 * q.y3))) = 0 := hq.act.pos 14 (by norm_num)
  rw [e2, e3] at h1
  have h3 : q.mh * (q.R * q.y0 + q.Y1S) = 0 := by linear_combination h1 - h2 - q.rr * q.y0 * o2' + q.mh * q.y0 * o1'
  have h4 : 0 < q.R * q.y0 + q.Y1S := by
    have := mul_pos (by linarith : 0 < q.R) (by linarith : 0 < q.y0)
    linarith
  have h5 : q.mh = 0 := (mul_eq_zero.mp h3).resolve_right h4.ne'
  rw [o2', h5]; ring
end

end P32F

#print axioms P32F.real_bounds
#print axioms P32F.real_false
#print axioms P32F.real_first
#print axioms P32F.mu_one

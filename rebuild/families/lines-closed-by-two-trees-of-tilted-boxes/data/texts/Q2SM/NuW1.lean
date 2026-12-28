import Q2SM.ChartW1
import Q2SM.NuT1

set_option autoImplicit false
set_option exponentiation.threshold 5000
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-!
# Q2SM.NuW1 (pmQ2cells1, 2026-12-24; INPUT 3, hD, chart sml from sigma = 0, `d35 / d25` small): **MASS RATIO AND SIZE NUMBER WITHOUT CANCELLATION IN THE LETTERS WITH THE CUBE ROOT OF `d35 / d25`**

* `V.NN`, `V.DD`: `nu = m5 / (m1 rho2') = NN / DD`;  `x1_alg`: the number `X1` of the divided size rule (`Q2SM.szD`) is `((mu + x2) / rho3' - (d23' / d13')^3 (x2 - x3)) / x3 + nu (d35' / d13')^3`: the first form is the sum of two numbers of size `1 / d13'^3` that cancel up to six digits;
  **`nu_valV`**: both at every solution with a relation block (copy S);
* `zmVW`, **`zmW_sound`**, `zdW`, **`zdW_ok`** (as in `Q2SM.NuT1`);  `szX`, `sizX`, **`size_blkX`** (proof as `F2NG.size_blk`, f2CenRun1, with `nu` and `X1` given), `szW`, **`szW_ok`**.
Standard axioms only. -/

namespace Q2SM

open U0AN U0AN.G C14HD PHCR KGP1.PB RKOMX HA1.GK HA1.GK.TM2 L8B.F1.Iv RK1.F3 RT0A.P384 WDL1 C143L1 GBQ1E1C VCHD DHFL WT1L GPH1 WKL1 F2HD RCLOC.EdgeW WCC1 F2NG GPH1.D35Bridge Q2AF ComplexConjugate

noncomputable section

namespace V
def Z3 : CE := .mul X.Z2 X.Z
def NN (cl : Bool) : CE := .mul Z3 (.add (.mul (.mul (.mul (.mul X.p X.p) X.p) (.mul (.sub X.A2 X.o) (.add X.A2 X.ks))) (X.U2 cl))
  (.mul (.mul X.A2 X.c) (.sub (.mul (.mul (.mul (.mul q q) q) (.mul u6 u3)) (.sub (X.U2 cl) (X.V2 cl))) (.mul (.mul (.mul (.mul k k) k) u6) (.sub (X.U2 cl) (.mul X.A2 (X.V2 cl)))))))
def DD (cl : Bool) : CE := .mul (.sub X.o (.mul X.ks Z3)) (.mul X.A2 (X.U2 cl))
def ZC (cl : Bool) : CE := .mul (NN cl) (.conj (DD cl))
/-- `(1 / q)^3`, `(k / (q u))^3` with `1 / q`, `1 / u` as numbers 9, 10 -/
def IQ : CE := .mul (.mul (.var 9) (.var 9)) (.var 9)
def w9 : CE := .mul k (.mul (.var 9) (.var 10))
def ZQ : CE := .mul (.mul w9 w9) w9
end V

section
variable (env : ℕ → ℂ)
theorem ev_NNV (cl : Bool) : (V.NN cl).eval env = env 4 ^ 3 * (env 6 ^ 3 * ((env 3 ^ 2 - 1) * (env 3 ^ 2 + env 0 ^ 3)) * ((X.U cl).eval env) ^ 2 +
    env 3 ^ 2 * X.c.eval env * (env 7 ^ 3 * env 5 ^ 9 * (((X.U cl).eval env) ^ 2 - ((X.D cl).eval env * X.c.eval env) ^ 2) - env 8 ^ 3 * env 5 ^ 6 * (((X.U cl).eval env) ^ 2 - env 3 ^ 2 * ((X.D cl).eval env * X.c.eval env) ^ 2))) := by
  simp only [V.NN, V.Z3, V.u6, V.u3, V.u2, V.u, V.k, V.q, X.p, X.U2, X.V2, X.Z2, X.A2, X.A, X.Z, X.o, CE.eval, ev_V, ev_ks, c1]; ring
theorem ev_DDV (cl : Bool) : (V.DD cl).eval env = (1 - env 0 ^ 3 * env 4 ^ 3) * (env 3 ^ 2 * ((X.U cl).eval env) ^ 2) := by
  simp only [V.DD, V.Z3, X.U2, X.Z2, X.A2, X.A, X.Z, X.o, CE.eval, ev_ks, c1]; ring
end

/-- the mass equation (formula 4 of the edges) in the new letters -/
theorem nu_algV {K c A U D Z u p q k μ s x2 x3 : ℂ} (hK : K = s ^ 3) (s0 : s ≠ 0) (Z0 : Z ≠ 0) (A0 : A ≠ 0) (U0 : U ≠ 0) (D0 : D ≠ 0) (c0 : c ≠ 0) (h2 : x2 * A ^ 2 = 1) (h3 : x3 * (-(U * D⁻¹ * c⁻¹)) ^ 2 = 1)
    (h : K * (p ^ 3 * (1 - x2)) + c * ((q * u ^ 3) ^ 3 * (1 - x3)) - (c * ((k * u ^ 2) ^ 3 * (x2 - x3)) - p ^ 3 * (1 - x2)) * (A * A) = μ * (((s * Z)⁻¹) ^ 3 - 1)) :
    (Z ^ 3 * (p ^ 3 * ((A ^ 2 - 1) * (A ^ 2 + K)) * U ^ 2 + A ^ 2 * c * (q ^ 3 * u ^ 9 * (U ^ 2 - (D * c) ^ 2) - k ^ 3 * u ^ 6 * (U ^ 2 - A ^ 2 * (D * c) ^ 2)))) * K = μ * ((1 - K * Z ^ 3) * (A ^ 2 * U ^ 2)) := by
  have e2 : x2 = 1 / A ^ 2 := by rw [eq_div_iff (pow_ne_zero 2 A0)]; exact h2
  have e3 : x3 = (D * c) ^ 2 / U ^ 2 := by
    have n : (-(U * D⁻¹ * c⁻¹)) ^ 2 ≠ 0 := pow_ne_zero 2 (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero U0 (inv_ne_zero D0)) (inv_ne_zero c0)))
    have : x3 = 1 / (-(U * D⁻¹ * c⁻¹)) ^ 2 := by rw [eq_div_iff n]; exact h3
    rw [this]; field_simp
  subst hK
  rw [e2, e3] at h
  have e : (Z ^ 3 * (p ^ 3 * ((A ^ 2 - 1) * (A ^ 2 + s ^ 3)) * U ^ 2 + A ^ 2 * c * (q ^ 3 * u ^ 9 * (U ^ 2 - (D * c) ^ 2) - k ^ 3 * u ^ 6 * (U ^ 2 - A ^ 2 * (D * c) ^ 2)))) * s ^ 3 - μ * ((1 - s ^ 3 * Z ^ 3) * (A ^ 2 * U ^ 2)) =
      s ^ 3 * Z ^ 3 * A ^ 2 * U ^ 2 * ((s ^ 3 * (p ^ 3 * (1 - 1 / A ^ 2)) + c * ((q * u ^ 3) ^ 3 * (1 - (D * c) ^ 2 / U ^ 2)) - (c * ((k * u ^ 2) ^ 3 * (1 / A ^ 2 - (D * c) ^ 2 / U ^ 2)) - p ^ 3 * (1 - 1 / A ^ 2)) * (A * A)) - μ * (((s * Z)⁻¹) ^ 3 - 1)) := by
    field_simp <;> ring
  have : (Z ^ 3 * (p ^ 3 * ((A ^ 2 - 1) * (A ^ 2 + s ^ 3)) * U ^ 2 + A ^ 2 * c * (q ^ 3 * u ^ 9 * (U ^ 2 - (D * c) ^ 2) - k ^ 3 * u ^ 6 * (U ^ 2 - A ^ 2 * (D * c) ^ 2)))) * s ^ 3 - μ * ((1 - s ^ 3 * Z ^ 3) * (A ^ 2 * U ^ 2)) = 0 := by rw [e, h, sub_self, mul_zero]
  exact sub_eq_zero.mp this

/-- **the number `X1` without cancellation**, from the first and the third equation of the block -/
theorem x1_alg {r mu x2 x3 d1 d2 d3 f nu la : ℂ} (r0 : r ≠ 0) (r30 : 1 - mu * r ≠ 0) (x30 : x3 ≠ 0) (d20 : d2 ≠ 0) (u1 : la = r * d1 ^ 3 * (1 - x2) + (1 - mu * r) * d2 ^ 3 * (1 - x3) + r * nu)
    (u3 : la * x3 = -(d2 ^ 3 * (1 - x3)) - r * d3 ^ 3 * (x2 - x3) + r * nu * f ^ 3 * x3) (com : 1 + r * x2 + (1 - mu * r) * x3 = 0) :
    x2 - mu + (1 - x2) * (d1 * d2⁻¹ * (d1 * d2⁻¹ * (d1 * d2⁻¹))) + nu * (d2⁻¹ * (d2⁻¹ * d2⁻¹)) = ((mu + x2) * (1 - mu * r)⁻¹ - (d3 * d2⁻¹) ^ 3 * (x2 - x3)) * x3⁻¹ + nu * (f * d2⁻¹) ^ 3 := by
  subst u1
  have key : (x2 - mu + (1 - x2) * (d1 * d2⁻¹ * (d1 * d2⁻¹ * (d1 * d2⁻¹))) + nu * (d2⁻¹ * (d2⁻¹ * d2⁻¹)) - (((mu + x2) * (1 - mu * r)⁻¹ - (d3 * d2⁻¹) ^ 3 * (x2 - x3)) * x3⁻¹ + nu * (f * d2⁻¹) ^ 3)) * (r * d2 ^ 3 * x3 * (1 - mu * r)) =
      x3 * (1 - mu * r) * (r * (x2 - mu) * d2 ^ 3 + r * (1 - x2) * d1 ^ 3 + r * nu) - (r * (mu + x2) * d2 ^ 3 - r * (1 - mu * r) * d3 ^ 3 * (x2 - x3) + r * nu * f ^ 3 * x3 * (1 - mu * r)) := by
    generalize hR : 1 - mu * r = R at *
    field_simp
  have z : (x2 - mu + (1 - x2) * (d1 * d2⁻¹ * (d1 * d2⁻¹ * (d1 * d2⁻¹))) + nu * (d2⁻¹ * (d2⁻¹ * d2⁻¹)) - (((mu + x2) * (1 - mu * r)⁻¹ - (d3 * d2⁻¹) ^ 3 * (x2 - x3)) * x3⁻¹ + nu * (f * d2⁻¹) ^ 3)) * (r * d2 ^ 3 * x3 * (1 - mu * r)) = 0 := by
    rw [key]; linear_combination (1 - mu * r) * u3 + d2 ^ 3 * (x3 * (1 - mu * r) - 1) * com
  have n : r * d2 ^ 3 * x3 * (1 - mu * r) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero r0 (pow_ne_zero 3 d20)) x30) r30
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right n)

/-- `X1` as the divided size rule has it -/
def x1V (A d1 d2 mu nu : ℂ) : ℂ := A⁻¹ * A⁻¹ - mu + (1 - A⁻¹ * A⁻¹) * (d1 * d2⁻¹ * (d1 * d2⁻¹ * (d1 * d2⁻¹))) + nu * (d2⁻¹ * (d2⁻¹ * d2⁻¹))

section
variable {cl : Bool} {x : Nat → ℝ} {env : Nat → ℂ}

/-- **`NN rho2' = (m5 / m1) DD`** at a solution whose block (copy S) has the relations and a mass of body 5 -/
theorem nu_valV (hs : SolGP (smwC cl) x env) (hRel : (RCLOC.relabel12 (blkGP (smwC cl) x env)).Rel) (hb5 : (RCLOC.relabel12 (blkGP (smwC cl) x env)).bm5 ≠ 0) :
    (V.NN cl).eval env * ((x 0 ^ 3 : ℝ) : ℂ) = (RCLOC.relabel12 (blkGP (smwC cl) x env)).bm5 / (RCLOC.relabel12 (blkGP (smwC cl) x env)).bm1 * (V.DD cl).eval env ∧
    ∀ nu : ℂ, (RCLOC.relabel12 (blkGP (smwC cl) x env)).bm5 / (RCLOC.relabel12 (blkGP (smwC cl) x env)).bm1 = ((x 0 ^ 3 : ℝ) : ℂ) * nu → env 7 ≠ 0 ∧ env 5 ≠ 0 ∧
      x1V (env 3) (env 6) (env 7 * (env 5 * env 5 * env 5)) ((x 1 : ℝ) : ℂ) nu = ((((x 1 : ℝ) : ℂ) + (env 3)⁻¹ * (env 3)⁻¹) * ((smlP.rho3p x : ℝ) : ℂ)⁻¹ - (env 8 * ((env 7)⁻¹ * (env 5)⁻¹)) * (env 8 * ((env 7)⁻¹ * (env 5)⁻¹)) * (env 8 * ((env 7)⁻¹ * (env 5)⁻¹)) *
        ((env 3)⁻¹ * (env 3)⁻¹ - (-((smlC cl).Pp x (trV env) / ((smlP.rho3p x : ℝ) : ℂ)))⁻¹ * (-((smlC cl).Pp x (trV env) / ((smlP.rho3p x : ℝ) : ℂ)))⁻¹)) * (-((smlC cl).Pp x (trV env) / ((smlP.rho3p x : ℝ) : ℂ)) * -((smlC cl).Pp x (trV env) / ((smlP.rho3p x : ℝ) : ℂ))) +
        nu * ((env 7)⁻¹ * (env 7)⁻¹ * (env 7)⁻¹) := by
  have hs' := sol_trV hs
  rw [blk_trV] at hRel hb5 ⊢
  obtain ⟨K, hin⟩ := blk_facts (smlL cl) hs' true
  have K : BlkG (smlC cl).cls (RCLOC.relabel12 (blkGP (smlC cl) x (trV env))) (smlP.rho3p x) (smlP.tauOf x) ((smlC cl).a2p x (trV env)) (-((smlC cl).Pp x (trV env) / ((smlP.rho3p x : ℝ) : ℂ))) := K
  obtain ⟨p, hp, hpY⟩ : ∃ p : RG.GPt, p.1 = RCLOC.relabel12 (blkGP (smlC cl) x (trV env)) ∧ p.2.1 = p.1.Y1 :=
    ⟨(RCLOC.relabel12 (blkGP (smlC cl) x (trV env)), (RCLOC.relabel12 (blkGP (smlC cl) x (trV env))).Y1, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, 0, 0), rfl, rfl⟩
  have hin' := hin p hp
  rw [← hp] at K hRel hb5 ⊢
  have r20 : ((p.1.rho2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr K.h2p.ne'
  have r30 : ((smlP.rho3p x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr K.h3p.ne'
  have hOk : (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).Ok := by
    have k := blkH_of_rel hRel ((p.1.rho2 : ℝ) : ℂ) ((smlP.rho3p x : ℝ) : ℂ) (bm2_rel hRel) (bm3_rel hRel K.com) hb5 r20 r30
    show BlkH ((p.1.rho2 : ℝ) : ℂ) ((smlP.rho3p x : ℝ) : ℂ) p.1.x2 p.1.x3 p.1.y2 p.1.y3 p.1.d25 p.1.d35 p.1.d12 p.1.d13 p.1.d23 p.1.bm1 p.1.bm5 p.2.1
    rw [hpY]
    exact k
  have g2 : (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).x2 * (smlC cl).a2p x (trV env) ^ 2 = 1 := K.g2
  have g3 : (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).x3 * (-((smlC cl).Pp x (trV env) / ((smlP.rho3p x : ℝ) : ℂ))) ^ 2 = 1 := K.g3
  have N := nm_val (unit_of hOk) g2 g3 4
  obtain ⟨hd, he, hF, hX, hA, hE, hS⟩ := hs
  have h0 : env 3 * env 4 ≠ 0 := ne_of_conj hX
  have A0 : env 3 ≠ 0 := left_ne_zero_of_mul h0
  have t0 : env 4 ≠ 0 := right_ne_zero_of_mul h0
  have u0 : env 5 ≠ 0 := ne_of_conj hS
  have s0 : env 0 ≠ 0 := by rw [he 0 (by norm_num)]; exact Complex.ofReal_ne_zero.mpr hd.1.ne'
  obtain ⟨hc, -, hK, -, -⟩ := par_env he
  have hc0 : X.c.eval env ≠ 0 := by rw [hc]; exact Complex.ofReal_ne_zero.mpr hd.2.ne'
  have D0 := D_ne he cl
  have P0 : (smlC cl).Pp x (trV env) ≠ 0 := by intro h; rw [h] at g3; simp at g3
  have U0 : (X.U cl).eval env ≠ 0 := by
    intro h; apply P0; show (X.U cl).eval (trV env) * ((X.D cl).eval (trV env))⁻¹ = 0; rw [tv_U, h, zero_mul]
  have q1 : (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).r2 = ((x 0 ^ 3 : ℝ) : ℂ) := by
    have := congrArg Inp.r2 hin'
    have e : (inpGP (smlP.sigx x) 1 (trV env) (smlG cl) true).r2 = ((x 0 ^ 3 : ℝ) : ℂ) := by
      show scl (smlP.sigx x) 1 12 0 * opsC.cst 1208925819614629174706176 0 = _
      have h12 : (smlP.sigx x) ^ 12 = x 0 ^ 3 := by rw [show 12 = 4 * 3 from rfl, pow_mul, sig4 x hd]
      show scl (smlP.sigx x) 1 12 0 * cval 1208925819614629174706176 0 = _
      rw [c1, mul_one]; unfold scl
      rw [show (12 : ℤ) = ((12 : ℕ) : ℤ) from rfl, zpow_natCast, h12]; simp
    rw [e] at this; exact this.symm
  have q3 : (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).r3 = X.c.eval env := by rw [hc]; rfl
  have qe : (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).e = (env 0 * env 4)⁻¹ := by
    have := congrArg Inp.ie hin'
    have e : (inpGP (smlP.sigx x) 1 (trV env) (smlG cl) true).ie = env 0 * env 4 := by
      show scl (smlP.sigx x) 1 4 0 * env 4 = _
      have : scl (smlP.sigx x) 1 4 0 = env 0 := by
        rw [he 0 (by norm_num)]; unfold scl
        rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast, sig4 x hd]; simp
      rw [this]
    rw [e] at this
    have h9 : env 0 * env 4 = ((bvOf p ((smlP.rho3p x : ℝ) : ℂ)).e)⁻¹ := this
    rw [h9, inv_inv]
  have q12 : (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).d12 = env 6 := (congrArg Inp.d12 hin').symm
  have q13 : (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).d13 = env 7 * (env 5 * env 5 * env 5) := (congrArg Inp.d13 hin').symm
  have q23 : (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).d23 = env 8 * (env 5 * env 5) := (congrArg Inp.d23 hin').symm
  have qf : (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).f = env 5 * env 5 * env 5 := (congrArg Inp.f hin').symm
  have N' : (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).r2 * ((bvOf p ((smlP.rho3p x : ℝ) : ℂ)).d12 * (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).d12 * (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).d12 * (1 - (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).x2)) +
      (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).r3 * ((bvOf p ((smlP.rho3p x : ℝ) : ℂ)).d13 * (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).d13 * (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).d13 * (1 - (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).x3)) -
      ((bvOf p ((smlP.rho3p x : ℝ) : ℂ)).r3 * ((bvOf p ((smlP.rho3p x : ℝ) : ℂ)).d23 * (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).d23 * (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).d23 * ((bvOf p ((smlP.rho3p x : ℝ) : ℂ)).x2 - (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).x3)) -
        (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).d12 * (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).d12 * (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).d12 * (1 - (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).x2)) * ((smlC cl).a2p x (trV env) * (smlC cl).a2p x (trV env)) =
      p.1.bm5 / p.1.bm1 * ((bvOf p ((smlP.rho3p x : ℝ) : ℂ)).e * (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).e * (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).e - 1) := by
    have N1 := N
    simp only [nmN, nmD, opsC, edC, K1] at N1
    exact N1
  rw [q1, q3, qe, q12, q13, q23] at N'
  have a2e : (smlC cl).a2p x (trV env) = env 3 := rfl
  have Pe : (smlC cl).Pp x (trV env) = (X.U cl).eval env * ((X.D cl).eval env)⁻¹ := by show (X.U cl).eval (trV env) * ((X.D cl).eval (trV env))⁻¹ = _; rw [tv_U, tv_D]
  have r3e : ((smlP.rho3p x : ℝ) : ℂ) = X.c.eval env := by rw [hc]; rfl
  rw [a2e] at N' g2
  have g3' : (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).x3 * (-((X.U cl).eval env * ((X.D cl).eval env)⁻¹ * (X.c.eval env)⁻¹)) ^ 2 = 1 := by
    have h := g3
    rw [Pe] at h
    rw [show (X.U cl).eval env * ((X.D cl).eval env)⁻¹ * (X.c.eval env)⁻¹ = (X.U cl).eval env * ((X.D cl).eval env)⁻¹ / ((smlP.rho3p x : ℝ) : ℂ) by rw [r3e, div_eq_mul_inv]]
    exact h
  have KK : ((x 0 ^ 3 : ℝ) : ℂ) = env 0 ^ 3 := hK.symm
  have R := nu_algV (K := ((x 0 ^ 3 : ℝ) : ℂ)) (c := X.c.eval env) (A := env 3) (U := (X.U cl).eval env) (D := (X.D cl).eval env) (Z := env 4) (u := env 5) (p := env 6) (q := env 7) (k := env 8) (μ := p.1.bm5 / p.1.bm1) (s := env 0) KK s0 t0 A0 U0 D0 hc0 g2 g3' (by linear_combination N')
  refine ⟨by rw [ev_NNV, ev_DDV, ← KK]; exact R, fun nu hnu => ?_⟩
  have F4 : (V.F4 cl).eval env = 0 := hF 3 (by show 3 < 6; norm_num)
  rw [ev_V4] at F4
  have q0 : env 7 ≠ 0 := by
    intro h; rw [h] at F4
    have : ((X.U cl).eval env) ^ 2 * ((X.D cl).eval env * X.c.eval env) ^ 2 = 0 := by linear_combination -F4
    exact mul_ne_zero (pow_ne_zero 2 U0) (pow_ne_zero 2 (mul_ne_zero D0 hc0)) this
  refine ⟨q0, u0, ?_⟩
  have W := unit_of hOk
  have K0 : ((x 0 ^ 3 : ℝ) : ℂ) ≠ 0 := by rw [KK]; exact pow_ne_zero 3 s0
  have hmu5 : (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).m5 / (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).m1 = ((x 0 ^ 3 : ℝ) : ℂ) * nu := hnu
  have r3m : ((smlP.rho3p x : ℝ) : ℂ) = 1 - ((x 1 : ℝ) : ℂ) * ((x 0 ^ 3 : ℝ) : ℂ) := by show ((1 - x 1 * x 0 ^ 3 : ℝ) : ℂ) = _; push_cast; ring
  have w1 := W.u1
  have w3 := W.u3
  have wc := W.com
  have q3m : (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).r3 = 1 - ((x 1 : ℝ) : ℂ) * ((x 0 ^ 3 : ℝ) : ℂ) := by rw [q3, ← r3e]; exact r3m
  rw [hmu5, q1, q3m, q12, q13] at w1
  rw [hmu5, q1, q13, q23, qf] at w3
  rw [q1, q3m] at wc
  have g2v : (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).x2 = (env 3)⁻¹ * (env 3)⁻¹ := by field_simp; linear_combination g2
  have a30 : -((smlC cl).Pp x (trV env) / ((smlP.rho3p x : ℝ) : ℂ)) ≠ 0 := by intro h; rw [h] at g3; simp at g3
  have g3v : (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).x3 = (-((smlC cl).Pp x (trV env) / ((smlP.rho3p x : ℝ) : ℂ)))⁻¹ * (-((smlC cl).Pp x (trV env) / ((smlP.rho3p x : ℝ) : ℂ)))⁻¹ := by
    have := eq_div_of_mul_eq (pow_ne_zero 2 a30) g3
    rw [this, one_div, pow_two, mul_inv]
  have x30 : (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).x3 ≠ 0 := by rw [g3v]; exact mul_ne_zero (inv_ne_zero a30) (inv_ne_zero a30)
  have G := x1_alg (r := ((x 0 ^ 3 : ℝ) : ℂ)) (mu := ((x 1 : ℝ) : ℂ)) (d1 := env 6) (d2 := env 7 * (env 5 * env 5 * env 5)) (d3 := env 8 * (env 5 * env 5)) (f := env 5 * env 5 * env 5) (nu := nu) K0 (by rw [← r3m]; exact r30) x30
    (mul_ne_zero q0 (mul_ne_zero (mul_ne_zero u0 u0) u0)) w1 w3 wc
  have X3 : ((bvOf p ((smlP.rho3p x : ℝ) : ℂ)).x3)⁻¹ = -((smlC cl).Pp x (trV env) / ((smlP.rho3p x : ℝ) : ℂ)) * -((smlC cl).Pp x (trV env) / ((smlP.rho3p x : ℝ) : ℂ)) := by rw [g3v, mul_inv, inv_inv]
  have E1 : env 8 * (env 5 * env 5) * (env 7 * (env 5 * env 5 * env 5))⁻¹ = env 8 * ((env 7)⁻¹ * (env 5)⁻¹) := by field_simp
  have E2 : env 5 * env 5 * env 5 * (env 7 * (env 5 * env 5 * env 5))⁻¹ = (env 7)⁻¹ := by field_simp
  rw [X3, E1, E2, ← r3m, g3v, g2v] at G
  unfold x1V
  rw [G]; ring

end

/-- the packed letters with `1 / q`, `1 / u` as numbers 9, 10 -/
def exV (B : Bx) (e : Nat → PM) : Nat → PM := fun i => cond (Nat.beq i 9) (rcpM B.w B.hq (e 7)) (cond (Nat.beq i 10) (rcpM B.w B.hq (e 5)) (e i))
/-- the packed letters of `Q2SM.smlC` -/
def trPV (B : Bx) (e : Nat → PM) : Nat → PM := fun i => cond (Nat.beq i 5) (evG B.w B.hq e V.u3) (cond (Nat.beq i 7) (evG B.w B.hq e (.mul V.q V.u3)) (cond (Nat.beq i 8) (evG B.w B.hq e (.mul V.k V.u2)) (e i)))

theorem hold_trV {B : Bx} {h : Nat → Int} {q : Nat → ℝ} {σ r : ℝ} (Q : Pt B h q σ r) {envP : Nat → PM} {env : Nat → ℂ} (H : ∀ i, Hold q (envP i) (env i)) : ∀ i, Hold q (trPV B envP i) (trV env i) := by
  intro i
  match i with
  | 0 => exact H 0
  | 1 => exact H 1
  | 2 => exact H 2
  | 3 => exact H 3
  | 4 => exact H 4
  | 5 => exact hold_ev Q.fr envP env H V.u3
  | 6 => exact H 6
  | 7 => exact hold_ev Q.fr envP env H (.mul V.q V.u3)
  | 8 => exact hold_ev Q.fr envP env H (.mul V.k V.u2)
  | n + 9 => have e1 : trPV B envP (n + 9) = envP (n + 9) := by
               unfold trPV
               rw [beqF (show n + 9 ≠ 5 by omega), beqF (show n + 9 ≠ 7 by omega), beqF (show n + 9 ≠ 8 by omega)]; rfl
             rw [e1]; exact H (n + 9)

/-- `1 / q`, `1 / u` at a point -/
def exE (env : ℕ → ℂ) : ℕ → ℂ := fun i => if i = 9 then (env 7)⁻¹ else if i = 10 then (env 5)⁻¹ else env i
theorem hold_exV {B : Bx} {h : Nat → Int} {q : Nat → ℝ} {σ r : ℝ} (Q : Pt B h q σ r) {envP : Nat → PM} {env : Nat → ℂ} (H : ∀ i, Hold q (envP i) (env i)) : ∀ i, Hold q (exV B envP i) (exE env i) := by
  intro i
  unfold exV exE
  by_cases h9 : i = 9
  · subst h9; exact hold_rcp Q.fr (H 7)
  · by_cases h10 : i = 10
    · subst h10; exact hold_rcp Q.fr (H 5)
    · rw [if_neg h9, if_neg h10, beqF h9, beqF h10]; exact H i

def zmV5 (c : ChG) (sg : Bool) (B : Bx) (e : Nat → PM) (R : Fl × Nat) : PM := zmV c sg B (trPV B e) R
theorem zmV5_sound (cl : Bool) (sg : Bool) (Cond : (Nat → ℝ) → Prop) : ZSound (smwC cl) 4 sg Cond (zmV5 (smlG cl) sg) zmK := by
  intro B h q x env envP h2 Q he henv hs R ok
  exact zm_sound (smlL cl) sg Cond B h q x (trV env) (trPV B envP) h2 Q he (hold_trV Q henv) (sol_trV hs) R ok

/-! ## the number that is real at a real mass, formula 5; no real mass on a box -/

/-- as `Q2SM.zmVT`, with `NN conj DD` as formula number 5 (copy S) -/
def zmVW (cl sg : Bool) (B : Bx) (e : Nat → PM) (R : Fl × Nat) : PM := cond (Nat.beq R.2 5 && sg) (evG B.w B.hq e (V.ZC cl)) (zmV5 (smlG cl) sg B e R)

theorem zc_realV {cl : Bool} {x : Nat → ℝ} {env : Nat → ℂ} (hs : SolGP (smwC cl) x env) (hR : RealB (blkGP (smwC cl) x env)) : ∃ s : ℝ, 0 ≤ s ∧ (V.ZC cl).eval env = ((s : ℝ) : ℂ) := by
  obtain ⟨hRel, him, hr5⟩ := hR
  have hb5 : (RCLOC.relabel12 (blkGP (smwC cl) x env)).bm5 ≠ 0 := by
    intro h0
    have h6 : (RCLOC.relabel12 (blkGP (smwC cl) x env)).r5 = 0 := by unfold RG.BK.r5; rw [h0, zero_div]; rfl
    rw [h6] at hr5; exact lt_irrefl _ hr5
  have N := (nu_valV hs hRel hb5).1
  have hm : (RCLOC.relabel12 (blkGP (smwC cl) x env)).bm5 / (RCLOC.relabel12 (blkGP (smwC cl) x env)).bm1 = (((RCLOC.relabel12 (blkGP (smwC cl) x env)).r5 : ℝ) : ℂ) := Complex.ext (by simp [RG.BK.r5]) (by simp [him])
  rw [hm] at N
  have K0 : 0 < x 0 ^ 3 := pow_pos hs.1.1 3
  refine ⟨(RCLOC.relabel12 (blkGP (smwC cl) x env)).r5 / x 0 ^ 3 * Complex.normSq ((V.DD cl).eval env), mul_nonneg (div_nonneg hr5.le K0.le) (Complex.normSq_nonneg _), ?_⟩
  show (V.NN cl).eval env * conj ((V.DD cl).eval env) = _
  have KC : ((x 0 ^ 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr K0.ne'
  have e : (V.NN cl).eval env = (((RCLOC.relabel12 (blkGP (smwC cl) x env)).r5 / x 0 ^ 3 : ℝ) : ℂ) * (V.DD cl).eval env := by
    rw [Complex.ofReal_div]; field_simp; linear_combination N
  rw [e, mul_assoc, Complex.mul_conj]; push_cast; ring

theorem zmW_sound (cl : Bool) (sg : Bool) (Cond : (Nat → ℝ) → Prop) : ZSound (smwC cl) 4 sg Cond (zmVW cl sg) zmK := by
  intro B h q x env envP h2 Q he henv hs R ok
  unfold zmVW
  cases hb : (Nat.beq R.2 5 && sg) with
  | false => exact zmV5_sound cl sg Cond B h q x env envP h2 Q he henv hs R ok
  | true =>
    rw [Bool.and_eq_true] at hb
    obtain ⟨-, rfl⟩ := hb
    refine ⟨(V.ZC cl).eval env, hold_ev Q.fr envP env henv (V.ZC cl), fun hR => ?_⟩
    obtain ⟨s, -, es⟩ := zc_realV hs hR
    rw [es]; exact Complex.ofReal_im s

/-- the box has no block with a real positive mass: `Re (u NN conj DD) > 0` with `Re u <= 0` (copy S) -/
def zdW (cl sg : Bool) (B : Bx) (e : Nat → PM) (u : Int × Int) : Bool := andB sg (andB (Int.ble' u.1 0) (rpB B.w ((opsW B).mul ((opsW B).cst u.1 u.2) ⟨evG B.w B.hq e (V.ZC cl), 0, 0⟩)))

theorem zdW_ok {cl sg : Bool} {x : Nat → ℝ} {env : Nat → ℂ} (hs : SolGP (smwC cl) x env) {B : Bx} {h : Nat → Int} {q : Nat → ℝ} (Q : Pt B h q (smlP.sigx x) 1) {envP : Nat → PM} (henv : ∀ i, Hold q (envP i) (env i)) (u : Int × Int)
    (ok : zdW cl sg B envP u = true) : ¬ RealB (sgB sg (blkGP (smwC cl) x env)) := by
  obtain ⟨hsg, ok0⟩ := andB_spec ok
  subst hsg
  obtain ⟨k1, k2⟩ := andB_spec ok0
  intro hR
  obtain ⟨s, s0, es⟩ := zc_realV hs hR
  have HO := opsR Q
  have h1 := rp_ok Q.fr Q.hσ Q.hr (HO.mul (HO.cst u.1 u.2) (wh_of (hold_ev Q.fr envP env henv (V.ZC cl)))) k2
  rw [es] at h1
  have h2 : (opsC.mul (opsC.cst u.1 u.2) ((s : ℝ) : ℂ)).re = ((u.1 : Int) : ℝ) / ((SC : Int) : ℝ) * s := by
    show (cval u.1 u.2 * ((s : ℝ) : ℂ)).re = _
    rw [Complex.re_mul_ofReal]; rfl
  rw [h2] at h1
  have h3 : ((u.1 : Int) : ℝ) ≤ 0 := by exact_mod_cast (Int.ble'_eq_true _ _).mp k1
  have h4 : ((u.1 : Int) : ℝ) / ((SC : Int) : ℝ) * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg h3 SC_pos.le) s0
  linarith

/-! ## the divided size rule with `nu` and `X1` given -/

section
variable {α β : Type}

/-- `(Q / 64) / r` with `X1` given -/
def szX (O : Ops α) (cj re : α → α) (i : Inp α) (mu nu X1 : α) : α :=
  let k := O.cst 1208925819614629174706176 0
  let k2 := O.cst 2417851639229258349412352 0
  let q4 := O.cst 302231454903657293676544 0
  let r := i.r2
  let km := O.sub k mu
  let s := O.add k2 (O.mul r km)
  let a := O.mul i.ia2 i.ia2
  let L1 := O.sub a mu
  let L := O.add k2 (O.mul r L1)
  let W1 := O.sub (O.sub (O.mul i.r3 a) mu) (O.mul (O.mul L (O.mul i.d13 i.d13)) (O.sub a (O.mul i.ie i.ie)))
  let T1 := O.add (O.add km i.r3) (O.mul s nu)
  let U1 := O.add km nu
  let l1 := O.add (re L1) (O.mul r (O.mul q4 (nnO O cj re L1)))
  let t2 := O.add (O.mul k2 T1) (O.mul r (O.mul T1 T1))
  let u1 := O.add U1 (O.mul r (O.mul q4 (O.mul U1 U1)))
  let w1 := O.add (O.mul k2 (re W1)) (O.mul r (nnO O cj re W1))
  let x1 := O.add (re X1) (O.mul r (O.mul q4 (nnO O cj re X1)))
  let x2 := O.add (O.mul k2 x1) (O.mul r (O.mul x1 x1))
  O.sub (cubO O r (odO O r l1 t2)) (odO O r (odO O r u1 (cubO O r w1)) x2)

theorem szX_rel {O : Ops α} {P : Ops β} {R : α → β → Prop} (H : OpsR O P R) {cj re : α → α} {cj' re' : β → β} (hc : ∀ {x : α} {x' : β}, R x x' → R (cj x) (cj' x')) (hr : ∀ {x : α} {x' : β}, R x x' → R (re x) (re' x'))
    {i : Inp α} {i' : Inp β} (hi : InpR R i i') {mu : α} {mu' : β} (hmu : R mu mu') {nu : α} {nu' : β} (hnu : R nu nu') {X : α} {X' : β} (X1 : R X X') : R (szX O cj re i mu nu X) (szX P cj' re' i' mu' nu' X') := by
  have k := H.cst 1208925819614629174706176 0
  have k2 := H.cst 2417851639229258349412352 0
  have q4 := H.cst 302231454903657293676544 0
  have r := hi.r2
  have km := H.sub k hmu
  have s := H.add k2 (H.mul r km)
  have a := H.mul hi.ia2 hi.ia2
  have L1 := H.sub a hmu
  have L := H.add k2 (H.mul r L1)
  have W1 := H.sub (H.sub (H.mul hi.r3 a) hmu) (H.mul (H.mul L (H.mul hi.d13 hi.d13)) (H.sub a (H.mul hi.ie hi.ie)))
  have T1 := H.add (H.add km hi.r3) (H.mul s hnu)
  have U1 := H.add km hnu
  have l1 := H.add (hr L1) (H.mul r (H.mul q4 (hr (H.mul L1 (hc L1)))))
  have t2 := H.add (H.mul k2 T1) (H.mul r (H.mul T1 T1))
  have u1 := H.add U1 (H.mul r (H.mul q4 (H.mul U1 U1)))
  have w1 := H.add (H.mul k2 (hr W1)) (H.mul r (hr (H.mul W1 (hc W1))))
  have x1 := H.add (hr X1) (H.mul r (H.mul q4 (hr (H.mul X1 (hc X1)))))
  have x2 := H.add (H.mul k2 x1) (H.mul r (H.mul x1 x1))
  exact H.sub (cubO_rel H r (odO_rel H r l1 t2)) (odO_rel H r (odO_rel H r u1 (cubO_rel H r w1)) x2)

end

theorem szX_eq {i : Inp ℂ} {A d1 d2 mu nu : ℂ} (e3 : i.ia2 = A⁻¹) (e5 : i.d12 = d1) (e6 : i.d13 = d2) : szX opsC (fun z => conj z) reC i mu nu (x1V A d1 d2 mu nu) = szD opsC (fun z => conj z) reC i mu nu := by
  have e : x1V A d1 d2 mu nu = opsC.add (opsC.add (opsC.sub (opsC.mul i.ia2 i.ia2) mu) (opsC.mul (opsC.sub (opsC.cst 1208925819614629174706176 0) (opsC.mul i.ia2 i.ia2)) (opsC.mul (opsC.mul i.d12 (opsC.inv i.d13)) (opsC.mul (opsC.mul i.d12 (opsC.inv i.d13)) (opsC.mul i.d12 (opsC.inv i.d13))))))
      (opsC.mul nu (opsC.mul (opsC.inv i.d13) (opsC.mul (opsC.inv i.d13) (opsC.inv i.d13)))) := by
    rw [e3, e5, e6]; show _ = A⁻¹ * A⁻¹ - mu + (cval 1208925819614629174706176 0 - A⁻¹ * A⁻¹) * (d1 * d2⁻¹ * (d1 * d2⁻¹ * (d1 * d2⁻¹))) + nu * (d2⁻¹ * (d2⁻¹ * d2⁻¹))
    rw [K1]; rfl
  rw [e]; rfl

def sizX (B : Bx) (i : Inp WV) (v1 vn vx : WV) (cc : Int) : Bool := andB (rpB B.w (szK (opsW B) i ((opsW B).mul i.r2 vn) cc)) (rpB B.w (szX (opsW B) cjW reW i v1 vn vx))

/-- **an accepted size test: the block has the size facts** (proof of `F2NG.size_blk`, f2CenRun1, with `szX`, `nu` and `X1` given) -/
theorem size_blkX {b : RG.BK} {r2 r3 : ℝ} {A Pp E S d1 d2 d3 : ℂ} (H : F2HD.ChD b r2 r3 A Pp E S d1 d2 d3) {B : Bx} {h : Nat → Int} {q : Nat → ℝ} {σ r : ℝ} (Q : Pt B h q σ r) {i : Inp WV} {a3 : ℂ}
    (hI : (RCLOC.relabel12 b).Rel → BlkIn σ r q i (RCLOC.relabel12 b) ((r3 : ℝ) : ℂ) A a3) {v1 : WV} {mu : ℝ} (hv1 : WH σ r q v1 ((mu : ℝ) : ℂ)) (hmu3 : r3 = 1 - mu * r2) {vn : WV} (hvn : (RCLOC.relabel12 b).Rel → (RCLOC.relabel12 b).bm5 ≠ 0 → ∀ μ : ℝ, (RCLOC.relabel12 b).bm5 / (RCLOC.relabel12 b).bm1 = ((μ : ℝ) : ℂ) → WH σ r q vn ((μ / r2 : ℝ) : ℂ)) {vx : WV}
    (hvx : (RCLOC.relabel12 b).Rel → (RCLOC.relabel12 b).bm5 ≠ 0 → ∀ μ : ℝ, (RCLOC.relabel12 b).bm5 / (RCLOC.relabel12 b).bm1 = ((μ : ℝ) : ℂ) → WH σ r q vx (x1V A d1 d2 ((mu : ℝ) : ℂ) ((μ / r2 : ℝ) : ℂ))) (cc : Int) {κ : ℚ} (hκ : (κ : ℝ) ≤ 1) (hc : ((cc : Int) : ℝ) / ((SC : Int) : ℝ) * (1 - (κ : ℝ)) ≤ (κ : ℝ))
    (ok : sizX B i v1 vn vx cc = true) : SizeOKb (κ : ℝ) b := by
  intro hR hIm hr5
  obtain ⟨hM, e1, e3⟩ := masses_of_chart H hR
  have hr3 : ((r3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr H.h3.ne'
  have hρ : b.rho2 ≠ 0 := by rw [H.rho]; exact one_div_ne_zero H.h2.ne'
  have hE3 : E ^ 3 - 1 ≠ 0 := by
    intro h0
    have h1 : b.k3 = 0 := by
      unfold RG.BK.k3
      have h2 : E ^ 3 = 1 := by linear_combination h0
      rw [H.d25, div_pow, h2]
      simp
    have h2 : b.bm3 = 0 := by unfold RG.BK.bm3; rw [h1, mul_zero]
    rw [e3] at h2
    exact mul_ne_zero hr3 hM h2
  obtain ⟨μ, hμ, hMq, hH, hK⟩ := dev_of_chart H hR hIm hr5 hE3
  have hRr := RCLOC.rel_relabel12 b hρ hR
  have I := hI hRr
  obtain ⟨p, hp, hpY⟩ : ∃ p : RG.GPt, p.1 = RCLOC.relabel12 b ∧ p.2.1 = p.1.Y1 :=
    ⟨(RCLOC.relabel12 b, (RCLOC.relabel12 b).Y1, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, 0, 0), rfl, rfl⟩
  have hi := I.inp p hp
  have hE0 := H.hE
  have f2 : (RCLOC.relabel12 b).rho2 = r2 := by show 1 / b.rho2 = r2; rw [H.rho, one_div_one_div]
  have f25 : (RCLOC.relabel12 b).d25 = E := by show 1 / b.d25 = E; rw [H.d25, one_div_one_div]
  have f12 : (RCLOC.relabel12 b).d12 = d1 := by show b.d12 / b.d25 = d1; rw [H.d12, H.d25]; field_simp
  have f13 : (RCLOC.relabel12 b).d13 = d2 := by show b.d23 / b.d25 = d2; rw [H.d23, H.d25]; field_simp
  have f23 : (RCLOC.relabel12 b).d23 = d3 := by show b.d13 / b.d25 = d3; rw [H.d13, H.d25]; field_simp
  have hb5 : (RCLOC.relabel12 b).bm5 ≠ 0 := by
    have h5 := RCLOC.relabel12_r5 b hρ hR
    intro h0
    have h6 : (RCLOC.relabel12 b).r5 = 0 := by unfold RG.BK.r5; rw [h0, zero_div]; rfl
    rw [h6] at h5
    have h7 : 0 < b.r5 / b.rho2 := div_pos hr5 (by rw [H.rho]; exact one_div_pos.mpr H.h2)
    linarith
  have hOk : (bvOf p ((r3 : ℝ) : ℂ)).Ok := by
    have k := blkH_of_rel hRr (((RCLOC.relabel12 b).rho2 : ℝ) : ℂ) ((r3 : ℝ) : ℂ) I.h2 I.h3 hb5 I.rho I.r30
    show BlkH ((p.1.rho2 : ℝ) : ℂ) ((r3 : ℝ) : ℂ) p.1.x2 p.1.x3 p.1.y2 p.1.y3 p.1.d25 p.1.d35 p.1.d12 p.1.d13 p.1.d23 p.1.bm1 p.1.bm5 p.2.1
    rw [hpY, hp]
    exact k
  have g2 : (bvOf p ((r3 : ℝ) : ℂ)).x2 * A ^ 2 = 1 := by show p.1.x2 * A ^ 2 = 1; rw [hp]; exact I.g2
  have g3 : (bvOf p ((r3 : ℝ) : ℂ)).x3 * a3 ^ 2 = 1 := by show p.1.x3 * a3 ^ 2 = 1; rw [hp]; exact I.g3
  have HO := opsR Q
  obtain ⟨ok2, ok3⟩ := andB_spec (show andB (rpB B.w (szK (opsW B) i ((opsW B).mul i.r2 vn) cc)) (rpB B.w (szX (opsW B) cjW reW i v1 vn vx)) = true from ok)
  -- the mass of body 5
  have hmu : p.1.bm5 / p.1.bm1 = ((μ : ℝ) : ℂ) := by
    have U := unit_of hOk
    have u1 : (p.1.bm1)⁻¹ = ((p.1.rho2 : ℝ) : ℂ) * p.1.d12 ^ 3 * (1 - p.1.x2) + ((r3 : ℝ) : ℂ) * p.1.d13 ^ 3 * (1 - p.1.x3) + p.1.bm5 / p.1.bm1 := U.u1
    have u2 : (p.1.bm1)⁻¹ * p.1.x2 = -(p.1.d12 ^ 3 * (1 - p.1.x2)) + ((r3 : ℝ) : ℂ) * p.1.d23 ^ 3 * (p.1.x2 - p.1.x3) + p.1.bm5 / p.1.bm1 * p.1.d25 ^ 3 * p.1.x2 := U.u2
    have u3 : 1 + ((p.1.rho2 : ℝ) : ℂ) * p.1.x2 + ((r3 : ℝ) : ℂ) * p.1.x3 = 0 := U.com
    have g2' : p.1.x2 * A ^ 2 = 1 := g2
    show p.1.bm5 / p.1.bm1 = ((μ : ℝ) : ℂ)
    rw [hp, f2, f12, f13] at u1
    rw [hp, f12, f23, f25] at u2
    rw [hp, f2] at u3
    rw [hp] at g2' ⊢
    rw [hMq]
    obtain ⟨a, ha⟩ : ∃ a : ℂ, a = (RCLOC.relabel12 b).x2 := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : ℂ, y = (RCLOC.relabel12 b).x3 := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m : ℂ, m = (RCLOC.relabel12 b).bm5 / (RCLOC.relabel12 b).bm1 := ⟨_, rfl⟩
    obtain ⟨la, hla⟩ : ∃ la : ℂ, la = ((RCLOC.relabel12 b).bm1)⁻¹ := ⟨_, rfl⟩
    rw [← ha, ← hy, ← hm, ← hla] at u1 u2
    rw [← ha, ← hy] at u3
    rw [← ha] at g2'
    rw [← hm]
    have hA2 : A ^ 2 ≠ 0 := pow_ne_zero 2 H.hA
    have ha0 : a ≠ 0 := by intro h0; rw [h0, zero_mul] at g2'; exact zero_ne_one g2'
    have h1A : 1 / A ^ 2 = a := by rw [eq_comm, eq_div_iff hA2]; exact g2'
    obtain ⟨N1, hN1⟩ : ∃ N1 : ℂ, N1 = (1 + (r3 : ℂ)) * d2 ^ 3 + (A ^ 2 - 1) * d1 ^ 3 - (A ^ 2 + (r2 : ℂ) + (r3 : ℂ)) * d3 ^ 3 := ⟨_, rfl⟩
    obtain ⟨N2, hN2⟩ : ∃ N2 : ℂ, N2 = d2 ^ 3 + (A ^ 2 - 1) * d1 ^ 3 := ⟨_, rfl⟩
    obtain ⟨D, hD⟩ : ∃ D : ℂ, D = E ^ 3 - 1 := ⟨_, rfl⟩
    have e4 : Mq r2 r3 A E d1 d2 d3 = N1 / D + (r2 : ℂ) * (a * (N2 / D)) := by unfold Mq; rw [h1A, ← hN1, ← hN2, ← hD]
    rw [← hD] at hE3
    have q1 : N1 / D * D = N1 := div_mul_cancel₀ _ hE3
    have q2 : N2 / D * D = N2 := div_mul_cancel₀ _ hE3
    apply mul_right_cancel₀ (mul_ne_zero hE3 ha0)
    rw [e4]
    have e5 : (N1 / D + (r2 : ℂ) * (a * (N2 / D))) * (D * a) = a * N1 + (r2 : ℂ) * a * a * N2 := by linear_combination a * q1 + (r2 : ℂ) * a * a * q2
    rw [e5, hN1, hN2, hD]
    linear_combination a * u1 - u2 + (d3 ^ 3 - a * d2 ^ 3) * u3 - (d1 ^ 3 - d3 ^ 3 + (r2 : ℂ) * a * d1 ^ 3) * g2'
  have hn1 := hvn hRr hb5 μ (by rw [← hp]; exact hmu)
  have hm0 := HO.mul hi.r2 hn1
  have ii : (inpC (bvOf p ((r3 : ℝ) : ℂ)) A a3).r2 = ((r2 : ℝ) : ℂ) := by show ((p.1.rho2 : ℝ) : ℂ) = _; rw [hp, f2]
  have hrm : opsC.mul (inpC (bvOf p ((r3 : ℝ) : ℂ)) A a3).r2 ((μ / r2 : ℝ) : ℂ) = ((μ : ℝ) : ℂ) := by
    rw [ii]; show ((r2 : ℝ) : ℂ) * ((μ / r2 : ℝ) : ℂ) = _
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ H.h2.ne']
  rw [hrm] at hm0
  have hm := hm0
  have i1 : (inpC (bvOf p ((r3 : ℝ) : ℂ)) A a3).r2 = ((r2 : ℝ) : ℂ) := by show ((p.1.rho2 : ℝ) : ℂ) = _; rw [hp, f2]
  have i4 : (inpC (bvOf p ((r3 : ℝ) : ℂ)) A a3).ie = E⁻¹ := by show (p.1.d25)⁻¹ = _; rw [hp, f25]
  have i5 : (inpC (bvOf p ((r3 : ℝ) : ℂ)) A a3).d12 = d1 := by show p.1.d12 = _; rw [hp, f12]
  have i6 : (inpC (bvOf p ((r3 : ℝ) : ℂ)) A a3).d13 = d2 := by show p.1.d13 = _; rw [hp, f13]
  have k1 := rp_ok Q.fr Q.hσ Q.hr (szK_rel HO hi hm cc) ok2
  have k2 := rp_ok Q.fr Q.hσ Q.hr (szX_rel HO (cj' := fun z => conj z) (re' := reC) (fun hx => wh_cj Q hx) (fun hx => wh_re hx) hi hv1 hn1 (hvx hRr hb5 μ (by rw [← hp]; exact hmu))) ok3
  have ex := szX_eq (i := inpC (bvOf p ((r3 : ℝ) : ℂ)) A a3) (A := A) (d1 := d1) (d2 := d2) (mu := ((mu : ℝ) : ℂ)) (nu := ((μ / r2 : ℝ) : ℂ)) rfl i5 i6
  rw [ex] at k2
  rw [szK_val i1 rfl cc, Complex.ofReal_re] at k1
  have i2 : (inpC (bvOf p ((r3 : ℝ) : ℂ)) A a3).r3 = ((1 - mu * r2 : ℝ) : ℂ) := by rw [← hmu3]; rfl
  have k2 := szD_pos i1 i2 rfl i4 i5 i6 H.h2 (nu := μ / r2) k2
  rw [← hmu3, mul_div_cancel₀ _ H.h2.ne', Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at k2
  have p2 := H.h2
  have p3 := H.h3
  have hU : 0 < 1 + (r2 + r3) + μ := by positivity
  have hT : 0 < r2 + r3 + r2 * r3 + (1 + (r2 + r3)) * μ := by positivity
  obtain ⟨l0, key⟩ := size_alg (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hT hU k2
  refine ⟨hH _ l0 le_rfl ?_, hK _ ?_⟩
  · have a1 : 1 + r2 + r3 + μ = 1 + (r2 + r3) + μ := by ring
    have a2 : r2 + r3 + r2 * r3 + (1 + r2 + r3) * μ = r2 + r3 + r2 * r3 + (1 + (r2 + r3)) * μ := by ring
    rw [a1, a2]
    exact key
  · have hs : 0 < 1 + (r2 + r3) := by positivity
    have c1 : (1 - (κ : ℝ)) * μ ≤ (1 - (κ : ℝ)) * (((cc : Int) : ℝ) / ((SC : Int) : ℝ) * (1 + (r2 + r3))) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have c2 := mul_le_mul_of_nonneg_right hc hs.le
    nlinarith


/-- `nu = Re (NN / DD)` -/
def nuV (cl : Bool) (B : Bx) (e : Nat → PM) : WV := reW ((opsW B).mul ⟨evG B.w B.hq e (V.NN cl), 0, 0⟩ ((opsW B).inv ⟨evG B.w B.hq e (V.DD cl), 0, 0⟩))
/-- `X1` without cancellation -/
def x1W (cl : Bool) (B : Bx) (e : Nat → PM) (i : Inp WV) (vn : WV) : WV :=
  let O := opsW B
  let a := O.mul i.ia2 i.ia2
  O.add (O.mul (O.sub (O.mul (O.add ⟨e 1, 0, 0⟩ a) (O.inv i.r3)) (O.mul ⟨evG B.w B.hq (exV B e) V.ZQ, 0, 0⟩ (O.sub a (O.mul i.ia3 i.ia3)))) (O.mul i.a3 i.a3)) (O.mul vn ⟨evG B.w B.hq (exV B e) V.IQ, 0, 0⟩)
/-- the size rule: body 5 has at most the share .2528 of the size (copy S) -/
def szW (cl sg : Bool) (B : Bx) (e : Nat → PM) : Bool := andB sg (andB (okM ((opsW B).inv ⟨evG B.w B.hq e (V.DD cl), 0, 0⟩).a) (sizX B (inpGW B (trPV B e) (smlG cl) sg) ⟨e 1, 0, 0⟩ (nuV cl B e) (x1W cl B e (inpGW B (trPV B e) (smlG cl) sg) (nuV cl B e)) 408979604775629049803099))

theorem szW_ok {cl sg : Bool} {x : Nat → ℝ} {env : Nat → ℂ} (hs : SolGP (smwC cl) x env) {B : Bx} {h : Nat → Int} {q : Nat → ℝ} (Q : Pt B h q (smlP.sigx x) 1) {envP : Nat → PM} (henv : ∀ i, Hold q (envP i) (env i))
    (ok : szW cl sg B envP = true) : SizeOKb (((2528 / 10000 : ℚ)) : ℝ) (sgB sg (blkGP (smwC cl) x env)) := by
  obtain ⟨hsg, ok0⟩ := andB_spec ok
  subst hsg
  obtain ⟨ok1, ok9⟩ := andB_spec ok0
  intro hR hIm hr5
  have hs' := sol_trV hs
  obtain ⟨K, hin⟩ := blk_facts (smlL cl) hs' true
  have hx3 : (blkGP (smlC cl) x (trV env)).x3 ≠ 0 := hR.2.2.2.2.2.2.1
  have H0 := chD_of_sol (smlC cl) hs' hx3
  have h1 : WH (smlP.sigx x) 1 q ⟨envP 1, 0, 0⟩ (((x 1 : ℝ)) : ℂ) := by
    have h3 := wh_of (σ := smlP.sigx x) (r := 1) (henv 1)
    rwa [hs.2.1 1 (by norm_num)] at h3
  have HO := opsR Q
  have hD := wh_of (σ := smlP.sigx x) (r := 1) (hold_ev Q.fr envP env henv (V.DD cl))
  have hN := wh_of (σ := smlP.sigx x) (r := 1) (hold_ev Q.fr envP env henv (V.NN cl))
  have D0 : (V.DD cl).eval env ≠ 0 := wh_ne Q hD ok1
  have K0 : 0 < x 0 ^ 3 := pow_pos hs.1.1 3
  have KC : ((x 0 ^ 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr K0.ne'
  have hvN : (RCLOC.relabel12 (blkGP (smwC cl) x env)).Rel → (RCLOC.relabel12 (blkGP (smwC cl) x env)).bm5 ≠ 0 → ∀ μ : ℝ, (RCLOC.relabel12 (blkGP (smwC cl) x env)).bm5 / (RCLOC.relabel12 (blkGP (smwC cl) x env)).bm1 = ((μ : ℝ) : ℂ) → WH (smlP.sigx x) 1 q (nuV cl B envP) ((μ / smlP.rho2p x : ℝ) : ℂ) := by
    intro hRr hb5 μ hμ
    have N := (nu_valV hs hRr hb5).1
    rw [hμ] at N
    have hv := wh_re (HO.mul hN (HO.inv hD))
    have e : reC (opsC.mul ((V.NN cl).eval env) (opsC.inv ((V.DD cl).eval env))) = ((μ / smlP.rho2p x : ℝ) : ℂ) := by
      have e1 : (V.NN cl).eval env * ((V.DD cl).eval env)⁻¹ = ((μ / x 0 ^ 3 : ℝ) : ℂ) := by
        rw [Complex.ofReal_div]; field_simp; linear_combination N
      show ((((V.NN cl).eval env * ((V.DD cl).eval env)⁻¹).re : ℝ) : ℂ) = _
      rw [e1, Complex.ofReal_re]; rfl
    rw [e] at hv; exact hv
  have hIn : (RCLOC.relabel12 (blkGP (smlC cl) x (trV env))).Rel → InpR (WH (smlP.sigx x) 1 q) (inpGW B (trPV B envP) (smlG cl) true) (inpGP (smlP.sigx x) 1 (trV env) (smlG cl) true) := fun _ => inpGW_rel Q (hold_trV Q henv) (smlG cl) true
  refine size_blkX H0 Q (i := inpGW B (trPV B envP) (smlG cl) true) (a3 := -((smlC cl).Pp x (trV env) / ((smlP.rho3p x : ℝ) : ℂ))) (fun hRr => ?_) h1 rfl (vn := nuV cl B envP) (fun hRr hb5 μ hμ => hvN hRr hb5 μ hμ)
    (vx := x1W cl B envP (inpGW B (trPV B envP) (smlG cl) true) (nuV cl B envP)) (fun hRr hb5 μ hμ => ?_) 408979604775629049803099 (κ := 2528 / 10000) (by norm_num) (by rw [eSC]; norm_num) ok9 hR hIm hr5
  · refine ⟨Complex.ofReal_ne_zero.mpr K.h2p.ne', Complex.ofReal_ne_zero.mpr K.h3p.ne', bm2_rel hRr, bm3_rel hRr K.com, K.g2, K.g3, fun p hp => ?_⟩
    have hi := inpGW_rel Q (hold_trV Q henv) (smlG cl) true
    rwa [hin p hp] at hi
  · have hi := inpGW_rel Q (hold_trV Q henv) (smlG cl) true
    obtain ⟨p, hp⟩ : ∃ p : RG.GPt, p.1 = RCLOC.relabel12 (blkGP (smlC cl) x (trV env)) := ⟨(_, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, 0, 0), rfl⟩
    rw [hin p hp] at hi
    have hn := hvN hRr hb5 μ hμ
    have hZ := wh_of (σ := smlP.sigx x) (r := 1) (hold_ev Q.fr (exV B envP) (exE env) (hold_exV Q henv) V.ZQ)
    have hI := wh_of (σ := smlP.sigx x) (r := 1) (hold_ev Q.fr (exV B envP) (exE env) (hold_exV Q henv) V.IQ)
    have a2h := HO.mul hi.ia2 hi.ia2
    have R := HO.add (HO.mul (HO.sub (HO.mul (HO.add h1 a2h) (HO.inv hi.r3)) (HO.mul hZ (HO.sub a2h (HO.mul hi.ia3 hi.ia3)))) (HO.mul hi.a3 hi.a3)) (HO.mul hn hI)
    have K0C : ((x 0 ^ 3 : ℝ) : ℂ) ≠ 0 := KC
    have hμ' : (RCLOC.relabel12 (blkGP (smwC cl) x env)).bm5 / (RCLOC.relabel12 (blkGP (smwC cl) x env)).bm1 = ((x 0 ^ 3 : ℝ) : ℂ) * ((μ / smlP.rho2p x : ℝ) : ℂ) := by
      rw [show (RCLOC.relabel12 (blkGP (smwC cl) x env)).bm5 / (RCLOC.relabel12 (blkGP (smwC cl) x env)).bm1 = ((μ : ℝ) : ℂ) from hμ, ← Complex.ofReal_mul]
      congr 1; show μ = x 0 ^ 3 * (μ / x 0 ^ 3); rw [mul_div_cancel₀ _ K0.ne']
    obtain ⟨-, -, G⟩ := (nu_valV hs hRr hb5).2 _ hμ'
    have eZ : V.ZQ.eval (exE env) = env 8 * ((env 7)⁻¹ * (env 5)⁻¹) * (env 8 * ((env 7)⁻¹ * (env 5)⁻¹)) * (env 8 * ((env 7)⁻¹ * (env 5)⁻¹)) := rfl
    have eI : V.IQ.eval (exE env) = (env 7)⁻¹ * (env 7)⁻¹ * (env 7)⁻¹ := rfl
    have key : x1V ((smlC cl).a2p x (trV env)) ((smlC cl).d12p x (trV env)) ((smlC cl).d13p x (trV env)) ((x 1 : ℝ) : ℂ) ((μ / smlP.rho2p x : ℝ) : ℂ) = opsC.add (opsC.mul (opsC.sub (opsC.mul (opsC.add ((x 1 : ℝ) : ℂ) (opsC.mul (inpC (bvOf p ((smlP.rho3p x : ℝ) : ℂ)) ((smlC cl).a2p x (trV env)) (-((smlC cl).Pp x (trV env) / ((smlP.rho3p x : ℝ) : ℂ)))).ia2 (inpC (bvOf p ((smlP.rho3p x : ℝ) : ℂ)) ((smlC cl).a2p x (trV env)) (-((smlC cl).Pp x (trV env) / ((smlP.rho3p x : ℝ) : ℂ)))).ia2)) (opsC.inv (inpC (bvOf p ((smlP.rho3p x : ℝ) : ℂ)) ((smlC cl).a2p x (trV env)) (-((smlC cl).Pp x (trV env) / ((smlP.rho3p x : ℝ) : ℂ)))).r3))
        (opsC.mul (V.ZQ.eval (exE env)) (opsC.sub (opsC.mul (inpC (bvOf p ((smlP.rho3p x : ℝ) : ℂ)) ((smlC cl).a2p x (trV env)) (-((smlC cl).Pp x (trV env) / ((smlP.rho3p x : ℝ) : ℂ)))).ia2 (inpC (bvOf p ((smlP.rho3p x : ℝ) : ℂ)) ((smlC cl).a2p x (trV env)) (-((smlC cl).Pp x (trV env) / ((smlP.rho3p x : ℝ) : ℂ)))).ia2) (opsC.mul (inpC (bvOf p ((smlP.rho3p x : ℝ) : ℂ)) ((smlC cl).a2p x (trV env)) (-((smlC cl).Pp x (trV env) / ((smlP.rho3p x : ℝ) : ℂ)))).ia3 (inpC (bvOf p ((smlP.rho3p x : ℝ) : ℂ)) ((smlC cl).a2p x (trV env)) (-((smlC cl).Pp x (trV env) / ((smlP.rho3p x : ℝ) : ℂ)))).ia3))))
        (opsC.mul (inpC (bvOf p ((smlP.rho3p x : ℝ) : ℂ)) ((smlC cl).a2p x (trV env)) (-((smlC cl).Pp x (trV env) / ((smlP.rho3p x : ℝ) : ℂ)))).a3 (inpC (bvOf p ((smlP.rho3p x : ℝ) : ℂ)) ((smlC cl).a2p x (trV env)) (-((smlC cl).Pp x (trV env) / ((smlP.rho3p x : ℝ) : ℂ)))).a3)) (opsC.mul ((μ / smlP.rho2p x : ℝ) : ℂ) (V.IQ.eval (exE env))) := by
      rw [eZ, eI]; exact G
    have R' := R
    rw [← key] at R'
    exact R'

end

end Q2SM

#print axioms Q2SM.nu_valV
#print axioms Q2SM.zmW_sound
#print axioms Q2SM.zdW_ok
#print axioms Q2SM.szW_ok

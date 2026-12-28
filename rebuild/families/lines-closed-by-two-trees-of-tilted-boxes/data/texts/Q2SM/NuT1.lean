import Q2SM.CloseT1

set_option autoImplicit false
set_option exponentiation.threshold 5000
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-!
# Q2SM.NuT1 (pmQ2cells1, 2026-12-24; INPUT 3, hD, chart sml from sigma = 0, letters with the cube root): **THE MASS OF BODY 5 WITHOUT POWERS OF `t` MULTIPLIED AND DIVIDED**

`nu = m5 / (m1 rho2') = NN / DD` with polynomials `NN`, `DD` in the letters of `Q2SM.smtC`. The five formulas of the edges multiply `t^(-9)` by `t^9`; over a box the radius of `t` then enters 18 times, here it does not enter at first order.
* `T.NN`, `T.DD`, `nu_alg`, **`nu_val`**: `NN rho2' = (m5 / m1) DD` at every solution with a relation block (copy S);
* `zmVU`, **`zmU_sound`** (`NN conj DD` is real at a real mass, formula number 5), `zdU`, **`zdU_ok`** (no real mass on the box);
* `sizN`, **`size_blkN`** (proof as `F2NG.size_blk`, f2CenRun1, with a given number `nu`), `szU`, **`szU_ok`**: the divided size rule with this `nu`.
Standard axioms only. -/

namespace Q2SM

open U0AN U0AN.G C14HD PHCR KGP1.PB RKOMX HA1.GK HA1.GK.TM2 L8B.F1.Iv RK1.F3 RT0A.P384 WDL1 C143L1 GBQ1E1C VCHD DHFL WT1L GPH1 WKL1 F2HD RCLOC.EdgeW WCC1 F2NG GPH1.D35Bridge Q2AF ComplexConjugate

noncomputable section

namespace T
def NN (cl : Bool) : CE := .add (.mul X.A2 (.mul X.c (.sub (.mul (.mul t9 (.mul (.mul q q) q)) (.sub (X.U2 cl) (X.V2 cl))) (.mul (.mul (.mul (.mul r r) r) B3) (.sub (X.U2 cl) (.mul X.A2 (X.V2 cl)))))))
  (.mul (.mul (.mul (.mul (.mul k k) k) t6) (.mul (.sub X.A2 X.o) (.add X.A2 X.ks))) (X.U2 cl))
def DD (cl : Bool) : CE := .mul (.sub X.o (.mul X.ks t9)) (.mul X.A2 (X.U2 cl))
def ZC (cl : Bool) : CE := .mul (NN cl) (.conj (DD cl))
end T

section
variable (env : ℕ → ℂ)
theorem ev_ks : X.ks.eval env = env 0 ^ 3 := by simp only [X.ks, X.s, CE.eval]; ring
theorem ev_NN (cl : Bool) : (T.NN cl).eval env = env 3 ^ 2 * (X.c.eval env * (env 4 ^ 9 * env 7 ^ 3 * (((X.U cl).eval env) ^ 2 - ((X.D cl).eval env * X.c.eval env) ^ 2) - env 8 ^ 3 * env 5 ^ 3 * (((X.U cl).eval env) ^ 2 - env 3 ^ 2 * ((X.D cl).eval env * X.c.eval env) ^ 2))) +
    env 6 ^ 3 * env 4 ^ 6 * ((env 3 ^ 2 - 1) * (env 3 ^ 2 + env 0 ^ 3)) * ((X.U cl).eval env) ^ 2 := by
  simp only [T.NN, T.t9, T.t6, T.t3, T.t, T.k, T.q, T.r, T.B3, T.B2, T.B, X.U2, X.V2, X.A2, X.A, X.o, CE.eval, ev_V, ev_ks, c1]; ring
theorem ev_DD (cl : Bool) : (T.DD cl).eval env = (1 - env 0 ^ 3 * env 4 ^ 9) * (env 3 ^ 2 * ((X.U cl).eval env) ^ 2) := by
  simp only [T.DD, T.t9, T.t6, T.t3, T.t, X.U2, X.A2, X.A, X.o, CE.eval, ev_ks, c1]; ring
end

/-- the mass equation (formula 4 of the edges) in the letters with the cube root -/
theorem nu_alg {K c A U D t k q r B μ s x2 x3 : ℂ} (hK : K = s ^ 3) (s0 : s ≠ 0) (t0 : t ≠ 0) (A0 : A ≠ 0) (U0 : U ≠ 0) (D0 : D ≠ 0) (c0 : c ≠ 0) (h2 : x2 * A ^ 2 = 1) (h3 : x3 * (-(U * D⁻¹ * c⁻¹)) ^ 2 = 1)
    (h : K * ((k * t⁻¹) ^ 3 * (1 - x2)) + c * (q ^ 3 * (1 - x3)) - (c * ((r * (B * (t⁻¹) ^ 3)) ^ 3 * (x2 - x3)) - (k * t⁻¹) ^ 3 * (1 - x2)) * (A * A) = μ * (((s * t ^ 3)⁻¹) ^ 3 - 1)) :
    (A ^ 2 * (c * (t ^ 9 * q ^ 3 * (U ^ 2 - (D * c) ^ 2) - r ^ 3 * B ^ 3 * (U ^ 2 - A ^ 2 * (D * c) ^ 2))) + k ^ 3 * t ^ 6 * ((A ^ 2 - 1) * (A ^ 2 + K)) * U ^ 2) * K = μ * ((1 - K * t ^ 9) * (A ^ 2 * U ^ 2)) := by
  have e2 : x2 = 1 / A ^ 2 := by rw [eq_div_iff (pow_ne_zero 2 A0)]; exact h2
  have e3 : x3 = (D * c) ^ 2 / U ^ 2 := by
    have n : (-(U * D⁻¹ * c⁻¹)) ^ 2 ≠ 0 := pow_ne_zero 2 (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero U0 (inv_ne_zero D0)) (inv_ne_zero c0)))
    have : x3 = 1 / (-(U * D⁻¹ * c⁻¹)) ^ 2 := by rw [eq_div_iff n]; exact h3
    rw [this]; field_simp
  subst hK
  rw [e2, e3] at h
  have e : (A ^ 2 * (c * (t ^ 9 * q ^ 3 * (U ^ 2 - (D * c) ^ 2) - r ^ 3 * B ^ 3 * (U ^ 2 - A ^ 2 * (D * c) ^ 2))) + k ^ 3 * t ^ 6 * ((A ^ 2 - 1) * (A ^ 2 + s ^ 3)) * U ^ 2) * s ^ 3 - μ * ((1 - s ^ 3 * t ^ 9) * (A ^ 2 * U ^ 2)) =
      s ^ 3 * t ^ 9 * A ^ 2 * U ^ 2 * ((s ^ 3 * ((k * t⁻¹) ^ 3 * (1 - 1 / A ^ 2)) + c * (q ^ 3 * (1 - (D * c) ^ 2 / U ^ 2)) - (c * ((r * (B * (t⁻¹) ^ 3)) ^ 3 * (1 / A ^ 2 - (D * c) ^ 2 / U ^ 2)) - (k * t⁻¹) ^ 3 * (1 - 1 / A ^ 2)) * (A * A)) - μ * (((s * t ^ 3)⁻¹) ^ 3 - 1)) := by
    field_simp; ring
  have : (A ^ 2 * (c * (t ^ 9 * q ^ 3 * (U ^ 2 - (D * c) ^ 2) - r ^ 3 * B ^ 3 * (U ^ 2 - A ^ 2 * (D * c) ^ 2))) + k ^ 3 * t ^ 6 * ((A ^ 2 - 1) * (A ^ 2 + s ^ 3)) * U ^ 2) * s ^ 3 - μ * ((1 - s ^ 3 * t ^ 9) * (A ^ 2 * U ^ 2)) = 0 := by rw [e, h, sub_self, mul_zero]
  exact sub_eq_zero.mp this

section
variable {cl : Bool} {x : Nat → ℝ} {env : Nat → ℂ}

/-- **`NN rho2' = (m5 / m1) DD`** at a solution whose block (copy S) has the relations and a mass of body 5 -/
theorem nu_val (hs : SolGP (smtC cl) x env) (hRel : (RCLOC.relabel12 (blkGP (smtC cl) x env)).Rel) (hb5 : (RCLOC.relabel12 (blkGP (smtC cl) x env)).bm5 ≠ 0) :
    (T.NN cl).eval env * ((x 0 ^ 3 : ℝ) : ℂ) = (RCLOC.relabel12 (blkGP (smtC cl) x env)).bm5 / (RCLOC.relabel12 (blkGP (smtC cl) x env)).bm1 * (T.DD cl).eval env := by
  have hs' := sol_tr hs
  rw [blk_tr] at hRel hb5 ⊢
  obtain ⟨K, hin⟩ := blk_facts (smlL cl) hs' true
  have K : BlkG (smlC cl).cls (RCLOC.relabel12 (blkGP (smlC cl) x (trE env))) (smlP.rho3p x) (smlP.tauOf x) ((smlC cl).a2p x (trE env)) (-((smlC cl).Pp x (trE env) / ((smlP.rho3p x : ℝ) : ℂ))) := K
  obtain ⟨p, hp, hpY⟩ : ∃ p : RG.GPt, p.1 = RCLOC.relabel12 (blkGP (smlC cl) x (trE env)) ∧ p.2.1 = p.1.Y1 :=
    ⟨(RCLOC.relabel12 (blkGP (smlC cl) x (trE env)), (RCLOC.relabel12 (blkGP (smlC cl) x (trE env))).Y1, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, 0, 0), rfl, rfl⟩
  have hin' := hin p hp
  rw [← hp] at K hRel hb5 ⊢
  have r20 : ((p.1.rho2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr K.h2p.ne'
  have r30 : ((smlP.rho3p x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr K.h3p.ne'
  have hOk : (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).Ok := by
    have k := blkH_of_rel hRel ((p.1.rho2 : ℝ) : ℂ) ((smlP.rho3p x : ℝ) : ℂ) (bm2_rel hRel) (bm3_rel hRel K.com) hb5 r20 r30
    show BlkH ((p.1.rho2 : ℝ) : ℂ) ((smlP.rho3p x : ℝ) : ℂ) p.1.x2 p.1.x3 p.1.y2 p.1.y3 p.1.d25 p.1.d35 p.1.d12 p.1.d13 p.1.d23 p.1.bm1 p.1.bm5 p.2.1
    rw [hpY]
    exact k
  have g2 : (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).x2 * (smlC cl).a2p x (trE env) ^ 2 = 1 := K.g2
  have g3 : (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).x3 * (-((smlC cl).Pp x (trE env) / ((smlP.rho3p x : ℝ) : ℂ))) ^ 2 = 1 := K.g3
  have N := nm_val (unit_of hOk) g2 g3 4
  obtain ⟨hd, he, hF, hX, hA, hE, hS⟩ := hs
  have h0 : env 3 * (env 4 * env 4 * env 4) ≠ 0 := ne_of_conj hX
  have A0 : env 3 ≠ 0 := left_ne_zero_of_mul h0
  have t0 : env 4 ≠ 0 := by intro h; apply h0; rw [h]; ring
  have s0 : env 0 ≠ 0 := by rw [he 0 (by norm_num)]; exact Complex.ofReal_ne_zero.mpr hd.1.ne'
  obtain ⟨hc, -, hK, -, -⟩ := par_env he
  have hc0 : X.c.eval env ≠ 0 := by rw [hc]; exact Complex.ofReal_ne_zero.mpr hd.2.ne'
  have D0 := D_ne he cl
  have P0 : (smlC cl).Pp x (trE env) ≠ 0 := by intro h; rw [h] at g3; simp at g3
  have U0 : (X.U cl).eval env ≠ 0 := by
    intro h; apply P0; show (X.U cl).eval (trE env) * ((X.D cl).eval (trE env))⁻¹ = 0; rw [tr_U, h, zero_mul]
  have q1 : (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).r2 = ((x 0 ^ 3 : ℝ) : ℂ) := by
    have := congrArg Inp.r2 hin'
    have e : (inpGP (smlP.sigx x) 1 (trE env) (smlG cl) true).r2 = ((x 0 ^ 3 : ℝ) : ℂ) := by
      show scl (smlP.sigx x) 1 12 0 * opsC.cst 1208925819614629174706176 0 = _
      have h12 : (smlP.sigx x) ^ 12 = x 0 ^ 3 := by rw [show 12 = 4 * 3 from rfl, pow_mul, sig4 x hd]
      show scl (smlP.sigx x) 1 12 0 * cval 1208925819614629174706176 0 = _
      rw [c1, mul_one]; unfold scl
      rw [show (12 : ℤ) = ((12 : ℕ) : ℤ) from rfl, zpow_natCast, h12]; simp
    rw [e] at this; exact this.symm
  have q3 : (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).r3 = X.c.eval env := by rw [hc]; rfl
  have qe : (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).e = (env 0 * env 4 ^ 3)⁻¹ := by
    have := congrArg Inp.ie hin'
    have e : (inpGP (smlP.sigx x) 1 (trE env) (smlG cl) true).ie = env 0 * env 4 ^ 3 := by
      show scl (smlP.sigx x) 1 4 0 * (env 4 * env 4 * env 4) = _
      have : scl (smlP.sigx x) 1 4 0 = env 0 := by
        rw [he 0 (by norm_num)]; unfold scl
        rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast, sig4 x hd]; simp
      rw [this]; ring
    rw [e] at this
    have h9 : env 0 * env 4 ^ 3 = ((bvOf p ((smlP.rho3p x : ℝ) : ℂ)).e)⁻¹ := this
    rw [h9, inv_inv]
  have q12 : (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).d12 = env 6 * (env 4)⁻¹ := (congrArg Inp.d12 hin').symm
  have q13 : (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).d13 = env 7 := (congrArg Inp.d13 hin').symm
  have q23 : (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).d23 = env 8 * (env 5 * ((env 4)⁻¹) ^ 3) := by
    have : (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).d23 = env 8 * (env 5 * ((env 4)⁻¹ * (env 4)⁻¹ * (env 4)⁻¹)) := (congrArg Inp.d23 hin').symm
    rw [this]; ring
  have N' : (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).r2 * ((bvOf p ((smlP.rho3p x : ℝ) : ℂ)).d12 * (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).d12 * (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).d12 * (1 - (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).x2)) +
      (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).r3 * ((bvOf p ((smlP.rho3p x : ℝ) : ℂ)).d13 * (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).d13 * (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).d13 * (1 - (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).x3)) -
      ((bvOf p ((smlP.rho3p x : ℝ) : ℂ)).r3 * ((bvOf p ((smlP.rho3p x : ℝ) : ℂ)).d23 * (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).d23 * (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).d23 * ((bvOf p ((smlP.rho3p x : ℝ) : ℂ)).x2 - (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).x3)) -
        (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).d12 * (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).d12 * (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).d12 * (1 - (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).x2)) * ((smlC cl).a2p x (trE env) * (smlC cl).a2p x (trE env)) =
      p.1.bm5 / p.1.bm1 * ((bvOf p ((smlP.rho3p x : ℝ) : ℂ)).e * (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).e * (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).e - 1) := by
    have N1 := N
    simp only [nmN, nmD, opsC, edC, K1] at N1
    exact N1
  rw [q1, q3, qe, q12, q13, q23] at N'
  have a2e : (smlC cl).a2p x (trE env) = env 3 := rfl
  have Pe : (smlC cl).Pp x (trE env) = (X.U cl).eval env * ((X.D cl).eval env)⁻¹ := by show (X.U cl).eval (trE env) * ((X.D cl).eval (trE env))⁻¹ = _; rw [tr_U, tr_D]
  have r3e : ((smlP.rho3p x : ℝ) : ℂ) = X.c.eval env := by rw [hc]; rfl
  rw [a2e] at N' g2
  have g3' : (bvOf p ((smlP.rho3p x : ℝ) : ℂ)).x3 * (-((X.U cl).eval env * ((X.D cl).eval env)⁻¹ * (X.c.eval env)⁻¹)) ^ 2 = 1 := by
    have h := g3
    rw [Pe] at h
    rw [show (X.U cl).eval env * ((X.D cl).eval env)⁻¹ * (X.c.eval env)⁻¹ = (X.U cl).eval env * ((X.D cl).eval env)⁻¹ / ((smlP.rho3p x : ℝ) : ℂ) by rw [r3e, div_eq_mul_inv]]
    exact h
  have KK : ((x 0 ^ 3 : ℝ) : ℂ) = env 0 ^ 3 := hK.symm
  have R := nu_alg (K := ((x 0 ^ 3 : ℝ) : ℂ)) (c := X.c.eval env) (A := env 3) (U := (X.U cl).eval env) (D := (X.D cl).eval env) (t := env 4) (k := env 6) (q := env 7) (r := env 8) (B := env 5) (μ := p.1.bm5 / p.1.bm1) (s := env 0) KK s0 t0 A0 U0 D0 hc0 g2 g3' (by linear_combination N')
  rw [ev_NN, ev_DD, ← KK]; exact R

end

/-! ## the number that is real at a real mass, formula 5; no real mass on a box -/

/-- as `Q2SM.zmVT`, with `NN conj DD` as formula number 5 (copy S) -/
def zmVU (cl sg : Bool) (B : Bx) (e : Nat → PM) (R : Fl × Nat) : PM := cond (Nat.beq R.2 5 && sg) (evG B.w B.hq e (T.ZC cl)) (zmVT (smlG cl) sg B e R)

theorem zc_real {cl : Bool} {x : Nat → ℝ} {env : Nat → ℂ} (hs : SolGP (smtC cl) x env) (hR : RealB (blkGP (smtC cl) x env)) : ∃ s : ℝ, 0 ≤ s ∧ (T.ZC cl).eval env = ((s : ℝ) : ℂ) := by
  obtain ⟨hRel, him, hr5⟩ := hR
  have hb5 : (RCLOC.relabel12 (blkGP (smtC cl) x env)).bm5 ≠ 0 := by
    intro h0
    have h6 : (RCLOC.relabel12 (blkGP (smtC cl) x env)).r5 = 0 := by unfold RG.BK.r5; rw [h0, zero_div]; rfl
    rw [h6] at hr5; exact lt_irrefl _ hr5
  have N := nu_val hs hRel hb5
  have hm : (RCLOC.relabel12 (blkGP (smtC cl) x env)).bm5 / (RCLOC.relabel12 (blkGP (smtC cl) x env)).bm1 = (((RCLOC.relabel12 (blkGP (smtC cl) x env)).r5 : ℝ) : ℂ) := Complex.ext (by simp [RG.BK.r5]) (by simp [him])
  rw [hm] at N
  have K0 : 0 < x 0 ^ 3 := pow_pos hs.1.1 3
  refine ⟨(RCLOC.relabel12 (blkGP (smtC cl) x env)).r5 / x 0 ^ 3 * Complex.normSq ((T.DD cl).eval env), mul_nonneg (div_nonneg hr5.le K0.le) (Complex.normSq_nonneg _), ?_⟩
  show (T.NN cl).eval env * conj ((T.DD cl).eval env) = _
  have KC : ((x 0 ^ 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr K0.ne'
  have e : (T.NN cl).eval env = (((RCLOC.relabel12 (blkGP (smtC cl) x env)).r5 / x 0 ^ 3 : ℝ) : ℂ) * (T.DD cl).eval env := by
    rw [Complex.ofReal_div]; field_simp; linear_combination N
  rw [e, mul_assoc, Complex.mul_conj]; push_cast; ring

theorem zmU_sound (cl : Bool) (sg : Bool) (Cond : (Nat → ℝ) → Prop) : ZSound (smtC cl) 4 sg Cond (zmVU cl sg) zmK := by
  intro B h q x env envP h2 Q he henv hs R ok
  unfold zmVU
  cases hb : (Nat.beq R.2 5 && sg) with
  | false => exact zmT_sound cl sg Cond B h q x env envP h2 Q he henv hs R ok
  | true =>
    rw [Bool.and_eq_true] at hb
    obtain ⟨-, rfl⟩ := hb
    refine ⟨(T.ZC cl).eval env, hold_ev Q.fr envP env henv (T.ZC cl), fun hR => ?_⟩
    obtain ⟨s, -, es⟩ := zc_real hs hR
    rw [es]; exact Complex.ofReal_im s

/-- the box has no block with a real positive mass: `Re (u NN conj DD) > 0` with `Re u <= 0` (copy S) -/
def zdU (cl sg : Bool) (B : Bx) (e : Nat → PM) (u : Int × Int) : Bool := andB sg (andB (Int.ble' u.1 0) (rpB B.w ((opsW B).mul ((opsW B).cst u.1 u.2) ⟨evG B.w B.hq e (T.ZC cl), 0, 0⟩)))

theorem zdU_ok {cl sg : Bool} {x : Nat → ℝ} {env : Nat → ℂ} (hs : SolGP (smtC cl) x env) {B : Bx} {h : Nat → Int} {q : Nat → ℝ} (Q : Pt B h q (smlP.sigx x) 1) {envP : Nat → PM} (henv : ∀ i, Hold q (envP i) (env i)) (u : Int × Int)
    (ok : zdU cl sg B envP u = true) : ¬ RealB (sgB sg (blkGP (smtC cl) x env)) := by
  obtain ⟨hsg, ok0⟩ := andB_spec ok
  subst hsg
  obtain ⟨k1, k2⟩ := andB_spec ok0
  intro hR
  obtain ⟨s, s0, es⟩ := zc_real hs hR
  have HO := opsR Q
  have h1 := rp_ok Q.fr Q.hσ Q.hr (HO.mul (HO.cst u.1 u.2) (wh_of (hold_ev Q.fr envP env henv (T.ZC cl)))) k2
  rw [es] at h1
  have h2 : (opsC.mul (opsC.cst u.1 u.2) ((s : ℝ) : ℂ)).re = ((u.1 : Int) : ℝ) / ((SC : Int) : ℝ) * s := by
    show (cval u.1 u.2 * ((s : ℝ) : ℂ)).re = _
    rw [Complex.re_mul_ofReal]; rfl
  rw [h2] at h1
  have h3 : ((u.1 : Int) : ℝ) ≤ 0 := by exact_mod_cast (Int.ble'_eq_true _ _).mp k1
  have h4 : ((u.1 : Int) : ℝ) / ((SC : Int) : ℝ) * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg h3 SC_pos.le) s0
  linarith

/-! ## the divided size rule with a given number `nu` -/

def sizN (B : Bx) (i : Inp WV) (v1 vn : WV) (cc : Int) : Bool := andB (rpB B.w (szK (opsW B) i ((opsW B).mul i.r2 vn) cc)) (rpB B.w (szD (opsW B) cjW reW i v1 vn))

/-- **an accepted size test: the block has the size facts** (proof of `F2NG.size_blk`, f2CenRun1, with `szD` and `nu` given) -/
theorem size_blkN {b : RG.BK} {r2 r3 : ℝ} {A Pp E S d1 d2 d3 : ℂ} (H : F2HD.ChD b r2 r3 A Pp E S d1 d2 d3) {B : Bx} {h : Nat → Int} {q : Nat → ℝ} {σ r : ℝ} (Q : Pt B h q σ r) {i : Inp WV} {a3 : ℂ}
    (hI : (RCLOC.relabel12 b).Rel → BlkIn σ r q i (RCLOC.relabel12 b) ((r3 : ℝ) : ℂ) A a3) {v1 : WV} {mu : ℝ} (hv1 : WH σ r q v1 ((mu : ℝ) : ℂ)) (hmu3 : r3 = 1 - mu * r2) {vn : WV} (hvn : (RCLOC.relabel12 b).Rel → (RCLOC.relabel12 b).bm5 ≠ 0 → ∀ μ : ℝ, (RCLOC.relabel12 b).bm5 / (RCLOC.relabel12 b).bm1 = ((μ : ℝ) : ℂ) → WH σ r q vn ((μ / r2 : ℝ) : ℂ)) (cc : Int) {κ : ℚ} (hκ : (κ : ℝ) ≤ 1) (hc : ((cc : Int) : ℝ) / ((SC : Int) : ℝ) * (1 - (κ : ℝ)) ≤ (κ : ℝ))
    (ok : sizN B i v1 vn cc = true) : SizeOKb (κ : ℝ) b := by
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
  obtain ⟨ok2, ok3⟩ := andB_spec (show andB (rpB B.w (szK (opsW B) i ((opsW B).mul i.r2 vn) cc)) (rpB B.w (szD (opsW B) cjW reW i v1 vn)) = true from ok)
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
  have k2 := rp_ok Q.fr Q.hσ Q.hr (szD_rel HO (cj' := fun z => conj z) (re' := reC) (fun hx => wh_cj Q hx) (fun hx => wh_re hx) hi hv1 hn1) ok3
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
def nuW (cl : Bool) (B : Bx) (e : Nat → PM) : WV := reW ((opsW B).mul ⟨evG B.w B.hq e (T.NN cl), 0, 0⟩ ((opsW B).inv ⟨evG B.w B.hq e (T.DD cl), 0, 0⟩))
/-- the size rule: body 5 has at most the share .2528 of the size (copy S) -/
def szU (cl sg : Bool) (B : Bx) (e : Nat → PM) : Bool := andB sg (andB (okM ((opsW B).inv ⟨evG B.w B.hq e (T.DD cl), 0, 0⟩).a) (sizN B (inpGW B (trP B e) (smlG cl) sg) ⟨e 1, 0, 0⟩ (nuW cl B e) 408979604775629049803099))

theorem szU_ok {cl sg : Bool} {x : Nat → ℝ} {env : Nat → ℂ} (hs : SolGP (smtC cl) x env) {B : Bx} {h : Nat → Int} {q : Nat → ℝ} (Q : Pt B h q (smlP.sigx x) 1) {envP : Nat → PM} (henv : ∀ i, Hold q (envP i) (env i))
    (ok : szU cl sg B envP = true) : SizeOKb (((2528 / 10000 : ℚ)) : ℝ) (sgB sg (blkGP (smtC cl) x env)) := by
  obtain ⟨hsg, ok0⟩ := andB_spec ok
  subst hsg
  obtain ⟨ok1, ok9⟩ := andB_spec ok0
  intro hR hIm hr5
  have hs' := sol_tr hs
  obtain ⟨K, hin⟩ := blk_facts (smlL cl) hs' true
  have hx3 : (blkGP (smlC cl) x (trE env)).x3 ≠ 0 := hR.2.2.2.2.2.2.1
  have H0 := chD_of_sol (smlC cl) hs' hx3
  have h1 : WH (smlP.sigx x) 1 q ⟨envP 1, 0, 0⟩ (((x 1 : ℝ)) : ℂ) := by
    have h3 := wh_of (σ := smlP.sigx x) (r := 1) (henv 1)
    rwa [hs.2.1 1 (by norm_num)] at h3
  have HO := opsR Q
  have hD := wh_of (σ := smlP.sigx x) (r := 1) (hold_ev Q.fr envP env henv (T.DD cl))
  have hN := wh_of (σ := smlP.sigx x) (r := 1) (hold_ev Q.fr envP env henv (T.NN cl))
  have D0 : (T.DD cl).eval env ≠ 0 := wh_ne Q hD ok1
  have K0 : 0 < x 0 ^ 3 := pow_pos hs.1.1 3
  have KC : ((x 0 ^ 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr K0.ne'
  refine size_blkN H0 Q (i := inpGW B (trP B envP) (smlG cl) true) (a3 := -((smlC cl).Pp x (trE env) / ((smlP.rho3p x : ℝ) : ℂ))) (fun hRr => ?_) h1 rfl (vn := nuW cl B envP) (fun hRr hb5 μ hμ => ?_) 408979604775629049803099 (κ := 2528 / 10000) (by norm_num) (by rw [eSC]; norm_num) ok9 hR hIm hr5
  · refine ⟨Complex.ofReal_ne_zero.mpr K.h2p.ne', Complex.ofReal_ne_zero.mpr K.h3p.ne', bm2_rel hRr, bm3_rel hRr K.com, K.g2, K.g3, fun p hp => ?_⟩
    have hi := inpGW_rel Q (hold_tr Q henv) (smlG cl) true
    rwa [hin p hp] at hi
  · have N := nu_val hs hRr hb5
    rw [show (RCLOC.relabel12 (blkGP (smtC cl) x env)).bm5 / (RCLOC.relabel12 (blkGP (smtC cl) x env)).bm1 = ((μ : ℝ) : ℂ) from hμ] at N
    have hv := wh_re (HO.mul hN (HO.inv hD))
    have e : reC (opsC.mul ((T.NN cl).eval env) (opsC.inv ((T.DD cl).eval env))) = ((μ / smlP.rho2p x : ℝ) : ℂ) := by
      have e1 : (T.NN cl).eval env * ((T.DD cl).eval env)⁻¹ = ((μ / x 0 ^ 3 : ℝ) : ℂ) := by
        rw [Complex.ofReal_div]; field_simp; linear_combination N
      show ((((T.NN cl).eval env * ((T.DD cl).eval env)⁻¹).re : ℝ) : ℂ) = _
      rw [e1, Complex.ofReal_re]; rfl
    rw [e] at hv; exact hv

end

end Q2SM

#print axioms Q2SM.nu_val
#print axioms Q2SM.zmU_sound
#print axioms Q2SM.zdU_ok
#print axioms Q2SM.szU_ok

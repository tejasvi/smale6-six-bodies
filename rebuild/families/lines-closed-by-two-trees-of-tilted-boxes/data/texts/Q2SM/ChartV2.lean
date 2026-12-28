import Q2SM.ChartV1

set_option autoImplicit false
set_option exponentiation.threshold 5000
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-!
# Q2SM.ChartV2 (pmQ2cells1, 2026-12-24; INPUT 3, hD, chart sml from sigma = 0): **THE CHART OBJECT AND THE LINK TO THE BLOCKS OF THE FINER SET**

* `ev_F1` .. : values of the six expressions;  **`smlC cl : WT1L.MixChartGP smlP`** (`cl = true`: class 2, `false`: class 1), `smlG`, **`smlL : F2NG.ChLG (smlC cl) (smlG cl)`**;
* **`point_ok`**: a block of `Q2SM.GSet` is `blkGP (smlC cl)` at a point where the six equations hold.  Standard axioms only. -/

namespace Q2SM

open U0AN U0AN.G C14HD PHCR KGP1.PB RKOMX HA1.GK HA1.GK.TM2 L8B.F1.Iv RK1.F3 RT0A.P384 WDL1 C143L1 GBQ1E1C VCHD DHFL WT1L GPH1 WKL1 F2HD RCLOC.EdgeW WCC1 F2NG GPH1.D35Bridge

noncomputable section

/-! ## values -/

section
variable (env : ℕ → ℂ)

theorem ev_c : X.c.eval env = 1 - env 1 * env 0 ^ 3 := by simp only [X.c, X.o, X.ks, X.mu, X.s, CE.eval, c1]; ring
theorem ev_tau : X.tau.eval env = 1 - env 2 * env 0 ^ 3 := by simp only [X.tau, X.le, X.o, X.ks, X.lam, X.s, CE.eval, c1]; ring
theorem ev_Np : X.Np.eval env = 1 + Complex.I * (1 - env 2 * env 0 ^ 3) := by simp only [X.Np, X.le, X.ks, X.lam, X.s, CE.eval, c11, cI]; ring
theorem ev_Dm : X.Dm.eval env = 1 - Complex.I * (1 - env 2 * env 0 ^ 3) := by simp only [X.Dm, X.le, X.ks, X.lam, X.s, CE.eval, c1m, cI]; ring
theorem ev_Ut : (X.U true).eval env = X.Np.eval env * (1 + env 0 ^ 3 * env 3) := by simp only [X.U, cond_true, X.e, X.o, X.ks, X.A, X.s, CE.eval, c1]; ring
theorem ev_Uf : (X.U false).eval env = X.Dm.eval env + env 0 ^ 3 * env 3 * X.Np.eval env := by simp only [X.U, cond_false, X.ks, X.A, X.s, CE.eval]; ring

/-- the outer equation times `sigma^3` -/
theorem ev_F1 (cl : Bool) : env 0 ^ 3 * (X.F1 cl).eval env = (env 3 ^ 2 + env 0 ^ 3) * ((X.U cl).eval env) ^ 2 + (X.c.eval env) ^ 3 * env 3 ^ 2 * ((X.D cl).eval env) ^ 2 := by
  cases cl
  · simp only [X.F1, X.L1, X.D, cond_false, CE.eval, ev_Uf, ev_Np, ev_Dm, ev_c, X.A2, X.G, X.A, X.lam, X.mu, X.le, X.ks, X.s, c2, c3, cm3]
    linear_combination (-2 * env 3 ^ 2 * (1 - env 2 * env 0 ^ 3) ^ 2) * Complex.I_sq
  · simp only [X.F1, X.L1, X.D, cond_true, CE.eval, ev_Ut, ev_Np, ev_Dm, ev_c, X.A2, X.G, X.A, X.lam, X.mu, X.le, X.ks, X.s, X.e, X.o, c1, c2, c3, cm3]
    linear_combination (-2 * env 3 ^ 2 * (1 - env 2 * env 0 ^ 3) ^ 2) * Complex.I_sq

theorem ev_V (cl : Bool) : (X.V cl).eval env = (X.D cl).eval env * X.c.eval env := rfl
theorem ev_F2 (cl : Bool) : (X.F2 cl).eval env = env 3 ^ 2 * env 4 ^ 3 * ((X.U cl).eval env) ^ 2 + ((X.U cl).eval env) ^ 2 + X.c.eval env * ((X.D cl).eval env * X.c.eval env) ^ 2 * (env 5 ^ 3 * (env 3 ^ 2 * env 4 ^ 3)) := by
  simp only [X.F2, X.aZ, X.U2, X.V2, X.f2, X.Z2, X.A2, X.A, X.Z, X.f, CE.eval, ev_V]; ring
theorem ev_F3 : X.F3.eval env = env 6 ^ 2 * ((env 3 ^ 2 - 1) * (1 - env 3 ^ 2 * (env 0 ^ 2 * env 4 ^ 2))) - env 3 ^ 2 := by
  simp only [X.F3, X.W, X.Z2, X.A2, X.A, X.Z, X.p, X.s, X.o, CE.eval, c1]; ring
theorem ev_F4 (cl : Bool) : (X.F4 cl).eval env = env 7 ^ 2 * ((((X.U cl).eval env) ^ 2 - ((X.D cl).eval env * X.c.eval env) ^ 2) * (((X.D cl).eval env * X.c.eval env) ^ 2 * env 5 ^ 2 - ((X.U cl).eval env) ^ 2)) -
    ((X.U cl).eval env) ^ 2 * ((X.D cl).eval env * X.c.eval env) ^ 2 * env 5 ^ 2 := by
  simp only [X.F4, X.U2, X.V2, X.f2, X.f, X.q, CE.eval, ev_V]; ring
theorem ev_F5 (cl : Bool) : (X.F5 cl).eval env = env 8 ^ 2 * ((((X.U cl).eval env) ^ 2 - env 3 ^ 2 * ((X.D cl).eval env * X.c.eval env) ^ 2) * (env 3 ^ 2 * (env 0 ^ 2 * env 4 ^ 2) * (((X.D cl).eval env * X.c.eval env) ^ 2 * env 5 ^ 2) - ((X.U cl).eval env) ^ 2)) -
    env 3 ^ 2 * ((X.U cl).eval env) ^ 2 * (((X.D cl).eval env * X.c.eval env) ^ 2 * env 5 ^ 2) := by
  simp only [X.F5, X.U2, X.V2, X.f2, X.f, X.z, X.W, X.Z2, X.A2, X.A, X.Z, X.s, CE.eval, ev_V]; ring
theorem ev_F6 (cl : Bool) : (X.F6 cl).eval env = env 6 ^ 3 * ((1 - env 3 ^ 4 * (env 0 ^ 2 * env 4 ^ 2)) * (((X.D cl).eval env * X.c.eval env) ^ 4 * env 5 ^ 2)) - env 7 ^ 3 * (((X.D cl).eval env * X.c.eval env) ^ 4 * env 5 ^ 2 - ((X.U cl).eval env) ^ 4) -
    env 8 ^ 3 * (((X.U cl).eval env) ^ 4 - env 3 ^ 4 * (env 0 ^ 2 * env 4 ^ 2) * (((X.D cl).eval env * X.c.eval env) ^ 4 * env 5 ^ 2)) := by
  simp only [X.F6, X.V4, X.U4, X.U2, X.V2, X.f2, X.f, X.p, X.q, X.z, X.W, X.Z2, X.A4, X.A2, X.A, X.Z, X.s, X.o, CE.eval, ev_V, c1]; ring

end

/-! ## the chart -/

theorem num_ne (τ : ℝ) : (1 : ℂ) + Complex.I * (τ : ℂ) ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
theorem den_ne (τ : ℝ) : (1 : ℂ) - Complex.I * (τ : ℂ) ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this

theorem par_env {x : ℕ → ℝ} {env : ℕ → ℂ} (h : ∀ t < 3, env t = (x t : ℂ)) : X.c.eval env = ((1 - x 1 * x 0 ^ 3 : ℝ) : ℂ) ∧ X.tau.eval env = ((1 - x 2 * x 0 ^ 3 : ℝ) : ℂ) ∧ env 0 ^ 3 = ((x 0 ^ 3 : ℝ) : ℂ) ∧
    X.Np.eval env = 1 + Complex.I * ((1 - x 2 * x 0 ^ 3 : ℝ) : ℂ) ∧ X.Dm.eval env = 1 - Complex.I * ((1 - x 2 * x 0 ^ 3 : ℝ) : ℂ) := by
  have e0 := h 0 (by norm_num); have e1 := h 1 (by norm_num); have e2 := h 2 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ev_c, e0, e1]; push_cast; ring
  · rw [ev_tau, e0, e2]; push_cast; ring
  · rw [e0]; push_cast; ring
  · rw [ev_Np, e0, e2]; push_cast; ring
  · rw [ev_Dm, e0, e2]; push_cast; ring

theorem D_ne {x : ℕ → ℝ} {env : ℕ → ℂ} (h : ∀ t < 3, env t = (x t : ℂ)) (cl : Bool) : (X.D cl).eval env ≠ 0 := by
  obtain ⟨-, -, -, hN, hD⟩ := par_env h
  cases cl
  · show X.Np.eval env ≠ 0; rw [hN]; exact num_ne _
  · show X.Dm.eval env ≠ 0; rw [hD]; exact den_ne _

theorem ne_of_conj {w : ℂ} (h : 0 < (w * (starRingEnd ℂ) w).re) : w ≠ 0 := by rintro rfl; simp at h
theorem conj_pos {w : ℂ} (h : w ≠ 0) : 0 < (w * (starRingEnd ℂ) w).re := by rw [Complex.mul_conj]; simpa using Complex.normSq_pos.mpr h

def smlC (cl : Bool) : MixChartGP smlP where
  cls := cond cl 2 1
  n := 6
  hn6 := le_refl _
  F := fF cl
  a2p _ env := env 3
  Pp _ env := (X.U cl).eval env * ((X.D cl).eval env)⁻¹
  ep x env := ((x 0 : ℂ) * env 4)⁻¹
  sp _ env := env 5
  d12p _ env := env 6
  d13p _ env := env 7
  d23p _ env := env 8
  nzX := .mul (.mul X.A X.Z) (.conj (.mul X.A X.Z))
  rows := by
    intro x env hd he hF hn
    have hAZ : env 3 * env 4 ≠ 0 := ne_of_conj hn
    have hA : env 3 ≠ 0 := left_ne_zero_of_mul hAZ
    have hZ : env 4 ≠ 0 := right_ne_zero_of_mul hAZ
    have s0 : env 0 ≠ 0 := by rw [he 0 (by norm_num)]; exact Complex.ofReal_ne_zero.mpr hd.1.ne'
    obtain ⟨hc, -, hK, -, -⟩ := par_env he
    have hc0 : X.c.eval env ≠ 0 := by rw [hc]; exact Complex.ofReal_ne_zero.mpr hd.2.ne'
    have g1 : (X.F1 cl).eval env = 0 := hF 0 (by norm_num)
    have g2 : (X.F2 cl).eval env = 0 := hF 1 (by norm_num)
    have g3 : X.F3.eval env = 0 := hF 2 (by norm_num)
    have g4 : (X.F4 cl).eval env = 0 := hF 3 (by norm_num)
    have g5 : (X.F5 cl).eval env = 0 := hF 4 (by norm_num)
    have g6 : (X.F6 cl).eval env = 0 := hF 5 (by norm_num)
    have k1 := ev_F1 env cl
    rw [g1, mul_zero] at k1
    rw [ev_F2] at g2; rw [ev_F3] at g3; rw [ev_F4] at g4; rw [ev_F5] at g5; rw [ev_F6] at g6
    have R := rows_alg s0 (rfl : env 0 ^ 3 = env 0 ^ 3) hA hZ hc0 (D_ne he cl) k1.symm g2 g3 g4 g5 g6
    rw [hK, hc, he 0 (by norm_num)] at R
    exact R
  law := by
    intro x env hd he
    obtain ⟨-, -, hK, hN, hD⟩ := par_env he
    have n1 := num_ne (1 - x 2 * x 0 ^ 3)
    have n2 := den_ne (1 - x 2 * x 0 ^ 3)
    cases cl
    · show βt (1 - x 2 * x 0 ^ 3) * ((X.U false).eval env * (X.Np.eval env)⁻¹) = 1 + βt (1 - x 2 * x 0 ^ 3) * ((x 0 ^ 3 : ℝ) : ℂ) * env 3
      rw [ev_Uf, hN, hD, hK]; unfold βt; field_simp
    · show (1 : ℂ) * ((X.U true).eval env * (X.Dm.eval env)⁻¹) = βt (1 - x 2 * x 0 ^ 3) + βt (1 - x 2 * x 0 ^ 3) * ((x 0 ^ 3 : ℝ) : ℂ) * env 3
      rw [ev_Ut, hN, hD, hK]; unfold βt; field_simp
  B := fun _ _ _ _ _ => True
  bb := 0
  pc1 := X.o
  pc2 := X.o
  bp := fun _ _ _ _ _ _ _ => trivial
  nzA := .mul X.A (.conj X.A)
  nzE := .mul X.Z (.conj X.Z)
  nzS := .mul X.f (.conj X.f)
  nz_a := fun _ _ _ _ h => ne_of_conj h
  nz_e := fun x env hd _ h => inv_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hd.1.ne') (ne_of_conj h))
  nz_s := fun _ _ _ _ h => ne_of_conj h
  mask := fun _ => false
  qs := fun _ => 0
  as := fun _ => 0
  sN := fun _ => X.o
  sD := fun _ => X.o
  sc := fun j h => absurd h (by decide)

/-- the input of the end tests -/
def smlG (cl : Bool) : ChG := ⟨X.c, X.A, X.U cl, X.D cl, X.Z, true, 4, X.f, X.p, X.q, X.z, X.tau, 4⟩

/-- **the link of the chart** -/
theorem smlL (cl : Bool) : ChLG (smlC cl) (smlG cl) where
  e0 := by show (4 : ℕ) ≠ 0; decide
  u := sig4
  r3 := fun x env hd he => (par_env he).1
  a := fun _ _ _ _ => rfl
  pv := fun _ _ _ _ => rfl
  e := by
    intro x env hd he
    show ((x 0 : ℂ) * env 4)⁻¹ = (scl (smlP.sigx x) 1 4 0 * env 4)⁻¹
    have : scl (smlP.sigx x) 1 4 0 = (x 0 : ℂ) := by
      unfold scl
      rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast, sig4 x hd]; simp
    rw [this]
  s := fun _ _ _ _ => rfl
  d1 := fun _ _ _ _ => rfl
  d2 := fun _ _ _ _ => rfl
  d3 := fun _ _ _ _ => rfl
  t := fun x env hd he => (par_env he).2.1

/-! ## the blocks of the finer set -/

/-- the point of a block -/
def xOf (σ μ v : ℝ) : ℕ → ℝ := fun t => if t = 0 then σ else if t = 1 then μ else v
def zOf (σ : ℝ) (a2 e s d12 d13 d23 : ℂ) : ℕ → ℂ
  | 0 => a2⁻¹
  | 1 => e / (σ : ℂ)
  | 2 => s / e
  | 3 => d12 / e
  | 4 => d23 / e
  | _ => d13 / e

/-- **a block with the rows and the law is the block of the chart at a zero of the six equations** -/
theorem point_ok (cl : Bool) {σ ρ2 ρ3 τ : ℝ} {a2 Pv e s d12 d13 d23 : ℂ} (hσ : 0 < σ) (h2 : σ ^ 3 * ρ2 = 1) (h3 : 0 < ρ3) (hM : MixRows ρ2 ρ3 a2 Pv e s d12 d13 d23)
    (hl : (wt (cond cl 2 1) τ).2.2 * Pv = (wt (cond cl 2 1) τ).1 + (wt (cond cl 2 1) τ).2.1 * (ρ2 : ℂ) * a2) (ha : a2 ≠ 0) (he : e ≠ 0) (hs : s ≠ 0) {env : ℕ → ℂ}
    (e0 : ∀ t < 3, env t = (xOf σ (ρ2 - ρ3) (ρ2 * (1 - τ)) t : ℂ)) (e1 : ∀ j < 6, env (3 + j) = zOf σ a2 e s d12 d13 d23 j) :
    smlP.dom (xOf σ (ρ2 - ρ3) (ρ2 * (1 - τ))) ∧ (∀ i < 6, (fF cl i).eval env = 0) ∧ bkOf ρ2 a2 (-Pv / (ρ3 : ℂ)) e s d12 d13 d23 = blkGP (smlC cl) (xOf σ (ρ2 - ρ3) (ρ2 * (1 - τ))) env := by
  have p3 : 0 < σ ^ 3 := pow_pos hσ 3
  have r2 : 0 < ρ2 := by by_contra h; have := mul_nonpos_of_nonneg_of_nonpos p3.le (not_lt.mp h); linarith
  have ec : 1 - (ρ2 - ρ3) * σ ^ 3 = ρ3 * σ ^ 3 := by linear_combination -h2
  have et : 1 - ρ2 * (1 - τ) * σ ^ 3 = τ := by linear_combination -(1 - τ) * h2
  have hd : smlP.dom (xOf σ (ρ2 - ρ3) (ρ2 * (1 - τ))) := ⟨hσ, by show 0 < 1 - (ρ2 - ρ3) * σ ^ 3; rw [ec]; exact mul_pos h3 p3⟩
  have sC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have r2C : (ρ2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r2.ne'
  have r3C : (ρ3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h3.ne'
  have h2C : (σ : ℂ) ^ 3 * (ρ2 : ℂ) = 1 := by exact_mod_cast h2
  obtain ⟨hc, ht, hK, hN, hD⟩ := par_env e0
  have hc' : X.c.eval env = (ρ3 : ℂ) * (σ : ℂ) ^ 3 := by rw [hc]; show ((1 - (ρ2 - ρ3) * σ ^ 3 : ℝ) : ℂ) = _; rw [ec]; push_cast; ring
  have hN' : X.Np.eval env = 1 + Complex.I * (τ : ℂ) := by rw [hN]; show 1 + Complex.I * ((1 - ρ2 * (1 - τ) * σ ^ 3 : ℝ) : ℂ) = _; rw [et]
  have hD' : X.Dm.eval env = 1 - Complex.I * (τ : ℂ) := by rw [hD]; show 1 - Complex.I * ((1 - ρ2 * (1 - τ) * σ ^ 3 : ℝ) : ℂ) = _; rw [et]
  have v0 : env 0 = (σ : ℂ) := e0 0 (by norm_num)
  have v3 : env 3 = a2⁻¹ := e1 0 (by norm_num)
  have v4 : env 4 = e / (σ : ℂ) := e1 1 (by norm_num)
  have v5 : env 5 = s / e := e1 2 (by norm_num)
  have v6 : env 6 = d12 / e := e1 3 (by norm_num)
  have v7 : env 7 = d23 / e := e1 4 (by norm_num)
  have v8 : env 8 = d13 / e := e1 5 (by norm_num)
  have n1 := num_ne τ
  have n2 := den_ne τ
  have hU : (X.U cl).eval env = (X.D cl).eval env * (Pv * env 0 ^ 3 * env 3) := by
    cases cl
    · have hl' : βt τ * Pv = βt τ + 1 * (ρ2 : ℂ) * a2 := hl
      show (X.U false).eval env = X.Np.eval env * (Pv * env 0 ^ 3 * env 3)
      rw [ev_Uf, hN', hD', v0, v3]
      have hP : Pv = 1 + (1 - Complex.I * (τ : ℂ)) / (1 + Complex.I * (τ : ℂ)) * ((ρ2 : ℂ) * a2) := by
        have hb : βt τ ≠ 0 := div_ne_zero n1 n2
        have : βt τ * (Pv - (1 + (1 - Complex.I * (τ : ℂ)) / (1 + Complex.I * (τ : ℂ)) * ((ρ2 : ℂ) * a2))) = 0 := by
          have k : βt τ * ((1 - Complex.I * (τ : ℂ)) / (1 + Complex.I * (τ : ℂ))) = 1 := by unfold βt; field_simp
          linear_combination hl' - (ρ2 : ℂ) * a2 * k
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb)
      rw [hP]; field_simp; linear_combination (-(1 - Complex.I * (τ : ℂ)) * a2) * h2C
    · have hl' : (1 : ℂ) * Pv = βt τ + βt τ * (ρ2 : ℂ) * a2 := hl
      show (X.U true).eval env = X.Dm.eval env * (Pv * env 0 ^ 3 * env 3)
      rw [one_mul] at hl'
      rw [ev_Ut, hN', hD', v0, v3, hl']; unfold βt; field_simp; linear_combination (-a2) * h2C
  have A0 : env 3 ≠ 0 := by rw [v3]; exact inv_ne_zero ha
  have Z0 : env 4 ≠ 0 := by rw [v4]; exact div_ne_zero he sC
  have S0 : env 0 ≠ 0 := by rw [v0]; exact sC
  have eE : e = env 0 * env 4 := by rw [v0, v4]; field_simp
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hM
  have G := orig_alg (K := env 0 ^ 3) (c := X.c.eval env) (A := env 3) (Z := env 4) (f := env 5) (p := env 6) (q := env 7) (z := env 8) (U := (X.U cl).eval env) (D := (X.D cl).eval env) (s := env 0) (R2 := (ρ2 : ℂ)) (R3 := (ρ3 : ℂ))
    S0 rfl A0 Z0 hU (by rw [v0]; exact h2C) (by rw [hc']; linear_combination -(ρ3 : ℂ) * h2C) (by rw [v3, inv_inv]) eE (by rw [← eE, v5]; field_simp) (by rw [← eE, v6]; field_simp) (by rw [← eE, v7]; field_simp) (by rw [← eE, v8]; field_simp)
    m1 m2 m3 m4 m5 m6
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := G
  refine ⟨hd, ?_, ?_⟩
  · intro i hi
    interval_cases i
    · have k := ev_F1 env cl
      rw [g1] at k
      exact (mul_eq_zero.mp k).resolve_left (pow_ne_zero 3 S0)
    · show (X.F2 cl).eval env = 0; rw [ev_F2]; exact g2
    · show X.F3.eval env = 0; rw [ev_F3]; exact g3
    · show (X.F4 cl).eval env = 0; rw [ev_F4]; exact g4
    · show (X.F5 cl).eval env = 0; rw [ev_F5]; exact g5
    · show (X.F6 cl).eval env = 0; rw [ev_F6]; exact g6
  · have D0 := D_ne e0 cl
    show bkOf ρ2 a2 (-Pv / (ρ3 : ℂ)) e s d12 d13 d23 = bkOf (1 / σ ^ 3) (1 / env 3) (-((X.U cl).eval env * ((X.D cl).eval env)⁻¹ / (((σ ^ 3 : ℝ) : ℂ) * env 3)) / (((1 - (ρ2 - ρ3) * σ ^ 3) / σ ^ 3 : ℝ) : ℂ)) (1 / ((σ : ℂ) * env 4)⁻¹) (env 5 / ((σ : ℂ) * env 4)⁻¹)
      (env 6 / ((σ : ℂ) * env 4)⁻¹) (env 8 / ((σ : ℂ) * env 4)⁻¹) (env 7 / ((σ : ℂ) * env 4)⁻¹)
    have q1 : (1 : ℝ) / σ ^ 3 = ρ2 := by field_simp; linarith
    have q2 : (1 : ℂ) / env 3 = a2 := by rw [v3]; field_simp
    have q3 : (X.U cl).eval env * ((X.D cl).eval env)⁻¹ / (((σ ^ 3 : ℝ) : ℂ) * env 3) = Pv := by rw [hU, v0, v3]; push_cast; field_simp
    have q4 : (1 - (ρ2 - ρ3) * σ ^ 3) / σ ^ 3 = ρ3 := by rw [ec]; field_simp
    have q5 : ((σ : ℂ) * env 4)⁻¹ = e⁻¹ := by rw [← v0, ← eE]
    rw [q1, q2, q3, q4, q5, v5, v6, v7, v8]
    congr 1 <;> field_simp

end

end Q2SM

#print axioms Q2SM.smlC
#print axioms Q2SM.smlL
#print axioms Q2SM.point_ok

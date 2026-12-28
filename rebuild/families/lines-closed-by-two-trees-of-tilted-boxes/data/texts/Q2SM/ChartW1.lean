import Q2SM.CloseV3
import Q2SM.SetD

set_option autoImplicit false
set_option exponentiation.threshold 5000
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-!
# Q2SM.ChartW1 (pmQ2cells1, 2026-12-24; INPUT 3, hD, chart sml from sigma = 0, `d35 / d25` small): **CHART SML IN THE LETTERS WITH THE CUBE ROOT OF `d35 / d25`**

Letters `A = 1 / a2`, `Z = d25 / sigma`, `u` (`u^3 = d35 / d25 = f`), `p = d12 / d25`, `q' = d23 / d35`, `k = d13 / (d25 u^2)`: `f = u^3`, `q = q' u^3`, `z = k u^2`.
* `GSetV cls L` (the set of a line in these letters);  `fV cl` (six equations: those of `Q2SM.fF` over powers of `u`), `trV` (the letters of `Q2SM.smlC` from the new ones), `fF_of_fV`, `fV_of_fF`;
* **`smwC cl : WT1L.MixChartGP smlP`**, `sol_trV`, **`point_okV`**: a block of `GSetV` is `blkGP (smwC cl)` at a point where the six equations hold.
Standard axioms only. -/

namespace Q2SM

open U0AN U0AN.G C14HD PHCR KGP1.PB RKOMX HA1.GK HA1.GK.TM2 L8B.F1.Iv RK1.F3 RT0A.P384 WDL1 C143L1 GBQ1E1C VCHD DHFL WT1L GPH1 WKL1 F2HD RCLOC.EdgeW WCC1 F2NG GPH1.D35Bridge

/-- **the set of one line in the letters with the cube root of `d35 / d25`** -/
def GSetV (cls : Fin 3) (L : Ln) : Set RG.BK :=
  {b | ∃ (σ ρ2 ρ3 τ : ℝ) (q : ℕ → ℝ) (a2 Pv e s d12 d13 d23 u : ℂ), 0 < σ ∧ σ ^ 3 * ρ2 = 1 ∧ 0 < ρ3 ∧ (∀ i, |q i| ≤ 1) ∧
    (2 ^ 64 * σ = (L.p0 : ℝ) + (L.h0 : ℝ) * q 0 ∧ 2 ^ 64 * (ρ2 - ρ3) = (L.p1 : ℝ) + (L.h1 : ℝ) * q 1 ∧ 2 ^ 64 * (ρ2 * (1 - τ)) = (L.p2 : ℝ) + (L.h2 : ℝ) * q 2) ∧
    MixRows ρ2 ρ3 a2 Pv e s d12 d13 d23 ∧ (wt cls τ).2.2 * Pv = (wt cls τ).1 + (wt cls τ).2.1 * (ρ2 : ℂ) * a2 ∧ (a2 ≠ 0 ∧ e ≠ 0 ∧ s ≠ 0) ∧ u ^ 3 = s / e ∧
    (Near L.l0 q a2⁻¹ ∧ Near L.l1 q (e / (σ : ℂ)) ∧ Near L.l2 q u ∧ Near L.l3 q (d12 / e) ∧ Near L.l4 q (d23 / s) ∧ Near L.l5 q (d13 / e * (u ^ 2)⁻¹)) ∧
    b = bkOf ρ2 a2 (-Pv / (ρ3 : ℂ)) e s d12 d13 d23}

noncomputable section

/-! ## the expressions (same order of the operations as the search engine) -/

namespace V
def u : CE := .var 5
def q : CE := .var 7
def k : CE := .var 8
def u2 : CE := .mul u u
def u3 : CE := .mul u2 u
def u6 : CE := .mul u3 u3
def F2 (cl : Bool) : CE := .add (.add (.mul X.aZ (X.U2 cl)) (X.U2 cl)) (.mul (.mul X.c (X.V2 cl)) (.mul X.aZ (.mul u6 u3)))
def F4 (cl : Bool) : CE := .sub (.mul (.mul q q) (.mul (.sub (X.U2 cl) (X.V2 cl)) (.sub (.mul (X.V2 cl) u6) (X.U2 cl)))) (.mul (X.U2 cl) (X.V2 cl))
def F5 (cl : Bool) : CE := .sub (.mul (.mul k k) (.mul (.sub (X.U2 cl) (.mul X.A2 (X.V2 cl))) (.sub (.mul (.mul X.A2 X.W) (.mul (X.V2 cl) u6)) (X.U2 cl)))) (.mul (.mul X.A2 (X.U2 cl)) (.mul (X.V2 cl) u2))
def F6 (cl : Bool) : CE := .sub (.sub (.mul (.mul (.mul X.p X.p) X.p) (.mul (.sub X.o (.mul X.A4 X.W)) (X.V4 cl))) (.mul (.mul (.mul (.mul q q) q) u3) (.sub (.mul (X.V4 cl) u6) (X.U4 cl))))
  (.mul (.mul (.mul k k) k) (.sub (X.U4 cl) (.mul (.mul X.A4 X.W) (.mul (X.V4 cl) u6))))
end V

/-- **the six equations** -/
def fV (cl : Bool) : ℕ → CE
  | 0 => X.F1 cl
  | 1 => V.F2 cl
  | 2 => X.F3
  | 3 => V.F4 cl
  | 4 => V.F5 cl
  | _ => V.F6 cl

/-- the letters of `Q2SM.smlC` from the new ones -/
def trV (env : ℕ → ℂ) : ℕ → ℂ
  | 5 => env 5 * env 5 * env 5
  | 7 => env 7 * (env 5 * env 5 * env 5)
  | 8 => env 8 * (env 5 * env 5)
  | n => env n

section
variable (env : ℕ → ℂ)

theorem tv0 : trV env 0 = env 0 := rfl
theorem tv1 : trV env 1 = env 1 := rfl
theorem tv2 : trV env 2 = env 2 := rfl
theorem tv3 : trV env 3 = env 3 := rfl
theorem tv4 : trV env 4 = env 4 := rfl
theorem tv5 : trV env 5 = env 5 * env 5 * env 5 := rfl
theorem tv6 : trV env 6 = env 6 := rfl
theorem tv7 : trV env 7 = env 7 * (env 5 * env 5 * env 5) := rfl
theorem tv8 : trV env 8 = env 8 * (env 5 * env 5) := rfl

theorem tv_c : X.c.eval (trV env) = X.c.eval env := by rw [ev_c, ev_c, tv0, tv1]
theorem tv_D (cl : Bool) : (X.D cl).eval (trV env) = (X.D cl).eval env := by
  cases cl
  · show X.Np.eval _ = X.Np.eval _; rw [ev_Np, ev_Np, tv0, tv2]
  · show X.Dm.eval _ = X.Dm.eval _; rw [ev_Dm, ev_Dm, tv0, tv2]
theorem tv_U (cl : Bool) : (X.U cl).eval (trV env) = (X.U cl).eval env := by
  cases cl
  · rw [ev_Uf, ev_Uf, ev_Dm, ev_Dm, ev_Np, ev_Np, tv0, tv2, tv3]
  · rw [ev_Ut, ev_Ut, ev_Np, ev_Np, tv0, tv2, tv3]
theorem tv_F1 (cl : Bool) : (X.F1 cl).eval (trV env) = (X.F1 cl).eval env := by
  cases cl <;> simp only [X.F1, X.L1, X.D, X.U, cond_false, cond_true, X.A2, X.G, X.A, X.lam, X.mu, X.le, X.ks, X.s, X.e, X.o, X.Np, X.Dm, CE.eval, tv0, tv1, tv2, tv3]
theorem tv_F3 : X.F3.eval (trV env) = X.F3.eval env := by rw [ev_F3, ev_F3, tv0, tv3, tv4, tv6]

theorem ev_V2 (cl : Bool) : (V.F2 cl).eval env = env 3 ^ 2 * env 4 ^ 3 * ((X.U cl).eval env) ^ 2 + ((X.U cl).eval env) ^ 2 + X.c.eval env * ((X.D cl).eval env * X.c.eval env) ^ 2 * (env 3 ^ 2 * env 4 ^ 3 * env 5 ^ 9) := by
  simp only [V.F2, V.u6, V.u3, V.u2, V.u, X.aZ, X.U2, X.V2, X.Z2, X.A2, X.A, X.Z, CE.eval, ev_V]; ring
theorem ev_V4 (cl : Bool) : (V.F4 cl).eval env = env 7 ^ 2 * ((((X.U cl).eval env) ^ 2 - ((X.D cl).eval env * X.c.eval env) ^ 2) * (((X.D cl).eval env * X.c.eval env) ^ 2 * env 5 ^ 6 - ((X.U cl).eval env) ^ 2)) - ((X.U cl).eval env) ^ 2 * ((X.D cl).eval env * X.c.eval env) ^ 2 := by
  simp only [V.F4, V.u6, V.u3, V.u2, V.u, V.q, X.U2, X.V2, CE.eval, ev_V]; ring
theorem ev_V5 (cl : Bool) : (V.F5 cl).eval env = env 8 ^ 2 * ((((X.U cl).eval env) ^ 2 - env 3 ^ 2 * ((X.D cl).eval env * X.c.eval env) ^ 2) * (env 3 ^ 2 * (env 0 ^ 2 * env 4 ^ 2) * (((X.D cl).eval env * X.c.eval env) ^ 2 * env 5 ^ 6) - ((X.U cl).eval env) ^ 2)) -
    env 3 ^ 2 * ((X.U cl).eval env) ^ 2 * (((X.D cl).eval env * X.c.eval env) ^ 2 * env 5 ^ 2) := by
  simp only [V.F5, V.u6, V.u3, V.u2, V.u, V.k, X.U2, X.V2, X.W, X.Z2, X.A2, X.A, X.Z, X.s, CE.eval, ev_V]; ring
theorem ev_V6 (cl : Bool) : (V.F6 cl).eval env = env 6 ^ 3 * ((1 - env 3 ^ 4 * (env 0 ^ 2 * env 4 ^ 2)) * ((X.D cl).eval env * X.c.eval env) ^ 4) - env 7 ^ 3 * env 5 ^ 3 * (((X.D cl).eval env * X.c.eval env) ^ 4 * env 5 ^ 6 - ((X.U cl).eval env) ^ 4) -
    env 8 ^ 3 * (((X.U cl).eval env) ^ 4 - env 3 ^ 4 * (env 0 ^ 2 * env 4 ^ 2) * (((X.D cl).eval env * X.c.eval env) ^ 4 * env 5 ^ 6)) := by
  simp only [V.F6, V.u6, V.u3, V.u2, V.u, V.k, V.q, X.V4, X.U4, X.U2, X.V2, X.p, X.W, X.Z2, X.A4, X.A2, X.A, X.Z, X.s, X.o, CE.eval, ev_V, c1]; ring

/-- the old equations at the old letters are the new ones times powers of `u` -/
theorem old_newV (cl : Bool) :
    (X.F2 cl).eval (trV env) = (V.F2 cl).eval env ∧ (X.F4 cl).eval (trV env) = env 5 ^ 6 * (V.F4 cl).eval env ∧ (X.F5 cl).eval (trV env) = env 5 ^ 4 * (V.F5 cl).eval env ∧ (X.F6 cl).eval (trV env) = env 5 ^ 6 * (V.F6 cl).eval env := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ev_F2, ev_V2, tv_U, tv_D, tv_c, tv3, tv4, tv5]; ring
  · rw [ev_F4, ev_V4, tv_U, tv_D, tv_c, tv5, tv7]; ring
  · rw [ev_F5, ev_V5, tv_U, tv_D, tv_c, tv0, tv3, tv4, tv5, tv8]; ring
  · rw [ev_F6, ev_V6, tv_U, tv_D, tv_c, tv0, tv3, tv4, tv5, tv6, tv7, tv8]; ring

end

/-- **the six equations at `env` give those of `smlC` at `trV env`** -/
theorem fF_of_fV (cl : Bool) {env : ℕ → ℂ} (h : ∀ i < 6, (fV cl i).eval env = 0) : ∀ i < 6, (fF cl i).eval (trV env) = 0 := by
  obtain ⟨g2, g4, g5, g6⟩ := old_newV env cl
  have h0 : (X.F1 cl).eval env = 0 := h 0 (by norm_num)
  have h1 : (V.F2 cl).eval env = 0 := h 1 (by norm_num)
  have h2 : X.F3.eval env = 0 := h 2 (by norm_num)
  have h3 : (V.F4 cl).eval env = 0 := h 3 (by norm_num)
  have h4 : (V.F5 cl).eval env = 0 := h 4 (by norm_num)
  have h5 : (V.F6 cl).eval env = 0 := h 5 (by norm_num)
  rw [h1] at g2; rw [h3, mul_zero] at g4; rw [h4, mul_zero] at g5; rw [h5, mul_zero] at g6
  intro i hi
  interval_cases i
  · show (X.F1 cl).eval (trV env) = 0; rw [tv_F1]; exact h0
  · exact g2
  · show X.F3.eval (trV env) = 0; rw [tv_F3]; exact h2
  · exact g4
  · exact g5
  · exact g6

theorem fV_of_fF (cl : Bool) {env : ℕ → ℂ} (hu : env 5 ≠ 0) (h : ∀ i < 6, (fF cl i).eval (trV env) = 0) : ∀ i < 6, (fV cl i).eval env = 0 := by
  obtain ⟨g2, g4, g5, g6⟩ := old_newV env cl
  have h0 : (X.F1 cl).eval (trV env) = 0 := h 0 (by norm_num)
  have h1 : (X.F2 cl).eval (trV env) = 0 := h 1 (by norm_num)
  have h2 : X.F3.eval (trV env) = 0 := h 2 (by norm_num)
  have h3 : (X.F4 cl).eval (trV env) = 0 := h 3 (by norm_num)
  have h4 : (X.F5 cl).eval (trV env) = 0 := h 4 (by norm_num)
  have h5 : (X.F6 cl).eval (trV env) = 0 := h 5 (by norm_num)
  rw [h1] at g2; rw [h3] at g4; rw [h4] at g5; rw [h5] at g6
  intro i hi
  interval_cases i
  · show (X.F1 cl).eval env = 0; rw [← tv_F1]; exact h0
  · exact g2.symm
  · show X.F3.eval env = 0; rw [← tv_F3]; exact h2
  · exact (mul_eq_zero.mp g4.symm).resolve_left (pow_ne_zero _ hu)
  · exact (mul_eq_zero.mp g5.symm).resolve_left (pow_ne_zero _ hu)
  · exact (mul_eq_zero.mp g6.symm).resolve_left (pow_ne_zero _ hu)

theorem tv_par {x : ℕ → ℝ} {env : ℕ → ℂ} (he : ∀ t < 3, env t = (x t : ℂ)) : ∀ t < 3, trV env t = (x t : ℂ) := by
  intro t ht; interval_cases t
  · exact he 0 (by norm_num)
  · exact he 1 (by norm_num)
  · exact he 2 (by norm_num)

/-! ## the chart -/

def smwC (cl : Bool) : MixChartGP smlP where
  cls := cond cl 2 1
  n := 6
  hn6 := le_refl _
  F := fV cl
  a2p x env := (smlC cl).a2p x (trV env)
  Pp x env := (smlC cl).Pp x (trV env)
  ep x env := (smlC cl).ep x (trV env)
  sp x env := (smlC cl).sp x (trV env)
  d12p x env := (smlC cl).d12p x (trV env)
  d13p x env := (smlC cl).d13p x (trV env)
  d23p x env := (smlC cl).d23p x (trV env)
  nzX := .mul (.mul X.A X.Z) (.conj (.mul X.A X.Z))
  rows := fun x env hd he hF hn => (smlC cl).rows x (trV env) hd (tv_par he) (fF_of_fV cl hF) hn
  law := fun x env hd he => (smlC cl).law x (trV env) hd (tv_par he)
  B := fun _ _ _ _ _ => True
  bb := 0
  pc1 := X.o
  pc2 := X.o
  bp := fun _ _ _ _ _ _ _ => trivial
  nzA := .mul X.A (.conj X.A)
  nzE := .mul X.Z (.conj X.Z)
  nzS := .mul V.u (.conj V.u)
  nz_a := fun _ _ _ _ h => ne_of_conj h
  nz_e := fun x env hd _ h => inv_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hd.1.ne') (ne_of_conj h))
  nz_s := fun _ env _ _ h => by
    have h5 : env 5 ≠ 0 := ne_of_conj h
    exact mul_ne_zero (mul_ne_zero h5 h5) h5
  mask := fun _ => false
  qs := fun _ => 0
  as := fun _ => 0
  sN := fun _ => X.o
  sD := fun _ => X.o
  sc := fun j h => absurd h (by decide)

/-- **a solution of the new chart is a solution of the old one at the old letters, with the same block** -/
theorem sol_trV {cl : Bool} {x : ℕ → ℝ} {env : ℕ → ℂ} (hs : SolGP (smwC cl) x env) : SolGP (smlC cl) x (trV env) := by
  obtain ⟨hd, he, hF, hX, hA, hE, hS⟩ := hs
  have h5 : env 5 ≠ 0 := ne_of_conj hS
  exact ⟨hd, tv_par he, fF_of_fV cl hF, hX, hA, hE, conj_pos (w := env 5 * env 5 * env 5) (mul_ne_zero (mul_ne_zero h5 h5) h5)⟩

theorem blk_trV (cl : Bool) (x : ℕ → ℝ) (env : ℕ → ℂ) : blkGP (smwC cl) x env = blkGP (smlC cl) x (trV env) := rfl

/-! ## the blocks of the set -/

def zOfV (σ : ℝ) (a2 e s d12 d13 d23 u : ℂ) : ℕ → ℂ
  | 0 => a2⁻¹
  | 1 => e / (σ : ℂ)
  | 2 => u
  | 3 => d12 / e
  | 4 => d23 / s
  | _ => d13 / e * (u ^ 2)⁻¹

/-- **a block with the rows and the law is the block of the chart at a zero of the six equations** -/
theorem point_okV (cl : Bool) {σ ρ2 ρ3 τ : ℝ} {a2 Pv e s d12 d13 d23 u : ℂ} (hσ : 0 < σ) (h2 : σ ^ 3 * ρ2 = 1) (h3 : 0 < ρ3) (hM : MixRows ρ2 ρ3 a2 Pv e s d12 d13 d23)
    (hl : (wt (cond cl 2 1) τ).2.2 * Pv = (wt (cond cl 2 1) τ).1 + (wt (cond cl 2 1) τ).2.1 * (ρ2 : ℂ) * a2) (ha : a2 ≠ 0) (he : e ≠ 0) (hs : s ≠ 0) (hu3 : u ^ 3 = s / e) {env : ℕ → ℂ}
    (e0 : ∀ t < 3, env t = (xOf σ (ρ2 - ρ3) (ρ2 * (1 - τ)) t : ℂ)) (e1 : ∀ j < 6, env (3 + j) = zOfV σ a2 e s d12 d13 d23 u j) :
    smlP.dom (xOf σ (ρ2 - ρ3) (ρ2 * (1 - τ))) ∧ (∀ i < 6, (fV cl i).eval env = 0) ∧ bkOf ρ2 a2 (-Pv / (ρ3 : ℂ)) e s d12 d13 d23 = blkGP (smwC cl) (xOf σ (ρ2 - ρ3) (ρ2 * (1 - τ))) env := by
  have v3 : env 3 = a2⁻¹ := e1 0 (by norm_num)
  have v4 : env 4 = e / (σ : ℂ) := e1 1 (by norm_num)
  have v5 : env 5 = u := e1 2 (by norm_num)
  have v6 : env 6 = d12 / e := e1 3 (by norm_num)
  have v7 : env 7 = d23 / s := e1 4 (by norm_num)
  have v8 : env 8 = d13 / e * (u ^ 2)⁻¹ := e1 5 (by norm_num)
  have u0 : u ≠ 0 := by intro h; rw [h] at hu3; exact div_ne_zero hs he (by rw [← hu3]; norm_num)
  have E1 : ∀ j < 6, trV env (3 + j) = zOf σ a2 e s d12 d13 d23 j := by
    intro j hj
    interval_cases j
    · exact v3
    · exact v4
    · show trV env 5 = s / e; rw [tv5, v5, ← hu3]; ring
    · exact v6
    · show trV env 7 = d23 / e; rw [tv7, v5, v7, show u * u * u = u ^ 3 by ring, hu3]; field_simp
    · show trV env 8 = d13 / e; rw [tv8, v5, v8]; field_simp
  obtain ⟨hd, hF, hB⟩ := point_ok cl hσ h2 h3 hM hl ha he hs (tv_par e0) E1
  exact ⟨hd, fV_of_fF cl (by rw [v5]; exact u0) hF, hB⟩

end

end Q2SM

#print axioms Q2SM.smwC
#print axioms Q2SM.sol_trV
#print axioms Q2SM.point_okV

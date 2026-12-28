import Q2SM.CloseV3
import Q2SM.SetT

set_option autoImplicit false
set_option exponentiation.threshold 5000
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-!
# Q2SM.ChartT1 (pmQ2cells1, 2026-12-24; INPUT 3, hD, chart sml from sigma = 0, `d25 / sigma` small): **CHART SML IN THE LETTERS WITH THE CUBE ROOT OF `d25 / sigma`**

Letters `A = 1 / a2`, `t` (`t^3 = d25 / sigma = Z`), `B = d35 / sigma`, `k = d12 t / d25`, `q = d23 / d25`, `r = d13 / d35`: `Z = t^3`, `f = B / t^3`, `p = k / t`, `z = r B / t^3`.
* `fT cl` (six equations: those of `Q2SM.fF` times powers of `t`, no reciprocal), `trE` (the letters of `Q2SM.smlC` from the new ones), **`fT_iff`**: the six equations at `env` are those of `smlC` at `trE env`;
* **`smtC cl : WT1L.MixChartGP smlP`**: all functions through `trE`;  **`point_okT`**: a block of `Q2SM.GSetT` is `blkGP (smtC cl)` at a point where the six equations hold.
Standard axioms only. -/

namespace Q2SM

open U0AN U0AN.G C14HD PHCR KGP1.PB RKOMX HA1.GK HA1.GK.TM2 L8B.F1.Iv RK1.F3 RT0A.P384 WDL1 C143L1 GBQ1E1C VCHD DHFL WT1L GPH1 WKL1 F2HD RCLOC.EdgeW WCC1 F2NG GPH1.D35Bridge

noncomputable section

/-! ## the expressions (same order of the operations as the search engine) -/

namespace T
def t : CE := .var 4
def B : CE := .var 5
def k : CE := .var 6
def q : CE := .var 7
def r : CE := .var 8
def B2 : CE := .mul B B
def B3 : CE := .mul B2 B
def s2 : CE := .mul X.s X.s
def t3 : CE := .mul (.mul t t) t
def t6 : CE := .mul t3 t3
def t9 : CE := .mul t6 t3
def F2 (cl : Bool) : CE := .add (.add (X.U2 cl) (.mul (.mul X.c (X.V2 cl)) (.mul X.A2 B3))) (.mul (.mul X.A2 (X.U2 cl)) t9)
def F3 : CE := .sub (.mul (.mul k k) (.mul (.sub X.A2 X.o) (.sub X.o (.mul (.mul X.A2 s2) t6)))) (.mul X.A2 (.mul t t))
def F4 (cl : Bool) : CE := .sub (.mul (.mul q q) (.mul (.sub (X.U2 cl) (X.V2 cl)) (.sub (.mul (X.V2 cl) B2) (.mul (X.U2 cl) t6)))) (.mul (.mul (X.U2 cl) (X.V2 cl)) B2)
def F5 (cl : Bool) : CE := .sub (.mul (.mul r r) (.mul (.sub (X.U2 cl) (.mul X.A2 (X.V2 cl))) (.sub (.mul (.mul X.A2 s2) (.mul (X.V2 cl) B2)) (X.U2 cl)))) (.mul (.mul X.A2 (X.U2 cl)) (X.V2 cl))
def F6 (cl : Bool) : CE := .sub (.sub (.mul (.mul (.mul k k) k) (.mul (.sub X.o (.mul (.mul X.A4 s2) t6)) (.mul (X.V4 cl) B2))) (.mul (.mul (.mul q q) q) (.sub (.mul (.mul (X.V4 cl) B2) t3) (.mul (X.U4 cl) t9))))
  (.mul (.mul (.mul (.mul r r) r) B3) (.sub (X.U4 cl) (.mul (.mul X.A4 s2) (.mul (X.V4 cl) B2))))
end T

/-- **the six equations** -/
def fT (cl : Bool) : ℕ → CE
  | 0 => X.F1 cl
  | 1 => T.F2 cl
  | 2 => T.F3
  | 3 => T.F4 cl
  | 4 => T.F5 cl
  | _ => T.F6 cl

/-- the letters of `Q2SM.smlC` from the new ones -/
def trE (env : ℕ → ℂ) : ℕ → ℂ
  | 4 => env 4 * env 4 * env 4
  | 5 => env 5 * ((env 4)⁻¹ * (env 4)⁻¹ * (env 4)⁻¹)
  | 6 => env 6 * (env 4)⁻¹
  | 7 => env 7
  | 8 => env 8 * (env 5 * ((env 4)⁻¹ * (env 4)⁻¹ * (env 4)⁻¹))
  | n => env n

section
variable (env : ℕ → ℂ)

theorem tr0 : trE env 0 = env 0 := rfl
theorem tr1 : trE env 1 = env 1 := rfl
theorem tr2 : trE env 2 = env 2 := rfl
theorem tr3 : trE env 3 = env 3 := rfl
theorem tr4 : trE env 4 = env 4 * env 4 * env 4 := rfl
theorem tr5 : trE env 5 = env 5 * ((env 4)⁻¹ * (env 4)⁻¹ * (env 4)⁻¹) := rfl
theorem tr6 : trE env 6 = env 6 * (env 4)⁻¹ := rfl
theorem tr7 : trE env 7 = env 7 := rfl
theorem tr8 : trE env 8 = env 8 * (env 5 * ((env 4)⁻¹ * (env 4)⁻¹ * (env 4)⁻¹)) := rfl

theorem tr_c : X.c.eval (trE env) = X.c.eval env := by rw [ev_c, ev_c, tr0, tr1]
theorem tr_D (cl : Bool) : (X.D cl).eval (trE env) = (X.D cl).eval env := by
  cases cl
  · show X.Np.eval _ = X.Np.eval _; rw [ev_Np, ev_Np, tr0, tr2]
  · show X.Dm.eval _ = X.Dm.eval _; rw [ev_Dm, ev_Dm, tr0, tr2]
theorem tr_U (cl : Bool) : (X.U cl).eval (trE env) = (X.U cl).eval env := by
  cases cl
  · rw [ev_Uf, ev_Uf, ev_Dm, ev_Dm, ev_Np, ev_Np, tr0, tr2, tr3]
  · rw [ev_Ut, ev_Ut, ev_Np, ev_Np, tr0, tr2, tr3]
theorem tr_F1 (cl : Bool) : (X.F1 cl).eval (trE env) = (X.F1 cl).eval env := by
  cases cl <;> simp only [X.F1, X.L1, X.D, X.U, cond_false, cond_true, X.A2, X.G, X.A, X.lam, X.mu, X.le, X.ks, X.s, X.e, X.o, X.Np, X.Dm, CE.eval, tr0, tr1, tr2, tr3]

theorem ev_T2 (cl : Bool) : (T.F2 cl).eval env = ((X.U cl).eval env) ^ 2 + X.c.eval env * ((X.D cl).eval env * X.c.eval env) ^ 2 * (env 3 ^ 2 * env 5 ^ 3) + env 3 ^ 2 * ((X.U cl).eval env) ^ 2 * env 4 ^ 9 := by
  simp only [T.F2, T.t9, T.t6, T.t3, T.t, T.B3, T.B2, T.B, X.U2, X.V2, X.A2, X.A, CE.eval, ev_V]; ring
theorem ev_T3 : T.F3.eval env = env 6 ^ 2 * ((env 3 ^ 2 - 1) * (1 - env 3 ^ 2 * env 0 ^ 2 * env 4 ^ 6)) - env 3 ^ 2 * env 4 ^ 2 := by
  simp only [T.F3, T.t6, T.t3, T.t, T.k, T.s2, X.A2, X.A, X.s, X.o, CE.eval, c1]; ring
theorem ev_T4 (cl : Bool) : (T.F4 cl).eval env = env 7 ^ 2 * ((((X.U cl).eval env) ^ 2 - ((X.D cl).eval env * X.c.eval env) ^ 2) * (((X.D cl).eval env * X.c.eval env) ^ 2 * env 5 ^ 2 - ((X.U cl).eval env) ^ 2 * env 4 ^ 6)) -
    ((X.U cl).eval env) ^ 2 * ((X.D cl).eval env * X.c.eval env) ^ 2 * env 5 ^ 2 := by
  simp only [T.F4, T.t6, T.t3, T.t, T.q, T.B2, T.B, X.U2, X.V2, CE.eval, ev_V]; ring
theorem ev_T5 (cl : Bool) : (T.F5 cl).eval env = env 8 ^ 2 * ((((X.U cl).eval env) ^ 2 - env 3 ^ 2 * ((X.D cl).eval env * X.c.eval env) ^ 2) * (env 3 ^ 2 * env 0 ^ 2 * (((X.D cl).eval env * X.c.eval env) ^ 2 * env 5 ^ 2) - ((X.U cl).eval env) ^ 2)) -
    env 3 ^ 2 * ((X.U cl).eval env) ^ 2 * ((X.D cl).eval env * X.c.eval env) ^ 2 := by
  simp only [T.F5, T.r, T.s2, T.B2, T.B, X.U2, X.V2, X.A2, X.A, X.s, CE.eval, ev_V]; ring
theorem ev_T6 (cl : Bool) : (T.F6 cl).eval env = env 6 ^ 3 * ((1 - env 3 ^ 4 * env 0 ^ 2 * env 4 ^ 6) * (((X.D cl).eval env * X.c.eval env) ^ 4 * env 5 ^ 2)) - env 7 ^ 3 * (((X.D cl).eval env * X.c.eval env) ^ 4 * env 5 ^ 2 * env 4 ^ 3 - ((X.U cl).eval env) ^ 4 * env 4 ^ 9) -
    env 8 ^ 3 * env 5 ^ 3 * (((X.U cl).eval env) ^ 4 - env 3 ^ 4 * env 0 ^ 2 * (((X.D cl).eval env * X.c.eval env) ^ 4 * env 5 ^ 2)) := by
  simp only [T.F6, T.t9, T.t6, T.t3, T.t, T.k, T.q, T.r, T.s2, T.B3, T.B2, T.B, X.V4, X.U4, X.U2, X.V2, X.A4, X.A2, X.A, X.s, X.o, CE.eval, ev_V, c1]; ring

/-- the old equations at the old letters are the new ones over powers of `t` -/
theorem old_new (cl : Bool) (ht : env 4 ≠ 0) :
    (X.F2 cl).eval (trE env) = (T.F2 cl).eval env ∧ env 4 ^ 2 * X.F3.eval (trE env) = T.F3.eval env ∧ env 4 ^ 6 * (X.F4 cl).eval (trE env) = (T.F4 cl).eval env ∧
    env 4 ^ 6 * (X.F5 cl).eval (trE env) = env 5 ^ 2 * (T.F5 cl).eval env ∧ env 4 ^ 9 * (X.F6 cl).eval (trE env) = (T.F6 cl).eval env := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ev_F2, ev_T2, tr_U, tr_D, tr_c, tr3, tr4, tr5]; field_simp; ring
  · rw [ev_F3, ev_T3, tr0, tr3, tr4, tr6]; field_simp
  · rw [ev_F4, ev_T4, tr_U, tr_D, tr_c, tr5, tr7]; field_simp
  · rw [ev_F5, ev_T5, tr_U, tr_D, tr_c, tr0, tr3, tr4, tr5, tr8]; field_simp
  · rw [ev_F6, ev_T6, tr_U, tr_D, tr_c, tr0, tr3, tr4, tr5, tr6, tr7, tr8]; field_simp

end

/-- **the six equations at `env` give those of `smlC` at `trE env`** -/
theorem fF_of_fT (cl : Bool) {env : ℕ → ℂ} (ht : env 4 ≠ 0) (h : ∀ i < 6, (fT cl i).eval env = 0) : ∀ i < 6, (fF cl i).eval (trE env) = 0 := by
  obtain ⟨g2, g3, g4, g5, g6⟩ := old_new env cl ht
  have h0 : (X.F1 cl).eval env = 0 := h 0 (by norm_num)
  have h1 : (T.F2 cl).eval env = 0 := h 1 (by norm_num)
  have h2 : T.F3.eval env = 0 := h 2 (by norm_num)
  have h3 : (T.F4 cl).eval env = 0 := h 3 (by norm_num)
  have h4 : (T.F5 cl).eval env = 0 := h 4 (by norm_num)
  have h5 : (T.F6 cl).eval env = 0 := h 5 (by norm_num)
  rw [h1] at g2; rw [h2] at g3; rw [h3] at g4; rw [h4, mul_zero] at g5; rw [h5] at g6
  intro i hi
  interval_cases i
  · show (X.F1 cl).eval (trE env) = 0; rw [tr_F1]; exact h0
  · exact g2
  · exact (mul_eq_zero.mp g3).resolve_left (pow_ne_zero _ ht)
  · exact (mul_eq_zero.mp g4).resolve_left (pow_ne_zero _ ht)
  · exact (mul_eq_zero.mp g5).resolve_left (pow_ne_zero _ ht)
  · exact (mul_eq_zero.mp g6).resolve_left (pow_ne_zero _ ht)

theorem fT_of_fF (cl : Bool) {env : ℕ → ℂ} (ht : env 4 ≠ 0) (hB : env 5 ≠ 0) (h : ∀ i < 6, (fF cl i).eval (trE env) = 0) : ∀ i < 6, (fT cl i).eval env = 0 := by
  obtain ⟨g2, g3, g4, g5, g6⟩ := old_new env cl ht
  have h0 : (X.F1 cl).eval (trE env) = 0 := h 0 (by norm_num)
  have h1 : (X.F2 cl).eval (trE env) = 0 := h 1 (by norm_num)
  have h2 : X.F3.eval (trE env) = 0 := h 2 (by norm_num)
  have h3 : (X.F4 cl).eval (trE env) = 0 := h 3 (by norm_num)
  have h4 : (X.F5 cl).eval (trE env) = 0 := h 4 (by norm_num)
  have h5 : (X.F6 cl).eval (trE env) = 0 := h 5 (by norm_num)
  rw [h1] at g2; rw [h2, mul_zero] at g3; rw [h3, mul_zero] at g4; rw [h4, mul_zero] at g5; rw [h5, mul_zero] at g6
  intro i hi
  interval_cases i
  · show (X.F1 cl).eval env = 0; rw [← tr_F1]; exact h0
  · exact g2.symm
  · exact g3.symm
  · exact g4.symm
  · exact (mul_eq_zero.mp g5.symm).resolve_left (pow_ne_zero _ hB)
  · exact g6.symm

theorem tr_par {x : ℕ → ℝ} {env : ℕ → ℂ} (he : ∀ t < 3, env t = (x t : ℂ)) : ∀ t < 3, trE env t = (x t : ℂ) := by
  intro t ht; interval_cases t
  · exact he 0 (by norm_num)
  · exact he 1 (by norm_num)
  · exact he 2 (by norm_num)

/-! ## the chart -/

def smtC (cl : Bool) : MixChartGP smlP where
  cls := cond cl 2 1
  n := 6
  hn6 := le_refl _
  F := fT cl
  a2p x env := (smlC cl).a2p x (trE env)
  Pp x env := (smlC cl).Pp x (trE env)
  ep x env := (smlC cl).ep x (trE env)
  sp x env := (smlC cl).sp x (trE env)
  d12p x env := (smlC cl).d12p x (trE env)
  d13p x env := (smlC cl).d13p x (trE env)
  d23p x env := (smlC cl).d23p x (trE env)
  nzX := .mul (.mul X.A T.t3) (.conj (.mul X.A T.t3))
  rows := by
    intro x env hd he hF hn
    have h0 : env 3 * (env 4 * env 4 * env 4) ≠ 0 := ne_of_conj hn
    have h4 : env 4 ≠ 0 := by intro h; apply h0; rw [h]; ring
    exact (smlC cl).rows x (trE env) hd (tr_par he) (fF_of_fT cl h4 hF) (conj_pos h0)
  law := fun x env hd he => (smlC cl).law x (trE env) hd (tr_par he)
  B := fun _ _ _ _ _ => True
  bb := 0
  pc1 := X.o
  pc2 := X.o
  bp := fun _ _ _ _ _ _ _ => trivial
  nzA := .mul X.A (.conj X.A)
  nzE := .mul T.t3 (.conj T.t3)
  nzS := .mul (.mul T.B T.t) (.conj (.mul T.B T.t))
  nz_a := fun _ _ _ _ h => ne_of_conj h
  nz_e := fun x env hd _ h => inv_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hd.1.ne') (ne_of_conj h))
  nz_s := by
    intro x env _ _ h
    have h0 : env 5 * env 4 ≠ 0 := ne_of_conj h
    have h5 := left_ne_zero_of_mul h0
    have h4 := inv_ne_zero (right_ne_zero_of_mul h0)
    exact mul_ne_zero h5 (mul_ne_zero (mul_ne_zero h4 h4) h4)
  mask := fun _ => false
  qs := fun _ => 0
  as := fun _ => 0
  sN := fun _ => X.o
  sD := fun _ => X.o
  sc := fun j h => absurd h (by decide)

/-- **a solution of the new chart is a solution of the old one at the old letters, with the same block** -/
theorem sol_tr {cl : Bool} {x : ℕ → ℝ} {env : ℕ → ℂ} (hs : SolGP (smtC cl) x env) : SolGP (smlC cl) x (trE env) := by
  obtain ⟨hd, he, hF, hX, hA, hE, hS⟩ := hs
  have h0 : env 3 * (env 4 * env 4 * env 4) ≠ 0 := ne_of_conj hX
  have h4 : env 4 ≠ 0 := by intro h; apply h0; rw [h]; ring
  have h5 : env 5 * env 4 ≠ 0 := ne_of_conj hS
  have hf : trE env 5 ≠ 0 := by rw [tr5]; exact mul_ne_zero (left_ne_zero_of_mul h5) (mul_ne_zero (mul_ne_zero (inv_ne_zero h4) (inv_ne_zero h4)) (inv_ne_zero h4))
  exact ⟨hd, tr_par he, fF_of_fT cl h4 hF, conj_pos h0, hA, hE, conj_pos hf⟩

theorem blk_tr (cl : Bool) (x : ℕ → ℝ) (env : ℕ → ℂ) : blkGP (smtC cl) x env = blkGP (smlC cl) x (trE env) := rfl

/-! ## the blocks of the finer set -/

def zOfT (σ : ℝ) (a2 e s d12 d13 d23 t : ℂ) : ℕ → ℂ
  | 0 => a2⁻¹
  | 1 => t
  | 2 => s / (σ : ℂ)
  | 3 => d12 / e * t
  | 4 => d23 / e
  | _ => d13 / s

/-- **a block with the rows and the law is the block of the chart at a zero of the six equations** -/
theorem point_okT (cl : Bool) {σ ρ2 ρ3 τ : ℝ} {a2 Pv e s d12 d13 d23 t : ℂ} (hσ : 0 < σ) (h2 : σ ^ 3 * ρ2 = 1) (h3 : 0 < ρ3) (hM : MixRows ρ2 ρ3 a2 Pv e s d12 d13 d23)
    (hl : (wt (cond cl 2 1) τ).2.2 * Pv = (wt (cond cl 2 1) τ).1 + (wt (cond cl 2 1) τ).2.1 * (ρ2 : ℂ) * a2) (ha : a2 ≠ 0) (he : e ≠ 0) (hs : s ≠ 0) (ht : t ^ 3 = e / (σ : ℂ)) {env : ℕ → ℂ}
    (e0 : ∀ t < 3, env t = (xOf σ (ρ2 - ρ3) (ρ2 * (1 - τ)) t : ℂ)) (e1 : ∀ j < 6, env (3 + j) = zOfT σ a2 e s d12 d13 d23 t j) :
    smlP.dom (xOf σ (ρ2 - ρ3) (ρ2 * (1 - τ))) ∧ (∀ i < 6, (fT cl i).eval env = 0) ∧ bkOf ρ2 a2 (-Pv / (ρ3 : ℂ)) e s d12 d13 d23 = blkGP (smtC cl) (xOf σ (ρ2 - ρ3) (ρ2 * (1 - τ))) env := by
  have sC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have v3 : env 3 = a2⁻¹ := e1 0 (by norm_num)
  have v4 : env 4 = t := e1 1 (by norm_num)
  have v5 : env 5 = s / (σ : ℂ) := e1 2 (by norm_num)
  have v6 : env 6 = d12 / e * t := e1 3 (by norm_num)
  have v7 : env 7 = d23 / e := e1 4 (by norm_num)
  have v8 : env 8 = d13 / s := e1 5 (by norm_num)
  have t0 : t ≠ 0 := by intro h; rw [h] at ht; exact div_ne_zero he sC (by rw [← ht]; norm_num)
  have ee : e = (σ : ℂ) * t ^ 3 := by rw [ht]; field_simp
  have w3 : t⁻¹ * t⁻¹ * t⁻¹ = (σ : ℂ) / e := by rw [ee]; field_simp
  have E1 : ∀ j < 6, trE env (3 + j) = zOf σ a2 e s d12 d13 d23 j := by
    intro j hj
    interval_cases j
    · exact v3
    · show trE env 4 = e / (σ : ℂ); rw [tr4, v4, ← ht]; ring
    · show trE env 5 = s / e; rw [tr5, v4, v5, w3]; field_simp
    · show trE env 6 = d12 / e; rw [tr6, v4, v6]; field_simp
    · exact v7
    · show trE env 8 = d13 / e; rw [tr8, v4, v5, v8, w3]; field_simp
  obtain ⟨hd, hF, hB⟩ := point_ok cl hσ h2 h3 hM hl ha he hs (tr_par e0) E1
  exact ⟨hd, fT_of_fF cl (by rw [v4]; exact t0) (by rw [v5]; exact div_ne_zero hs sC) hF, hB⟩

end

end Q2SM

#print axioms Q2SM.smtC
#print axioms Q2SM.sol_tr
#print axioms Q2SM.point_okT

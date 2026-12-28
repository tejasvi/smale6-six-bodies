import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!
# `K40W.ClsDefV1` (k40Leaf1, 2026-12-23): test T2 without the letter of one body: what an evaluator has to exclude (definitions only)

Everything in the order of the chart: bodies `p, q, j` = places of `1, u, v`; the same formulas for all six charts. `h_k = α_k ρ_k` = signed letter times constant (`α` with the factor `i` in the three
anticyclic charts, `ρ_k ^ 2 d_k ^ 3 = 1`, `d_p = v ^ 2 - u ^ 2`, `d_q = 1 - v ^ 2`, `d_j = u ^ 2 - 1`).
* `CC`: the constants of a mass point: masses, weights, `z_k = w_k / m_k`, `A_k`, `M = m_p m_q m_j`;
* `HoelM S M g φ V`: the Hoelder inequality with `φ = m5`; `NumF`: the real numbers of a datum: `f = ± m5`, `V > 0`;
* `CC.KP hq hj f V th`: the equations without the letter `h_p`; `CC.KQ hj hp`, `CC.KJ hp hq` the same without `h_q`, `h_j`;
* **`CC.NoP S M g u v hq hj`**: "no datum with these two letters" (one class); `CC.NoQ`, `CC.NoJ`.
-/

namespace K40W

/-- the Hoelder inequality for a value `g` of `t + 1 / t`, with `φ = m5`; `S = x + y + x y`, `M = 1 + x + y` -/
def HoelM (S M g φ V : ℝ) : Prop := (S + (1 + g ^ 3) * M * φ + (g ^ 4 + g ^ 3) * φ ^ 2) ^ 3 ≤ (M + (1 + g ^ 3) * φ) * V

/-- the real numbers of a datum: `f = ± m5`, `V > 0`, Hoelder -/
structure NumF (S M g f V : ℝ) : Prop where
  ne : f ≠ 0
  pos : 0 < V
  hoel : HoelM S M g |f| V

/-- the constants of a mass point in the order of the chart -/
structure CC where
  M : ℂ
  mp : ℂ
  mq : ℂ
  mj : ℂ
  wp : ℂ
  wq : ℂ
  wj : ℂ
  zp : ℂ
  zq : ℂ
  zj : ℂ
  Ap : ℂ
  Aq : ℂ
  Aj : ℂ

namespace CC

/-- `L0 = -(a_p (u v)^2 + a_q v^2 + a_j u^2)` -/
def L0 (C : CC) (u v : ℂ) : ℂ := -((C.Aq - C.Aj) * (u * v) ^ 2 + (C.Aj - C.Ap) * v ^ 2 + (C.Ap - C.Aq) * u ^ 2)
/-- the three forms of `D` -/
def Dp (C : CC) (u v : ℂ) : ℂ := C.mj * C.Aj * (C.wq * u ^ 3) - C.mq * C.Aq * (C.wj * v ^ 3)
def Dq (C : CC) (_u v : ℂ) : ℂ := C.mp * C.Ap * (C.wj * v ^ 3) - C.mj * C.Aj * C.wp
def Dj (C : CC) (u _v : ℂ) : ℂ := C.mq * C.Aq * C.wp - C.mp * C.Ap * (C.wq * u ^ 3)
/-- `Q = sum n_k / X_k ^ 2`, `cq = 1 / u ^ 2`, `cj = 1 / v ^ 2` -/
def Q (C : CC) (cq cj : ℂ) : ℂ := C.mp * C.Ap + C.mq * C.Aq * cq + C.mj * C.Aj * cj

/-- the energy: `V = th ^ 2 Q ^ 3` -/
def En (C : CC) (u v : ℂ) (V : ℝ) (th : ℂ) : Prop := ∀ cq cj : ℂ, u ^ 2 * cq = 1 → v ^ 2 * cj = 1 → (V : ℂ) = th ^ 2 * C.Q cq cj ^ 3

/-- **the equations without the letter of the body `p`** -/
structure KP (C : CC) (u v hq hj : ℂ) (f V : ℝ) (th : ℂ) : Prop where
  e1 : ∀ D : ℂ, (D = C.Dp u v ∨ D = C.Dq u v ∨ D = C.Dj u v) → (f : ℂ) * ((C.Aj * v ^ 2 - C.Aq * u ^ 2) * D) = C.M * (C.L0 u v * (C.Aq * C.Aj) * (u ^ 3 * hj - v ^ 3 * hq))
  e2 : th * C.Ap = C.mq * (C.Ap - C.Aq) * (u ^ 3 * hj) - C.mj * (C.Aj - C.Ap) * (v ^ 3 * hq) + f * C.zp
  en : C.En u v V th

/-- **the equations without the letter of the body `q`** -/
structure KQ (C : CC) (u v hj hp : ℂ) (f V : ℝ) (th : ℂ) : Prop where
  e1 : ∀ D : ℂ, (D = C.Dp u v ∨ D = C.Dq u v ∨ D = C.Dj u v) → (f : ℂ) * ((C.Ap - C.Aj * v ^ 2) * D) = C.M * (C.L0 u v * (C.Aj * C.Ap) * (u * (v ^ 3 * hp - hj)))
  e2 : th * C.Aq = u ^ 3 * (C.mj * (C.Aq - C.Aj) * (v ^ 3 * hp) - C.mp * (C.Ap - C.Aq) * hj + f * C.zq)
  en : C.En u v V th

/-- **the equations without the letter of the body `j`** -/
structure KJ (C : CC) (u v hp hq : ℂ) (f V : ℝ) (th : ℂ) : Prop where
  e1 : ∀ D : ℂ, (D = C.Dp u v ∨ D = C.Dq u v ∨ D = C.Dj u v) → (f : ℂ) * ((C.Aq * u ^ 2 - C.Ap) * D) = C.M * (C.L0 u v * (C.Ap * C.Aq) * (v * (hq - u ^ 3 * hp)))
  e2 : th * C.Aj = v ^ 3 * (C.mp * (C.Aj - C.Ap) * hq - C.mq * (C.Aq - C.Aj) * (u ^ 3 * hp) + f * C.zj)
  en : C.En u v V th

/-- **no datum with the two letters `hq, hj`** (whatever the letter at `p` is) -/
def NoP (C : CC) (S M g : ℝ) (u v hq hj : ℂ) : Prop := ∀ (f V : ℝ) (th : ℂ), NumF S M g f V → C.KP u v hq hj f V th → False
def NoQ (C : CC) (S M g : ℝ) (u v hj hp : ℂ) : Prop := ∀ (f V : ℝ) (th : ℂ), NumF S M g f V → C.KQ u v hj hp f V th → False
def NoJ (C : CC) (S M g : ℝ) (u v hp hq : ℂ) : Prop := ∀ (f V : ℝ) (th : ℂ), NumF S M g f V → C.KJ u v hp hq f V th → False

/-! ### the common sign of all letters is free -/

theorem KP.neg {C : CC} {u v hq hj : ℂ} {f V : ℝ} {th : ℂ} (h : C.KP u v hq hj f V th) : C.KP u v (-hq) (-hj) (-f) V (-th) := by
  refine ⟨fun D hD => ?_, ?_, fun cq cj h1 h2 => ?_⟩
  · push_cast; linear_combination -(h.e1 D hD)
  · push_cast; linear_combination -h.e2
  · rw [h.en cq cj h1 h2]; ring
theorem KQ.neg {C : CC} {u v hj hp : ℂ} {f V : ℝ} {th : ℂ} (h : C.KQ u v hj hp f V th) : C.KQ u v (-hj) (-hp) (-f) V (-th) := by
  refine ⟨fun D hD => ?_, ?_, fun cq cj h1 h2 => ?_⟩
  · push_cast; linear_combination -(h.e1 D hD)
  · push_cast; linear_combination -h.e2
  · rw [h.en cq cj h1 h2]; ring
theorem KJ.neg {C : CC} {u v hp hq : ℂ} {f V : ℝ} {th : ℂ} (h : C.KJ u v hp hq f V th) : C.KJ u v (-hp) (-hq) (-f) V (-th) := by
  refine ⟨fun D hD => ?_, ?_, fun cq cj h1 h2 => ?_⟩
  · push_cast; linear_combination -(h.e1 D hD)
  · push_cast; linear_combination -h.e2
  · rw [h.en cq cj h1 h2]; ring

end CC

theorem NumF.neg {S M g f V : ℝ} (h : NumF S M g f V) : NumF S M g (-f) V := ⟨neg_ne_zero.mpr h.ne, h.pos, by rw [abs_neg]; exact h.hoel⟩

end K40W

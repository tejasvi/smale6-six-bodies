import K40W.ClsDefV1
import K40W.CubOrdV1

set_option autoImplicit false

/-!
# `K40W.TwoV1` (k40Leaf1, 2026-12-23): every datum satisfies the equations of `K40W.ClsDefV1`

At a datum the relation `R = 0` removes the letter of one body: `(B_l - B_i) N = a_k (X_i X_l) ^ 2 R + L0 A_i A_l X_k (t_l - t_i)`, and the row `k` of the energy does not contain it.
* `ValO`: the values of a datum in the order of the chart; `ValO.three`: the equations `KP`, `KQ`, `KJ` with one number `th` (ring identities);
* **`Good.valO`**: `ValO` for the letters of a datum, all six charts; `ccOf`: the constants in the order of the chart;
* `hoelM_of`: the Hoelder inequality with `m5` for a lower bound of `t + 1 / t`; `numF_of`.
-/

namespace K40W

open K40F K40COV

/-- **the values of a datum in the order of the chart**; `hp, hq, hj` = constants times cubes of the letters -/
structure ValO (C : CC) (u v hp hq hj : ℂ) (f V : ℝ) : Prop where
  D : ∀ D : ℂ, (D = C.Dp u v ∨ D = C.Dq u v ∨ D = C.Dj u v) →
    (f : ℂ) * D = C.M * (C.Ap * (C.Aq - C.Aj) * ((u * v) ^ 3 * hp) + C.Aq * (C.Aj - C.Ap) * (v ^ 3 * hq) + C.Aj * (C.Ap - C.Aq) * (u ^ 3 * hj))
  R : C.Ap * (C.Aj * v ^ 2 - C.Aq * u ^ 2) * (u * v) * hp + C.Aq * (C.Ap - C.Aj * v ^ 2) * v * hq + C.Aj * (C.Aq * u ^ 2 - C.Ap) * u * hj = 0
  E : ∃ th : ℂ, th * C.Ap = C.mq * (C.Ap - C.Aq) * (u ^ 3 * hj) - C.mj * (C.Aj - C.Ap) * (v ^ 3 * hq) + f * C.zp ∧
    th * C.Aq = u ^ 3 * (C.mj * (C.Aq - C.Aj) * (v ^ 3 * hp) - C.mp * (C.Ap - C.Aq) * hj + f * C.zq) ∧
    th * C.Aj = v ^ 3 * (C.mp * (C.Aj - C.Ap) * hq - C.mq * (C.Aq - C.Aj) * (u ^ 3 * hp) + f * C.zj) ∧ C.En u v V th

/-- **one letter removed with the relation**, for each of the three bodies -/
theorem ValO.three {C : CC} {u v hp hq hj : ℂ} {f V : ℝ} (h : ValO C u v hp hq hj f V) : ∃ th : ℂ, C.KP u v hq hj f V th ∧ C.KQ u v hj hp f V th ∧ C.KJ u v hp hq f V th := by
  obtain ⟨th, e1, e2, e3, en⟩ := h.E
  refine ⟨th, ⟨fun D hD => ?_, e1, en⟩, ⟨fun D hD => ?_, e2, en⟩, ⟨fun D hD => ?_, e3, en⟩⟩
  · unfold CC.L0; linear_combination (C.Aj * v ^ 2 - C.Aq * u ^ 2) * h.D D hD + C.M * (C.Aq - C.Aj) * (u * v) ^ 2 * h.R
  · unfold CC.L0; linear_combination (C.Ap - C.Aj * v ^ 2) * h.D D hD + C.M * (C.Aj - C.Ap) * v ^ 2 * h.R
  · unfold CC.L0; linear_combination (C.Aq * u ^ 2 - C.Ap) * h.D D hD + C.M * (C.Ap - C.Aq) * u ^ 2 * h.R

/-- the constants in the order of the chart; `z2 = w2 / x`, `z3 = w3 / y` -/
def ccOf (c : Fin 6) (x y w2 w3 z2 z3 A2 A3 : ℂ) : CC :=
  ⟨x * y, oP c 1 x y, oQ c 1 x y, oJ c 1 x y, oP c 1 w2 w3, oQ c 1 w2 w3, oJ c 1 w2 w3, oP c 1 z2 z3, oQ c 1 z2 z3, oJ c 1 z2 z3, oP c 1 A2 A3, oQ c 1 A2 A3, oJ c 1 A2 A3⟩

theorem oI_four (c : Fin 6) (a s : ℂ) : oI c * a * (oI c * s) ^ 3 = a * s ^ 3 := by
  have I4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  fin_cases c
  · change Complex.I * a * (Complex.I * s) ^ 3 = _; linear_combination a * s ^ 3 * I4
  · change 1 * a * (1 * s) ^ 3 = _; ring
  · change Complex.I * a * (Complex.I * s) ^ 3 = _; linear_combination a * s ^ 3 * I4
  · change 1 * a * (1 * s) ^ 3 = _; ring
  · change Complex.I * a * (Complex.I * s) ^ 3 = _; linear_combination a * s ^ 3 * I4
  · change 1 * a * (1 * s) ^ 3 = _; ring

/-- **the values of the letters of a datum in the order of the chart** -/
theorem Good.valO {c : Fin 6} {x y : ℝ} {A2 A3 w2 w3 z2 z3 u v α1 α2 α3 σ1 σ2 σ3 : ℂ} {f V : ℝ} (g : Good c x y A2 A3 w2 w3 u v α1 α2 α3 σ1 σ2 σ3 f V) (hx : x ≠ 0) (hy : y ≠ 0)
    (hz2 : (x : ℂ) * z2 = w2) (hz3 : (y : ℂ) * z3 = w3) :
    ValO (ccOf c x y w2 w3 z2 z3 A2 A3) u v (oP c (α1 * σ1 ^ 3) (α2 * σ2 ^ 3) (α3 * σ3 ^ 3)) (oQ c (α1 * σ1 ^ 3) (α2 * σ2 ^ 3) (α3 * σ3 ^ 3)) (oJ c (α1 * σ1 ^ 3) (α2 * σ2 ^ 3) (α3 * σ3 ^ 3)) f V := by
  obtain ⟨-, -, -, row, vals, -⟩ := g
  obtain ⟨D1, D2, D3, th, E1, E2, E3, EV⟩ := vals
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
  unfold RRr at row
  unfold d1v NN gg at D1
  unfold d2v NN gg at D2
  unfold d3v NN gg at D3
  unfold s1v gg at E1
  unfold s2v gg at E2
  unfold s3v gg at E3
  -- the rows of the energy divided by the masses
  have E2' : A2 * th = (y : ℂ) * ((cX2 c u v * cX3 c u v) ^ 3 * (α1 * σ1 ^ 3)) * (A2 - A3) - (cX1 c u v * cX2 c u v) ^ 3 * (α3 * σ3 ^ 3) * (1 - A2) + f * (z2 * cX2 c u v ^ 3) := by
    apply mul_left_cancel₀ hx'
    rw [E2, ← hz2]; ring
  have E3' : A3 * th = (cX3 c u v * cX1 c u v) ^ 3 * (α2 * σ2 ^ 3) * (A3 - 1) - (x : ℂ) * ((cX2 c u v * cX3 c u v) ^ 3 * (α1 * σ1 ^ 3)) * (A2 - A3) + f * (z3 * cX3 c u v ^ 3) := by
    apply mul_left_cancel₀ hy'
    rw [E3, ← hz3]; ring
  clear E2 E3
  fin_cases c
  · change (A3 * u ^ 2 - A2 * v ^ 2) * (v * u) * (α1 * σ1 ^ 3) + A2 * (1 ^ 2 - A3 * u ^ 2) * (u * 1) * (α2 * σ2 ^ 3) + A3 * (A2 * v ^ 2 - 1 ^ 2) * (1 * v) * (α3 * σ3 ^ 3) = 0 at row
    change (f : ℂ) * ((y : ℂ) * A3 * (w2 * v ^ 3) - x * A2 * (w3 * u ^ 3)) = (x : ℂ) * y * (1 * (A2 - A3) * ((v * u) ^ 3 * (α1 * σ1 ^ 3)) + A2 * (A3 - 1) * ((u * 1) ^ 3 * (α2 * σ2 ^ 3)) + A3 * (1 - A2) * ((1 * v) ^ 3 * (α3 * σ3 ^ 3))) at D1
    change (f : ℂ) * (w3 * u ^ 3 - (y : ℂ) * A3 * 1 ^ 3) = (x : ℂ) * y * (1 * (A2 - A3) * ((v * u) ^ 3 * (α1 * σ1 ^ 3)) + A2 * (A3 - 1) * ((u * 1) ^ 3 * (α2 * σ2 ^ 3)) + A3 * (1 - A2) * ((1 * v) ^ 3 * (α3 * σ3 ^ 3))) at D2
    change (f : ℂ) * ((x : ℂ) * A2 * 1 ^ 3 - w2 * v ^ 3) = (x : ℂ) * y * (1 * (A2 - A3) * ((v * u) ^ 3 * (α1 * σ1 ^ 3)) + A2 * (A3 - 1) * ((u * 1) ^ 3 * (α2 * σ2 ^ 3)) + A3 * (1 - A2) * ((1 * v) ^ 3 * (α3 * σ3 ^ 3))) at D3
    change th = (x : ℂ) * ((1 * v) ^ 3 * (α3 * σ3 ^ 3)) * (1 - A2) - y * ((u * 1) ^ 3 * (α2 * σ2 ^ 3)) * (A3 - 1) + f * 1 ^ 3 at E1
    change A2 * th = (y : ℂ) * ((v * u) ^ 3 * (α1 * σ1 ^ 3)) * (A2 - A3) - (1 * v) ^ 3 * (α3 * σ3 ^ 3) * (1 - A2) + f * (z2 * v ^ 3) at E2'
    change A3 * th = (u * 1) ^ 3 * (α2 * σ2 ^ 3) * (A3 - 1) - (x : ℂ) * ((v * u) ^ 3 * (α1 * σ1 ^ 3)) * (A2 - A3) + f * (z3 * u ^ 3) at E3'
    change ∀ c1 c2 c3 : ℂ, 1 ^ 2 * c1 = 1 → v ^ 2 * c2 = 1 → u ^ 2 * c3 = 1 → (V : ℂ) = th ^ 2 * (c1 + x * A2 * c2 + y * A3 * c3) ^ 3 at EV
    refine ⟨fun D hD => ?_, ?_, th, ?_, ?_, ?_, ?_⟩
    · rcases hD with rfl | rfl | rfl
      · change (f : ℂ) * ((x : ℂ) * A2 * (w3 * u ^ 3) - (y : ℂ) * A3 * (w2 * v ^ 3)) = (x : ℂ) * y * (1 * (A3 - A2) * ((u * v) ^ 3 * (α1 * σ1 ^ 3)) + A3 * (A2 - 1) * (v ^ 3 * (α3 * σ3 ^ 3)) + A2 * (1 - A3) * (u ^ 3 * (α2 * σ2 ^ 3))); linear_combination -D1
      · change (f : ℂ) * (1 * 1 * (w2 * v ^ 3) - (x : ℂ) * A2 * 1) = (x : ℂ) * y * (1 * (A3 - A2) * ((u * v) ^ 3 * (α1 * σ1 ^ 3)) + A3 * (A2 - 1) * (v ^ 3 * (α3 * σ3 ^ 3)) + A2 * (1 - A3) * (u ^ 3 * (α2 * σ2 ^ 3))); linear_combination -D3
      · change (f : ℂ) * ((y : ℂ) * A3 * 1 - 1 * 1 * (w3 * u ^ 3)) = (x : ℂ) * y * (1 * (A3 - A2) * ((u * v) ^ 3 * (α1 * σ1 ^ 3)) + A3 * (A2 - 1) * (v ^ 3 * (α3 * σ3 ^ 3)) + A2 * (1 - A3) * (u ^ 3 * (α2 * σ2 ^ 3))); linear_combination -D2
    · change 1 * (A2 * v ^ 2 - A3 * u ^ 2) * (u * v) * (α1 * σ1 ^ 3) + A3 * (1 - A2 * v ^ 2) * v * (α3 * σ3 ^ 3) + A2 * (A3 * u ^ 2 - 1) * u * (α2 * σ2 ^ 3) = 0; linear_combination -row
    · change th * 1 = (y : ℂ) * (1 - A3) * (u ^ 3 * (α2 * σ2 ^ 3)) - (x : ℂ) * (A2 - 1) * (v ^ 3 * (α3 * σ3 ^ 3)) + f * 1; linear_combination E1
    · change th * A3 = u ^ 3 * ((x : ℂ) * (A3 - A2) * (v ^ 3 * (α1 * σ1 ^ 3)) - 1 * (1 - A3) * (α2 * σ2 ^ 3) + f * z3); linear_combination E3'
    · change th * A2 = v ^ 3 * (1 * (A2 - 1) * (α3 * σ3 ^ 3) - (y : ℂ) * (A3 - A2) * (u ^ 3 * (α1 * σ1 ^ 3)) + f * z2); linear_combination E2'
    · intro cq cj h1 h2
      change (V : ℂ) = th ^ 2 * (1 * 1 + (y : ℂ) * A3 * cq + (x : ℂ) * A2 * cj) ^ 3
      rw [EV 1 cj cq (by norm_num) h2 h1]; ring
  · change (A3 * v ^ 2 - A2 * u ^ 2) * (u * v) * (α1 * σ1 ^ 3) + A2 * (1 ^ 2 - A3 * v ^ 2) * (v * 1) * (α2 * σ2 ^ 3) + A3 * (A2 * u ^ 2 - 1 ^ 2) * (1 * u) * (α3 * σ3 ^ 3) = 0 at row
    change (f : ℂ) * ((y : ℂ) * A3 * (w2 * u ^ 3) - x * A2 * (w3 * v ^ 3)) = (x : ℂ) * y * (1 * (A2 - A3) * ((u * v) ^ 3 * (α1 * σ1 ^ 3)) + A2 * (A3 - 1) * ((v * 1) ^ 3 * (α2 * σ2 ^ 3)) + A3 * (1 - A2) * ((1 * u) ^ 3 * (α3 * σ3 ^ 3))) at D1
    change (f : ℂ) * (w3 * v ^ 3 - (y : ℂ) * A3 * 1 ^ 3) = (x : ℂ) * y * (1 * (A2 - A3) * ((u * v) ^ 3 * (α1 * σ1 ^ 3)) + A2 * (A3 - 1) * ((v * 1) ^ 3 * (α2 * σ2 ^ 3)) + A3 * (1 - A2) * ((1 * u) ^ 3 * (α3 * σ3 ^ 3))) at D2
    change (f : ℂ) * ((x : ℂ) * A2 * 1 ^ 3 - w2 * u ^ 3) = (x : ℂ) * y * (1 * (A2 - A3) * ((u * v) ^ 3 * (α1 * σ1 ^ 3)) + A2 * (A3 - 1) * ((v * 1) ^ 3 * (α2 * σ2 ^ 3)) + A3 * (1 - A2) * ((1 * u) ^ 3 * (α3 * σ3 ^ 3))) at D3
    change th = (x : ℂ) * ((1 * u) ^ 3 * (α3 * σ3 ^ 3)) * (1 - A2) - y * ((v * 1) ^ 3 * (α2 * σ2 ^ 3)) * (A3 - 1) + f * 1 ^ 3 at E1
    change A2 * th = (y : ℂ) * ((u * v) ^ 3 * (α1 * σ1 ^ 3)) * (A2 - A3) - (1 * u) ^ 3 * (α3 * σ3 ^ 3) * (1 - A2) + f * (z2 * u ^ 3) at E2'
    change A3 * th = (v * 1) ^ 3 * (α2 * σ2 ^ 3) * (A3 - 1) - (x : ℂ) * ((u * v) ^ 3 * (α1 * σ1 ^ 3)) * (A2 - A3) + f * (z3 * v ^ 3) at E3'
    change ∀ c1 c2 c3 : ℂ, 1 ^ 2 * c1 = 1 → u ^ 2 * c2 = 1 → v ^ 2 * c3 = 1 → (V : ℂ) = th ^ 2 * (c1 + x * A2 * c2 + y * A3 * c3) ^ 3 at EV
    refine ⟨fun D hD => ?_, ?_, th, ?_, ?_, ?_, ?_⟩
    · rcases hD with rfl | rfl | rfl
      · change (f : ℂ) * ((y : ℂ) * A3 * (w2 * u ^ 3) - (x : ℂ) * A2 * (w3 * v ^ 3)) = (x : ℂ) * y * (1 * (A2 - A3) * ((u * v) ^ 3 * (α1 * σ1 ^ 3)) + A2 * (A3 - 1) * (v ^ 3 * (α2 * σ2 ^ 3)) + A3 * (1 - A2) * (u ^ 3 * (α3 * σ3 ^ 3))); linear_combination D1
      · change (f : ℂ) * (1 * 1 * (w3 * v ^ 3) - (y : ℂ) * A3 * 1) = (x : ℂ) * y * (1 * (A2 - A3) * ((u * v) ^ 3 * (α1 * σ1 ^ 3)) + A2 * (A3 - 1) * (v ^ 3 * (α2 * σ2 ^ 3)) + A3 * (1 - A2) * (u ^ 3 * (α3 * σ3 ^ 3))); linear_combination D2
      · change (f : ℂ) * ((x : ℂ) * A2 * 1 - 1 * 1 * (w2 * u ^ 3)) = (x : ℂ) * y * (1 * (A2 - A3) * ((u * v) ^ 3 * (α1 * σ1 ^ 3)) + A2 * (A3 - 1) * (v ^ 3 * (α2 * σ2 ^ 3)) + A3 * (1 - A2) * (u ^ 3 * (α3 * σ3 ^ 3))); linear_combination D3
    · change 1 * (A3 * v ^ 2 - A2 * u ^ 2) * (u * v) * (α1 * σ1 ^ 3) + A2 * (1 - A3 * v ^ 2) * v * (α2 * σ2 ^ 3) + A3 * (A2 * u ^ 2 - 1) * u * (α3 * σ3 ^ 3) = 0; linear_combination row
    · change th * 1 = (x : ℂ) * (1 - A2) * (u ^ 3 * (α3 * σ3 ^ 3)) - (y : ℂ) * (A3 - 1) * (v ^ 3 * (α2 * σ2 ^ 3)) + f * 1; linear_combination E1
    · change th * A2 = u ^ 3 * ((y : ℂ) * (A2 - A3) * (v ^ 3 * (α1 * σ1 ^ 3)) - 1 * (1 - A2) * (α3 * σ3 ^ 3) + f * z2); linear_combination E2'
    · change th * A3 = v ^ 3 * (1 * (A3 - 1) * (α2 * σ2 ^ 3) - (x : ℂ) * (A2 - A3) * (u ^ 3 * (α1 * σ1 ^ 3)) + f * z3); linear_combination E3'
    · intro cq cj h1 h2
      change (V : ℂ) = th ^ 2 * (1 * 1 + (x : ℂ) * A2 * cq + (y : ℂ) * A3 * cj) ^ 3
      rw [EV 1 cq cj (by norm_num) h1 h2]; ring
  · change (A3 * v ^ 2 - A2 * 1 ^ 2) * (1 * v) * (α1 * σ1 ^ 3) + A2 * (u ^ 2 - A3 * v ^ 2) * (v * u) * (α2 * σ2 ^ 3) + A3 * (A2 * 1 ^ 2 - u ^ 2) * (u * 1) * (α3 * σ3 ^ 3) = 0 at row
    change (f : ℂ) * ((y : ℂ) * A3 * (w2 * 1 ^ 3) - x * A2 * (w3 * v ^ 3)) = (x : ℂ) * y * (1 * (A2 - A3) * ((1 * v) ^ 3 * (α1 * σ1 ^ 3)) + A2 * (A3 - 1) * ((v * u) ^ 3 * (α2 * σ2 ^ 3)) + A3 * (1 - A2) * ((u * 1) ^ 3 * (α3 * σ3 ^ 3))) at D1
    change (f : ℂ) * (w3 * v ^ 3 - (y : ℂ) * A3 * u ^ 3) = (x : ℂ) * y * (1 * (A2 - A3) * ((1 * v) ^ 3 * (α1 * σ1 ^ 3)) + A2 * (A3 - 1) * ((v * u) ^ 3 * (α2 * σ2 ^ 3)) + A3 * (1 - A2) * ((u * 1) ^ 3 * (α3 * σ3 ^ 3))) at D2
    change (f : ℂ) * ((x : ℂ) * A2 * u ^ 3 - w2 * 1 ^ 3) = (x : ℂ) * y * (1 * (A2 - A3) * ((1 * v) ^ 3 * (α1 * σ1 ^ 3)) + A2 * (A3 - 1) * ((v * u) ^ 3 * (α2 * σ2 ^ 3)) + A3 * (1 - A2) * ((u * 1) ^ 3 * (α3 * σ3 ^ 3))) at D3
    change th = (x : ℂ) * ((u * 1) ^ 3 * (α3 * σ3 ^ 3)) * (1 - A2) - y * ((v * u) ^ 3 * (α2 * σ2 ^ 3)) * (A3 - 1) + f * u ^ 3 at E1
    change A2 * th = (y : ℂ) * ((1 * v) ^ 3 * (α1 * σ1 ^ 3)) * (A2 - A3) - (u * 1) ^ 3 * (α3 * σ3 ^ 3) * (1 - A2) + f * (z2 * 1 ^ 3) at E2'
    change A3 * th = (v * u) ^ 3 * (α2 * σ2 ^ 3) * (A3 - 1) - (x : ℂ) * ((1 * v) ^ 3 * (α1 * σ1 ^ 3)) * (A2 - A3) + f * (z3 * v ^ 3) at E3'
    change ∀ c1 c2 c3 : ℂ, u ^ 2 * c1 = 1 → 1 ^ 2 * c2 = 1 → v ^ 2 * c3 = 1 → (V : ℂ) = th ^ 2 * (c1 + x * A2 * c2 + y * A3 * c3) ^ 3 at EV
    refine ⟨fun D hD => ?_, ?_, th, ?_, ?_, ?_, ?_⟩
    · rcases hD with rfl | rfl | rfl
      · change (f : ℂ) * ((y : ℂ) * A3 * (1 * u ^ 3) - 1 * 1 * (w3 * v ^ 3)) = (x : ℂ) * y * (A2 * (1 - A3) * ((u * v) ^ 3 * (α2 * σ2 ^ 3)) + 1 * (A3 - A2) * (v ^ 3 * (α1 * σ1 ^ 3)) + A3 * (A2 - 1) * (u ^ 3 * (α3 * σ3 ^ 3))); linear_combination -D2
      · change (f : ℂ) * ((x : ℂ) * A2 * (w3 * v ^ 3) - (y : ℂ) * A3 * w2) = (x : ℂ) * y * (A2 * (1 - A3) * ((u * v) ^ 3 * (α2 * σ2 ^ 3)) + 1 * (A3 - A2) * (v ^ 3 * (α1 * σ1 ^ 3)) + A3 * (A2 - 1) * (u ^ 3 * (α3 * σ3 ^ 3))); linear_combination -D1
      · change (f : ℂ) * (1 * 1 * w2 - (x : ℂ) * A2 * (1 * u ^ 3)) = (x : ℂ) * y * (A2 * (1 - A3) * ((u * v) ^ 3 * (α2 * σ2 ^ 3)) + 1 * (A3 - A2) * (v ^ 3 * (α1 * σ1 ^ 3)) + A3 * (A2 - 1) * (u ^ 3 * (α3 * σ3 ^ 3))); linear_combination -D3
    · change A2 * (A3 * v ^ 2 - 1 * u ^ 2) * (u * v) * (α2 * σ2 ^ 3) + 1 * (A2 - A3 * v ^ 2) * v * (α1 * σ1 ^ 3) + A3 * (1 * u ^ 2 - A2) * u * (α3 * σ3 ^ 3) = 0; linear_combination -row
    · change th * A2 = 1 * (A2 - 1) * (u ^ 3 * (α3 * σ3 ^ 3)) - (y : ℂ) * (A3 - A2) * (v ^ 3 * (α1 * σ1 ^ 3)) + f * z2; linear_combination E2'
    · change th * 1 = u ^ 3 * ((y : ℂ) * (1 - A3) * (v ^ 3 * (α2 * σ2 ^ 3)) - (x : ℂ) * (A2 - 1) * (α3 * σ3 ^ 3) + f * 1); linear_combination E1
    · change th * A3 = v ^ 3 * ((x : ℂ) * (A3 - A2) * (α1 * σ1 ^ 3) - 1 * (1 - A3) * (u ^ 3 * (α2 * σ2 ^ 3)) + f * z3); linear_combination E3'
    · intro cq cj h1 h2
      change (V : ℂ) = th ^ 2 * ((x : ℂ) * A2 + 1 * 1 * cq + (y : ℂ) * A3 * cj) ^ 3
      rw [EV cq 1 cj h1 (by norm_num) h2]; ring
  · change (A3 * u ^ 2 - A2 * 1 ^ 2) * (1 * u) * (α1 * σ1 ^ 3) + A2 * (v ^ 2 - A3 * u ^ 2) * (u * v) * (α2 * σ2 ^ 3) + A3 * (A2 * 1 ^ 2 - v ^ 2) * (v * 1) * (α3 * σ3 ^ 3) = 0 at row
    change (f : ℂ) * ((y : ℂ) * A3 * (w2 * 1 ^ 3) - x * A2 * (w3 * u ^ 3)) = (x : ℂ) * y * (1 * (A2 - A3) * ((1 * u) ^ 3 * (α1 * σ1 ^ 3)) + A2 * (A3 - 1) * ((u * v) ^ 3 * (α2 * σ2 ^ 3)) + A3 * (1 - A2) * ((v * 1) ^ 3 * (α3 * σ3 ^ 3))) at D1
    change (f : ℂ) * (w3 * u ^ 3 - (y : ℂ) * A3 * v ^ 3) = (x : ℂ) * y * (1 * (A2 - A3) * ((1 * u) ^ 3 * (α1 * σ1 ^ 3)) + A2 * (A3 - 1) * ((u * v) ^ 3 * (α2 * σ2 ^ 3)) + A3 * (1 - A2) * ((v * 1) ^ 3 * (α3 * σ3 ^ 3))) at D2
    change (f : ℂ) * ((x : ℂ) * A2 * v ^ 3 - w2 * 1 ^ 3) = (x : ℂ) * y * (1 * (A2 - A3) * ((1 * u) ^ 3 * (α1 * σ1 ^ 3)) + A2 * (A3 - 1) * ((u * v) ^ 3 * (α2 * σ2 ^ 3)) + A3 * (1 - A2) * ((v * 1) ^ 3 * (α3 * σ3 ^ 3))) at D3
    change th = (x : ℂ) * ((v * 1) ^ 3 * (α3 * σ3 ^ 3)) * (1 - A2) - y * ((u * v) ^ 3 * (α2 * σ2 ^ 3)) * (A3 - 1) + f * v ^ 3 at E1
    change A2 * th = (y : ℂ) * ((1 * u) ^ 3 * (α1 * σ1 ^ 3)) * (A2 - A3) - (v * 1) ^ 3 * (α3 * σ3 ^ 3) * (1 - A2) + f * (z2 * 1 ^ 3) at E2'
    change A3 * th = (u * v) ^ 3 * (α2 * σ2 ^ 3) * (A3 - 1) - (x : ℂ) * ((1 * u) ^ 3 * (α1 * σ1 ^ 3)) * (A2 - A3) + f * (z3 * u ^ 3) at E3'
    change ∀ c1 c2 c3 : ℂ, v ^ 2 * c1 = 1 → 1 ^ 2 * c2 = 1 → u ^ 2 * c3 = 1 → (V : ℂ) = th ^ 2 * (c1 + x * A2 * c2 + y * A3 * c3) ^ 3 at EV
    refine ⟨fun D hD => ?_, ?_, th, ?_, ?_, ?_, ?_⟩
    · rcases hD with rfl | rfl | rfl
      · change (f : ℂ) * (1 * 1 * (w3 * u ^ 3) - (y : ℂ) * A3 * (1 * v ^ 3)) = (x : ℂ) * y * (A2 * (A3 - 1) * ((u * v) ^ 3 * (α2 * σ2 ^ 3)) + A3 * (1 - A2) * (v ^ 3 * (α3 * σ3 ^ 3)) + 1 * (A2 - A3) * (u ^ 3 * (α1 * σ1 ^ 3))); linear_combination D2
      · change (f : ℂ) * ((x : ℂ) * A2 * (1 * v ^ 3) - 1 * 1 * w2) = (x : ℂ) * y * (A2 * (A3 - 1) * ((u * v) ^ 3 * (α2 * σ2 ^ 3)) + A3 * (1 - A2) * (v ^ 3 * (α3 * σ3 ^ 3)) + 1 * (A2 - A3) * (u ^ 3 * (α1 * σ1 ^ 3))); linear_combination D3
      · change (f : ℂ) * ((y : ℂ) * A3 * w2 - (x : ℂ) * A2 * (w3 * u ^ 3)) = (x : ℂ) * y * (A2 * (A3 - 1) * ((u * v) ^ 3 * (α2 * σ2 ^ 3)) + A3 * (1 - A2) * (v ^ 3 * (α3 * σ3 ^ 3)) + 1 * (A2 - A3) * (u ^ 3 * (α1 * σ1 ^ 3))); linear_combination D1
    · change A2 * (1 * v ^ 2 - A3 * u ^ 2) * (u * v) * (α2 * σ2 ^ 3) + A3 * (A2 - 1 * v ^ 2) * v * (α3 * σ3 ^ 3) + 1 * (A3 * u ^ 2 - A2) * u * (α1 * σ1 ^ 3) = 0; linear_combination row
    · change th * A2 = (y : ℂ) * (A2 - A3) * (u ^ 3 * (α1 * σ1 ^ 3)) - 1 * (1 - A2) * (v ^ 3 * (α3 * σ3 ^ 3)) + f * z2; linear_combination E2'
    · change th * A3 = u ^ 3 * (1 * (A3 - 1) * (v ^ 3 * (α2 * σ2 ^ 3)) - (x : ℂ) * (A2 - A3) * (α1 * σ1 ^ 3) + f * z3); linear_combination E3'
    · change th * 1 = v ^ 3 * ((x : ℂ) * (1 - A2) * (α3 * σ3 ^ 3) - (y : ℂ) * (A3 - 1) * (u ^ 3 * (α2 * σ2 ^ 3)) + f * 1); linear_combination E1
    · intro cq cj h1 h2
      change (V : ℂ) = th ^ 2 * ((x : ℂ) * A2 + (y : ℂ) * A3 * cq + 1 * 1 * cj) ^ 3
      rw [EV cj 1 cq h2 (by norm_num) h1]; ring
  · change (A3 * 1 ^ 2 - A2 * u ^ 2) * (u * 1) * (α1 * σ1 ^ 3) + A2 * (v ^ 2 - A3 * 1 ^ 2) * (1 * v) * (α2 * σ2 ^ 3) + A3 * (A2 * u ^ 2 - v ^ 2) * (v * u) * (α3 * σ3 ^ 3) = 0 at row
    change (f : ℂ) * ((y : ℂ) * A3 * (w2 * u ^ 3) - x * A2 * (w3 * 1 ^ 3)) = (x : ℂ) * y * (1 * (A2 - A3) * ((u * 1) ^ 3 * (α1 * σ1 ^ 3)) + A2 * (A3 - 1) * ((1 * v) ^ 3 * (α2 * σ2 ^ 3)) + A3 * (1 - A2) * ((v * u) ^ 3 * (α3 * σ3 ^ 3))) at D1
    change (f : ℂ) * (w3 * 1 ^ 3 - (y : ℂ) * A3 * v ^ 3) = (x : ℂ) * y * (1 * (A2 - A3) * ((u * 1) ^ 3 * (α1 * σ1 ^ 3)) + A2 * (A3 - 1) * ((1 * v) ^ 3 * (α2 * σ2 ^ 3)) + A3 * (1 - A2) * ((v * u) ^ 3 * (α3 * σ3 ^ 3))) at D2
    change (f : ℂ) * ((x : ℂ) * A2 * v ^ 3 - w2 * u ^ 3) = (x : ℂ) * y * (1 * (A2 - A3) * ((u * 1) ^ 3 * (α1 * σ1 ^ 3)) + A2 * (A3 - 1) * ((1 * v) ^ 3 * (α2 * σ2 ^ 3)) + A3 * (1 - A2) * ((v * u) ^ 3 * (α3 * σ3 ^ 3))) at D3
    change th = (x : ℂ) * ((v * u) ^ 3 * (α3 * σ3 ^ 3)) * (1 - A2) - y * ((1 * v) ^ 3 * (α2 * σ2 ^ 3)) * (A3 - 1) + f * v ^ 3 at E1
    change A2 * th = (y : ℂ) * ((u * 1) ^ 3 * (α1 * σ1 ^ 3)) * (A2 - A3) - (v * u) ^ 3 * (α3 * σ3 ^ 3) * (1 - A2) + f * (z2 * u ^ 3) at E2'
    change A3 * th = (1 * v) ^ 3 * (α2 * σ2 ^ 3) * (A3 - 1) - (x : ℂ) * ((u * 1) ^ 3 * (α1 * σ1 ^ 3)) * (A2 - A3) + f * (z3 * 1 ^ 3) at E3'
    change ∀ c1 c2 c3 : ℂ, v ^ 2 * c1 = 1 → u ^ 2 * c2 = 1 → 1 ^ 2 * c3 = 1 → (V : ℂ) = th ^ 2 * (c1 + x * A2 * c2 + y * A3 * c3) ^ 3 at EV
    refine ⟨fun D hD => ?_, ?_, th, ?_, ?_, ?_, ?_⟩
    · rcases hD with rfl | rfl | rfl
      · change (f : ℂ) * (1 * 1 * (w2 * u ^ 3) - (x : ℂ) * A2 * (1 * v ^ 3)) = (x : ℂ) * y * (A3 * (A2 - 1) * ((u * v) ^ 3 * (α3 * σ3 ^ 3)) + A2 * (1 - A3) * (v ^ 3 * (α2 * σ2 ^ 3)) + 1 * (A3 - A2) * (u ^ 3 * (α1 * σ1 ^ 3))); linear_combination -D3
      · change (f : ℂ) * ((y : ℂ) * A3 * (1 * v ^ 3) - 1 * 1 * w3) = (x : ℂ) * y * (A3 * (A2 - 1) * ((u * v) ^ 3 * (α3 * σ3 ^ 3)) + A2 * (1 - A3) * (v ^ 3 * (α2 * σ2 ^ 3)) + 1 * (A3 - A2) * (u ^ 3 * (α1 * σ1 ^ 3))); linear_combination -D2
      · change (f : ℂ) * ((x : ℂ) * A2 * w3 - (y : ℂ) * A3 * (w2 * u ^ 3)) = (x : ℂ) * y * (A3 * (A2 - 1) * ((u * v) ^ 3 * (α3 * σ3 ^ 3)) + A2 * (1 - A3) * (v ^ 3 * (α2 * σ2 ^ 3)) + 1 * (A3 - A2) * (u ^ 3 * (α1 * σ1 ^ 3))); linear_combination -D1
    · change A3 * (1 * v ^ 2 - A2 * u ^ 2) * (u * v) * (α3 * σ3 ^ 3) + A2 * (A3 - 1 * v ^ 2) * v * (α2 * σ2 ^ 3) + 1 * (A2 * u ^ 2 - A3) * u * (α1 * σ1 ^ 3) = 0; linear_combination -row
    · change th * A3 = (x : ℂ) * (A3 - A2) * (u ^ 3 * (α1 * σ1 ^ 3)) - 1 * (1 - A3) * (v ^ 3 * (α2 * σ2 ^ 3)) + f * z3; linear_combination E3'
    · change th * A2 = u ^ 3 * (1 * (A2 - 1) * (v ^ 3 * (α3 * σ3 ^ 3)) - (y : ℂ) * (A3 - A2) * (α1 * σ1 ^ 3) + f * z2); linear_combination E2'
    · change th * 1 = v ^ 3 * ((y : ℂ) * (1 - A3) * (α2 * σ2 ^ 3) - (x : ℂ) * (A2 - 1) * (u ^ 3 * (α3 * σ3 ^ 3)) + f * 1); linear_combination E1
    · intro cq cj h1 h2
      change (V : ℂ) = th ^ 2 * ((y : ℂ) * A3 + (x : ℂ) * A2 * cq + 1 * 1 * cj) ^ 3
      rw [EV cj cq 1 h2 h1 (by norm_num)]; ring
  · change (A3 * 1 ^ 2 - A2 * v ^ 2) * (v * 1) * (α1 * σ1 ^ 3) + A2 * (u ^ 2 - A3 * 1 ^ 2) * (1 * u) * (α2 * σ2 ^ 3) + A3 * (A2 * v ^ 2 - u ^ 2) * (u * v) * (α3 * σ3 ^ 3) = 0 at row
    change (f : ℂ) * ((y : ℂ) * A3 * (w2 * v ^ 3) - x * A2 * (w3 * 1 ^ 3)) = (x : ℂ) * y * (1 * (A2 - A3) * ((v * 1) ^ 3 * (α1 * σ1 ^ 3)) + A2 * (A3 - 1) * ((1 * u) ^ 3 * (α2 * σ2 ^ 3)) + A3 * (1 - A2) * ((u * v) ^ 3 * (α3 * σ3 ^ 3))) at D1
    change (f : ℂ) * (w3 * 1 ^ 3 - (y : ℂ) * A3 * u ^ 3) = (x : ℂ) * y * (1 * (A2 - A3) * ((v * 1) ^ 3 * (α1 * σ1 ^ 3)) + A2 * (A3 - 1) * ((1 * u) ^ 3 * (α2 * σ2 ^ 3)) + A3 * (1 - A2) * ((u * v) ^ 3 * (α3 * σ3 ^ 3))) at D2
    change (f : ℂ) * ((x : ℂ) * A2 * u ^ 3 - w2 * v ^ 3) = (x : ℂ) * y * (1 * (A2 - A3) * ((v * 1) ^ 3 * (α1 * σ1 ^ 3)) + A2 * (A3 - 1) * ((1 * u) ^ 3 * (α2 * σ2 ^ 3)) + A3 * (1 - A2) * ((u * v) ^ 3 * (α3 * σ3 ^ 3))) at D3
    change th = (x : ℂ) * ((u * v) ^ 3 * (α3 * σ3 ^ 3)) * (1 - A2) - y * ((1 * u) ^ 3 * (α2 * σ2 ^ 3)) * (A3 - 1) + f * u ^ 3 at E1
    change A2 * th = (y : ℂ) * ((v * 1) ^ 3 * (α1 * σ1 ^ 3)) * (A2 - A3) - (u * v) ^ 3 * (α3 * σ3 ^ 3) * (1 - A2) + f * (z2 * v ^ 3) at E2'
    change A3 * th = (1 * u) ^ 3 * (α2 * σ2 ^ 3) * (A3 - 1) - (x : ℂ) * ((v * 1) ^ 3 * (α1 * σ1 ^ 3)) * (A2 - A3) + f * (z3 * 1 ^ 3) at E3'
    change ∀ c1 c2 c3 : ℂ, u ^ 2 * c1 = 1 → v ^ 2 * c2 = 1 → 1 ^ 2 * c3 = 1 → (V : ℂ) = th ^ 2 * (c1 + x * A2 * c2 + y * A3 * c3) ^ 3 at EV
    refine ⟨fun D hD => ?_, ?_, th, ?_, ?_, ?_, ?_⟩
    · rcases hD with rfl | rfl | rfl
      · change (f : ℂ) * ((x : ℂ) * A2 * (1 * u ^ 3) - 1 * 1 * (w2 * v ^ 3)) = (x : ℂ) * y * (A3 * (1 - A2) * ((u * v) ^ 3 * (α3 * σ3 ^ 3)) + 1 * (A2 - A3) * (v ^ 3 * (α1 * σ1 ^ 3)) + A2 * (A3 - 1) * (u ^ 3 * (α2 * σ2 ^ 3))); linear_combination D3
      · change (f : ℂ) * ((y : ℂ) * A3 * (w2 * v ^ 3) - (x : ℂ) * A2 * w3) = (x : ℂ) * y * (A3 * (1 - A2) * ((u * v) ^ 3 * (α3 * σ3 ^ 3)) + 1 * (A2 - A3) * (v ^ 3 * (α1 * σ1 ^ 3)) + A2 * (A3 - 1) * (u ^ 3 * (α2 * σ2 ^ 3))); linear_combination D1
      · change (f : ℂ) * (1 * 1 * w3 - (y : ℂ) * A3 * (1 * u ^ 3)) = (x : ℂ) * y * (A3 * (1 - A2) * ((u * v) ^ 3 * (α3 * σ3 ^ 3)) + 1 * (A2 - A3) * (v ^ 3 * (α1 * σ1 ^ 3)) + A2 * (A3 - 1) * (u ^ 3 * (α2 * σ2 ^ 3))); linear_combination D2
    · change A3 * (A2 * v ^ 2 - 1 * u ^ 2) * (u * v) * (α3 * σ3 ^ 3) + 1 * (A3 - A2 * v ^ 2) * v * (α1 * σ1 ^ 3) + A2 * (1 * u ^ 2 - A3) * u * (α2 * σ2 ^ 3) = 0; linear_combination row
    · change th * A3 = 1 * (A3 - 1) * (u ^ 3 * (α2 * σ2 ^ 3)) - (x : ℂ) * (A2 - A3) * (v ^ 3 * (α1 * σ1 ^ 3)) + f * z3; linear_combination E3'
    · change th * 1 = u ^ 3 * ((x : ℂ) * (1 - A2) * (v ^ 3 * (α3 * σ3 ^ 3)) - (y : ℂ) * (A3 - 1) * (α2 * σ2 ^ 3) + f * 1); linear_combination E1
    · change th * A2 = v ^ 3 * ((y : ℂ) * (A2 - A3) * (α1 * σ1 ^ 3) - 1 * (1 - A2) * (u ^ 3 * (α3 * σ3 ^ 3)) + f * z2); linear_combination E2'
    · intro cq cj h1 h2
      change (V : ℂ) = th ^ 2 * ((y : ℂ) * A3 + 1 * 1 * cq + (x : ℂ) * A2 * cj) ^ 3
      rw [EV cq cj 1 h1 h2 (by norm_num)]; ring

/-! ## the real numbers -/

theorem hoelM_of {x y s φ V t g : ℝ} {b2 b3 : Bool} (hx : 0 < x) (hy : 0 < y) (hN : RealNum x y s b2 b3 φ V t) (h0 : 0 ≤ g) (hg : g ≤ t + 1 / t) :
    HoelM (x + y + x * y) (1 + x + y) g φ V := by
  have h := hoelG_of_real hx hy hN h0 hg
  have hφ := hN.φ_pos
  unfold HoelG at h
  unfold HoelM
  obtain ⟨K, hK⟩ : ∃ K, K = 1 + g ^ 3 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = g ^ 4 + g ^ 3 := ⟨_, rfl⟩
  rw [← hK, ← hP] at h ⊢
  have e1 : ((x + y + x * y) * (1 / φ) ^ 2 + K * (1 + x + y) * (1 / φ) + P) ^ 3 = (1 / φ) ^ 6 * (x + y + x * y + K * (1 + x + y) * φ + P * φ ^ 2) ^ 3 := by field_simp
  have e2 : ((1 + x + y) * (1 / φ) + K) * (1 / φ) ^ 3 * (V / φ ^ 2) = (1 / φ) ^ 6 * ((1 + x + y + K * φ) * V) := by field_simp
  rw [e1, e2] at h
  exact le_of_mul_le_mul_left h (by positivity)

theorem numF_of {x y s φ V t g f : ℝ} {b2 b3 : Bool} (hx : 0 < x) (hy : 0 < y) (hN : RealNum x y s b2 b3 φ V t) (h0 : 0 ≤ g) (hg : g ≤ t + 1 / t) (hf : f = φ ∨ f = -φ) :
    NumF (x + y + x * y) (1 + x + y) g f V := by
  have hφ := hN.φ_pos
  have ha : |f| = φ := by rcases hf with h | h <;> rw [h] <;> simp [abs_of_pos hφ]
  refine ⟨fun h0 => ?_, hN.V_pos, by rw [ha]; exact hoelM_of hx hy hN h0 hg⟩
  rw [h0, abs_zero] at ha; linarith

end K40W

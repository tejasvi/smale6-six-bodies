import K40W.FoldLV1
import K40W.ClsV1

set_option autoImplicit false

/-!
# `K40W.FoldLV2` (k40Leaf1, 2026-12-23): the fold condition with the letters of a node, and the sign classes

* `FS`: the scalars of a mass point for the fold (logarithmic derivatives for `A2' = y`, `A3' = -x`); `jC`: the determinant of `K40W.LetO.fold` with the constants of the chart;
* **`DatO.fold`**: `jC = 0` for the letters of a datum; `jC_smul`: a common factor of the letters comes out as a square;
* **`dead_NoF`**: if `jC` is not 0 for the letters of a node with the signs of the pair `i`, the pair `i` is dead.
-/

namespace K40W

open K40F K40COV TrivSqZeroExt RGC.K40B.Chart

/-- logarithmic derivatives of `A2, A3, A2 - A3, A3 - 1, 1 - A2` for `A2' = y`, `A3' = -x` -/
structure FS (x y A2 A3 δ2 δ3 la1 la2 la3 : ℂ) : Prop where
  e2 : δ2 * A2 = y
  e3 : δ3 * A3 = -x
  g1 : la1 * (A2 - A3) = x + y
  g2 : la2 * (A3 - 1) = -x
  g3 : la3 * (1 - A2) = -y

/-- the determinant of the relation and the light mass in two directions -/
def jG (B Bq Bj g D u v hp hq hj : ℂ) (E1 E2 : DV) : ℂ := rdV B Bq Bj u v hp hq hj E1 * fdV B g D u v hq hj E2 - rdV B Bq Bj u v hp hq hj E2 * fdV B g D u v hq hj E1

theorem jG_smul (B Bq Bj g D u v hp hq hj t : ℂ) (E1 E2 : DV) : jG B Bq Bj g D u v (t * hp) (t * hq) (t * hj) E1 E2 = t ^ 2 * jG B Bq Bj g D u v hp hq hj E1 E2 := by
  unfold jG rdV fdV; ring

/-- the constants of the denominator of the light mass -/
noncomputable def CC.D0 (C : CC) : ℂ := -(C.mq * C.Aq * C.wp / (C.M * (C.Ap * C.Aq * C.Aj)))
noncomputable def CC.D1 (C : CC) : ℂ := -(C.mp * C.Ap * C.wq / (C.M * (C.Ap * C.Aq * C.Aj)))

/-- the first direction at a point of the chart -/
noncomputable def CC.E1 (C : CC) (δp δq δj lap laq laj u v : ℂ) : DV := dvG C.Ap C.Aq C.Aj δp δq δj C.D0 C.D1 lap laq laj u v (v ^ 2 - u ^ 2)⁻¹ (1 - v ^ 2)⁻¹ (u ^ 2 - 1)⁻¹ 6 (δq - δp) (δj - δp)
/-- the second direction at a point of the chart -/
noncomputable def CC.E2 (C : CC) (δp δq δj lap laq laj u v : ℂ) : DV :=
  dvG C.Ap C.Aq C.Aj δp δq δj C.D0 C.D1 lap laq laj u v (v ^ 2 - u ^ 2)⁻¹ (1 - v ^ 2)⁻¹ (u ^ 2 - 1)⁻¹ 0 (-(C.D0 * (C.mp * C.Ap) + C.D1 * (C.mq * C.Aq) * u ^ 3)) (-(C.D1 * (C.mq * C.Aq) * u ^ 3))

/-- **the determinant with the constants of the chart** -/
noncomputable def jC (C : CC) (δp δq δj lap laq laj u v hp hq hj : ℂ) : ℂ :=
  jG (C.Ap * C.Aj * v ^ 2 - C.Ap * C.Aq * u ^ 2) (C.Ap * C.Aq - C.Aq * C.Aj * v ^ 2) (C.Aq * C.Aj * u ^ 2 - C.Ap * C.Aj) (gO C.Ap C.Aq C.Aj u v) (C.D0 - C.D1 * u ^ 3) u v hp hq hj (C.E1 δp δq δj lap laq laj u v) (C.E2 δp δq δj lap laq laj u v)

theorem jC_smul (C : CC) (δp δq δj lap laq laj u v hp hq hj t : ℂ) : jC C δp δq δj lap laq laj u v (t * hp) (t * hq) (t * hj) = t ^ 2 * jC C δp δq δj lap laq laj u v hp hq hj := jG_smul _ _ _ _ _ _ _ _ _ _ _ _ _

section La

variable {x y A2 A3 δ2 δ3 la1 la2 la3 : ℂ}

theorem FS.laP (F : FS x y A2 A3 δ2 δ3 la1 la2 la3) (c : Fin 6) : oP c la1 la2 la3 * (oQ c 1 A2 A3 - oJ c 1 A2 A3) = oQ c 0 δ2 δ3 * oQ c 1 A2 A3 - oJ c 0 δ2 δ3 * oJ c 1 A2 A3 := by
  fin_cases c
  · change la1 * (A3 - A2) = δ3 * A3 - δ2 * A2; linear_combination -F.g1 - F.e3 + F.e2
  · change la1 * (A2 - A3) = δ2 * A2 - δ3 * A3; linear_combination F.g1 - F.e2 + F.e3
  · change la2 * (1 - A3) = 0 * 1 - δ3 * A3; linear_combination -F.g2 + F.e3
  · change la2 * (A3 - 1) = δ3 * A3 - 0 * 1; linear_combination F.g2 - F.e3
  · change la3 * (A2 - 1) = δ2 * A2 - 0 * 1; linear_combination -F.g3 - F.e2
  · change la3 * (1 - A2) = 0 * 1 - δ2 * A2; linear_combination F.g3 + F.e2

theorem FS.laQ (F : FS x y A2 A3 δ2 δ3 la1 la2 la3) (c : Fin 6) : oQ c la1 la2 la3 * (oJ c 1 A2 A3 - oP c 1 A2 A3) = oJ c 0 δ2 δ3 * oJ c 1 A2 A3 - oP c 0 δ2 δ3 * oP c 1 A2 A3 := by
  fin_cases c
  · change la3 * (A2 - 1) = δ2 * A2 - 0 * 1; linear_combination -F.g3 - F.e2
  · change la2 * (A3 - 1) = δ3 * A3 - 0 * 1; linear_combination F.g2 - F.e3
  · change la1 * (A3 - A2) = δ3 * A3 - δ2 * A2; linear_combination -F.g1 - F.e3 + F.e2
  · change la3 * (1 - A2) = 0 * 1 - δ2 * A2; linear_combination F.g3 + F.e2
  · change la2 * (1 - A3) = 0 * 1 - δ3 * A3; linear_combination -F.g2 + F.e3
  · change la1 * (A2 - A3) = δ2 * A2 - δ3 * A3; linear_combination F.g1 - F.e2 + F.e3

theorem FS.laJ (F : FS x y A2 A3 δ2 δ3 la1 la2 la3) (c : Fin 6) : oJ c la1 la2 la3 * (oP c 1 A2 A3 - oQ c 1 A2 A3) = oP c 0 δ2 δ3 * oP c 1 A2 A3 - oQ c 0 δ2 δ3 * oQ c 1 A2 A3 := by
  fin_cases c
  · change la2 * (1 - A3) = 0 * 1 - δ3 * A3; linear_combination -F.g2 + F.e3
  · change la3 * (1 - A2) = 0 * 1 - δ2 * A2; linear_combination F.g3 + F.e2
  · change la3 * (A2 - 1) = δ2 * A2 - 0 * 1; linear_combination -F.g3 - F.e2
  · change la1 * (A2 - A3) = δ2 * A2 - δ3 * A3; linear_combination F.g1 - F.e2 + F.e3
  · change la1 * (A3 - A2) = δ3 * A3 - δ2 * A2; linear_combination -F.g1 - F.e3 + F.e2
  · change la2 * (A3 - 1) = δ3 * A3 - 0 * 1; linear_combination F.g2 - F.e3

end La

theorem oPQJ_ne {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (c : Fin 6) : oP c 1 a b ≠ 0 ∧ oQ c 1 a b ≠ 0 ∧ oJ c 1 a b ≠ 0 := by
  fin_cases c <;> refine ⟨?_, ?_, ?_⟩ <;> first | exact ha | exact hb | exact one_ne_zero

section Dat

variable {c : Fin 6} {x y s : ℝ} {b2 b3 : Bool} {A2 A3 w2 w3 z2 z3 α1 α2 α3 u v ρp ρq ρj δ2 δ3 la1 la2 la3 : ℂ} {σ : Sig} {l : Lam}

/-- **the fold condition of a datum with the letters in the order of the chart** -/
theorem DatO.fold (h : DatO c x y s b2 b3 A2 A3 w2 w3 α1 α2 α3 u v σ) (hx : 0 < x) (hy : 0 < y) (k2 : A2 * w2 ^ 2 = (x : ℂ) ^ 2) (k3 : A3 * w3 ^ 2 = (y : ℂ) ^ 2)
    (hc : wP c w2 w3 + wQ c w2 w3 * u ^ 3 + wJ c w2 w3 * v ^ 3 = 0) (hv : v ≠ 0) (a1 : α1 ^ 2 * (A2 - A3) ^ 3 = 1) (a2 : α2 ^ 2 * (A3 - 1) ^ 3 = 1) (a3 : α3 ^ 2 * (1 - A2) ^ 3 = 1)
    (F : FS (x : ℂ) (y : ℂ) A2 A3 δ2 δ3 la1 la2 la3) :
    jC (ccOf c x y w2 w3 z2 z3 A2 A3) (oP c 0 δ2 δ3) (oQ c 0 δ2 δ3) (oJ c 0 δ2 δ3) (oP c la1 la2 la3) (oQ c la1 la2 la3) (oJ c la1 la2 la3) u v (oI c * oP c α1 α2 α3 * σ.σ1 ^ 3) (oI c * oQ c α1 α2 α3 * σ.σ2 ^ 3)
      (oI c * oJ c α1 α2 α3 * σ.σ3 ^ 3) = 0 := by
  have x0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have y0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have nz {a b m : ℂ} (e : a * b ^ 2 = m ^ 2) (hm : m ≠ 0) : a ≠ 0 ∧ b ≠ 0 :=
    ⟨fun h0 => pow_ne_zero 2 hm (by rw [← e, h0, zero_mul]), fun h0 => pow_ne_zero 2 hm (by rw [← e, h0, zero_pow two_ne_zero, mul_zero])⟩
  obtain ⟨nA2, nw2⟩ := nz k2 x0
  obtain ⟨nA3, nw3⟩ := nz k3 y0
  have hO := h.1
  obtain ⟨-, -, -, nu, τ1, τ2, τ3, e1, e2, e3, G⟩ := h
  obtain ⟨B2, B3, t2, t3, Y, d1, d2, d3, s1, s2, s3, L⟩ := lift_let3 x0 y0 k2 k3 hc hv a1 a2 a3 G.d1 G.d2 G.d3
  have LO := letO_of G L F.e2 F.e3
  obtain ⟨np, nq, nj⟩ := oPQJ_ne nA2 nA3 c
  obtain ⟨wp, wq, wj⟩ := oPQJ_ne nw2 nw3 c
  have nM : (x : ℂ) * y * (oP c 1 A2 A3 * oQ c 1 A2 A3 * oJ c 1 A2 A3) ≠ 0 := mul_ne_zero (mul_ne_zero x0 y0) (mul_ne_zero (mul_ne_zero np nq) nj)
  have iv {a d : ℂ} (e : a ^ 2 * d = 1) : d⁻¹ * d = 1 := inv_mul_cancel₀ fun h0 => by rw [h0, mul_zero] at e; exact zero_ne_one e
  have P : PtO ((x : ℂ) * y) (oP c 1 (x : ℂ) (y : ℂ)) (oQ c 1 (x : ℂ) (y : ℂ)) (oP c 1 A2 A3) (oQ c 1 A2 A3) (oJ c 1 A2 A3) (oP c 0 δ2 δ3) (oQ c 0 δ2 δ3) (oJ c 0 δ2 δ3) (oP c 1 w2 w3) (oQ c 1 w2 w3) (oJ c 1 w2 w3) u v
      (ccOf c x y w2 w3 z2 z3 A2 A3).D0 (ccOf c x y w2 w3 z2 z3 A2 A3).D1 (oP c la1 la2 la3) (oQ c la1 la2 la3) (oJ c la1 la2 la3) (v ^ 2 - u ^ 2)⁻¹ (1 - v ^ 2)⁻¹ (u ^ 2 - 1)⁻¹ :=
    ⟨mul_ne_zero x0 y0, np, nq, nj, wp, wq, wj, hv, by unfold CC.D0; rw [neg_mul]; exact congrArg Neg.neg (div_mul_cancel₀ _ nM), by unfold CC.D1; rw [neg_mul]; exact congrArg Neg.neg (div_mul_cancel₀ _ nM), F.laP c, F.laQ c, F.laJ c,
      iv hO.dp, iv hO.dq, iv hO.dj⟩
  rw [e1, e2, e3, ← oP_cube, ← oQ_cube, ← oJ_cube]
  exact LO.fold P rfl rfl rfl rfl

/-- **a pair whose determinant is not 0 is dead** -/
theorem dead_NoF (h : DatO c x y s b2 b3 A2 A3 w2 w3 α1 α2 α3 u v σ) (hx : 0 < x) (hy : 0 < y) (k2 : A2 * w2 ^ 2 = (x : ℂ) ^ 2) (k3 : A3 * w3 ^ 2 = (y : ℂ) ^ 2)
    (hc : wP c w2 w3 + wQ c w2 w3 * u ^ 3 + wJ c w2 w3 * v ^ 3 = 0) (hv : v ≠ 0) (a1 : α1 ^ 2 * (A2 - A3) ^ 3 = 1) (a2 : α2 ^ 2 * (A3 - 1) ^ 3 = 1) (a3 : α3 ^ 2 * (1 - A2) ^ 3 = 1)
    (F : FS (x : ℂ) (y : ℂ) A2 A3 δ2 δ3 la1 la2 la3) (r1 : RootOf l.l1 (v ^ 2 - u ^ 2) ρp) (r2 : RootOf l.l2 (1 - v ^ 2) ρq) (r3 : RootOf l.l3 (u ^ 2 - 1) ρj) {i : Fin 4}
    (H : jC (ccOf c x y w2 w3 z2 z3 A2 A3) (oP c 0 δ2 δ3) (oQ c 0 δ2 δ3) (oJ c 0 δ2 δ3) (oP c la1 la2 la3) (oQ c la1 la2 la3) (oJ c la1 la2 la3) u v (oI c * oP c α1 α2 α3 * ρp) (sgn (e2of i) * (oI c * oQ c α1 α2 α3 * ρq))
      (sgn (e3of i) * (oI c * oJ c α1 α2 α3 * ρj)) ≠ 0) : pairOf l σ ≠ i := by
  intro hi
  apply H
  have k := h.fold (z2 := z2) (z3 := z3) hx hy k2 k3 hc hv a1 a2 a3 F
  have ep : sgn (sb l.l1 σ.σ1) * (oI c * oP c α1 α2 α3 * σ.σ1 ^ 3) = oI c * oP c α1 α2 α3 * ρp := by
    rw [r1 _ h.1.dp]; linear_combination (oI c * oP c α1 α2 α3 * ρp) * sgn_sq (sb l.l1 σ.σ1)
  have eq' : sgn (sb l.l1 σ.σ1) * (oI c * oQ c α1 α2 α3 * σ.σ2 ^ 3) = sgn (e2of i) * (oI c * oQ c α1 α2 α3 * ρq) := by
    rw [r2 _ h.1.dq, ← hi, e2_pairOf, ← sgn_mul]; ring
  have ej' : sgn (sb l.l1 σ.σ1) * (oI c * oJ c α1 α2 α3 * σ.σ3 ^ 3) = sgn (e3of i) * (oI c * oJ c α1 α2 α3 * ρj) := by
    rw [r3 _ h.1.dj, ← hi, e3_pairOf, ← sgn_mul]; ring
  rw [← ep, ← eq', ← ej', jC_smul, k, mul_zero]

end Dat

end K40W

#print axioms K40W.DatO.fold
#print axioms K40W.dead_NoF

import K40W.ChartAlgV1
import K40W.WDatV1

set_option autoImplicit false

/-!
# `K40W.ChartV1` (k40Leaf1, 2026-12-23): the shape chart of a datum

Step 3 of the Lean side of a leaf (cell 40), over the complex numbers.
* `Rel.scale`: every scale of the heights is allowed;
* `Tests`: the last equation `T = 0` and the two real positive numbers `q ^ 2 = 1 / m5 ^ 2`, `E = V / m5 ^ 2` as polynomials in the letters of the chart; the signs of the three light roots are
  `1, u1, u2` (at `p, q, j`);
* **`Shape.tests`**: the relations at a shape give the tests, for any choice of the root letters `ρ`;
* **`exists_shape`**: relations with any scale have a shape `k` for given root letters `α`, with one sign `sg`;
* `ShapeAt`: a datum in the chart with the smallest edge at `j`: `‖k‖ <= 1`, `‖k‖ ^ 2 <= ‖1 + k ^ 2‖`, `Re W > 0`, and the tests;
* **`WDat.shape`**: every `WDat` is in one of the three charts, with the Hoelder inequality in `q = 1 / m5` (`HoelQ`).
-/

namespace K40W

open K40F K40COV

/-! ## 1. the scale of the heights -/

section Ring

variable {R : Type} [CommRing R] {m1 m2 m3 A1 A2 A3 c1 c2 c3 G1 G2 G3 t1 t2 t3 f th V : R}

/-- **every scale of the heights is allowed** -/
theorem Rel.scale (r : Rel m1 m2 m3 A1 A2 A3 c1 c2 c3 G1 G2 G3 t1 t2 t3 f th V) {ρ σ : R} (hρ : ρ * σ = 1) :
    Rel m1 m2 m3 A1 A2 A3 (ρ ^ 2 * c1) (ρ ^ 2 * c2) (ρ ^ 2 * c3) (σ ^ 3 * G1) (σ ^ 3 * G2) (σ ^ 3 * G3) (σ ^ 3 * t1) (σ ^ 3 * t2) (σ ^ 3 * t3) f (σ ^ 3 * th) V := by
  have h6 : (ρ * σ) ^ 6 = 1 := by rw [hρ, one_pow]
  obtain ⟨ctr, g1, g2, g3, s1, s2, s3, hS, hR, F1, F2, F3, h1, h2, h3, hE⟩ := r
  unfold NN at F1 F2 F3
  refine ⟨ctr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (ρ * σ) ^ 6 * g1 + h6
  · linear_combination (ρ * σ) ^ 6 * g2 + h6
  · linear_combination (ρ * σ) ^ 6 * g3 + h6
  · linear_combination (ρ * σ) ^ 6 * s1 + m1 ^ 2 * h6
  · linear_combination (ρ * σ) ^ 6 * s2 + m2 ^ 2 * h6
  · linear_combination (ρ * σ) ^ 6 * s3 + m3 ^ 2 * h6
  · linear_combination σ ^ 3 * hS
  · linear_combination (ρ ^ 2 * σ ^ 3) * hR
  · unfold NN; linear_combination σ ^ 3 * F1
  · unfold NN; linear_combination σ ^ 3 * F2
  · unfold NN; linear_combination σ ^ 3 * F3
  · linear_combination σ ^ 3 * h1
  · linear_combination σ ^ 3 * h2
  · linear_combination σ ^ 3 * h3
  · linear_combination hE - th ^ 2 * (m1 * A1 * c1 + m2 * A2 * c2 + m3 * A3 * c3) ^ 3 * h6

end Ring

/-! ## 2. the tests at a shape -/

/-- the complex sign of a Boolean -/
def sgn (b : Bool) : ℂ := cond b 1 (-1)

theorem sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> simp [sgn]

/-- equal squares: equal up to a sign -/
theorem eq_sgn_of_sq {a b : ℂ} (h : a ^ 2 = b ^ 2) : ∃ u : Bool, a = sgn u * b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact ⟨true, by rw [h, sgn, Bool.cond_true, one_mul]⟩
  · exact ⟨false, by rw [h, sgn, Bool.cond_false, neg_one_mul]⟩

/-- the light term at `p`, without the common factor -/
def lp (mp ip ρp : ℂ) : ℂ := mp * ip ^ 2 * ρp

/-- the light term at `q` -/
def lq (mq iq ρq : ℂ) (u1 : Bool) : ℂ := sgn u1 * (mq * iq ^ 2 * ρq)

/-- the light term at `j` over `m_j A_j k ^ 3` -/
def lj (ij ρj : ℂ) (u2 : Bool) : ℂ := sgn u2 * (ij ^ 3 * ρj)

/-- **the last equation** -/
def TT (mj mp mq Aj ij ip iq k ρj ρp ρq : ℂ) (u1 u2 : Bool) : ℂ := mj * Aj * (k ^ 3 * lj ij ρj u2) + lp mp ip ρp + lq mq iq ρq u1

/-- `1 / m5 ^ 2` -/
def FF (mp mq Aj Ap Aq ip iq iM αj αp αq k W σ ρp ρq : ℂ) (u1 : Bool) : ℂ :=
  sN Aj Ap Aq αj αp αq k σ W * (D1 mp mq Ap Aq (lp mp ip ρp) (lq mq iq ρq u1) * iM) ^ 2

/-- the multiplier over `m5` -/
def bb (mp mq Aj Ap Aq ij ip iq iM αj αp αq k W σ ρj ρp ρq : ℂ) (u1 u2 : Bool) : ℂ :=
  sh mp mq Aj Ap Aq αp αq σ W ij * (D1 mp mq Ap Aq (lp mp ip ρp) (lq mq iq ρq u1) * iM) + sN Aj Ap Aq αj αp αq k σ W * lj ij ρj u2

/-- `V / m5 ^ 2` -/
def EE (mj mp mq Aj Ap Aq ij ip iq iM αj αp αq k W σ ρj ρp ρq : ℂ) (u1 u2 : Bool) : ℂ :=
  sN Aj Ap Aq αj αp αq k σ W * bb mp mq Aj Ap Aq ij ip iq iM αj αp αq k W σ ρj ρp ρq u1 u2 ^ 2 * sQ mj mp Aj Ap k ^ 3

/-- **the tests of a leaf**: the last equation, and two real positive numbers `q ^ 2`, `E` -/
structure Tests (mj mp mq Aj Ap Aq ij ip iq iM αj αp αq k W σ ρj ρp ρq : ℂ) (u1 u2 : Bool) (q E : ℝ) : Prop where
  T : TT mj mp mq Aj ij ip iq k ρj ρp ρq u1 u2 = 0
  F : FF mp mq Aj Ap Aq ip iq iM αj αp αq k W σ ρp ρq u1 = ((q ^ 2 : ℝ) : ℂ)
  E : EE mj mp mq Aj Ap Aq ij ip iq iM αj αp αq k W σ ρj ρp ρq u1 u2 = (E : ℂ)

section Cx

variable {mj mp mq Aj Ap Aq cj cp cq Gj Gp Gq tj tp tq th αj αp αq k W σ ij ip iq iM ρj ρp ρq : ℂ} {φ V : ℝ}

/-- **the relations at a shape give the tests**, for any choice of the root letters `ρ` -/
theorem Shape.tests (h : Shape mj mp mq Aj Ap Aq cj cp cq Gj Gp Gq tj tp tq (φ : ℂ) th (V : ℂ) αj αp αq k σ W) (hφ : φ ≠ 0) (hN : NN Aj Ap Aq Gj Gp Gq ≠ 0) (hk : k ≠ 0)
    (hij : Aj * ij = 1) (hip : Ap * ip = 1) (hiq : Aq * iq = 1) (hM : mj * mp * mq * iM = 1) (hj : ρj ^ 2 * Xj Aj Ap Aq αj αp αq k σ W ^ 3 = 1)
    (hp : ρp ^ 2 * Xp Aj Ap Aq αj αp αq k σ W ^ 3 = 1) (hq : ρq ^ 2 * Xq Aj Ap Aq αj αp αq k σ W ^ 3 = 1) :
    ∃ u1 u2 : Bool, Tests mj mp mq Aj Ap Aq ij ip iq iM αj αp αq k W σ ρj ρp ρq u1 u2 (1 / φ) (V / φ ^ 2) := by
  have hφC : (φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hφ
  have hz : k * NN Aj Ap Aq Gj Gp Gq ≠ 0 := mul_ne_zero hk hN
  have hmj : mj * (mp * mq * iM) = 1 := by linear_combination hM
  -- the common factor
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq (k * NN Aj Ap Aq Gj Gp Gq) (n := 2) (by norm_num)
  have e0 : (η ^ 3) ^ 2 = (k * NN Aj Ap Aq Gj Gp Gq) ^ 3 := by rw [← hη]; ring
  obtain ⟨u0, h0⟩ := eq_sgn_of_sq (a := tp) (b := mp * ip ^ 2 * ρp * η ^ 3) (by rw [h.tp2 hp hip, ← e0]; ring)
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = sgn u0 * η ^ 3 := ⟨_, rfl⟩
  have e1 : ζ ^ 2 = (k * NN Aj Ap Aq Gj Gp Gq) ^ 3 := by rw [hζ, mul_pow, sgn_sq, one_mul, e0]
  have hζ0 : ζ ≠ 0 := fun h1 => by rw [h1] at e1; exact pow_ne_zero 3 hz (by rw [← e1]; ring)
  have ep : tp = lp mp ip ρp * ζ := by rw [h0, hζ, lp]; ring
  obtain ⟨u1, h1⟩ := eq_sgn_of_sq (a := tq) (b := mq * iq ^ 2 * ρq * ζ) (by rw [h.tq2 hq hiq, ← e1]; ring)
  obtain ⟨u2, h2⟩ := eq_sgn_of_sq (a := tj) (b := mj * ij ^ 2 * k ^ 3 * ρj * ζ) (by rw [h.tj2 hj hij, ← e1]; ring)
  have eq : tq = lq mq iq ρq u1 * ζ := by rw [h1, lq]; ring
  have ej : tj = mj * Aj * (k ^ 3 * lj ij ρj u2) * ζ := by
    rw [h2, lj]; linear_combination (-(sgn u2 * mj * ij ^ 2 * k ^ 3 * ρj * ζ)) * hij
  refine ⟨u1, u2, ?_, ?_, ?_⟩
  · have hS := h.rel.S
    rw [ep, eq, ej] at hS
    refine (mul_eq_zero.mp (?_ : TT mj mp mq Aj ij ip iq k ρj ρp ρq u1 u2 * ζ = 0)).resolve_right hζ0
    rw [TT]; linear_combination hS
  · have hF := mul_left_cancel₀ (pow_ne_zero 2 hN) (h.F_sq e1 ep eq)
    push_cast
    rw [FF, div_pow, one_pow, eq_div_iff (pow_ne_zero 2 hφC)]
    linear_combination iM ^ 2 * hF + (mj * mp * mq * iM + 1) * hM
  · have hb := h.th_b (g := lj ij ρj u2) (i := ij) (iM := iM) (im := mp * mq * iM) ep eq ej hij hM hmj
    have hb2 : (φ : ℂ) ^ 2 * (sN Aj Ap Aq αj αp αq k σ W * bb mp mq Aj Ap Aq ij ip iq iM αj αp αq k W σ ρj ρp ρq u1 u2 ^ 2) = th ^ 2 := by
      refine mul_left_cancel₀ (pow_ne_zero 2 hN) ?_
      rw [← mul_pow, ← hb, mul_pow, mul_pow, e1, ← h.N, bb, ← h.N]; ring
    push_cast
    rw [EE, eq_div_iff (pow_ne_zero 2 hφC), h.rel.E, h.Q, ← hb2]; ring

/-! ## 3. the shape of a datum -/

/-- a cube root letter of an edge: `G ^ 2 (a e) ^ 3 = 1` gives `e ≠ 0` -/
theorem e_ne {G a e : ℂ} (h : G ^ 2 * (a * e) ^ 3 = 1) : e ≠ 0 := fun h0 => by rw [h0] at h; norm_num at h

/-- **relations with any scale have a shape**, for given root letters `α` -/
theorem exists_shape (r : Rel mj mp mq Aj Ap Aq cj cp cq Gj Gp Gq tj tp tq (φ : ℂ) th (V : ℂ)) (hαj : αj ^ 2 * (Ap - Aq) ^ 3 = 1) (hαp : αp ^ 2 * (Aq - Aj) ^ 3 = 1)
    (hαq : αq ^ 2 * (Aj - Ap) ^ 3 = 1) :
    ∃ k : ℂ, k ≠ 0 ∧ k ^ 2 * (cq - cj) = cp - cq ∧ ∀ W : ℂ, W ^ 2 * (1 + k ^ 2) = 1 → ∃ (sg : Bool) (ρ σ : ℂ), ρ * σ = 1 ∧
      Shape mj mp mq Aj Ap Aq (ρ ^ 2 * cj) (ρ ^ 2 * cp) (ρ ^ 2 * cq) (σ ^ 3 * Gj) (σ ^ 3 * Gp) (σ ^ 3 * Gq) (σ ^ 3 * tj) (σ ^ 3 * tp) (σ ^ 3 * tq) (φ : ℂ) (σ ^ 3 * th) (V : ℂ)
        αj αp αq k (sgn sg * Complex.I) W := by
  have n1 := e_ne r.g1
  have n2 := e_ne r.g2
  -- the scale with `e_p = 1`
  obtain ⟨σ0, hσ0⟩ := IsAlgClosed.exists_pow_nat_eq (cq - cj) (n := 2) (by norm_num)
  have s0 : σ0 ≠ 0 := fun h => n2 (by rw [← hσ0, h]; ring)
  have a0 : (αp : ℂ) ≠ 0 := fun h => by rw [h] at hαp; norm_num at hαp
  have aj0 : (αj : ℂ) ≠ 0 := fun h => by rw [h] at hαj; norm_num at hαj
  have d2 : (Aq - Aj) ^ 3 ≠ 0 := fun h => by rw [h, mul_zero] at hαp; exact zero_ne_one hαp
  have d1 : (Ap - Aq) ^ 3 ≠ 0 := fun h => by rw [h, mul_zero] at hαj; exact zero_ne_one hαj
  have d3 : (Aj - Ap) ^ 3 ≠ 0 := fun h => by rw [h, mul_zero] at hαq; exact zero_ne_one hαq
  obtain ⟨u0, h0⟩ := eq_sgn_of_sq (a := αp) (b := σ0 ^ 3 * Gp) (by
    refine mul_right_cancel₀ d2 ?_
    rw [hαp, ← r.g2, ← hσ0]; ring)
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = sgn u0 * σ0 := ⟨_, rfl⟩
  have hsσ : σ ^ 2 = cq - cj := by rw [hσ, mul_pow, sgn_sq, one_mul, hσ0]
  have hσn : σ ≠ 0 := fun h => n2 (by rw [← hsσ, h]; ring)
  have hGp : σ ^ 3 * Gp = αp := by
    rw [h0, hσ]
    linear_combination (sgn u0 * σ0 ^ 3 * Gp) * sgn_sq u0
  -- the shape
  obtain ⟨k0, hk0⟩ := IsAlgClosed.exists_pow_nat_eq ((cp - cq) / (cq - cj)) (n := 2) (by norm_num)
  have hk0' : k0 ^ 2 * (cq - cj) = cp - cq := by rw [hk0, div_mul_cancel₀ _ n2]
  obtain ⟨u3, h3⟩ := eq_sgn_of_sq (a := αj) (b := σ ^ 3 * Gj * k0 ^ 3) (by
    refine mul_right_cancel₀ d1 ?_
    rw [hαj, ← r.g1, ← hk0', ← hsσ]; ring)
  have hk : (sgn u3 * k0) ^ 2 * (cq - cj) = cp - cq := by rw [mul_pow, sgn_sq, one_mul, hk0']
  have hkn : sgn u3 * k0 ≠ 0 := fun h => n1 (by rw [← hk, h]; ring)
  refine ⟨sgn u3 * k0, hkn, hk, fun W hW => ?_⟩
  obtain ⟨k, hkd⟩ : ∃ k, k = sgn u3 * k0 := ⟨_, rfl⟩
  rw [← hkd] at hk hW hkn ⊢
  have hGj : σ ^ 3 * Gj * k ^ 3 = αj := by
    rw [h3, hkd]; linear_combination (sgn u3 * k0 ^ 3 * (σ ^ 3 * Gj)) * sgn_sq u3
  have e3 : cj - cp = -(1 + k ^ 2) * σ ^ 2 := by rw [hsσ]; linear_combination hk
  have hW6 : W ^ 6 * (1 + k ^ 2) ^ 3 = 1 := by
    calc W ^ 6 * (1 + k ^ 2) ^ 3 = (W ^ 2 * (1 + k ^ 2)) ^ 3 := by ring
      _ = 1 := by rw [hW, one_pow]
  have hP : (1 + k ^ 2) ^ 3 ≠ 0 := fun h => by rw [h, mul_zero] at hW6; exact zero_ne_one hW6
  obtain ⟨sg, h4⟩ := eq_sgn_of_sq (a := σ ^ 3 * Gq) (b := αq * Complex.I * W ^ 3) (by
    refine mul_right_cancel₀ (mul_ne_zero d3 hP) ?_
    have g3 := r.g3
    rw [e3] at g3
    linear_combination -g3 - αq ^ 2 * W ^ 6 * (Aj - Ap) ^ 3 * (1 + k ^ 2) ^ 3 * Complex.I_sq + W ^ 6 * (1 + k ^ 2) ^ 3 * hαq + hW6)
  have hρσ : σ⁻¹ * σ = 1 := inv_mul_cancel₀ hσn
  have hρ2 : σ⁻¹ ^ 2 * σ ^ 2 = 1 := by rw [← mul_pow, hρσ, one_pow]
  refine ⟨sg, σ⁻¹, σ, hρσ, r.scale hρσ, ?_, ?_, hGj, hGp, ?_, hW⟩
  · linear_combination (-(σ⁻¹ ^ 2)) * hk + (σ⁻¹ ^ 2 * k ^ 2) * (-hsσ) + k ^ 2 * hρ2
  · linear_combination (-(σ⁻¹ ^ 2)) * hsσ + hρ2
  · rw [h4, sG]; ring

end Cx

end K40W

import K40SY.DblTh
import C65S.DblKV3

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40SY.DblX1` (k40Leaf1, 2026-12-24): two bodies near each other (`X_j^2` next to `X_1^2`, `j = 2, 3`), a leaf for EVERY chart

`K40SY.dbA` sees such a place only where one of the two bodies has the letter 1 and the other one is the unknown (charts 1, 2 and 0, 5). If the third body has the largest letter (chart 4, `u^2 = v^2`), or the pair stands at `v^2 = 1` (charts 0, 1, 3, 4), no leaf closed the squares, at any size.
A datum may be multiplied by any number (`cubPt_scale`), so the theorems by sizes `C65S.noDblA`, `C65S.noDblB` (chart65pp2) hold in every chart.
* **`cubPt_scale`**; `NearP`, `GX`, **`DblX`**: the statement for one solution of the rows, in the three letters; `NoDblX`: at one point of the masses;
* `rgX`, **`noDblX_box`**: the statement on a box, from the two theorems;
* `nrX`, `ltX`, `wX`, **`dbX`, `dbX_ok`**: the test on a square and `K40W.NoUQ`.
-/

namespace K40SY

open K40F K40COV PT PT.L35 K40W K40W.Flt K40G K40FE K40SX RGC.K40B.Curve

/-- **a datum may be multiplied by any number that is not 0** -/
theorem cubPt_scale {x y : ℝ} {A2 A3 w2 w3 X1 X2 X3 : ℂ} {φ V : ℝ} (P : CubPt x y A2 A3 w2 w3 X1 X2 X3 φ V) {σ : ℂ} (hσ : σ ≠ 0) : CubPt x y A2 A3 w2 w3 (σ * X1) (σ * X2) (σ * X3) φ V := by
  obtain ⟨c1, c2, c3, G1, G2, G3, t1, t2, t3, th, C, A2', A3', w2', w3', X1', X2', X3', c1', c2', c3', G1', G2', G3', t1', t2', t3', th', V', E⟩ := P.fold
  have S := C.scale (ρ := σ⁻¹) (σ := σ) (inv_mul_cancel₀ hσ)
  have m1 := mul_ne_zero hσ P.n1; have m2 := mul_ne_zero hσ P.n2; have m3 := mul_ne_zero hσ P.n3
  refine ⟨m1, m2, m3, by linear_combination σ ^ 3 * P.cub, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact mul_ne_zero (pow_ne_zero 2 hσ) P.d1 (by linear_combination h)
  · intro h; exact mul_ne_zero (pow_ne_zero 2 hσ) P.d2 (by linear_combination h)
  · intro h; exact mul_ne_zero (pow_ne_zero 2 hσ) P.d3 (by linear_combination h)
  · intro α1 α2 α3 ρ1 ρ2 ρ3 a1 a2 a3 r1 r2 r3
    exact S.tests a1 a2 a3 r1 r2 r3
  · obtain ⟨X1'', X2'', X3'', c1'', c2'', c3'', G1'', G2'', G3'', t1'', t2'', t3'', th'', F⟩ := E.scale hσ
    exact ⟨_, _, _, _, _, _, _, _, _, _, S, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, F⟩

/-! ## the statement -/

/-- `b` next to `a` in the squares, `c` five times farther away -/
def NearP (a b c : ℂ) : Prop := 17 * ‖b ^ 2 - a ^ 2‖ ≤ ‖a ^ 2‖ ∧ 5 * ‖b ^ 2 - a ^ 2‖ ≤ ‖c ^ 2 - a ^ 2‖

/-- which statements hold on the box: the pair `1, 2` with `|w3| >= 1/4`; the pair `1, 3` with `|w2| >= 1/4`, `3/4`, `19/20` -/
structure GX where
  a : Bool
  b : Bool
  c : Bool
  d : Bool

/-- **no datum with two bodies near each other**, for one solution of the rows -/
def DblX (g : GX) (b2 b3 : Bool) (x y s : ℝ) (A2 A3 w2 w3 : ℂ) : Prop := ∀ (X1 X2 X3 : ℂ) (φ V t : ℝ), RealNum x y s b2 b3 φ V t → CubPt x y A2 A3 w2 w3 X1 X2 X3 φ V →
  ((g.a = true ∧ 1 / 4 ≤ ‖w3‖) ∧ NearP X1 X2 X3) ∨ (((g.b = true ∧ 1 / 4 ≤ ‖w2‖) ∨ (g.c = true ∧ 3 / 4 ≤ ‖w2‖) ∨ (g.d = true ∧ 19 / 20 ≤ ‖w2‖)) ∧ NearP X1 X3 X2) → False

/-- the same for all solutions at a point of the masses -/
def NoDblX (g : GX) (b2 b3 : Bool) (ξ η s : ℝ) : Prop := ∀ (w2 w3 : ℂ), RowL (kapP s ^ 2) (Kc b2 s) (Kc b3 s) w2 w3 → RowC ((ξ ^ 2 : ℝ) : ℂ) ((η ^ 2 : ℝ) : ℂ) w2 w3 →
  DblX g b2 b3 (ξ ^ 2) (η ^ 2) s (((ξ ^ 2 : ℝ) : ℂ) ^ 2 / w2 ^ 2) (((η ^ 2 : ℝ) : ℂ) ^ 2 / w3 ^ 2) w2 w3

/-- `m z ^ 2 <= n` for all `z <= (i + 1) / 2 ^ k` -/
def upR (m n k i : ℕ) : Bool := Nat.ble (Nat.mul m (Nat.mul (Nat.succ i) (Nat.succ i))) (Nat.shiftLeft n (Nat.mul 2 k))

theorem upR_ok {m n k i : ℕ} {z : ℝ} (hm : 0 < m) (h0 : 0 < z) (h : upR m n k i = true) (hz : z * 2 ^ k ≤ (i : ℝ) + 1) : z ^ 2 ≤ n / m := by
  have c : m * ((i + 1) * (i + 1)) ≤ n * 2 ^ (2 * k) := by
    have := Nat.le_of_ble_eq_true h
    rwa [Nat.shiftLeft_eq', Nat.shiftLeft_eq] at this
  have c' : (m : ℝ) * (((i : ℝ) + 1) * ((i : ℝ) + 1)) ≤ n * 2 ^ (2 * k) := by exact_mod_cast c
  have p : (0 : ℝ) < 2 ^ k := by positivity
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ m0]
  refine le_of_mul_le_mul_right ?_ (mul_pos p p)
  have q := mul_self_le_mul_self (by positivity) hz
  calc z ^ 2 * m * (2 ^ k * 2 ^ k) = m * (z * 2 ^ k * (z * 2 ^ k)) := by ring
    _ ≤ m * (((i : ℝ) + 1) * ((i : ℝ) + 1)) := mul_le_mul_of_nonneg_left q m0.le
    _ ≤ n * 2 ^ (2 * k) := c'
    _ = n * (2 ^ k * 2 ^ k) := by rw [← pow_add]; congr 2; ring

/-- what the two theorems give on a box -/
def rgX (B : MBox) : GX :=
  ⟨rg1 B, rg2 B, upR 16 1 B.k2 B.i2 && upR 5 4 B.k1 B.i1, (upR 16 1 B.k2 B.i2 && upR 25 22 B.k1 B.i1) || (upR 32 1 B.k2 B.i2 && upR 50 47 B.k1 B.i1)⟩

/-- the letters of a datum divided by `X1`: chart 1 for the pair `1, 2`, chart 0 for the pair `1, 3` -/
theorem near_div {a b c : ℂ} (ha : a ≠ 0) (h : NearP a b c) : ‖(a⁻¹ * b) ^ 2 - 1‖ ≤ 1 / 17 ∧ 5 * ‖(a⁻¹ * b) ^ 2 - 1‖ ≤ ‖(a⁻¹ * c) ^ 2 - 1‖ := by
  have na : (0 : ℝ) < ‖a ^ 2‖ := norm_pos_iff.mpr (pow_ne_zero 2 ha)
  have e (z : ℂ) : ‖(a⁻¹ * z) ^ 2 - 1‖ * ‖a ^ 2‖ = ‖z ^ 2 - a ^ 2‖ := by
    rw [← norm_mul]; congr 1; field_simp
  obtain ⟨h1, h2⟩ := h
  constructor
  · refine le_of_mul_le_mul_right ?_ na
    rw [e]; linarith
  · refine le_of_mul_le_mul_right ?_ na
    rw [mul_assoc, e, e]; exact h2

/-- **the statement at every point of a box** -/
theorem noDblX_box {b2 b3 : Bool} {B : MBox} {ξ η s : ℝ} (hB : B.Mem ξ η s) (h1 : 0 < ξ) (h2 : 0 < η) : NoDblX (rgX B) b2 b3 ξ η s := by
  intro w2 w3 hL _ X1 X2 X3 φ V t hN P h
  have ux (m n : ℕ) (hm : 0 < m) (k : upR m n B.k1 B.i1 = true) : ξ ^ 2 ≤ n / m := upR_ok hm h1 k hB.1.2
  have uy (m n : ℕ) (hm : 0 < m) (k : upR m n B.k2 B.i2 = true) : η ^ 2 ≤ n / m := upR_ok hm h2 k hB.2.1.2
  have ux1 (m : ℕ) (hm : 0 < m) (k : upS m B.k1 B.i1 = true) : ξ ^ 2 ≤ 1 / m := upS_ok hm h1 k hB.1.2
  have uy1 (m : ℕ) (hm : 0 < m) (k : upS m B.k2 B.i2 = true) : η ^ 2 ≤ 1 / m := upS_ok hm h2 k hB.2.1.2
  have S := cubPt_scale P (inv_ne_zero P.n1)
  rw [inv_mul_cancel₀ P.n1] at S
  rcases h with ⟨⟨hr, hw⟩, hn⟩ | ⟨hr, hn⟩
  · -- the pair 1, 2: chart 1
    obtain ⟨n1, n2⟩ := near_div P.n1 hn
    refine C65S.noDblA h1 h2 1 hL hN (u := X1⁻¹ * X2) (v := X1⁻¹ * X3) S (Or.inl ⟨Or.inl rfl, hw, ?_⟩) n1 n2
    rcases Bool.or_eq_true_iff.mp hr with k | k <;> rw [Bool.and_eq_true] at k
    · exact Or.inl ⟨by have := ux1 2 (by norm_num) k.1; norm_num at this ⊢; exact this, by have := uy1 16 (by norm_num) k.2; norm_num at this ⊢; exact this⟩
    · exact Or.inr ⟨by have := ux1 16 (by norm_num) k.1; norm_num at this ⊢; exact this, by have := uy1 4 (by norm_num) k.2; norm_num at this ⊢; exact this⟩
  · -- the pair 1, 3: chart 0
    obtain ⟨n1, n2⟩ := near_div P.n1 hn
    rcases hr with ⟨hr, hw⟩ | ⟨hr, hw⟩ | ⟨hr, hw⟩
    · refine C65S.noDblA h1 h2 0 hL hN (u := X1⁻¹ * X3) (v := X1⁻¹ * X2) S (Or.inr ⟨Or.inl rfl, hw, ?_⟩) n1 n2
      rcases Bool.or_eq_true_iff.mp hr with k | k <;> rw [Bool.and_eq_true] at k
      · exact Or.inl ⟨by have := uy1 2 (by norm_num) k.1; norm_num at this ⊢; exact this, by have := ux1 16 (by norm_num) k.2; norm_num at this ⊢; exact this⟩
      · exact Or.inr ⟨by have := uy1 16 (by norm_num) k.1; norm_num at this ⊢; exact this, by have := ux1 4 (by norm_num) k.2; norm_num at this ⊢; exact this⟩
    · rw [show (rgX B).c = (upR 16 1 B.k2 B.i2 && upR 5 4 B.k1 B.i1) from rfl, Bool.and_eq_true] at hr
      exact C65S.noDblB h1 h2 0 (Or.inl rfl) (Or.inl ⟨by have := uy 16 1 (by norm_num) hr.1; norm_num at this ⊢; exact this, by have := ux 5 4 (by norm_num) hr.2; norm_num at this ⊢; exact this, hw⟩) hL hN (u := X1⁻¹ * X3) (v := X1⁻¹ * X2) S n1 n2
    · rw [show (rgX B).d = ((upR 16 1 B.k2 B.i2 && upR 25 22 B.k1 B.i1) || (upR 32 1 B.k2 B.i2 && upR 50 47 B.k1 B.i1)) from rfl] at hr
      rcases Bool.or_eq_true_iff.mp hr with k | k <;> rw [Bool.and_eq_true] at k
      · exact C65S.noDblB h1 h2 0 (Or.inl rfl) (Or.inr (Or.inl ⟨by have := uy 16 1 (by norm_num) k.1; norm_num at this ⊢; exact this, by have := ux 25 22 (by norm_num) k.2; norm_num at this ⊢; exact this, hw⟩)) hL hN (u := X1⁻¹ * X3) (v := X1⁻¹ * X2) S n1 n2
      · exact C65S.noDblB h1 h2 0 (Or.inl rfl) (Or.inr (Or.inr ⟨by have := uy 32 1 (by norm_num) k.1; norm_num at this ⊢; exact this, by have := ux 50 47 (by norm_num) k.2; norm_num at this ⊢; exact this, hw⟩)) hL hN (u := X1⁻¹ * X3) (v := X1⁻¹ * X2) S n1 n2

end K40SY

#print axioms K40SY.cubPt_scale
#print axioms K40SY.noDblX_box

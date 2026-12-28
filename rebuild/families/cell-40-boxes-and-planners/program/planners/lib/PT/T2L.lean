import PT.L35S
import PT.Ev

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

/-! # PT.T2L (k40Tm4, 2026-12-23): packed Taylor evaluator, part 19: small lemmas for the program of the test T2: two more instructions of the layout L35, sums with constants, the Hoelder test with exponents -/

namespace PT

open Finset

/-- `x + c` for a natural constant -/
theorem Rg.addc {y : Ly} {μ : ℕ → ℂ} (h : Mo y μ) {j q a b M : ℕ} {z : ℂ} (r : Rg y μ j q a b M z) {c : ℕ} (hc : c < 2 ^ y.u) (hN : c < 2 * y.N) : Rg y μ (j + 1) q (Nat.add a c) b (Nat.add M c) (z + (c : ℂ) / 2 ^ q) :=
  r.add (Rg.cn h q hc hN)

/-- the Hoelder test with exponents: `m5 = m 2^y1 / 2^40`, energy `V 2^y2 / 2^100`; bounds of `m`, `V` in units `2^-32` -/
theorem hoB_use {S0 K0 K1 M0 M1 P0 A0 B0 V0 y1 y2 : ℕ} (h : hoB S0 K0 K1 M0 M1 P0 (Nat.shiftLeft A0 y1) (Nat.shiftLeft B0 y1) (Nat.shiftLeft V0 y2) = true) {S K M P m V : ℝ} (hS : (S0 : ℝ) ≤ S * 2 ^ 20) (hK0 : (K0 : ℝ) ≤ K * 2 ^ 20)
    (hK1 : K * 2 ^ 20 ≤ K1) (hM0 : (M0 : ℝ) ≤ M * 2 ^ 20) (hM1 : M * 2 ^ 20 ≤ M1) (hP : (P0 : ℝ) ≤ P * 2 ^ 20) (ha : (A0 : ℝ) ≤ 16 * (m * 2 ^ 28)) (hb : 16 * (m * 2 ^ 28) ≤ B0) (hV : 0 ≤ V) (hv : 16 * (V * 2 ^ 28) ≤ V0) :
    ¬ HoelB S K M P (m * 2 ^ y1 / 2 ^ 40) (V * 2 ^ y2 / 2 ^ 100) := by
  have e : ∀ x n : ℕ, Nat.shiftLeft x n = x * 2 ^ n := fun x n => Nat.shiftLeft_eq _ _
  rw [e, e, e] at h
  have p1 : (0 : ℝ) ≤ 2 ^ y1 := by positivity
  have p2 : (0 : ℝ) ≤ 2 ^ y2 := by positivity
  have t1 : (2 : ℝ) ^ 72 = 16 * 2 ^ 28 * 2 ^ 40 := by norm_num
  have t2 : (2 : ℝ) ^ 132 = 16 * 2 ^ 28 * 2 ^ 100 := by norm_num
  refine hoB_ok h hS hK0 hK1 hM0 hM1 hP ?_ ?_ (by positivity) ?_
  · push_cast
    calc (A0 : ℝ) * 2 ^ y1 ≤ 16 * (m * 2 ^ 28) * 2 ^ y1 := mul_le_mul_of_nonneg_right ha p1
      _ = _ := by rw [t1]; field_simp
  · push_cast
    calc _ = 16 * (m * 2 ^ 28) * 2 ^ y1 := by rw [t1]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hb p1
  · push_cast
    calc _ = 16 * (V * 2 ^ 28) * 2 ^ y2 := by rw [t2]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hv p2

theorem sub_ge (a b : ℕ) : (a : ℝ) - b ≤ ((Nat.sub a b : ℕ) : ℝ) := by
  have : a ≤ (a - b) + b := by omega
  have h : (a : ℝ) ≤ ((a - b : ℕ) : ℝ) + b := by exact_mod_cast this
  show _ ≤ ((a - b : ℕ) : ℝ)
  linarith

theorem lt_one_of34 {η : ℂ} (h : ‖η‖ ≤ 3 / 4) : ‖η‖ < 1 := by linarith

namespace L35

/-- scalar times register, shift 18 -/
theorem scaz18 {μ : ℕ → ℂ} (h : Mo y μ) {j q a b M : ℕ} {z : ℂ} {q'' l1 l2 H n : ℕ} {x x' : ℤ} (r : Rg y μ j q a b M z) (w : Nat.land M WM = 0) (hj : j ≤ 2 ^ 16) (hx : (l1 : ℤ) = H + x) (hx' : (l2 : ℤ) = H + x')
    (hl1 : l1 ≤ 2 ^ 64) (hl2 : l2 ≤ 2 ^ 64) (hl3 : H ≤ 2 ^ 64) (hn : x ^ 2 + x' ^ 2 ≤ (n : ℤ) ^ 2) (hnT : n * 2 ^ y.k ≤ y.T) (hq : q = q'' + 18) :
    Rg y μ 1 q'' (rd18 (Nat.add (Nat.mul l1 a) (Nat.mul H b)) (Nat.add (Nat.mul l2 b) (Nat.mul H a))) (rd18 (Nat.add (Nat.mul l1 b) (Nat.mul l2 a)) (Nat.add (Nat.mul H b) (Nat.mul H a)))
      (rm18 (Nat.mul n M)) (((x : ℂ) + (x' : ℂ) * Complex.I) * z) := by
  rw [rd18_eq, rd18_eq, rm18_eq]
  have e := r.sca lc.hWM lc.hk (juW hj) w hx hx' hl1 hl2 hl3 hn hnT ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hj)).trans (by decide +kernel))
  exact e.rd h rc18 hq (by norm_num)

/-- scalar times register, shift 26 -/
theorem scaz26 {μ : ℕ → ℂ} (h : Mo y μ) {j q a b M : ℕ} {z : ℂ} {q'' l1 l2 H n : ℕ} {x x' : ℤ} (r : Rg y μ j q a b M z) (w : Nat.land M WM = 0) (hj : j ≤ 2 ^ 16) (hx : (l1 : ℤ) = H + x) (hx' : (l2 : ℤ) = H + x')
    (hl1 : l1 ≤ 2 ^ 64) (hl2 : l2 ≤ 2 ^ 64) (hl3 : H ≤ 2 ^ 64) (hn : x ^ 2 + x' ^ 2 ≤ (n : ℤ) ^ 2) (hnT : n * 2 ^ y.k ≤ y.T) (hq : q = q'' + 26) :
    Rg y μ 1 q'' (rd26 (Nat.add (Nat.mul l1 a) (Nat.mul H b)) (Nat.add (Nat.mul l2 b) (Nat.mul H a))) (rd26 (Nat.add (Nat.mul l1 b) (Nat.mul l2 a)) (Nat.add (Nat.mul H b) (Nat.mul H a)))
      (rm26 (Nat.mul n M)) (((x : ℂ) + (x' : ℂ) * Complex.I) * z) := by
  rw [rd26_eq, rd26_eq, rm26_eq]
  have e := r.sca lc.hWM lc.hk (juW hj) w hx hx' hl1 hl2 hl3 hn hnT ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hj)).trans (by decide +kernel))
  exact e.rd h rc26 hq (by norm_num)

/-- scalar times register, shift 28 -/
theorem scaz28 {μ : ℕ → ℂ} (h : Mo y μ) {j q a b M : ℕ} {z : ℂ} {q'' l1 l2 H n : ℕ} {x x' : ℤ} (r : Rg y μ j q a b M z) (w : Nat.land M WM = 0) (hj : j ≤ 2 ^ 16) (hx : (l1 : ℤ) = H + x) (hx' : (l2 : ℤ) = H + x')
    (hl1 : l1 ≤ 2 ^ 64) (hl2 : l2 ≤ 2 ^ 64) (hl3 : H ≤ 2 ^ 64) (hn : x ^ 2 + x' ^ 2 ≤ (n : ℤ) ^ 2) (hnT : n * 2 ^ y.k ≤ y.T) (hq : q = q'' + 28) :
    Rg y μ 1 q'' (rd28 (Nat.add (Nat.mul l1 a) (Nat.mul H b)) (Nat.add (Nat.mul l2 b) (Nat.mul H a))) (rd28 (Nat.add (Nat.mul l1 b) (Nat.mul l2 a)) (Nat.add (Nat.mul H b) (Nat.mul H a)))
      (rm28 (Nat.mul n M)) (((x : ℂ) + (x' : ℂ) * Complex.I) * z) := by
  rw [rd28_eq, rd28_eq, rm28_eq]
  have e := r.sca lc.hWM lc.hk (juW hj) w hx hx' hl1 hl2 hl3 hn hnT ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hj)).trans (by decide +kernel))
  exact e.rd h rc28 hq (by norm_num)

/-- scalar times register, shift 30 -/
theorem scaz30 {μ : ℕ → ℂ} (h : Mo y μ) {j q a b M : ℕ} {z : ℂ} {q'' l1 l2 H n : ℕ} {x x' : ℤ} (r : Rg y μ j q a b M z) (w : Nat.land M WM = 0) (hj : j ≤ 2 ^ 16) (hx : (l1 : ℤ) = H + x) (hx' : (l2 : ℤ) = H + x')
    (hl1 : l1 ≤ 2 ^ 64) (hl2 : l2 ≤ 2 ^ 64) (hl3 : H ≤ 2 ^ 64) (hn : x ^ 2 + x' ^ 2 ≤ (n : ℤ) ^ 2) (hnT : n * 2 ^ y.k ≤ y.T) (hq : q = q'' + 30) :
    Rg y μ 1 q'' (rd30 (Nat.add (Nat.mul l1 a) (Nat.mul H b)) (Nat.add (Nat.mul l2 b) (Nat.mul H a))) (rd30 (Nat.add (Nat.mul l1 b) (Nat.mul l2 a)) (Nat.add (Nat.mul H b) (Nat.mul H a)))
      (rm30 (Nat.mul n M)) (((x : ℂ) + (x' : ℂ) * Complex.I) * z) := by
  rw [rd30_eq, rd30_eq, rm30_eq]
  have e := r.sca lc.hWM lc.hk (juW hj) w hx hx' hl1 hl2 hl3 hn hnT ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hj)).trans (by decide +kernel))
  exact e.rd h rc30 hq (by norm_num)


end L35
end PT
#print axioms PT.hoB_use
#print axioms PT.L35.scaz26

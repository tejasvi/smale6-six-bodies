import K40SY.NearV3

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40SY.NearV4` (k40Leaf1, 2026-12-24): the distance of the nearest root, step by step

The first bound of `K40SY.nr0` is up to sixteen times the residue; next to it stands often the distance `s1` of the next root, and `nr1` needs a bound below all distances. Here the bound goes down in steps of one eighth:
if `D <= x` and the product of the four distances is too large for every `D` between `y` and `x`, then `D <= y`.
* **`near2`**, `nr2`, `nr2_ok`; `nearQ`, **`nearQ_ok`** (as `nearP`, with 48 such steps before `nr1`).
-/

namespace K40SY

open K40F K40COV PT PT.L35 K40W K40W.Flt K40J K40FE K40G RGC.K40B.Curve SCLeaf1.K40Q SCLeaf1.K40Q.Sh K40RN K40RN.G8 K40SX

/-- **one step down** -/
theorem near2 {c R E1 E2 E3 D M1 M2 M3 x y m1 m2 m3 : ℝ} (hc : 0 < c) (hD : 0 ≤ D) (hy : 0 ≤ y) (hx : D ≤ x) (h1 : 0 ≤ m1) (h2 : 0 ≤ m2) (h3 : 0 ≤ m3) (k1 : y < D → m1 ≤ M1) (k2 : y < D → m2 ≤ M2) (k3 : y < D → m3 ≤ M3)
    (n1 : 0 ≤ E1) (n2 : 0 ≤ E2) (n3 : 0 ≤ E3) (h : c * D * M1 * M2 * M3 ≤ R + E1 * D + E2 * D ^ 2 + E3 * D ^ 3) (hk : R + E1 * x + E2 * x ^ 2 + E3 * x ^ 3 < c * (y * (m1 * m2 * m3))) : D ≤ y := by
  by_contra hno
  rw [not_le] at hno
  have w1 := mul_le_mul_of_nonneg_left hx n1
  have w2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD hx 2) n2
  have w3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD hx 3) n3
  have b1 := k1 hno
  have b2 := k2 hno
  have b3 := k3 hno
  have b : y * (m1 * m2 * m3) ≤ D * (M1 * M2 * M3) :=
    mul_le_mul hno.le (mul_le_mul (mul_le_mul b1 b2 h2 (h1.trans b1)) b3 h3 (mul_nonneg (h1.trans b1) (h2.trans b2))) (mul_nonneg (mul_nonneg h1 h2) h3) hD
  have b' := mul_le_mul_of_nonneg_left b hc.le
  have e : c * (D * (M1 * M2 * M3)) = c * D * M1 * M2 * M3 := by ring
  rw [e] at b'
  linarith

/-- steps of one eighth, `n` times -/
def nr2 (c R E1 E2 E3 s1 s2 s3 : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | n + 1, x => frc (x - x / 8) fun y => nr2 c R E1 E2 E3 s1 s2 s3 n
      (bsel (Nat.ble ((R * 2 ^ 192 + E1 * x * 2 ^ 128 + E2 * x ^ 2 * 2 ^ 64 + E3 * x ^ 3) * 2 ^ 64 + 1) (c * (y * (Nat.max y (s1 - x) * Nat.max y (s2 - x) * Nat.max y (s3 - x))))) y x)

variable {c R E1 E2 E3 s1 s2 s3 : ℕ} {C R' F1 F2 F3 D M1 M2 M3 S1 S2 S3 : ℝ}

theorem nr2_ok (h : NrD c R E1 E2 E3 s1 s2 s3 C R' F1 F2 F3 D M1 M2 M3 S1 S2 S3) (h0 : 0 < c) : ∀ (n x : ℕ), D * 2 ^ 64 ≤ (x : ℝ) → D * 2 ^ 64 ≤ (nr2 c R E1 E2 E3 s1 s2 s3 n x : ℝ)
  | 0, x, hx => hx
  | n + 1, x, hx => by
    have e : nr2 c R E1 E2 E3 s1 s2 s3 (n + 1) x = nr2 c R E1 E2 E3 s1 s2 s3 n
        (bsel (Nat.ble ((R * 2 ^ 192 + E1 * x * 2 ^ 128 + E2 * x ^ 2 * 2 ^ 64 + E3 * x ^ 3) * 2 ^ 64 + 1) (c * ((x - x / 8) * (Nat.max (x - x / 8) (s1 - x) * Nat.max (x - x / 8) (s2 - x) * Nat.max (x - x / 8) (s3 - x))))) (x - x / 8) x) := by
      rw [nr2, frc_eq]
    rw [e]
    refine nr2_ok h h0 n _ ?_
    obtain ⟨y, hy⟩ : ∃ y, y = x - x / 8 := ⟨_, rfl⟩
    rw [← hy]
    cases hc : Nat.ble ((R * 2 ^ 192 + E1 * x * 2 ^ 128 + E2 * x ^ 2 * 2 ^ 64 + E3 * x ^ 3) * 2 ^ 64 + 1) (c * (y * (Nat.max y (s1 - x) * Nat.max y (s2 - x) * Nat.max y (s3 - x)))) with
    | false => rw [bsel_f]; exact hx
    | true =>
    rw [bsel_t]
    have hc := Nat.le_of_ble_eq_true hc
    obtain ⟨u1, hu1⟩ : ∃ u, u = Nat.max y (s1 - x) := ⟨_, rfl⟩
    obtain ⟨u2, hu2⟩ : ∃ u, u = Nat.max y (s2 - x) := ⟨_, rfl⟩
    obtain ⟨u3, hu3⟩ : ∃ u, u = Nat.max y (s3 - x) := ⟨_, rfl⟩
    rw [← hu1, ← hu2, ← hu3] at hc
    have p : (0 : ℝ) < 2 ^ 64 := by positivity
    have r0 : (0 : ℝ) < c := by exact_mod_cast h0
    have hc' : ((R : ℝ) * 2 ^ 192 + E1 * x * 2 ^ 128 + E2 * x ^ 2 * 2 ^ 64 + E3 * x ^ 3) * 2 ^ 64 + 1 ≤ c * (y * (u1 * u2 * u3)) := by exact_mod_cast hc
    have hx' : D ≤ (x / 2 ^ 64 : ℝ) := by rw [le_div_iff₀ p]; exact hx
    have t (s u : ℕ) (S M : ℝ) (a : (s : ℝ) ≤ S * 2 ^ 64) (b : S - D ≤ M) (d : D ≤ M) (hu : u = Nat.max y (s - x)) (hy0 : (y / 2 ^ 64 : ℝ) < D) : (u / 2 ^ 64 : ℝ) ≤ M := by
      rw [div_le_iff₀ p]
      have hyM : (y : ℝ) ≤ M * 2 ^ 64 := by
        rw [div_lt_iff₀ p] at hy0
        exact hy0.le.trans (mul_le_mul_of_nonneg_right d p.le)
      rcases Nat.le_total y (s - x) with k | k
      · have eu : u = s - x := by rw [hu]; exact Nat.max_eq_right k
        rw [eu]
        rcases Nat.le_total x s with q | q
        · rw [Nat.cast_sub q]
          have := mul_le_mul_of_nonneg_right b p.le
          linarith
        · rw [Nat.sub_eq_zero_of_le q, Nat.cast_zero]
          exact mul_nonneg (h.hD.trans d) p.le
      · have eu : u = y := by rw [hu]; exact Nat.max_eq_left k
        rw [eu]; exact hyM
    have k := near2 (c := (c / 2 ^ 64 : ℝ)) (R := (R / 2 ^ 64 : ℝ)) (E1 := (E1 / 2 ^ 64 : ℝ)) (E2 := (E2 / 2 ^ 64 : ℝ)) (E3 := (E3 / 2 ^ 64 : ℝ)) (x := (x / 2 ^ 64 : ℝ)) (y := (y / 2 ^ 64 : ℝ)) (m1 := (u1 / 2 ^ 64 : ℝ)) (m2 := (u2 / 2 ^ 64 : ℝ)) (m3 := (u3 / 2 ^ 64 : ℝ))
      (by positivity) h.hD (by positivity) hx' (by positivity) (by positivity) (by positivity) (t _ _ _ _ h.k1 h.l1 h.d1 hu1) (t _ _ _ _ h.k2 h.l2 h.d2 hu2) (t _ _ _ _ h.k3 h.l3 h.d3 hu3) (by positivity) (by positivity) (by positivity) h.int
      (by
        have e1 : (c / 2 ^ 64 : ℝ) * (y / 2 ^ 64 * (u1 / 2 ^ 64 * (u2 / 2 ^ 64) * (u3 / 2 ^ 64))) = c * (y * (u1 * u2 * u3)) / 2 ^ 320 := by first | (field_simp; ring) | field_simp
        have e2 : (R / 2 ^ 64 : ℝ) + E1 / 2 ^ 64 * (x / 2 ^ 64) + E2 / 2 ^ 64 * (x / 2 ^ 64) ^ 2 + E3 / 2 ^ 64 * (x / 2 ^ 64) ^ 3 = (((R : ℝ) * 2 ^ 192 + E1 * x * 2 ^ 128 + E2 * x ^ 2 * 2 ^ 64 + E3 * x ^ 3) * 2 ^ 64) / 2 ^ 320 := by first | (field_simp; ring) | field_simp
        rw [e1, e2]
        exact div_lt_div_of_pos_right (by linarith) (by positivity))
    rwa [le_div_iff₀ p] at k

section Prg

variable {A : Type}

/-- **the distance of the root nearest to `a`** (as `nearP`, 48 steps down after the first bound) -/
def nearQ (c4 c3 c2 c1 c0 a b1 b2 b3 : FR) (K : ℕ → Option A) : Option A :=
  stepH c4 c3 c2 c1 c0 a fun pw dp p2 p3 => subG a b1 fun d1 => subG a b2 fun d2 => subG a b3 fun d3 =>
  mulF d1 d2 fun x12 => mulF x12 d3 fun x123 => mulF d1 d3 fun x13 => mulF d2 d3 fun x23 => addG x12 x13 fun y1 => addG y1 x23 fun y2 => addG d1 d2 fun z1 => addG z1 d3 fun z2 =>
  mulF c4 x123 fun f1 => mulF c4 y2 fun f2 => mulF c4 z2 fun f3 => subG f1 dp fun e1 => subG f2 p2 fun e2 => subG f3 p3 fun e3 =>
  frc (supE pw 64) fun R => frc (supE e1 64) fun E1 => frc (supE e2 64) fun E2 => frc (supE e3 64) fun E3 => frc (lowE c4 64) fun c => frc (lowE d1 64) fun s1 => frc (lowE d2 64) fun s2 => frc (lowE d3 64) fun s3 =>
  onlyIf (nrc c E1 E2 E3 s1 s2 s3) (frc (nr0 c R s1 s2 s3) fun x0 => frc (nr2 c R E1 E2 E3 s1 s2 s3 48 x0) fun x1 => frc (nr1 c R E1 E2 E3 s1 s2 s3 x1) fun x2 => frc (nr1 c R E1 E2 E3 s1 s2 s3 x2) K)

end Prg

end K40SY

#print axioms K40SY.nr2_ok

import C65S.DblKV2
import K40SY.PartA3

set_option autoImplicit false

/-!
# `K40SY.DblTh` (k40Leaf1, 2026-12-24): the statement by sizes on a mass box, from `C65S.noDblA` (chart65pp2)

`rg1`, `rg2`: tests of the box for the charts 1, 2 (`xi^2 <= 1/2`, `eta^2 <= 1/16`, or `1/16`, `1/4`) and 0, 5 (`xi^2 <= 1/4`, `eta^2 <= 1/16`, or `1/16`, `1/2`); **`noDblAt_box`**: `NoDblAt (rg1 B) (rg2 B)` at every point of the box.
-/

namespace K40SY

open K40W K40W.Flt K40F K40COV RGC.K40B.Curve

/-- `z ^ 2 <= 1 / m` for all `z <= (i + 1) / 2 ^ k` -/
def upS (m k i : ℕ) : Bool := Nat.ble (Nat.mul m (Nat.mul (Nat.succ i) (Nat.succ i))) (Nat.shiftLeft 1 (Nat.mul 2 k))

theorem upS_ok {m k i : ℕ} {z : ℝ} (hm : 0 < m) (h0 : 0 < z) (h : upS m k i = true) (hz : z * 2 ^ k ≤ (i : ℝ) + 1) : z ^ 2 ≤ 1 / m := by
  have c : m * ((i + 1) * (i + 1)) ≤ 2 ^ (2 * k) := by
    have := Nat.le_of_ble_eq_true h
    rwa [Nat.shiftLeft_eq', Nat.shiftLeft_eq, one_mul] at this
  have c' : (m : ℝ) * (((i : ℝ) + 1) * ((i : ℝ) + 1)) ≤ 2 ^ (2 * k) := by exact_mod_cast c
  have p : (0 : ℝ) < 2 ^ k := by positivity
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ m0]
  refine le_of_mul_le_mul_right ?_ (mul_pos p p)
  have q := mul_self_le_mul_self (by positivity) hz
  calc z ^ 2 * m * (2 ^ k * 2 ^ k) = m * (z * 2 ^ k * (z * 2 ^ k)) := by ring
    _ ≤ m * (((i : ℝ) + 1) * ((i : ℝ) + 1)) := mul_le_mul_of_nonneg_left q m0.le
    _ ≤ 2 ^ (2 * k) := c'
    _ = 1 * (2 ^ k * 2 ^ k) := by rw [one_mul, ← pow_add]; congr 1; ring

/-- the masses for the charts 1, 2 -/
def rg1 (B : MBox) : Bool := (upS 2 B.k1 B.i1 && upS 16 B.k2 B.i2) || (upS 16 B.k1 B.i1 && upS 4 B.k2 B.i2)
/-- the masses for the charts 0, 5 -/
def rg2 (B : MBox) : Bool := (upS 2 B.k2 B.i2 && upS 16 B.k1 B.i1) || (upS 16 B.k2 B.i2 && upS 4 B.k1 B.i1)

/-- **the statement by sizes at every point of a box** -/
theorem noDblAt_box {b2 b3 : Bool} {B : MBox} {ξ η s : ℝ} (hB : B.Mem ξ η s) (h1 : 0 < ξ) (h2 : 0 < η) : NoDblAt (rg1 B) (rg2 B) b2 b3 ξ η s := by
  intro w2 w3 hL _ c u v φ V t hN P h n1 n2
  have ux (m : ℕ) (hm : 0 < m) (k : upS m B.k1 B.i1 = true) : ξ ^ 2 ≤ 1 / m := upS_ok hm h1 k hB.1.2
  have uy (m : ℕ) (hm : 0 < m) (k : upS m B.k2 B.i2 = true) : η ^ 2 ≤ 1 / m := upS_ok hm h2 k hB.2.1.2
  have fe {a b : ℕ} (hb : b < 6) (h : c.val = a) (e : a = b) : c = ⟨b, hb⟩ := Fin.ext (h.trans e)
  refine C65S.noDblA h1 h2 c hL hN P ?_ n1 n2
  rcases h with ⟨hc, hr, hw⟩ | ⟨hc, hr, hw⟩
  · refine Or.inl ⟨hc.imp (fun h => Fin.ext h) (fun h => Fin.ext h), hw, ?_⟩
    rcases Bool.or_eq_true_iff.mp hr with k | k <;> rw [Bool.and_eq_true] at k
    · exact Or.inl ⟨by have := ux 2 (by norm_num) k.1; norm_num at this ⊢; exact this, by have := uy 16 (by norm_num) k.2; norm_num at this ⊢; exact this⟩
    · exact Or.inr ⟨by have := ux 16 (by norm_num) k.1; norm_num at this ⊢; exact this, by have := uy 4 (by norm_num) k.2; norm_num at this ⊢; exact this⟩
  · refine Or.inr ⟨hc.imp (fun h => Fin.ext h) (fun h => Fin.ext h), hw, ?_⟩
    rcases Bool.or_eq_true_iff.mp hr with k | k <;> rw [Bool.and_eq_true] at k
    · exact Or.inl ⟨by have := uy 2 (by norm_num) k.1; norm_num at this ⊢; exact this, by have := ux 16 (by norm_num) k.2; norm_num at this ⊢; exact this⟩
    · exact Or.inr ⟨by have := uy 16 (by norm_num) k.1; norm_num at this ⊢; exact this, by have := ux 4 (by norm_num) k.2; norm_num at this ⊢; exact this⟩

end K40SY

#print axioms K40SY.noDblAt_box

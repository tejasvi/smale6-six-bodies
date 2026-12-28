import Mathlib
import PTMCore_v1
noncomputable section

set_option autoImplicit false

/-!
# PTM: the recursor Int operations are the usual ones (`PTMOps_v1.lean`)

`PT.iadd`, `PT.ineg`, `PT.isub`, `PT.imul`, `PT.toN`, `PT.ile`, `PT.imodN` and `PTM.natAbsI` are written with
`Int.rec` / `Nat.rec` / `Bool.rec` for the kernel. These lemmas rewrite them to `+`, `-`, `*`, `Int.toNat`, `≤`, `%`
and `Int.natAbs`, so that soundness proofs never unfold a recursor.
-/

namespace PTM

open PT

theorem inegOfNat_eq (k : ℕ) : PT.inegOfNat k = -(k : ℤ) := by
  cases k with
  | zero => rfl
  | succ j => simp [PT.inegOfNat, Int.negSucc_eq]

theorem iadd_eq (a b : ℤ) : PT.iadd a b = a + b := by
  rcases a with m | m <;> rcases b with k | k
  · show Int.ofNat (Nat.add m k) = Int.ofNat m + Int.ofNat k
    simp only [Nat.add_eq, Int.ofNat_eq_natCast]
    push_cast
    ring
  · show Bool.rec (motive := fun _ => Int) (Int.negSucc (Nat.sub k m)) (Int.ofNat (Nat.sub m (Nat.succ k)))
        (Nat.ble (Nat.succ k) m) = Int.ofNat m + Int.negSucc k
    cases h : Nat.ble (Nat.succ k) m
    · have h' : ¬ (Nat.succ k ≤ m) := Nat.not_le_of_not_ble_eq_true (by rw [h]; exact Bool.false_ne_true)
      show Int.negSucc (Nat.sub k m) = Int.ofNat m + Int.negSucc k
      simp only [Int.negSucc_eq, Int.ofNat_eq_natCast, Nat.sub_eq, Nat.succ_eq_add_one] at h' ⊢
      omega
    · have h' : Nat.succ k ≤ m := Nat.le_of_ble_eq_true h
      show Int.ofNat (Nat.sub m (Nat.succ k)) = Int.ofNat m + Int.negSucc k
      simp only [Int.negSucc_eq, Int.ofNat_eq_natCast, Nat.sub_eq, Nat.succ_eq_add_one] at h' ⊢
      omega
  · show Bool.rec (motive := fun _ => Int) (Int.negSucc (Nat.sub m k)) (Int.ofNat (Nat.sub k (Nat.succ m)))
        (Nat.ble (Nat.succ m) k) = Int.negSucc m + Int.ofNat k
    cases h : Nat.ble (Nat.succ m) k
    · have h' : ¬ (Nat.succ m ≤ k) := Nat.not_le_of_not_ble_eq_true (by rw [h]; exact Bool.false_ne_true)
      show Int.negSucc (Nat.sub m k) = Int.negSucc m + Int.ofNat k
      simp only [Int.negSucc_eq, Int.ofNat_eq_natCast, Nat.sub_eq, Nat.succ_eq_add_one] at h' ⊢
      omega
    · have h' : Nat.succ m ≤ k := Nat.le_of_ble_eq_true h
      show Int.ofNat (Nat.sub k (Nat.succ m)) = Int.negSucc m + Int.ofNat k
      simp only [Int.negSucc_eq, Int.ofNat_eq_natCast, Nat.sub_eq, Nat.succ_eq_add_one] at h' ⊢
      omega
  · show Int.negSucc (Nat.succ (Nat.add m k)) = Int.negSucc m + Int.negSucc k
    simp only [Int.negSucc_eq, Nat.add_eq, Nat.succ_eq_add_one]
    push_cast
    ring

theorem ineg_eq (a : ℤ) : PT.ineg a = -a := by
  rcases a with m | m
  · simp [PT.ineg, inegOfNat_eq]
  · simp [PT.ineg, Int.negSucc_eq]

theorem isub_eq (a b : ℤ) : PT.isub a b = a - b := by
  simp [PT.isub, iadd_eq, ineg_eq, sub_eq_add_neg]

theorem imul_eq (a b : ℤ) : PT.imul a b = a * b := by
  rcases a with m | m <;> rcases b with k | k
  · show Int.ofNat (Nat.mul m k) = Int.ofNat m * Int.ofNat k
    simp only [Nat.mul_eq, Int.ofNat_eq_natCast]
    push_cast
    ring
  · show PT.inegOfNat (Nat.mul m (Nat.succ k)) = Int.ofNat m * Int.negSucc k
    rw [inegOfNat_eq, Int.negSucc_eq]
    simp only [Nat.mul_eq, Nat.succ_eq_add_one, Int.ofNat_eq_natCast]
    push_cast
    ring
  · show PT.inegOfNat (Nat.mul (Nat.succ m) k) = Int.negSucc m * Int.ofNat k
    rw [inegOfNat_eq, Int.negSucc_eq]
    simp only [Nat.mul_eq, Nat.succ_eq_add_one, Int.ofNat_eq_natCast]
    push_cast
    ring
  · show Int.ofNat (Nat.mul (Nat.succ m) (Nat.succ k)) = Int.negSucc m * Int.negSucc k
    rw [Int.negSucc_eq, Int.negSucc_eq]
    simp only [Nat.mul_eq, Nat.succ_eq_add_one, Int.ofNat_eq_natCast]
    push_cast
    ring

theorem natAbsI_eq (a : ℤ) : natAbsI a = a.natAbs := by
  rcases a with m | m <;> rfl

theorem toN_eq (a : ℤ) : PT.toN a = a.toNat := by
  rcases a with m | m <;> rfl

theorem ile_eq (a b : ℤ) : PT.ile a b = decide (a ≤ b) := by
  unfold PT.ile
  rw [isub_eq]
  rcases h : b - a with m | m
  · show true = decide (a ≤ b)
    rw [Int.ofNat_eq_natCast] at h
    have : a ≤ b := by omega
    simp [this]
  · show false = decide (a ≤ b)
    have h0 := Int.negSucc_lt_zero m
    have : ¬ a ≤ b := by omega
    simp [this]

theorem imodN_eq (a : ℤ) (p : ℕ) (hp : 0 < p) : PT.imodN a p = a % (p : ℤ) := by
  rcases a with m | m
  · show Int.ofNat (m % p) = Int.ofNat m % (p : ℤ)
    simp only [Int.ofNat_eq_natCast]
    exact Int.natCast_mod m p
  · show Int.ofNat ((p - 1) - (m % p)) = Int.negSucc m % (p : ℤ)
    rw [Int.negSucc_emod _ (by exact_mod_cast hp), ← Int.natCast_mod]
    have h1 : m % p < p := Nat.mod_lt _ hp
    simp only [Int.ofNat_eq_natCast]
    generalize m % p = r at h1 ⊢
    omega

end PTM

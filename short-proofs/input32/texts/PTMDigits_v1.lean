import Mathlib
import PTMCore_v1
import PTMDefs_v1
noncomputable section

set_option autoImplicit false

/-!
# PTM digit lemmas (`PTMDigits_v1.lean`): D1 to D5 in the form of `SPEC_digits_v2.txt`

The shared constants `idx`, `Gbox`, `kron`, `maskOf`, `dataRange` come from `PTMDefs_v1`, the core operations
`PT.absDig`, `PTM.part`, `PTM.l1N`, `PTM.mkOk1` from `PTMCore_v1`.

* Namespace `PTMDigits`: the slot form `pkN s N d = ∑_{j<N} d j 2^(s j)` with its bit lemmas, D2
  `digit_of_balanced`, D3 `absDig_pkN`, D5 `slot_sum_mod` and `sum_mod_ones`, and the recursor Int operations of
  `PTCore_v1` as Mathlib operations.
* Namespace `PTM`: `idx` is injective on `Gbox` and onto `range (∏ Dv)`, every mask over a subset of `Gbox` is a `pkN`
  over the common range `Mbox Dv`, and the consumer forms `kron_mul`, `part_spec`, `l1N_spec`, `l1N_spec_K`,
  `mkOk1_spec`, `digit0_spec` under the mask hypotheses `MaskFacts`.
-/

namespace PTMDigits

open Finset

/-! ## The recursor Int operations of `PTCore_v1` -/

theorem inegOfNat_eq (k : ℕ) : PT.inegOfNat k = -(k : ℤ) := by
  cases k <;> rfl

theorem ineg_eq (a : ℤ) : PT.ineg a = -a := by
  cases a with
  | ofNat m => exact inegOfNat_eq m
  | negSucc m => rfl

theorem iadd_eq (a b : ℤ) : PT.iadd a b = a + b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat k => rfl
    | negSucc k =>
      rw [show PT.iadd (Int.ofNat m) (Int.negSucc k) = Bool.rec (motive := fun _ => Int) (Int.negSucc (k - m))
          (Int.ofNat (m - (k + 1))) (Nat.ble (k + 1) m) from rfl]
      cases h : Nat.ble (k + 1) m
      · have h' : ¬ (k + 1 ≤ m) := fun hle => by rw [Nat.ble_eq_true_of_le hle] at h; exact Bool.noConfusion h
        show Int.negSucc (k - m) = Int.ofNat m + Int.negSucc k
        simp only [Int.negSucc_eq, Int.ofNat_eq_natCast]; omega
      · have h' : k + 1 ≤ m := Nat.le_of_ble_eq_true h
        show Int.ofNat (m - (k + 1)) = Int.ofNat m + Int.negSucc k
        simp only [Int.negSucc_eq, Int.ofNat_eq_natCast]; omega
  | negSucc m =>
    cases b with
    | ofNat k =>
      rw [show PT.iadd (Int.negSucc m) (Int.ofNat k) = Bool.rec (motive := fun _ => Int) (Int.negSucc (m - k))
          (Int.ofNat (k - (m + 1))) (Nat.ble (m + 1) k) from rfl]
      cases h : Nat.ble (m + 1) k
      · have h' : ¬ (m + 1 ≤ k) := fun hle => by rw [Nat.ble_eq_true_of_le hle] at h; exact Bool.noConfusion h
        show Int.negSucc (m - k) = Int.negSucc m + Int.ofNat k
        simp only [Int.negSucc_eq, Int.ofNat_eq_natCast]; omega
      · have h' : m + 1 ≤ k := Nat.le_of_ble_eq_true h
        show Int.ofNat (k - (m + 1)) = Int.negSucc m + Int.ofNat k
        simp only [Int.negSucc_eq, Int.ofNat_eq_natCast]; omega
    | negSucc k =>
      show Int.negSucc (Nat.succ (m + k)) = Int.negSucc m + Int.negSucc k
      simp only [Int.negSucc_eq]; omega

theorem isub_eq (a b : ℤ) : PT.isub a b = a - b := by
  show PT.iadd a (PT.ineg b) = a - b
  rw [iadd_eq, ineg_eq]; omega

theorem toN_eq (a : ℤ) : PT.toN a = a.toNat := by
  cases a <;> rfl

theorem ile_eq (a b : ℤ) : PT.ile a b = decide (a ≤ b) := by
  show Int.rec (motive := fun _ => Bool) (fun _ => true) (fun _ => false) (PT.isub b a) = _
  rw [isub_eq]
  rcases h : b - a with m | m
  · rw [Int.ofNat_eq_natCast] at h
    have : a ≤ b := by omega
    simp [this]
  · have : ¬ a ≤ b := by rw [Int.negSucc_eq] at h; omega
    simp [this]

theorem absDig_eq (q s1 o b : ℕ) :
    PT.absDig q s1 o b = (q ^^^ (b - (o - ((q >>> s1) &&& o)))) + (o - ((q >>> s1) &&& o)) := rfl

/-! ## Packed numbers on the slots `j < N` -/

/-- Packed natural number: digit `d j` in slot `j < N` of width `s`. -/
def pkN (s N : ℕ) (d : ℕ → ℕ) : ℕ := ∑ j ∈ range N, d j * 2 ^ (s * j)

/-- Packed integer: signed digit `c j` in slot `j < N` of width `s`. -/
def pkZ (s N : ℕ) (c : ℕ → ℤ) : ℤ := ∑ j ∈ range N, c j * 2 ^ (s * j)

/-- `2^(s-1)` per slot (`BIAS`). -/
def bias (s N : ℕ) : ℕ := pkN s N (fun _ => 2 ^ (s - 1))

/-- Biased digit `c + 2^(s-1)` as a natural number. -/
def bd (s : ℕ) (c : ℤ) : ℕ := (c + 2 ^ (s - 1)).toNat

theorem pkN_succ' (s N : ℕ) (d : ℕ → ℕ) :
    pkN s (N + 1) d = 2 ^ s * pkN s N (fun j => d (j + 1)) + d 0 := by
  unfold pkN
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [mul_zero, pow_zero, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_add, pow_add, mul_one]
  ring

theorem pkN_add (s N : ℕ) (a b : ℕ → ℕ) :
    pkN s N a + pkN s N b = pkN s N (fun j => a j + b j) := by
  unfold pkN
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem pkN_sub (s N : ℕ) (a b : ℕ → ℕ) (h : ∀ j < N, b j ≤ a j) :
    pkN s N a - pkN s N b = pkN s N (fun j => a j - b j) := by
  apply Nat.sub_eq_of_eq_add
  rw [pkN_add]
  unfold pkN
  apply Finset.sum_congr rfl
  intro j hj
  dsimp only
  rw [Nat.sub_add_cancel (h j (Finset.mem_range.mp hj))]

theorem pkN_congr (s N : ℕ) (a b : ℕ → ℕ) (h : ∀ j < N, a j = b j) : pkN s N a = pkN s N b := by
  unfold pkN
  exact Finset.sum_congr rfl (fun j hj => by rw [h j (Finset.mem_range.mp hj)])

theorem ind_lt (TS : Finset ℕ) (v B j : ℕ) (hv : v < B) : (if j ∈ TS then v else 0) < B := by
  split_ifs <;> omega

theorem pkN_ind_sub (s N : ℕ) (TS : Finset ℕ) (u v : ℕ → ℕ) (h : ∀ j < N, j ∈ TS → v j ≤ u j) :
    pkN s N (fun j => if j ∈ TS then u j else 0) - pkN s N (fun j => if j ∈ TS then v j else 0) =
      pkN s N (fun j => if j ∈ TS then u j - v j else 0) := by
  rw [pkN_sub s N (fun j => if j ∈ TS then u j else 0) (fun j => if j ∈ TS then v j else 0)
    (fun j hj => by
      by_cases hT : j ∈ TS
      · simp only [hT, ↓reduceIte]; exact h j hj hT
      · simp [hT])]
  apply pkN_congr
  intro j _
  by_cases hT : j ∈ TS <;> simp [hT]

theorem div_slot (s m r : ℕ) (hr : r < s) : (s * m + r) / s = m := by
  rw [Nat.mul_add_div (by omega) m r, Nat.div_eq_of_lt hr, Nat.add_zero]

theorem mod_slot (s m r : ℕ) (hr : r < s) : (s * m + r) % s = r := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

/-- Bits of a packed number with digits below `2^s`: bit `i` is bit `i % s` of digit `i / s`. -/
theorem testBit_pkN (s : ℕ) (hs : 0 < s) :
    ∀ (N : ℕ) (d : ℕ → ℕ), (∀ j < N, d j < 2 ^ s) → ∀ i : ℕ,
      (pkN s N d).testBit i = (decide (i / s < N) && (d (i / s)).testBit (i % s)) := by
  intro N
  induction N with
  | zero => intro d _ i; simp [pkN]
  | succ N ih =>
    intro d hd i
    rw [pkN_succ', Nat.testBit_two_pow_mul_add _ (hd 0 (Nat.succ_pos N))]
    by_cases hi : i < s
    · have h1 : i / s = 0 := Nat.div_eq_of_lt hi
      have h2 : i % s = i := Nat.mod_eq_of_lt hi
      simp [hi, h1, h2]
    · have hsi : s ≤ i := Nat.le_of_not_lt hi
      simp only [hi, ↓reduceIte]
      rw [ih (fun j => d (j + 1)) (fun j hj => hd (j + 1) (by omega)) (i - s)]
      have h1 : i / s = (i - s) / s + 1 := Nat.div_eq_sub_div hs hsi
      have h2 : i % s = (i - s) % s := Nat.mod_eq_sub_mod hsi
      rw [h1, h2]
      simp

/-- Digit extraction from a packed natural number with digits below `2^s`. -/
theorem pkN_digit (s N : ℕ) (hs : 0 < s) (d : ℕ → ℕ) (hd : ∀ j < N, d j < 2 ^ s) (j : ℕ) (hj : j < N) :
    (pkN s N d >>> (s * j)) % 2 ^ s = d j := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, testBit_pkN s hs N d hd]
  by_cases hi : i < s
  · have h1 : (s * j + i) / s = j := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt hi, Nat.zero_add]
    have h2 : (s * j + i) % s = i := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
    simp [hi, h1, h2, hj]
  · have hbit : (d j).testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (hd j hj) (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hi)))
    simp [hi, hbit]

theorem pkN_eq_zero (s N : ℕ) (hs : 0 < s) (d : ℕ → ℕ) (hd : ∀ j < N, d j < 2 ^ s) (h0 : pkN s N d = 0) :
    ∀ j < N, d j = 0 := by
  intro j hj
  rw [← pkN_digit s N hs d hd j hj, h0, Nat.zero_shiftRight, Nat.zero_mod]

/-- A number below `2^(s N)` is the packed number of its own digits. -/
theorem pkN_digits (s : ℕ) : ∀ (N q : ℕ), q < 2 ^ (s * N) → pkN s N (fun j => (q >>> (s * j)) % 2 ^ s) = q := by
  intro N
  induction N with
  | zero =>
    intro q hq
    rw [Nat.mul_zero, pow_zero] at hq
    have : q = 0 := by omega
    subst this
    simp [pkN]
  | succ N ih =>
    intro q hq
    rw [pkN_succ']
    have h1 : ∀ j, q >>> (s * (j + 1)) = (q >>> s) >>> (s * j) := by
      intro j
      rw [← Nat.shiftRight_add]
      congr 1
      ring
    simp only [h1]
    rw [ih (q >>> s) ?_]
    · rw [Nat.mul_zero, Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow]
      exact Nat.div_add_mod q (2 ^ s)
    · rw [Nat.shiftRight_eq_div_pow]
      apply Nat.div_lt_of_lt_mul
      rw [← pow_add]
      convert hq using 2
      ring

theorem pkN_land (s : ℕ) (hs : 0 < s) (N : ℕ) (a b : ℕ → ℕ) (ha : ∀ j < N, a j < 2 ^ s)
    (hb : ∀ j < N, b j < 2 ^ s) : pkN s N a &&& pkN s N b = pkN s N (fun j => a j &&& b j) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_pkN s hs N a ha, testBit_pkN s hs N b hb,
    testBit_pkN s hs N (fun j => a j &&& b j) (fun j hj => Nat.and_lt_two_pow _ (hb j hj))]
  by_cases h : i / s < N <;> simp [h, Nat.testBit_and]

theorem pkN_xor (s : ℕ) (hs : 0 < s) (N : ℕ) (a b : ℕ → ℕ) (ha : ∀ j < N, a j < 2 ^ s)
    (hb : ∀ j < N, b j < 2 ^ s) : pkN s N a ^^^ pkN s N b = pkN s N (fun j => a j ^^^ b j) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, testBit_pkN s hs N a ha, testBit_pkN s hs N b hb,
    testBit_pkN s hs N (fun j => a j ^^^ b j) (fun j hj => Nat.xor_lt_two_pow (ha j hj) (hb j hj))]
  by_cases h : i / s < N <;> simp [h, Nat.testBit_xor]

/-! ## D5: slot sums by reduction mod `2^s - 1` -/

/-- D5 for any slot exponents: `2^(s m) ≡ 1` modulo `2^s - 1`. -/
theorem sum_mod_ones {ι : Type*} (s : ℕ) (S : Finset ι) (a f : ι → ℕ) (h : ∑ g ∈ S, a g < 2 ^ s - 1) :
    (∑ g ∈ S, a g * 2 ^ (s * f g)) % (2 ^ s - 1) = ∑ g ∈ S, a g := by
  have h1 : 2 ^ s ≡ 1 [MOD 2 ^ s - 1] := Nat.modEq_sub Nat.one_le_two_pow
  have h2 : ∀ g, a g * 2 ^ (s * f g) % (2 ^ s - 1) = a g % (2 ^ s - 1) := by
    intro g
    have h3 : a g * (2 ^ s) ^ f g ≡ a g * 1 ^ f g [MOD 2 ^ s - 1] := (h1.pow (f g)).mul_left (a g)
    rw [one_pow, mul_one, ← pow_mul] at h3
    exact h3
  rw [Finset.sum_nat_mod, Finset.sum_congr rfl (fun g _ => h2 g), ← Finset.sum_nat_mod]
  exact Nat.mod_eq_of_lt h

/-- D5 `slot_sum_mod`. The design's extra hypothesis `a j < 2^s` follows from the sum bound. -/
theorem slot_sum_mod (s N : ℕ) (a : ℕ → ℕ) (hsum : ∑ j ∈ range N, a j < 2 ^ s - 1) :
    pkN s N a % (2 ^ s - 1) = ∑ j ∈ range N, a j :=
  sum_mod_ones s (range N) a (fun j => j) hsum

/-! ## D2: balanced digits after the bias -/

theorem bd_cast (s : ℕ) (c : ℤ) (hc : -(2 : ℤ) ^ (s - 1) ≤ c) : (bd s c : ℤ) = c + 2 ^ (s - 1) := by
  unfold bd
  apply Int.toNat_of_nonneg
  linarith

theorem bd_lt (s : ℕ) (hs : 1 ≤ s) (c : ℤ) (hc : -(2 : ℤ) ^ (s - 1) ≤ c ∧ c < 2 ^ (s - 1)) : bd s c < 2 ^ s := by
  have h1 := bd_cast s c hc.1
  have h2 : (2 : ℤ) ^ s = 2 * 2 ^ (s - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h3 : (bd s c : ℤ) < 2 ^ s := by
    rw [h1, h2]
    linarith [hc.2]
  exact_mod_cast h3

theorem natAbs_le_of_bal (s : ℕ) (c : ℤ) (hc : -(2 : ℤ) ^ (s - 1) ≤ c ∧ c < 2 ^ (s - 1)) :
    c.natAbs ≤ 2 ^ (s - 1) := by
  have h : (c.natAbs : ℤ) ≤ 2 ^ (s - 1) := by
    rw [Int.natCast_natAbs]
    exact abs_le.mpr ⟨hc.1, hc.2.le⟩
  exact_mod_cast h

theorem natAbs_lt_of_bal (s : ℕ) (hs : 1 ≤ s) (c : ℤ) (hc : -(2 : ℤ) ^ (s - 1) ≤ c ∧ c < 2 ^ (s - 1)) :
    c.natAbs < 2 ^ s := by
  have h1 := natAbs_le_of_bal s c hc
  have h2 : 2 ^ (s - 1) < 2 ^ s := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

/-- `x + BIAS` is the packed natural number of the biased digits. -/
theorem pkZ_add_bias (s N : ℕ) (c : ℕ → ℤ) (hc : ∀ j < N, -(2 : ℤ) ^ (s - 1) ≤ c j) :
    pkZ s N c + (bias s N : ℤ) = (pkN s N (fun j => bd s (c j)) : ℤ) := by
  unfold pkZ bias pkN
  push_cast
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [bd_cast s (c j) (hc j (Finset.mem_range.mp hj))]
  ring

/-- D2 `digit_of_balanced`: `x = ∑_{j<N} c j 2^(s j)` with `-2^(s-1) ≤ c j < 2^(s-1)`. Then `x + BIAS ≥ 0` and slot
`j` of `x + BIAS` is `c j + 2^(s-1)`. -/
theorem digit_of_balanced (s N : ℕ) (hs : 1 ≤ s) (c : ℕ → ℤ)
    (hc : ∀ j < N, -(2 : ℤ) ^ (s - 1) ≤ c j ∧ c j < 2 ^ (s - 1)) (j : ℕ) (hj : j < N) :
    0 ≤ pkZ s N c + (bias s N : ℤ) ∧
      ((((pkZ s N c + (bias s N : ℤ)).toNat >>> (s * j)) % 2 ^ s : ℕ) : ℤ) = c j + 2 ^ (s - 1) := by
  rw [pkZ_add_bias s N c (fun i hi => (hc i hi).1)]
  refine ⟨by positivity, ?_⟩
  rw [Int.toNat_natCast,
    pkN_digit s N (by omega) _ (fun i hi => bd_lt s hs (c i) (hc i hi)) j hj]
  exact bd_cast s (c j) (hc j hj).1

/-! ## D3: the slot-wise absolute value `absDig` -/

theorem xor_split (k A B a b : ℕ) (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    (2 ^ k * A + a) ^^^ (2 ^ k * B + b) = 2 ^ k * (A ^^^ B) + (a ^^^ b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add A ha, Nat.testBit_two_pow_mul_add B hb,
    Nat.testBit_two_pow_mul_add (A ^^^ B) (Nat.xor_lt_two_pow ha hb)]
  by_cases h : i < k <;> simp [h, Nat.testBit_xor]

theorem xor_top (k r : ℕ) (hr : r < 2 ^ k) : (2 ^ k + r) ^^^ 2 ^ k = r := by
  have h := xor_split k 1 1 r 0 hr (Nat.two_pow_pos k)
  rw [Nat.mul_one, Nat.add_zero, Nat.xor_self, Nat.mul_zero, Nat.zero_add, Nat.xor_zero] at h
  exact h

theorem xor_mask (k : ℕ) : ∀ d, d < 2 ^ k → d ^^^ (2 ^ k - 1) = 2 ^ k - 1 - d := by
  induction k with
  | zero =>
    intro d hd
    rw [pow_zero] at hd
    obtain rfl : d = 0 := by omega
    simp
  | succ k ih =>
    intro d hd
    have hk : 0 < 2 ^ k := Nat.two_pow_pos k
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
    obtain ⟨B, b, hb, rfl⟩ : ∃ B b, b < 2 ^ k ∧ d = 2 ^ k * B + b :=
      ⟨d / 2 ^ k, d % 2 ^ k, Nat.mod_lt _ hk, (Nat.div_add_mod d (2 ^ k)).symm⟩
    have hB : B < 2 := by
      by_contra hc
      have : 2 ^ k * 2 ≤ 2 ^ k * B := Nat.mul_le_mul_left _ (by omega)
      omega
    have hm : 2 ^ (k + 1) - 1 = 2 ^ k * 1 + (2 ^ k - 1) := by omega
    rw [hm, xor_split k B 1 b (2 ^ k - 1) hb (by omega), ih b hb]
    interval_cases B
    · rw [Nat.zero_xor]; omega
    · rw [Nat.xor_self]; omega

/-- One slot of `absDig`: the biased digit `d ∈ [0, 2^(k+1))` gives `|d - 2^k|`. -/
theorem digit_abs (k d : ℕ) (hd : d < 2 ^ (k + 1)) :
    (d ^^^ (2 ^ k - (1 - d / 2 ^ k))) + (1 - d / 2 ^ k) = ((d : ℤ) - 2 ^ k).natAbs := by
  have hk : 0 < 2 ^ k := Nat.two_pow_pos k
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
  by_cases h : 2 ^ k ≤ d
  · obtain ⟨r, rfl⟩ : ∃ r, d = 2 ^ k + r := ⟨d - 2 ^ k, by omega⟩
    have hr : r < 2 ^ k := by omega
    have ht : (2 ^ k + r) / 2 ^ k = 1 := by
      have h' := Nat.mul_add_div hk 1 r
      rw [Nat.mul_one, Nat.div_eq_of_lt hr, Nat.add_zero] at h'
      exact h'
    rw [ht, Nat.sub_self, Nat.sub_zero, Nat.add_zero, xor_top k r hr]
    have e : ((2 ^ k + r : ℕ) : ℤ) - 2 ^ k = (r : ℤ) := by push_cast; ring
    rw [e, Int.natAbs_natCast]
  · have hlt : d < 2 ^ k := Nat.lt_of_not_le h
    rw [Nat.div_eq_of_lt hlt, Nat.sub_zero, xor_mask k d hlt]
    have e : (d : ℤ) - 2 ^ k = -((2 ^ k - d : ℕ) : ℤ) := by
      rw [Nat.cast_sub hlt.le]; push_cast; ring
    rw [e, Int.natAbs_neg, Int.natAbs_natCast]
    omega

/-- Keep-mask extraction: `(q >> SC) & KEEP` gives `d j / 2^SC` on the slots `j ∈ TS` and `0` elsewhere. -/
theorem shr_land_keep (s N SC : ℕ) (hSC : SC < s) (TS : Finset ℕ) (d : ℕ → ℕ) (hd : ∀ j < N, d j < 2 ^ s) :
    (pkN s N d >>> SC) &&& pkN s N (fun j => if j ∈ TS then 2 ^ (s - SC) - 1 else 0) =
      pkN s N (fun j => if j ∈ TS then d j / 2 ^ SC else 0) := by
  have hs : 0 < s := by omega
  have h2s : 0 < 2 ^ s := Nat.two_pow_pos s
  have hk : ∀ j < N, (fun j => if j ∈ TS then 2 ^ (s - SC) - 1 else 0) j < 2 ^ s := by
    intro j _
    have h1 : 2 ^ (s - SC) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact ind_lt TS _ _ j (by omega)
  have hq : ∀ j < N, (fun j => if j ∈ TS then d j / 2 ^ SC else 0) j < 2 ^ s := by
    intro j hj
    exact ind_lt TS _ _ j (lt_of_le_of_lt (Nat.div_le_self _ _) (hd j hj))
  apply Nat.eq_of_testBit_eq
  intro i
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < s ∧ i = s * m + r :=
    ⟨i / s, i % s, Nat.mod_lt _ hs, (Nat.div_add_mod i s).symm⟩
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_pkN s hs N d hd, testBit_pkN s hs N _ hk,
    testBit_pkN s hs N _ hq, div_slot s m r hr, mod_slot s m r hr]
  by_cases hmN : m < N
  · by_cases hT : m ∈ TS
    · simp only [hT, hmN, ↓reduceIte, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one,
        Nat.testBit_div_two_pow]
      by_cases hrs : r < s - SC
      · have e : SC + (s * m + r) = s * m + (r + SC) := by ring
        rw [e, div_slot s m (r + SC) (by omega), mod_slot s m (r + SC) (by omega)]
        simp [hmN, hrs]
      · have hz : (d m).testBit (r + SC) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (hd m hmN) (Nat.pow_le_pow_right (by norm_num) (by omega)))
        simp [hrs, hz]
    · simp [hT, hmN]
  · simp [hmN]

/-- D3, generic slot form: on the slots `j ∈ TS` (where `ONES` and `BIAS` sit) `absDig` returns `|d j - 2^(s-1)|`, on
the other slots the digit itself. -/
theorem absDig_pkN (s : ℕ) (hs : 1 ≤ s) (N : ℕ) (TS : Finset ℕ) (d : ℕ → ℕ) (hd : ∀ j < N, d j < 2 ^ s) :
    PT.absDig (pkN s N d) (s - 1) (pkN s N (fun j => if j ∈ TS then 1 else 0))
        (pkN s N (fun j => if j ∈ TS then 2 ^ (s - 1) else 0)) =
      pkN s N (fun j => if j ∈ TS then ((d j : ℤ) - 2 ^ (s - 1)).natAbs else d j) := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hs' : 0 < k + 1 := Nat.succ_pos k
  have hpk : 0 < 2 ^ k := Nat.two_pow_pos k
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
  have ht : ∀ j < N, d j / 2 ^ k ≤ 1 := by
    intro j hj
    have h1 := hd j hj
    have h3 : d j / 2 ^ k < 2 := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← h2]; exact h1)
    omega
  have hf : (pkN (k + 1) N d >>> k) &&& pkN (k + 1) N (fun j => if j ∈ TS then 1 else 0) =
      pkN (k + 1) N (fun j => if j ∈ TS then d j / 2 ^ k else 0) := by
    have e : pkN (k + 1) N (fun j => if j ∈ TS then 1 else 0) =
        pkN (k + 1) N (fun j => if j ∈ TS then 2 ^ (k + 1 - k) - 1 else 0) := by
      apply pkN_congr; intro j _; simp
    rw [e]
    exact shr_land_keep (k + 1) N k (by omega) TS d hd
  have hn : pkN (k + 1) N (fun j => if j ∈ TS then 1 else 0) -
      pkN (k + 1) N (fun j => if j ∈ TS then d j / 2 ^ k else 0) =
      pkN (k + 1) N (fun j => if j ∈ TS then 1 - d j / 2 ^ k else 0) :=
    pkN_ind_sub (k + 1) N TS (fun _ => 1) (fun j => d j / 2 ^ k) (fun j hj _ => ht j hj)
  have hb : pkN (k + 1) N (fun j => if j ∈ TS then 2 ^ k else 0) -
      pkN (k + 1) N (fun j => if j ∈ TS then 1 - d j / 2 ^ k else 0) =
      pkN (k + 1) N (fun j => if j ∈ TS then 2 ^ k - (1 - d j / 2 ^ k) else 0) :=
    pkN_ind_sub (k + 1) N TS (fun _ => 2 ^ k) (fun j => 1 - d j / 2 ^ k)
      (fun j _ _ => by show 1 - d j / 2 ^ k ≤ 2 ^ k; exact le_trans (Nat.sub_le 1 _) Nat.one_le_two_pow)
  have hx : pkN (k + 1) N d ^^^ pkN (k + 1) N (fun j => if j ∈ TS then 2 ^ k - (1 - d j / 2 ^ k) else 0) =
      pkN (k + 1) N (fun j => d j ^^^ (if j ∈ TS then 2 ^ k - (1 - d j / 2 ^ k) else 0)) :=
    pkN_xor (k + 1) hs' N d _ hd (fun j _ => ind_lt TS _ _ j (by omega))
  rw [absDig_eq, hf, hn, hb, hx, pkN_add]
  apply pkN_congr
  intro j hj
  by_cases hT : j ∈ TS
  · simp only [hT, ↓reduceIte]
    exact digit_abs k (d j) (hd j hj)
  · simp only [hT, ↓reduceIte, Nat.xor_zero, Nat.add_zero]

/-! ## D4: the floored kept digits -/

/-- One slot of D4: `⌊c / 2^SC⌋ = (c + 2^(s-1)) / 2^SC - 2^(s-1-SC)` for `SC ≤ s - 1`. -/
theorem floor_digit (s SC : ℕ) (hSC : SC ≤ s - 1) (c : ℤ) (hc : -(2 : ℤ) ^ (s - 1) ≤ c) :
    ((bd s c / 2 ^ SC : ℕ) : ℤ) - ((2 ^ (s - 1 - SC) : ℕ) : ℤ) = c / 2 ^ SC := by
  have e2 : (2 : ℤ) ^ (s - 1) = 2 ^ (s - 1 - SC) * 2 ^ SC := by
    rw [← pow_add]; congr 1; omega
  rw [Int.natCast_ediv, bd_cast s c hc]
  push_cast
  rw [e2, Int.add_mul_ediv_right _ _ (by positivity)]
  ring

/-- No bit of `x < 2^s` in `[t, s)` means `x < 2^t`. -/
theorem lt_of_and_top (s t x : ℕ) (hts : t ≤ s) (hx : x < 2 ^ s) (h : x &&& (2 ^ s - 2 ^ t) = 0) : x < 2 ^ t := by
  have e : 2 ^ s - 2 ^ t = 2 ^ t * (2 ^ (s - t) - 1) + 0 := by
    rw [Nat.add_zero, Nat.mul_sub_one, ← pow_add, Nat.add_sub_cancel' hts]
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_cases his : i < s
  · have hm : (2 ^ s - 2 ^ t).testBit i = true := by
      rw [e, Nat.testBit_two_pow_mul_add _ (Nat.two_pow_pos t), Nat.testBit_two_pow_sub_one]
      simp only [show ¬ i < t by omega, ↓reduceIte]
      exact decide_eq_true (by omega)
    have h1 := congrArg (fun y => y.testBit i) h
    simp only [Nat.testBit_and, hm, Bool.and_true, Nat.zero_testBit] at h1
    exact h1
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))

end PTMDigits

namespace PTM

open Finset PTMDigits

/-! ## The mixed-radix index -/

theorem mem_Gbox {n : ℕ} (Dv g : Fin n → ℕ) : g ∈ Gbox Dv ↔ ∀ i, g i < Dv i := by
  simp [Gbox, Fintype.mem_piFinset]

theorem idx_add {n : ℕ} (Dv a b : Fin n → ℕ) : idx Dv (a + b) = idx Dv a + idx Dv b := by
  unfold idx
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.add_apply, add_mul]

theorem idx_zero {n : ℕ} (Dv : Fin n → ℕ) : idx Dv 0 = 0 := by
  simp [idx]

theorem prod_lt_zero {n : ℕ} (Dv : Fin (n + 1) → ℕ) : (∏ k : Fin (n + 1) with k < 0, Dv k) = 1 := by
  rw [Finset.prod_filter]
  simp

theorem prod_lt_succ {n : ℕ} (Dv : Fin (n + 1) → ℕ) (i : Fin n) :
    (∏ k : Fin (n + 1) with k < i.succ, Dv k) = Dv 0 * ∏ k : Fin n with k < i, Dv k.succ := by
  rw [Finset.prod_filter, Finset.prod_filter, Fin.prod_univ_succ]
  simp [Fin.succ_pos]

theorem idx_succ {n : ℕ} (Dv a : Fin (n + 1) → ℕ) :
    idx Dv a = a 0 + Dv 0 * idx (fun i => Dv i.succ) (fun i => a i.succ) := by
  unfold idx
  rw [Fin.sum_univ_succ, prod_lt_zero, Finset.mul_sum, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [prod_lt_succ]
  ring

theorem idx_inj : ∀ {n : ℕ} (Dv a b : Fin n → ℕ), (∀ i, a i < Dv i) → (∀ i, b i < Dv i) →
    idx Dv a = idx Dv b → a = b := by
  intro n
  induction n with
  | zero => intro Dv a b _ _ _; funext i; exact i.elim0
  | succ n ih =>
    intro Dv a b ha hb h
    rw [idx_succ, idx_succ] at h
    have h0 : a 0 = b 0 := by
      have h1 := congrArg (· % Dv 0) h
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha 0), Nat.mod_eq_of_lt (hb 0)] at h1
      exact h1
    have hD : 0 < Dv 0 := lt_of_le_of_lt (Nat.zero_le _) (ha 0)
    have ht : idx (fun i => Dv i.succ) (fun i => a i.succ) = idx (fun i => Dv i.succ) (fun i => b i.succ) := by
      rw [h0] at h
      exact Nat.eq_of_mul_eq_mul_left hD (by omega)
    have h2 := ih (fun i => Dv i.succ) (fun i => a i.succ) (fun i => b i.succ) (fun i => ha i.succ)
      (fun i => hb i.succ) ht
    funext i
    refine Fin.cases h0 (fun j => ?_) i
    exact congrFun h2 j

theorem idx_inj_box {n : ℕ} (Dv : Fin n → ℕ) {a b : Fin n → ℕ} (ha : a ∈ Gbox Dv) (hb : b ∈ Gbox Dv)
    (h : idx Dv a = idx Dv b) : a = b :=
  idx_inj Dv a b ((mem_Gbox Dv a).mp ha) ((mem_Gbox Dv b).mp hb) h

/-- Every slot below `∏ Dv` is the index of a grid point. -/
theorem idx_surj : ∀ {n : ℕ} (Dv : Fin n → ℕ) (j : ℕ), j < ∏ i, Dv i → ∃ g ∈ Gbox Dv, idx Dv g = j := by
  intro n
  induction n with
  | zero =>
    intro Dv j hj
    rw [Fin.prod_univ_zero] at hj
    refine ⟨fun i => i.elim0, (mem_Gbox Dv _).mpr (fun i => i.elim0), ?_⟩
    simp [idx]
    omega
  | succ n ih =>
    intro Dv j hj
    rw [Fin.prod_univ_succ] at hj
    have hD : 0 < Dv 0 := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hj; omega)
    have hj' : j / Dv 0 < ∏ i : Fin n, Dv i.succ := by
      rw [Nat.div_lt_iff_lt_mul hD, mul_comm]; exact hj
    obtain ⟨g', hg', hidx⟩ := ih (fun i => Dv i.succ) (j / Dv 0) hj'
    refine ⟨Fin.cons (j % Dv 0) g', (mem_Gbox Dv _).mpr ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun k => ?_) i
      · rw [Fin.cons_zero]; exact Nat.mod_lt _ hD
      · rw [Fin.cons_succ]; exact (mem_Gbox _ g').mp hg' k
    · rw [idx_succ, Fin.cons_zero]
      have e : (fun i : Fin n => (Fin.cons (j % Dv 0) g' : Fin (n + 1) → ℕ) i.succ) = g' :=
        funext (fun i => Fin.cons_succ _ _ _)
      rw [e, hidx]
      exact Nat.mod_add_div j (Dv 0)

/-! ## Slot digits of a coefficient function -/

/-- a slot bound for the whole grid -/
def Mbox {n : ℕ} (Dv : Fin n → ℕ) : ℕ := (Gbox Dv).sup (idx Dv) + 1

theorem idx_lt_Mbox {n : ℕ} (Dv : Fin n → ℕ) {g : Fin n → ℕ} (hg : g ∈ Gbox Dv) : idx Dv g < Mbox Dv :=
  Nat.lt_succ_of_le (Finset.le_sup (f := idx Dv) hg)

/-- slot `j` digit of a coefficient function on `S` -/
def sdN {n : ℕ} (Dv : Fin n → ℕ) (S : Finset (Fin n → ℕ)) (e : (Fin n → ℕ) → ℕ) (j : ℕ) : ℕ :=
  ∑ g ∈ S, if idx Dv g = j then e g else 0

theorem sum_eq_pkN (s : ℕ) {n : ℕ} (Dv : Fin n → ℕ) (S : Finset (Fin n → ℕ)) (e : (Fin n → ℕ) → ℕ) (M : ℕ)
    (hM : ∀ g ∈ S, idx Dv g < M) : ∑ g ∈ S, e g * 2 ^ (s * idx Dv g) = pkN s M (sdN Dv S e) := by
  unfold pkN sdN
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g hg
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range.mpr (hM g hg)]

theorem sdN_idx {n : ℕ} (Dv : Fin n → ℕ) {S : Finset (Fin n → ℕ)} (hS : S ⊆ Gbox Dv) (e : (Fin n → ℕ) → ℕ)
    {g : Fin n → ℕ} (hg : g ∈ S) : sdN Dv S e (idx Dv g) = e g := by
  unfold sdN
  rw [Finset.sum_eq_single g]
  · simp
  · intro b hb hbg
    have hne : idx Dv b ≠ idx Dv g := fun h => hbg (idx_inj_box Dv (hS hb) (hS hg) h)
    simp [hne]
  · intro h; exact absurd hg h

theorem sdN_out {n : ℕ} (Dv : Fin n → ℕ) (S : Finset (Fin n → ℕ)) (e : (Fin n → ℕ) → ℕ) {j : ℕ}
    (hj : j ∉ S.image (idx Dv)) : sdN Dv S e j = 0 := by
  unfold sdN
  apply Finset.sum_eq_zero
  intro g hg
  have : idx Dv g ≠ j := fun h => hj (Finset.mem_image.mpr ⟨g, hg, h⟩)
  simp [this]

theorem sdN_lt {n : ℕ} (Dv : Fin n → ℕ) {S : Finset (Fin n → ℕ)} (hS : S ⊆ Gbox Dv) (e : (Fin n → ℕ) → ℕ)
    {B : ℕ} (hB : ∀ g ∈ S, e g < B) (h0 : 0 < B) (j : ℕ) : sdN Dv S e j < B := by
  by_cases hj : j ∈ S.image (idx Dv)
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hj
    rw [sdN_idx Dv hS e hg]; exact hB g hg
  · rw [sdN_out Dv S e hj]; exact h0

theorem mem_image_idx {n : ℕ} (Dv : Fin n → ℕ) {S : Finset (Fin n → ℕ)} (hS : S ⊆ Gbox Dv) {g : Fin n → ℕ}
    (hg : g ∈ Gbox Dv) : idx Dv g ∈ S.image (idx Dv) ↔ g ∈ S := by
  constructor
  · intro h
    obtain ⟨g', hg', he⟩ := Finset.mem_image.mp h
    rw [← idx_inj_box Dv (hS hg') hg he]; exact hg'
  · intro h; exact Finset.mem_image.mpr ⟨g, h, rfl⟩

/-- A mask over `S ⊆ Gbox` as a slot form over `Mbox`. -/
theorem mask_eq_pkN (s : ℕ) {n : ℕ} (Dv : Fin n → ℕ) {S : Finset (Fin n → ℕ)} (hS : S ⊆ Gbox Dv) (v : ℕ) :
    maskOf s Dv S v = pkN s (Mbox Dv) (fun j => if j ∈ S.image (idx Dv) then v else 0) := by
  unfold maskOf
  rw [sum_eq_pkN s Dv S (fun _ => v) (Mbox Dv) (fun g hg => idx_lt_Mbox Dv (hS hg))]
  apply pkN_congr
  intro j _
  by_cases hj : j ∈ S.image (idx Dv)
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hj
    rw [sdN_idx Dv hS _ hg]
    simp [hj]
  · rw [sdN_out Dv S _ hj]
    simp [hj]

/-! ## Packed values and masks -/

theorem kron_congr (s : ℕ) {n : ℕ} (Dv : Fin n → ℕ) (S : Finset (Fin n → ℕ)) (c c' : (Fin n → ℕ) → ℤ)
    (h : ∀ g ∈ S, c g = c' g) : kron s Dv S c = kron s Dv S c' := by
  unfold kron
  exact Finset.sum_congr rfl (fun g hg => by rw [h g hg])

/-- `x + BIAS` for `x = kron S c` is the Nat sum of the biased digits. -/
theorem kron_add_mask (s : ℕ) {n : ℕ} (Dv : Fin n → ℕ) (S : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → ℤ)
    (hc : ∀ g ∈ S, -(2 : ℤ) ^ (s - 1) ≤ c g) :
    kron s Dv S c + (maskOf s Dv S (2 ^ (s - 1)) : ℤ) =
      ((∑ g ∈ S, bd s (c g) * 2 ^ (s * idx Dv g) : ℕ) : ℤ) := by
  unfold kron maskOf
  push_cast
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g hg
  rw [bd_cast s (c g) (hc g hg)]
  ring

theorem cast_sum_sub_mask (s : ℕ) {n : ℕ} (Dv : Fin n → ℕ) (K : Finset (Fin n → ℕ)) (A : (Fin n → ℕ) → ℕ)
    (v : ℕ) :
    ((∑ g ∈ K, A g * 2 ^ (s * idx Dv g) : ℕ) : ℤ) - (maskOf s Dv K v : ℤ) =
      kron s Dv K (fun g => (A g : ℤ) - (v : ℤ)) := by
  unfold kron maskOf
  push_cast
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro g _
  ring

/-- D2 + D3 on a subset of the grid: `absDig` of the biased packed value is the packed `|c|`. -/
theorem absDig_kron (s : ℕ) (hs : 1 ≤ s) {n : ℕ} (Dv : Fin n → ℕ) {S : Finset (Fin n → ℕ)} (hS : S ⊆ Gbox Dv)
    (c : (Fin n → ℕ) → ℤ) (hc : ∀ g ∈ S, -(2 : ℤ) ^ (s - 1) ≤ c g ∧ c g < 2 ^ (s - 1)) :
    PT.absDig (kron s Dv S c + (maskOf s Dv S (2 ^ (s - 1)) : ℤ)).toNat (s - 1) (maskOf s Dv S 1)
        (maskOf s Dv S (2 ^ (s - 1))) = ∑ g ∈ S, (c g).natAbs * 2 ^ (s * idx Dv g) := by
  have hM : ∀ g ∈ S, idx Dv g < Mbox Dv := fun g hg => idx_lt_Mbox Dv (hS hg)
  have hdig : ∀ j < Mbox Dv, sdN Dv S (fun g => bd s (c g)) j < 2 ^ s :=
    fun j _ => sdN_lt Dv hS _ (fun g hg => bd_lt s hs (c g) (hc g hg)) (Nat.two_pow_pos s) j
  rw [kron_add_mask s Dv S c (fun g hg => (hc g hg).1), Int.toNat_natCast,
    sum_eq_pkN s Dv S (fun g => bd s (c g)) (Mbox Dv) hM, mask_eq_pkN s Dv hS, mask_eq_pkN s Dv hS,
    absDig_pkN s hs (Mbox Dv) (S.image (idx Dv)) _ hdig,
    sum_eq_pkN s Dv S (fun g => (c g).natAbs) (Mbox Dv) hM]
  apply pkN_congr
  intro j _
  by_cases hj : j ∈ S.image (idx Dv)
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hj
    simp only [hj, ↓reduceIte, sdN_idx Dv hS _ hg]
    rw [bd_cast s (c g) (hc g hg).1]
    congr 1
    ring
  · simp only [hj, ↓reduceIte, sdN_out Dv S _ hj]

/-- D5 support: `&` with the all-ones mask of `T ⊆ S` keeps the slots of `T`. -/
theorem land_mask (s : ℕ) (hs : 0 < s) {n : ℕ} (Dv : Fin n → ℕ) {S T : Finset (Fin n → ℕ)} (hS : S ⊆ Gbox Dv)
    (hT : T ⊆ S) (a : (Fin n → ℕ) → ℕ) (ha : ∀ g ∈ S, a g < 2 ^ s) :
    (∑ g ∈ S, a g * 2 ^ (s * idx Dv g)) &&& maskOf s Dv T (2 ^ s - 1) = ∑ g ∈ T, a g * 2 ^ (s * idx Dv g) := by
  have hTG : T ⊆ Gbox Dv := hT.trans hS
  have hM : ∀ g ∈ S, idx Dv g < Mbox Dv := fun g hg => idx_lt_Mbox Dv (hS hg)
  have h2s : 0 < 2 ^ s := Nat.two_pow_pos s
  rw [sum_eq_pkN s Dv S a (Mbox Dv) hM, mask_eq_pkN s Dv hTG,
    sum_eq_pkN s Dv T a (Mbox Dv) (fun g hg => hM g (hT hg)),
    pkN_land s hs (Mbox Dv) (sdN Dv S a) (fun j => if j ∈ T.image (idx Dv) then 2 ^ s - 1 else 0)
      (fun j _ => sdN_lt Dv hS a ha h2s j) (fun j _ => ind_lt _ _ _ j (by omega))]
  apply pkN_congr
  intro j _
  by_cases hj : j ∈ T.image (idx Dv)
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hj
    simp only [hj, ↓reduceIte, sdN_idx Dv hS a (hT hg), sdN_idx Dv hTG a hg, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (ha g (hT hg))
  · simp only [hj, ↓reduceIte, Nat.and_zero, sdN_out Dv T a hj]

/-- D4 support: `(Q >> SC) & KEEPF` for the keep mask of `T ⊆ S`. -/
theorem shr_land_mask (s SC : ℕ) (hSC : SC < s) {n : ℕ} (Dv : Fin n → ℕ) {S T : Finset (Fin n → ℕ)}
    (hS : S ⊆ Gbox Dv) (hT : T ⊆ S) (a : (Fin n → ℕ) → ℕ) (ha : ∀ g ∈ S, a g < 2 ^ s) :
    ((∑ g ∈ S, a g * 2 ^ (s * idx Dv g)) >>> SC) &&& maskOf s Dv T (2 ^ (s - SC) - 1) =
      ∑ g ∈ T, a g / 2 ^ SC * 2 ^ (s * idx Dv g) := by
  have hTG : T ⊆ Gbox Dv := hT.trans hS
  have hM : ∀ g ∈ S, idx Dv g < Mbox Dv := fun g hg => idx_lt_Mbox Dv (hS hg)
  have h2s : 0 < 2 ^ s := Nat.two_pow_pos s
  rw [sum_eq_pkN s Dv S a (Mbox Dv) hM, mask_eq_pkN s Dv hTG,
    sum_eq_pkN s Dv T (fun g => a g / 2 ^ SC) (Mbox Dv) (fun g hg => hM g (hT hg)),
    shr_land_keep s (Mbox Dv) SC hSC (T.image (idx Dv)) (sdN Dv S a) (fun j _ => sdN_lt Dv hS a ha h2s j)]
  apply pkN_congr
  intro j _
  by_cases hj : j ∈ T.image (idx Dv)
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hj
    simp only [hj, ↓reduceIte, sdN_idx Dv hS a (hT hg), sdN_idx Dv hTG _ hg]
  · simp only [hj, ↓reduceIte, sdN_out Dv T _ hj]

/-- The `BAD` check of `mkOk1`, slot by slot. -/
theorem land_bad (s : ℕ) (hs : 0 < s) {n : ℕ} (Dv : Fin n → ℕ) {R K : Finset (Fin n → ℕ)} (hRG : R ⊆ Gbox Dv)
    (hKR : K ⊆ R) (a : (Fin n → ℕ) → ℕ) (ha : ∀ g ∈ R, a g < 2 ^ s) (v : ℕ) (hv : v ≤ 2 ^ s - 1)
    (h : (∑ g ∈ R, a g * 2 ^ (s * idx Dv g)) &&& (maskOf s Dv R (2 ^ s - 1) - maskOf s Dv K v) = 0) :
    ∀ g ∈ R, a g &&& (2 ^ s - 1 - if g ∈ K then v else 0) = 0 := by
  have hKG : K ⊆ Gbox Dv := hKR.trans hRG
  have hM : ∀ g ∈ R, idx Dv g < Mbox Dv := fun g hg => idx_lt_Mbox Dv (hRG hg)
  have h2s : 0 < 2 ^ s := Nat.two_pow_pos s
  have hsub : maskOf s Dv R (2 ^ s - 1) - maskOf s Dv K v =
      pkN s (Mbox Dv) (fun j => (if j ∈ R.image (idx Dv) then 2 ^ s - 1 else 0) -
        (if j ∈ K.image (idx Dv) then v else 0)) := by
    rw [mask_eq_pkN s Dv hRG, mask_eq_pkN s Dv hKG]
    apply pkN_sub
    intro j _
    by_cases hjK : j ∈ K.image (idx Dv)
    · have hjR : j ∈ R.image (idx Dv) := Finset.image_subset_image hKR hjK
      simp only [hjR, hjK, ↓reduceIte]; exact hv
    · simp only [hjK, ↓reduceIte]; exact Nat.zero_le _
  have hbd : ∀ j < Mbox Dv, (fun j => (if j ∈ R.image (idx Dv) then 2 ^ s - 1 else 0) -
      (if j ∈ K.image (idx Dv) then v else 0)) j < 2 ^ s := by
    intro j _
    show (if j ∈ R.image (idx Dv) then 2 ^ s - 1 else 0) - (if j ∈ K.image (idx Dv) then v else 0) < 2 ^ s
    split_ifs <;> omega
  rw [sum_eq_pkN s Dv R a (Mbox Dv) hM, hsub,
    pkN_land s hs (Mbox Dv) (sdN Dv R a) _ (fun j _ => sdN_lt Dv hRG a ha h2s j) hbd] at h
  have hz := pkN_eq_zero s (Mbox Dv) hs
    (fun j => sdN Dv R a j &&& ((if j ∈ R.image (idx Dv) then 2 ^ s - 1 else 0) -
      (if j ∈ K.image (idx Dv) then v else 0))) (fun j hj => Nat.and_lt_two_pow _ (hbd j hj)) h
  intro g hg
  have h1 := hz (idx Dv g) (hM g hg)
  have hjR : idx Dv g ∈ R.image (idx Dv) := Finset.mem_image_of_mem _ hg
  have hjK : (idx Dv g ∈ K.image (idx Dv)) = (g ∈ K) := propext (mem_image_idx Dv hKG (hRG hg))
  simp only [sdN_idx Dv hRG a hg, hjR, hjK, ↓reduceIte] at h1
  exact h1

/-! ## The core operations in Mathlib terms -/

theorem part_P_eq (ly : Lay) (x : ℤ) :
    (part ly x).P = ((((x + (ly.BIASF : ℤ)).toNat >>> ly.SC) &&& ly.KEEPF : ℕ) : ℤ) - (ly.BIASK : ℤ) := by
  show PT.isub ((((PT.toN (PT.iadd x (ly.BIASF : ℤ))) >>> ly.SC) &&& ly.KEEPF : ℕ) : ℤ) (ly.BIASK : ℤ) = _
  rw [isub_eq, iadd_eq, toN_eq]

theorem part_ks_eq (ly : Lay) (x : ℤ) :
    (part ly x).ks = (PT.absDig (x + (ly.BIASF : ℤ)).toNat (ly.s - 1) ly.ONESF ly.BIASF &&& ly.KEEPALL) % ly.MS := by
  show (PT.absDig (PT.toN (PT.iadd x (ly.BIASF : ℤ))) (ly.s - 1) ly.ONESF ly.BIASF &&& ly.KEEPALL) % ly.MS = _
  rw [iadd_eq, toN_eq]

theorem part_drop_eq (ly : Lay) (x : ℤ) :
    (part ly x).drop = (PT.absDig (x + (ly.BIASF : ℤ)).toNat (ly.s - 1) ly.ONESF ly.BIASF &&& ly.HIGH) % ly.MS := by
  show (PT.absDig (PT.toN (PT.iadd x (ly.BIASF : ℤ))) (ly.s - 1) ly.ONESF ly.BIASF &&& ly.HIGH) % ly.MS = _
  rw [iadd_eq, toN_eq]

theorem l1N_eq (ly : Lay) (P : ℤ) :
    l1N ly P = PT.absDig (P + (ly.BIASKF : ℤ)).toNat (ly.s - 1) ly.ONESK ly.BIASKF % ly.MS := by
  show PT.absDig (PT.toN (PT.iadd P (ly.BIASKF : ℤ))) (ly.s - 1) ly.ONESK ly.BIASKF % ly.MS = _
  rw [iadd_eq, toN_eq]

theorem mkOk1_facts (ly : Lay) (P : ℤ) (h : mkOk1 ly P = true) :
    0 ≤ P + (ly.BIASKF : ℤ) ∧ (P + (ly.BIASKF : ℤ)).toNat >>> ly.TOPK = 0 ∧
      PT.absDig (P + (ly.BIASKF : ℤ)).toNat (ly.s - 1) ly.ONESK ly.BIASKF &&& ly.BAD = 0 := by
  have h' : (PT.ile 0 (PT.iadd P (ly.BIASKF : ℤ)) &&
      (Nat.beq (PT.toN (PT.iadd P (ly.BIASKF : ℤ)) >>> ly.TOPK) 0 &&
        Nat.beq (PT.absDig (PT.toN (PT.iadd P (ly.BIASKF : ℤ))) (ly.s - 1) ly.ONESK ly.BIASKF &&& ly.BAD) 0)) =
      true := h
  rw [ile_eq, iadd_eq, toN_eq] at h'
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at h'
  exact h'

/-! ## Mask hypotheses -/

theorem K_sub_Gbox {n : ℕ} (Dv : Fin n → ℕ) {K : Finset (Fin n → ℕ)} (hK : ∀ a ∈ K, ∀ i, 2 * a i < Dv i) :
    K ⊆ Gbox Dv := by
  intro a ha
  rw [mem_Gbox]
  intro i
  have := hK a ha i
  omega

theorem add_mem_Gbox {n : ℕ} (Dv : Fin n → ℕ) {K : Finset (Fin n → ℕ)} (hK : ∀ a ∈ K, ∀ i, 2 * a i < Dv i)
    {a b : Fin n → ℕ} (ha : a ∈ K) (hb : b ∈ K) : a + b ∈ Gbox Dv := by
  rw [mem_Gbox]
  intro i
  have h1 := hK a ha i
  have h2 := hK b hb i
  rw [Pi.add_apply]
  omega

theorem mem_dataRange {n : ℕ} (Dv : Fin n → ℕ) (N : ℕ) (g : Fin n → ℕ) :
    g ∈ dataRange Dv N ↔ g ∈ Gbox Dv ∧ idx Dv g < N :=
  Finset.mem_filter

theorem dataRange_sub {n : ℕ} (Dv : Fin n → ℕ) (N : ℕ) : dataRange Dv N ⊆ Gbox Dv :=
  Finset.filter_subset _ _

/-- The mask hypotheses of `SPEC_digits_v2`: kept set `K`, radix vector `Dv`, data range `dataRange Dv ly.NKpos`. -/
structure MaskFacts (ly : Lay) (n : ℕ) (Dv : Fin n → ℕ) (K : Finset (Fin n → ℕ)) : Prop where
  hK : ∀ a ∈ K, ∀ i, 2 * a i < Dv i
  hn : ly.n = n
  hSC : ly.SC + 10 < ly.s
  hMS : ly.MS = 2 ^ ly.s - 1
  hHALF : ly.HALF = 2 ^ (ly.s - 1)
  hNK : ly.NK = K.card
  hONESF : ly.ONESF = maskOf ly.s Dv (Gbox Dv) 1
  hBIASF : ly.BIASF = maskOf ly.s Dv (Gbox Dv) (2 ^ (ly.s - 1))
  hKEEPF : ly.KEEPF = maskOf ly.s Dv K (2 ^ (ly.s - ly.SC) - 1)
  hBIASK : ly.BIASK = maskOf ly.s Dv K (2 ^ (ly.s - 1 - ly.SC))
  hKEEPALL : ly.KEEPALL = maskOf ly.s Dv K ly.MS
  hHIGH : ly.HIGH = maskOf ly.s Dv (Gbox Dv \ K) ly.MS
  hKR : ∀ g ∈ K, idx Dv g < ly.NKpos
  hNKpos : ly.NKpos ≤ ∏ i, Dv i
  hONESK : ly.ONESK = maskOf ly.s Dv (dataRange Dv ly.NKpos) 1
  hBIASKF : ly.BIASKF = maskOf ly.s Dv (dataRange Dv ly.NKpos) (2 ^ (ly.s - 1))
  hTOPK : ly.TOPK = ly.s * ly.NKpos
  hBAD : ly.BAD = maskOf ly.s Dv (dataRange Dv ly.NKpos) ly.MS - maskOf ly.s Dv K (2 ^ (ly.s - 10) - 1)

theorem MaskFacts.K_sub_R {ly : Lay} {n : ℕ} {Dv : Fin n → ℕ} {K : Finset (Fin n → ℕ)} (hm : MaskFacts ly n Dv K) :
    K ⊆ dataRange Dv ly.NKpos := by
  intro g hg
  rw [mem_dataRange]
  exact ⟨K_sub_Gbox Dv hm.hK hg, hm.hKR g hg⟩

/-! ## D1: product of packed values -/

/-- D1 `kron_mul`: the product of two packed values over `K` is the packed convolution over the grid. -/
theorem kron_mul (s : ℕ) {n : ℕ} (Dv : Fin n → ℕ) (K : Finset (Fin n → ℕ)) (hK : ∀ a ∈ K, ∀ i, 2 * a i < Dv i)
    (p q : (Fin n → ℕ) → ℤ) :
    kron s Dv K p * kron s Dv K q =
      kron s Dv (Gbox Dv) (fun g => ∑ a ∈ K, ∑ b ∈ K, if a + b = g then p a * q b else 0) := by
  unfold kron
  rw [Finset.sum_mul_sum]
  symm
  calc ∑ g ∈ Gbox Dv, (∑ a ∈ K, ∑ b ∈ K, if a + b = g then p a * q b else 0) * 2 ^ (s * idx Dv g)
      = ∑ g ∈ Gbox Dv, ∑ a ∈ K, ∑ b ∈ K, if a + b = g then p a * q b * 2 ^ (s * idx Dv g) else 0 := by
        apply Finset.sum_congr rfl; intro g _
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro b _
        split_ifs <;> simp
    _ = ∑ a ∈ K, ∑ b ∈ K, ∑ g ∈ Gbox Dv, if a + b = g then p a * q b * 2 ^ (s * idx Dv g) else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_comm]
    _ = ∑ a ∈ K, ∑ b ∈ K, p a * 2 ^ (s * idx Dv a) * (q b * 2 ^ (s * idx Dv b)) := by
        apply Finset.sum_congr rfl; intro a ha
        apply Finset.sum_congr rfl; intro b hb
        rw [Finset.sum_ite_eq]
        simp only [add_mem_Gbox Dv hK ha hb, ↓reduceIte]
        rw [idx_add, mul_add, pow_add]
        ring

/-! ## D2 to D5: `part`, `l1N`, `mkOk1` -/

/-- D2 to D5 for one exact product: floored kept digits, l1 of the kept digits, l1 of the dropped digits. -/
theorem part_spec (ly : Lay) {n : ℕ} (Dv : Fin n → ℕ) (K : Finset (Fin n → ℕ)) (hm : MaskFacts ly n Dv K)
    (c : (Fin n → ℕ) → ℤ) (hc : ∀ g ∈ Gbox Dv, -(2 : ℤ) ^ (ly.s - 1) ≤ c g ∧ c g < 2 ^ (ly.s - 1))
    (hsum : ∑ g ∈ Gbox Dv, (c g).natAbs < 2 ^ ly.s - 1) :
    (part ly (kron ly.s Dv (Gbox Dv) c)).P = kron ly.s Dv K (fun g => c g / 2 ^ ly.SC) ∧
    (part ly (kron ly.s Dv (Gbox Dv) c)).ks = ∑ g ∈ K, (c g).natAbs ∧
    (part ly (kron ly.s Dv (Gbox Dv) c)).drop = ∑ g ∈ Gbox Dv \ K, (c g).natAbs := by
  have hSC := hm.hSC
  have hs : 1 ≤ ly.s := by omega
  have hs0 : 0 < ly.s := by omega
  have hKG : K ⊆ Gbox Dv := K_sub_Gbox Dv hm.hK
  have hGG : Gbox Dv ⊆ Gbox Dv := Finset.Subset.refl _
  have habs : ∀ g ∈ Gbox Dv, (c g).natAbs < 2 ^ ly.s := fun g hg => natAbs_lt_of_bal ly.s hs (c g) (hc g hg)
  have hA : PT.absDig (kron ly.s Dv (Gbox Dv) c + (ly.BIASF : ℤ)).toNat (ly.s - 1) ly.ONESF ly.BIASF =
      ∑ g ∈ Gbox Dv, (c g).natAbs * 2 ^ (ly.s * idx Dv g) := by
    rw [hm.hONESF, hm.hBIASF]
    exact absDig_kron ly.s hs Dv hGG c hc
  refine ⟨?_, ?_, ?_⟩
  · rw [part_P_eq, hm.hBIASF, kron_add_mask ly.s Dv (Gbox Dv) c (fun g hg => (hc g hg).1), Int.toNat_natCast,
      hm.hKEEPF, shr_land_mask ly.s ly.SC (by omega) Dv hGG hKG _ (fun g hg => bd_lt ly.s hs (c g) (hc g hg)),
      hm.hBIASK, cast_sum_sub_mask]
    apply kron_congr
    intro g hg
    exact floor_digit ly.s ly.SC (by omega) (c g) (hc g (hKG hg)).1
  · rw [part_ks_eq, hA, hm.hKEEPALL, hm.hMS, land_mask ly.s hs0 Dv hGG hKG _ habs]
    exact sum_mod_ones ly.s K _ (idx Dv) (lt_of_le_of_lt (Finset.sum_le_sum_of_subset hKG) hsum)
  · rw [part_drop_eq, hA, hm.hHIGH, hm.hMS, land_mask ly.s hs0 Dv hGG Finset.sdiff_subset _ habs]
    exact sum_mod_ones ly.s _ _ (idx Dv) (lt_of_le_of_lt (Finset.sum_le_sum_of_subset Finset.sdiff_subset) hsum)

/-- D3/D5 on the data range (the `norm` read). -/
theorem l1N_spec (ly : Lay) {n : ℕ} (Dv : Fin n → ℕ) (K : Finset (Fin n → ℕ)) (hm : MaskFacts ly n Dv K)
    (c : (Fin n → ℕ) → ℤ)
    (hc : ∀ g ∈ dataRange Dv ly.NKpos, -(2 : ℤ) ^ (ly.s - 1) ≤ c g ∧ c g < 2 ^ (ly.s - 1))
    (hsum : ∑ g ∈ dataRange Dv ly.NKpos, (c g).natAbs < 2 ^ ly.s - 1) :
    l1N ly (kron ly.s Dv (dataRange Dv ly.NKpos) c) = ∑ g ∈ dataRange Dv ly.NKpos, (c g).natAbs := by
  have hSC := hm.hSC
  have hs : 1 ≤ ly.s := by omega
  rw [l1N_eq, hm.hBIASKF, hm.hONESK, absDig_kron ly.s hs Dv (dataRange_sub Dv _) c hc, hm.hMS]
  exact sum_mod_ones ly.s _ _ (idx Dv) hsum

/-- `l1N_spec` for a packed value over the kept set. -/
theorem l1N_spec_K (ly : Lay) {n : ℕ} (Dv : Fin n → ℕ) (K : Finset (Fin n → ℕ)) (hm : MaskFacts ly n Dv K)
    (c : (Fin n → ℕ) → ℤ) (hc : ∀ g ∈ K, -(2 : ℤ) ^ (ly.s - 1) ≤ c g ∧ c g < 2 ^ (ly.s - 1))
    (hsum : ∑ g ∈ K, (c g).natAbs < 2 ^ ly.s - 1) :
    l1N ly (kron ly.s Dv K c) = ∑ g ∈ K, (c g).natAbs := by
  have hKR := hm.K_sub_R
  have e1 : kron ly.s Dv K c = kron ly.s Dv (dataRange Dv ly.NKpos) (fun g => if g ∈ K then c g else 0) := by
    unfold kron
    rw [← Finset.sum_subset hKR (fun g _ hg => by simp [hg])]
    exact Finset.sum_congr rfl (fun g hg => by simp [hg])
  have e2 : ∑ g ∈ K, (c g).natAbs = ∑ g ∈ dataRange Dv ly.NKpos, (if g ∈ K then c g else 0).natAbs := by
    rw [← Finset.sum_subset hKR (fun g _ hg => by simp [hg])]
    exact Finset.sum_congr rfl (fun g hg => by simp [hg])
  rw [e1, e2]
  apply l1N_spec ly Dv K hm
  · intro g _
    by_cases hg : g ∈ K
    · simp only [hg, ↓reduceIte]; exact hc g hg
    · simp only [hg, ↓reduceIte]
      exact ⟨neg_nonpos.mpr (by positivity), by positivity⟩
  · rw [← e2]; exact hsum

/-- Data models (the `mk` read). `hK10` bounds the l1 sum of digits below `2^(s-10)`. -/
theorem mkOk1_spec (ly : Lay) {n : ℕ} (Dv : Fin n → ℕ) (K : Finset (Fin n → ℕ)) (hm : MaskFacts ly n Dv K)
    (hK10 : K.card ≤ 2 ^ 10) (P : ℤ) (h : mkOk1 ly P = true) :
    ∃ c : (Fin n → ℕ) → ℤ, P = kron ly.s Dv K c ∧ (∀ g ∈ K, (c g).natAbs < 2 ^ (ly.s - 10)) ∧
      l1N ly P = ∑ g ∈ K, (c g).natAbs := by
  obtain ⟨h1, h2, h3⟩ := mkOk1_facts ly P h
  have hSC := hm.hSC
  have hs : 1 ≤ ly.s := by omega
  have hs0 : 0 < ly.s := by omega
  have hRG : dataRange Dv ly.NKpos ⊆ Gbox Dv := dataRange_sub Dv _
  have hKR : K ⊆ dataRange Dv ly.NKpos := hm.K_sub_R
  generalize hqdef : (P + (ly.BIASKF : ℤ)).toNat = q at h2 h3
  have hq : (q : ℤ) = P + ly.BIASKF := by rw [← hqdef]; exact Int.toNat_of_nonneg h1
  have hqlt : q < 2 ^ (ly.s * ly.NKpos) := by
    rw [hm.hTOPK, Nat.shiftRight_eq_div_pow] at h2
    by_contra hc
    have h4 := Nat.div_pos (Nat.le_of_not_lt hc) (Nat.two_pow_pos (ly.s * ly.NKpos))
    rw [h2] at h4
    exact Nat.lt_irrefl 0 h4
  obtain ⟨dq, hdq⟩ : ∃ dq : ℕ → ℕ, ∀ j, dq j = (q >>> (ly.s * j)) % 2 ^ ly.s := ⟨_, fun j => rfl⟩
  have hdq_lt : ∀ j, dq j < 2 ^ ly.s := fun j => by rw [hdq j]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hpk : pkN ly.s ly.NKpos dq = q := by
    rw [pkN_congr ly.s ly.NKpos dq _ (fun j _ => hdq j)]
    exact pkN_digits ly.s ly.NKpos q hqlt
  have hqsum : q = ∑ g ∈ dataRange Dv ly.NKpos, dq (idx Dv g) * 2 ^ (ly.s * idx Dv g) := by
    rw [← hpk]
    unfold pkN
    symm
    apply Finset.sum_nbij (idx Dv)
    · intro g hg
      exact Finset.mem_range.mpr ((mem_dataRange Dv _ g).mp hg).2
    · intro a ha b hb hab
      exact idx_inj_box Dv (hRG ha) (hRG hb) hab
    · intro j hj
      obtain ⟨g, hg, hgj⟩ := idx_surj Dv j (lt_of_lt_of_le (Finset.mem_range.mp hj) hm.hNKpos)
      refine ⟨g, (mem_dataRange Dv _ g).mpr ⟨hg, ?_⟩, hgj⟩
      rw [hgj]; exact Finset.mem_range.mp hj
    · intro g _
      rfl
  obtain ⟨e, he⟩ : ∃ e : (Fin n → ℕ) → ℤ, ∀ g, e g = (dq (idx Dv g) : ℤ) - 2 ^ (ly.s - 1) :=
    ⟨_, fun g => rfl⟩
  have h2s : (2 : ℤ) ^ ly.s = 2 * 2 ^ (ly.s - 1) := by rw [← pow_succ']; congr 1; omega
  have hebal : ∀ g, -(2 : ℤ) ^ (ly.s - 1) ≤ e g ∧ e g < 2 ^ (ly.s - 1) := by
    intro g
    have h0 : (0 : ℤ) ≤ (dq (idx Dv g) : ℤ) := by positivity
    have hlt : (dq (idx Dv g) : ℤ) < 2 ^ ly.s := by exact_mod_cast hdq_lt (idx Dv g)
    rw [he g]
    constructor <;> linarith
  have hPe : P = kron ly.s Dv (dataRange Dv ly.NKpos) e := by
    have e1 : kron ly.s Dv (dataRange Dv ly.NKpos) e =
        (q : ℤ) - (maskOf ly.s Dv (dataRange Dv ly.NKpos) (2 ^ (ly.s - 1)) : ℤ) := by
      rw [hqsum]
      unfold kron maskOf
      push_cast
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro g _
      rw [he g]
      ring
    rw [e1, hq, hm.hBIASKF]
    ring
  have hA : PT.absDig q (ly.s - 1) ly.ONESK ly.BIASKF =
      ∑ g ∈ dataRange Dv ly.NKpos, (e g).natAbs * 2 ^ (ly.s * idx Dv g) := by
    have hq' : q = (kron ly.s Dv (dataRange Dv ly.NKpos) e +
        (maskOf ly.s Dv (dataRange Dv ly.NKpos) (2 ^ (ly.s - 1)) : ℤ)).toNat := by
      rw [← hPe, ← hm.hBIASKF, ← hq, Int.toNat_natCast]
    rw [hq', hm.hONESK, hm.hBIASKF]
    exact absDig_kron ly.s hs Dv hRG e (fun g _ => hebal g)
  rw [hA, hm.hBAD, hm.hMS] at h3
  have hv : 2 ^ (ly.s - 10) - 1 ≤ 2 ^ ly.s - 1 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show ly.s - 10 ≤ ly.s by omega)
    omega
  have hbad := land_bad ly.s hs0 Dv hRG hKR (fun g => (e g).natAbs)
    (fun g _ => natAbs_lt_of_bal ly.s hs (e g) (hebal g)) (2 ^ (ly.s - 10) - 1) hv h3
  have hzero : ∀ g ∈ dataRange Dv ly.NKpos, g ∉ K → e g = 0 := by
    intro g hg hgK
    have h4 := hbad g hg
    simp only [hgK, ↓reduceIte, Nat.sub_zero, Nat.and_two_pow_sub_one_eq_mod] at h4
    rw [Nat.mod_eq_of_lt (natAbs_lt_of_bal ly.s hs (e g) (hebal g))] at h4
    exact Int.natAbs_eq_zero.mp h4
  have hsmall : ∀ g ∈ K, (e g).natAbs < 2 ^ (ly.s - 10) := by
    intro g hgK
    have h4 := hbad g (hKR hgK)
    simp only [hgK, ↓reduceIte] at h4
    have e2 : 2 ^ ly.s - 1 - (2 ^ (ly.s - 10) - 1) = 2 ^ ly.s - 2 ^ (ly.s - 10) := by
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show ly.s - 10 ≤ ly.s by omega)
      have := Nat.two_pow_pos (ly.s - 10)
      omega
    rw [e2] at h4
    exact lt_of_and_top ly.s (ly.s - 10) _ (by omega) (natAbs_lt_of_bal ly.s hs (e g) (hebal g)) h4
  refine ⟨e, ?_, hsmall, ?_⟩
  · rw [hPe]
    unfold kron
    symm
    apply Finset.sum_subset hKR
    intro g hg hgK
    rw [hzero g hg hgK, zero_mul]
  · have hsumR : ∑ g ∈ dataRange Dv ly.NKpos, (e g).natAbs = ∑ g ∈ K, (e g).natAbs := by
      symm
      apply Finset.sum_subset hKR
      intro g hg hgK
      rw [hzero g hg hgK, Int.natAbs_zero]
    have hbound : ∑ g ∈ K, (e g).natAbs < 2 ^ ly.s - 1 := by
      calc ∑ g ∈ K, (e g).natAbs ≤ ∑ _g ∈ K, (2 ^ (ly.s - 10) - 1) :=
            Finset.sum_le_sum (fun g hg => by have := hsmall g hg; omega)
        _ = K.card * (2 ^ (ly.s - 10) - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 2 ^ 10 * (2 ^ (ly.s - 10) - 1) := Nat.mul_le_mul_right _ hK10
        _ < 2 ^ ly.s - 1 := by
            have e3 : 2 ^ 10 * 2 ^ (ly.s - 10) = 2 ^ ly.s := by rw [← pow_add]; congr 1; omega
            have := Nat.two_pow_pos (ly.s - 10)
            rw [Nat.mul_sub_one]
            omega
    rw [l1N_eq, hqdef, hA, hm.hMS, sum_mod_ones ly.s _ _ (idx Dv) (by rw [hsumR]; exact hbound), hsumR]

/-- The constant coefficient from the bottom slot. -/
theorem digit0_spec (s : ℕ) (hs : 1 ≤ s) {n : ℕ} (Dv : Fin n → ℕ) (R : Finset (Fin n → ℕ)) (hR : R ⊆ Gbox Dv)
    (h0 : (0 : Fin n → ℕ) ∈ R) (c : (Fin n → ℕ) → ℤ) (hc : -(2 : ℤ) ^ (s - 1) ≤ c 0 ∧ c 0 < 2 ^ (s - 1)) :
    (kron s Dv R c + 2 ^ (s - 1)) % 2 ^ s - 2 ^ (s - 1) = c 0 := by
  have h0G : (0 : Fin n → ℕ) ∈ Gbox Dv := hR h0
  have hdvd : (2 : ℤ) ^ s ∣ kron s Dv R c - c 0 := by
    unfold kron
    rw [← Finset.add_sum_erase R _ h0, idx_zero, Nat.mul_zero, pow_zero, mul_one, add_sub_cancel_left]
    apply Finset.dvd_sum
    intro g hg
    have hg0 : g ≠ 0 := Finset.ne_of_mem_erase hg
    have hgR : g ∈ R := Finset.mem_of_mem_erase hg
    have hi : idx Dv g ≠ 0 := fun h => hg0 (idx_inj_box Dv (hR hgR) h0G (h.trans (idx_zero Dv).symm))
    exact Dvd.dvd.mul_left (pow_dvd_pow 2 (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hi))) (c g)
  obtain ⟨Y, hY⟩ := hdvd
  have hk : kron s Dv R c = c 0 + 2 ^ s * Y := by linarith
  have h2 : (2 : ℤ) ^ s = 2 * 2 ^ (s - 1) := by rw [← pow_succ']; congr 1; omega
  rw [hk, show c 0 + 2 ^ s * Y + 2 ^ (s - 1) = (c 0 + 2 ^ (s - 1)) + 2 ^ s * Y by ring,
    Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by linarith [hc.1]) (by rw [h2]; linarith [hc.2])]
  ring

end PTM

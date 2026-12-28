import K40J.FrameV2

set_option autoImplicit false

/-!
# `K40J.OuterV1` (hDiagLead1, 2026-12-23): the outer loop over the halves of a part of a cell

General, without a chart: a run treats a part `(n, i, j, k)` (box of the parameters `ξ, η, s`) with a start list and gives an output list (the discs that stay alive); the output list is treated over the halves
of the part, and so on, until every list is empty.
* `InCell n i j k ξ η s`: the point lies in the part (`η <= ξ`); `InCell.half`: it lies in one of the halves (never in the half above the diagonal);
* `Run L`: the functions of one run: `run` (output list, or `none` if the box can not be evaluated), `emp` (the list is empty); `RunOk R F`: what they satisfy, `F ξ η s l` = "at this point of the parameters no
  datum has its unknown in the list `l`";
* **`solve`**, **`solve_sound`**: the kernel does the whole loop by itself, at most `m` times deep, halves above `sqrt 2 - 1` are left out;
* the same as single steps, for many small theorems: `PF R F n i j k l` ("`F` on the whole part") with `PF.nil`, `PF.step`, `PF.halve8`, `PF.halve6`, `PF.high`, `PF.of_solve`;
* **`cellN_of_runs`**: a finite family of runs whose statements together exclude every datum gives `CellN`.
-/

namespace K40J

open K40W

/-- the point `ξ, η, s` lies in the closed part `(i, j, k)` of level `n`, not above the diagonal -/
structure InCell (n i j k : ℕ) (ξ η s : ℝ) : Prop where
  a0 : (i : ℝ) / 2 ^ n ≤ ξ
  a1 : ξ ≤ (i + 1 : ℝ) / 2 ^ n
  b0 : (j : ℝ) / 2 ^ n ≤ η
  b1 : η ≤ (j + 1 : ℝ) / 2 ^ n
  c0 : (k : ℝ) / 2 ^ n ≤ s
  c1 : s ≤ (k + 1 : ℝ) / 2 ^ n
  le : η ≤ ξ

/-- **a point of a part lies in one of its halves** -/
theorem InCell.half {n i j k : ℕ} {ξ η s : ℝ} (h : InCell n i j k ξ η s) :
    ∃ a b c : ℕ, a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ (i = j → b ≤ a) ∧ InCell (n + 1) (2 * i + a) (2 * j + b) (2 * k + c) ξ η s := by
  obtain ⟨a, ha, a2, a3, a4⟩ := half1 h.a0 h.a1
  obtain ⟨b, hb, b2, b3, b4⟩ := half1 h.b0 h.b1
  obtain ⟨c, hc, c2, c3, -⟩ := half1 h.c0 h.c1
  refine ⟨a, b, c, ha, hb, hc, fun e => ?_, ⟨a2, a3, b2, b3, c2, c3, h.le⟩⟩
  subst e
  rcases Nat.lt_or_ge a b with hab | hab
  · have ea : a = 0 := by omega
    have eb : b = 0 := b4.mpr (h.le.trans (a4.mp ea))
    omega
  · exact hab

/-- **the functions of one run** -/
structure Run (L : Type) where
  /-- level and numbers of the part, start list -> output list; `none`: the box can not be evaluated -/
  run : ℕ → ℕ → ℕ → ℕ → L → Option L
  /-- the list is empty -/
  emp : L → Bool

/-- **what they satisfy**; `F ξ η s l`: at this point of the parameters no datum has its unknown in `l` -/
structure RunOk {L : Type} (R : Run L) (F : ℝ → ℝ → ℝ → L → Prop) : Prop where
  step : ∀ n i j k l l', R.run n i j k l = some l' → ∀ ξ η s, InCell n i j k ξ η s → F ξ η s l' → F ξ η s l
  nil : ∀ l, R.emp l = true → ∀ ξ η s, F ξ η s l
  high : ∀ l ξ η s, 0 ≤ s → 2 ≤ (1 + s) ^ 2 → F ξ η s l

/-- the statement of a run on the whole part -/
def PF {L : Type} (F : ℝ → ℝ → ℝ → L → Prop) (n i j k : ℕ) (l : L) : Prop := ∀ ξ η s, InCell n i j k ξ η s → F ξ η s l

section Steps

variable {L : Type} {R : Run L} {F : ℝ → ℝ → ℝ → L → Prop} {n i j k : ℕ} {l l' : L}

theorem PF.nil (H : RunOk R F) (h : R.emp l = true) : PF F n i j k l := fun ξ η s _ => H.nil l h ξ η s

/-- **one run**: the statement for the output list gives the statement for the start list -/
theorem PF.step (H : RunOk R F) (h : R.run n i j k l = some l') (h' : PF F n i j k l') : PF F n i j k l := fun ξ η s hp => H.step n i j k l l' h ξ η s hp (h' ξ η s hp)

/-- parts above `sqrt 2 - 1` need nothing -/
theorem PF.high (H : RunOk R F) (h : highB n k = true) : PF F n i j k l := fun ξ η s hp => by
  have h1 : 2 * (2 ^ n) ^ 2 ≤ (2 ^ n + k) ^ 2 := Nat.le_of_ble_eq_true h
  have p : (0 : ℝ) < 2 ^ n := by positivity
  have h' : (2 : ℝ) * (2 ^ n) ^ 2 ≤ (2 ^ n + (k : ℝ)) ^ 2 := by exact_mod_cast h1
  have c : (k : ℝ) ≤ s * 2 ^ n := (div_le_iff₀ p).mp hp.c0
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have s0 : 0 ≤ s := le_trans (by positivity) hp.c0
  have e : (2 ^ n + (k : ℝ)) ^ 2 ≤ ((1 + s) * 2 ^ n) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have e2 : ((1 + s) * 2 ^ n) ^ 2 = (1 + s) ^ 2 * (2 ^ n) ^ 2 := by ring
  have q : (0 : ℝ) < (2 ^ n) ^ 2 := by positivity
  refine H.high l ξ η s s0 (le_of_mul_le_mul_right ?_ q)
  linarith

/-- the same list over all halves -/
theorem PF.halve (h : ∀ a b c : ℕ, a ≤ 1 → b ≤ 1 → c ≤ 1 → (i = j → b ≤ a) → PF F (n + 1) (2 * i + a) (2 * j + b) (2 * k + c) l) : PF F n i j k l := fun ξ η s hp => by
  obtain ⟨a, b, c, ha, hb, hc, hd, h'⟩ := hp.half
  exact h a b c ha hb hc hd ξ η s h'

theorem PF.halve8 (h000 : PF F (n + 1) (2 * i) (2 * j) (2 * k) l) (h001 : PF F (n + 1) (2 * i) (2 * j) (2 * k + 1) l) (h010 : PF F (n + 1) (2 * i) (2 * j + 1) (2 * k) l)
    (h011 : PF F (n + 1) (2 * i) (2 * j + 1) (2 * k + 1) l) (h100 : PF F (n + 1) (2 * i + 1) (2 * j) (2 * k) l) (h101 : PF F (n + 1) (2 * i + 1) (2 * j) (2 * k + 1) l)
    (h110 : PF F (n + 1) (2 * i + 1) (2 * j + 1) (2 * k) l) (h111 : PF F (n + 1) (2 * i + 1) (2 * j + 1) (2 * k + 1) l) : PF F n i j k l := by
  refine PF.halve fun a b c ha hb hc _ => ?_
  interval_cases a <;> interval_cases b <;> interval_cases c <;> assumption

theorem PF.halve6 (h000 : PF F (n + 1) (2 * i) (2 * i) (2 * k) l) (h001 : PF F (n + 1) (2 * i) (2 * i) (2 * k + 1) l) (h100 : PF F (n + 1) (2 * i + 1) (2 * i) (2 * k) l)
    (h101 : PF F (n + 1) (2 * i + 1) (2 * i) (2 * k + 1) l) (h110 : PF F (n + 1) (2 * i + 1) (2 * i + 1) (2 * k) l) (h111 : PF F (n + 1) (2 * i + 1) (2 * i + 1) (2 * k + 1) l) :
    PF F n i i k l := by
  refine PF.halve fun a b c ha hb hc hd => ?_
  have hd' := hd rfl
  interval_cases a <;> interval_cases b <;> interval_cases c <;> assumption

/-- a list may be cut into two lists -/
theorem PF.imp {F' : ℝ → ℝ → ℝ → L → Prop} (h : PF F n i j k l) (hi : ∀ ξ η s, F ξ η s l → F' ξ η s l') : PF F' n i j k l' := fun ξ η s hp => hi ξ η s (h ξ η s hp)

end Steps

/-! ## the whole loop in the kernel -/

/-- all halves of a part (the half above the diagonal is left out on the diagonal) -/
def allH (f : ℕ → ℕ → ℕ → Bool) (i j k : ℕ) : Bool :=
  f (2 * i) (2 * j) (2 * k) && (f (2 * i) (2 * j) (2 * k + 1) && (f (2 * i + 1) (2 * j) (2 * k) && (f (2 * i + 1) (2 * j) (2 * k + 1) &&
    (f (2 * i + 1) (2 * j + 1) (2 * k) && (f (2 * i + 1) (2 * j + 1) (2 * k + 1) && (Nat.beq i j || (f (2 * i) (2 * j + 1) (2 * k) && f (2 * i) (2 * j + 1) (2 * k + 1))))))))

theorem allH_spec {f : ℕ → ℕ → ℕ → Bool} {i j k : ℕ} (h : allH f i j k = true) (a b c : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hd : i = j → b ≤ a) :
    f (2 * i + a) (2 * j + b) (2 * k + c) = true := by
  simp only [allH, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  interval_cases a <;> interval_cases b <;> interval_cases c
  · exact h1
  · exact h2
  · rcases h7 with h7 | h7
    · exact absurd (hd (Nat.eq_of_beq_eq_true h7)) (by omega)
    · exact h7.1
  · rcases h7 with h7 | h7
    · exact absurd (hd (Nat.eq_of_beq_eq_true h7)) (by omega)
    · exact h7.2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

/-- **the outer loop**: run the part; if the output list is not empty (or the box can not be evaluated), go on with that list on all halves, at most `m` times deep -/
def solve {L : Type} (R : Run L) : ℕ → ℕ → ℕ → ℕ → ℕ → L → Bool
  | 0, n, i, j, k, l => highB n k || match R.run n i j k l with
    | none => false
    | some l' => R.emp l'
  | m + 1, n, i, j, k, l => highB n k || match R.run n i j k l with
    | none => allH (fun i' j' k' => solve R m (n + 1) i' j' k' l) i j k
    | some l' => R.emp l' || allH (fun i' j' k' => solve R m (n + 1) i' j' k' l') i j k

/-- **soundness of the outer loop** -/
theorem solve_sound {L : Type} {R : Run L} {F : ℝ → ℝ → ℝ → L → Prop} (H : RunOk R F) : ∀ m n i j k l, solve R m n i j k l = true → PF F n i j k l := by
  intro m
  induction m with
  | zero =>
    intro n i j k l h
    rw [solve, Bool.or_eq_true] at h
    rcases h with h | h
    · exact PF.high H h
    · cases hr : R.run n i j k l with
      | none => rw [hr] at h; exact absurd h (by simp)
      | some l' => rw [hr] at h; exact PF.step H hr (PF.nil H h)
  | succ m ih =>
    intro n i j k l h
    rw [solve, Bool.or_eq_true] at h
    rcases h with h | h
    · exact PF.high H h
    · cases hr : R.run n i j k l with
      | none =>
        rw [hr] at h
        exact PF.halve fun a b c ha hb hc hd => ih _ _ _ _ _ (allH_spec h a b c ha hb hc hd)
      | some l' =>
        rw [hr] at h
        rcases Bool.or_eq_true_iff.mp h with h | h
        · exact PF.step H hr (PF.nil H h)
        · exact PF.step H hr (PF.halve fun a b c ha hb hc hd => ih _ _ _ _ _ (allH_spec h a b c ha hb hc hd))

theorem PF.of_solve {L : Type} {R : Run L} {F : ℝ → ℝ → ℝ → L → Prop} (H : RunOk R F) {m n i j k : ℕ} {l : L} (h : solve R m n i j k l = true) : PF F n i j k l := solve_sound H m n i j k l h

/-! ## all runs of a part -/

/-- **a part of a cell from its runs**: `ι` = the runs (solution, chart, cube root), each with its own kind of list and statement; together the statements exclude every datum at a point -/
theorem cellN_of_runs {ι : Type} {L : ι → Type} {F : ∀ r, ℝ → ℝ → ℝ → L r → Prop} {l0 : ∀ r, L r} {b2 b3 : Bool} {n i j k : ℕ}
    (hall : ∀ ξ η s, InCell n i j k ξ η s → (∀ r, F r ξ η s (l0 r)) → NoW b2 b3 (ξ ^ 2) (η ^ 2) s) (h : ∀ r, PF (F r) n i j k (l0 r)) : CellN n b2 b3 i j k :=
  fun ξ η s a0 a1 b0 b1 c0 c1 hle => hall ξ η s ⟨a0, a1, b0, b1, c0, c1, hle⟩ fun r => h r ξ η s ⟨a0, a1, b0, b1, c0, c1, hle⟩

/-- the points of a part as `InCell` -/
theorem CellN.of_in {n : ℕ} {b2 b3 : Bool} {i j k : ℕ} (h : ∀ ξ η s, InCell n i j k ξ η s → NoW b2 b3 (ξ ^ 2) (η ^ 2) s) : CellN n b2 b3 i j k :=
  fun ξ η s a0 a1 b0 b1 c0 c1 hle => h ξ η s ⟨a0, a1, b0, b1, c0, c1, hle⟩

end K40J

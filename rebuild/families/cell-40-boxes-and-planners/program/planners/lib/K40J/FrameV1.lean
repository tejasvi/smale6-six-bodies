import K40W.JoinWV1
import K40F.JoinV1

set_option autoImplicit false

/-!
# `K40J.FrameV1` (hDiagLead1, 2026-12-23): the join of cell 40 (inputs `hK40BNC2`, `hGapEQ3NC2`) from the cells of a dyadic grid in `(ξ, η, s)`

Masses `1, x, y` with `x = ξ ^ 2`, `y = η ^ 2`, curve parameter `s`. No certificate in this file.
* `CellN n b2 b3 i j k`: no `WDat` of the sign pattern `(+, b2, b3)` over the closed cell `i / 2 ^ n <= ξ <= (i + 1) / 2 ^ n`, `j / 2 ^ n <= η <= (j + 1) / 2 ^ n`, `k / 2 ^ n <= s <= (k + 1) / 2 ^ n`,
  `η <= ξ`. **One module of the production proves one `CellN 5 b2 b3 i j k`**;
* `CellN.halve`: a cell from its halves at level `n + 1` (on the diagonal `i = j` the half `(0, 1)` is not needed); `CellN.high`: cells above `sqrt 2 - 1` need nothing;
  `CellN.of_xy`: a cell from a statement on the box of masses `x, y` with the exact ends `(i / 2 ^ n) ^ 2`, `((i + 1) / 2 ^ n) ^ 2`;
* `Col`, `RowFrom`, `PatFrom`: cells `k = 0 .. 13` -> column `(i, j)` -> row `i` -> pattern, plain terms without a list check;
* **`inputs_of_cells`**: both inputs from `EdgePiece ((J / 32) ^ 2)`, `StarPiece ((J / 32) ^ 2)` and all cells with `J <= j <= i <= 31`, `k <= 13` (`J = 1`: edge at `m3 / m1 = 1 / 1024`; `J = 8`: at `1 / 16`);
* `starPiece_down`: `StarPiece` at any edge from `StarPiece (1 / 16)` and `K40F.StarEdge (1 / 16)`; `Cells l`: a list of cells (of any level) as one named hypothesis;
* `autoC`, `autoC_sound`: any check of single cells, with cuts by the kernel where it fails.
-/

namespace K40J

open K40F K40COV K40A K40A3 K40W Smale6AllMasses.Open34Closures.C146Open

/-! ## 1. cells -/

/-- **no `WDat` over the cell `(i, j, k)` of width `1 / 2 ^ n` in `ξ, η, s`** (`x = ξ ^ 2`, `y = η ^ 2`), pattern `(+, b2, b3)` -/
def CellN (n : ℕ) (b2 b3 : Bool) (i j k : ℕ) : Prop :=
  ∀ ξ η s : ℝ, (i : ℝ) / 2 ^ n ≤ ξ → ξ ≤ (i + 1 : ℝ) / 2 ^ n → (j : ℝ) / 2 ^ n ≤ η → η ≤ (j + 1 : ℝ) / 2 ^ n → (k : ℝ) / 2 ^ n ≤ s → s ≤ (k + 1 : ℝ) / 2 ^ n → η ≤ ξ →
    NoW b2 b3 (ξ ^ 2) (η ^ 2) s

/-- a cell from a statement on the box of masses `x, y` -/
theorem CellN.of_xy {n : ℕ} {b2 b3 : Bool} {i j k : ℕ} (h : ∀ x y s : ℝ, ((i : ℝ) / 2 ^ n) ^ 2 ≤ x → x ≤ ((i + 1 : ℝ) / 2 ^ n) ^ 2 → ((j : ℝ) / 2 ^ n) ^ 2 ≤ y → y ≤ ((j + 1 : ℝ) / 2 ^ n) ^ 2 →
    (k : ℝ) / 2 ^ n ≤ s → s ≤ (k + 1 : ℝ) / 2 ^ n → y ≤ x → NoW b2 b3 x y s) : CellN n b2 b3 i j k := by
  intro ξ η s a0 a1 b0 b1 c0 c1 hle
  have hi : (0 : ℝ) ≤ (i : ℝ) / 2 ^ n := by positivity
  have hj : (0 : ℝ) ≤ (j : ℝ) / 2 ^ n := by positivity
  exact h _ _ s (pow_le_pow_left₀ hi a0 2) (pow_le_pow_left₀ (hi.trans a0) a1 2) (pow_le_pow_left₀ hj b0 2) (pow_le_pow_left₀ (hj.trans b0) b1 2) c0 c1
    (pow_le_pow_left₀ (hj.trans b0) hle 2)

/-- cells above `sqrt 2 - 1` need nothing -/
theorem CellN.high {n : ℕ} {b2 b3 : Bool} {i j k : ℕ} (h : 2 * (2 ^ n) ^ 2 ≤ (2 ^ n + k) ^ 2) : CellN n b2 b3 i j k := by
  intro ξ η s _ _ _ _ c0 _ _ w2 w3 r W
  have p : (0 : ℝ) < 2 ^ n := by positivity
  have h' : (2 : ℝ) * (2 ^ n) ^ 2 ≤ (2 ^ n + (k : ℝ)) ^ 2 := by exact_mod_cast h
  have c : (k : ℝ) ≤ s * 2 ^ n := (div_le_iff₀ p).mp c0
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have e : (2 ^ n + (k : ℝ)) ^ 2 ≤ ((1 + s) * 2 ^ n) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have e2 : ((1 + s) * 2 ^ n) ^ 2 = (1 + s) ^ 2 * (2 ^ n) ^ 2 := by ring
  have q : (0 : ℝ) < (2 ^ n) ^ 2 := by positivity
  have l := mul_lt_mul_of_pos_right W.low q
  linarith

/-- one variable: a point of a dyadic interval lies in one of its halves; the lower half is taken up to the middle -/
theorem half1 {n i : ℕ} {t : ℝ} (h0 : (i : ℝ) / 2 ^ n ≤ t) (h1 : t ≤ (i + 1 : ℝ) / 2 ^ n) : ∃ a : ℕ, a ≤ 1 ∧ ((2 * i + a : ℕ) : ℝ) / 2 ^ (n + 1) ≤ t ∧ t ≤ (((2 * i + a : ℕ) : ℝ) + 1) / 2 ^ (n + 1) ∧
    (a = 0 ↔ t ≤ (2 * i + 1 : ℝ) / 2 ^ (n + 1)) := by
  have p : (0 : ℝ) < 2 ^ n := by positivity
  have e : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
  have h0' := (div_le_iff₀ p).mp h0
  have h1' := (le_div_iff₀ p).mp h1
  rcases le_or_gt t ((2 * i + 1 : ℝ) / 2 ^ (n + 1)) with h | h
  · refine ⟨0, by omega, ?_, ?_, ⟨fun _ => h, fun _ => rfl⟩⟩
    · rw [e, div_le_iff₀ (by positivity)]; push_cast; linarith
    · push_cast; simpa using h
  · refine ⟨1, le_rfl, ?_, ?_, ⟨fun h0 => absurd h0 one_ne_zero, fun hh => absurd hh (not_le.mpr h)⟩⟩
    · push_cast; exact h.le
    · rw [e, le_div_iff₀ (by positivity)]; push_cast; linarith

/-- **a cell from its halves**; on the diagonal the half above the diagonal is not needed -/
theorem CellN.halve {n : ℕ} {b2 b3 : Bool} {i j k : ℕ} (h : ∀ a b c : ℕ, a ≤ 1 → b ≤ 1 → c ≤ 1 → (i = j → b ≤ a) → CellN (n + 1) b2 b3 (2 * i + a) (2 * j + b) (2 * k + c)) : CellN n b2 b3 i j k := by
  intro ξ η s a0 a1 b0 b1 c0 c1 hle
  obtain ⟨a, ha, a2, a3, a4⟩ := half1 a0 a1
  obtain ⟨b, hb, b2', b3', b4⟩ := half1 b0 b1
  obtain ⟨c, hc, c2, c3, -⟩ := half1 c0 c1
  refine h a b c ha hb hc ?_ ξ η s a2 a3 b2' b3' c2 c3 hle
  intro e
  subst e
  rcases Nat.lt_or_ge a b with hab | hab
  · have ea : a = 0 := by omega
    have eb : b = 0 := b4.mpr (hle.trans (a4.mp ea))
    omega
  · exact hab

/-! ## 2. the numbers of the cell of a point -/

/-- the number of a point of `[0, 1]` in the grid `1 / 32`: the largest `m <= 31` with `m / 32 <= t` -/
theorem idx {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : ∃ m : ℕ, m ≤ 31 ∧ (m : ℝ) / 2 ^ 5 ≤ t ∧ t ≤ (m + 1 : ℝ) / 2 ^ 5 ∧ ∀ l : ℕ, l ≤ 31 → (l : ℝ) / 2 ^ 5 ≤ t → l ≤ m := by
  have a0 : (0 : ℝ) ≤ t * 32 := by positivity
  have e5 : (2 : ℝ) ^ 5 = 32 := by norm_num
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = min 31 ⌊t * 32⌋₊ := ⟨_, rfl⟩
  have m1 : m ≤ 31 := hm ▸ min_le_left _ _
  have m2 : m ≤ ⌊t * 32⌋₊ := hm ▸ min_le_right _ _
  have m2' : (m : ℝ) ≤ t * 32 := (by exact_mod_cast m2 : (m : ℝ) ≤ (⌊t * 32⌋₊ : ℝ)).trans (Nat.floor_le a0)
  have m3 : t * 32 ≤ (m : ℝ) + 1 := by
    rcases le_total 31 ⌊t * 32⌋₊ with h | h
    · have : m = 31 := by rw [hm, min_eq_left h]
      subst this
      push_cast; linarith
    · have : m = ⌊t * 32⌋₊ := by rw [hm, min_eq_right h]
      rw [this]; exact (Nat.lt_floor_add_one (t * 32)).le
  refine ⟨m, m1, ?_, ?_, fun l hl hlt => ?_⟩
  · rw [e5, div_le_iff₀ (by norm_num)]; exact m2'
  · rw [e5, le_div_iff₀ (by norm_num)]; exact m3
  · rw [e5, div_le_iff₀ (by norm_num)] at hlt
    rw [hm]
    exact le_min hl (Nat.le_floor hlt)

/-- **no datum over a mass pair above the edge `(J / 32) ^ 2`**, from the cells -/
theorem free_of_cells {J : ℕ} (h : ∀ b2 b3 : Bool, (b2 && b3) = false → ∀ i j k : ℕ, J ≤ j → j ≤ i → i ≤ 31 → k ≤ 13 → CellN 5 b2 b3 i j k) {x y : ℝ} (hT : InTri (((J : ℝ) / 32) ^ 2) x y) :
    Free x y Set.univ := by
  obtain ⟨t1, t2, t3⟩ := hT
  have y0 : 0 < y := lt_of_le_of_lt (by positivity) t1
  have x0 : 0 < x := y0.trans_le t2
  refine free_of_noW fun b2 b3 s hb h0 h1 w2 w3 r W => ?_
  obtain ⟨i, hi, i0, i1, i2⟩ := idx (Real.sqrt_nonneg x) (Real.sqrt_le_one.mpr t3)
  obtain ⟨j, hj, j0, j1, j2⟩ := idx (Real.sqrt_nonneg y) (Real.sqrt_le_one.mpr (t2.trans t3))
  obtain ⟨k, hk, k0, k1, -⟩ := idx h0 h1.le
  have hyx : √y ≤ √x := Real.sqrt_le_sqrt t2
  have hJ : (J : ℝ) / 32 < √y := Real.lt_sqrt_of_sq_lt t1
  have hJ31 : J ≤ 31 := by
    have : (J : ℝ) / 32 < 1 := hJ.trans_le (Real.sqrt_le_one.mpr (t2.trans t3))
    have : (J : ℝ) < 32 := by rwa [div_lt_one (by norm_num)] at this
    have : J < 32 := by exact_mod_cast this
    omega
  have e5 : (2 : ℝ) ^ 5 = 32 := by norm_num
  have hJj : J ≤ j := j2 J hJ31 (by rw [e5]; exact hJ.le)
  have hji : j ≤ i := i2 j hj (j0.trans hyx)
  have hk13 : k ≤ 13 := by
    by_contra hh
    have h14 : (14 : ℝ) ≤ k := by exact_mod_cast (by omega : 14 ≤ k)
    have a : (14 : ℝ) / 32 ≤ s := by rw [e5] at k0; exact (div_le_div_of_nonneg_right h14 (by norm_num)).trans k0
    have b := W.low
    nlinarith
  have hc := h b2 b3 hb i j k hJj hji hi hk13 (√x) (√y) s i0 i1 j0 j1 k0 k1 hyx
  rw [Real.sq_sqrt x0.le, Real.sq_sqrt y0.le] at hc
  exact hc w2 w3 r W

/-! ## 3. the inputs -/

/-- **BOTH INPUTS FROM THE CELLS**: edge and equal star cubes at `(J / 32) ^ 2`, and every cell `J <= j <= i <= 31`, `k <= 13` for the three patterns -/
theorem inputs_of_cells {J : ℕ} (hE : EdgePiece (((J : ℝ) / 32) ^ 2)) (hS : StarPiece (((J : ℝ) / 32) ^ 2))
    (h : ∀ b2 b3 : Bool, (b2 && b3) = false → ∀ i j k : ℕ, J ≤ j → j ≤ i → i ≤ 31 → k ≤ 13 → CellN 5 b2 b3 i j k) : C146K40B_NC2 ∧ C146GapEQ3_NC2 :=
  inputs_of_no_lead (no_lead_of_free hE hS fun _ _ hT => free_of_cells h hT)

/-- equal star cubes above any edge, from the two statements at `1 / 16` -/
theorem starPiece_down {d0 : ℝ} (h1 : StarPiece (1 / 16)) (h2 : StarEdge (1 / 16)) : StarPiece d0 := by
  intro H h32 h21 _ hs
  rcases le_or_gt (H.m3 / H.m1) (1 / 16) with hd | hd
  · exact h2 H h32 h21 hd hs
  · exact h1 H h32 h21 hd hs

/-- the edge `1 / 1024` from the three statements of `K40F.JoinV1` -/
theorem edge1024 {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (h1 : StarEdge (1 / 1024)) (h2 : RingPart (1 / 1024) s) (h3 : SpotPart (1 / 1024) s) : EdgePiece ((((1 : ℕ) : ℝ) / 32) ^ 2) := by
  have e : (((1 : ℕ) : ℝ) / 32) ^ 2 = 1 / 1024 := by norm_num
  rw [e]; exact edgePiece_of_parts hs hs1 h1 h2 h3

/-! ## 4. columns, rows, patterns as plain terms -/

/-- the 14 cells over `(i, j)` -/
def Col (b2 b3 : Bool) (i j : ℕ) : Prop := ∀ k : ℕ, k ≤ 13 → CellN 5 b2 b3 i j k

theorem col14 {b2 b3 : Bool} {i j : ℕ} (h0 : CellN 5 b2 b3 i j 0) (h1 : CellN 5 b2 b3 i j 1) (h2 : CellN 5 b2 b3 i j 2) (h3 : CellN 5 b2 b3 i j 3) (h4 : CellN 5 b2 b3 i j 4)
    (h5 : CellN 5 b2 b3 i j 5) (h6 : CellN 5 b2 b3 i j 6) (h7 : CellN 5 b2 b3 i j 7) (h8 : CellN 5 b2 b3 i j 8) (h9 : CellN 5 b2 b3 i j 9) (h10 : CellN 5 b2 b3 i j 10)
    (h11 : CellN 5 b2 b3 i j 11) (h12 : CellN 5 b2 b3 i j 12) (h13 : CellN 5 b2 b3 i j 13) : Col b2 b3 i j := by
  intro k hk
  interval_cases k <;> assumption

/-- the columns `(i, j)` with `j0 <= j <= i` -/
def RowFrom (b2 b3 : Bool) (i j0 : ℕ) : Prop := ∀ j : ℕ, j0 ≤ j → j ≤ i → Col b2 b3 i j

theorem RowFrom.nil {b2 b3 : Bool} {i : ℕ} : RowFrom b2 b3 i (i + 1) := fun j h1 h2 => absurd (h1.trans h2) (by omega)

theorem RowFrom.cons {b2 b3 : Bool} {i j0 : ℕ} (h : Col b2 b3 i j0) (t : RowFrom b2 b3 i (j0 + 1)) : RowFrom b2 b3 i j0 := fun j h1 h2 => by
  rcases Nat.eq_or_lt_of_le h1 with e | e
  · subst e; exact h
  · exact t j e h2

/-- the rows `i0 <= i <= 31` with all columns from `J` on -/
def PatFrom (J : ℕ) (b2 b3 : Bool) (i0 : ℕ) : Prop := ∀ i : ℕ, i0 ≤ i → i ≤ 31 → RowFrom b2 b3 i J

theorem PatFrom.nil {J : ℕ} {b2 b3 : Bool} : PatFrom J b2 b3 32 := fun i h1 h2 => absurd (h1.trans h2) (by omega)

theorem PatFrom.cons {J : ℕ} {b2 b3 : Bool} {i0 : ℕ} (h : RowFrom b2 b3 i0 J) (t : PatFrom J b2 b3 (i0 + 1)) : PatFrom J b2 b3 i0 := fun i h1 h2 => by
  rcases Nat.eq_or_lt_of_le h1 with e | e
  · subst e; exact h
  · exact t i e h2

/-- **both inputs from the three patterns** -/
theorem inputs_of_pats {J : ℕ} (hE : EdgePiece (((J : ℝ) / 32) ^ 2)) (hS : StarPiece (((J : ℝ) / 32) ^ 2)) (hpm : PatFrom J true false J) (hmp : PatFrom J false true J)
    (hmm : PatFrom J false false J) : C146K40B_NC2 ∧ C146GapEQ3_NC2 := by
  refine inputs_of_cells hE hS fun b2 b3 hb i j k h1 h2 h3 h4 => ?_
  cases b2 <;> cases b3
  · exact hmm i (h1.trans h2) h3 j h1 h2 k h4
  · exact hmp i (h1.trans h2) h3 j h1 h2 k h4
  · exact hpm i (h1.trans h2) h3 j h1 h2 k h4
  · exact absurd hb (by decide)

/-- **a list of cells as one named hypothesis**: entries `(n, b2, b3, i, j, k)`, `n` = level (`5` = the cells of the grid, `n > 5` = parts of a cell, for example along a special curve) -/
def Cells (l : List (ℕ × Bool × Bool × ℕ × ℕ × ℕ)) : Prop := ∀ c ∈ l, CellN c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2

theorem Cells.get {l : List (ℕ × Bool × Bool × ℕ × ℕ × ℕ)} (h : Cells l) {n : ℕ} {b2 b3 : Bool} {i j k : ℕ} (hm : (n, b2, b3, i, j, k) ∈ l) : CellN n b2 b3 i j k := h _ hm

theorem Cells.mono {l l' : List (ℕ × Bool × Bool × ℕ × ℕ × ℕ)} (h : Cells l') (hs : ∀ c ∈ l, c ∈ l') : Cells l := fun c hc => h c (hs c hc)

/-! ## 5. halving by the kernel: any check of a cell, with cuts where it fails -/

/-- the cell lies above `sqrt 2 - 1` -/
def highB (n k : ℕ) : Bool := Nat.ble (2 * (2 ^ n) ^ 2) ((2 ^ n + k) ^ 2)

/-- `leaf n i j k` on the cell, else the same on its halves, at most `m` times deep -/
def autoC (leaf : ℕ → ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, n, i, j, k => highB n k || leaf n i j k
  | m + 1, n, i, j, k => highB n k || leaf n i j k ||
      (autoC leaf m (n + 1) (2 * i) (2 * j) (2 * k) && autoC leaf m (n + 1) (2 * i) (2 * j) (2 * k + 1) &&
        (autoC leaf m (n + 1) (2 * i + 1) (2 * j) (2 * k) && autoC leaf m (n + 1) (2 * i + 1) (2 * j) (2 * k + 1)) &&
        (autoC leaf m (n + 1) (2 * i + 1) (2 * j + 1) (2 * k) && autoC leaf m (n + 1) (2 * i + 1) (2 * j + 1) (2 * k + 1)) &&
        (Nat.beq i j || (autoC leaf m (n + 1) (2 * i) (2 * j + 1) (2 * k) && autoC leaf m (n + 1) (2 * i) (2 * j + 1) (2 * k + 1))))

/-- **a check that is sound on single cells is sound with the cuts** -/
theorem autoC_sound {b2 b3 : Bool} {leaf : ℕ → ℕ → ℕ → ℕ → Bool} (hl : ∀ n i j k, leaf n i j k = true → CellN n b2 b3 i j k) :
    ∀ m n i j k, autoC leaf m n i j k = true → CellN n b2 b3 i j k := by
  have hh : ∀ {n i j k : ℕ}, highB n k = true → CellN n b2 b3 i j k := fun h => CellN.high (Nat.le_of_ble_eq_true h)
  intro m
  induction m with
  | zero =>
    intro n i j k h
    simp only [autoC, Bool.or_eq_true] at h
    rcases h with h | h
    · exact hh h
    · exact hl _ _ _ _ h
  | succ m ih =>
    intro n i j k h
    simp only [autoC, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (h | h) | ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩, h7⟩
    · exact hh h
    · exact hl _ _ _ _ h
    · refine CellN.halve fun a b c ha hb hc hd => ?_
      interval_cases a <;> interval_cases b <;> interval_cases c
      · exact ih _ _ _ _ h1
      · exact ih _ _ _ _ h2
      · rcases h7 with h7 | h7
        · exact absurd (hd (Nat.eq_of_beq_eq_true h7)) (by omega)
        · exact ih _ _ _ _ h7.1
      · rcases h7 with h7 | h7
        · exact absurd (hd (Nat.eq_of_beq_eq_true h7)) (by omega)
        · exact ih _ _ _ _ h7.2
      · exact ih _ _ _ _ h3
      · exact ih _ _ _ _ h4
      · exact ih _ _ _ _ h5
      · exact ih _ _ _ _ h6

end K40J

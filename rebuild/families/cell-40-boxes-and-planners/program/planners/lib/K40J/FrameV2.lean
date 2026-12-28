import K40J.FrameV1

set_option autoImplicit false

/-!
# `K40J.FrameV2` (hDiagLead1, 2026-12-23): a cell from modules that prove its parts

`halve8`, `halve6`: a cell of level `n` from its eight halves (six on the diagonal `i = j`) as plain terms, for the generator of the join (`gen_join.py`): a cell may be proved whole, or by modules for its
halves, their halves, and so on; `high`-cells need no module. `autoT`: `autoC` with one more test on every cell (for example "the cell lies in the tube round a special curve", for which another proof exists).
-/

namespace K40J

/-- **a cell off the diagonal from its eight halves** -/
theorem CellN.halve8 {n : ℕ} {b2 b3 : Bool} {i j k : ℕ} (h000 : CellN (n + 1) b2 b3 (2 * i) (2 * j) (2 * k)) (h001 : CellN (n + 1) b2 b3 (2 * i) (2 * j) (2 * k + 1))
    (h010 : CellN (n + 1) b2 b3 (2 * i) (2 * j + 1) (2 * k)) (h011 : CellN (n + 1) b2 b3 (2 * i) (2 * j + 1) (2 * k + 1)) (h100 : CellN (n + 1) b2 b3 (2 * i + 1) (2 * j) (2 * k))
    (h101 : CellN (n + 1) b2 b3 (2 * i + 1) (2 * j) (2 * k + 1)) (h110 : CellN (n + 1) b2 b3 (2 * i + 1) (2 * j + 1) (2 * k)) (h111 : CellN (n + 1) b2 b3 (2 * i + 1) (2 * j + 1) (2 * k + 1)) :
    CellN n b2 b3 i j k := by
  refine CellN.halve fun a b c ha hb hc _ => ?_
  interval_cases a <;> interval_cases b <;> interval_cases c <;> assumption

/-- **a cell on the diagonal from six halves** -/
theorem CellN.halve6 {n : ℕ} {b2 b3 : Bool} {i k : ℕ} (h000 : CellN (n + 1) b2 b3 (2 * i) (2 * i) (2 * k)) (h001 : CellN (n + 1) b2 b3 (2 * i) (2 * i) (2 * k + 1))
    (h100 : CellN (n + 1) b2 b3 (2 * i + 1) (2 * i) (2 * k)) (h101 : CellN (n + 1) b2 b3 (2 * i + 1) (2 * i) (2 * k + 1)) (h110 : CellN (n + 1) b2 b3 (2 * i + 1) (2 * i + 1) (2 * k))
    (h111 : CellN (n + 1) b2 b3 (2 * i + 1) (2 * i + 1) (2 * k + 1)) : CellN n b2 b3 i i k := by
  refine CellN.halve fun a b c ha hb hc hd => ?_
  have hd' := hd rfl
  interval_cases a <;> interval_cases b <;> interval_cases c <;> assumption

/-- a second sound test of single cells beside `leaf`: the cell is given to the other proof where it holds -/
theorem autoC_sound2 {b2 b3 : Bool} {leaf tube : ℕ → ℕ → ℕ → ℕ → Bool} (hl : ∀ n i j k, leaf n i j k = true → CellN n b2 b3 i j k) (ht : ∀ n i j k, tube n i j k = true → CellN n b2 b3 i j k)
    {m n i j k : ℕ} (h : autoC (fun n i j k => tube n i j k || leaf n i j k) m n i j k = true) : CellN n b2 b3 i j k :=
  autoC_sound (fun n i j k h => by
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact ht _ _ _ _ h
    · exact hl _ _ _ _ h) m n i j k h

end K40J

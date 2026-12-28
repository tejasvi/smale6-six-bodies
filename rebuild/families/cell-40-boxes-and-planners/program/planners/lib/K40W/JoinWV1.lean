import K40W.LeafTestV1
import RGC.K40B.HalveCovV1

set_option autoImplicit false

/-!
# `K40W.JoinWV1` (k40Leaf1, 2026-12-23): both inputs from boxes without a `WDat`

The joins of `K40COV.JoinV1` and `RGC.K40B.HalveCovV1` with the record `WDat` in place of `DatO` (more facts: energy, full Hoelder inequality, first order, cubic). No certificate here.
* `NoW b2 b3 x y s`: no `WDat` at the parameters `x, y, s` of the sign pattern `(+, b2, b3)`;
* `onBox_upW`: boxes above `sqrt 2 - 1` need nothing (`WDat.low`); `onBox_out` (finished) for boxes without a point `1 / 16 < y <= x`;
* `noW_of_four`: four different solutions of the rows `L`, `C`, none with a `WDat`, are enough (`root_count_s`);
* **`noW_of_noU`**: `NoU` for the six charts and three cube roots at every solution `w2, w3` gives `NoW`;
* **`inputs_of_noW`**, `inputs_of_treeW`: the inputs `hK40BNC2`, `hGapEQ3NC2` from `NoW` on the unit cube (or on the leaves of a halving tree) for the three patterns, with the named hypotheses
  `EdgePiece (1 / 16)` and `StarPiece (1 / 16)`.
-/

namespace K40W

open K40F K40COV K40A K40A3 RGC.K40B.Half RGC.K40B.Curve Smale6AllMasses.Open34Closures.C146Open

/-- **no `WDat` at the parameters `x, y, s`** of the pattern `(+, b2, b3)` -/
def NoW (b2 b3 : Bool) (x y s : ℝ) : Prop := ∀ (w2 w3 : ℂ) (r : RedN ℂ), ¬ WDat x y s b2 b3 w2 w3 r

/-- boxes above `sqrt 2 - 1` need nothing -/
theorem onBox_upW {b2 b3 : Bool} {b : B3} (h : upB b = true) : OnBox (NoW b2 b3) b :=
  fun _ _ _ _ hm _ _ _ W => absurd W.low (not_lt.mpr (upB_spec h hm).le)

/-- **four different solutions of the rows, none with a `WDat`** -/
theorem noW_of_four {b2 b3 : Bool} {x y s : ℝ} (p : Fin 4 → ℂ × ℂ) (hp : Function.Injective p) (hL : ∀ i, RowL (kapP s ^ 2) (Kc b2 s) (Kc b3 s) (p i).1 (p i).2)
    (hC : ∀ i, RowC (x : ℂ) (y : ℂ) (p i).1 (p i).2) (hN : ∀ i r, ¬ WDat x y s b2 b3 (p i).1 (p i).2 r) : NoW b2 b3 x y s := by
  intro w2 w3 r W
  obtain ⟨i, hi⟩ := root_count_s b2 b3 s p hp hL hC W.rows.L W.rows.C
  refine hN i r ?_
  rw [hi]; exact W

/-- **from the leaves to `NoW`**: at every solution of the rows, `NoU` on the unit disc for the six charts and the three cube roots -/
theorem noW_of_noU {b2 b3 : Bool} {x y s : ℝ} (hx : 0 < x) (hy : 0 < y) (h : ∀ w2 w3 : ℂ, Rows x y b2 b3 s w2 w3 → ∀ c : Fin 6, ∃ L : ℂ, L ^ 3 * wJ c w2 w3 = -wP c w2 w3 ∧
    ∀ m : Fin 3, NoU c x y s b2 b3 ((x : ℂ) ^ 2 / w2 ^ 2) ((y : ℂ) ^ 2 / w3 ^ 2) w2 w3 (om ^ (m : ℕ) * L) {u | ‖u‖ ≤ 1}) : NoW b2 b3 x y s :=
  fun w2 w3 r W => no_wdat_of_noU hx hy (h w2 w3 W.rows) r W

/-- `NoW` at all parameters over a mass pair: no datum over the mass pair (star cubes not all equal) -/
theorem free_of_noW {x y : ℝ} (h : ∀ (b2 b3 : Bool) (s : ℝ), (b2 && b3) = false → 0 ≤ s → s < 1 → NoW b2 b3 x y s) : Free x y Set.univ := by
  intro H hx hy hs _
  obtain ⟨b2, b3, s, w2, w3, r, W⟩ := wDat_of_datum H hs
  rw [hx, hy] at W
  exact h b2 b3 s W.rows.pat W.rows.s0 W.rows.s1 w2 w3 r W

/-- **both inputs from `NoW` on the unit cube** for the three sign patterns -/
theorem inputs_of_noW (hE : EdgePiece (1 / 16)) (hS : StarPiece (1 / 16)) (h : ∀ b2 b3 : Bool, (b2 && b3) = false → OnBox (NoW b2 b3) cube) : C146K40B_NC2 ∧ C146GapEQ3_NC2 :=
  inputs_of_no_lead (no_lead_of_free hE hS fun _ _ hT => free_of_noW fun b2 b3 _ hb h0 h1 => onBox_cube (h b2 b3 hb) ⟨hT, h0, h1.le⟩)

/-- **the same with one halving tree per pattern**: a leaf box is outside the region, above `sqrt 2 - 1`, or without a `WDat` -/
theorem inputs_of_treeW (hE : EdgePiece (1 / 16)) (hS : StarPiece (1 / 16)) (T : Bool → Bool → Tr)
    (h : ∀ b2 b3 : Bool, (b2 && b3) = false → (T b2 b3).All (fun q => outB q = true ∨ upB q = true ∨ OnBox (NoW b2 b3) q) cube) : C146K40B_NC2 ∧ C146GapEQ3_NC2 := by
  refine inputs_of_noW hE hS fun b2 b3 hb => onBox_tree (T b2 b3) cube ?_
  have mono : ∀ (t : Tr) (b : B3), t.All (fun q => outB q = true ∨ upB q = true ∨ OnBox (NoW b2 b3) q) b → t.All (OnBox (NoW b2 b3)) b := by
    intro t
    induction t with
    | lf => intro b hh; rcases hh with h1 | h1 | h1
            · exact onBox_out h1
            · exact onBox_upW h1
            · exact h1
    | nd f ih => intro b hh; exact ⟨hh.1, fun i j k => ih i j k _ (hh.2 i j k)⟩
  exact mono _ _ (h b2 b3 hb)

end K40W

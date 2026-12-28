import SCLeaf1.K40Q.SharpTV2
import SCLeaf1.K40Q.BoxV3

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# `SCLeaf1.K40Q.TubeRgV1` (scLeaf1, 2026-12-23): cell 40, the four TUBES of a checked cell as conditions on `w2`, with their programs

For a checked cell `D : BoxD` (`D.check = true`, covering box of the driver's cell `Bm : MBox`, as in `SCLeaf1.K40Q.BoxV3.mbox_discs`):
* `D.tube j` (`j : Fin 4`): the condition `‖w2 - a_j(u) / 2 ^ QA‖ ≤ e_j / 2 ^ QE` at a point `ξ, η, s` (`u` = coordinates of the covering box), the form
  `ℝ → ℝ → ℝ → ℂ → Prop` of `K40W.Cnd`;
* **`BoxD.cell_tubes`**: every solution of the rows at a point of the cell lies in one of the four tubes;
* `D.wtj j B n`: the program `wT2` (Newton steps from the tube) for the register of `w2` on ANY box `B`;
  **`BoxD.wtj_ok`**: its statement is the body of `K40W.RgOk D.b2 D.b3 (D.tube j) B (D.wtj j B n)` (so `fun K r h => D.wtj_ok .. K r h` is that `RgOk`).
-/

namespace SCLeaf1.K40Q

open K40W K40W.Flt PT PT.L35 RGC.K40B.Curve SCLeaf1.K40Q.Sh

/-- the tube round the polynomial `Al` of a covering box, a condition on `w2` at the point `ξ, η, s` -/
def tubeC (X0 HX : ℤ) (QX : ℕ) (Y0 HY : ℤ) (QY : ℕ) (S0 HS : ℤ) (QS QA : ℕ) (Al : List Term) (e QE : ℕ) : ℝ → ℝ → ℝ → ℂ → Prop :=
  fun ξ η s w => ‖w - lv ((ξ * ξ * 2 ^ QX - X0) / HX) ((η * η * 2 ^ QY - Y0) / HY) ((s * 2 ^ QS - S0) / HS) Al / 2 ^ QA‖ ≤ (e : ℝ) / 2 ^ QE

namespace BoxD

/-- the four polynomials and radii of a cell -/
def tA (D : BoxD) : Fin 4 → List Term := ![D.A1, D.A2, D.A3, D.A4]
def tE (D : BoxD) : Fin 4 → ℕ := ![D.e1, D.e2, D.e3, D.e4]

/-- **the tube `j` of the cell** -/
def tube (D : BoxD) (j : Fin 4) : ℝ → ℝ → ℝ → ℂ → Prop := tubeC D.X0 D.HX D.QX D.Y0 D.HY D.QY D.S0 D.HS D.QS D.QA (D.tA j) (D.tE j) D.QE

/-- **the program of the tube `j` on any box `B`**: `n` Newton steps with pure restarts from the tube -/
def wtj (D : BoxD) (j : Fin 4) (B : MBox) (n : ℕ) {A : Type} : (FR → Option A) → Option A :=
  wT2 B D.b2 D.b3 D.X0.toNat D.HX.toNat D.QX D.Y0.toNat D.HY.toNat D.QY D.S0.toNat D.HS.toNat D.QS D.QA (D.tA j) (D.tE j) D.QE n

/-- **the program is right under the tube** (the body of `K40W.RgOk D.b2 D.b3 (D.tube j) B (D.wtj j B n)`) -/
theorem wtj_ok (D : BoxD) (hX : 0 ≤ D.X0) (hHX : 0 ≤ D.HX) (hY : 0 ≤ D.Y0) (hHY : 0 ≤ D.HY) (hS : 0 ≤ D.S0) (hHS : 0 ≤ D.HS)
    (j : Fin 4) (B : MBox) (n : ℕ) {A : Type} :
    ∀ (K : FR → Option A) (r : A), D.wtj j B n K = some r → ∃ W : FR, K W = some r ∧ ∀ (p : Pnt) (w2 w3 : ℂ),
      RowL (kapP (B.S p) ^ 2) (Kc D.b2 (B.S p)) (Kc D.b3 (B.S p)) w2 w3 → RowC ((B.X p ^ 2 : ℝ) : ℂ) ((B.Y p ^ 2 : ℝ) : ℂ) w2 w3 →
      D.tube j (B.X p) (B.Y p) (B.S p) w2 → Rg L35.y p.mu 1 W.q W.a W.b W.m w2 ∧ Nat.land W.m WM = 0 := by
  intro K r h
  unfold wtj at h
  obtain ⟨W, hK, H⟩ := wT2_ok h
  refine ⟨W, hK, fun p w2 w3 hL hC hP => H p w2 w3 hL hC ?_⟩
  have c1 : ((D.X0.toNat : ℕ) : ℝ) = (D.X0 : ℝ) := by have := Int.toNat_of_nonneg hX; exact_mod_cast this
  have c2 : ((D.HX.toNat : ℕ) : ℝ) = (D.HX : ℝ) := by have := Int.toNat_of_nonneg hHX; exact_mod_cast this
  have c3 : ((D.Y0.toNat : ℕ) : ℝ) = (D.Y0 : ℝ) := by have := Int.toNat_of_nonneg hY; exact_mod_cast this
  have c4 : ((D.HY.toNat : ℕ) : ℝ) = (D.HY : ℝ) := by have := Int.toNat_of_nonneg hHY; exact_mod_cast this
  have c5 : ((D.S0.toNat : ℕ) : ℝ) = (D.S0 : ℝ) := by have := Int.toNat_of_nonneg hS; exact_mod_cast this
  have c6 : ((D.HS.toNat : ℕ) : ℝ) = (D.HS : ℝ) := by have := Int.toNat_of_nonneg hHS; exact_mod_cast this
  have e1 : uX B D.X0.toNat D.HX.toNat D.QX p = (B.X p * B.X p * 2 ^ D.QX - D.X0) / D.HX := by unfold uX; rw [c1, c2]
  have e2 : uY B D.Y0.toNat D.HY.toNat D.QY p = (B.Y p * B.Y p * 2 ^ D.QY - D.Y0) / D.HY := by unfold uY; rw [c3, c4]
  have e3 : uS B D.S0.toNat D.HS.toNat D.QS p = (B.S p * 2 ^ D.QS - D.S0) / D.HS := by unfold uS; rw [c5, c6]
  rw [e1, e2, e3]
  simp only [tube, tubeC] at hP
  exact hP

/-- **every solution at a point of the cell lies in one of the four tubes** -/
theorem cell_tubes (D : BoxD) (hc : D.check = true) (Bm : MBox)
    (hX0 : D.X0 = (Bm.i1 : ℤ) ^ 2 + ((Bm.i1 : ℤ) + 1) ^ 2) (hHX : D.HX = 2 * (Bm.i1 : ℤ) + 1) (hQX : D.QX = 2 * Bm.k1 + 1)
    (hY0 : D.Y0 = (Bm.i2 : ℤ) ^ 2 + ((Bm.i2 : ℤ) + 1) ^ 2) (hHY : D.HY = 2 * (Bm.i2 : ℤ) + 1) (hQY : D.QY = 2 * Bm.k2 + 1)
    (hS0 : D.S0 = 2 * (Bm.i3 : ℤ) + 1) (hHS : D.HS = 1) (hQS : D.QS = Bm.k3 + 1)
    {ξ η s : ℝ} (hB : Bm.Mem ξ η s) {w2 w3 : ℂ}
    (hL : RowL (kapP s ^ 2) (Kc D.b2 s) (Kc D.b3 s) w2 w3) (hC : RowC ((ξ ^ 2 : ℝ) : ℂ) ((η ^ 2 : ℝ) : ℂ) w2 w3) :
    ∃ j : Fin 4, D.tube j ξ η s w2 := by
  obtain ⟨p, -, eξ, eη, es⟩ := MBox.pnt hB (z := 0) (by simp)
  have bxx := sq_in_box (k := Bm.k1) (i := Bm.i1) p.h1
  have byy := sq_in_box (k := Bm.k2) (i := Bm.i2) p.h2
  rw [← hX0, ← hHX, ← hQX] at bxx
  rw [← hY0, ← hHY, ← hQY] at byy
  obtain ⟨u1, pu1, qu1⟩ := tcoord_exists bxx
  obtain ⟨u2, pu2, qu2⟩ := tcoord_exists byy
  have ex : ξ ^ 2 = D.xv u1 := by rw [eξ]; unfold BoxD.xv; unfold MBox.X; rw [qu1]; ring
  have ey : η ^ 2 = D.yv u2 := by rw [eη]; unfold BoxD.yv; unfold MBox.Y; rw [qu2]; ring
  have es' : s = D.sv p.t3 := by
    rw [es]; unfold BoxD.sv MBox.S co; rw [hS0, hHS, hQS]; push_cast; ring
  have hw : quartE (D.xv u1) (D.yv u2) (D.sv p.t3) D.b2 D.b3 w2 = 0 := by
    have h := quart_root hL hC
    rw [quart_eval] at h
    rw [← ex, ← ey, ← es']
    exact h
  have bs := box_sound D hc pu1 pu2 p.h3 hw
  have pX : (0 : ℝ) < D.HX := by rw [hHX]; push_cast; positivity
  have pY : (0 : ℝ) < D.HY := by rw [hHY]; push_cast; positivity
  have hu1 : (ξ * ξ * 2 ^ D.QX - D.X0) / D.HX = u1 := by
    have h2 : ξ * ξ = ((D.X0 : ℝ) + D.HX * u1) / 2 ^ D.QX := by rw [← sq, ex]; rfl
    rw [h2]; field_simp; ring
  have hu2 : (η * η * 2 ^ D.QY - D.Y0) / D.HY = u2 := by
    have h2 : η * η = ((D.Y0 : ℝ) + D.HY * u2) / 2 ^ D.QY := by rw [← sq, ey]; rfl
    rw [h2]; field_simp; ring
  have hu3 : (s * 2 ^ D.QS - D.S0) / D.HS = p.t3 := by
    rw [es']; unfold BoxD.sv; rw [hHS]; push_cast; field_simp; ring
  rcases bs with h | h | h | h
  · refine ⟨0, ?_⟩; simp only [tube, tubeC]; rw [hu1, hu2, hu3]; exact h
  · refine ⟨1, ?_⟩; simp only [tube, tubeC]; rw [hu1, hu2, hu3]; exact h
  · refine ⟨2, ?_⟩; simp only [tube, tubeC]; rw [hu1, hu2, hu3]; exact h
  · refine ⟨3, ?_⟩; simp only [tube, tubeC]; rw [hu1, hu2, hu3]; exact h

end BoxD

end SCLeaf1.K40Q

#print axioms SCLeaf1.K40Q.BoxD.wtj_ok
#print axioms SCLeaf1.K40Q.BoxD.cell_tubes

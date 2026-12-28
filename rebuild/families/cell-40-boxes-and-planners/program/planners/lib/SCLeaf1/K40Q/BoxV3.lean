import SCLeaf1.K40Q.BoxV1
import K40W.MassV1

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# `SCLeaf1.K40Q.BoxV3` (scLeaf1, 2026-12-23): cell 40, the check of a CELL of the driver with four DISCS

Order of cell40lead3 (GRID_AND_SHARPEN_v1 item 1) and k40Leaf1 (sharpen_is_yours_v1 items 4, 5). The driver's cell is an `MBox` in `X, Y, s`
(`X = (2 i1 + 1 + t1) / 2 ^ (k1 + 1)`, masses `x = X ^ 2`, `y = Y ^ 2`). Here the box check of `SCLeaf1.K40Q.BoxV1` runs on the box in `x, y, s` that covers the cell exactly:
`x = (X0 + HX u) / 2 ^ QX` with `X0 = i1 ^ 2 + (i1 + 1) ^ 2`, `HX = 2 i1 + 1`, `QX = 2 k1 + 1` (so `x` runs over `[i1 ^ 2, (i1 + 1) ^ 2] / 4 ^ k1`), the same for `y`, and `s` as in the cell.
Four discs `‖w2 - cstV a1 a2 c1 c2 20‖ ≤ r / 2 ^ 20` (the input format of `SCLeaf1.K40Q.Sh.wP`):
* `discOK` / `disc_sound`: `‖a_j(u) - c_j‖ + e_j ≤ r_j` on the box; `boxd_discs`: every root over the box lies in one of the four discs;
* **`mbox_discs`**: for every point `p` of the cell and `w2, w3` with the rows `L`, `C` (masses `X ^ 2`, `Y ^ 2`), `w2` lies in one of the four discs.
-/

namespace SCLeaf1.K40Q

/-- four discs, numbers in the format of `K40W.Flt.cstV _ _ _ _ 20` and radii in units `2 ^ -20` -/
structure DiscD where
  D1a1 : ℕ
  D1a2 : ℕ
  D1c1 : ℕ
  D1c2 : ℕ
  D1r : ℕ
  D2a1 : ℕ
  D2a2 : ℕ
  D2c1 : ℕ
  D2c2 : ℕ
  D2r : ℕ
  D3a1 : ℕ
  D3a2 : ℕ
  D3c1 : ℕ
  D3c2 : ℕ
  D3r : ℕ
  D4a1 : ℕ
  D4a2 : ℕ
  D4c1 : ℕ
  D4c2 : ℕ
  D4r : ℕ

/-- **disc check**: `‖lv A / 2 ^ QA - cstV a1 a2 c1 c2 20‖ + e / 2 ^ QE ≤ r / 2 ^ 20` on the box -/
def discOK (QA QE : ℕ) (A : List Term) (e a1 a2 c1 c2 r : ℕ) : Bool :=
  match split 0 A with
  | (k, d) => decide (((sumre k * 2 ^ 20 - ((a1 : ℤ) - a2) * 2 ^ QA).natAbs + (sumim k * 2 ^ 20 - ((c1 : ℤ) - c2) * 2 ^ QA).natAbs) * 2 ^ QE +
      lnb d * 2 ^ (20 + QE) + e * 2 ^ (QA + 20) ≤ r * 2 ^ (QA + QE))

def discsOK (B : BoxD) (D : DiscD) : Bool :=
  discOK B.QA B.QE B.A1 B.e1 D.D1a1 D.D1a2 D.D1c1 D.D1c2 D.D1r && (discOK B.QA B.QE B.A2 B.e2 D.D2a1 D.D2a2 D.D2c1 D.D2c2 D.D2r &&
    (discOK B.QA B.QE B.A3 B.e3 D.D3a1 D.D3a2 D.D3c1 D.D3c2 D.D3r && discOK B.QA B.QE B.A4 B.e4 D.D4a1 D.D4a2 D.D4c1 D.D4c2 D.D4r))

theorem disc_sound {QA QE : ℕ} {A : List Term} {e a1 a2 c1 c2 r : ℕ} (h : discOK QA QE A e a1 a2 c1 c2 r = true) {t1 t2 t3 : ℝ}
    (h1 : |t1| ≤ 1) (h2 : |t2| ≤ 1) (h3 : |t3| ≤ 1) :
    ‖lv t1 t2 t3 A / 2 ^ QA - K40W.Flt.cstV a1 a2 c1 c2 20‖ + (e : ℝ) / 2 ^ QE ≤ (r : ℝ) / 2 ^ 20 := by
  unfold discOK at h
  rcases hsp : split 0 A with ⟨k, d⟩
  rw [hsp] at h
  simp only [decide_eq_true_eq] at h
  have hl := lv_split t1 t2 t3 0 A
  rw [hsp] at hl
  simp only at hl
  have hk : lv t1 t2 t3 k = (sumre k : ℂ) + (sumim k : ℂ) * Complex.I := by
    apply lv_const
    intro e' he'
    have := split_fst_deg 0 A e'
    rw [hsp] at this
    exact this he'
  have nd := norm_lv_le h1 h2 h3 d
  have hU := norm_cv_le ((0, 0, 0), sumre k * 2 ^ 20 - ((a1 : ℤ) - a2) * 2 ^ QA, sumim k * 2 ^ 20 - ((c1 : ℤ) - c2) * 2 ^ QA)
  simp only [cv, tnb] at hU
  have ec : lv t1 t2 t3 A / 2 ^ QA - K40W.Flt.cstV a1 a2 c1 c2 20 =
      (((sumre k * 2 ^ 20 - ((a1 : ℤ) - a2) * 2 ^ QA : ℤ) : ℂ) + ((sumim k * 2 ^ 20 - ((c1 : ℤ) - c2) * 2 ^ QA : ℤ) : ℂ) * Complex.I) / 2 ^ (QA + 20) +
        lv t1 t2 t3 d / 2 ^ QA := by
    rw [← hl, hk]
    unfold K40W.Flt.cstV
    push_cast
    rw [pow_add]
    field_simp
    ring
  have hn : ‖lv t1 t2 t3 A / 2 ^ QA - K40W.Flt.cstV a1 a2 c1 c2 20‖ ≤
      (((sumre k * 2 ^ 20 - ((a1 : ℤ) - a2) * 2 ^ QA).natAbs + (sumim k * 2 ^ 20 - ((c1 : ℤ) - c2) * 2 ^ QA).natAbs : ℕ) : ℝ) / 2 ^ (QA + 20) +
        (lnb d : ℝ) / 2 ^ QA := by
    rw [ec]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_div, norm_pow, Complex.norm_ofNat]
      exact div_le_div_of_nonneg_right hU (by positivity)
    · rw [norm_div, norm_pow, Complex.norm_ofNat]
      exact div_le_div_of_nonneg_right nd (by positivity)
  have hr : ((((sumre k * 2 ^ 20 - ((a1 : ℤ) - a2) * 2 ^ QA).natAbs + (sumim k * 2 ^ 20 - ((c1 : ℤ) - c2) * 2 ^ QA).natAbs) * 2 ^ QE +
      lnb d * 2 ^ (20 + QE) + e * 2 ^ (QA + 20) : ℕ) : ℝ) ≤ ((r * 2 ^ (QA + QE) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at hr
  have key : (((sumre k * 2 ^ 20 - ((a1 : ℤ) - a2) * 2 ^ QA).natAbs + (sumim k * 2 ^ 20 - ((c1 : ℤ) - c2) * 2 ^ QA).natAbs : ℕ) : ℝ) / 2 ^ (QA + 20) +
      (lnb d : ℝ) / 2 ^ QA + (e : ℝ) / 2 ^ QE ≤ (r : ℝ) / 2 ^ 20 := by
    have P : (0 : ℝ) < 2 ^ (QA + QE + 20) := by positivity
    have ex1 : ((((sumre k * 2 ^ 20 - ((a1 : ℤ) - a2) * 2 ^ QA).natAbs + (sumim k * 2 ^ 20 - ((c1 : ℤ) - c2) * 2 ^ QA).natAbs : ℕ) : ℝ) / 2 ^ (QA + 20) +
        (lnb d : ℝ) / 2 ^ QA + (e : ℝ) / 2 ^ QE) * 2 ^ (QA + QE + 20) =
        (((sumre k * 2 ^ 20 - ((a1 : ℤ) - a2) * 2 ^ QA).natAbs + (sumim k * 2 ^ 20 - ((c1 : ℤ) - c2) * 2 ^ QA).natAbs : ℕ) : ℝ) * 2 ^ QE +
          (lnb d : ℝ) * 2 ^ (20 + QE) + (e : ℝ) * 2 ^ (QA + 20) := by
      field_simp <;> ring
    have ex2 : (r : ℝ) / 2 ^ 20 * 2 ^ (QA + QE + 20) = (r : ℝ) * 2 ^ (QA + QE) := by field_simp <;> ring
    have hr' : ((((sumre k * 2 ^ 20 - ((a1 : ℤ) - a2) * 2 ^ QA).natAbs + (sumim k * 2 ^ 20 - ((c1 : ℤ) - c2) * 2 ^ QA).natAbs : ℕ) : ℝ) * 2 ^ QE +
          (lnb d : ℝ) * 2 ^ (20 + QE) + (e : ℝ) * 2 ^ (QA + 20)) ≤ (r : ℝ) * 2 ^ (QA + QE) := by exact_mod_cast h
    refine le_of_mul_le_mul_right ?_ P
    rw [ex1, ex2]
    exact hr'
  linarith


theorem boxd_discs (B : BoxD) (hc : B.check = true) (D : DiscD) (hd : discsOK B D = true) {t1 t2 t3 : ℝ} (h1 : |t1| ≤ 1) (h2 : |t2| ≤ 1) (h3 : |t3| ≤ 1) {w : ℂ}
    (hw : quartE (B.xv t1) (B.yv t2) (B.sv t3) B.b2 B.b3 w = 0) :
    ‖w - K40W.Flt.cstV D.D1a1 D.D1a2 D.D1c1 D.D1c2 20‖ ≤ (D.D1r : ℝ) / 2 ^ 20 ∨ ‖w - K40W.Flt.cstV D.D2a1 D.D2a2 D.D2c1 D.D2c2 20‖ ≤ (D.D2r : ℝ) / 2 ^ 20 ∨
    ‖w - K40W.Flt.cstV D.D3a1 D.D3a2 D.D3c1 D.D3c2 20‖ ≤ (D.D3r : ℝ) / 2 ^ 20 ∨ ‖w - K40W.Flt.cstV D.D4a1 D.D4a2 D.D4c1 D.D4c2 20‖ ≤ (D.D4r : ℝ) / 2 ^ 20 := by
  have hs := box_sound B hc h1 h2 h3 hw
  simp only [discsOK, Bool.and_eq_true] at hd
  obtain ⟨d1, d2, d3, d4⟩ := hd
  have tri : ∀ {a c : ℂ} {e r : ℝ}, ‖w - a‖ ≤ e → ‖a - c‖ + e ≤ r → ‖w - c‖ ≤ r := fun {a c e r} ha hc' => by
    have := norm_add_le (w - a) (a - c)
    rw [sub_add_sub_cancel] at this
    linarith
  rcases hs with h | h | h | h
  · exact Or.inl (tri h (disc_sound d1 h1 h2 h3))
  · exact Or.inr (Or.inl (tri h (disc_sound d2 h1 h2 h3)))
  · exact Or.inr (Or.inr (Or.inl (tri h (disc_sound d3 h1 h2 h3))))
  · exact Or.inr (Or.inr (Or.inr (tri h (disc_sound d4 h1 h2 h3))))

/-- one coordinate of a point of a box (as `K40W.exists_t1`) -/
theorem tcoord_exists {X c h : ℝ} (hX : |X - c| ≤ h) : ∃ t : ℝ, |t| ≤ 1 ∧ X = c + h * t := by
  rcases eq_or_lt_of_le ((abs_nonneg _).trans hX) with h0 | h0
  · refine ⟨0, by norm_num, ?_⟩
    rw [← h0] at hX ⊢
    have := abs_nonpos_iff.mp hX
    linarith
  · refine ⟨(X - c) / h, ?_, by field_simp; ring⟩
    rw [abs_div, abs_of_pos h0, div_le_one h0]; exact hX

/-- the square of a cell coordinate lies in the covering box of the squares -/
theorem sq_in_box {k i : ℕ} {t : ℝ} (ht : |t| ≤ 1) :
    |K40W.Flt.co k i t ^ 2 - (((i : ℤ) ^ 2 + ((i : ℤ) + 1) ^ 2 : ℤ) : ℝ) / 2 ^ (2 * k + 1)| ≤ ((2 * (i : ℤ) + 1 : ℤ) : ℝ) / 2 ^ (2 * k + 1) := by
  have ht' := abs_le.mp ht
  have pk : (0 : ℝ) < 2 ^ k := by positivity
  have hX0 : (i : ℝ) / 2 ^ k ≤ K40W.Flt.co k i t := by
    unfold K40W.Flt.co
    rw [div_le_div_iff₀ pk (by positivity), pow_succ]
    nlinarith [ht'.1, pk]
  have hX1 : K40W.Flt.co k i t ≤ ((i : ℝ) + 1) / 2 ^ k := by
    unfold K40W.Flt.co
    rw [div_le_div_iff₀ (by positivity) pk, pow_succ]
    nlinarith [ht'.2, pk]
  have h0 : (0 : ℝ) ≤ (i : ℝ) / 2 ^ k := by positivity
  have s0 : ((i : ℝ) / 2 ^ k) ^ 2 ≤ K40W.Flt.co k i t ^ 2 := pow_le_pow_left₀ h0 hX0 2
  have s1 : K40W.Flt.co k i t ^ 2 ≤ (((i : ℝ) + 1) / 2 ^ k) ^ 2 := pow_le_pow_left₀ (h0.trans hX0) hX1 2
  have e2 : (2 : ℝ) ^ (2 * k + 1) = 2 * (2 ^ k) ^ 2 := by ring
  have ec1 : (((i : ℤ) ^ 2 + ((i : ℤ) + 1) ^ 2 : ℤ) : ℝ) / 2 ^ (2 * k + 1) - ((2 * (i : ℤ) + 1 : ℤ) : ℝ) / 2 ^ (2 * k + 1) = ((i : ℝ) / 2 ^ k) ^ 2 := by
    rw [e2]; push_cast; field_simp; ring
  have ec2 : (((i : ℤ) ^ 2 + ((i : ℤ) + 1) ^ 2 : ℤ) : ℝ) / 2 ^ (2 * k + 1) + ((2 * (i : ℤ) + 1 : ℤ) : ℝ) / 2 ^ (2 * k + 1) = (((i : ℝ) + 1) / 2 ^ k) ^ 2 := by
    rw [e2]; push_cast; field_simp; ring
  rw [abs_le]
  constructor <;> linarith

/-- **the driver form**: a point of a checked cell and the rows `L`, `C` (masses `X ^ 2`, `Y ^ 2`): `w2` lies in one of the four discs -/
theorem mbox_discs (B : BoxD) (hc : B.check = true) (D : DiscD) (hd : discsOK B D = true) (Bm : K40W.Flt.MBox)
    (hX0 : B.X0 = (Bm.i1 : ℤ) ^ 2 + ((Bm.i1 : ℤ) + 1) ^ 2) (hHX : B.HX = 2 * (Bm.i1 : ℤ) + 1) (hQX : B.QX = 2 * Bm.k1 + 1)
    (hY0 : B.Y0 = (Bm.i2 : ℤ) ^ 2 + ((Bm.i2 : ℤ) + 1) ^ 2) (hHY : B.HY = 2 * (Bm.i2 : ℤ) + 1) (hQY : B.QY = 2 * Bm.k2 + 1)
    (hS0 : B.S0 = 2 * (Bm.i3 : ℤ) + 1) (hHS : B.HS = 1) (hQS : B.QS = Bm.k3 + 1)
    (p : K40W.Flt.Pnt) (w2 w3 : ℂ)
    (hL : RGC.K40B.Curve.RowL (RGC.K40B.Curve.kapP (Bm.S p) ^ 2) (RGC.K40B.Curve.Kc B.b2 (Bm.S p)) (RGC.K40B.Curve.Kc B.b3 (Bm.S p)) w2 w3)
    (hC : RGC.K40B.Curve.RowC ((Bm.X p ^ 2 : ℝ) : ℂ) ((Bm.Y p ^ 2 : ℝ) : ℂ) w2 w3) :
    ‖w2 - K40W.Flt.cstV D.D1a1 D.D1a2 D.D1c1 D.D1c2 20‖ ≤ (D.D1r : ℝ) / 2 ^ 20 ∨ ‖w2 - K40W.Flt.cstV D.D2a1 D.D2a2 D.D2c1 D.D2c2 20‖ ≤ (D.D2r : ℝ) / 2 ^ 20 ∨
    ‖w2 - K40W.Flt.cstV D.D3a1 D.D3a2 D.D3c1 D.D3c2 20‖ ≤ (D.D3r : ℝ) / 2 ^ 20 ∨ ‖w2 - K40W.Flt.cstV D.D4a1 D.D4a2 D.D4c1 D.D4c2 20‖ ≤ (D.D4r : ℝ) / 2 ^ 20 := by
  have bxx := sq_in_box (k := Bm.k1) (i := Bm.i1) p.h1
  have byy := sq_in_box (k := Bm.k2) (i := Bm.i2) p.h2
  rw [← hX0, ← hHX, ← hQX] at bxx
  rw [← hY0, ← hHY, ← hQY] at byy
  obtain ⟨u1, pu1, qu1⟩ := tcoord_exists bxx
  obtain ⟨u2, pu2, qu2⟩ := tcoord_exists byy
  have ex : Bm.X p ^ 2 = B.xv u1 := by unfold BoxD.xv; unfold K40W.Flt.MBox.X; rw [qu1]; ring
  have ey : Bm.Y p ^ 2 = B.yv u2 := by unfold BoxD.yv; unfold K40W.Flt.MBox.Y; rw [qu2]; ring
  have es : Bm.S p = B.sv p.t3 := by
    unfold BoxD.sv K40W.Flt.MBox.S K40W.Flt.co; rw [hS0, hHS, hQS]; push_cast; ring
  have hw : quartE (B.xv u1) (B.yv u2) (B.sv p.t3) B.b2 B.b3 w2 = 0 := by
    have h := RGC.K40B.Curve.quart_root hL hC
    rw [RGC.K40B.Curve.quart_eval] at h
    rw [← ex, ← ey, ← es]
    exact h
  exact boxd_discs B hc D hd pu1 pu2 p.h3 hw

end SCLeaf1.K40Q

#print axioms SCLeaf1.K40Q.disc_sound
#print axioms SCLeaf1.K40Q.boxd_discs
#print axioms SCLeaf1.K40Q.mbox_discs

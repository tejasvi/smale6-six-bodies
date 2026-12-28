import AL2E3PieceFacts2V1
import AL2E3KFAM1b01
import AL2E3XK_AM1b01

set_option autoImplicit false

/-! AL2E3PFAM1b01V1 (hpAL2, e3lim/py/e3_pf_inst_gen_v1.py): the E3 escape piece `piece` of the pinned strip `WE3PAM1b01.P0` over the box
x2 in [0, 1/256], x3 in [383/256, 3/2] and its `HpZ1.StripCellKitV1.PieceFacts` (closed, bounded zero fibres, relative interior, cap-free
KiteSol kill).  Int from `AL2E3KFAM1b01.hint` (h4s2port WallGenPIntK Krawczyk faces), kill from `AL2E3XK_AM1b01.killB`.  Std axioms only. -/

noncomputable section

namespace AL2E3PFAM1b01V1

open Set Complex HpureE3Zone2 WallE1 WallGen WallGenP AL2E3Glue

/-- the E3 escape piece -/
def piece : Set ((ℝ × ℝ) × (Fin 7 → ℂ)) := AL2E3Piece.piece (rect WE3PAM1b01.P0.S.hB) (K3 WE3PAM1b01.P0.S.Kset)

theorem x2B_eq : WE3PAM1b01.P0.S.x2B = CBall.mk (0) (268435456) 0 0 := rfl
theorem cuts_lo : (WE3PAM1b01.P0.S.cuts3.getD 0 0 : Int) = 102810779648 := by decide
theorem cuts_hi : (WE3PAM1b01.P0.S.cuts3.getD (WE3PAM1b01.P0.S.cuts3.length - 1) 0 : Int) = 103079215104 := by decide
theorem hB_eq : WE3PAM1b01.P0.S.hB = CBall.mk (-268435456) 268435456 (-268435456) 268435456 := rfl

theorem pieceFacts : HpZ1.StripCellKitV1.PieceFacts (0 : ℝ) (1/256 : ℝ) (383/256 : ℝ) (3/2 : ℝ) piece := by
  have hsc := scR_eq
  refine AL2E3PieceFacts2.pieceFacts_strip2 WE3PAM1b01.P0 WE3PAM1b01.P0_ok 268435456 hB_eq ?_ ?_ AL2E3KFAM1b01.hint ?_
  · intro x hx
    rw [x2B_eq]
    show ((0 : Int) : ℝ) / scR ≤ (x : ℂ).re ∧ (x : ℂ).re ≤ ((268435456 : Int) : ℝ) / scR ∧ ((0 : Int) : ℝ) / scR ≤ (x : ℂ).im ∧
      (x : ℂ).im ≤ ((0 : Int) : ℝ) / scR
    simp only [Complex.ofReal_re, Complex.ofReal_im, Int.cast_zero, zero_div, le_refl, and_true]
    rw [hsc]; obtain ⟨h1, h2⟩ := hx; constructor <;> push_cast <;> linarith
  · intro y hy
    rw [cuts_lo, cuts_hi, hsc]; obtain ⟨h1, h2⟩ := hy; constructor <;> push_cast <;> linarith
  · intro s hsc' hx hy h Y hne hhB hY hz
    exact AL2E3XK_AM1b01.killB s hsc' ⟨hx.1, hx.2, hy.1, hy.2⟩ h Y hne hhB hY hz

end AL2E3PFAM1b01V1

#print axioms AL2E3PFAM1b01V1.pieceFacts

import R1R3.Cols.F0pR0
import R1R3.Cols.F0pR1
import R1R3.Cols.F0pR2
import R1R3.Cols.F0pR3
import R1R3.Cols.F0pR4
import R1R3.Cols.F0pR5
import R1R3.Cols.F0pR6
import R1R3.Cols.F0pR7
import R1R3.Cols.F0pR8
import R1R3.Cols.F0pR9
import R1R3.Cols.F0pR10
import R1R3.Cols.F0pR11
import R1R3.Cols.F0pR12
import R1R3.Cols.F0pR13
import R1R3.Cols.F0pR14
import R1R3.Cols.F0pR15
import R1R3.Cols.F0pR16
import R1R3.Cols.F0pR17
import R1R3.Cols.F0pR18
import R1R3.Cols.F0pR19
import R1R3.Cols.F0pR20
import R1R3.Cols.F0pR21
import R1R3.Cols.F0pR22
import R1R3.Cols.F0pR23
import R1R3.Cols.F0pR24
import R1R3.Cols.F0pR25
import R1R3.Cols.F0pR26
import R1R3.Cols.F0pR27
import R1R3.Cols.F0pR28
import R1R3.Cols.F0pR29
import R1R3.Cols.F0pR30
import R1R3.Cols.F0pR31

set_option autoImplicit false

/-! # R1R3.Cols.Face0p (r1FiveCen1 r1fc_colout_v5): all 1,024 columns of face 0p. -/

namespace R1R3.Cols

open R1FC.ConeBridge R1FC.ConeBridge2

theorem faceOK_0p (i j : Fin 32) (hpos : 0 < cut 0 true i j) :
    colOK 0 true i j (cut 0 true i j) = true := by
  rcases i with ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact F0pR0.rowOK j hpos
  | 1, _ => exact F0pR1.rowOK j hpos
  | 2, _ => exact F0pR2.rowOK j hpos
  | 3, _ => exact F0pR3.rowOK j hpos
  | 4, _ => exact F0pR4.rowOK j hpos
  | 5, _ => exact F0pR5.rowOK j hpos
  | 6, _ => exact F0pR6.rowOK j hpos
  | 7, _ => exact F0pR7.rowOK j hpos
  | 8, _ => exact F0pR8.rowOK j hpos
  | 9, _ => exact F0pR9.rowOK j hpos
  | 10, _ => exact F0pR10.rowOK j hpos
  | 11, _ => exact F0pR11.rowOK j hpos
  | 12, _ => exact F0pR12.rowOK j hpos
  | 13, _ => exact F0pR13.rowOK j hpos
  | 14, _ => exact F0pR14.rowOK j hpos
  | 15, _ => exact F0pR15.rowOK j hpos
  | 16, _ => exact F0pR16.rowOK j hpos
  | 17, _ => exact F0pR17.rowOK j hpos
  | 18, _ => exact F0pR18.rowOK j hpos
  | 19, _ => exact F0pR19.rowOK j hpos
  | 20, _ => exact F0pR20.rowOK j hpos
  | 21, _ => exact F0pR21.rowOK j hpos
  | 22, _ => exact F0pR22.rowOK j hpos
  | 23, _ => exact F0pR23.rowOK j hpos
  | 24, _ => exact F0pR24.rowOK j hpos
  | 25, _ => exact F0pR25.rowOK j hpos
  | 26, _ => exact F0pR26.rowOK j hpos
  | 27, _ => exact F0pR27.rowOK j hpos
  | 28, _ => exact F0pR28.rowOK j hpos
  | 29, _ => exact F0pR29.rowOK j hpos
  | 30, _ => exact F0pR30.rowOK j hpos
  | 31, _ => exact F0pR31.rowOK j hpos

theorem plegs_0p (i j : Fin 32) (hpos : 0 < cut 0 true i j) :
    ECOV.Sweep.PLegs Five5 KBlit
      (ECOV.Sweep.coneP KBlit 0 (ECOV.Sweep.oth0 0) (ECOV.Sweep.oth1 0) (ECOV.Sweep.sgOf true)
        0 ((fd 0 true).σ (cut 0 true i j) : ℝ) ((fd 0 true).u i.1 : ℝ) ((fd 0 true).u (i.1 + 1) : ℝ)
        ((fd 0 true).v j.1 : ℝ) ((fd 0 true).v (j.1 + 1) : ℝ) ∩ Slit) :=
  colOK_sound 0 true i j (cut 0 true i j) (faceOK_0p i j hpos)

end R1R3.Cols

#print axioms R1R3.Cols.plegs_0p

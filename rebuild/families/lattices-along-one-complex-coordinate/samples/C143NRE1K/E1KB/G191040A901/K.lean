import C143NRE1K.E1KB.G191040A901.L
import E1K.BoxKillV5

/-! # C143NRE1K.E1KB.G191040A901.K (esc1Eh2, py/emit_boxK_v5.py): kill certificates (KillCert5) of Case-1E escape box G191040A901, chart 3, 5 pieces,
lattice h = 9007199254740992 / 2^60, core 3/4 h; 1 chunks of 8; 0 heavy pieces proved row by row. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace C143NRE1K.E1KB.G191040A901

open E1ESC.Quad (QT)
open E1ESC.Kill (LeafTag FoldRect)

noncomputable def kcs : List E1ESC.Kill.KillCert5 := [E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ)))))]

theorem kch0 : E1ESC.Kill.killRangeOK5x ns kcs H (0 * 8) 8 [] = true := by decide +kernel

theorem kcs_len : ns.length ≤ 1 * 8 := by decide +kernel

theorem hkc : E1ESC.Kill.killAllOK5 ns kcs H = true := by
  refine E1ESC.Kill.killAllOK5_of_rangesX ns kcs H 8 1 [] kcs_len ?_ ?_
  · intro j hj
    interval_cases j
    · exact kch0
  · intro i hi
    simp at hi

end C143NRE1K.E1KB.G191040A901

#print axioms C143NRE1K.E1KB.G191040A901.hkc

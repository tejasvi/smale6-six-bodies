import E1ESC.Box.B6m3s10x0.L
import E1K.KillSplitV1

/-! # E1ESC.Box.B6m3s10x0.K (esc1Eh2, py/emit_boxK_v4b.py): kill certificates (KillCert4) of Case-1E escape box B6m3s10x0, chart 31, 3 pieces,
lattice h = 4503599627370496 / 2^60, core 3/4 h; 1 chunks of 8; 0 grid-in-sigma pieces proved row by row (E1K.KillSplitV1). -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0

namespace E1ESC.Box.B6m3s10x0

noncomputable def kcs : List E1ESC.Kill.KillCert4 := [E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 1024 : ℚ) (63 / 65536 : ℚ)))),
  E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 1024 : ℚ) (63 / 65536 : ℚ)))),
  E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 1024 : ℚ) (63 / 65536 : ℚ))))]

theorem kch0 : E1ESC.Kill.killRangeOK4b ns kcs H (0 * 8) 8 = true := by decide +kernel

theorem kcs_len : ns.length ≤ 1 * 8 := by decide +kernel

theorem hkc : E1ESC.Kill.killAllOK4 ns kcs H = true := by
  refine E1ESC.Kill.killAllOK4_of_rangesB ns kcs H 8 1 kcs_len ?_
  intro j hj
  interval_cases j
  · exact kch0

end E1ESC.Box.B6m3s10x0

#print axioms E1ESC.Box.B6m3s10x0.hkc

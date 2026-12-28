import C143NRE1K.E1KB.G212091T0.L
import E1K.KillSplitV1

/-! # C143NRE1K.E1KB.G212091T0.K (esc1Eh2, py/emit_boxK_v4b.py): kill certificates (KillCert4) of Case-1E escape box G212091T0, chart 31, 29 pieces,
lattice h = 4503599627370496 / 2^60, core 3/4 h; 4 chunks of 8; 0 grid-in-sigma pieces proved row by row (E1K.KillSplitV1). -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace C143NRE1K.E1KB.G212091T0

noncomputable def kcs : List E1ESC.Kill.KillCert4 := [E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 1024 : ℚ) (63 / 65536 : ℚ)))),
  E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 1024 : ℚ) (63 / 65536 : ℚ)))),
  E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 1024 : ℚ) (63 / 65536 : ℚ)))),
  E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 1024 : ℚ) (63 / 65536 : ℚ)))),
  E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 1024 : ℚ) (63 / 65536 : ℚ)))),
  E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 1024 : ℚ) (63 / 65536 : ℚ)))),
  E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 1024 : ℚ) (63 / 65536 : ℚ)))),
  E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 1024 : ℚ) (63 / 65536 : ℚ)))),
  E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 1024 : ℚ) (63 / 65536 : ℚ)))),
  E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.fold (3 / 1024 : ℚ) (1 / 2048 : ℚ)))),
  E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 1024 : ℚ) (63 / 65536 : ℚ)))),
  E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 1024 : ℚ) (63 / 65536 : ℚ)))),
  E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 1024 : ℚ) (63 / 65536 : ℚ)))),
  E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 1024 : ℚ) (63 / 65536 : ℚ)))),
  E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 1024 : ℚ) (63 / 65536 : ℚ)))),
  E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 1024 : ℚ) (63 / 65536 : ℚ)))),
  E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 1024 : ℚ) (63 / 65536 : ℚ)))),
  E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 1024 : ℚ) (63 / 65536 : ℚ)))),
  E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 1024 : ℚ) (63 / 65536 : ℚ)))),
  E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 1024 : ℚ) (63 / 65536 : ℚ)))),
  E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 1024 : ℚ) (63 / 65536 : ℚ)))),
  E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.fold (3 / 1024 : ℚ) (1 / 2048 : ℚ)))),
  E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 1024 : ℚ) (63 / 65536 : ℚ)))),
  E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 1024 : ℚ) (63 / 65536 : ℚ)))),
  E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 1024 : ℚ) (63 / 65536 : ℚ)))),
  E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 1024 : ℚ) (63 / 65536 : ℚ)))),
  E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 1024 : ℚ) (63 / 65536 : ℚ)))),
  E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 1024 : ℚ) (63 / 65536 : ℚ)))),
  E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 1024 : ℚ) (63 / 65536 : ℚ))))]

theorem kch0 : E1ESC.Kill.killRangeOK4b ns kcs H (0 * 8) 8 = true := by decide +kernel

theorem kch1 : E1ESC.Kill.killRangeOK4b ns kcs H (1 * 8) 8 = true := by decide +kernel

theorem kch2 : E1ESC.Kill.killRangeOK4b ns kcs H (2 * 8) 8 = true := by decide +kernel

theorem kch3 : E1ESC.Kill.killRangeOK4b ns kcs H (3 * 8) 8 = true := by decide +kernel

theorem kcs_len : ns.length ≤ 4 * 8 := by decide +kernel

theorem hkc : E1ESC.Kill.killAllOK4 ns kcs H = true := by
  refine E1ESC.Kill.killAllOK4_of_rangesB ns kcs H 8 4 kcs_len ?_
  intro j hj
  interval_cases j
  · exact kch0
  · exact kch1
  · exact kch2
  · exact kch3

end C143NRE1K.E1KB.G212091T0

#print axioms C143NRE1K.E1KB.G212091T0.hkc

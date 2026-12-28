import C143OEsc.Box.G151048T58.L
import E1K.KillChunkV2

/-! # C143OEsc.Box.G151048T58.K (esc1Eh2, py/emit_boxK_v2.py): kill certificates of Case-1E escape box G151048T58, chart 3, 20 pieces,
lattice h = 36028797018963968 / 2^60, core 3/4 h; 3 chunks of 8 (E1K.KillChunkV2). -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0

namespace C143OEsc.Box.G151048T58

noncomputable def kcs : List E1ESC.Kill.KillCert2 := [E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 128 : ℚ) (63 / 8192 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 128 : ℚ) (63 / 8192 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 128 : ℚ) (63 / 8192 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 128 : ℚ) (63 / 8192 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 128 : ℚ) (63 / 8192 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 128 : ℚ) (63 / 8192 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.fold (3 / 128 : ℚ) (1 / 256 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 128 : ℚ) (63 / 8192 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 128 : ℚ) (63 / 8192 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 128 : ℚ) (63 / 8192 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 128 : ℚ) (63 / 8192 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 128 : ℚ) (63 / 8192 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 128 : ℚ) (63 / 8192 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.fold (3 / 128 : ℚ) (1 / 256 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 128 : ℚ) (63 / 8192 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 128 : ℚ) (63 / 8192 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 128 : ℚ) (63 / 8192 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 128 : ℚ) (63 / 8192 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 128 : ℚ) (63 / 8192 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 128 : ℚ) (63 / 8192 : ℚ))]

theorem kch0 : E1ESC.Kill.killRangeOK2b ns kcs H (0 * 8) 8 = true := by decide +kernel

theorem kch1 : E1ESC.Kill.killRangeOK2b ns kcs H (1 * 8) 8 = true := by decide +kernel

theorem kch2 : E1ESC.Kill.killRangeOK2b ns kcs H (2 * 8) 8 = true := by decide +kernel

theorem kcs_len : ns.length ≤ 3 * 8 := by decide +kernel

theorem hkc : E1ESC.Kill.killAllOK2 ns kcs H = true := by
  refine E1ESC.Kill.killAllOK2_of_rangesB ns kcs H 8 3 kcs_len ?_
  intro j hj
  interval_cases j
  · exact kch0
  · exact kch1
  · exact kch2

end C143OEsc.Box.G151048T58

#print axioms C143OEsc.Box.G151048T58.hkc

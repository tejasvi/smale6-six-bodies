import K45ESC.Box.AL000.L
import E1K.KillChunkV2

/-! # K45ESC.Box.AL000.K (esc1Eh2, py/emit_boxK_v2.py): kill certificates of Case-1E escape box AL000, chart 39, 176 pieces,
lattice h = 18014398509481984 / 2^60, core 3/4 h; 22 chunks of 8 (E1K.KillChunkV2). -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0

namespace K45ESC.Box.AL000

noncomputable def kcs : List E1ESC.Kill.KillCert2 := [E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.grid (3 / 256 : ℚ) (63 / 16384 : ℚ) 6 [],
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.fold (3 / 256 : ℚ) (1 / 512 : ℚ)),
  E1ESC.Kill.KillCert2.grid (3 / 256 : ℚ) (63 / 16384 : ℚ) 6 [],
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ)),
  E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 256 : ℚ) (63 / 16384 : ℚ))]

theorem kch0 : E1ESC.Kill.killRangeOK2b ns kcs H (0 * 8) 8 = true := by decide +kernel

theorem kch1 : E1ESC.Kill.killRangeOK2b ns kcs H (1 * 8) 8 = true := by decide +kernel

theorem kch2 : E1ESC.Kill.killRangeOK2b ns kcs H (2 * 8) 8 = true := by decide +kernel

theorem kch3 : E1ESC.Kill.killRangeOK2b ns kcs H (3 * 8) 8 = true := by decide +kernel

theorem kch4 : E1ESC.Kill.killRangeOK2b ns kcs H (4 * 8) 8 = true := by decide +kernel

theorem kch5 : E1ESC.Kill.killRangeOK2b ns kcs H (5 * 8) 8 = true := by decide +kernel

theorem kch6 : E1ESC.Kill.killRangeOK2b ns kcs H (6 * 8) 8 = true := by decide +kernel

theorem kch7 : E1ESC.Kill.killRangeOK2b ns kcs H (7 * 8) 8 = true := by decide +kernel

theorem kch8 : E1ESC.Kill.killRangeOK2b ns kcs H (8 * 8) 8 = true := by decide +kernel

theorem kch9 : E1ESC.Kill.killRangeOK2b ns kcs H (9 * 8) 8 = true := by decide +kernel

theorem kch10 : E1ESC.Kill.killRangeOK2b ns kcs H (10 * 8) 8 = true := by decide +kernel

theorem kch11 : E1ESC.Kill.killRangeOK2b ns kcs H (11 * 8) 8 = true := by decide +kernel

theorem kch12 : E1ESC.Kill.killRangeOK2b ns kcs H (12 * 8) 8 = true := by decide +kernel

theorem kch13 : E1ESC.Kill.killRangeOK2b ns kcs H (13 * 8) 8 = true := by decide +kernel

theorem kch14 : E1ESC.Kill.killRangeOK2b ns kcs H (14 * 8) 8 = true := by decide +kernel

theorem kch15 : E1ESC.Kill.killRangeOK2b ns kcs H (15 * 8) 8 = true := by decide +kernel

theorem kch16 : E1ESC.Kill.killRangeOK2b ns kcs H (16 * 8) 8 = true := by decide +kernel

theorem kch17 : E1ESC.Kill.killRangeOK2b ns kcs H (17 * 8) 8 = true := by decide +kernel

theorem kch18 : E1ESC.Kill.killRangeOK2b ns kcs H (18 * 8) 8 = true := by decide +kernel

theorem kch19 : E1ESC.Kill.killRangeOK2b ns kcs H (19 * 8) 8 = true := by decide +kernel

theorem kch20 : E1ESC.Kill.killRangeOK2b ns kcs H (20 * 8) 8 = true := by decide +kernel

theorem kch21 : E1ESC.Kill.killRangeOK2b ns kcs H (21 * 8) 8 = true := by decide +kernel

theorem kcs_len : ns.length ≤ 22 * 8 := by decide +kernel

theorem hkc : E1ESC.Kill.killAllOK2 ns kcs H = true := by
  refine E1ESC.Kill.killAllOK2_of_rangesB ns kcs H 8 22 kcs_len ?_
  intro j hj
  interval_cases j
  · exact kch0
  · exact kch1
  · exact kch2
  · exact kch3
  · exact kch4
  · exact kch5
  · exact kch6
  · exact kch7
  · exact kch8
  · exact kch9
  · exact kch10
  · exact kch11
  · exact kch12
  · exact kch13
  · exact kch14
  · exact kch15
  · exact kch16
  · exact kch17
  · exact kch18
  · exact kch19
  · exact kch20
  · exact kch21

end K45ESC.Box.AL000

#print axioms K45ESC.Box.AL000.hkc

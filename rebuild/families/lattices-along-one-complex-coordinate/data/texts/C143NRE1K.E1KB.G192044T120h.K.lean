import C143NRE1K.E1KB.G192044T120h.L
import E1K.BoxKillV5
import C143FoldLatM5V1

/-! # C143NRE1K.E1KB.G192044T120h.K (esc1Eh2, py/emit_boxK_v5.py): kill certificates (KillCert5) of Case-1E escape box G192044T120h, chart 3, 220 pieces,
lattice h = 9007199254740992 / 2^60, core 3/4 h; 28 chunks of 8; 4 heavy pieces proved row by row. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace C143NRE1K.E1KB.G192044T120h

open E1ESC.Quad (QT)
open E1ESC.Kill (LeafTag FoldRect)

noncomputable def kcs : List E1ESC.Kill.KillCert5 := [E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.sgrid2 (3 / 512 : ℚ) (63 / 32768 : ℚ) 8 8),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.sgrid2 (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.sgrid2 (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.sgrid2 (3 / 512 : ℚ) (63 / 32768 : ℚ) 8 8),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.kc5Dflt,
  E1ESC.Kill.kc5Dflt,
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.kc5Dflt,
  E1ESC.Kill.kc5Dflt,
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ))))),
  E1ESC.Kill.KillCert5.v4 (E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.v2 (E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.mono (3 / 512 : ℚ) (63 / 32768 : ℚ)))))]

def mex : List ℕ := [118, 119, 126, 127]

theorem mk118 : C143FoldLatM5.m5OK (C143ESC.Pack.decode (ns.getD 118 0)).d = true := by decide +kernel

theorem mk119 : C143FoldLatM5.m5OK (C143ESC.Pack.decode (ns.getD 119 0)).d = true := by decide +kernel

theorem mk126 : C143FoldLatM5.m5OK (C143ESC.Pack.decode (ns.getD 126 0)).d = true := by decide +kernel

theorem mk127 : C143FoldLatM5.m5OK (C143ESC.Pack.decode (ns.getD 127 0)).d = true := by decide +kernel

def kex : List ℕ := [85, 86, 99, 100]


theorem kpg85 : E1ESC.Kill.sgridGuard (C143ESC.Pack.decode (ns.getD 85 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 8 8 = true := by decide +kernel

theorem kpr85_0 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 85 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 8 8 0 = true := by decide +kernel

theorem kpr85_1 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 85 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 8 8 1 = true := by decide +kernel

theorem kpr85_2 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 85 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 8 8 2 = true := by decide +kernel

theorem kpr85_3 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 85 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 8 8 3 = true := by decide +kernel

theorem kpr85_4 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 85 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 8 8 4 = true := by decide +kernel

theorem kpr85_5 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 85 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 8 8 5 = true := by decide +kernel

theorem kpr85_6 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 85 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 8 8 6 = true := by decide +kernel

theorem kpr85_7 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 85 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 8 8 7 = true := by decide +kernel

theorem kp85 : E1ESC.Kill.killIdxOK5 ns kcs H 85 = true := by
  refine E1ESC.Kill.killIdxOK5_of_v4 ns kcs H 85 (E1ESC.Kill.KillCert4.sgrid2 (3 / 512 : ℚ) (63 / 32768 : ℚ) 8 8) (by rfl) ?_ (by decide +kernel)
  refine E1ESC.Kill.sgrid2OK_of_rows _ (3 / 512 : ℚ) (63 / 32768 : ℚ) 8 8 kpg85 ?_
  intro i hi
  interval_cases i
  · exact kpr85_0
  · exact kpr85_1
  · exact kpr85_2
  · exact kpr85_3
  · exact kpr85_4
  · exact kpr85_5
  · exact kpr85_6
  · exact kpr85_7

theorem kpg86 : E1ESC.Kill.sgridGuard (C143ESC.Pack.decode (ns.getD 86 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8 = true := by decide +kernel

theorem kpr86_0 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 86 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8 0 = true := by decide +kernel

theorem kpr86_1 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 86 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8 1 = true := by decide +kernel

theorem kpr86_2 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 86 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8 2 = true := by decide +kernel

theorem kpr86_3 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 86 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8 3 = true := by decide +kernel

theorem kpr86_4 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 86 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8 4 = true := by decide +kernel

theorem kpr86_5 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 86 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8 5 = true := by decide +kernel

theorem kpr86_6 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 86 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8 6 = true := by decide +kernel

theorem kpr86_7 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 86 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8 7 = true := by decide +kernel

theorem kpr86_8 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 86 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8 8 = true := by decide +kernel

theorem kpr86_9 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 86 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8 9 = true := by decide +kernel

theorem kpr86_10 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 86 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8 10 = true := by decide +kernel

theorem kpr86_11 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 86 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8 11 = true := by decide +kernel

theorem kpr86_12 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 86 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8 12 = true := by decide +kernel

theorem kpr86_13 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 86 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8 13 = true := by decide +kernel

theorem kpr86_14 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 86 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8 14 = true := by decide +kernel

theorem kpr86_15 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 86 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8 15 = true := by decide +kernel

theorem kp86 : E1ESC.Kill.killIdxOK5 ns kcs H 86 = true := by
  refine E1ESC.Kill.killIdxOK5_of_v4 ns kcs H 86 (E1ESC.Kill.KillCert4.sgrid2 (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8) (by rfl) ?_ (by decide +kernel)
  refine E1ESC.Kill.sgrid2OK_of_rows _ (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8 kpg86 ?_
  intro i hi
  interval_cases i
  · exact kpr86_0
  · exact kpr86_1
  · exact kpr86_2
  · exact kpr86_3
  · exact kpr86_4
  · exact kpr86_5
  · exact kpr86_6
  · exact kpr86_7
  · exact kpr86_8
  · exact kpr86_9
  · exact kpr86_10
  · exact kpr86_11
  · exact kpr86_12
  · exact kpr86_13
  · exact kpr86_14
  · exact kpr86_15

theorem kpg99 : E1ESC.Kill.sgridGuard (C143ESC.Pack.decode (ns.getD 99 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8 = true := by decide +kernel

theorem kpr99_0 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 99 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8 0 = true := by decide +kernel

theorem kpr99_1 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 99 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8 1 = true := by decide +kernel

theorem kpr99_2 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 99 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8 2 = true := by decide +kernel

theorem kpr99_3 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 99 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8 3 = true := by decide +kernel

theorem kpr99_4 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 99 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8 4 = true := by decide +kernel

theorem kpr99_5 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 99 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8 5 = true := by decide +kernel

theorem kpr99_6 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 99 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8 6 = true := by decide +kernel

theorem kpr99_7 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 99 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8 7 = true := by decide +kernel

theorem kpr99_8 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 99 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8 8 = true := by decide +kernel

theorem kpr99_9 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 99 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8 9 = true := by decide +kernel

theorem kpr99_10 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 99 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8 10 = true := by decide +kernel

theorem kpr99_11 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 99 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8 11 = true := by decide +kernel

theorem kpr99_12 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 99 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8 12 = true := by decide +kernel

theorem kpr99_13 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 99 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8 13 = true := by decide +kernel

theorem kpr99_14 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 99 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8 14 = true := by decide +kernel

theorem kpr99_15 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 99 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8 15 = true := by decide +kernel

theorem kp99 : E1ESC.Kill.killIdxOK5 ns kcs H 99 = true := by
  refine E1ESC.Kill.killIdxOK5_of_v4 ns kcs H 99 (E1ESC.Kill.KillCert4.sgrid2 (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8) (by rfl) ?_ (by decide +kernel)
  refine E1ESC.Kill.sgrid2OK_of_rows _ (3 / 512 : ℚ) (63 / 32768 : ℚ) 16 8 kpg99 ?_
  intro i hi
  interval_cases i
  · exact kpr99_0
  · exact kpr99_1
  · exact kpr99_2
  · exact kpr99_3
  · exact kpr99_4
  · exact kpr99_5
  · exact kpr99_6
  · exact kpr99_7
  · exact kpr99_8
  · exact kpr99_9
  · exact kpr99_10
  · exact kpr99_11
  · exact kpr99_12
  · exact kpr99_13
  · exact kpr99_14
  · exact kpr99_15

theorem kpg100 : E1ESC.Kill.sgridGuard (C143ESC.Pack.decode (ns.getD 100 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 8 8 = true := by decide +kernel

theorem kpr100_0 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 100 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 8 8 0 = true := by decide +kernel

theorem kpr100_1 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 100 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 8 8 1 = true := by decide +kernel

theorem kpr100_2 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 100 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 8 8 2 = true := by decide +kernel

theorem kpr100_3 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 100 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 8 8 3 = true := by decide +kernel

theorem kpr100_4 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 100 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 8 8 4 = true := by decide +kernel

theorem kpr100_5 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 100 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 8 8 5 = true := by decide +kernel

theorem kpr100_6 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 100 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 8 8 6 = true := by decide +kernel

theorem kpr100_7 : E1ESC.Kill.sgrid2Row (C143ESC.Pack.decode (ns.getD 100 0)).d (3 / 512 : ℚ) (63 / 32768 : ℚ) 8 8 7 = true := by decide +kernel

theorem kp100 : E1ESC.Kill.killIdxOK5 ns kcs H 100 = true := by
  refine E1ESC.Kill.killIdxOK5_of_v4 ns kcs H 100 (E1ESC.Kill.KillCert4.sgrid2 (3 / 512 : ℚ) (63 / 32768 : ℚ) 8 8) (by rfl) ?_ (by decide +kernel)
  refine E1ESC.Kill.sgrid2OK_of_rows _ (3 / 512 : ℚ) (63 / 32768 : ℚ) 8 8 kpg100 ?_
  intro i hi
  interval_cases i
  · exact kpr100_0
  · exact kpr100_1
  · exact kpr100_2
  · exact kpr100_3
  · exact kpr100_4
  · exact kpr100_5
  · exact kpr100_6
  · exact kpr100_7

theorem kch0 : E1ESC.Kill.killRangeOK5x ns kcs H (0 * 8) 8 (kex ++ mex) = true := by decide +kernel

theorem kch1 : E1ESC.Kill.killRangeOK5x ns kcs H (1 * 8) 8 (kex ++ mex) = true := by decide +kernel

theorem kch2 : E1ESC.Kill.killRangeOK5x ns kcs H (2 * 8) 8 (kex ++ mex) = true := by decide +kernel

theorem kch3 : E1ESC.Kill.killRangeOK5x ns kcs H (3 * 8) 8 (kex ++ mex) = true := by decide +kernel

theorem kch4 : E1ESC.Kill.killRangeOK5x ns kcs H (4 * 8) 8 (kex ++ mex) = true := by decide +kernel

theorem kch5 : E1ESC.Kill.killRangeOK5x ns kcs H (5 * 8) 8 (kex ++ mex) = true := by decide +kernel

theorem kch6 : E1ESC.Kill.killRangeOK5x ns kcs H (6 * 8) 8 (kex ++ mex) = true := by decide +kernel

theorem kch7 : E1ESC.Kill.killRangeOK5x ns kcs H (7 * 8) 8 (kex ++ mex) = true := by decide +kernel

theorem kch8 : E1ESC.Kill.killRangeOK5x ns kcs H (8 * 8) 8 (kex ++ mex) = true := by decide +kernel

theorem kch9 : E1ESC.Kill.killRangeOK5x ns kcs H (9 * 8) 8 (kex ++ mex) = true := by decide +kernel

theorem kch10 : E1ESC.Kill.killRangeOK5x ns kcs H (10 * 8) 8 (kex ++ mex) = true := by decide +kernel

theorem kch11 : E1ESC.Kill.killRangeOK5x ns kcs H (11 * 8) 8 (kex ++ mex) = true := by decide +kernel

theorem kch12 : E1ESC.Kill.killRangeOK5x ns kcs H (12 * 8) 8 (kex ++ mex) = true := by decide +kernel

theorem kch13 : E1ESC.Kill.killRangeOK5x ns kcs H (13 * 8) 8 (kex ++ mex) = true := by decide +kernel

theorem kch14 : E1ESC.Kill.killRangeOK5x ns kcs H (14 * 8) 8 (kex ++ mex) = true := by decide +kernel

theorem kch15 : E1ESC.Kill.killRangeOK5x ns kcs H (15 * 8) 8 (kex ++ mex) = true := by decide +kernel

theorem kch16 : E1ESC.Kill.killRangeOK5x ns kcs H (16 * 8) 8 (kex ++ mex) = true := by decide +kernel

theorem kch17 : E1ESC.Kill.killRangeOK5x ns kcs H (17 * 8) 8 (kex ++ mex) = true := by decide +kernel

theorem kch18 : E1ESC.Kill.killRangeOK5x ns kcs H (18 * 8) 8 (kex ++ mex) = true := by decide +kernel

theorem kch19 : E1ESC.Kill.killRangeOK5x ns kcs H (19 * 8) 8 (kex ++ mex) = true := by decide +kernel

theorem kch20 : E1ESC.Kill.killRangeOK5x ns kcs H (20 * 8) 8 (kex ++ mex) = true := by decide +kernel

theorem kch21 : E1ESC.Kill.killRangeOK5x ns kcs H (21 * 8) 8 (kex ++ mex) = true := by decide +kernel

theorem kch22 : E1ESC.Kill.killRangeOK5x ns kcs H (22 * 8) 8 (kex ++ mex) = true := by decide +kernel

theorem kch23 : E1ESC.Kill.killRangeOK5x ns kcs H (23 * 8) 8 (kex ++ mex) = true := by decide +kernel

theorem kch24 : E1ESC.Kill.killRangeOK5x ns kcs H (24 * 8) 8 (kex ++ mex) = true := by decide +kernel

theorem kch25 : E1ESC.Kill.killRangeOK5x ns kcs H (25 * 8) 8 (kex ++ mex) = true := by decide +kernel

theorem kch26 : E1ESC.Kill.killRangeOK5x ns kcs H (26 * 8) 8 (kex ++ mex) = true := by decide +kernel

theorem kch27 : E1ESC.Kill.killRangeOK5x ns kcs H (27 * 8) 8 (kex ++ mex) = true := by decide +kernel

theorem kcs_len : ns.length ≤ 28 * 8 := by decide +kernel

theorem hkm : ∀ i < ns.length, mex.contains i = true ∨ E1ESC.Kill.killIdxOK5 ns kcs H i = true := by
  refine C143FoldLatM5.idx_of_rangesX ns kcs H 8 28 kex mex kcs_len ?_ ?_
  · intro j hj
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
    · exact kch22
    · exact kch23
    · exact kch24
    · exact kch25
    · exact kch26
    · exact kch27
  · intro i hi
    rcases List.mem_cons.mp hi with h | hi
    · subst h; exact kp85
    rcases List.mem_cons.mp hi with h | hi
    · subst h; exact kp86
    rcases List.mem_cons.mp hi with h | hi
    · subst h; exact kp99
    rcases List.mem_cons.mp hi with h | hi
    · subst h; exact kp100
    simp at hi

theorem hmx : ∀ i ∈ mex, C143FoldLatM5.m5OK (C143ESC.Pack.decode (ns.getD i 0)).d = true := by
  intro i hi
  rcases List.mem_cons.mp hi with h | hi
  · subst h; exact mk118
  rcases List.mem_cons.mp hi with h | hi
  · subst h; exact mk119
  rcases List.mem_cons.mp hi with h | hi
  · subst h; exact mk126
  rcases List.mem_cons.mp hi with h | hi
  · subst h; exact mk127
  simp at hi

end C143NRE1K.E1KB.G192044T120h

#print axioms C143NRE1K.E1KB.G192044T120h.hkm
#print axioms C143NRE1K.E1KB.G192044T120h.hmx

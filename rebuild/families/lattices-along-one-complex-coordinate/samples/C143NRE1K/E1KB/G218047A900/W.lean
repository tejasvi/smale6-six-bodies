import C143NRE1K.E1KB.G218047A900.A2
import C143NRE1K.E1KB.G218047A900.K
import E1K.KillE2V5

/-!
# C143NRE1K.E1KB.G218047A900.W (c143nrE1K1, form of c143nrLem1): the four tube facts of the CHART-2 escape set of box of C143NRE1K.E1KB.G218047A900

`fourW : Four (boxSet m2c h2 m3c h3) (escTube chartE2 .. (boxPs ns H))` = esc1Eh2's `E1ESC.Kill.box_four_kill5E2` on the premises of
`A2` (hall / hlat / hslab / hrt, esc1E1 chart-2 emitter) and the kill certificates of `K` (kcs / hkc, esc1Eh2 emit_boxK_v5).
Standard axioms only.
-/

set_option autoImplicit false
set_option maxHeartbeats 0

namespace C143NRE1K.E1KB.G218047A900.W

open C143NRE1K.E1KB.G218047A900
open Smale6AllMasses.C143NonReal.FastArithSound (scaleR)
open Smale6AllMasses.C143NonReal.TM2Sound (boxSet)

theorem fourW : Smale6AllMasses.C143NonReal.CollarC.TreeG.Four (boxSet m2c h2 m3c h3)
    (E1ESC.TubeG.escTube E1ESC.Charts.chartE2 (((m2c - h2 : Int) : Real) / scaleR) (((m2c + h2 : Int) : Real) / scaleR)
      (((m3c - h3 : Int) : Real) / scaleR) (((m3c + h3 : Int) : Real) / scaleR) (E1ESC.PackE3.boxPs ns H)) :=
  E1ESC.Kill.box_four_kill5E2 m2c h2 m3c h3 ns wit H 7 kcs hall hlat hslab hrt hkc

end C143NRE1K.E1KB.G218047A900.W

#print axioms C143NRE1K.E1KB.G218047A900.W.fourW

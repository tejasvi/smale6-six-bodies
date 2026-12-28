import K45ESC.Box.KE135.A2
import K45ESC.Box.KE135.K
import E1K.BoxKillV2
import E1ESCA.BoxE3V1

/-! # K45ESC.Box.KE135.F (k45esc1, py/emit_boxF_k45_v1.py): eps- Lim1E escape box KE135 of the K45 zone (c143onrD corner), chart 3,
esc1E1 E1ESC pipeline. `fourW`: the escape set's four tube facts (closed, finite saturated fibres, relative openness,
KillPred) over the mass box, with ZERO hypotheses. Box Ints m2c 72620543991349248 h2 562949953421312 m3c 9152796498591744 h3 329144818728960 (2^-60), 176 pieces, lattice h = 9007199254740992 / 2^60. -/

set_option autoImplicit false
set_option Elab.async false

namespace K45ESC.Box.KE135.F

open K45ESC.Box.KE135
open Smale6AllMasses.C143NonReal.TM2Sound (boxSet)
open Smale6AllMasses.C143NonReal.FastArithSound (scaleR)
open Smale6AllMasses.C143NonReal.CollarC.TreeG (Four)

/-- **the escape set of box KE135**: four tube facts, no hypotheses -/
theorem fourW : Four (boxSet m2c h2 m3c h3) (E1ESC.GlueE3.escTubeE3 (((m2c - h2 : Int) : Real) / scaleR) (((m2c + h2 : Int) : Real) / scaleR) (((m3c - h3 : Int) : Real) / scaleR) (((m3c + h3 : Int) : Real) / scaleR) (E1ESC.PackE3.boxPs ns H)) :=
  E1ESC.Kill.box_four_kill2 m2c h2 m3c h3 ns wit H 7 kcs hall hlat hslab hrt hkc
    (E1ESC.BoxE3.hfin_box m2c h2 m3c h3 ns wit H 7 hall hlat hslab hrt)

end K45ESC.Box.KE135.F

#print axioms K45ESC.Box.KE135.F.fourW

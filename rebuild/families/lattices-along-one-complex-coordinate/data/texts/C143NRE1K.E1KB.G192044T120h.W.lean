import C143NRE1K.E1KB.G192044T120h.A2
import C143NRE1K.E1KB.G192044T120h.K
import E1ESCA.FinalV5
import C143FoldLatM5V1

/-!
# C143NRE1K.E1KB.G192044T120h.W (esc1Eh2, py/tb_emit_v1.py = esc1E1 e3_emit_W4_v1 template with kill v5, trees-free; c143foldCC1: mixed kill with the fifth mass)
Sub-box G192044T120h of escape box G192044T120h (lattice lat3.json, chart 3, h = 9007199254740992 / 2^60, 220 pieces), kill v5.
`fourW` (Four of the escape tube) and `escSetFacts` (S41 escape-set facts), both with ZERO hypotheses.
-/

set_option autoImplicit false
set_option Elab.async false

namespace C143NRE1K.E1KB.G192044T120h.W

open C143NRE1K.E1KB.G192044T120h
open L8B.Persist
open Smale6AllMasses.C143NonReal.T0PersistBridge
open Smale6AllMasses.C143NonReal.T0TubeCert
open Smale6AllMasses.C143NonReal.TM2Sound (boxSet fullBoxTube symClose)
open Smale6AllMasses.C143NonReal.FastArithSound (scaleR)
open Smale6AllMasses.C143NonReal.CollarC.TreeG (Four)

/-- the escape set's four tube facts: no hypotheses -/
theorem fourW : Four (boxSet m2c h2 m3c h3) (E1ESC.GlueE3.escTubeE3 (((m2c - h2 : Int) : Real) / scaleR) (((m2c + h2 : Int) : Real) / scaleR) (((m3c - h3 : Int) : Real) / scaleR) (((m3c + h3 : Int) : Real) / scaleR) (E1ESC.PackE3.boxPs ns H)) :=
  C143FoldLatM5.box_four_m5 m2c h2 m3c h3 ns wit H 7 kcs mex (by decide +kernel) (by decide +kernel) hall hlat hslab hrt hkm hmx
    (E1ESC.BoxE3.hfin_box m2c h2 m3c h3 ns wit H 7 hall hlat hslab hrt)

/-- escape-set facts (c143tm2h S41 input): no hypotheses -/
theorem escSetFacts : Smale6AllMasses.C143NonReal.TM2Sound.tm2h_EscSetFacts (((m2c - h2 : Int) : Real) / scaleR) (((m2c + h2 : Int) : Real) / scaleR) (((m3c - h3 : Int) : Real) / scaleR) (((m3c + h3 : Int) : Real) / scaleR) (E1ESC.GlueE3.escTubeE3 (((m2c - h2 : Int) : Real) / scaleR) (((m2c + h2 : Int) : Real) / scaleR) (((m3c - h3 : Int) : Real) / scaleR) (((m3c + h3 : Int) : Real) / scaleR) (E1ESC.PackE3.boxPs ns H)) :=
  C143FoldLatM5.escSetFacts_m5 m2c h2 m3c h3 ns wit H 7 kcs mex (by decide +kernel) (by decide +kernel) hall hlat hslab hrt hkm hmx

end C143NRE1K.E1KB.G192044T120h.W

#print axioms C143NRE1K.E1KB.G192044T120h.W.fourW
#print axioms C143NRE1K.E1KB.G192044T120h.W.escSetFacts

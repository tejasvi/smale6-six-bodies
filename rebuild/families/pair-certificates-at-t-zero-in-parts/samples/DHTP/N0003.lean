import TPKS.M0003
import TPKC.CastV1
import DHTP.TP07
import P2T0C.Tip15EasyV2

set_option autoImplicit false
set_option linter.all false
set_option exponentiation.threshold 5000
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-! # DHTP.N0003 (dHomog1 after tipCen2, input 3, hD, pairs at the t = 0 corner): the pair certificate W0AB.T0K.R142L1934.c1 without hypothesis; the boxes at the corner point are the theorems P2T0C.Tip15EasyV2.tp06, DHTP.TP07.so6 (DHTP: dHomog1, P2T0C: Parallel2). Standard axioms only. -/

namespace DHTP.N0003

theorem h0 : TPKS.P0007.CorS0 :=
  TPKC.so6_cast (@P2T0C.Tip15EasyV2.tp06 (WDL1.mkBoxW 0 0 0 0 0 0) ([] : List HDP1.KL2.DB)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem h1 : TPKS.P0007.CorN0 :=
  TPKC.so6_cast DHTP.TP07.so6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

open U0AN U0AN.G F2NG HDP1 RTKC RTHD1 HDFIN MixTMKits5 FLW494 HCLR HA1.GK HA1.GK.TM2 RT0A.P384

theorem kp0 (hEq : GBRest.EdgeClosed GBRest.EqCubesReg) (T : C143L1.LBox) (Rg : ℝ → ℝ → ℝ → Prop) : InKW .two (HDP1.certSet HDP1.Ch.m1k0.ch K10 K5 K8 W0AB.T0K.R142L1934.c1_pc W0AB.T0K.R142L1934.c1_h W0AB.T0K.R142L1934.c1_rR W0AB.T0K.R142L1934.c1_rI W0AB.T0K.R142L1934.c1_X T Rg) :=
  TPKS.M0003.kpc hEq h0 h1 T Rg

end DHTP.N0003

#print axioms DHTP.N0003.kp0

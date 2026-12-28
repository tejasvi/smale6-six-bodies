import RCF2.F2FLinkV1
import RCF2.F2FRecPV1
import HVRKB.Prod.RTRL37.M0

set_option maxRecDepth 100000

/-! # companion of `HVRKB.Prod.RTRL37.M0` (rcF2 f2f_companion_v4): per-record F2Face kills (modulus f2fChk, else phase f2fChkP)
and heavy rK-band kills (rK in [19, 256]) from the module's stage-1 hulls (namespace-qualified names). -/

namespace RCF2.F2FC.HVRKB_Prod_RTRL37_M0

open HA1.GK HA1.GK.TM2 L8B.F1.Iv MinkALeaf HVRK.HC HVRK.TS HVRK.R5C

theorem f2fOK_HVRK_Prod_RTRL37_G0_hlP : RCF2.F2FH.f2fChk HVRK.Prod.RTRL37.G0.hlP = true := by decide +kernel

theorem f2f_HVRK_Prod_RTRL37_G0_0 : RG.RestBoxKillAll (RCF2.F2FR.F2FRecBox false (dL HVRK.Prod.RTRL37.G0.recP_0 false false) ∩ RCF2.F2F.F2FHBox (1 / 20) 2 (10 ^ 4)) :=
  RCF2.F2FR.f2fRec_kill JK2KG.R5gV1.rootProg HVRK.R5B.bridge_R5gV1 false _ HVRK.Prod.RTRL37.G0.hlP (590295810358705651712) (1208925819614629174706176) (1208925819614629174706176) (by decide) (by decide) (by decide)
    HVRK.Prod.RTRL37.G0.trC_0 HVRK.Prod.RTRL37.G0.cells_0 HVRK.Prod.RTRL37.G0.hcells_0 HVRK.Prod.RTRL37.G0.cellsOK_0 f2fOK_HVRK_Prod_RTRL37_G0_hlP

theorem hvOK_HVRK_Prod_RTRL37_G0_hlP_b0 : RCF2.F2FH.hvChk HVRK.Prod.RTRL37.G0.hlP 19 32 4 199 10000 = true := by decide +kernel

theorem hv_HVRK_Prod_RTRL37_G0_0_b0 : RG.RestBoxKillAll (RCF2.F2FR.F2FRecBox false (dL HVRK.Prod.RTRL37.G0.recP_0 false false) ∩
    RCF2.F2F.HvBandBox ((19 : Int) : ℝ) ((32 : Int) : ℝ) ((10000 : Int) : ℝ)) :=
  RCF2.F2FR.hvRec_kill JK2KG.R5gV1.rootProg HVRK.R5B.bridge_R5gV1 false _ HVRK.Prod.RTRL37.G0.hlP (590295810358705651712) (1208925819614629174706176) (1208925819614629174706176) (by decide) (by decide) (by decide)
    HVRK.Prod.RTRL37.G0.trC_0 HVRK.Prod.RTRL37.G0.cells_0 HVRK.Prod.RTRL37.G0.hcells_0 HVRK.Prod.RTRL37.G0.cellsOK_0 19 32 4 199 10000 hvOK_HVRK_Prod_RTRL37_G0_hlP_b0

theorem hvOK_HVRK_Prod_RTRL37_G0_hlP_b1 : RCF2.F2FH.hvChk HVRK.Prod.RTRL37.G0.hlP 32 64 5 537 10000 = true := by decide +kernel

theorem hv_HVRK_Prod_RTRL37_G0_0_b1 : RG.RestBoxKillAll (RCF2.F2FR.F2FRecBox false (dL HVRK.Prod.RTRL37.G0.recP_0 false false) ∩
    RCF2.F2F.HvBandBox ((32 : Int) : ℝ) ((64 : Int) : ℝ) ((10000 : Int) : ℝ)) :=
  RCF2.F2FR.hvRec_kill JK2KG.R5gV1.rootProg HVRK.R5B.bridge_R5gV1 false _ HVRK.Prod.RTRL37.G0.hlP (590295810358705651712) (1208925819614629174706176) (1208925819614629174706176) (by decide) (by decide) (by decide)
    HVRK.Prod.RTRL37.G0.trC_0 HVRK.Prod.RTRL37.G0.cells_0 HVRK.Prod.RTRL37.G0.hcells_0 HVRK.Prod.RTRL37.G0.cellsOK_0 32 64 5 537 10000 hvOK_HVRK_Prod_RTRL37_G0_hlP_b1

theorem hvOK_HVRK_Prod_RTRL37_G0_hlP_b2 : RCF2.F2FH.hvChk HVRK.Prod.RTRL37.G0.hlP 64 128 8 1483 10000 = true := by decide +kernel

theorem hv_HVRK_Prod_RTRL37_G0_0_b2 : RG.RestBoxKillAll (RCF2.F2FR.F2FRecBox false (dL HVRK.Prod.RTRL37.G0.recP_0 false false) ∩
    RCF2.F2F.HvBandBox ((64 : Int) : ℝ) ((128 : Int) : ℝ) ((10000 : Int) : ℝ)) :=
  RCF2.F2FR.hvRec_kill JK2KG.R5gV1.rootProg HVRK.R5B.bridge_R5gV1 false _ HVRK.Prod.RTRL37.G0.hlP (590295810358705651712) (1208925819614629174706176) (1208925819614629174706176) (by decide) (by decide) (by decide)
    HVRK.Prod.RTRL37.G0.trC_0 HVRK.Prod.RTRL37.G0.cells_0 HVRK.Prod.RTRL37.G0.hcells_0 HVRK.Prod.RTRL37.G0.cellsOK_0 64 128 8 1483 10000 hvOK_HVRK_Prod_RTRL37_G0_hlP_b2

theorem hvOK_HVRK_Prod_RTRL37_G0_hlP_b3 : RCF2.F2FH.hvChk HVRK.Prod.RTRL37.G0.hlP 128 256 11 4145 10000 = true := by decide +kernel

theorem hv_HVRK_Prod_RTRL37_G0_0_b3 : RG.RestBoxKillAll (RCF2.F2FR.F2FRecBox false (dL HVRK.Prod.RTRL37.G0.recP_0 false false) ∩
    RCF2.F2F.HvBandBox ((128 : Int) : ℝ) ((256 : Int) : ℝ) ((10000 : Int) : ℝ)) :=
  RCF2.F2FR.hvRec_kill JK2KG.R5gV1.rootProg HVRK.R5B.bridge_R5gV1 false _ HVRK.Prod.RTRL37.G0.hlP (590295810358705651712) (1208925819614629174706176) (1208925819614629174706176) (by decide) (by decide) (by decide)
    HVRK.Prod.RTRL37.G0.trC_0 HVRK.Prod.RTRL37.G0.cells_0 HVRK.Prod.RTRL37.G0.hcells_0 HVRK.Prod.RTRL37.G0.cellsOK_0 128 256 11 4145 10000 hvOK_HVRK_Prod_RTRL37_G0_hlP_b3

end RCF2.F2FC.HVRKB_Prod_RTRL37_M0

#print axioms RCF2.F2FC.HVRKB_Prod_RTRL37_M0.f2f_HVRK_Prod_RTRL37_G0_0
#print axioms RCF2.F2FC.HVRKB_Prod_RTRL37_M0.hv_HVRK_Prod_RTRL37_G0_0_b0
#print axioms RCF2.F2FC.HVRKB_Prod_RTRL37_M0.hv_HVRK_Prod_RTRL37_G0_0_b1
#print axioms RCF2.F2FC.HVRKB_Prod_RTRL37_M0.hv_HVRK_Prod_RTRL37_G0_0_b2
#print axioms RCF2.F2FC.HVRKB_Prod_RTRL37_M0.hv_HVRK_Prod_RTRL37_G0_0_b3

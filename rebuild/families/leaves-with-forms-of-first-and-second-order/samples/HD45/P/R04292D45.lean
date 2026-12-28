import HD45.RayCoverV1
import HD45.EndCloseD45V3
import HD45.P.R04292Ref0
import HD45.RAYK.R04292
import HD45.AT.R04292L010
import HD45.ZQ.R04292L010

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace HD45.P.R04292D45

open RG RG.Eng CNT.AT CNT.LK CNT.EC CNT.AF2.LQN HD45.ECD EBSV1.CNSign

def scrB : ScrBox := ⟨16777216, 142063163, 142240854, -994388, -989426, -69150915, -69064117⟩
theorem scrB_ok : scrB.okL := by decide

theorem o0 : MPBR.OwnRec.ownRecB (HD45.P.R04292S0.Ck 0) HD45.RAYK.R04292.L000.recP = true := by decide +kernel
theorem g0 : (HD45.P.R04292S0.Ck 0).huge = true := by decide +kernel
theorem k0 : RG.RestBoxKillAll (FCC2A0DT.NG.d45SetW (GBCore.certSet (HD45.P.R04292S0.Ck 0) false)) :=
  HD45.RayD.hD_of_killZ0_own _ HD45.RAYK.R04292.L000.recP false (by first | rfl | decide +kernel) o0 (fun hT B0 h01 Rg => HD45.RAYK.R04292.L000.killZ0 _ hT g0 B0 h01 Rg)
theorem o1 : MPBR.OwnRec.ownRecB (HD45.P.R04292S0.Ck 1) HD45.RAYK.R04292.L001.recP = true := by decide +kernel
theorem g1 : (HD45.P.R04292S0.Ck 1).huge = true := by decide +kernel
theorem k1 : RG.RestBoxKillAll (FCC2A0DT.NG.d45SetW (GBCore.certSet (HD45.P.R04292S0.Ck 1) false)) :=
  HD45.RayD.hD_of_killZ0_own _ HD45.RAYK.R04292.L001.recP false (by first | rfl | decide +kernel) o1 (fun hT B0 h01 Rg => HD45.RAYK.R04292.L001.killZ0 _ hT g1 B0 h01 Rg)
theorem o2 : MPBR.OwnRec.ownRecB (HD45.P.R04292S0.Ck 2) HD45.RAYK.R04292.L002.recP = true := by decide +kernel
theorem g2 : (HD45.P.R04292S0.Ck 2).huge = true := by decide +kernel
theorem k2 : RG.RestBoxKillAll (FCC2A0DT.NG.d45SetW (GBCore.certSet (HD45.P.R04292S0.Ck 2) false)) :=
  HD45.RayD.hD_of_killZ0_own _ HD45.RAYK.R04292.L002.recP false (by first | rfl | decide +kernel) o2 (fun hT B0 h01 Rg => HD45.RAYK.R04292.L002.killZ0 _ hT g2 B0 h01 Rg)
theorem o3 : MPBR.OwnRec.ownRecB (HD45.P.R04292S0.Ck 3) HD45.RAYK.R04292.L003.recP = true := by decide +kernel
theorem g3 : (HD45.P.R04292S0.Ck 3).huge = true := by decide +kernel
theorem k3 : RG.RestBoxKillAll (FCC2A0DT.NG.d45SetW (GBCore.certSet (HD45.P.R04292S0.Ck 3) false)) :=
  HD45.RayD.hD_of_killZ0_own _ HD45.RAYK.R04292.L003.recP false (by first | rfl | decide +kernel) o3 (fun hT B0 h01 Rg => HD45.RAYK.R04292.L003.killZ0 _ hT g3 B0 h01 Rg)
theorem o4 : MPBR.OwnRec.ownRecB (HD45.P.R04292S0.Ck 4) HD45.RAYK.R04292.L004.recP = true := by decide +kernel
theorem g4 : (HD45.P.R04292S0.Ck 4).huge = true := by decide +kernel
theorem k4 : RG.RestBoxKillAll (FCC2A0DT.NG.d45SetW (GBCore.certSet (HD45.P.R04292S0.Ck 4) false)) :=
  HD45.RayD.hD_of_killZ0_own _ HD45.RAYK.R04292.L004.recP false (by first | rfl | decide +kernel) o4 (fun hT B0 h01 Rg => HD45.RAYK.R04292.L004.killZ0 _ hT g4 B0 h01 Rg)
theorem o5 : MPBR.OwnRec.ownRecB (HD45.P.R04292S0.Ck 5) HD45.RAYK.R04292.L005.recP = true := by decide +kernel
theorem g5 : (HD45.P.R04292S0.Ck 5).huge = true := by decide +kernel
theorem k5 : RG.RestBoxKillAll (FCC2A0DT.NG.d45SetW (GBCore.certSet (HD45.P.R04292S0.Ck 5) false)) :=
  HD45.RayD.hD_of_killZ0_own _ HD45.RAYK.R04292.L005.recP false (by first | rfl | decide +kernel) o5 (fun hT B0 h01 Rg => HD45.RAYK.R04292.L005.killZ0 _ hT g5 B0 h01 Rg)
theorem o6 : MPBR.OwnRec.ownRecB (HD45.P.R04292S0.Ck 6) HD45.RAYK.R04292.L006.recP = true := by decide +kernel
theorem g6 : (HD45.P.R04292S0.Ck 6).huge = true := by decide +kernel
theorem k6 : RG.RestBoxKillAll (FCC2A0DT.NG.d45SetW (GBCore.certSet (HD45.P.R04292S0.Ck 6) false)) :=
  HD45.RayD.hD_of_killZ0_own _ HD45.RAYK.R04292.L006.recP false (by first | rfl | decide +kernel) o6 (fun hT B0 h01 Rg => HD45.RAYK.R04292.L006.killZ0 _ hT g6 B0 h01 Rg)
theorem o7 : MPBR.OwnRec.ownRecB (HD45.P.R04292S0.Ck 7) HD45.RAYK.R04292.L007.recP = true := by decide +kernel
theorem g7 : (HD45.P.R04292S0.Ck 7).huge = true := by decide +kernel
theorem k7 : RG.RestBoxKillAll (FCC2A0DT.NG.d45SetW (GBCore.certSet (HD45.P.R04292S0.Ck 7) false)) :=
  HD45.RayD.hD_of_killZ0_own _ HD45.RAYK.R04292.L007.recP false (by first | rfl | decide +kernel) o7 (fun hT B0 h01 Rg => HD45.RAYK.R04292.L007.killZ0 _ hT g7 B0 h01 Rg)
theorem o8 : MPBR.OwnRec.ownRecB (HD45.P.R04292S0.Ck 8) HD45.RAYK.R04292.L008.recP = true := by decide +kernel
theorem g8 : (HD45.P.R04292S0.Ck 8).huge = true := by decide +kernel
theorem k8 : RG.RestBoxKillAll (FCC2A0DT.NG.d45SetW (GBCore.certSet (HD45.P.R04292S0.Ck 8) false)) :=
  HD45.RayD.hD_of_killZ0_own _ HD45.RAYK.R04292.L008.recP false (by first | rfl | decide +kernel) o8 (fun hT B0 h01 Rg => HD45.RAYK.R04292.L008.killZ0 _ hT g8 B0 h01 Rg)
theorem o9 : MPBR.OwnRec.ownRecB (HD45.P.R04292S0.Ck 9) HD45.RAYK.R04292.L009.recP = true := by decide +kernel
theorem g9 : (HD45.P.R04292S0.Ck 9).huge = true := by decide +kernel
theorem k9 : RG.RestBoxKillAll (FCC2A0DT.NG.d45SetW (GBCore.certSet (HD45.P.R04292S0.Ck 9) false)) :=
  HD45.RayD.hD_of_killZ0_own _ HD45.RAYK.R04292.L009.recP false (by first | rfl | decide +kernel) o9 (fun hT B0 h01 Rg => HD45.RAYK.R04292.L009.killZ0 _ hT g9 B0 h01 Rg)
theorem s10 : scrBoxCertOK (HD45.P.R04292S0.Ck 10) scrB = true := by decide +kernel
theorem k10 : RG.RestBoxKillAll (FCC2A0DT.NG.d45SetW (GBCore.certSet (HD45.P.R04292S0.Ck 10) false)) :=
  d45_of_cert_H (P := (HD45.P.R04292S0.Ck 10)) rfl (by decide +kernel) HD45.AT.R04292L010.atoms
    ⟨HD45.ZQ.R04292L010.leafS0, HD45.ZQ.R04292L010.leafS1, HD45.ZQ.R04292L010.leafS2, HD45.ZQ.R04292L010.leafS3⟩ scrB_ok s10
theorem o11 : MPBR.OwnRec.ownRecB (HD45.P.R04292S0.Ck 11) HD45.RAYK.R04292.L011.recP = true := by decide +kernel
theorem g11 : (HD45.P.R04292S0.Ck 11).huge = true := by decide +kernel
theorem k11 : RG.RestBoxKillAll (FCC2A0DT.NG.d45SetW (GBCore.certSet (HD45.P.R04292S0.Ck 11) false)) :=
  HD45.RayD.hD_of_killZ0_own _ HD45.RAYK.R04292.L011.recP false (by first | rfl | decide +kernel) o11 (fun hT B0 h01 Rg => HD45.RAYK.R04292.L011.killZ0 _ hT g11 B0 h01 Rg)
theorem o12 : MPBR.OwnRec.ownRecB (HD45.P.R04292S0.Ck 12) HD45.RAYK.R04292.L012.recP = true := by decide +kernel
theorem g12 : (HD45.P.R04292S0.Ck 12).huge = true := by decide +kernel
theorem k12 : RG.RestBoxKillAll (FCC2A0DT.NG.d45SetW (GBCore.certSet (HD45.P.R04292S0.Ck 12) false)) :=
  HD45.RayD.hD_of_killZ0_own _ HD45.RAYK.R04292.L012.recP false (by first | rfl | decide +kernel) o12 (fun hT B0 h01 Rg => HD45.RAYK.R04292.L012.killZ0 _ hT g12 B0 h01 Rg)
theorem o13 : MPBR.OwnRec.ownRecB (HD45.P.R04292S0.Ck 13) HD45.RAYK.R04292.L013.recP = true := by decide +kernel
theorem g13 : (HD45.P.R04292S0.Ck 13).huge = true := by decide +kernel
theorem k13 : RG.RestBoxKillAll (FCC2A0DT.NG.d45SetW (GBCore.certSet (HD45.P.R04292S0.Ck 13) false)) :=
  HD45.RayD.hD_of_killZ0_own _ HD45.RAYK.R04292.L013.recP false (by first | rfl | decide +kernel) o13 (fun hT B0 h01 Rg => HD45.RAYK.R04292.L013.killZ0 _ hT g13 B0 h01 Rg)
theorem o14 : MPBR.OwnRec.ownRecB (HD45.P.R04292S0.Ck 14) HD45.RAYK.R04292.L014.recP = true := by decide +kernel
theorem g14 : (HD45.P.R04292S0.Ck 14).huge = true := by decide +kernel
theorem k14 : RG.RestBoxKillAll (FCC2A0DT.NG.d45SetW (GBCore.certSet (HD45.P.R04292S0.Ck 14) false)) :=
  HD45.RayD.hD_of_killZ0_own _ HD45.RAYK.R04292.L014.recP false (by first | rfl | decide +kernel) o14 (fun hT B0 h01 Rg => HD45.RAYK.R04292.L014.killZ0 _ hT g14 B0 h01 Rg)
theorem o15 : MPBR.OwnRec.ownRecB (HD45.P.R04292S0.Ck 15) HD45.RAYK.R04292.L015.recP = true := by decide +kernel
theorem g15 : (HD45.P.R04292S0.Ck 15).huge = true := by decide +kernel
theorem k15 : RG.RestBoxKillAll (FCC2A0DT.NG.d45SetW (GBCore.certSet (HD45.P.R04292S0.Ck 15) false)) :=
  HD45.RayD.hD_of_killZ0_own _ HD45.RAYK.R04292.L015.recP false (by first | rfl | decide +kernel) o15 (fun hT B0 h01 Rg => HD45.RAYK.R04292.L015.killZ0 _ hT g15 B0 h01 Rg)

theorem hk : ∀ i < 16, RG.RestBoxKillAll (FCC2A0DT.NG.d45SetW (GBCore.certSet (HD45.P.R04292S0.Ck i) false)) := by
  intro i hi
  interval_cases i
  · exact k0
  · exact k1
  · exact k2
  · exact k3
  · exact k4
  · exact k5
  · exact k6
  · exact k7
  · exact k8
  · exact k9
  · exact k10
  · exact k11
  · exact k12
  · exact k13
  · exact k14
  · exact k15

theorem hD : RG.RestBoxKillAll (FCC2A0DT.NG.d45SetW (GBCore.certSet (TM2GKH.ProdC10.i3fe_c53_53_b0_r69x69_c_k0.Ck 237) false)) :=
  HD45.RayCover.hD_of_cover (P := HD45.P.R04292Ref0.P) (W := HD45.P.R04292S0.Ck) false (fun hm hz hr => HD45.P.R04292Ref0.cover hm hz hr) hk

end HD45.P.R04292D45

#print axioms HD45.P.R04292D45.hD

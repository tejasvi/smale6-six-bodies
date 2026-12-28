import CFDH.SZHV1
import CFX23.JoinV1
import SWXC.CentreV2
import SMJ.FastV1
import MixTMKitLok192V1
import MixTMCensusHCHKm8x0x24b2W192_1

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-! SMSHV2.HCHKm8x0x24b2W192_1_c39A (closeSurf1b, szh_write_v1.py; owner p1cls2, input 3): the huge census certificate MixTMCertHCHKm8x0x24b2W192_1.c39, lift A, whole: one tree of 1 boxes with the size leaf of the chart huge (coreFar1, CFDH.SZHV1; the rule by sizes of e1Far2, or m5 / m1 not real and positive). Every label, no hypothesis. Standard axioms only. -/
namespace SMSHV2.HCHKm8x0x24b2W192_1_c39A
open MixTM5 MixTMC6 MixTMS MixTMKitsW192 MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.Chk MixHoTM.KG MixHoTM.KEval MixHoTM.DblKit MixHoTM.DblRestr MIXC T85BP1 MixFact MixSE C1PL CBL1.DeadNoDc HA1.GK DQ1bBK.DF DQ1bBK.DFU DQ1bBK.DFLt DQ1bBK.DFR DQ1bBK.PH1 PHCR PHSZ PHZ1 CFD9

noncomputable def t : CBL1.DeadNoDc.DT := .leaf
noncomputable def a0 : P1SZE.LeafSZ := { path := [], exL := [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 0)), (Int.ofNat (nat_lit 1)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 1)), (Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 0)), (Int.negSucc (nat_lit 1)), (Int.negSucc (nat_lit 2)), (Int.ofNat (nat_lit 2)), (Int.negSucc (nat_lit 2)), (Int.ofNat (nat_lit 3)), (Int.ofNat (nat_lit 2)), (Int.negSucc (nat_lit 1)), (Int.negSucc (nat_lit 1)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 0)), (Int.negSucc (nat_lit 2)), (Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 2))], shs := [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], rows := [((nat_lit 0), (Int.ofNat (nat_lit 13952904140306635104)), (Int.ofNat (nat_lit 0)), (nat_lit 64), (nat_lit 557818694037629664), (nat_lit 0)), ((nat_lit 1), (Int.ofNat (nat_lit 19591344638222863792)), (Int.ofNat (nat_lit 0)), (nat_lit 64), (nat_lit 391774657536375936), (nat_lit 0)), ((nat_lit 2), (Int.ofNat (nat_lit 14843864371813154816)), (Int.ofNat (nat_lit 0)), (nat_lit 64), (nat_lit 144115188075855872), (nat_lit 0)), ((nat_lit 81), (Int.ofNat (nat_lit 5506900703653818089)), (Int.negSucc (nat_lit 921168127490834112)), (nat_lit 64), (nat_lit 2773233048624752711), (nat_lit 3430044225356221107)), ((nat_lit 102), (Int.negSucc (nat_lit 4767064893505579579)), (Int.negSucc (nat_lit 5316028933452101531)), (nat_lit 64), (nat_lit 7442121801249288901), (nat_lit 7059226687441515696))], c := (33617 / 16384), d := (64149 / 131072), g := (57605 / 65536), t1 := 0, ta := (1 / 2), ka := 0, kl := (330661 / 131072), ql := 0, qh := (247045 / 32768) }
theorem hcov : (CBL1.DeadNoDc.leafPaths t).all (fun p => ([a0] : List P1SZE.LeafSZ).any (fun y => decide (P1SZE.LeafSZ.path y = p))) = true := by first | fast_decide | decide +kernel
theorem hchk : ([a0] : List P1SZE.LeafSZ).all (CFDHS.chkSZH K12 K7 K8 K5 K5_lok MixTMCertHCHKm8x0x24b2W192_1.c39_pc MixTMCertHCHKm8x0x24b2W192_1.c39_h MixTMCertHCHKm8x0x24b2W192_1.c39_rR MixTMCertHCHKm8x0x24b2W192_1.c39_rI MixTMCertHCHKm8x0x24b2W192_1.c39_nw.1 DQ1bBK.DF.SCi) = true := by fast_decide
theorem hl : MixTMCertHCHKm8x0x24b2W192_1.c39_pc.length = 3 ∧ MixTMCertHCHKm8x0x24b2W192_1.c39_nw.1.length = 6 ∧ MixTMCertHCHKm8x0x24b2W192_1.c39_rR.length = 6 ∧ MixTMCertHCHKm8x0x24b2W192_1.c39_rI.length = 6 := by first | decide +kernel | exact of_decide_eq_true (by fast_decide)

/-- **no end in the whole huge certificate cell** of MixTMCertHCHKm8x0x24b2W192_1.c39_data, lift A, every label, no hypothesis -/
theorem kill : RG.RestBoxKillAll (P1H1B.HG.CellH MixTMCertHCHKm8x0x24b2W192_1.c39_data false) :=
  CFDHS.certCell_kill_szH MixTMCertHCHKm8x0x24b2W192_1.c39_data K12 K8 K7 K5 K12_lok K7_lok K5_lok rfl rfl rfl rfl MixTMCertHCHKm8x0x24b2W192_1.c39_pc MixTMCertHCHKm8x0x24b2W192_1.c39_h MixTMCertHCHKm8x0x24b2W192_1.c39_rR MixTMCertHCHKm8x0x24b2W192_1.c39_rI MixTMCertHCHKm8x0x24b2W192_1.c39_nw.1 hl (fun _ _ _ _ h => h) false t [a0] hcov hchk

end SMSHV2.HCHKm8x0x24b2W192_1_c39A

#print axioms SMSHV2.HCHKm8x0x24b2W192_1_c39A.kill

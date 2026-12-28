import CFDH.SZHV1
import CFX23.JoinV1
import SWXC.CentreV2
import SMJ.FastV1
import MixTMKitLok192V1
import MixTMCensusHCHKm4x8x20b2W192p3_1

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-! SMSHI.HCHKm4x8x20b2W192p3_1_c54A (closeSurf1b, szh_write_v1.py; owner p1cls2, input 3): the huge census certificate MixTMCertHCHKm4x8x20b2W192p3_1.c54, lift A, whole: one tree of 1 boxes with the size leaf of the chart huge (coreFar1, CFDH.SZHV1; the rule by sizes of e1Far2, or m5 / m1 not real and positive). Every label, no hypothesis. Standard axioms only. -/
namespace SMSHI.HCHKm4x8x20b2W192p3_1_c54A
open MixTM5 MixTMC6 MixTMS MixTMKitsW192 MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.Chk MixHoTM.KG MixHoTM.KEval MixHoTM.DblKit MixHoTM.DblRestr MIXC T85BP1 MixFact MixSE C1PL CBL1.DeadNoDc HA1.GK DQ1bBK.DF DQ1bBK.DFU DQ1bBK.DFLt DQ1bBK.DFR DQ1bBK.PH1 PHCR PHSZ PHZ1 CFD9

noncomputable def t : CBL1.DeadNoDc.DT := .leaf
noncomputable def a0 : P1SZE.LeafSZ := { path := [], exL := [(Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 0)), (Int.ofNat (nat_lit 1)), (Int.ofNat (nat_lit 1)), (Int.ofNat (nat_lit 1)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1)), (Int.ofNat (nat_lit 1)), (Int.ofNat (nat_lit 1)), (Int.ofNat (nat_lit 2)), (Int.ofNat (nat_lit 2)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 2)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 2)), (Int.ofNat (nat_lit 3)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 2)), (Int.ofNat (nat_lit 2)), (Int.ofNat (nat_lit 3)), (Int.ofNat (nat_lit 2)), (Int.ofNat (nat_lit 1)), (Int.negSucc (nat_lit 0)), (Int.negSucc (nat_lit 2)), (Int.ofNat (nat_lit 1)), (Int.negSucc (nat_lit 1))], shs := [(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], rows := [((nat_lit 0), (Int.ofNat (nat_lit 16373884690556474496)), (Int.ofNat (nat_lit 0)), (nat_lit 64), (nat_lit 654606301495612768), (nat_lit 0)), ((nat_lit 1), (Int.ofNat (nat_lit 26178484761908012416)), (Int.ofNat (nat_lit 0)), (nat_lit 64), (nat_lit 261776121806524992), (nat_lit 0)), ((nat_lit 2), (Int.ofNat (nat_lit 11817445422220181504)), (Int.ofNat (nat_lit 0)), (nat_lit 64), (nat_lit 288230376151711744), (nat_lit 0)), ((nat_lit 109), (Int.ofNat (nat_lit 14078483182167214359)), (Int.ofNat (nat_lit 21819649753764368)), (nat_lit 64), (nat_lit 6038607204624711159), (nat_lit 6463296736209375609)), ((nat_lit 136), (Int.ofNat (nat_lit 3584643400586058419)), (Int.negSucc (nat_lit 8725786751758929160)), (nat_lit 64), (nat_lit 9082214778044729240), (nat_lit 6237722360829545081))], c := (36455 / 16384), d := (15031 / 32768), g := (21593 / 32768), t1 := (255051 / 2097152), ta := (16971 / 262144), ka := (333647 / 65536), kl := (452763 / 131072), ql := (565719 / 1048576), qh := (557209 / 131072) }
theorem hcov : (CBL1.DeadNoDc.leafPaths t).all (fun p => ([a0] : List P1SZE.LeafSZ).any (fun y => decide (P1SZE.LeafSZ.path y = p))) = true := by first | fast_decide | decide +kernel
theorem hchk : ([a0] : List P1SZE.LeafSZ).all (CFDHS.chkSZH K12 K7 K8 K5 K5_lok MixTMCertHCHKm4x8x20b2W192p3_1.c54_pc MixTMCertHCHKm4x8x20b2W192p3_1.c54_h MixTMCertHCHKm4x8x20b2W192p3_1.c54_rR MixTMCertHCHKm4x8x20b2W192p3_1.c54_rI MixTMCertHCHKm4x8x20b2W192p3_1.c54_nw.1 DQ1bBK.DF.SCi) = true := by fast_decide
theorem hl : MixTMCertHCHKm4x8x20b2W192p3_1.c54_pc.length = 3 ∧ MixTMCertHCHKm4x8x20b2W192p3_1.c54_nw.1.length = 6 ∧ MixTMCertHCHKm4x8x20b2W192p3_1.c54_rR.length = 6 ∧ MixTMCertHCHKm4x8x20b2W192p3_1.c54_rI.length = 6 := by first | decide +kernel | exact of_decide_eq_true (by fast_decide)

/-- **no end in the whole huge certificate cell** of MixTMCertHCHKm4x8x20b2W192p3_1.c54_data, lift A, every label, no hypothesis -/
theorem kill : RG.RestBoxKillAll (P1H1B.HG.CellH MixTMCertHCHKm4x8x20b2W192p3_1.c54_data false) :=
  CFDHS.certCell_kill_szH MixTMCertHCHKm4x8x20b2W192p3_1.c54_data K12 K8 K7 K5 K12_lok K7_lok K5_lok rfl rfl rfl rfl MixTMCertHCHKm4x8x20b2W192p3_1.c54_pc MixTMCertHCHKm4x8x20b2W192p3_1.c54_h MixTMCertHCHKm4x8x20b2W192p3_1.c54_rR MixTMCertHCHKm4x8x20b2W192p3_1.c54_rI MixTMCertHCHKm4x8x20b2W192p3_1.c54_nw.1 hl (fun _ _ _ _ h => h) false t [a0] hcov hchk

end SMSHI.HCHKm4x8x20b2W192p3_1_c54A

#print axioms SMSHI.HCHKm4x8x20b2W192p3_1_c54A.kill

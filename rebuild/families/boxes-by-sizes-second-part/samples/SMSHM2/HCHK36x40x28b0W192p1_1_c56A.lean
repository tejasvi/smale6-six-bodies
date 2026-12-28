import CFDH.SZHV1
import CFX23.JoinV1
import SWXC.CentreV2
import SMJ.FastV1
import MixTMKitLok192V1
import MixTMCensusHCHK36x40x28b0W192p1_1

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-! SMSHM2.HCHK36x40x28b0W192p1_1_c56A (closeSurf1b, szh_write_v1.py; owner p1cls2, input 3): the huge census certificate MixTMCertHCHK36x40x28b0W192p1_1.c56, lift A, whole: one tree of 1 boxes with the size leaf of the chart huge (coreFar1, CFDH.SZHV1; the rule by sizes of e1Far2, or m5 / m1 not real and positive). Every label, no hypothesis. Standard axioms only. -/
namespace SMSHM2.HCHK36x40x28b0W192p1_1_c56A
open MixTM5 MixTMC6 MixTMS MixTMKitsW192 MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.Chk MixHoTM.KG MixHoTM.KEval MixHoTM.DblKit MixHoTM.DblRestr MIXC T85BP1 MixFact MixSE C1PL CBL1.DeadNoDc HA1.GK DQ1bBK.DF DQ1bBK.DFU DQ1bBK.DFLt DQ1bBK.DFR DQ1bBK.PH1 PHCR PHSZ PHZ1 CFD9

noncomputable def t : CBL1.DeadNoDc.DT := .leaf
noncomputable def a0 : P1SZE.LeafSZ := { path := [], exL := [(Int.negSucc (nat_lit 1)), (Int.negSucc (nat_lit 1)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 3)), (Int.negSucc (nat_lit 2)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 2)), (Int.ofNat (nat_lit 2)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 6)), (Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 5)), (Int.negSucc (nat_lit 8)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 6)), (Int.ofNat (nat_lit 6)), (Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 2)), (Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 7)), (Int.negSucc (nat_lit 23)), (Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 23))], shs := [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], rows := [((nat_lit 0), (Int.ofNat (nat_lit 88671442470327847504)), (Int.ofNat (nat_lit 0)), (nat_lit 64), (nat_lit 886684868738024064), (nat_lit 0)), ((nat_lit 1), (Int.ofNat (nat_lit 92290192686297742208)), (Int.ofNat (nat_lit 0)), (nat_lit 64), (nat_lit 922871164695897328), (nat_lit 0)), ((nat_lit 2), (Int.ofNat (nat_lit 18302628885633695744)), (Int.ofNat (nat_lit 0)), (nat_lit 64), (nat_lit 144115188075855872), (nat_lit 0)), ((nat_lit 87), (Int.ofNat (nat_lit 95418944721801607)), (Int.negSucc (nat_lit 36370647823675904)), (nat_lit 64), (nat_lit 231379168853601061), (nat_lit 228819380661666191)), ((nat_lit 108), (Int.ofNat (nat_lit 1467478917165022)), (Int.negSucc (nat_lit 927271133037968)), (nat_lit 64), (nat_lit 562446466178504), (nat_lit 520383282702112))], c := (32773 / 16384), d := (1 / 2), g := (36367 / 32768), t1 := (722619 / 524288), ta := (34621 / 524288), ka := (326953 / 65536), kl := (545299 / 16384), ql := (462071 / 512), qh := (290253 / 128) }
theorem hcov : (CBL1.DeadNoDc.leafPaths t).all (fun p => ([a0] : List P1SZE.LeafSZ).any (fun y => decide (P1SZE.LeafSZ.path y = p))) = true := by first | fast_decide | decide +kernel
theorem hchk : ([a0] : List P1SZE.LeafSZ).all (CFDHS.chkSZH K12 K7 K8 K5 K5_lok MixTMCertHCHK36x40x28b0W192p1_1.c56_pc MixTMCertHCHK36x40x28b0W192p1_1.c56_h MixTMCertHCHK36x40x28b0W192p1_1.c56_rR MixTMCertHCHK36x40x28b0W192p1_1.c56_rI MixTMCertHCHK36x40x28b0W192p1_1.c56_nw.1 DQ1bBK.DF.SCi) = true := by fast_decide
theorem hl : MixTMCertHCHK36x40x28b0W192p1_1.c56_pc.length = 3 ∧ MixTMCertHCHK36x40x28b0W192p1_1.c56_nw.1.length = 6 ∧ MixTMCertHCHK36x40x28b0W192p1_1.c56_rR.length = 6 ∧ MixTMCertHCHK36x40x28b0W192p1_1.c56_rI.length = 6 := by first | decide +kernel | exact of_decide_eq_true (by fast_decide)

/-- **no end in the whole huge certificate cell** of MixTMCertHCHK36x40x28b0W192p1_1.c56_data, lift A, every label, no hypothesis -/
theorem kill : RG.RestBoxKillAll (P1H1B.HG.CellH MixTMCertHCHK36x40x28b0W192p1_1.c56_data false) :=
  CFDHS.certCell_kill_szH MixTMCertHCHK36x40x28b0W192p1_1.c56_data K12 K8 K7 K5 K12_lok K7_lok K5_lok rfl rfl rfl rfl MixTMCertHCHK36x40x28b0W192p1_1.c56_pc MixTMCertHCHK36x40x28b0W192p1_1.c56_h MixTMCertHCHK36x40x28b0W192p1_1.c56_rR MixTMCertHCHK36x40x28b0W192p1_1.c56_rI MixTMCertHCHK36x40x28b0W192p1_1.c56_nw.1 hl (fun _ _ _ _ h => h) false t [a0] hcov hchk

end SMSHM2.HCHK36x40x28b0W192p1_1_c56A

#print axioms SMSHM2.HCHK36x40x28b0W192p1_1_c56A.kill

import CFDH.SZHV1
import CFX23.JoinV1
import SWXC.CentreV2
import SMJ.FastV1
import MixTMKitLok160V1
import MixTMCensusHBm603s101b2p1_5

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-! OLTH.HBm603s101b2p1_5_c362A (closeSurf1b, szh_write_v1.py; owner p1cls2, input 3): the huge census certificate MixTMCertHBm603s101b2p1_5.c362, lift A, whole: one tree of 1 boxes with the size leaf of the chart huge (coreFar1, CFDH.SZHV1; the rule by sizes of e1Far2, or m5 / m1 not real and positive). Every label, no hypothesis. Standard axioms only. -/
namespace OLTH.HBm603s101b2p1_5_c362A
open MixTM5 MixTMC6 MixTMS MixTMKits5 MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.Chk MixHoTM.KG MixHoTM.KEval MixHoTM.DblKit MixHoTM.DblRestr MIXC T85BP1 MixFact MixSE C1PL CBL1.DeadNoDc HA1.GK DQ1bBK.DF DQ1bBK.DFU DQ1bBK.DFLt DQ1bBK.DFR DQ1bBK.PH1 PHCR PHSZ PHZ1 CFD9

noncomputable def t : CBL1.DeadNoDc.DT := .leaf
noncomputable def a0 : P1SZE.LeafSZ := { path := [], exL := [(Int.ofNat (nat_lit 2)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1)), (Int.ofNat (nat_lit 1)), (Int.ofNat (nat_lit 1)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 2)), (Int.ofNat (nat_lit 3)), (Int.ofNat (nat_lit 1)), (Int.ofNat (nat_lit 2)), (Int.negSucc (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 3)), (Int.ofNat (nat_lit 3)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 0)), (Int.negSucc (nat_lit 0))], shs := [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], rows := [((nat_lit 0), (Int.ofNat (nat_lit 3305830305069348048)), (Int.ofNat (nat_lit 0)), (nat_lit 64), (nat_lit 132162732929323936), (nat_lit 0)), ((nat_lit 1), (Int.ofNat (nat_lit 20489250482148607248)), (Int.ofNat (nat_lit 0)), (nat_lit 64), (nat_lit 102445398700510064), (nat_lit 0)), ((nat_lit 2), (Int.ofNat (nat_lit 17077649786988920832)), (Int.ofNat (nat_lit 0)), (nat_lit 64), (nat_lit 72057594037927936), (nat_lit 0)), ((nat_lit 91), (Int.ofNat (nat_lit 8676518105424902619)), (Int.ofNat (nat_lit 1617152376518598522)), (nat_lit 64), (nat_lit 7245163130716934482), (nat_lit 9037518361693560403)), ((nat_lit 116), (Int.ofNat (nat_lit 2733214522933868691)), (Int.negSucc (nat_lit 2632623870434735142)), (nat_lit 64), (nat_lit 3133665969019947053), (nat_lit 2708006274434393272))], c := (32877 / 16384), d := (65363 / 131072), g := (45109 / 131072), t1 := 0, ta := (1 / 2), ka := 0, kl := (192329 / 131072), ql := 0, qh := (14093 / 16384) }
theorem hcov : (CBL1.DeadNoDc.leafPaths t).all (fun p => ([a0] : List P1SZE.LeafSZ).any (fun y => decide (P1SZE.LeafSZ.path y = p))) = true := by first | fast_decide | decide +kernel
theorem hchk : ([a0] : List P1SZE.LeafSZ).all (CFDHS.chkSZH K12 K7 K8 K5 K5_lok MixTMCertHBm603s101b2p1_5.c362_pc MixTMCertHBm603s101b2p1_5.c362_h MixTMCertHBm603s101b2p1_5.c362_rR MixTMCertHBm603s101b2p1_5.c362_rI MixTMCertHBm603s101b2p1_5.c362_nw.1 DQ1bBK.DF.SCi) = true := by fast_decide
theorem hl : MixTMCertHBm603s101b2p1_5.c362_pc.length = 3 ∧ MixTMCertHBm603s101b2p1_5.c362_nw.1.length = 6 ∧ MixTMCertHBm603s101b2p1_5.c362_rR.length = 6 ∧ MixTMCertHBm603s101b2p1_5.c362_rI.length = 6 := by first | decide +kernel | exact of_decide_eq_true (by fast_decide)

/-- **no end in the whole huge certificate cell** of MixTMCertHBm603s101b2p1_5.c362_data, lift A, every label, no hypothesis -/
theorem kill : RG.RestBoxKillAll (P1H1B.HG.CellH MixTMCertHBm603s101b2p1_5.c362_data false) :=
  CFDHS.certCell_kill_szH MixTMCertHBm603s101b2p1_5.c362_data K12 K8 K7 K5 K12_lok K7_lok K5_lok rfl rfl rfl rfl MixTMCertHBm603s101b2p1_5.c362_pc MixTMCertHBm603s101b2p1_5.c362_h MixTMCertHBm603s101b2p1_5.c362_rR MixTMCertHBm603s101b2p1_5.c362_rI MixTMCertHBm603s101b2p1_5.c362_nw.1 hl (fun _ _ _ _ h => h) false t [a0] hcov hchk

end OLTH.HBm603s101b2p1_5_c362A

#print axioms OLTH.HBm603s101b2p1_5_c362A.kill

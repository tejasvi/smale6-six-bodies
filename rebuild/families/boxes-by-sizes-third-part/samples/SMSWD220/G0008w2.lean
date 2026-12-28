import CFEV.MetaV7
import CS1SZ.SizeLeafV3
import SMJ.FastV1
import MixTMKitLok160V1
import MixTMCensusBm102s000b0p3_5

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-! SMSWD220.G0008 (p1cls2h1h1b, sz/size/pk_box_v1.py; owner p1cls2, input 3): 49 lift(s) killed on the census certificate itself by one tree of boxes with the leaf by sizes (P1SZE.keS2 / CS1SZ.keS3: the rule by sizes of e1Far2, E1FLC.killed_of_massQ, or m5 / m1 not real and positive). Standard axioms only. -/

open Lean Elab Term in
/-- the proof inside a census datum: last argument of the application `factData ..` -/
local elab (name := ckpS_SMSWD220_G0008) "ckproof% " n:ident : term => do
  let c ← realizeGlobalConstNoOverloadWithInfo n
  let some v := (← getConstInfo c).value? | throwError "ckproof: no value"
  return v.getAppArgs.back!











namespace SMSWD220.G0008.Bm102s000b0p3_5_c377A
open MixTM5 MixTMC6 MixTMS MixTMKits5 MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.Chk MixHoTM.KG MixHoTM.KEval MixHoTM.DblKit MixHoTM.DblRestr MIXC T85BP1 MixFact MixSE C1PL CBL1.DeadNoDc HA1.GK DQ1bBK.DF DQ1bBK.DFU DQ1bBK.DFLt DQ1bBK.DFR DQ1bBK.PH1

noncomputable def t : CBL1.DeadNoDc.DT := .leaf
noncomputable def a0 : P1SZE.LeafSZ := { path := [], exL := [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1)), (Int.negSucc (nat_lit 0)), (Int.negSucc (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1)), (Int.ofNat (nat_lit 3)), (Int.ofNat (nat_lit 3)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 0)), (Int.negSucc (nat_lit 1)), (Int.negSucc (nat_lit 1)), (Int.negSucc (nat_lit 1)), (Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 2)), (Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 1)), (Int.negSucc (nat_lit 1)), (Int.negSucc (nat_lit 2)), (Int.ofNat (nat_lit 3)), (Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 1)), (Int.ofNat (nat_lit 1)), (Int.negSucc (nat_lit 2)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 5)), (Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 5))], shs := [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], rows := [((nat_lit 0), (Int.ofNat (nat_lit 15411097528182940832)), (Int.ofNat (nat_lit 0)), (nat_lit 64), (nat_lit 308180860877920928), (nat_lit 0)), ((nat_lit 1), (Int.ofNat (nat_lit 18539440503759385584)), (Int.ofNat (nat_lit 0)), (nat_lit 64), (nat_lit 92696430049833968), (nat_lit 0)), ((nat_lit 2), (Int.ofNat (nat_lit 9295429630892703744)), (Int.ofNat (nat_lit 0)), (nat_lit 64), (nat_lit 72057594037927936), (nat_lit 0)), ((nat_lit 109), (Int.ofNat (nat_lit 5008187385773631355)), (Int.ofNat (nat_lit 1230016082289783783)), (nat_lit 64), (nat_lit 392468510851980258), (nat_lit 772276193653762341)), ((nat_lit 124), (Int.ofNat (nat_lit 48412292401287931)), (Int.negSucc (nat_lit 261154882123958411)), (nat_lit 64), (nat_lit 16728855904944778), (nat_lit 21844224329590025))], c := 0, d := 0, g := 0, t1 := 0, ta := 0, ka := 0, kl := 0, ql := 0, qh := 0 }
theorem c0 : [a0].all (fun y => CS1SZ.szChk3 K5 K5_lok DQ1bBK.DF.SCi y (PHCR.castE9 K7 K5 (envB K12 K7 K8 MixTMCertBm102s000b0p3_5.c377_pc MixTMCertBm102s000b0p3_5.c377_h MixTMCertBm102s000b0p3_5.c377_rR MixTMCertBm102s000b0p3_5.c377_rI MixTMCertBm102s000b0p3_5.c377_nw.1 (P1SZE.LeafSZ.path y)))) = true := by first | fast_decide | decide +kernel
theorem hv : (CBL1.DeadNoDc.leafPaths t).all (fun p => ([[a0]] : List (List P1SZE.LeafSZ)).flatten.any (fun x => decide (P1SZE.LeafSZ.path x = p))) = true := by first | fast_decide | decide +kernel
theorem hl : ∀ x ∈ ([[a0]] : List (List P1SZE.LeafSZ)), x.all (fun y => CS1SZ.szChk3 K5 K5_lok DQ1bBK.DF.SCi y (PHCR.castE9 K7 K5 (envB K12 K7 K8 MixTMCertBm102s000b0p3_5.c377_pc MixTMCertBm102s000b0p3_5.c377_h MixTMCertBm102s000b0p3_5.c377_rR MixTMCertBm102s000b0p3_5.c377_rI MixTMCertBm102s000b0p3_5.c377_nw.1 (P1SZE.LeafSZ.path y)))) = true := by
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl
  exacts [c0]

/-- **no end over the whole certificate box** of MixTMCertBm102s000b0p3_5.c377_data (mix1_lit_Bm102s000b0p3_5_c377), lift A, every label, every sign choice, no hypothesis: 1 boxes, m5 / m1 not real and positive or the rule by sizes -/
theorem kill : RG.RestBoxKillAll (DQ1bBK.DFR.CellDF MixTMCertBm102s000b0p3_5.c377_data false) :=
  CS1SZ.kill_root_s3 MixTMCertBm102s000b0p3_5.c377_data K12 K7 K8 K4 K5 K12_lok K7_lok K5_lok rfl rfl rfl rfl MixTMCertBm102s000b0p3_5.c377_pc MixTMCertBm102s000b0p3_5.c377_h MixTMCertBm102s000b0p3_5.c377_rR MixTMCertBm102s000b0p3_5.c377_rI MixTMCertBm102s000b0p3_5.c377_nw.1 MixTMCertBm102s000b0p3_5.c377_nw.2 (P2HB.KLS.partF (ckproof% MixTMCertBm102s000b0p3_5.c377_data)) (fun _ _ _ _ h => h) false t [[a0]] hv hl

end SMSWD220.G0008.Bm102s000b0p3_5_c377A








































#print axioms SMSWD220.G0008.Bm102s000b0p3_5_c377A.kill

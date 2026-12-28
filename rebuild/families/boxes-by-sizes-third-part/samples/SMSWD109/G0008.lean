import CFEV.MetaV7
import CS1SZ.SizeLeafV3
import SMJ.FastV1
import MixTMKitLok192V1
import MixTMCensusQCB883s011103b1W192_2

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-! SMSWD109.G0008 (p1cls2h1h1b, sz/size/pk_box_v1.py; owner p1cls2, input 3): 1 lift(s) killed on the census certificate itself by one tree of boxes with the leaf by sizes (P1SZE.keS2 / CS1SZ.keS3: the rule by sizes of e1Far2, E1FLC.killed_of_massQ, or m5 / m1 not real and positive). Standard axioms only. -/

open Lean Elab Term in
/-- the proof inside a census datum: last argument of the application `factData ..` -/
local elab (name := ckpS_SMSWD109_G0008) "ckproof% " n:ident : term => do
  let c ← realizeGlobalConstNoOverloadWithInfo n
  let some v := (← getConstInfo c).value? | throwError "ckproof: no value"
  return v.getAppArgs.back!


namespace SMSWD109.G0008.QCB883s011103b1W192_2_c132B
open MixTM5 MixTMC6 MixTMS MixTMKitsW192 MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.Chk MixHoTM.KG MixHoTM.KEval MixHoTM.DblKit MixHoTM.DblRestr MIXC T85BP1 MixFact MixSE C1PL CBL1.DeadNoDc HA1.GK DQ1bBK.DF DQ1bBK.DFU DQ1bBK.DFLt DQ1bBK.DFR DQ1bBK.PH1

noncomputable def t : CBL1.DeadNoDc.DT := .leaf
noncomputable def a0 : P1SZE.LeafSZ := { path := [], exL := [(Int.negSucc (nat_lit 3)), (Int.negSucc (nat_lit 3)), (Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 2)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 9)), (Int.ofNat (nat_lit 3)), (Int.ofNat (nat_lit 2)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 6)), (Int.negSucc (nat_lit 5)), (Int.negSucc (nat_lit 13)), (Int.negSucc (nat_lit 0)), (Int.ofNat (nat_lit 18)), (Int.negSucc (nat_lit 0)), (Int.ofNat (nat_lit 27)), (Int.ofNat (nat_lit 17)), (Int.negSucc (nat_lit 4)), (Int.negSucc (nat_lit 0)), (Int.ofNat (nat_lit 1)), (Int.ofNat (nat_lit 3)), (Int.negSucc (nat_lit 7)), (Int.negSucc (nat_lit 13)), (Int.ofNat (nat_lit 26)), (Int.ofNat (nat_lit 3)), (Int.negSucc (nat_lit 12)), (Int.negSucc (nat_lit 25)), (Int.negSucc (nat_lit 14)), (Int.negSucc (nat_lit 25)), (Int.negSucc (nat_lit 40))], shs := [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], rows := [((nat_lit 0), (Int.ofNat (nat_lit 269262750006874990208)), (Int.ofNat (nat_lit 0)), (nat_lit 64), (nat_lit 10764769402229621296), (nat_lit 0)), ((nat_lit 1), (Int.ofNat (nat_lit 315982764286217899056)), (Int.ofNat (nat_lit 0)), (nat_lit 64), (nat_lit 12632573917236400112), (nat_lit 0)), ((nat_lit 2), (Int.ofNat (nat_lit 17582052945254416384)), (Int.ofNat (nat_lit 0)), (nat_lit 64), (nat_lit 288230376151711744), (nat_lit 0)), ((nat_lit 109), (Int.ofNat (nat_lit 21781896733246306468)), (Int.ofNat (nat_lit 19905651033597898)), (nat_lit 64), (nat_lit 1202357635306395591), (nat_lit 9148142007841247)), ((nat_lit 122), (Int.ofNat (nat_lit 31789163476088)), (Int.ofNat (nat_lit 243709506478)), (nat_lit 64), (nat_lit 47863828396639), (nat_lit 5079222763654))], c := 0, d := 0, g := 0, t1 := 0, ta := 0, ka := 0, kl := 0, ql := 0, qh := 0 }
theorem c0 : [a0].all (fun y => CS1SZ.szChk3 K5 K5_lok (-DQ1bBK.DF.SCi) y (PHCR.castE9 K7 K5 (envB K12 K7 K8 MixTMCertQCB883s011103b1W192_2.c132_pc MixTMCertQCB883s011103b1W192_2.c132_h MixTMCertQCB883s011103b1W192_2.c132_rR MixTMCertQCB883s011103b1W192_2.c132_rI MixTMCertQCB883s011103b1W192_2.c132_nw.1 (P1SZE.LeafSZ.path y)))) = true := by first | fast_decide | decide +kernel
theorem hv : (CBL1.DeadNoDc.leafPaths t).all (fun p => ([[a0]] : List (List P1SZE.LeafSZ)).flatten.any (fun x => decide (P1SZE.LeafSZ.path x = p))) = true := by first | fast_decide | decide +kernel
theorem hl : ∀ x ∈ ([[a0]] : List (List P1SZE.LeafSZ)), x.all (fun y => CS1SZ.szChk3 K5 K5_lok (-DQ1bBK.DF.SCi) y (PHCR.castE9 K7 K5 (envB K12 K7 K8 MixTMCertQCB883s011103b1W192_2.c132_pc MixTMCertQCB883s011103b1W192_2.c132_h MixTMCertQCB883s011103b1W192_2.c132_rR MixTMCertQCB883s011103b1W192_2.c132_rI MixTMCertQCB883s011103b1W192_2.c132_nw.1 (P1SZE.LeafSZ.path y)))) = true := by
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl
  exacts [c0]

/-- **no end over the whole certificate box** of MixTMCertQCB883s011103b1W192_2.c132_data (mix1_lit_QCB883s011103b1W192_2_c132), lift B, every label, every sign choice, no hypothesis: 1 boxes, m5 / m1 not real and positive or the rule by sizes -/
theorem kill : RG.RestBoxKillAll (DQ1bBK.DFR.CellDF MixTMCertQCB883s011103b1W192_2.c132_data true) :=
  CS1SZ.kill_root_s3 MixTMCertQCB883s011103b1W192_2.c132_data K12 K7 K8 K4 K5 K12_lok K7_lok K5_lok rfl rfl rfl rfl MixTMCertQCB883s011103b1W192_2.c132_pc MixTMCertQCB883s011103b1W192_2.c132_h MixTMCertQCB883s011103b1W192_2.c132_rR MixTMCertQCB883s011103b1W192_2.c132_rI MixTMCertQCB883s011103b1W192_2.c132_nw.1 MixTMCertQCB883s011103b1W192_2.c132_nw.2 (P2HB.KLS.partF (ckproof% MixTMCertQCB883s011103b1W192_2.c132_data)) (fun _ _ _ _ h => h) true t [[a0]] hv hl

end SMSWD109.G0008.QCB883s011103b1W192_2_c132B

#print axioms SMSWD109.G0008.QCB883s011103b1W192_2_c132B.kill

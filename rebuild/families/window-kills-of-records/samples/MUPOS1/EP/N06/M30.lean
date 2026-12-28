import MUPOS1.EP.N06.M30L0
import MUPOS1.EP.N06.M30L1

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

/-! MUPOS1.EP.N06.M30 (py/ea_emit_v5.py; head M30H, boxes M30B*, leaf packs M30L*): piece-L record kill on the CUT program v2 of cells12na__c45_45_b0_r28-28_certs.jsonl line 84 sigma 0 (plain chart), MUPOS1.PT.progR_nomodC2 (MUPOS1.PTnomodC2), kit MixTMKitsS128W1024.K3, KG scales (151115727451828646838272, 1208925819614629174706176, 1208925819614629174706176),
1 t-slabs / 1 box cells (1 distinct boxes) / 29 leaves (py/ea_emit_v5.py: per-slab box trees, stage-1 checkpoint n = 2292). -/

open HA1.GK HA1.GK.TM2 L8B.F1.Iv MinkALeaf RCF2 HVRK.HT HVRK.HC HVRK.TS HVRK.HD HVRK.R5C HVRK.R5D

namespace MUPOS1.EP.N06.R30

noncomputable section

noncomputable def cs0 : List MUPOS1.WEC2.Ent := [(x0, hl0, (0 : Int), (0 : Nat)), (x1, hl1, (1272478963978877711 : Int), (62 : Nat)), (x2, hl2, (1265070806753397555 : Int), (65 : Nat)), (x3, hl3, (1250416314205100227 : Int), (68 : Nat)), (x4, hl4, (1221707894056341037 : Int), (71 : Nat)), (x5, hl5, (1166372169412960414 : Int), (74 : Nat)), (x6, hl6, (904353719251395255 : Int), (77 : Nat)), (x7, hl7, (1393184796831954672 : Int), (80 : Nat)), (x8, hl8, (838487705873246640 : Int), (81 : Nat)), (x9, hl9, (1096560162821959273 : Int), (83 : Nat)), (x10, hl10, (1744829829209368045 : Int), (85 : Nat)), (x11, hl11, (686464442596705580 : Int), (85 : Nat)), (x12, hl12, (1228937638954272504 : Int), (87 : Nat)), (x13, hl13, (1058746042665616813 : Int), (88 : Nat)), (x14, hl14, (999799723944384651 : Int), (89 : Nat)), (x15, hl15, (1793838085689610770 : Int), (91 : Nat)), (x16, hl16, (1762590920687803098 : Int), (92 : Nat)), (x17, hl17, (1627580004153812455 : Int), (93 : Nat)), (x18, hl18, (1621071204527177394 : Int), (94 : Nat)), (x19, hl19, (1518690239491587425 : Int), (95 : Nat)), (x20, hl20, (1534551236833532465 : Int), (96 : Nat)), (x21, hl21, (1440364489073823187 : Int), (97 : Nat)), (x22, hl22, (1466231615079291022 : Int), (98 : Nat)), (x23, hl23, (1387634179904177544 : Int), (99 : Nat)), (x24, hl24, (1414253226681200853 : Int), (100 : Nat)), (x25, hl25, (1341623901497437564 : Int), (101 : Nat)), (x26, hl26, (1371677192702318019 : Int), (102 : Nat)), (x27, hl27, (1302232569788873900 : Int), (103 : Nat)), (x28, hl28, (1329659871872228036 : Int), (104 : Nat))]
noncomputable def slabs : List MUPOS1.WEC2.SlabE := [⟨1208925819614629174706176, 5270160994882524058484736, MinkALeaf.Tr.lf, [(cell0, cs0)]⟩]
theorem chainS : MUPOS1.WSL.chainLH (2 ^ 80) (slabs.map fun S => (S.lo, S.hi)) = true := by decide +kernel
theorem leavesS : ∀ S ∈ slabs, MinkALeaf.leafBoxes S.tr (HVRK.TS.recBox (HVRK.HC.dL recP false false)) = S.P.map Prod.fst := by decide +kernel
theorem covS : ∀ S ∈ slabs, ∀ q ∈ S.P, MUPOS1.WSL.coverLH S.lo S.hi (q.2.map fun e => (e.1.tc, e.1.ht)) = true := by
  decide +kernel
/-- **the piece-L window kill of the record** (cut program v2, 1 t-slabs, stage-1 checkpoint) -/
theorem kill (η0 : ℝ) : RG.RestBoxKillAll (RCF2.F2FR.F2FRecBox false (HVRK.HC.dL recP false false) ∩ MUPOS1.RRR.Wn η0 (1 / 100)) :=
  MUPOS1.WEC2.recKillC2_slabs MUPOS1.PT.E_nomodC2 MUPOS1.PT.F_nomodC2 MUPOS1.PT.ok_nomodC2 MUPOS1.PT.in_nomodC2 MUPOS1.PT.out_nomodC2 false (HVRK.HC.dL recP false false) 151115727451828646838272 1208925819614629174706176 1208925819614629174706176 η0 (1 / 100) slabs chainS leavesS covS
    (MUPOS1.WEM.allP_cons (MUPOS1.WEM.allP_cons (MUPOS1.WEM.allP_cons ok0 (MUPOS1.WEM.allP_cons ok1 (MUPOS1.WEM.allP_cons ok2 (MUPOS1.WEM.allP_cons ok3 (MUPOS1.WEM.allP_cons ok4 (MUPOS1.WEM.allP_cons ok5 (MUPOS1.WEM.allP_cons ok6 (MUPOS1.WEM.allP_cons ok7 (MUPOS1.WEM.allP_cons ok8 (MUPOS1.WEM.allP_cons ok9 (MUPOS1.WEM.allP_cons ok10 (MUPOS1.WEM.allP_cons ok11 (MUPOS1.WEM.allP_cons ok12 (MUPOS1.WEM.allP_cons ok13 (MUPOS1.WEM.allP_cons ok14 (MUPOS1.WEM.allP_cons ok15 (MUPOS1.WEM.allP_cons ok16 (MUPOS1.WEM.allP_cons ok17 (MUPOS1.WEM.allP_cons ok18 (MUPOS1.WEM.allP_cons ok19 (MUPOS1.WEM.allP_cons ok20 (MUPOS1.WEM.allP_cons ok21 (MUPOS1.WEM.allP_cons ok22 (MUPOS1.WEM.allP_cons ok23 (MUPOS1.WEM.allP_cons ok24 (MUPOS1.WEM.allP_cons ok25 (MUPOS1.WEM.allP_cons ok26 (MUPOS1.WEM.allP_cons ok27 (MUPOS1.WEM.allP_cons ok28 (MUPOS1.WEM.allP_nil)))))))))))))))))))))))))))))) (MUPOS1.WEM.allP_nil))
    (MUPOS1.WEM.allP_nil))

end

end MUPOS1.EP.N06.R30

#print axioms MUPOS1.EP.N06.R30.kill

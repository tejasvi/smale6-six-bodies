import NPGPME.MkEK1o128x17o1024x2399o8192x1o128x1o1024x219o16384r1Ch0V1
import NPGPME.MkEK1o128x17o1024x2399o8192x1o128x1o1024x219o16384r1Ch1V1
import NPGPME.MkEK1o128x17o1024x2399o8192x1o128x1o1024x219o16384r1Sep0V1
import SPSNH1.D3PTMLeafNBGEcXV1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! # NPGPME.MkEK1o128x17o1024x2399o8192x1o128x1o1024x219o16384r1V1 (spsNearH1 gen/emit_tab_leaf_ns_v2.py): the e2g piece of far root 1 of rec_e_1o128_17o1024_2399o8192_1o128_1o1024_219o16384_x48.json (TEST: conditional on the count) -/

namespace NPGPME.D3PTMT.MkEK1o128x17o1024x2399o8192x1o128x1o1024x219o16384r1

open PTM PTMCore1 SPSP1.D3PTM

theorem c1 : chunkBC LAY_n3d8s184 SPSNH1.D3PTML.D3PTMTabE2xPMV1.KT (pins LAY_n3d8s184 CS HS) R 0 1 = true := t0

theorem c2 : chunkBC LAY_n3d8s184 SPSNH1.D3PTML.D3PTMTabE2xPMV1.KT (pins LAY_n3d8s184 CS HS) R 0 2 = true := @chunkBC_cat LAY_n3d8s184 SPSNH1.D3PTML.D3PTMTabE2xPMV1.KT (pins LAY_n3d8s184 CS HS) R 1 0 1 c1 t1

theorem c3 : chunkBC LAY_n3d8s184 SPSNH1.D3PTML.D3PTMTabE2xPMV1.KT (pins LAY_n3d8s184 CS HS) R 0 3 = true := @chunkBC_cat LAY_n3d8s184 SPSNH1.D3PTML.D3PTMTabE2xPMV1.KT (pins LAY_n3d8s184 CS HS) R 2 0 1 c2 t2

theorem c4 : chunkBC LAY_n3d8s184 SPSNH1.D3PTML.D3PTMTabE2xPMV1.KT (pins LAY_n3d8s184 CS HS) R 0 4 = true := @chunkBC_cat LAY_n3d8s184 SPSNH1.D3PTML.D3PTMTabE2xPMV1.KT (pins LAY_n3d8s184 CS HS) R 3 0 1 c3 t3

theorem c5 : chunkBC LAY_n3d8s184 SPSNH1.D3PTML.D3PTMTabE2xPMV1.KT (pins LAY_n3d8s184 CS HS) R 0 5 = true := @chunkBC_cat LAY_n3d8s184 SPSNH1.D3PTML.D3PTMTabE2xPMV1.KT (pins LAY_n3d8s184 CS HS) R 4 0 1 c4 t4

theorem c6 : chunkBC LAY_n3d8s184 SPSNH1.D3PTML.D3PTMTabE2xPMV1.KT (pins LAY_n3d8s184 CS HS) R 0 6 = true := @chunkBC_cat LAY_n3d8s184 SPSNH1.D3PTML.D3PTMTabE2xPMV1.KT (pins LAY_n3d8s184 CS HS) R 5 0 1 c5 t5

theorem c7 : chunkBC LAY_n3d8s184 SPSNH1.D3PTML.D3PTMTabE2xPMV1.KT (pins LAY_n3d8s184 CS HS) R 0 7 = true := @chunkBC_cat LAY_n3d8s184 SPSNH1.D3PTML.D3PTMTabE2xPMV1.KT (pins LAY_n3d8s184 CS HS) R 6 0 1 c6 t6

theorem c8 : chunkBC LAY_n3d8s184 SPSNH1.D3PTML.D3PTMTabE2xPMV1.KT (pins LAY_n3d8s184 CS HS) R 0 8 = true := @chunkBC_cat LAY_n3d8s184 SPSNH1.D3PTML.D3PTMTabE2xPMV1.KT (pins LAY_n3d8s184 CS HS) R 7 0 1 c7 t7

theorem c9 : chunkBC LAY_n3d8s184 SPSNH1.D3PTML.D3PTMTabE2xPMV1.KT (pins LAY_n3d8s184 CS HS) R 0 9 = true := @chunkBC_cat LAY_n3d8s184 SPSNH1.D3PTML.D3PTMTabE2xPMV1.KT (pins LAY_n3d8s184 CS HS) R 8 0 1 c8 t8

theorem c10 : chunkBC LAY_n3d8s184 SPSNH1.D3PTML.D3PTMTabE2xPMV1.KT (pins LAY_n3d8s184 CS HS) R 0 10 = true := @chunkBC_cat LAY_n3d8s184 SPSNH1.D3PTML.D3PTMTabE2xPMV1.KT (pins LAY_n3d8s184 CS HS) R 9 0 1 c9 t9

theorem c11 : chunkBC LAY_n3d8s184 SPSNH1.D3PTML.D3PTMTabE2xPMV1.KT (pins LAY_n3d8s184 CS HS) R 0 11 = true := @chunkBC_cat LAY_n3d8s184 SPSNH1.D3PTML.D3PTMTabE2xPMV1.KT (pins LAY_n3d8s184 CS HS) R 10 0 1 c10 t10

theorem c12 : chunkBC LAY_n3d8s184 SPSNH1.D3PTML.D3PTMTabE2xPMV1.KT (pins LAY_n3d8s184 CS HS) R 0 12 = true := @chunkBC_cat LAY_n3d8s184 SPSNH1.D3PTML.D3PTMTabE2xPMV1.KT (pins LAY_n3d8s184 CS HS) R 11 0 1 c11 t11

theorem hlen : R.length = 12 := by decide +kernel

theorem chunk_all : chunkBC LAY_n3d8s184 SPSNH1.D3PTML.D3PTMTabE2xPMV1.KT (pins LAY_n3d8s184 CS HS) R 0 R.length = true := by
  rw [hlen]
  exact c12

theorem tubeU_ok : tubeBC LAY_n3d8s184 SPSNH1.D3PTML.D3PTMTabE2xPMV1.KT (pins LAY_n3d8s184 CS HS) RU = true := by decide +kernel

theorem side_ok : sideB SPSNH1.D3PTML.D3PTMTabE2xPMV1.tab_n3d8.nK (fun _ => []) R RU = true := by decide +kernel

theorem menu_ok : menuSideB SPSNH1.D3PTML.D3PTMTabE2xPMV1.tab_n3d8.specM R = true := by decide +kernel

theorem r0 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 12 KSM 0 1 = true := s0

theorem r1 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 12 KSM 0 2 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 12 KSM 1 0 1 r0 s1

theorem r2 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 12 KSM 0 3 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 12 KSM 2 0 1 r1 s2

theorem r3 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 12 KSM 0 4 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 12 KSM 3 0 1 r2 s3

theorem r4 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 12 KSM 0 5 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 12 KSM 4 0 1 r3 s4

theorem r5 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 12 KSM 0 6 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 12 KSM 5 0 1 r4 s5

theorem r6 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 12 KSM 0 7 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 12 KSM 6 0 1 r5 s6

theorem r7 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 12 KSM 0 8 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 12 KSM 7 0 1 r6 s7

theorem r8 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 12 KSM 0 9 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 12 KSM 8 0 1 r7 s8

theorem r9 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 12 KSM 0 10 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 12 KSM 9 0 1 r8 s9

theorem r10 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 12 KSM 0 11 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 12 KSM 10 0 1 r9 s10

theorem r11 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 12 KSM 0 12 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 12 KSM 11 0 1 r10 s11

theorem sep_ok : sepB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) (pairsOf R.length KSM) = true := by
  rw [hlen]
  exact sepB_pairsOf_of_rows r11

theorem sepS_ok : sepSB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) (quadsOf R.length KNM SGM) = true := by decide +kernel

theorem hks_ok : SPSNH1.D3PTMG.hksBNXEc R KSM KNM SGM SPSNH1.D3PTML.D3PTMTabE2xPMV1.tab_n3d8.xdT SPSNH1.D3PTML.D3PTMTabE2xPMV1.tab_n3d8.ckT SPSNH1.D3PTML.D3PTMTabE2xPMV1.tab_n3d8.ceT = true := by decide +kernel

theorem lay_ok : LayOK LAY_n3d8s184 := ⟨LAY_n3d8s184_ok, by decide, by decide⟩

/-- the count-free regular family of this label E2 tube family (for the label join) -/
noncomputable def reg :=
  SPSNH1.D3PTMG.regOfTabNBGEc SPSNH1.D3PTML.D3PTMTabE2xPMV1.tab_n3d8 lay_ok rfl box_ok rfl R RU side_ok menu_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok
    sepS_ok hks_ok

theorem reg_K : reg.K = R.length :=
  SPSNH1.D3PTMG.regOfTabNBGEc_K SPSNH1.D3PTML.D3PTMTabE2xPMV1.tab_n3d8 lay_ok rfl box_ok rfl R RU side_ok menu_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok
    sepS_ok hks_ok

/-- the tube facts of this label E2 family (no count; for the label join) -/
theorem boxOK : SPSNH1.D3PTMG.BoxTubesOKNBGEc CS HS (SPSNH1.D3PTMG.boxTubesOfNBGEc LAY_n3d8s184 SPSNH1.D3PTML.D3PTMTabE2xPMV1.tab_n3d8.nK SPSNH1.D3PTML.D3PTMTabE2xPMV1.tab_n3d8.pk R.length
    (R.map (decTube LAY_n3d8s184)) (kixOf R (fun i => (side_of_B side_ok i.2).1)) KSM KNM SGM (decTube LAY_n3d8s184 RU)) :=
  SPSNH1.D3PTMG.boxOKOfTabNBGEc SPSNH1.D3PTML.D3PTMTabE2xPMV1.tab_n3d8 lay_ok rfl box_ok rfl R RU side_ok menu_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok
    sepS_ok hks_ok

end NPGPME.D3PTMT.MkEK1o128x17o1024x2399o8192x1o128x1o1024x219o16384r1

#print axioms NPGPME.D3PTMT.MkEK1o128x17o1024x2399o8192x1o128x1o1024x219o16384r1.chunk_all
#print axioms NPGPME.D3PTMT.MkEK1o128x17o1024x2399o8192x1o128x1o1024x219o16384r1.tubeU_ok
#print axioms NPGPME.D3PTMT.MkEK1o128x17o1024x2399o8192x1o128x1o1024x219o16384r1.side_ok
#print axioms NPGPME.D3PTMT.MkEK1o128x17o1024x2399o8192x1o128x1o1024x219o16384r1.sep_ok
#print axioms NPGPME.D3PTMT.MkEK1o128x17o1024x2399o8192x1o128x1o1024x219o16384r1.sepS_ok
#print axioms NPGPME.D3PTMT.MkEK1o128x17o1024x2399o8192x1o128x1o1024x219o16384r1.hks_ok
#print axioms NPGPME.D3PTMT.MkEK1o128x17o1024x2399o8192x1o128x1o1024x219o16384r1.reg
#print axioms NPGPME.D3PTMT.MkEK1o128x17o1024x2399o8192x1o128x1o1024x219o16384r1.reg_K
#print axioms NPGPME.D3PTMT.MkEK1o128x17o1024x2399o8192x1o128x1o1024x219o16384r1.boxOK

import NPH2Z.PairKillZV13
import PLK.PairV3
import PKF.KitF5
import MixPairCert.pkcpL0907.K5W160_033
import MixPair1.PairTMDataV1
import MixPairCert.PairProgEqV1
import MixTMKitLok160V1
import MixPairCert.pkcpL0907.K5W160_036

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0



/-! NPKH2.pkcpL0907.K5W160_033_c2_A (npgLeafH2, writer v33): lift A of both members of MixPairCert.pkcpL0907.K5W160_033.c2 (NPH2Z.PKF.pairKill: 1 boxes with a leaf of the pair kit, 0 members on fresh records). Standard axioms only. -/

namespace NPKH2.pkcpL0907.K5W160_033_c2_A

open MixTM5 MixTMC6 MixTMS MixTMKits5 HVRKM.CoreP

/-- the census data object of the certificate (the term of MixPairCert.pkcpL0907.K5W160_033.c2_data in the tag bundle MixPairCert.pkcpL0907B.DB_000) -/
noncomputable def D : MixPair1.PairSlot.PairCertData :=
  MixPair1.PairTM.pairData K12 K7 K8 K4 K12_lok K7_lok rfl rfl 5 MixPairCert.PairProgs.prog5 MixPairCert.PairProgs.out5 MixPairCert.PairProgs.prog5_eq MixPairCert.PairProgs.out5_eq MixPairCert.pkcpL0907.K5W160_033.c2_pc MixPairCert.pkcpL0907.K5W160_033.c2_h MixPairCert.pkcpL0907.K5W160_033.c2_rR MixPairCert.pkcpL0907.K5W160_033.c2_rI MixPairCert.pkcpL0907.K5W160_033.c2_nw.1 MixPairCert.pkcpL0907.K5W160_033.c2_nw.2 (0) (0) 64 7718578549066031512 6565176073591787605 16232337044795322309 MixPairCert.pkcpL0907.K5W160_033.c2_HA MixPairCert.pkcpL0907.K5W160_033.c2_HB MixPairCert.pkcpL0907.K5W160_033.c2_A2 MixPairCert.pkcpL0907.K5W160_033.c2_ok

theorem g1_t : NPH2Z.PKS.chkPK K4 K4_lok 5 1 2 true false (NKDCore.PKA.cL false) (.d (.m (nat_lit 16232337044795934672)))
    ((envMof K12 K4 11 MixPairCert.pkcpL0907.K5W160_033.c2_pc MixPairCert.pkcpL0907.K5W160_033.c2_h MixPairCert.pkcpL0907.K5W160_033.c2_rR MixPairCert.pkcpL0907.K5W160_033.c2_rI (xR K12 K8 MixPairCert.pkcpL0907.K5W160_033.c2_nw.1)).map (NPH2Z.PKF.widen K4 21747 60)) = true := by pk_fast
theorem g1 : NPH2Z.PKF.GP K4 K12 5 false [16117415281629407072, 18354969988549572112, 10808639105689190400] [80586404857991168, 91774085162078208, 144115188075855872]
    ((envMof K12 K4 11 MixPairCert.pkcpL0907.K5W160_033.c2_pc MixPairCert.pkcpL0907.K5W160_033.c2_h MixPairCert.pkcpL0907.K5W160_033.c2_rR MixPairCert.pkcpL0907.K5W160_033.c2_rI (xR K12 K8 MixPairCert.pkcpL0907.K5W160_033.c2_nw.1)).map (NPH2Z.PKF.widen K4 21747 60)) :=
  NPH2Z.PKF.gp_tree6 K4_lok rfl g1_t
theorem g0_rb : NPH2Z.PKF.rbOK 21747 60 MixPairCert.pkcpL0907.K5W160_033.c2_pc MixPairCert.pkcpL0907.K5W160_033.c2_h [16117415281629407072, 18354969988549572112, 10808639105689190400] [80586404857991168, 91774085162078208, 144115188075855872] = true := by decide +kernel
theorem g0 : NPH2Z.PKF.GP K4 K12 5 false MixPairCert.pkcpL0907.K5W160_033.c2_pc MixPairCert.pkcpL0907.K5W160_033.c2_h
    (envMof K12 K4 11 MixPairCert.pkcpL0907.K5W160_033.c2_pc MixPairCert.pkcpL0907.K5W160_033.c2_h MixPairCert.pkcpL0907.K5W160_033.c2_rR MixPairCert.pkcpL0907.K5W160_033.c2_rI (xR K12 K8 MixPairCert.pkcpL0907.K5W160_033.c2_nw.1)) :=
  NPH2Z.PKF.gp_rebox K4_lok g0_rb g1

theorem kill : ∀ m, ∀ p ∈ HVRKM.CoreP.PairZM D m false, ∃ B : Set RG.GPt, RG.RestBoxKillAll B ∧ p ∈ B :=
  NPH2Z.PKF.pairKill D K12 K8 K4 K12_lok K4_lok rfl rfl 5 rfl MixPairCert.pkcpL0907.K5W160_033.c2_pc MixPairCert.pkcpL0907.K5W160_033.c2_h MixPairCert.pkcpL0907.K5W160_033.c2_rR MixPairCert.pkcpL0907.K5W160_033.c2_rI MixPairCert.pkcpL0907.K5W160_033.c2_nw.1
    (pair_lens K12 K7 K8 K4 K12_lok K7_lok rfl 5 MixPairCert.PairProgs.prog5 MixPairCert.PairProgs.out5 MixPairCert.pkcpL0907.K5W160_033.c2_pc MixPairCert.pkcpL0907.K5W160_033.c2_h MixPairCert.pkcpL0907.K5W160_033.c2_rR MixPairCert.pkcpL0907.K5W160_033.c2_rI MixPairCert.pkcpL0907.K5W160_033.c2_nw.1 MixPairCert.pkcpL0907.K5W160_033.c2_nw.2 (0) (0) 64 7718578549066031512 6565176073591787605 16232337044795322309 MixPairCert.pkcpL0907.K5W160_033.c2_HA MixPairCert.pkcpL0907.K5W160_033.c2_HB MixPairCert.pkcpL0907.K5W160_033.c2_A2 MixPairCert.pkcpL0907.K5W160_033.c2_ok)
    (fun _ _ _ _ h => h) false g0

end NPKH2.pkcpL0907.K5W160_033_c2_A

#print axioms NPKH2.pkcpL0907.K5W160_033_c2_A.kill


/-! NPKH2.pkcpL0907.K5W160_033_c2_B (npgLeafH2, writer v33): lift B of both members of MixPairCert.pkcpL0907.K5W160_033.c2 (NPH2Z.PKF.pairKill: 1 boxes with a leaf of the pair kit, 0 members on fresh records). Standard axioms only. -/

namespace NPKH2.pkcpL0907.K5W160_033_c2_B

open MixTM5 MixTMC6 MixTMS MixTMKits5 HVRKM.CoreP

/-- the census data object of the certificate (the term of MixPairCert.pkcpL0907.K5W160_033.c2_data in the tag bundle MixPairCert.pkcpL0907B.DB_000) -/
noncomputable def D : MixPair1.PairSlot.PairCertData :=
  MixPair1.PairTM.pairData K12 K7 K8 K4 K12_lok K7_lok rfl rfl 5 MixPairCert.PairProgs.prog5 MixPairCert.PairProgs.out5 MixPairCert.PairProgs.prog5_eq MixPairCert.PairProgs.out5_eq MixPairCert.pkcpL0907.K5W160_033.c2_pc MixPairCert.pkcpL0907.K5W160_033.c2_h MixPairCert.pkcpL0907.K5W160_033.c2_rR MixPairCert.pkcpL0907.K5W160_033.c2_rI MixPairCert.pkcpL0907.K5W160_033.c2_nw.1 MixPairCert.pkcpL0907.K5W160_033.c2_nw.2 (0) (0) 64 7718578549066031512 6565176073591787605 16232337044795322309 MixPairCert.pkcpL0907.K5W160_033.c2_HA MixPairCert.pkcpL0907.K5W160_033.c2_HB MixPairCert.pkcpL0907.K5W160_033.c2_A2 MixPairCert.pkcpL0907.K5W160_033.c2_ok

theorem g1_t : NPH2Z.PKS.chkPK K4 K4_lok 5 1 2 false true (NKDCore.PKA.cL true) (.d (.m (nat_lit 16232337044795934672)))
    ((envMof K12 K4 11 MixPairCert.pkcpL0907.K5W160_033.c2_pc MixPairCert.pkcpL0907.K5W160_033.c2_h MixPairCert.pkcpL0907.K5W160_033.c2_rR MixPairCert.pkcpL0907.K5W160_033.c2_rI (xR K12 K8 MixPairCert.pkcpL0907.K5W160_033.c2_nw.1)).map (NPH2Z.PKF.widen K4 21747 60)) = true := by pk_fast
theorem g1 : NPH2Z.PKF.GP K4 K12 5 true [16117415281629407072, 18354969988549572112, 10808639105689190400] [80586404857991168, 91774085162078208, 144115188075855872]
    ((envMof K12 K4 11 MixPairCert.pkcpL0907.K5W160_033.c2_pc MixPairCert.pkcpL0907.K5W160_033.c2_h MixPairCert.pkcpL0907.K5W160_033.c2_rR MixPairCert.pkcpL0907.K5W160_033.c2_rI (xR K12 K8 MixPairCert.pkcpL0907.K5W160_033.c2_nw.1)).map (NPH2Z.PKF.widen K4 21747 60)) :=
  NPH2Z.PKF.gp_tree6 K4_lok rfl g1_t
theorem g0_rb : NPH2Z.PKF.rbOK 21747 60 MixPairCert.pkcpL0907.K5W160_033.c2_pc MixPairCert.pkcpL0907.K5W160_033.c2_h [16117415281629407072, 18354969988549572112, 10808639105689190400] [80586404857991168, 91774085162078208, 144115188075855872] = true := by decide +kernel
theorem g0 : NPH2Z.PKF.GP K4 K12 5 true MixPairCert.pkcpL0907.K5W160_033.c2_pc MixPairCert.pkcpL0907.K5W160_033.c2_h
    (envMof K12 K4 11 MixPairCert.pkcpL0907.K5W160_033.c2_pc MixPairCert.pkcpL0907.K5W160_033.c2_h MixPairCert.pkcpL0907.K5W160_033.c2_rR MixPairCert.pkcpL0907.K5W160_033.c2_rI (xR K12 K8 MixPairCert.pkcpL0907.K5W160_033.c2_nw.1)) :=
  NPH2Z.PKF.gp_rebox K4_lok g0_rb g1

theorem kill : ∀ m, ∀ p ∈ HVRKM.CoreP.PairZM D m true, ∃ B : Set RG.GPt, RG.RestBoxKillAll B ∧ p ∈ B :=
  NPH2Z.PKF.pairKill D K12 K8 K4 K12_lok K4_lok rfl rfl 5 rfl MixPairCert.pkcpL0907.K5W160_033.c2_pc MixPairCert.pkcpL0907.K5W160_033.c2_h MixPairCert.pkcpL0907.K5W160_033.c2_rR MixPairCert.pkcpL0907.K5W160_033.c2_rI MixPairCert.pkcpL0907.K5W160_033.c2_nw.1
    (pair_lens K12 K7 K8 K4 K12_lok K7_lok rfl 5 MixPairCert.PairProgs.prog5 MixPairCert.PairProgs.out5 MixPairCert.pkcpL0907.K5W160_033.c2_pc MixPairCert.pkcpL0907.K5W160_033.c2_h MixPairCert.pkcpL0907.K5W160_033.c2_rR MixPairCert.pkcpL0907.K5W160_033.c2_rI MixPairCert.pkcpL0907.K5W160_033.c2_nw.1 MixPairCert.pkcpL0907.K5W160_033.c2_nw.2 (0) (0) 64 7718578549066031512 6565176073591787605 16232337044795322309 MixPairCert.pkcpL0907.K5W160_033.c2_HA MixPairCert.pkcpL0907.K5W160_033.c2_HB MixPairCert.pkcpL0907.K5W160_033.c2_A2 MixPairCert.pkcpL0907.K5W160_033.c2_ok)
    (fun _ _ _ _ h => h) true g0

end NPKH2.pkcpL0907.K5W160_033_c2_B

#print axioms NPKH2.pkcpL0907.K5W160_033_c2_B.kill


/-! NPKH2.pkcpL0907.K5W160_036_c1_A (npgLeafH2, writer v33): lift A of both members of MixPairCert.pkcpL0907.K5W160_036.c1 (NPH2Z.PKF.pairKill: 1 boxes with a leaf of the pair kit, 0 members on fresh records). Standard axioms only. -/

namespace NPKH2.pkcpL0907.K5W160_036_c1_A

open MixTM5 MixTMC6 MixTMS MixTMKits5 HVRKM.CoreP

/-- the census data object of the certificate (the term of MixPairCert.pkcpL0907.K5W160_036.c1_data in the tag bundle MixPairCert.pkcpL0907B.DB_000) -/
noncomputable def D : MixPair1.PairSlot.PairCertData :=
  MixPair1.PairTM.pairData K12 K7 K8 K4 K12_lok K7_lok rfl rfl 5 MixPairCert.PairProgs.prog5 MixPairCert.PairProgs.out5 MixPairCert.PairProgs.prog5_eq MixPairCert.PairProgs.out5_eq MixPairCert.pkcpL0907.K5W160_036.c1_pc MixPairCert.pkcpL0907.K5W160_036.c1_h MixPairCert.pkcpL0907.K5W160_036.c1_rR MixPairCert.pkcpL0907.K5W160_036.c1_rI MixPairCert.pkcpL0907.K5W160_036.c1_nw.1 MixPairCert.pkcpL0907.K5W160_036.c1_nw.2 (0) (0) 64 8859315970196599362 6916777870971520019 17059236957462480903 MixPairCert.pkcpL0907.K5W160_036.c1_HA MixPairCert.pkcpL0907.K5W160_036.c1_HB MixPairCert.pkcpL0907.K5W160_036.c1_A2 MixPairCert.pkcpL0907.K5W160_036.c1_ok

theorem g1_t : NPH2Z.PKS.chkPK K4 K4_lok 5 1 2 true false (NKDCore.PKA.cL false) (.d (.m (nat_lit 17059236957462870640)))
    ((envMof K12 K4 11 MixPairCert.pkcpL0907.K5W160_036.c1_pc MixPairCert.pkcpL0907.K5W160_036.c1_h MixPairCert.pkcpL0907.K5W160_036.c1_rR MixPairCert.pkcpL0907.K5W160_036.c1_rI (xR K12 K8 MixPairCert.pkcpL0907.K5W160_036.c1_nw.1)).map (NPH2Z.PKF.widen K4 13170 60)) = true := by pk_fast
theorem g1 : NPH2Z.PKF.GP K4 K12 5 false [16040036349462487296, 18085090483237696800, 10556437526556442624] [320757960403726336, 361653590473953280, 36028797018963968]
    ((envMof K12 K4 11 MixPairCert.pkcpL0907.K5W160_036.c1_pc MixPairCert.pkcpL0907.K5W160_036.c1_h MixPairCert.pkcpL0907.K5W160_036.c1_rR MixPairCert.pkcpL0907.K5W160_036.c1_rI (xR K12 K8 MixPairCert.pkcpL0907.K5W160_036.c1_nw.1)).map (NPH2Z.PKF.widen K4 13170 60)) :=
  NPH2Z.PKF.gp_tree6 K4_lok rfl g1_t
theorem g0_rb : NPH2Z.PKF.rbOK 13170 60 MixPairCert.pkcpL0907.K5W160_036.c1_pc MixPairCert.pkcpL0907.K5W160_036.c1_h [16040036349462487296, 18085090483237696800, 10556437526556442624] [320757960403726336, 361653590473953280, 36028797018963968] = true := by decide +kernel
theorem g0 : NPH2Z.PKF.GP K4 K12 5 false MixPairCert.pkcpL0907.K5W160_036.c1_pc MixPairCert.pkcpL0907.K5W160_036.c1_h
    (envMof K12 K4 11 MixPairCert.pkcpL0907.K5W160_036.c1_pc MixPairCert.pkcpL0907.K5W160_036.c1_h MixPairCert.pkcpL0907.K5W160_036.c1_rR MixPairCert.pkcpL0907.K5W160_036.c1_rI (xR K12 K8 MixPairCert.pkcpL0907.K5W160_036.c1_nw.1)) :=
  NPH2Z.PKF.gp_rebox K4_lok g0_rb g1

theorem kill : ∀ m, ∀ p ∈ HVRKM.CoreP.PairZM D m false, ∃ B : Set RG.GPt, RG.RestBoxKillAll B ∧ p ∈ B :=
  NPH2Z.PKF.pairKill D K12 K8 K4 K12_lok K4_lok rfl rfl 5 rfl MixPairCert.pkcpL0907.K5W160_036.c1_pc MixPairCert.pkcpL0907.K5W160_036.c1_h MixPairCert.pkcpL0907.K5W160_036.c1_rR MixPairCert.pkcpL0907.K5W160_036.c1_rI MixPairCert.pkcpL0907.K5W160_036.c1_nw.1
    (pair_lens K12 K7 K8 K4 K12_lok K7_lok rfl 5 MixPairCert.PairProgs.prog5 MixPairCert.PairProgs.out5 MixPairCert.pkcpL0907.K5W160_036.c1_pc MixPairCert.pkcpL0907.K5W160_036.c1_h MixPairCert.pkcpL0907.K5W160_036.c1_rR MixPairCert.pkcpL0907.K5W160_036.c1_rI MixPairCert.pkcpL0907.K5W160_036.c1_nw.1 MixPairCert.pkcpL0907.K5W160_036.c1_nw.2 (0) (0) 64 8859315970196599362 6916777870971520019 17059236957462480903 MixPairCert.pkcpL0907.K5W160_036.c1_HA MixPairCert.pkcpL0907.K5W160_036.c1_HB MixPairCert.pkcpL0907.K5W160_036.c1_A2 MixPairCert.pkcpL0907.K5W160_036.c1_ok)
    (fun _ _ _ _ h => h) false g0

end NPKH2.pkcpL0907.K5W160_036_c1_A

#print axioms NPKH2.pkcpL0907.K5W160_036_c1_A.kill


/-! NPKH2.pkcpL0907.K5W160_036_c1_B (npgLeafH2, writer v33): lift B of both members of MixPairCert.pkcpL0907.K5W160_036.c1 (NPH2Z.PKF.pairKill: 4 boxes with a leaf of the pair kit, 0 members on fresh records). Standard axioms only. -/

namespace NPKH2.pkcpL0907.K5W160_036_c1_B

open MixTM5 MixTMC6 MixTMS MixTMKits5 HVRKM.CoreP

/-- the census data object of the certificate (the term of MixPairCert.pkcpL0907.K5W160_036.c1_data in the tag bundle MixPairCert.pkcpL0907B.DB_000) -/
noncomputable def D : MixPair1.PairSlot.PairCertData :=
  MixPair1.PairTM.pairData K12 K7 K8 K4 K12_lok K7_lok rfl rfl 5 MixPairCert.PairProgs.prog5 MixPairCert.PairProgs.out5 MixPairCert.PairProgs.prog5_eq MixPairCert.PairProgs.out5_eq MixPairCert.pkcpL0907.K5W160_036.c1_pc MixPairCert.pkcpL0907.K5W160_036.c1_h MixPairCert.pkcpL0907.K5W160_036.c1_rR MixPairCert.pkcpL0907.K5W160_036.c1_rI MixPairCert.pkcpL0907.K5W160_036.c1_nw.1 MixPairCert.pkcpL0907.K5W160_036.c1_nw.2 (0) (0) 64 8859315970196599362 6916777870971520019 17059236957462480903 MixPairCert.pkcpL0907.K5W160_036.c1_HA MixPairCert.pkcpL0907.K5W160_036.c1_HB MixPairCert.pkcpL0907.K5W160_036.c1_A2 MixPairCert.pkcpL0907.K5W160_036.c1_ok

theorem g2_a : MixHoTM1h1.KInclK.parBk 3 [(1, false)] [16040036349462487296, 18085090483237696800, 10556437526556442624] [320757960403726336, 361653590473953280, 36028797018963968] [16040036349462487296, 17904263688000720160, 10556437526556442624] [320757960403726336, 180826795236976640, 36028797018963968] = true := by decide +kernel
theorem g2_b : MixHoTM1h1.KInclK.parBk 3 [(1, true)] [16040036349462487296, 18085090483237696800, 10556437526556442624] [320757960403726336, 361653590473953280, 36028797018963968] [16040036349462487296, 18265917278474673440, 10556437526556442624] [320757960403726336, 180826795236976640, 36028797018963968] = true := by decide +kernel
theorem g4_a : MixHoTM1h1.KInclK.parBk 3 [(0, false)] [16040036349462487296, 17904263688000720160, 10556437526556442624] [320757960403726336, 180826795236976640, 36028797018963968] [15879657369260624128, 17904263688000720160, 10556437526556442624] [160378980201863168, 180826795236976640, 36028797018963968] = true := by decide +kernel
theorem g4_b : MixHoTM1h1.KInclK.parBk 3 [(0, true)] [16040036349462487296, 17904263688000720160, 10556437526556442624] [320757960403726336, 180826795236976640, 36028797018963968] [16200415329664350464, 17904263688000720160, 10556437526556442624] [160378980201863168, 180826795236976640, 36028797018963968] = true := by decide +kernel
theorem g5_t : NPH2Z.PKS.chkPK K4 K4_lok 5 1 2 false true (NKDCore.PKA.cL true) (.d (.m (nat_lit 13848406612913076179)))
    ((((envMof K12 K4 11 MixPairCert.pkcpL0907.K5W160_036.c1_pc MixPairCert.pkcpL0907.K5W160_036.c1_h MixPairCert.pkcpL0907.K5W160_036.c1_rR MixPairCert.pkcpL0907.K5W160_036.c1_rI (xR K12 K8 MixPairCert.pkcpL0907.K5W160_036.c1_nw.1)).map (NPH2Z.PKF.widen K4 13170 60)).map (cres K4 1 false)).map (cres K4 0 false)) = true := by pk_fast
theorem g5 : NPH2Z.PKF.GP K4 K12 5 true [15879657369260624128, 17904263688000720160, 10556437526556442624] [160378980201863168, 180826795236976640, 36028797018963968]
    ((((envMof K12 K4 11 MixPairCert.pkcpL0907.K5W160_036.c1_pc MixPairCert.pkcpL0907.K5W160_036.c1_h MixPairCert.pkcpL0907.K5W160_036.c1_rR MixPairCert.pkcpL0907.K5W160_036.c1_rI (xR K12 K8 MixPairCert.pkcpL0907.K5W160_036.c1_nw.1)).map (NPH2Z.PKF.widen K4 13170 60)).map (cres K4 1 false)).map (cres K4 0 false)) :=
  NPH2Z.PKF.gp_tree6 K4_lok rfl g5_t
theorem g6_t : NPH2Z.PKS.chkPK K4 K4_lok 5 1 2 false true (NKDCore.PKA.cL true) (.d (.m (nat_lit 10852039382097987494)))
    ((((envMof K12 K4 11 MixPairCert.pkcpL0907.K5W160_036.c1_pc MixPairCert.pkcpL0907.K5W160_036.c1_h MixPairCert.pkcpL0907.K5W160_036.c1_rR MixPairCert.pkcpL0907.K5W160_036.c1_rI (xR K12 K8 MixPairCert.pkcpL0907.K5W160_036.c1_nw.1)).map (NPH2Z.PKF.widen K4 13170 60)).map (cres K4 1 false)).map (cres K4 0 true)) = true := by pk_fast
theorem g6 : NPH2Z.PKF.GP K4 K12 5 true [16200415329664350464, 17904263688000720160, 10556437526556442624] [160378980201863168, 180826795236976640, 36028797018963968]
    ((((envMof K12 K4 11 MixPairCert.pkcpL0907.K5W160_036.c1_pc MixPairCert.pkcpL0907.K5W160_036.c1_h MixPairCert.pkcpL0907.K5W160_036.c1_rR MixPairCert.pkcpL0907.K5W160_036.c1_rI (xR K12 K8 MixPairCert.pkcpL0907.K5W160_036.c1_nw.1)).map (NPH2Z.PKF.widen K4 13170 60)).map (cres K4 1 false)).map (cres K4 0 true)) :=
  NPH2Z.PKF.gp_tree6 K4_lok rfl g6_t
theorem g3 : NPH2Z.PKF.GP K4 K12 5 true [16040036349462487296, 17904263688000720160, 10556437526556442624] [320757960403726336, 180826795236976640, 36028797018963968]
    (((envMof K12 K4 11 MixPairCert.pkcpL0907.K5W160_036.c1_pc MixPairCert.pkcpL0907.K5W160_036.c1_h MixPairCert.pkcpL0907.K5W160_036.c1_rR MixPairCert.pkcpL0907.K5W160_036.c1_rI (xR K12 K8 MixPairCert.pkcpL0907.K5W160_036.c1_nw.1)).map (NPH2Z.PKF.widen K4 13170 60)).map (cres K4 1 false)) :=
  NPH2Z.PKF.gp_split K4_lok (by decide) g4_a g4_b g5 g6
theorem g8_a : MixHoTM1h1.KInclK.parBk 3 [(0, false)] [16040036349462487296, 18265917278474673440, 10556437526556442624] [320757960403726336, 180826795236976640, 36028797018963968] [15879657369260624128, 18265917278474673440, 10556437526556442624] [160378980201863168, 180826795236976640, 36028797018963968] = true := by decide +kernel
theorem g8_b : MixHoTM1h1.KInclK.parBk 3 [(0, true)] [16040036349462487296, 18265917278474673440, 10556437526556442624] [320757960403726336, 180826795236976640, 36028797018963968] [16200415329664350464, 18265917278474673440, 10556437526556442624] [160378980201863168, 180826795236976640, 36028797018963968] = true := by decide +kernel
theorem g9_t : NPH2Z.PKS.chkPK K4 K4_lok 5 1 2 false true (NKDCore.PKA.cL true) (.d (.m (nat_lit 16670074223622124242)))
    ((((envMof K12 K4 11 MixPairCert.pkcpL0907.K5W160_036.c1_pc MixPairCert.pkcpL0907.K5W160_036.c1_h MixPairCert.pkcpL0907.K5W160_036.c1_rR MixPairCert.pkcpL0907.K5W160_036.c1_rI (xR K12 K8 MixPairCert.pkcpL0907.K5W160_036.c1_nw.1)).map (NPH2Z.PKF.widen K4 13170 60)).map (cres K4 1 true)).map (cres K4 0 false)) = true := by pk_fast
theorem g9 : NPH2Z.PKF.GP K4 K12 5 true [15879657369260624128, 18265917278474673440, 10556437526556442624] [160378980201863168, 180826795236976640, 36028797018963968]
    ((((envMof K12 K4 11 MixPairCert.pkcpL0907.K5W160_036.c1_pc MixPairCert.pkcpL0907.K5W160_036.c1_h MixPairCert.pkcpL0907.K5W160_036.c1_rR MixPairCert.pkcpL0907.K5W160_036.c1_rI (xR K12 K8 MixPairCert.pkcpL0907.K5W160_036.c1_nw.1)).map (NPH2Z.PKF.widen K4 13170 60)).map (cres K4 1 true)).map (cres K4 0 false)) :=
  NPH2Z.PKF.gp_tree6 K4_lok rfl g9_t
theorem g10_t : NPH2Z.PKS.chkPK K4 K4_lok 5 1 2 false true (NKDCore.PKA.cL true) (.d (.m (nat_lit 13789995018900635972)))
    ((((envMof K12 K4 11 MixPairCert.pkcpL0907.K5W160_036.c1_pc MixPairCert.pkcpL0907.K5W160_036.c1_h MixPairCert.pkcpL0907.K5W160_036.c1_rR MixPairCert.pkcpL0907.K5W160_036.c1_rI (xR K12 K8 MixPairCert.pkcpL0907.K5W160_036.c1_nw.1)).map (NPH2Z.PKF.widen K4 13170 60)).map (cres K4 1 true)).map (cres K4 0 true)) = true := by pk_fast
theorem g10 : NPH2Z.PKF.GP K4 K12 5 true [16200415329664350464, 18265917278474673440, 10556437526556442624] [160378980201863168, 180826795236976640, 36028797018963968]
    ((((envMof K12 K4 11 MixPairCert.pkcpL0907.K5W160_036.c1_pc MixPairCert.pkcpL0907.K5W160_036.c1_h MixPairCert.pkcpL0907.K5W160_036.c1_rR MixPairCert.pkcpL0907.K5W160_036.c1_rI (xR K12 K8 MixPairCert.pkcpL0907.K5W160_036.c1_nw.1)).map (NPH2Z.PKF.widen K4 13170 60)).map (cres K4 1 true)).map (cres K4 0 true)) :=
  NPH2Z.PKF.gp_tree6 K4_lok rfl g10_t
theorem g7 : NPH2Z.PKF.GP K4 K12 5 true [16040036349462487296, 18265917278474673440, 10556437526556442624] [320757960403726336, 180826795236976640, 36028797018963968]
    (((envMof K12 K4 11 MixPairCert.pkcpL0907.K5W160_036.c1_pc MixPairCert.pkcpL0907.K5W160_036.c1_h MixPairCert.pkcpL0907.K5W160_036.c1_rR MixPairCert.pkcpL0907.K5W160_036.c1_rI (xR K12 K8 MixPairCert.pkcpL0907.K5W160_036.c1_nw.1)).map (NPH2Z.PKF.widen K4 13170 60)).map (cres K4 1 true)) :=
  NPH2Z.PKF.gp_split K4_lok (by decide) g8_a g8_b g9 g10
theorem g1 : NPH2Z.PKF.GP K4 K12 5 true [16040036349462487296, 18085090483237696800, 10556437526556442624] [320757960403726336, 361653590473953280, 36028797018963968]
    ((envMof K12 K4 11 MixPairCert.pkcpL0907.K5W160_036.c1_pc MixPairCert.pkcpL0907.K5W160_036.c1_h MixPairCert.pkcpL0907.K5W160_036.c1_rR MixPairCert.pkcpL0907.K5W160_036.c1_rI (xR K12 K8 MixPairCert.pkcpL0907.K5W160_036.c1_nw.1)).map (NPH2Z.PKF.widen K4 13170 60)) :=
  NPH2Z.PKF.gp_split K4_lok (by decide) g2_a g2_b g3 g7
theorem g0_rb : NPH2Z.PKF.rbOK 13170 60 MixPairCert.pkcpL0907.K5W160_036.c1_pc MixPairCert.pkcpL0907.K5W160_036.c1_h [16040036349462487296, 18085090483237696800, 10556437526556442624] [320757960403726336, 361653590473953280, 36028797018963968] = true := by decide +kernel
theorem g0 : NPH2Z.PKF.GP K4 K12 5 true MixPairCert.pkcpL0907.K5W160_036.c1_pc MixPairCert.pkcpL0907.K5W160_036.c1_h
    (envMof K12 K4 11 MixPairCert.pkcpL0907.K5W160_036.c1_pc MixPairCert.pkcpL0907.K5W160_036.c1_h MixPairCert.pkcpL0907.K5W160_036.c1_rR MixPairCert.pkcpL0907.K5W160_036.c1_rI (xR K12 K8 MixPairCert.pkcpL0907.K5W160_036.c1_nw.1)) :=
  NPH2Z.PKF.gp_rebox K4_lok g0_rb g1

theorem kill : ∀ m, ∀ p ∈ HVRKM.CoreP.PairZM D m true, ∃ B : Set RG.GPt, RG.RestBoxKillAll B ∧ p ∈ B :=
  NPH2Z.PKF.pairKill D K12 K8 K4 K12_lok K4_lok rfl rfl 5 rfl MixPairCert.pkcpL0907.K5W160_036.c1_pc MixPairCert.pkcpL0907.K5W160_036.c1_h MixPairCert.pkcpL0907.K5W160_036.c1_rR MixPairCert.pkcpL0907.K5W160_036.c1_rI MixPairCert.pkcpL0907.K5W160_036.c1_nw.1
    (pair_lens K12 K7 K8 K4 K12_lok K7_lok rfl 5 MixPairCert.PairProgs.prog5 MixPairCert.PairProgs.out5 MixPairCert.pkcpL0907.K5W160_036.c1_pc MixPairCert.pkcpL0907.K5W160_036.c1_h MixPairCert.pkcpL0907.K5W160_036.c1_rR MixPairCert.pkcpL0907.K5W160_036.c1_rI MixPairCert.pkcpL0907.K5W160_036.c1_nw.1 MixPairCert.pkcpL0907.K5W160_036.c1_nw.2 (0) (0) 64 8859315970196599362 6916777870971520019 17059236957462480903 MixPairCert.pkcpL0907.K5W160_036.c1_HA MixPairCert.pkcpL0907.K5W160_036.c1_HB MixPairCert.pkcpL0907.K5W160_036.c1_A2 MixPairCert.pkcpL0907.K5W160_036.c1_ok)
    (fun _ _ _ _ h => h) true g0

end NPKH2.pkcpL0907.K5W160_036_c1_B

#print axioms NPKH2.pkcpL0907.K5W160_036_c1_B.kill


/-! NPKH2.pkcpL0907.K5W160_036_c2_A (npgLeafH2, writer v33): lift A of both members of MixPairCert.pkcpL0907.K5W160_036.c2 (NPH2Z.PKF.pairKill: 1 boxes with a leaf of the pair kit, 0 members on fresh records). Standard axioms only. -/

namespace NPKH2.pkcpL0907.K5W160_036_c2_A

open MixTM5 MixTMC6 MixTMS MixTMKits5 HVRKM.CoreP

/-- the census data object of the certificate (the term of MixPairCert.pkcpL0907.K5W160_036.c2_data in the tag bundle MixPairCert.pkcpL0907B.DB_000) -/
noncomputable def D : MixPair1.PairSlot.PairCertData :=
  MixPair1.PairTM.pairData K12 K7 K8 K4 K12_lok K7_lok rfl rfl 5 MixPairCert.PairProgs.prog5 MixPairCert.PairProgs.out5 MixPairCert.PairProgs.prog5_eq MixPairCert.PairProgs.out5_eq MixPairCert.pkcpL0907.K5W160_036.c2_pc MixPairCert.pkcpL0907.K5W160_036.c2_h MixPairCert.pkcpL0907.K5W160_036.c2_rR MixPairCert.pkcpL0907.K5W160_036.c2_rI MixPairCert.pkcpL0907.K5W160_036.c2_nw.1 MixPairCert.pkcpL0907.K5W160_036.c2_nw.2 (0) (0) 64 7225835292149425310 8044459074990971555 16783539916264609757 MixPairCert.pkcpL0907.K5W160_036.c2_HA MixPairCert.pkcpL0907.K5W160_036.c2_HB MixPairCert.pkcpL0907.K5W160_036.c2_A2 MixPairCert.pkcpL0907.K5W160_036.c2_ok

theorem g1_t : NPH2Z.PKS.chkPK K4 K4_lok 5 1 2 true false (NKDCore.PKA.cL false) (.d (.m (nat_lit 16783539916265336807)))
    ((envMof K12 K4 11 MixPairCert.pkcpL0907.K5W160_036.c2_pc MixPairCert.pkcpL0907.K5W160_036.c2_h MixPairCert.pkcpL0907.K5W160_036.c2_rR MixPairCert.pkcpL0907.K5W160_036.c2_rI (xR K12 K8 MixPairCert.pkcpL0907.K5W160_036.c2_nw.1)).map (NPH2Z.PKF.widen K4 24972 60)) = true := by pk_fast
theorem g1 : NPH2Z.PKF.GP K4 K12 5 false [16040036349462487296, 18172334985634472928, 10520408729537478656] [320757960403726336, 90860917757218816, 144115188075855872]
    ((envMof K12 K4 11 MixPairCert.pkcpL0907.K5W160_036.c2_pc MixPairCert.pkcpL0907.K5W160_036.c2_h MixPairCert.pkcpL0907.K5W160_036.c2_rR MixPairCert.pkcpL0907.K5W160_036.c2_rI (xR K12 K8 MixPairCert.pkcpL0907.K5W160_036.c2_nw.1)).map (NPH2Z.PKF.widen K4 24972 60)) :=
  NPH2Z.PKF.gp_tree6 K4_lok rfl g1_t
theorem g0_rb : NPH2Z.PKF.rbOK 24972 60 MixPairCert.pkcpL0907.K5W160_036.c2_pc MixPairCert.pkcpL0907.K5W160_036.c2_h [16040036349462487296, 18172334985634472928, 10520408729537478656] [320757960403726336, 90860917757218816, 144115188075855872] = true := by decide +kernel
theorem g0 : NPH2Z.PKF.GP K4 K12 5 false MixPairCert.pkcpL0907.K5W160_036.c2_pc MixPairCert.pkcpL0907.K5W160_036.c2_h
    (envMof K12 K4 11 MixPairCert.pkcpL0907.K5W160_036.c2_pc MixPairCert.pkcpL0907.K5W160_036.c2_h MixPairCert.pkcpL0907.K5W160_036.c2_rR MixPairCert.pkcpL0907.K5W160_036.c2_rI (xR K12 K8 MixPairCert.pkcpL0907.K5W160_036.c2_nw.1)) :=
  NPH2Z.PKF.gp_rebox K4_lok g0_rb g1

theorem kill : ∀ m, ∀ p ∈ HVRKM.CoreP.PairZM D m false, ∃ B : Set RG.GPt, RG.RestBoxKillAll B ∧ p ∈ B :=
  NPH2Z.PKF.pairKill D K12 K8 K4 K12_lok K4_lok rfl rfl 5 rfl MixPairCert.pkcpL0907.K5W160_036.c2_pc MixPairCert.pkcpL0907.K5W160_036.c2_h MixPairCert.pkcpL0907.K5W160_036.c2_rR MixPairCert.pkcpL0907.K5W160_036.c2_rI MixPairCert.pkcpL0907.K5W160_036.c2_nw.1
    (pair_lens K12 K7 K8 K4 K12_lok K7_lok rfl 5 MixPairCert.PairProgs.prog5 MixPairCert.PairProgs.out5 MixPairCert.pkcpL0907.K5W160_036.c2_pc MixPairCert.pkcpL0907.K5W160_036.c2_h MixPairCert.pkcpL0907.K5W160_036.c2_rR MixPairCert.pkcpL0907.K5W160_036.c2_rI MixPairCert.pkcpL0907.K5W160_036.c2_nw.1 MixPairCert.pkcpL0907.K5W160_036.c2_nw.2 (0) (0) 64 7225835292149425310 8044459074990971555 16783539916264609757 MixPairCert.pkcpL0907.K5W160_036.c2_HA MixPairCert.pkcpL0907.K5W160_036.c2_HB MixPairCert.pkcpL0907.K5W160_036.c2_A2 MixPairCert.pkcpL0907.K5W160_036.c2_ok)
    (fun _ _ _ _ h => h) false g0

end NPKH2.pkcpL0907.K5W160_036_c2_A

#print axioms NPKH2.pkcpL0907.K5W160_036_c2_A.kill


/-! NPKH2.pkcpL0907.K5W160_036_c2_B (npgLeafH2, writer v33): lift B of both members of MixPairCert.pkcpL0907.K5W160_036.c2 (NPH2Z.PKF.pairKill: 3 boxes with a leaf of the pair kit, 0 members on fresh records). Standard axioms only. -/

namespace NPKH2.pkcpL0907.K5W160_036_c2_B

open MixTM5 MixTMC6 MixTMS MixTMKits5 HVRKM.CoreP

/-- the census data object of the certificate (the term of MixPairCert.pkcpL0907.K5W160_036.c2_data in the tag bundle MixPairCert.pkcpL0907B.DB_000) -/
noncomputable def D : MixPair1.PairSlot.PairCertData :=
  MixPair1.PairTM.pairData K12 K7 K8 K4 K12_lok K7_lok rfl rfl 5 MixPairCert.PairProgs.prog5 MixPairCert.PairProgs.out5 MixPairCert.PairProgs.prog5_eq MixPairCert.PairProgs.out5_eq MixPairCert.pkcpL0907.K5W160_036.c2_pc MixPairCert.pkcpL0907.K5W160_036.c2_h MixPairCert.pkcpL0907.K5W160_036.c2_rR MixPairCert.pkcpL0907.K5W160_036.c2_rI MixPairCert.pkcpL0907.K5W160_036.c2_nw.1 MixPairCert.pkcpL0907.K5W160_036.c2_nw.2 (0) (0) 64 7225835292149425310 8044459074990971555 16783539916264609757 MixPairCert.pkcpL0907.K5W160_036.c2_HA MixPairCert.pkcpL0907.K5W160_036.c2_HB MixPairCert.pkcpL0907.K5W160_036.c2_A2 MixPairCert.pkcpL0907.K5W160_036.c2_ok

theorem g2_a : MixHoTM1h1.KInclK.parBk 3 [(0, false)] [16040036349462487296, 18172334985634472928, 10520408729537478656] [320757960403726336, 90860917757218816, 144115188075855872] [15879657369260624128, 18172334985634472928, 10520408729537478656] [160378980201863168, 90860917757218816, 144115188075855872] = true := by decide +kernel
theorem g2_b : MixHoTM1h1.KInclK.parBk 3 [(0, true)] [16040036349462487296, 18172334985634472928, 10520408729537478656] [320757960403726336, 90860917757218816, 144115188075855872] [16200415329664350464, 18172334985634472928, 10520408729537478656] [160378980201863168, 90860917757218816, 144115188075855872] = true := by decide +kernel
theorem g4_a : MixHoTM1h1.KInclK.parBk 3 [(2, false)] [15879657369260624128, 18172334985634472928, 10520408729537478656] [160378980201863168, 90860917757218816, 144115188075855872] [15879657369260624128, 18172334985634472928, 10448351135499550720] [160378980201863168, 90860917757218816, 72057594037927936] = true := by decide +kernel
theorem g4_b : MixHoTM1h1.KInclK.parBk 3 [(2, true)] [15879657369260624128, 18172334985634472928, 10520408729537478656] [160378980201863168, 90860917757218816, 144115188075855872] [15879657369260624128, 18172334985634472928, 10592466323575406592] [160378980201863168, 90860917757218816, 72057594037927936] = true := by decide +kernel
theorem g5_t : NPH2Z.PKS.chkPK K4 K4_lok 5 1 2 false true (NKDCore.PKA.cL true) (.d (.m (nat_lit 13689253443310906722)))
    ((((envMof K12 K4 11 MixPairCert.pkcpL0907.K5W160_036.c2_pc MixPairCert.pkcpL0907.K5W160_036.c2_h MixPairCert.pkcpL0907.K5W160_036.c2_rR MixPairCert.pkcpL0907.K5W160_036.c2_rI (xR K12 K8 MixPairCert.pkcpL0907.K5W160_036.c2_nw.1)).map (NPH2Z.PKF.widen K4 24972 60)).map (cres K4 0 false)).map (cres K4 2 false)) = true := by pk_fast
theorem g5 : NPH2Z.PKF.GP K4 K12 5 true [15879657369260624128, 18172334985634472928, 10448351135499550720] [160378980201863168, 90860917757218816, 72057594037927936]
    ((((envMof K12 K4 11 MixPairCert.pkcpL0907.K5W160_036.c2_pc MixPairCert.pkcpL0907.K5W160_036.c2_h MixPairCert.pkcpL0907.K5W160_036.c2_rR MixPairCert.pkcpL0907.K5W160_036.c2_rI (xR K12 K8 MixPairCert.pkcpL0907.K5W160_036.c2_nw.1)).map (NPH2Z.PKF.widen K4 24972 60)).map (cres K4 0 false)).map (cres K4 2 false)) :=
  NPH2Z.PKF.gp_tree6 K4_lok rfl g5_t
theorem g6_t : NPH2Z.PKS.chkPK K4 K4_lok 5 1 2 false true (NKDCore.PKA.cL true) (.d (.m (nat_lit 16757127633433762682)))
    ((((envMof K12 K4 11 MixPairCert.pkcpL0907.K5W160_036.c2_pc MixPairCert.pkcpL0907.K5W160_036.c2_h MixPairCert.pkcpL0907.K5W160_036.c2_rR MixPairCert.pkcpL0907.K5W160_036.c2_rI (xR K12 K8 MixPairCert.pkcpL0907.K5W160_036.c2_nw.1)).map (NPH2Z.PKF.widen K4 24972 60)).map (cres K4 0 false)).map (cres K4 2 true)) = true := by pk_fast
theorem g6 : NPH2Z.PKF.GP K4 K12 5 true [15879657369260624128, 18172334985634472928, 10592466323575406592] [160378980201863168, 90860917757218816, 72057594037927936]
    ((((envMof K12 K4 11 MixPairCert.pkcpL0907.K5W160_036.c2_pc MixPairCert.pkcpL0907.K5W160_036.c2_h MixPairCert.pkcpL0907.K5W160_036.c2_rR MixPairCert.pkcpL0907.K5W160_036.c2_rI (xR K12 K8 MixPairCert.pkcpL0907.K5W160_036.c2_nw.1)).map (NPH2Z.PKF.widen K4 24972 60)).map (cres K4 0 false)).map (cres K4 2 true)) :=
  NPH2Z.PKF.gp_tree6 K4_lok rfl g6_t
theorem g3 : NPH2Z.PKF.GP K4 K12 5 true [15879657369260624128, 18172334985634472928, 10520408729537478656] [160378980201863168, 90860917757218816, 144115188075855872]
    (((envMof K12 K4 11 MixPairCert.pkcpL0907.K5W160_036.c2_pc MixPairCert.pkcpL0907.K5W160_036.c2_h MixPairCert.pkcpL0907.K5W160_036.c2_rR MixPairCert.pkcpL0907.K5W160_036.c2_rI (xR K12 K8 MixPairCert.pkcpL0907.K5W160_036.c2_nw.1)).map (NPH2Z.PKF.widen K4 24972 60)).map (cres K4 0 false)) :=
  NPH2Z.PKF.gp_split K4_lok (by decide) g4_a g4_b g5 g6
theorem g7_t : NPH2Z.PKS.chkPK K4 K4_lok 5 1 2 false true (NKDCore.PKA.cL true) (.d (.m (nat_lit 13908467829798269738)))
    (((envMof K12 K4 11 MixPairCert.pkcpL0907.K5W160_036.c2_pc MixPairCert.pkcpL0907.K5W160_036.c2_h MixPairCert.pkcpL0907.K5W160_036.c2_rR MixPairCert.pkcpL0907.K5W160_036.c2_rI (xR K12 K8 MixPairCert.pkcpL0907.K5W160_036.c2_nw.1)).map (NPH2Z.PKF.widen K4 24972 60)).map (cres K4 0 true)) = true := by pk_fast
theorem g7 : NPH2Z.PKF.GP K4 K12 5 true [16200415329664350464, 18172334985634472928, 10520408729537478656] [160378980201863168, 90860917757218816, 144115188075855872]
    (((envMof K12 K4 11 MixPairCert.pkcpL0907.K5W160_036.c2_pc MixPairCert.pkcpL0907.K5W160_036.c2_h MixPairCert.pkcpL0907.K5W160_036.c2_rR MixPairCert.pkcpL0907.K5W160_036.c2_rI (xR K12 K8 MixPairCert.pkcpL0907.K5W160_036.c2_nw.1)).map (NPH2Z.PKF.widen K4 24972 60)).map (cres K4 0 true)) :=
  NPH2Z.PKF.gp_tree6 K4_lok rfl g7_t
theorem g1 : NPH2Z.PKF.GP K4 K12 5 true [16040036349462487296, 18172334985634472928, 10520408729537478656] [320757960403726336, 90860917757218816, 144115188075855872]
    ((envMof K12 K4 11 MixPairCert.pkcpL0907.K5W160_036.c2_pc MixPairCert.pkcpL0907.K5W160_036.c2_h MixPairCert.pkcpL0907.K5W160_036.c2_rR MixPairCert.pkcpL0907.K5W160_036.c2_rI (xR K12 K8 MixPairCert.pkcpL0907.K5W160_036.c2_nw.1)).map (NPH2Z.PKF.widen K4 24972 60)) :=
  NPH2Z.PKF.gp_split K4_lok (by decide) g2_a g2_b g3 g7
theorem g0_rb : NPH2Z.PKF.rbOK 24972 60 MixPairCert.pkcpL0907.K5W160_036.c2_pc MixPairCert.pkcpL0907.K5W160_036.c2_h [16040036349462487296, 18172334985634472928, 10520408729537478656] [320757960403726336, 90860917757218816, 144115188075855872] = true := by decide +kernel
theorem g0 : NPH2Z.PKF.GP K4 K12 5 true MixPairCert.pkcpL0907.K5W160_036.c2_pc MixPairCert.pkcpL0907.K5W160_036.c2_h
    (envMof K12 K4 11 MixPairCert.pkcpL0907.K5W160_036.c2_pc MixPairCert.pkcpL0907.K5W160_036.c2_h MixPairCert.pkcpL0907.K5W160_036.c2_rR MixPairCert.pkcpL0907.K5W160_036.c2_rI (xR K12 K8 MixPairCert.pkcpL0907.K5W160_036.c2_nw.1)) :=
  NPH2Z.PKF.gp_rebox K4_lok g0_rb g1

theorem kill : ∀ m, ∀ p ∈ HVRKM.CoreP.PairZM D m true, ∃ B : Set RG.GPt, RG.RestBoxKillAll B ∧ p ∈ B :=
  NPH2Z.PKF.pairKill D K12 K8 K4 K12_lok K4_lok rfl rfl 5 rfl MixPairCert.pkcpL0907.K5W160_036.c2_pc MixPairCert.pkcpL0907.K5W160_036.c2_h MixPairCert.pkcpL0907.K5W160_036.c2_rR MixPairCert.pkcpL0907.K5W160_036.c2_rI MixPairCert.pkcpL0907.K5W160_036.c2_nw.1
    (pair_lens K12 K7 K8 K4 K12_lok K7_lok rfl 5 MixPairCert.PairProgs.prog5 MixPairCert.PairProgs.out5 MixPairCert.pkcpL0907.K5W160_036.c2_pc MixPairCert.pkcpL0907.K5W160_036.c2_h MixPairCert.pkcpL0907.K5W160_036.c2_rR MixPairCert.pkcpL0907.K5W160_036.c2_rI MixPairCert.pkcpL0907.K5W160_036.c2_nw.1 MixPairCert.pkcpL0907.K5W160_036.c2_nw.2 (0) (0) 64 7225835292149425310 8044459074990971555 16783539916264609757 MixPairCert.pkcpL0907.K5W160_036.c2_HA MixPairCert.pkcpL0907.K5W160_036.c2_HB MixPairCert.pkcpL0907.K5W160_036.c2_A2 MixPairCert.pkcpL0907.K5W160_036.c2_ok)
    (fun _ _ _ _ h => h) true g0

end NPKH2.pkcpL0907.K5W160_036_c2_B

#print axioms NPKH2.pkcpL0907.K5W160_036_c2_B.kill

import NPH2Z.PairKillZV13
import PLK.PairV3
import PKF.KitF5
import LNGC.CastV1
import MixPairCert.pkcpL997950.K1W160_000
import MixPair1.PairTMDataV1
import MixPairCert.PairProgEqV1
import MixTMKitLok160V1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0



/-! NPKH2.pkcpL997950.K1W160_000_c0_A (npgLeafH2, writer v33): lift A of both members of MixPairCert.pkcpL997950.K1W160_000.c0 (NPH2Z.PKF.pairKill: 2 boxes with a leaf of the pair kit, 0 members on fresh records). Standard axioms only. -/

namespace NPKH2.pkcpL997950.K1W160_000_c0_A

open MixTM5 MixTMC6 MixTMS MixTMKits5 HVRKM.CoreP

/-- the census data object of the certificate (the term of MixPairCert.pkcpL997950.K1W160_000.c0_data in the tag bundle MixPairCert.pkcpL997950B.DB_000) -/
noncomputable def D : MixPair1.PairSlot.PairCertData :=
  MixPair1.PairTM.pairData K12 K7 K8 K4 K12_lok K7_lok rfl rfl 1 MixPairCert.PairProgs.prog1 MixPairCert.PairProgs.out1 MixPairCert.PairProgs.prog1_eq MixPairCert.PairProgs.out1_eq MixPairCert.pkcpL997950.K1W160_000.c0_pc MixPairCert.pkcpL997950.K1W160_000.c0_h MixPairCert.pkcpL997950.K1W160_000.c0_rR MixPairCert.pkcpL997950.K1W160_000.c0_rI MixPairCert.pkcpL997950.K1W160_000.c0_nw.1 MixPairCert.pkcpL997950.K1W160_000.c0_nw.2 (5573351922445010952) (738580938384601482) 64 581034121348765183 496851156278899625 3536677406945484975 MixPairCert.pkcpL997950.K1W160_000.c0_HA MixPairCert.pkcpL997950.K1W160_000.c0_HB MixPairCert.pkcpL997950.K1W160_000.c0_A2 MixPairCert.pkcpL997950.K1W160_000.c0_ok

theorem g2_r : (NPH2Z.PKS.rootSOK K4 K4_lok false ((((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c0_pc MixPairCert.pkcpL997950.K1W160_000.c0_h MixPairCert.pkcpL997950.K1W160_000.c0_rR MixPairCert.pkcpL997950.K1W160_000.c0_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c0_nw.1)).map (NPH2Z.PKF.widen K8 4839186 60)).map (ccast K8 K4)).getD 13 MixTM5.czero) &&
    NPH2Z.PKS.shOK K4 ((((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c0_pc MixPairCert.pkcpL997950.K1W160_000.c0_h MixPairCert.pkcpL997950.K1W160_000.c0_rR MixPairCert.pkcpL997950.K1W160_000.c0_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c0_nw.1)).map (NPH2Z.PKF.widen K8 4839186 60)).map (ccast K8 K4)).getD 13 MixTM5.czero) (NPH2Z.PKS.rootS K4 K4_lok false ((((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c0_pc MixPairCert.pkcpL997950.K1W160_000.c0_h MixPairCert.pkcpL997950.K1W160_000.c0_rR MixPairCert.pkcpL997950.K1W160_000.c0_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c0_nw.1)).map (NPH2Z.PKF.widen K8 4839186 60)).map (ccast K8 K4)).getD 13 MixTM5.czero)) (Int.ofNat (nat_lit 5573351922445010952)) (Int.ofNat (nat_lit 738580938384601482)) (nat_lit 977489689514723503) (nat_lit 895422801114636764) (nat_lit 3749164834876451189) (nat_lit 6700417565271112) (nat_lit 16556583125049489)) = true := by pk_fast
theorem g3_t : NPH2Z.PKS.chkST K4 K4_lok 1 3 1 true false (NKDCore.PKA.cL false) (.d (.m (nat_lit 23414544402003212)))
    (NPH2Z.PKS.shiftE K4 1 (((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c0_pc MixPairCert.pkcpL997950.K1W160_000.c0_h MixPairCert.pkcpL997950.K1W160_000.c0_rR MixPairCert.pkcpL997950.K1W160_000.c0_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c0_nw.1)).map (NPH2Z.PKF.widen K8 4839186 60)).map (ccast K8 K4)) (NPH2Z.PKS.rootS K4 K4_lok false ((((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c0_pc MixPairCert.pkcpL997950.K1W160_000.c0_h MixPairCert.pkcpL997950.K1W160_000.c0_rR MixPairCert.pkcpL997950.K1W160_000.c0_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c0_nw.1)).map (NPH2Z.PKF.widen K8 4839186 60)).map (ccast K8 K4)).getD 13 MixTM5.czero)) (nat_lit 16556583125049489) false) = true := by pk_fast
theorem g3 : NPH2Z.PKF.GM K4 K12 1 false [2842191560372986448, 16233474391083378144, 17793722127740829696] [888184835805184, 5072960584175616, 4503599627370496]
    (NPH2Z.PKS.shiftE K4 1 (((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c0_pc MixPairCert.pkcpL997950.K1W160_000.c0_h MixPairCert.pkcpL997950.K1W160_000.c0_rR MixPairCert.pkcpL997950.K1W160_000.c0_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c0_nw.1)).map (NPH2Z.PKF.widen K8 4839186 60)).map (ccast K8 K4)) (NPH2Z.PKS.rootS K4 K4_lok false ((((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c0_pc MixPairCert.pkcpL997950.K1W160_000.c0_h MixPairCert.pkcpL997950.K1W160_000.c0_rR MixPairCert.pkcpL997950.K1W160_000.c0_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c0_nw.1)).map (NPH2Z.PKF.widen K8 4839186 60)).map (ccast K8 K4)).getD 13 MixTM5.czero)) (nat_lit 16556583125049489) false) :=
  NPH2Z.PKF.gm_tree K4_lok rfl g3_t
theorem g4_t : NPH2Z.PKS.chkST K4 K4_lok 1 3 1 true false (NKDCore.PKA.cL false) (.d (.m (nat_lit 23414544402003212)))
    (NPH2Z.PKS.shiftE K4 1 (((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c0_pc MixPairCert.pkcpL997950.K1W160_000.c0_h MixPairCert.pkcpL997950.K1W160_000.c0_rR MixPairCert.pkcpL997950.K1W160_000.c0_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c0_nw.1)).map (NPH2Z.PKF.widen K8 4839186 60)).map (ccast K8 K4)) (NPH2Z.PKS.rootS K4 K4_lok false ((((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c0_pc MixPairCert.pkcpL997950.K1W160_000.c0_h MixPairCert.pkcpL997950.K1W160_000.c0_rR MixPairCert.pkcpL997950.K1W160_000.c0_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c0_nw.1)).map (NPH2Z.PKF.widen K8 4839186 60)).map (ccast K8 K4)).getD 13 MixTM5.czero)) (nat_lit 16556583125049489) true) = true := by pk_fast
theorem g4 : NPH2Z.PKF.GM K4 K12 1 false [2842191560372986448, 16233474391083378144, 17793722127740829696] [888184835805184, 5072960584175616, 4503599627370496]
    (NPH2Z.PKS.shiftE K4 1 (((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c0_pc MixPairCert.pkcpL997950.K1W160_000.c0_h MixPairCert.pkcpL997950.K1W160_000.c0_rR MixPairCert.pkcpL997950.K1W160_000.c0_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c0_nw.1)).map (NPH2Z.PKF.widen K8 4839186 60)).map (ccast K8 K4)) (NPH2Z.PKS.rootS K4 K4_lok false ((((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c0_pc MixPairCert.pkcpL997950.K1W160_000.c0_h MixPairCert.pkcpL997950.K1W160_000.c0_rR MixPairCert.pkcpL997950.K1W160_000.c0_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c0_nw.1)).map (NPH2Z.PKF.widen K8 4839186 60)).map (ccast K8 K4)).getD 13 MixTM5.czero)) (nat_lit 16556583125049489) true) :=
  NPH2Z.PKF.gm_tree K4_lok rfl g4_t
theorem g2 : NPH2Z.PKF.GP K4 K12 1 false [2842191560372986448, 16233474391083378144, 17793722127740829696] [888184835805184, 5072960584175616, 4503599627370496]
    (((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c0_pc MixPairCert.pkcpL997950.K1W160_000.c0_h MixPairCert.pkcpL997950.K1W160_000.c0_rR MixPairCert.pkcpL997950.K1W160_000.c0_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c0_nw.1)).map (NPH2Z.PKF.widen K8 4839186 60)).map (ccast K8 K4)) :=
  NPH2Z.PKF.gp_h K4_lok (by decide) (by decide) g2_r g3 g4
theorem g1 : NPH2Z.PKF.GP K8 K12 1 false [2842191560372986448, 16233474391083378144, 17793722127740829696] [888184835805184, 5072960584175616, 4503599627370496]
    ((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c0_pc MixPairCert.pkcpL997950.K1W160_000.c0_h MixPairCert.pkcpL997950.K1W160_000.c0_rR MixPairCert.pkcpL997950.K1W160_000.c0_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c0_nw.1)).map (NPH2Z.PKF.widen K8 4839186 60)) :=
  LNGC.gp_cast84 g2
theorem g0_rb : NPH2Z.PKF.rbOK 4839186 60 MixPairCert.pkcpL997950.K1W160_000.c0_pc MixPairCert.pkcpL997950.K1W160_000.c0_h [2842191560372986448, 16233474391083378144, 17793722127740829696] [888184835805184, 5072960584175616, 4503599627370496] = true := by decide +kernel
theorem g0 : NPH2Z.PKF.GP K8 K12 1 false MixPairCert.pkcpL997950.K1W160_000.c0_pc MixPairCert.pkcpL997950.K1W160_000.c0_h
    (envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c0_pc MixPairCert.pkcpL997950.K1W160_000.c0_h MixPairCert.pkcpL997950.K1W160_000.c0_rR MixPairCert.pkcpL997950.K1W160_000.c0_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c0_nw.1)) :=
  NPH2Z.PKF.gp_rebox K8_lok g0_rb g1

theorem kill : ∀ m, ∀ p ∈ HVRKM.CoreP.PairZM D m false, ∃ B : Set RG.GPt, RG.RestBoxKillAll B ∧ p ∈ B :=
  NPH2Z.PKF.pairKill D K12 K8 K8 K12_lok K8_lok rfl rfl 1 rfl MixPairCert.pkcpL997950.K1W160_000.c0_pc MixPairCert.pkcpL997950.K1W160_000.c0_h MixPairCert.pkcpL997950.K1W160_000.c0_rR MixPairCert.pkcpL997950.K1W160_000.c0_rI MixPairCert.pkcpL997950.K1W160_000.c0_nw.1
    (pair_lens K12 K7 K8 K4 K12_lok K7_lok rfl 1 MixPairCert.PairProgs.prog1 MixPairCert.PairProgs.out1 MixPairCert.pkcpL997950.K1W160_000.c0_pc MixPairCert.pkcpL997950.K1W160_000.c0_h MixPairCert.pkcpL997950.K1W160_000.c0_rR MixPairCert.pkcpL997950.K1W160_000.c0_rI MixPairCert.pkcpL997950.K1W160_000.c0_nw.1 MixPairCert.pkcpL997950.K1W160_000.c0_nw.2 (5573351922445010952) (738580938384601482) 64 581034121348765183 496851156278899625 3536677406945484975 MixPairCert.pkcpL997950.K1W160_000.c0_HA MixPairCert.pkcpL997950.K1W160_000.c0_HB MixPairCert.pkcpL997950.K1W160_000.c0_A2 MixPairCert.pkcpL997950.K1W160_000.c0_ok)
    (fun _ _ _ _ h => h) false g0

end NPKH2.pkcpL997950.K1W160_000_c0_A

#print axioms NPKH2.pkcpL997950.K1W160_000_c0_A.kill


/-! NPKH2.pkcpL997950.K1W160_000_c0_B (npgLeafH2, writer v33): lift B of both members of MixPairCert.pkcpL997950.K1W160_000.c0 (NPH2Z.PKF.pairKill: 2 boxes with a leaf of the pair kit, 0 members on fresh records). Standard axioms only. -/

namespace NPKH2.pkcpL997950.K1W160_000_c0_B

open MixTM5 MixTMC6 MixTMS MixTMKits5 HVRKM.CoreP

/-- the census data object of the certificate (the term of MixPairCert.pkcpL997950.K1W160_000.c0_data in the tag bundle MixPairCert.pkcpL997950B.DB_000) -/
noncomputable def D : MixPair1.PairSlot.PairCertData :=
  MixPair1.PairTM.pairData K12 K7 K8 K4 K12_lok K7_lok rfl rfl 1 MixPairCert.PairProgs.prog1 MixPairCert.PairProgs.out1 MixPairCert.PairProgs.prog1_eq MixPairCert.PairProgs.out1_eq MixPairCert.pkcpL997950.K1W160_000.c0_pc MixPairCert.pkcpL997950.K1W160_000.c0_h MixPairCert.pkcpL997950.K1W160_000.c0_rR MixPairCert.pkcpL997950.K1W160_000.c0_rI MixPairCert.pkcpL997950.K1W160_000.c0_nw.1 MixPairCert.pkcpL997950.K1W160_000.c0_nw.2 (5573351922445010952) (738580938384601482) 64 581034121348765183 496851156278899625 3536677406945484975 MixPairCert.pkcpL997950.K1W160_000.c0_HA MixPairCert.pkcpL997950.K1W160_000.c0_HB MixPairCert.pkcpL997950.K1W160_000.c0_A2 MixPairCert.pkcpL997950.K1W160_000.c0_ok

theorem g2_r : (NPH2Z.PKS.rootSOK K4 K4_lok false ((((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c0_pc MixPairCert.pkcpL997950.K1W160_000.c0_h MixPairCert.pkcpL997950.K1W160_000.c0_rR MixPairCert.pkcpL997950.K1W160_000.c0_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c0_nw.1)).map (NPH2Z.PKF.widen K8 4839186 60)).map (ccast K8 K4)).getD 13 MixTM5.czero) &&
    NPH2Z.PKS.shOK K4 ((((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c0_pc MixPairCert.pkcpL997950.K1W160_000.c0_h MixPairCert.pkcpL997950.K1W160_000.c0_rR MixPairCert.pkcpL997950.K1W160_000.c0_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c0_nw.1)).map (NPH2Z.PKF.widen K8 4839186 60)).map (ccast K8 K4)).getD 13 MixTM5.czero) (NPH2Z.PKS.rootS K4 K4_lok false ((((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c0_pc MixPairCert.pkcpL997950.K1W160_000.c0_h MixPairCert.pkcpL997950.K1W160_000.c0_rR MixPairCert.pkcpL997950.K1W160_000.c0_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c0_nw.1)).map (NPH2Z.PKF.widen K8 4839186 60)).map (ccast K8 K4)).getD 13 MixTM5.czero)) (Int.ofNat (nat_lit 5573351922445010952)) (Int.ofNat (nat_lit 738580938384601482)) (nat_lit 977489689514723503) (nat_lit 895422801114636764) (nat_lit 3749164834876451189) (nat_lit 6700417565271112) (nat_lit 16556583125049489)) = true := by pk_fast
theorem g3_t : NPH2Z.PKS.chkST K4 K4_lok 1 3 1 false true (NKDCore.PKA.cL true) (.d (.m (nat_lit 23414544402003212)))
    (NPH2Z.PKS.shiftE K4 1 (((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c0_pc MixPairCert.pkcpL997950.K1W160_000.c0_h MixPairCert.pkcpL997950.K1W160_000.c0_rR MixPairCert.pkcpL997950.K1W160_000.c0_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c0_nw.1)).map (NPH2Z.PKF.widen K8 4839186 60)).map (ccast K8 K4)) (NPH2Z.PKS.rootS K4 K4_lok false ((((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c0_pc MixPairCert.pkcpL997950.K1W160_000.c0_h MixPairCert.pkcpL997950.K1W160_000.c0_rR MixPairCert.pkcpL997950.K1W160_000.c0_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c0_nw.1)).map (NPH2Z.PKF.widen K8 4839186 60)).map (ccast K8 K4)).getD 13 MixTM5.czero)) (nat_lit 16556583125049489) false) = true := by pk_fast
theorem g3 : NPH2Z.PKF.GM K4 K12 1 true [2842191560372986448, 16233474391083378144, 17793722127740829696] [888184835805184, 5072960584175616, 4503599627370496]
    (NPH2Z.PKS.shiftE K4 1 (((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c0_pc MixPairCert.pkcpL997950.K1W160_000.c0_h MixPairCert.pkcpL997950.K1W160_000.c0_rR MixPairCert.pkcpL997950.K1W160_000.c0_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c0_nw.1)).map (NPH2Z.PKF.widen K8 4839186 60)).map (ccast K8 K4)) (NPH2Z.PKS.rootS K4 K4_lok false ((((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c0_pc MixPairCert.pkcpL997950.K1W160_000.c0_h MixPairCert.pkcpL997950.K1W160_000.c0_rR MixPairCert.pkcpL997950.K1W160_000.c0_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c0_nw.1)).map (NPH2Z.PKF.widen K8 4839186 60)).map (ccast K8 K4)).getD 13 MixTM5.czero)) (nat_lit 16556583125049489) false) :=
  NPH2Z.PKF.gm_tree K4_lok rfl g3_t
theorem g4_t : NPH2Z.PKS.chkST K4 K4_lok 1 3 1 false true (NKDCore.PKA.cL true) (.d (.m (nat_lit 23414544402003212)))
    (NPH2Z.PKS.shiftE K4 1 (((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c0_pc MixPairCert.pkcpL997950.K1W160_000.c0_h MixPairCert.pkcpL997950.K1W160_000.c0_rR MixPairCert.pkcpL997950.K1W160_000.c0_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c0_nw.1)).map (NPH2Z.PKF.widen K8 4839186 60)).map (ccast K8 K4)) (NPH2Z.PKS.rootS K4 K4_lok false ((((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c0_pc MixPairCert.pkcpL997950.K1W160_000.c0_h MixPairCert.pkcpL997950.K1W160_000.c0_rR MixPairCert.pkcpL997950.K1W160_000.c0_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c0_nw.1)).map (NPH2Z.PKF.widen K8 4839186 60)).map (ccast K8 K4)).getD 13 MixTM5.czero)) (nat_lit 16556583125049489) true) = true := by pk_fast
theorem g4 : NPH2Z.PKF.GM K4 K12 1 true [2842191560372986448, 16233474391083378144, 17793722127740829696] [888184835805184, 5072960584175616, 4503599627370496]
    (NPH2Z.PKS.shiftE K4 1 (((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c0_pc MixPairCert.pkcpL997950.K1W160_000.c0_h MixPairCert.pkcpL997950.K1W160_000.c0_rR MixPairCert.pkcpL997950.K1W160_000.c0_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c0_nw.1)).map (NPH2Z.PKF.widen K8 4839186 60)).map (ccast K8 K4)) (NPH2Z.PKS.rootS K4 K4_lok false ((((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c0_pc MixPairCert.pkcpL997950.K1W160_000.c0_h MixPairCert.pkcpL997950.K1W160_000.c0_rR MixPairCert.pkcpL997950.K1W160_000.c0_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c0_nw.1)).map (NPH2Z.PKF.widen K8 4839186 60)).map (ccast K8 K4)).getD 13 MixTM5.czero)) (nat_lit 16556583125049489) true) :=
  NPH2Z.PKF.gm_tree K4_lok rfl g4_t
theorem g2 : NPH2Z.PKF.GP K4 K12 1 true [2842191560372986448, 16233474391083378144, 17793722127740829696] [888184835805184, 5072960584175616, 4503599627370496]
    (((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c0_pc MixPairCert.pkcpL997950.K1W160_000.c0_h MixPairCert.pkcpL997950.K1W160_000.c0_rR MixPairCert.pkcpL997950.K1W160_000.c0_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c0_nw.1)).map (NPH2Z.PKF.widen K8 4839186 60)).map (ccast K8 K4)) :=
  NPH2Z.PKF.gp_h K4_lok (by decide) (by decide) g2_r g3 g4
theorem g1 : NPH2Z.PKF.GP K8 K12 1 true [2842191560372986448, 16233474391083378144, 17793722127740829696] [888184835805184, 5072960584175616, 4503599627370496]
    ((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c0_pc MixPairCert.pkcpL997950.K1W160_000.c0_h MixPairCert.pkcpL997950.K1W160_000.c0_rR MixPairCert.pkcpL997950.K1W160_000.c0_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c0_nw.1)).map (NPH2Z.PKF.widen K8 4839186 60)) :=
  LNGC.gp_cast84 g2
theorem g0_rb : NPH2Z.PKF.rbOK 4839186 60 MixPairCert.pkcpL997950.K1W160_000.c0_pc MixPairCert.pkcpL997950.K1W160_000.c0_h [2842191560372986448, 16233474391083378144, 17793722127740829696] [888184835805184, 5072960584175616, 4503599627370496] = true := by decide +kernel
theorem g0 : NPH2Z.PKF.GP K8 K12 1 true MixPairCert.pkcpL997950.K1W160_000.c0_pc MixPairCert.pkcpL997950.K1W160_000.c0_h
    (envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c0_pc MixPairCert.pkcpL997950.K1W160_000.c0_h MixPairCert.pkcpL997950.K1W160_000.c0_rR MixPairCert.pkcpL997950.K1W160_000.c0_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c0_nw.1)) :=
  NPH2Z.PKF.gp_rebox K8_lok g0_rb g1

theorem kill : ∀ m, ∀ p ∈ HVRKM.CoreP.PairZM D m true, ∃ B : Set RG.GPt, RG.RestBoxKillAll B ∧ p ∈ B :=
  NPH2Z.PKF.pairKill D K12 K8 K8 K12_lok K8_lok rfl rfl 1 rfl MixPairCert.pkcpL997950.K1W160_000.c0_pc MixPairCert.pkcpL997950.K1W160_000.c0_h MixPairCert.pkcpL997950.K1W160_000.c0_rR MixPairCert.pkcpL997950.K1W160_000.c0_rI MixPairCert.pkcpL997950.K1W160_000.c0_nw.1
    (pair_lens K12 K7 K8 K4 K12_lok K7_lok rfl 1 MixPairCert.PairProgs.prog1 MixPairCert.PairProgs.out1 MixPairCert.pkcpL997950.K1W160_000.c0_pc MixPairCert.pkcpL997950.K1W160_000.c0_h MixPairCert.pkcpL997950.K1W160_000.c0_rR MixPairCert.pkcpL997950.K1W160_000.c0_rI MixPairCert.pkcpL997950.K1W160_000.c0_nw.1 MixPairCert.pkcpL997950.K1W160_000.c0_nw.2 (5573351922445010952) (738580938384601482) 64 581034121348765183 496851156278899625 3536677406945484975 MixPairCert.pkcpL997950.K1W160_000.c0_HA MixPairCert.pkcpL997950.K1W160_000.c0_HB MixPairCert.pkcpL997950.K1W160_000.c0_A2 MixPairCert.pkcpL997950.K1W160_000.c0_ok)
    (fun _ _ _ _ h => h) true g0

end NPKH2.pkcpL997950.K1W160_000_c0_B

#print axioms NPKH2.pkcpL997950.K1W160_000_c0_B.kill


/-! NPKH2.pkcpL997950.K1W160_000_c1_A (npgLeafH2, writer v33): lift A of both members of MixPairCert.pkcpL997950.K1W160_000.c1 (NPH2Z.PKF.pairKill: 2 boxes with a leaf of the pair kit, 0 members on fresh records). Standard axioms only. -/

namespace NPKH2.pkcpL997950.K1W160_000_c1_A

open MixTM5 MixTMC6 MixTMS MixTMKits5 HVRKM.CoreP

/-- the census data object of the certificate (the term of MixPairCert.pkcpL997950.K1W160_000.c1_data in the tag bundle MixPairCert.pkcpL997950B.DB_000) -/
noncomputable def D : MixPair1.PairSlot.PairCertData :=
  MixPair1.PairTM.pairData K12 K7 K8 K4 K12_lok K7_lok rfl rfl 1 MixPairCert.PairProgs.prog1 MixPairCert.PairProgs.out1 MixPairCert.PairProgs.prog1_eq MixPairCert.PairProgs.out1_eq MixPairCert.pkcpL997950.K1W160_000.c1_pc MixPairCert.pkcpL997950.K1W160_000.c1_h MixPairCert.pkcpL997950.K1W160_000.c1_rR MixPairCert.pkcpL997950.K1W160_000.c1_rI MixPairCert.pkcpL997950.K1W160_000.c1_nw.1 MixPairCert.pkcpL997950.K1W160_000.c1_nw.2 (4711339467040995133) (1713590684212686200) 64 376585761137002945 290964124238452563 2456293786515488170 MixPairCert.pkcpL997950.K1W160_000.c1_HA MixPairCert.pkcpL997950.K1W160_000.c1_HB MixPairCert.pkcpL997950.K1W160_000.c1_A2 MixPairCert.pkcpL997950.K1W160_000.c1_ok

theorem g2_r : (NPH2Z.PKS.rootSOK K4 K4_lok false ((((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c1_pc MixPairCert.pkcpL997950.K1W160_000.c1_h MixPairCert.pkcpL997950.K1W160_000.c1_rR MixPairCert.pkcpL997950.K1W160_000.c1_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c1_nw.1)).map (NPH2Z.PKF.widen K8 8597039 60)).map (ccast K8 K4)).getD 13 MixTM5.czero) &&
    NPH2Z.PKS.shOK K4 ((((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c1_pc MixPairCert.pkcpL997950.K1W160_000.c1_h MixPairCert.pkcpL997950.K1W160_000.c1_rR MixPairCert.pkcpL997950.K1W160_000.c1_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c1_nw.1)).map (NPH2Z.PKF.widen K8 8597039 60)).map (ccast K8 K4)).getD 13 MixTM5.czero) (NPH2Z.PKS.rootS K4 K4_lok false ((((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c1_pc MixPairCert.pkcpL997950.K1W160_000.c1_h MixPairCert.pkcpL997950.K1W160_000.c1_rR MixPairCert.pkcpL997950.K1W160_000.c1_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c1_nw.1)).map (NPH2Z.PKF.widen K8 8597039 60)).map (ccast K8 K4)).getD 13 MixTM5.czero)) (Int.ofNat (nat_lit 4711339467040995133)) (Int.ofNat (nat_lit 1713590684212686200)) (nat_lit 702755160532089959) (nat_lit 654341933780760910) (nat_lit 3656196494408901830) (nat_lit 2501007787095928) (nat_lit 6320119914347524)) = true := by pk_fast
theorem g3_t : NPH2Z.PKS.chkST K4 K4_lok 1 3 1 true false (NKDCore.PKA.cL false) (.d (.m (nat_lit 8937999298696419)))
    (NPH2Z.PKS.shiftE K4 1 (((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c1_pc MixPairCert.pkcpL997950.K1W160_000.c1_h MixPairCert.pkcpL997950.K1W160_000.c1_rR MixPairCert.pkcpL997950.K1W160_000.c1_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c1_nw.1)).map (NPH2Z.PKF.widen K8 8597039 60)).map (ccast K8 K4)) (NPH2Z.PKS.rootS K4 K4_lok false ((((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c1_pc MixPairCert.pkcpL997950.K1W160_000.c1_h MixPairCert.pkcpL997950.K1W160_000.c1_rR MixPairCert.pkcpL997950.K1W160_000.c1_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c1_nw.1)).map (NPH2Z.PKF.widen K8 8597039 60)).map (ccast K8 K4)).getD 13 MixTM5.czero)) (nat_lit 6320119914347524) false) = true := by pk_fast
theorem g3 : NPH2Z.PKF.GM K4 K12 1 false [2842635583400399024, 16236010475049374944, 17786966728299773952] [444161808392192, 2536876618178560, 2251799813685248]
    (NPH2Z.PKS.shiftE K4 1 (((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c1_pc MixPairCert.pkcpL997950.K1W160_000.c1_h MixPairCert.pkcpL997950.K1W160_000.c1_rR MixPairCert.pkcpL997950.K1W160_000.c1_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c1_nw.1)).map (NPH2Z.PKF.widen K8 8597039 60)).map (ccast K8 K4)) (NPH2Z.PKS.rootS K4 K4_lok false ((((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c1_pc MixPairCert.pkcpL997950.K1W160_000.c1_h MixPairCert.pkcpL997950.K1W160_000.c1_rR MixPairCert.pkcpL997950.K1W160_000.c1_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c1_nw.1)).map (NPH2Z.PKF.widen K8 8597039 60)).map (ccast K8 K4)).getD 13 MixTM5.czero)) (nat_lit 6320119914347524) false) :=
  NPH2Z.PKF.gm_tree K4_lok rfl g3_t
theorem g4_t : NPH2Z.PKS.chkST K4 K4_lok 1 3 1 true false (NKDCore.PKA.cL false) (.d (.m (nat_lit 8937999298696419)))
    (NPH2Z.PKS.shiftE K4 1 (((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c1_pc MixPairCert.pkcpL997950.K1W160_000.c1_h MixPairCert.pkcpL997950.K1W160_000.c1_rR MixPairCert.pkcpL997950.K1W160_000.c1_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c1_nw.1)).map (NPH2Z.PKF.widen K8 8597039 60)).map (ccast K8 K4)) (NPH2Z.PKS.rootS K4 K4_lok false ((((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c1_pc MixPairCert.pkcpL997950.K1W160_000.c1_h MixPairCert.pkcpL997950.K1W160_000.c1_rR MixPairCert.pkcpL997950.K1W160_000.c1_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c1_nw.1)).map (NPH2Z.PKF.widen K8 8597039 60)).map (ccast K8 K4)).getD 13 MixTM5.czero)) (nat_lit 6320119914347524) true) = true := by pk_fast
theorem g4 : NPH2Z.PKF.GM K4 K12 1 false [2842635583400399024, 16236010475049374944, 17786966728299773952] [444161808392192, 2536876618178560, 2251799813685248]
    (NPH2Z.PKS.shiftE K4 1 (((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c1_pc MixPairCert.pkcpL997950.K1W160_000.c1_h MixPairCert.pkcpL997950.K1W160_000.c1_rR MixPairCert.pkcpL997950.K1W160_000.c1_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c1_nw.1)).map (NPH2Z.PKF.widen K8 8597039 60)).map (ccast K8 K4)) (NPH2Z.PKS.rootS K4 K4_lok false ((((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c1_pc MixPairCert.pkcpL997950.K1W160_000.c1_h MixPairCert.pkcpL997950.K1W160_000.c1_rR MixPairCert.pkcpL997950.K1W160_000.c1_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c1_nw.1)).map (NPH2Z.PKF.widen K8 8597039 60)).map (ccast K8 K4)).getD 13 MixTM5.czero)) (nat_lit 6320119914347524) true) :=
  NPH2Z.PKF.gm_tree K4_lok rfl g4_t
theorem g2 : NPH2Z.PKF.GP K4 K12 1 false [2842635583400399024, 16236010475049374944, 17786966728299773952] [444161808392192, 2536876618178560, 2251799813685248]
    (((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c1_pc MixPairCert.pkcpL997950.K1W160_000.c1_h MixPairCert.pkcpL997950.K1W160_000.c1_rR MixPairCert.pkcpL997950.K1W160_000.c1_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c1_nw.1)).map (NPH2Z.PKF.widen K8 8597039 60)).map (ccast K8 K4)) :=
  NPH2Z.PKF.gp_h K4_lok (by decide) (by decide) g2_r g3 g4
theorem g1 : NPH2Z.PKF.GP K8 K12 1 false [2842635583400399024, 16236010475049374944, 17786966728299773952] [444161808392192, 2536876618178560, 2251799813685248]
    ((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c1_pc MixPairCert.pkcpL997950.K1W160_000.c1_h MixPairCert.pkcpL997950.K1W160_000.c1_rR MixPairCert.pkcpL997950.K1W160_000.c1_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c1_nw.1)).map (NPH2Z.PKF.widen K8 8597039 60)) :=
  LNGC.gp_cast84 g2
theorem g0_rb : NPH2Z.PKF.rbOK 8597039 60 MixPairCert.pkcpL997950.K1W160_000.c1_pc MixPairCert.pkcpL997950.K1W160_000.c1_h [2842635583400399024, 16236010475049374944, 17786966728299773952] [444161808392192, 2536876618178560, 2251799813685248] = true := by decide +kernel
theorem g0 : NPH2Z.PKF.GP K8 K12 1 false MixPairCert.pkcpL997950.K1W160_000.c1_pc MixPairCert.pkcpL997950.K1W160_000.c1_h
    (envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c1_pc MixPairCert.pkcpL997950.K1W160_000.c1_h MixPairCert.pkcpL997950.K1W160_000.c1_rR MixPairCert.pkcpL997950.K1W160_000.c1_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c1_nw.1)) :=
  NPH2Z.PKF.gp_rebox K8_lok g0_rb g1

theorem kill : ∀ m, ∀ p ∈ HVRKM.CoreP.PairZM D m false, ∃ B : Set RG.GPt, RG.RestBoxKillAll B ∧ p ∈ B :=
  NPH2Z.PKF.pairKill D K12 K8 K8 K12_lok K8_lok rfl rfl 1 rfl MixPairCert.pkcpL997950.K1W160_000.c1_pc MixPairCert.pkcpL997950.K1W160_000.c1_h MixPairCert.pkcpL997950.K1W160_000.c1_rR MixPairCert.pkcpL997950.K1W160_000.c1_rI MixPairCert.pkcpL997950.K1W160_000.c1_nw.1
    (pair_lens K12 K7 K8 K4 K12_lok K7_lok rfl 1 MixPairCert.PairProgs.prog1 MixPairCert.PairProgs.out1 MixPairCert.pkcpL997950.K1W160_000.c1_pc MixPairCert.pkcpL997950.K1W160_000.c1_h MixPairCert.pkcpL997950.K1W160_000.c1_rR MixPairCert.pkcpL997950.K1W160_000.c1_rI MixPairCert.pkcpL997950.K1W160_000.c1_nw.1 MixPairCert.pkcpL997950.K1W160_000.c1_nw.2 (4711339467040995133) (1713590684212686200) 64 376585761137002945 290964124238452563 2456293786515488170 MixPairCert.pkcpL997950.K1W160_000.c1_HA MixPairCert.pkcpL997950.K1W160_000.c1_HB MixPairCert.pkcpL997950.K1W160_000.c1_A2 MixPairCert.pkcpL997950.K1W160_000.c1_ok)
    (fun _ _ _ _ h => h) false g0

end NPKH2.pkcpL997950.K1W160_000_c1_A

#print axioms NPKH2.pkcpL997950.K1W160_000_c1_A.kill


/-! NPKH2.pkcpL997950.K1W160_000_c1_B (npgLeafH2, writer v33): lift B of both members of MixPairCert.pkcpL997950.K1W160_000.c1 (NPH2Z.PKF.pairKill: 2 boxes with a leaf of the pair kit, 0 members on fresh records). Standard axioms only. -/

namespace NPKH2.pkcpL997950.K1W160_000_c1_B

open MixTM5 MixTMC6 MixTMS MixTMKits5 HVRKM.CoreP

/-- the census data object of the certificate (the term of MixPairCert.pkcpL997950.K1W160_000.c1_data in the tag bundle MixPairCert.pkcpL997950B.DB_000) -/
noncomputable def D : MixPair1.PairSlot.PairCertData :=
  MixPair1.PairTM.pairData K12 K7 K8 K4 K12_lok K7_lok rfl rfl 1 MixPairCert.PairProgs.prog1 MixPairCert.PairProgs.out1 MixPairCert.PairProgs.prog1_eq MixPairCert.PairProgs.out1_eq MixPairCert.pkcpL997950.K1W160_000.c1_pc MixPairCert.pkcpL997950.K1W160_000.c1_h MixPairCert.pkcpL997950.K1W160_000.c1_rR MixPairCert.pkcpL997950.K1W160_000.c1_rI MixPairCert.pkcpL997950.K1W160_000.c1_nw.1 MixPairCert.pkcpL997950.K1W160_000.c1_nw.2 (4711339467040995133) (1713590684212686200) 64 376585761137002945 290964124238452563 2456293786515488170 MixPairCert.pkcpL997950.K1W160_000.c1_HA MixPairCert.pkcpL997950.K1W160_000.c1_HB MixPairCert.pkcpL997950.K1W160_000.c1_A2 MixPairCert.pkcpL997950.K1W160_000.c1_ok

theorem g2_r : (NPH2Z.PKS.rootSOK K4 K4_lok false ((((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c1_pc MixPairCert.pkcpL997950.K1W160_000.c1_h MixPairCert.pkcpL997950.K1W160_000.c1_rR MixPairCert.pkcpL997950.K1W160_000.c1_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c1_nw.1)).map (NPH2Z.PKF.widen K8 8597039 60)).map (ccast K8 K4)).getD 13 MixTM5.czero) &&
    NPH2Z.PKS.shOK K4 ((((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c1_pc MixPairCert.pkcpL997950.K1W160_000.c1_h MixPairCert.pkcpL997950.K1W160_000.c1_rR MixPairCert.pkcpL997950.K1W160_000.c1_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c1_nw.1)).map (NPH2Z.PKF.widen K8 8597039 60)).map (ccast K8 K4)).getD 13 MixTM5.czero) (NPH2Z.PKS.rootS K4 K4_lok false ((((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c1_pc MixPairCert.pkcpL997950.K1W160_000.c1_h MixPairCert.pkcpL997950.K1W160_000.c1_rR MixPairCert.pkcpL997950.K1W160_000.c1_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c1_nw.1)).map (NPH2Z.PKF.widen K8 8597039 60)).map (ccast K8 K4)).getD 13 MixTM5.czero)) (Int.ofNat (nat_lit 4711339467040995133)) (Int.ofNat (nat_lit 1713590684212686200)) (nat_lit 702755160532089959) (nat_lit 654341933780760910) (nat_lit 3656196494408901830) (nat_lit 2501007787095928) (nat_lit 6320119914347524)) = true := by pk_fast
theorem g3_t : NPH2Z.PKS.chkST K4 K4_lok 1 3 1 false true (NKDCore.PKA.cL true) (.d (.m (nat_lit 8937999298696419)))
    (NPH2Z.PKS.shiftE K4 1 (((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c1_pc MixPairCert.pkcpL997950.K1W160_000.c1_h MixPairCert.pkcpL997950.K1W160_000.c1_rR MixPairCert.pkcpL997950.K1W160_000.c1_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c1_nw.1)).map (NPH2Z.PKF.widen K8 8597039 60)).map (ccast K8 K4)) (NPH2Z.PKS.rootS K4 K4_lok false ((((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c1_pc MixPairCert.pkcpL997950.K1W160_000.c1_h MixPairCert.pkcpL997950.K1W160_000.c1_rR MixPairCert.pkcpL997950.K1W160_000.c1_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c1_nw.1)).map (NPH2Z.PKF.widen K8 8597039 60)).map (ccast K8 K4)).getD 13 MixTM5.czero)) (nat_lit 6320119914347524) false) = true := by pk_fast
theorem g3 : NPH2Z.PKF.GM K4 K12 1 true [2842635583400399024, 16236010475049374944, 17786966728299773952] [444161808392192, 2536876618178560, 2251799813685248]
    (NPH2Z.PKS.shiftE K4 1 (((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c1_pc MixPairCert.pkcpL997950.K1W160_000.c1_h MixPairCert.pkcpL997950.K1W160_000.c1_rR MixPairCert.pkcpL997950.K1W160_000.c1_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c1_nw.1)).map (NPH2Z.PKF.widen K8 8597039 60)).map (ccast K8 K4)) (NPH2Z.PKS.rootS K4 K4_lok false ((((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c1_pc MixPairCert.pkcpL997950.K1W160_000.c1_h MixPairCert.pkcpL997950.K1W160_000.c1_rR MixPairCert.pkcpL997950.K1W160_000.c1_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c1_nw.1)).map (NPH2Z.PKF.widen K8 8597039 60)).map (ccast K8 K4)).getD 13 MixTM5.czero)) (nat_lit 6320119914347524) false) :=
  NPH2Z.PKF.gm_tree K4_lok rfl g3_t
theorem g4_t : NPH2Z.PKS.chkST K4 K4_lok 1 3 1 false true (NKDCore.PKA.cL true) (.d (.m (nat_lit 8937999298696419)))
    (NPH2Z.PKS.shiftE K4 1 (((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c1_pc MixPairCert.pkcpL997950.K1W160_000.c1_h MixPairCert.pkcpL997950.K1W160_000.c1_rR MixPairCert.pkcpL997950.K1W160_000.c1_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c1_nw.1)).map (NPH2Z.PKF.widen K8 8597039 60)).map (ccast K8 K4)) (NPH2Z.PKS.rootS K4 K4_lok false ((((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c1_pc MixPairCert.pkcpL997950.K1W160_000.c1_h MixPairCert.pkcpL997950.K1W160_000.c1_rR MixPairCert.pkcpL997950.K1W160_000.c1_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c1_nw.1)).map (NPH2Z.PKF.widen K8 8597039 60)).map (ccast K8 K4)).getD 13 MixTM5.czero)) (nat_lit 6320119914347524) true) = true := by pk_fast
theorem g4 : NPH2Z.PKF.GM K4 K12 1 true [2842635583400399024, 16236010475049374944, 17786966728299773952] [444161808392192, 2536876618178560, 2251799813685248]
    (NPH2Z.PKS.shiftE K4 1 (((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c1_pc MixPairCert.pkcpL997950.K1W160_000.c1_h MixPairCert.pkcpL997950.K1W160_000.c1_rR MixPairCert.pkcpL997950.K1W160_000.c1_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c1_nw.1)).map (NPH2Z.PKF.widen K8 8597039 60)).map (ccast K8 K4)) (NPH2Z.PKS.rootS K4 K4_lok false ((((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c1_pc MixPairCert.pkcpL997950.K1W160_000.c1_h MixPairCert.pkcpL997950.K1W160_000.c1_rR MixPairCert.pkcpL997950.K1W160_000.c1_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c1_nw.1)).map (NPH2Z.PKF.widen K8 8597039 60)).map (ccast K8 K4)).getD 13 MixTM5.czero)) (nat_lit 6320119914347524) true) :=
  NPH2Z.PKF.gm_tree K4_lok rfl g4_t
theorem g2 : NPH2Z.PKF.GP K4 K12 1 true [2842635583400399024, 16236010475049374944, 17786966728299773952] [444161808392192, 2536876618178560, 2251799813685248]
    (((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c1_pc MixPairCert.pkcpL997950.K1W160_000.c1_h MixPairCert.pkcpL997950.K1W160_000.c1_rR MixPairCert.pkcpL997950.K1W160_000.c1_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c1_nw.1)).map (NPH2Z.PKF.widen K8 8597039 60)).map (ccast K8 K4)) :=
  NPH2Z.PKF.gp_h K4_lok (by decide) (by decide) g2_r g3 g4
theorem g1 : NPH2Z.PKF.GP K8 K12 1 true [2842635583400399024, 16236010475049374944, 17786966728299773952] [444161808392192, 2536876618178560, 2251799813685248]
    ((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c1_pc MixPairCert.pkcpL997950.K1W160_000.c1_h MixPairCert.pkcpL997950.K1W160_000.c1_rR MixPairCert.pkcpL997950.K1W160_000.c1_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c1_nw.1)).map (NPH2Z.PKF.widen K8 8597039 60)) :=
  LNGC.gp_cast84 g2
theorem g0_rb : NPH2Z.PKF.rbOK 8597039 60 MixPairCert.pkcpL997950.K1W160_000.c1_pc MixPairCert.pkcpL997950.K1W160_000.c1_h [2842635583400399024, 16236010475049374944, 17786966728299773952] [444161808392192, 2536876618178560, 2251799813685248] = true := by decide +kernel
theorem g0 : NPH2Z.PKF.GP K8 K12 1 true MixPairCert.pkcpL997950.K1W160_000.c1_pc MixPairCert.pkcpL997950.K1W160_000.c1_h
    (envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c1_pc MixPairCert.pkcpL997950.K1W160_000.c1_h MixPairCert.pkcpL997950.K1W160_000.c1_rR MixPairCert.pkcpL997950.K1W160_000.c1_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c1_nw.1)) :=
  NPH2Z.PKF.gp_rebox K8_lok g0_rb g1

theorem kill : ∀ m, ∀ p ∈ HVRKM.CoreP.PairZM D m true, ∃ B : Set RG.GPt, RG.RestBoxKillAll B ∧ p ∈ B :=
  NPH2Z.PKF.pairKill D K12 K8 K8 K12_lok K8_lok rfl rfl 1 rfl MixPairCert.pkcpL997950.K1W160_000.c1_pc MixPairCert.pkcpL997950.K1W160_000.c1_h MixPairCert.pkcpL997950.K1W160_000.c1_rR MixPairCert.pkcpL997950.K1W160_000.c1_rI MixPairCert.pkcpL997950.K1W160_000.c1_nw.1
    (pair_lens K12 K7 K8 K4 K12_lok K7_lok rfl 1 MixPairCert.PairProgs.prog1 MixPairCert.PairProgs.out1 MixPairCert.pkcpL997950.K1W160_000.c1_pc MixPairCert.pkcpL997950.K1W160_000.c1_h MixPairCert.pkcpL997950.K1W160_000.c1_rR MixPairCert.pkcpL997950.K1W160_000.c1_rI MixPairCert.pkcpL997950.K1W160_000.c1_nw.1 MixPairCert.pkcpL997950.K1W160_000.c1_nw.2 (4711339467040995133) (1713590684212686200) 64 376585761137002945 290964124238452563 2456293786515488170 MixPairCert.pkcpL997950.K1W160_000.c1_HA MixPairCert.pkcpL997950.K1W160_000.c1_HB MixPairCert.pkcpL997950.K1W160_000.c1_A2 MixPairCert.pkcpL997950.K1W160_000.c1_ok)
    (fun _ _ _ _ h => h) true g0

end NPKH2.pkcpL997950.K1W160_000_c1_B

#print axioms NPKH2.pkcpL997950.K1W160_000_c1_B.kill


/-! NPKH2.pkcpL997950.K1W160_000_c2_A (npgLeafH2, writer v33): lift A of both members of MixPairCert.pkcpL997950.K1W160_000.c2 (NPH2Z.PKF.pairKill: 1 boxes with a leaf of the pair kit, 0 members on fresh records). Standard axioms only. -/

namespace NPKH2.pkcpL997950.K1W160_000_c2_A

open MixTM5 MixTMC6 MixTMS MixTMKits5 HVRKM.CoreP

/-- the census data object of the certificate (the term of MixPairCert.pkcpL997950.K1W160_000.c2_data in the tag bundle MixPairCert.pkcpL997950B.DB_000) -/
noncomputable def D : MixPair1.PairSlot.PairCertData :=
  MixPair1.PairTM.pairData K12 K7 K8 K4 K12_lok K7_lok rfl rfl 1 MixPairCert.PairProgs.prog1 MixPairCert.PairProgs.out1 MixPairCert.PairProgs.prog1_eq MixPairCert.PairProgs.out1_eq MixPairCert.pkcpL997950.K1W160_000.c2_pc MixPairCert.pkcpL997950.K1W160_000.c2_h MixPairCert.pkcpL997950.K1W160_000.c2_rR MixPairCert.pkcpL997950.K1W160_000.c2_rI MixPairCert.pkcpL997950.K1W160_000.c2_nw.1 MixPairCert.pkcpL997950.K1W160_000.c2_nw.2 (3236048240446974954) (2569719436641254369) 64 261999008672243085 188706495407868669 2011992230939777545 MixPairCert.pkcpL997950.K1W160_000.c2_HA MixPairCert.pkcpL997950.K1W160_000.c2_HB MixPairCert.pkcpL997950.K1W160_000.c2_A2 MixPairCert.pkcpL997950.K1W160_000.c2_ok

theorem g2_t : NPH2Z.PKS.chkPK K4 K4_lok 1 3 1 true false (NKDCore.PKA.cL false) (.d (.m (nat_lit 5367874015105131312)))
    (((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c2_pc MixPairCert.pkcpL997950.K1W160_000.c2_h MixPairCert.pkcpL997950.K1W160_000.c2_rR MixPairCert.pkcpL997950.K1W160_000.c2_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c2_nw.1)).map (NPH2Z.PKF.widen K8 7225932 60)).map (ccast K8 K4)) = true := by pk_fast
theorem g2 : NPH2Z.PKF.GP K4 K12 1 false [2842857646953474352, 16234741937644591680, 17781337228765560832] [222098255314944, 1268339213398016, 1125899906842624]
    (((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c2_pc MixPairCert.pkcpL997950.K1W160_000.c2_h MixPairCert.pkcpL997950.K1W160_000.c2_rR MixPairCert.pkcpL997950.K1W160_000.c2_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c2_nw.1)).map (NPH2Z.PKF.widen K8 7225932 60)).map (ccast K8 K4)) :=
  NPH2Z.PKF.gp_tree6 K4_lok rfl g2_t
theorem g1 : NPH2Z.PKF.GP K8 K12 1 false [2842857646953474352, 16234741937644591680, 17781337228765560832] [222098255314944, 1268339213398016, 1125899906842624]
    ((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c2_pc MixPairCert.pkcpL997950.K1W160_000.c2_h MixPairCert.pkcpL997950.K1W160_000.c2_rR MixPairCert.pkcpL997950.K1W160_000.c2_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c2_nw.1)).map (NPH2Z.PKF.widen K8 7225932 60)) :=
  LNGC.gp_cast84 g2
theorem g0_rb : NPH2Z.PKF.rbOK 7225932 60 MixPairCert.pkcpL997950.K1W160_000.c2_pc MixPairCert.pkcpL997950.K1W160_000.c2_h [2842857646953474352, 16234741937644591680, 17781337228765560832] [222098255314944, 1268339213398016, 1125899906842624] = true := by decide +kernel
theorem g0 : NPH2Z.PKF.GP K8 K12 1 false MixPairCert.pkcpL997950.K1W160_000.c2_pc MixPairCert.pkcpL997950.K1W160_000.c2_h
    (envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c2_pc MixPairCert.pkcpL997950.K1W160_000.c2_h MixPairCert.pkcpL997950.K1W160_000.c2_rR MixPairCert.pkcpL997950.K1W160_000.c2_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c2_nw.1)) :=
  NPH2Z.PKF.gp_rebox K8_lok g0_rb g1

theorem kill : ∀ m, ∀ p ∈ HVRKM.CoreP.PairZM D m false, ∃ B : Set RG.GPt, RG.RestBoxKillAll B ∧ p ∈ B :=
  NPH2Z.PKF.pairKill D K12 K8 K8 K12_lok K8_lok rfl rfl 1 rfl MixPairCert.pkcpL997950.K1W160_000.c2_pc MixPairCert.pkcpL997950.K1W160_000.c2_h MixPairCert.pkcpL997950.K1W160_000.c2_rR MixPairCert.pkcpL997950.K1W160_000.c2_rI MixPairCert.pkcpL997950.K1W160_000.c2_nw.1
    (pair_lens K12 K7 K8 K4 K12_lok K7_lok rfl 1 MixPairCert.PairProgs.prog1 MixPairCert.PairProgs.out1 MixPairCert.pkcpL997950.K1W160_000.c2_pc MixPairCert.pkcpL997950.K1W160_000.c2_h MixPairCert.pkcpL997950.K1W160_000.c2_rR MixPairCert.pkcpL997950.K1W160_000.c2_rI MixPairCert.pkcpL997950.K1W160_000.c2_nw.1 MixPairCert.pkcpL997950.K1W160_000.c2_nw.2 (3236048240446974954) (2569719436641254369) 64 261999008672243085 188706495407868669 2011992230939777545 MixPairCert.pkcpL997950.K1W160_000.c2_HA MixPairCert.pkcpL997950.K1W160_000.c2_HB MixPairCert.pkcpL997950.K1W160_000.c2_A2 MixPairCert.pkcpL997950.K1W160_000.c2_ok)
    (fun _ _ _ _ h => h) false g0

end NPKH2.pkcpL997950.K1W160_000_c2_A

#print axioms NPKH2.pkcpL997950.K1W160_000_c2_A.kill


/-! NPKH2.pkcpL997950.K1W160_000_c2_B (npgLeafH2, writer v33): lift B of both members of MixPairCert.pkcpL997950.K1W160_000.c2 (NPH2Z.PKF.pairKill: 2 boxes with a leaf of the pair kit, 0 members on fresh records). Standard axioms only. -/

namespace NPKH2.pkcpL997950.K1W160_000_c2_B

open MixTM5 MixTMC6 MixTMS MixTMKits5 HVRKM.CoreP

/-- the census data object of the certificate (the term of MixPairCert.pkcpL997950.K1W160_000.c2_data in the tag bundle MixPairCert.pkcpL997950B.DB_000) -/
noncomputable def D : MixPair1.PairSlot.PairCertData :=
  MixPair1.PairTM.pairData K12 K7 K8 K4 K12_lok K7_lok rfl rfl 1 MixPairCert.PairProgs.prog1 MixPairCert.PairProgs.out1 MixPairCert.PairProgs.prog1_eq MixPairCert.PairProgs.out1_eq MixPairCert.pkcpL997950.K1W160_000.c2_pc MixPairCert.pkcpL997950.K1W160_000.c2_h MixPairCert.pkcpL997950.K1W160_000.c2_rR MixPairCert.pkcpL997950.K1W160_000.c2_rI MixPairCert.pkcpL997950.K1W160_000.c2_nw.1 MixPairCert.pkcpL997950.K1W160_000.c2_nw.2 (3236048240446974954) (2569719436641254369) 64 261999008672243085 188706495407868669 2011992230939777545 MixPairCert.pkcpL997950.K1W160_000.c2_HA MixPairCert.pkcpL997950.K1W160_000.c2_HB MixPairCert.pkcpL997950.K1W160_000.c2_A2 MixPairCert.pkcpL997950.K1W160_000.c2_ok

theorem g2_r : (NPH2Z.PKS.rootSOK K4 K4_lok false ((((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c2_pc MixPairCert.pkcpL997950.K1W160_000.c2_h MixPairCert.pkcpL997950.K1W160_000.c2_rR MixPairCert.pkcpL997950.K1W160_000.c2_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c2_nw.1)).map (NPH2Z.PKF.widen K8 7225932 60)).map (ccast K8 K4)).getD 13 MixTM5.czero) &&
    NPH2Z.PKS.shOK K4 ((((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c2_pc MixPairCert.pkcpL997950.K1W160_000.c2_h MixPairCert.pkcpL997950.K1W160_000.c2_rR MixPairCert.pkcpL997950.K1W160_000.c2_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c2_nw.1)).map (NPH2Z.PKF.widen K8 7225932 60)).map (ccast K8 K4)).getD 13 MixTM5.czero) (NPH2Z.PKS.rootS K4 K4_lok false ((((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c2_pc MixPairCert.pkcpL997950.K1W160_000.c2_h MixPairCert.pkcpL997950.K1W160_000.c2_rR MixPairCert.pkcpL997950.K1W160_000.c2_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c2_nw.1)).map (NPH2Z.PKF.widen K8 7225932 60)).map (ccast K8 K4)).getD 13 MixTM5.czero)) (Int.ofNat (nat_lit 3236048240446974954)) (Int.ofNat (nat_lit 2569719436641254368)) (nat_lit 579645004279044986) (nat_lit 489794705988979999) (nat_lit 3062807402085229276) (nat_lit 4244233796853309) (nat_lit 12834691855122504)) = true := by pk_fast
theorem g3_t : NPH2Z.PKS.chkST K4 K4_lok 1 3 1 false true (NKDCore.PKA.cL true) (.d (.m (nat_lit 18150995290393756)))
    (NPH2Z.PKS.shiftE K4 1 (((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c2_pc MixPairCert.pkcpL997950.K1W160_000.c2_h MixPairCert.pkcpL997950.K1W160_000.c2_rR MixPairCert.pkcpL997950.K1W160_000.c2_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c2_nw.1)).map (NPH2Z.PKF.widen K8 7225932 60)).map (ccast K8 K4)) (NPH2Z.PKS.rootS K4 K4_lok false ((((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c2_pc MixPairCert.pkcpL997950.K1W160_000.c2_h MixPairCert.pkcpL997950.K1W160_000.c2_rR MixPairCert.pkcpL997950.K1W160_000.c2_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c2_nw.1)).map (NPH2Z.PKF.widen K8 7225932 60)).map (ccast K8 K4)).getD 13 MixTM5.czero)) (nat_lit 12834691855122504) false) = true := by pk_fast
theorem g3 : NPH2Z.PKF.GM K4 K12 1 true [2842857646953474352, 16234741937644591680, 17781337228765560832] [222098255314944, 1268339213398016, 1125899906842624]
    (NPH2Z.PKS.shiftE K4 1 (((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c2_pc MixPairCert.pkcpL997950.K1W160_000.c2_h MixPairCert.pkcpL997950.K1W160_000.c2_rR MixPairCert.pkcpL997950.K1W160_000.c2_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c2_nw.1)).map (NPH2Z.PKF.widen K8 7225932 60)).map (ccast K8 K4)) (NPH2Z.PKS.rootS K4 K4_lok false ((((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c2_pc MixPairCert.pkcpL997950.K1W160_000.c2_h MixPairCert.pkcpL997950.K1W160_000.c2_rR MixPairCert.pkcpL997950.K1W160_000.c2_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c2_nw.1)).map (NPH2Z.PKF.widen K8 7225932 60)).map (ccast K8 K4)).getD 13 MixTM5.czero)) (nat_lit 12834691855122504) false) :=
  NPH2Z.PKF.gm_tree K4_lok rfl g3_t
theorem g4_t : NPH2Z.PKS.chkST K4 K4_lok 1 3 1 false true (NKDCore.PKA.cL true) (.d (.m (nat_lit 18150995290393756)))
    (NPH2Z.PKS.shiftE K4 1 (((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c2_pc MixPairCert.pkcpL997950.K1W160_000.c2_h MixPairCert.pkcpL997950.K1W160_000.c2_rR MixPairCert.pkcpL997950.K1W160_000.c2_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c2_nw.1)).map (NPH2Z.PKF.widen K8 7225932 60)).map (ccast K8 K4)) (NPH2Z.PKS.rootS K4 K4_lok false ((((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c2_pc MixPairCert.pkcpL997950.K1W160_000.c2_h MixPairCert.pkcpL997950.K1W160_000.c2_rR MixPairCert.pkcpL997950.K1W160_000.c2_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c2_nw.1)).map (NPH2Z.PKF.widen K8 7225932 60)).map (ccast K8 K4)).getD 13 MixTM5.czero)) (nat_lit 12834691855122504) true) = true := by pk_fast
theorem g4 : NPH2Z.PKF.GM K4 K12 1 true [2842857646953474352, 16234741937644591680, 17781337228765560832] [222098255314944, 1268339213398016, 1125899906842624]
    (NPH2Z.PKS.shiftE K4 1 (((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c2_pc MixPairCert.pkcpL997950.K1W160_000.c2_h MixPairCert.pkcpL997950.K1W160_000.c2_rR MixPairCert.pkcpL997950.K1W160_000.c2_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c2_nw.1)).map (NPH2Z.PKF.widen K8 7225932 60)).map (ccast K8 K4)) (NPH2Z.PKS.rootS K4 K4_lok false ((((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c2_pc MixPairCert.pkcpL997950.K1W160_000.c2_h MixPairCert.pkcpL997950.K1W160_000.c2_rR MixPairCert.pkcpL997950.K1W160_000.c2_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c2_nw.1)).map (NPH2Z.PKF.widen K8 7225932 60)).map (ccast K8 K4)).getD 13 MixTM5.czero)) (nat_lit 12834691855122504) true) :=
  NPH2Z.PKF.gm_tree K4_lok rfl g4_t
theorem g2 : NPH2Z.PKF.GP K4 K12 1 true [2842857646953474352, 16234741937644591680, 17781337228765560832] [222098255314944, 1268339213398016, 1125899906842624]
    (((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c2_pc MixPairCert.pkcpL997950.K1W160_000.c2_h MixPairCert.pkcpL997950.K1W160_000.c2_rR MixPairCert.pkcpL997950.K1W160_000.c2_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c2_nw.1)).map (NPH2Z.PKF.widen K8 7225932 60)).map (ccast K8 K4)) :=
  NPH2Z.PKF.gp_h K4_lok (by decide) (by decide) g2_r g3 g4
theorem g1 : NPH2Z.PKF.GP K8 K12 1 true [2842857646953474352, 16234741937644591680, 17781337228765560832] [222098255314944, 1268339213398016, 1125899906842624]
    ((envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c2_pc MixPairCert.pkcpL997950.K1W160_000.c2_h MixPairCert.pkcpL997950.K1W160_000.c2_rR MixPairCert.pkcpL997950.K1W160_000.c2_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c2_nw.1)).map (NPH2Z.PKF.widen K8 7225932 60)) :=
  LNGC.gp_cast84 g2
theorem g0_rb : NPH2Z.PKF.rbOK 7225932 60 MixPairCert.pkcpL997950.K1W160_000.c2_pc MixPairCert.pkcpL997950.K1W160_000.c2_h [2842857646953474352, 16234741937644591680, 17781337228765560832] [222098255314944, 1268339213398016, 1125899906842624] = true := by decide +kernel
theorem g0 : NPH2Z.PKF.GP K8 K12 1 true MixPairCert.pkcpL997950.K1W160_000.c2_pc MixPairCert.pkcpL997950.K1W160_000.c2_h
    (envMof K12 K8 11 MixPairCert.pkcpL997950.K1W160_000.c2_pc MixPairCert.pkcpL997950.K1W160_000.c2_h MixPairCert.pkcpL997950.K1W160_000.c2_rR MixPairCert.pkcpL997950.K1W160_000.c2_rI (xR K12 K8 MixPairCert.pkcpL997950.K1W160_000.c2_nw.1)) :=
  NPH2Z.PKF.gp_rebox K8_lok g0_rb g1

theorem kill : ∀ m, ∀ p ∈ HVRKM.CoreP.PairZM D m true, ∃ B : Set RG.GPt, RG.RestBoxKillAll B ∧ p ∈ B :=
  NPH2Z.PKF.pairKill D K12 K8 K8 K12_lok K8_lok rfl rfl 1 rfl MixPairCert.pkcpL997950.K1W160_000.c2_pc MixPairCert.pkcpL997950.K1W160_000.c2_h MixPairCert.pkcpL997950.K1W160_000.c2_rR MixPairCert.pkcpL997950.K1W160_000.c2_rI MixPairCert.pkcpL997950.K1W160_000.c2_nw.1
    (pair_lens K12 K7 K8 K4 K12_lok K7_lok rfl 1 MixPairCert.PairProgs.prog1 MixPairCert.PairProgs.out1 MixPairCert.pkcpL997950.K1W160_000.c2_pc MixPairCert.pkcpL997950.K1W160_000.c2_h MixPairCert.pkcpL997950.K1W160_000.c2_rR MixPairCert.pkcpL997950.K1W160_000.c2_rI MixPairCert.pkcpL997950.K1W160_000.c2_nw.1 MixPairCert.pkcpL997950.K1W160_000.c2_nw.2 (3236048240446974954) (2569719436641254369) 64 261999008672243085 188706495407868669 2011992230939777545 MixPairCert.pkcpL997950.K1W160_000.c2_HA MixPairCert.pkcpL997950.K1W160_000.c2_HB MixPairCert.pkcpL997950.K1W160_000.c2_A2 MixPairCert.pkcpL997950.K1W160_000.c2_ok)
    (fun _ _ _ _ h => h) true g0

end NPKH2.pkcpL997950.K1W160_000_c2_B

#print axioms NPKH2.pkcpL997950.K1W160_000_c2_B.kill

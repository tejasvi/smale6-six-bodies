/- C41T_PP_uM11_vM41_h6_q00_q01_Final.lean - `std3` `TTRHypNKB -> J7Inj` Assembly for Tile `PP_uM11_vM41_h6_q00_q01`. -/
import C41PfaffHoldRedNKB_v1
import C41T_PP_uM11_vM41_h6_q00_q01_Anc
import C41T_PP_uM11_vM41_h6_q00_q01_P00
namespace Smale6AllMasses.C41T_PP_uM11_vM41_h6_q00_q01Final
open Complex TTR41CX TTR41CX.T1 R147KTTR R147KTTR.NKB Smale6AllMasses.C41PfaffOps Smale6AllMasses.C41PfaffTreeOps Smale6AllMasses.C41PfaffTreeSoundNKB Smale6AllMasses.C41PfaffExtOps Smale6AllMasses.C41PfaffExtNKB Smale6AllMasses.C41PfaffFold2Ops Smale6AllMasses.C41PfaffFold2NKB Smale6AllMasses.C41PfaffHoldRedOps Smale6AllMasses.C41PfaffHoldRedNKB Smale6AllMasses.Ttr41CplxCoreAndTransfer Smale6AllMasses.C41T_PP_uM11_vM41_h6_q00_q01Anc Smale6AllMasses.C41T_PP_uM11_vM41_h6_q00_q01P00

private theorem cov_0 : BoxCovered tP false false (p10 62473715801891046026478931833176195072 0) (p10 219322619304511119029128164946256855040 0) 1329227995784915872903807060280344576 1329227995784915872903807060280344576 true true ([]) :=
  boxCovered_outsideD_A3gtA2 chk_out_0

theorem tile_PP_uM11_vM41_h6_q00_q01_j7InjNKB {p : TTRPt} (hm : TTRMass p) (hh : TTRHypNKB p)
    {a2 a3 : Complex} (ha2_ne : Not (a2 = 0))
    (hA2 : p.A2 = a2 ^ 2) (hA3 : p.A3 = sgv false * a3 ^ 2)
    (ha32 : norm a3 <= norm a2) (ha21 : norm a2 <= 1) (him2 : 0 < p.A2.im)
    (htk : a2 * a3 + ((p.m2 / p.m1 : Real) : Complex) * a3 + ((p.m3 / p.m1 : Real) : Complex) * a2 = 0)
    (hquart : ((ttrNormCoords p).w1 + (ttrNormCoords p).w2 * a2 ^ 2) *
      ((ttrNormCoords p).w1 * a2 + (ttrNormCoords p).w2) ^ 2 +
      sgv false * ((ttrNormCoords p).w3 : Complex) ^ 3 * a2 ^ 2 = 0)
    (hdx : |a2.re - (Pt.val tP (p10 62473715801891046026478931833176195072 0)).re| <= (1329227995784915872903807060280344576 : Real) / 2 ^ tP)
    (hdy : |a2.im - (Pt.val tP (p10 219322619304511119029128164946256855040 0)).re| <= (1329227995784915872903807060280344576 : Real) / 2 ^ tP) : J7Inj p :=
  boxCovered_root_UV cov_0 hm hh ha2_ne hA2 hA3 ha32 ha21 him2 htk hquart hdx hdy

theorem tile_PP_uM11_vM41_h6_q00_q01_j7Inj {p : TTRPt} (hm : TTRMass p) (hh : TTRHypNK p)
    {a2 a3 : Complex} (ha2_ne : Not (a2 = 0))
    (hA2 : p.A2 = a2 ^ 2) (hA3 : p.A3 = sgv false * a3 ^ 2)
    (ha32 : norm a3 <= norm a2) (ha21 : norm a2 <= 1) (him2 : 0 < p.A2.im)
    (htk : a2 * a3 + ((p.m2 / p.m1 : Real) : Complex) * a3 + ((p.m3 / p.m1 : Real) : Complex) * a2 = 0)
    (hquart : ((ttrNormCoords p).w1 + (ttrNormCoords p).w2 * a2 ^ 2) *
      ((ttrNormCoords p).w1 * a2 + (ttrNormCoords p).w2) ^ 2 +
      sgv false * ((ttrNormCoords p).w3 : Complex) ^ 3 * a2 ^ 2 = 0)
    (hdx : |a2.re - (Pt.val tP (p10 62473715801891046026478931833176195072 0)).re| <= (1329227995784915872903807060280344576 : Real) / 2 ^ tP)
    (hdy : |a2.im - (Pt.val tP (p10 219322619304511119029128164946256855040 0)).re| <= (1329227995784915872903807060280344576 : Real) / 2 ^ tP) : J7Inj p :=
  tile_PP_uM11_vM41_h6_q00_q01_j7InjNKB hm (ttrHypNKB_of_ttrHypNK hh) ha2_ne hA2 hA3 ha32 ha21 him2 htk hquart hdx hdy

end Smale6AllMasses.C41T_PP_uM11_vM41_h6_q00_q01Final

#print axioms Smale6AllMasses.C41T_PP_uM11_vM41_h6_q00_q01Final.tile_PP_uM11_vM41_h6_q00_q01_j7InjNKB
#print axioms Smale6AllMasses.C41T_PP_uM11_vM41_h6_q00_q01Final.tile_PP_uM11_vM41_h6_q00_q01_j7Inj

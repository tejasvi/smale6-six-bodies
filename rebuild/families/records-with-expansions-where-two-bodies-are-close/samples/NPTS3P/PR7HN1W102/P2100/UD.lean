import NPAL1.PieceNR5K4FUV1
import NPTL1.CertO43EV1
import HKD.P43C.KTE
import NPTL1.CEEqV1
import HKD.P43.Row

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! # NPTS3P.PR7HN1W102.P2100.UD (npaLean1 npa_kt4_emit_pm_v2): the T-affine U tube (slot phase) of the KT4 PM piece -/

namespace NPTS3P.PR7HN1W102.P2100

open HA1.GK L8B.F1.Iv

noncomputable def U : HA1.GK.KDataA where
  k := 3
  n := 1
  F := fun _ => NPAL1.FNR.FUQ
  pc := fun t => ([(181764179266889726930956), (2134283170781285862563185), (308881870080847322349059)] : List Int).getD t 0
  h := fun t => ([(17252807983084554242412), (140524041335636194083134), (8030779976210028025117)] : List Int).getD t 0
  cR := fun j => ([(-687117761185125670846464)] : List Int).getD j 0
  cI := fun j => ([(-1202601753586875859206144)] : List Int).getD j 0
  V := fun a t => (([[(-1737909602017607680000000), (-118302175720898560000000), (-2209813642818355200000000)], [(-1899780974900674560000000), (-111939013899714560000000), (1318275138055045120000000)]] : List (List Int)).getD a []).getD t 0
  rR := fun j => ([(36267774588438873899008)] : List Int).getD j 0
  rI := fun j => ([(36267774588438873899008)] : List Int).getD j 0
  Y := fun a c => (([[(4293768571545787392), (656958385396994417885184)], [(-656958385396994417885184), (4293768571545787392)]] : List (List Int)).getD a []).getD c 0

theorem U_ok : U.kcheckA = true := by decide +kernel

noncomputable def aU : Int := 1088033237653166176704

end NPTS3P.PR7HN1W102.P2100

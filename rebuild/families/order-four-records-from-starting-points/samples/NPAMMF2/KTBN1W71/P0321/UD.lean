import NPAMMW1.PieceNR5K3CR2UV1
import NPTL1.CEEqV1
import HKD.P43C.KTE
import NPTL1.CertO43EV1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! # NPAMMF2.KTBN1W71.P0321.UD (npaMMW1 npamm_kt4_emit_v4): the full-affine (s, r, T) phase-free U tube of the KT4 MM piece -/

namespace NPAMMF2.KTBN1W71.P0321

open HA1.GK L8B.F1.Iv

noncomputable def U : HA1.GK.KDataA where
  k := 3
  n := 1
  F := fun _ => NPAMM1.FNR.FUQ
  pc := fun t => ([(192662043405501883743028), (2134283170781285862563185), (656903287811482581178089)] : List Int).getD t 0
  h := fun t => ([(18233224501260557533540), (140524041335636194083134), (9659723497796277621306)] : List Int).getD t 0
  cR := fun j => ([(-37489567458729824092160)] : List Int).getD j 0
  cI := fun j => ([(1425751163415165474439168)] : List Int).getD j 0
  V := fun a t => (([[(-869779160430700419612672), (-74850489973822363533312), (15553910988513081344)], [(3092654159103370782048256), (210534196863744736231424), (47727217308957073408)]] : List (List Int)).getD a []).getD t 0
  rR := fun j => ([(56840483261494299983872)] : List Int).getD j 0
  rI := fun j => ([(56840483261494299983872)] : List Int).getD j 0
  Y := fun a c => (([[(462092543223551341101056), (-299665576251203774316544)], [(299665576251203774316544), (462092543223551341101056)]] : List (List Int)).getD a []).getD c 0

theorem U_ok : U.kcheckA = true := by decide +kernel

noncomputable def aU : Int := 2672488654787861882645

end NPAMMF2.KTBN1W71.P0321

import C3RD.Fam.OKTw3PJ15hi.V0
import C3RD.Fam.OKTw3PJ15hi.V1
import C3RD.Fam.OKTw3PJ15hi.V2
import C3RD.Fam.OKTw3PJ15hi.V3
import C3EV.RVBridgeV1

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-! # C3RD.Fam.OKTw3PJ15hi.D1 (c3aRibV3 py/c3d_emit_fam_v1.py): literal C3RC data of c3aRibH1 family OKTw3PJ15hi (82 pieces, 4 chunks, kind DATA, law full): views pvP, cores rcsP, the literal-view link (allEqB2 / allEqB) and the core-law check (rcChkB). -/

namespace C3RD.Fam.OKTw3PJ15hi.D1

open C3RC C3EV

def ns : List ℕ := C3RD.Fam.OKTw3PJ15hi.V0.nsC ++ (C3RD.Fam.OKTw3PJ15hi.V1.nsC ++ (C3RD.Fam.OKTw3PJ15hi.V2.nsC ++ (C3RD.Fam.OKTw3PJ15hi.V3.nsC)))
def pvP : List PV := C3RD.Fam.OKTw3PJ15hi.V0.pvC ++ (C3RD.Fam.OKTw3PJ15hi.V1.pvC ++ (C3RD.Fam.OKTw3PJ15hi.V2.pvC ++ (C3RD.Fam.OKTw3PJ15hi.V3.pvC)))
def rcsP : List ℕ := C3RD.Fam.OKTw3PJ15hi.V0.rcsC ++ (C3RD.Fam.OKTw3PJ15hi.V1.rcsC ++ (C3RD.Fam.OKTw3PJ15hi.V2.rcsC ++ (C3RD.Fam.OKTw3PJ15hi.V3.rcsC)))

/-- the core law on views -/
def G : ℕ → PV → ℤ := (fun (_ : ℕ) (p : PV) => min p.rt (p.rt - p.rt / 1024 - 1))

theorem h2 : allEqB2 pvP ns = true :=
  (allEqB2_append C3RD.Fam.OKTw3PJ15hi.V0.pvC C3RD.Fam.OKTw3PJ15hi.V0.nsC _ _ C3RD.Fam.OKTw3PJ15hi.V0.h (allEqB2_append C3RD.Fam.OKTw3PJ15hi.V1.pvC C3RD.Fam.OKTw3PJ15hi.V1.nsC _ _ C3RD.Fam.OKTw3PJ15hi.V1.h (allEqB2_append C3RD.Fam.OKTw3PJ15hi.V2.pvC C3RD.Fam.OKTw3PJ15hi.V2.nsC _ _ C3RD.Fam.OKTw3PJ15hi.V2.h C3RD.Fam.OKTw3PJ15hi.V3.h)))

theorem hP : allEqB pvP ns = true := allEqB_of_allEqB2 pvP ns h2

theorem hPrv : C3RV.allEqB pvP ns = true := rv_allEqB_of_allEqB2 pvP ns h2

theorem hc : C3RV.rcChkB G rcsP pvP ns = true :=
  (rcChkB_append G C3RD.Fam.OKTw3PJ15hi.V0.rcsC C3RD.Fam.OKTw3PJ15hi.V0.pvC C3RD.Fam.OKTw3PJ15hi.V0.nsC _ _ _ C3RD.Fam.OKTw3PJ15hi.V0.hc (rcChkB_append G C3RD.Fam.OKTw3PJ15hi.V1.rcsC C3RD.Fam.OKTw3PJ15hi.V1.pvC C3RD.Fam.OKTw3PJ15hi.V1.nsC _ _ _ C3RD.Fam.OKTw3PJ15hi.V1.hc (rcChkB_append G C3RD.Fam.OKTw3PJ15hi.V2.rcsC C3RD.Fam.OKTw3PJ15hi.V2.pvC C3RD.Fam.OKTw3PJ15hi.V2.nsC _ _ _ C3RD.Fam.OKTw3PJ15hi.V2.hc C3RD.Fam.OKTw3PJ15hi.V3.hc)))

end C3RD.Fam.OKTw3PJ15hi.D1

import FE1K.KnPZ.AG3m
import ANFL.Ct.AG3m
import FE1K.LeafSV1

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

/-! # FE1K.CtPZ.AG3m (foldE1, written by sizes/py/gen_leafS_v1.py; input 3, face curve, leaf of sizes): the chart of the sizes leaf as data of `ANFL.TreeV1`: the kill program `V_nuS` for the list nu (old nu and my six alternatives), anClip9-2's own `V_q4` and ten full variants carried over to `progLS` by the prefix (`FE1K.vrOK_app`), and the proof that they are right. Standard axioms only. -/

namespace FE1K.CtPZ.AG3m

open ANFL.Scale ANFL.Tube ANFL.Ev

noncomputable section

def V_nuS : Vr := (false, 911, FE1K.KnPZ.AG3m.nuS, FE1K.KnPZ.AG3m.nuS_m)
theorem V_nuS_ok : VrOK FE1K.CdPZ.AG3m.progLS Pos ANFL.Ct.AG3m.Lam V_nuS := ⟨by decide +kernel, (rd_of_cmp FE1K.KnPZ.AG3m.nuS_c).mono (fun e he => ⟨he.1, one_ne_zero⟩), FE1K.KnPZ.AG3m.nuS_k⟩

def C : Cht := (V_nuS, ANFL.Ct.AG3m.C.2.1, ANFL.Ct.AG3m.C.2.2.1, FE1K.CdPZ.AG3m.GS)

/-- **the kill programs of the chart of the sizes leaf are right** -/
theorem ok : ChtOK FE1K.CdPZ.AG3m.progLS Pos ANFL.Ct.AG3m.Lam C :=
  ⟨V_nuS_ok, FE1K.vrOK_app ANFL.Ct.AG3m.ok.2.1, fun V hV => FE1K.vrOK_app (ANFL.Ct.AG3m.ok.2.2 V hV)⟩

end

end FE1K.CtPZ.AG3m

#print axioms FE1K.CtPZ.AG3m.ok

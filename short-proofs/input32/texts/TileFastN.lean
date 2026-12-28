import TileFast
import TileDefsN
noncomputable section

set_option autoImplicit false

/-! # TileFastN: the two tests of the real classes with quick reading of long programs, equal to those of `TileDefsN`, core Lean -/

namespace P32T
open PTM PT GK F7W PTMF

noncomputable section

def winOkM (ly : Lay) (K : List Node) (KO : List Nat) (T : GTile) (pn : List CM) (lo : Bool) (a b e : Nat) : Bool :=
  let r := evalPM ly K (List.zipWith adde (mkAll ly T.cen).1 T.rad) pn []
  let A := nodeAtM r (KO.getD 0 0)
  let B := nodeAtM r (KO.getD 1 0)
  let c := fun (n : Nat) => add (smul (Int.ofNat n) B) (smul (Int.ofNat e) A)
  and r.1.2 (and (loOk ly (nodeAtM r (KO.getD 3 0)) 1)
    (and (and (reNegR ly (rot 0 1 (c b))) (reNegR ly (rot 0 1 B)))
      (cond lo (and (reNegR ly (rot 0 (Int.negSucc 0) A)) (reNegR ly (rot 0 (Int.negSucc 0) (c a)))) true)))

def rspWM (cb : Bl) (B : BoxD) (lo : Bool) (a b e : Nat) : Bool :=
  let pn := pinsB (B.bl ++ cb) LAY B.xc B.hw
  and pn.2 (and (tubeOkGM RspS LAY B.R pn.1) (and (nearOk LAY 15 B.R B.P) (winOkM LAY (RspOutP one40) RspOutO B.R pn.1 lo a b e)))

/-- `nerOk` on `tubeOkGM` -/
def nerOkM (cb : Bl) (B : BoxN) : Bool :=
  let pn := pinsB (B.bl ++ cb) LAYN B.xc B.hw
  and (boxOk 2 B.tR) (and pn.2 (and (tubeOkGM PsyS LAYN B.tP.g pn.1) (and (realOk LAYN B.tP.g) (and (compOk LAYN B.tP.g winN)
    (and (tubeOkGM NerS LAYN B.g pn.1) (and (nearOk LAYN 15 B.g B.tP.g)
      (and (dirOkM LAYN (NerOutP one40) [NerOutO.getD 0 0, NerOutO.getD 3 0] B.g pn.1 1 0)
        (outOkM LAYN (NerOutP one40) [NerOutO.getD 1 0, NerOutO.getD 2 0] B.g pn.1 outN))))))))

theorem winOkM_eq : winOkM = winOk := by
  funext ly K KO T pn lo a b e
  simp only [winOkM, winOk, evalPM_eq, nodeAtM_eq]

theorem okW_of {cb : Bl} {B : BoxD} {lo : Bool} {a b e : Nat} (h : rspWM cb B lo a b e = true) : rspW cb B lo a b e = true := by
  simp only [rspWM, tubeOkGM_eq, winOkM_eq] at h
  exact h

theorem okN_of {cb : Bl} {B : BoxN} (h : nerOkM cb B = true) : nerOk cb B = true := by
  simp only [nerOkM, tubeOkGM_eq, dirOkM_eq, outOkM_eq] at h
  exact h

end

end P32T

#print axioms P32T.okW_of
#print axioms P32T.okN_of

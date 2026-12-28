import TileDefs
noncomputable section

set_option autoImplicit false

/-!
# TileFast: the tests with quick reading of long programs, core Lean

The Jacobians are programs of up to 8,810 nodes. The engine reads a node by walking back along the list of all results.
Here the list as it was after every 32 steps is kept too, so a node is read in a few steps, and products by the number zero are left out.
Every test here is EQUAL to the one of `TileDefs` (theorems `.._eq`). The boxes keep the statements `posOk .. = true`, `rspOk .. = true`, `ctrOk .. = true`.
-/

namespace P32T
open PTM PT GK F7W PTMF

noncomputable section

/-- entry `n` of a list of lists, on the recursors -/
def getL (M : List (List CM)) (n : Nat) : List CM :=
  List.rec (motive := fun _ => Nat → List CM) (fun _ => []) (fun h _ ih k => Nat.rec (motive := fun _ => List CM) h (fun j _ => ih j) k) M n

/-- entry `k` of `a`, where `M` holds `a` without its first `c`, `c + 32`, `c + 64`, .. entries -/
def getK (M : List (List CM)) (c : Nat) (a : List CM) (k : Nat) : CM :=
  cond (Nat.ble c k) (getR (getL M (Nat.div (Nat.sub k c) 32)) (Nat.mod (Nat.sub k c) 32)) (getR a k)

/-- `PTM.step` on `getK` -/
def stepM (ly : Lay) (fins pins seeds : List CM) (M : List (List CM)) (c : Nat) (acc : List CM × Bool) : Node → List CM × Bool
  | .bv i => (bvar ly i :: acc.1, acc.2)
  | .fv j => (fins.getD j zero :: acc.1, acc.2)
  | .pv k => (pins.getD k zero :: acc.1, acc.2)
  | .cst a b => (PTM.cst a b :: acc.1, acc.2)
  | .add x y => (PTM.add (getK M c acc.1 (Nat.sub x 1)) (getK M c acc.1 (Nat.sub y 1)) :: acc.1, acc.2)
  | .sub x y => (PTM.sub (getK M c acc.1 (Nat.sub x 1)) (getK M c acc.1 (Nat.sub y 1)) :: acc.1, acc.2)
  | .neg x => (PTM.neg (getK M c acc.1 (Nat.sub x 1)) :: acc.1, acc.2)
  | .mul x y =>
      let r := PTM.mul ly (getK M c acc.1 (Nat.sub x 1)) (getK M c acc.1 (Nat.sub y 1))
      (r.1 :: acc.1, and acc.2 r.2)
  | .smul k x => (PTM.smul k (getK M c acc.1 (Nat.sub x 1)) :: acc.1, acc.2)
  | .rcp x r =>
      let q := PTM.rcp ly (getK M c acc.1 (Nat.sub x 1)) (seeds.getD r zero)
      (q.1 :: acc.1, and acc.2 q.2)
  | .norm x =>
      let q := PTM.norm ly (getK M c acc.1 (Nat.sub x 1))
      (q.1 :: acc.1, and acc.2 q.2)

/-- the walk over a program: results, kept lists, steps since the last kept list -/
def goM (ly : Lay) (fins pins seeds : List CM) (prog : List Node) :
    Nat → List CM × Bool → List (List CM) → (List CM × Bool) × (List (List CM) × Nat) :=
  List.rec (motive := fun _ => Nat → List CM × Bool → List (List CM) → (List CM × Bool) × (List (List CM) × Nat))
    (fun c acc M => (acc, (M, c)))
    (fun n _ ih c acc M =>
      let a := stepM ly fins pins seeds M c acc n
      cond (Nat.beq c 31) (ih 0 a (a.1 :: M)) (ih (Nat.add c 1) a M)) prog

def evalPM (ly : Lay) (prog : List Node) (fins pins seeds : List CM) : (List CM × Bool) × (List (List CM) × Nat) :=
  goM ly fins pins seeds prog 0 ([], true) []

def nodeAtM (r : (List CM × Bool) × (List (List CM) × Nat)) (k : Nat) : CM :=
  getK r.2.1 r.2.2 r.1.1 (Nat.sub (Nat.sub (lenR r.1.1) 1) k)

/-- `tubeOkG` on `evalPM`, without the products by the number zero -/
def tubeOkGM (S : Sys) (ly : Lay) (T : GTile) (pn : List CM) : Bool :=
  let one := Int.ofNat ly.ONE
  let cen := mkAll ly T.cen
  let Y := T.Y.map (mkAll ly)
  let rF := evalPM ly (S.FP one) cen.1 pn []
  let Fc := S.FO.map (nodeAtM rF)
  let rJ := evalPM ly (S.JP one) (List.zipWith adde cen.1 T.rad) pn []
  let Jt := S.JO.map (fun row => row.map (nodeAtM rJ))
  and (shapeOK S.m S.FO S.JO T.rad T.Y) (and (Nat.beq T.cen.length S.m) (and cen.2 (and (Y.all (fun r => r.2)) (and rF.1.2 (and rJ.1.2
    ((List.range S.m).all (fun i => rowCheckQF ly Fc Jt T.rad (T.inr.getD i 0) ((Y.getD i ([], false)).1) i)))))))

def outOkM (ly : Lay) (K : List Node) (KO : List Nat) (T : GTile) (pn : List CM) (bl : Bl) : Bool :=
  let r := evalPM ly K (List.zipWith adde (mkAll ly T.cen).1 T.rad) pn []
  and r.1.2 ((List.range KO.length).all fun j =>
    let x := norm ly (sub (nodeAtM r (KO.getD j 0)) (cst (bl.getD j (0, 0)).1 0))
    and x.2 (Nat.ble (hi x.1) (bl.getD j (0, 0)).2))

def exOkM (ly : Lay) (K : List Node) (KO : List Nat) (T : GTile) (pn : List CM) (kind p : Nat) (q : Int) (neg : Bool) : Bool :=
  let r := evalPM ly K (List.zipWith adde (mkAll ly T.cen).1 T.rad) pn []
  let nd := fun j => nodeAtM r (KO.getD j 0)
  let e := conjR (nd (cond neg 5 4))
  let dir := fun j => let m := mul ly (nd j) e; and m.2 (reNegR ly (rot p q m.1))
  and r.1.2 (and (loOk ly (nd 3) 1) (cond (Nat.beq kind 0) (and (dir 0) (dir 1)) (dir 2)))

def dirOkM (ly : Lay) (K : List Node) (KO : List Nat) (T : GTile) (pn : List CM) (p : Nat) (q : Int) : Bool :=
  let r := evalPM ly K (List.zipWith adde (mkAll ly T.cen).1 T.rad) pn []
  let m := mul ly (nodeAtM r (KO.getD 0 0)) (conjR (nodeAtM r (KO.getD 1 0)))
  and r.1.2 (and m.2 (reNegR ly (rot p q m.1)))

def posOkM (cb : Bl) (B : BoxD) : Bool :=
  let pn := pinsB (wideB ++ cb) LAY B.xc B.hw
  and (boxOk 2 B.tP) (and pn.2 (and (tubeOkGM PosS LAY B.P pn.1) (and (realOk LAY B.P) (and (compOk LAY B.P winB)
    (and (Nat.beq B.bl.length 11) (outOkM LAY (PosOutP one40) PosOutO B.P pn.1 B.bl))))))

def rspOkM (cb : Bl) (B : BoxD) : Bool :=
  let pn := pinsB (B.bl ++ cb) LAY B.xc B.hw
  and pn.2 (and (tubeOkGM RspS LAY B.R pn.1) (and (nearOk LAY 15 B.R B.P) (exOkM LAY (RspOutP one40) RspOutO B.R pn.1 B.kind B.p B.q B.neg)))

def ctrOkM (cb : Bl) (B : BoxD) : Bool :=
  let pn := pinsB (B.bl ++ cb) LAY B.xc B.hw
  and pn.2 (and (tubeOkGM CtrS LAY B.R pn.1) (and (nearOk LAY 15 B.R B.P) (dirOkM LAY (CtrOutP one40) [CtrOutO.getD 0 0, CtrOutO.getD 2 0] B.R pn.1 1 0)))

/-! ## Equality -/

theorem getL_eq (M : List (List CM)) (n : Nat) : getL M n = M.getD n [] := by
  induction M generalizing n with
  | nil => rfl
  | cons h t ih =>
    cases n with
    | zero => rfl
    | succ k => exact (ih k).trans rfl

/-- `M` holds the ends of `a` -/
def InvM (M : List (List CM)) (c : Nat) (a : List CM) : Prop := ∀ q, getL M q = a.drop (c + 32 * q)

theorem getK_eq {M : List (List CM)} {c : Nat} {a : List CM} (h : InvM M c a) (k : Nat) : getK M c a k = a.getD k zero := by
  unfold getK
  cases hb : Nat.ble c k with
  | false => exact getR_eq a k
  | true =>
    have hle : c ≤ k := Nat.le_of_ble_eq_true hb
    show getR (getL M (Nat.div (Nat.sub k c) 32)) (Nat.mod (Nat.sub k c) 32) = a.getD k zero
    rw [getR_eq, h, List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
    congr 1
    show c + 32 * ((k - c) / 32) + (k - c) % 32 = k
    omega

theorem stepM_eq {ly : Lay} {fins pins seeds : List CM} {M : List (List CM)} {c : Nat} {acc : List CM × Bool} (h : InvM M c acc.1) (n : Node) :
    stepM ly fins pins seeds M c acc n = step ly fins pins seeds acc n := by
  cases n <;> simp only [stepM, step, getB, getK_eq h]

theorem step_cons (ly : Lay) (fins pins seeds : List CM) (acc : List CM × Bool) (n : Node) :
    ∃ v, (step ly fins pins seeds acc n).1 = v :: acc.1 := by
  cases n <;> exact ⟨_, rfl⟩

theorem goM_eq (ly : Lay) (fins pins seeds : List CM) (prog : List Node) : ∀ (c : Nat) (acc : List CM × Bool) (M : List (List CM)), InvM M c acc.1 →
    (goM ly fins pins seeds prog c acc M).1 = prog.foldl (step ly fins pins seeds) acc ∧
      InvM (goM ly fins pins seeds prog c acc M).2.1 (goM ly fins pins seeds prog c acc M).2.2 (goM ly fins pins seeds prog c acc M).1.1 := by
  induction prog with
  | nil => exact fun c acc M h => ⟨rfl, h⟩
  | cons n L ih =>
    intro c acc M h
    have e : goM ly fins pins seeds (n :: L) c acc M =
        cond (Nat.beq c 31) (goM ly fins pins seeds L 0 (stepM ly fins pins seeds M c acc n) ((stepM ly fins pins seeds M c acc n).1 :: M))
          (goM ly fins pins seeds L (Nat.add c 1) (stepM ly fins pins seeds M c acc n) M) := rfl
    obtain ⟨v, hv⟩ := step_cons ly fins pins seeds acc n
    rw [e, stepM_eq h, List.foldl_cons]
    cases hb : Nat.beq c 31 with
    | true =>
      have hc : c = 31 := Nat.eq_of_beq_eq_true hb
      refine ih 0 _ _ (fun q => ?_)
      cases q with
      | zero => rfl
      | succ q =>
        show getL M q = _
        rw [h q, hv, hc, show 0 + 32 * (q + 1) = (31 + 32 * q) + 1 by omega, List.drop_succ_cons]
    | false =>
      refine ih (Nat.add c 1) _ _ (fun q => ?_)
      rw [h q, hv, show Nat.add c 1 + 32 * q = (c + 32 * q) + 1 by show c + 1 + 32 * q = _; omega, List.drop_succ_cons]

theorem evalPM_eq (ly : Lay) (prog : List Node) (fins pins seeds : List CM) : (evalPM ly prog fins pins seeds).1 = evalP ly prog fins pins seeds :=
  (goM_eq ly fins pins seeds prog 0 ([], true) [] (fun q => (List.drop_nil).symm)).1

theorem nodeAtM_eq (ly : Lay) (prog : List Node) (fins pins seeds : List CM) :
    nodeAtM (evalPM ly prog fins pins seeds) = nodeAt (evalP ly prog fins pins seeds).1 := by
  funext k
  have h : InvM (evalPM ly prog fins pins seeds).2.1 (evalPM ly prog fins pins seeds).2.2 (evalPM ly prog fins pins seeds).1.1 :=
    (goM_eq ly fins pins seeds prog 0 ([], true) [] (fun q => (List.drop_nil).symm)).2
  have e := evalPM_eq ly prog fins pins seeds
  show getK (evalPM ly prog fins pins seeds).2.1 (evalPM ly prog fins pins seeds).2.2 (evalPM ly prog fins pins seeds).1.1 _ = _
  rw [getK_eq h, lenR_eq]
  show ((evalPM ly prog fins pins seeds).1.1).getD (Nat.sub (Nat.sub (evalPM ly prog fins pins seeds).1.1.length 1) k) zero = _
  rw [e]
  rfl

theorem tubeOkGM_eq : tubeOkGM = tubeOkG := by
  funext S ly T pn
  simp only [tubeOkGM, tubeOkG, rowCheckQF_eq, evalPM_eq, nodeAtM_eq]

theorem outOkM_eq : outOkM = outOk := by
  funext ly K KO T pn bl
  simp only [outOkM, outOk, evalPM_eq, nodeAtM_eq]

theorem exOkM_eq : exOkM = exOk := by
  funext ly K KO T pn kind p q neg
  simp only [exOkM, exOk, evalPM_eq, nodeAtM_eq]

theorem dirOkM_eq : dirOkM = dirOk := by
  funext ly K KO T pn p q
  simp only [dirOkM, dirOk, evalPM_eq, nodeAtM_eq]

theorem okP_of {cb : Bl} {B : BoxD} (h : posOkM cb B = true) : posOk cb B = true := by
  simp only [posOkM, tubeOkGM_eq, outOkM_eq] at h
  exact h

theorem okR_of {cb : Bl} {B : BoxD} (h : rspOkM cb B = true) : rspOk cb B = true := by
  simp only [rspOkM, tubeOkGM_eq, exOkM_eq] at h
  exact h

theorem okC_of {cb : Bl} {B : BoxD} (h : ctrOkM cb B = true) : ctrOk cb B = true := by
  simp only [ctrOkM, tubeOkGM_eq, dirOkM_eq] at h
  exact h

end

end P32T

#print axioms P32T.okP_of
#print axioms P32T.okR_of
#print axioms P32T.okC_of

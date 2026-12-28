import F7Prog
import PTMFastEq_v1
noncomputable section

set_option autoImplicit false

/-!
# The tile test with quicker walks (`F7Fast.lean`)

`tileOkF = tileOk` for every layout, flag and tile (PROVED below, `tileOkF_eq`). Two changes only:
* results of a program are read by recursors (`PTMF.evalPF`, `PTMF.nodeAtF` of S/d3lean/ptm/fast),
* a product by a Jacobian entry that is the number zero is left out of a row.
A leaf keeps the statement `tileOk .. = true`.
-/

namespace F7W

open PTM PT

noncomputable section

/-- the model is exactly zero -/
def isZ (v : CM) : Bool :=
  Int.rec (motive := fun _ => Bool) (fun m => Int.rec (motive := fun _ => Bool) (fun k => and (Nat.beq m 0) (and (Nat.beq k 0) (and (Nat.beq v.L 0) (Nat.beq v.e 0))))
    (fun _ => false) v.im) (fun _ => false) v.re

/-- `dotX` without the products by zero -/
def dotXF (x0 : XM) (row v : List CM) : XM :=
  (List.zip row v).foldl (fun acc p => cond (isZ p.2) acc (xadd acc (xmul p.1 p.2))) x0

def rowCheckQF (ly : Lay) (Fc : List CM) (Jt : List (List CM)) (rad : List Nat) (q : Nat) (Yi : List CM) (i : Nat) : Bool :=
  let rh := xhi ly (dotXF xzero Yi Fc)
  let bs := (List.range rad.length).foldl (fun acc j =>
      let bj := xhi ly (dotXF (xdel ly i j) Yi (colOf Jt j))
      (Nat.add acc.1 (Nat.mul bj.1 (rad.getD j 0)), and acc.2 bj.2)) (0, true)
  and rh.2 (and bs.2 (and (Nat.ble (Nat.add (Nat.mul rh.1 ly.ONE) bs.1) (Nat.mul q ly.ONE)) (Nat.blt q (rad.getD i 0))))

def tubeOkF (ly : Lay) (T : WTile) (pn : List CM) : Bool :=
  let one := Int.ofNat ly.ONE
  let cen := mkAll ly T.cen
  let Y := T.Y.map (mkAll ly)
  let rF := PTMF.evalPF ly (F7P one) cen.1 pn []
  let Fc := F7O.map (PTMF.nodeAtF rF.1)
  let rJ := PTMF.evalPF ly (F7JP one) (List.zipWith adde cen.1 T.rad) pn []
  let Jt := F7JO.map (fun row => row.map (PTMF.nodeAtF rJ.1))
  and (shapeOK 7 F7O F7JO T.rad T.Y) (and (Nat.beq T.cen.length 7) (and cen.2 (and (Y.all (fun r => r.2)) (and rF.2 (and rJ.2
    ((List.range 7).all (fun i => rowCheckQF ly Fc Jt T.rad (T.inr.getD i 0) ((Y.getD i ([], false)).1) i)))))))

def killOkF (ly : Lay) (T : WTile) (pn : List CM) : Bool :=
  let r := PTMF.evalPF ly (KP T.kind T.which (Int.ofNat ly.ONE)) (List.zipWith adde (mkAll ly T.cen).1 T.rad) pn []
  let KO := KO T.kind T.which
  let m := mul ly (PTMF.nodeAtF r.1 (KO.getD 0 0)) (conjR (PTMF.nodeAtF r.1 (KO.getD 1 0)))
  and r.2 (and m.2 (reNegR ly (rot T.p T.q m.1)))

def nzOkF (ly : Lay) (T : WTile) (pn : List CM) : Bool :=
  let r := PTMF.evalPF ly (D01P (Int.ofNat ly.ONE)) (List.zipWith adde (mkAll ly T.cen).1 T.rad) pn []
  and r.2 (and (loOk ly (PTMF.nodeAtF r.1 (D01O.getD 0 0)) 1) (loOk ly (PTMF.nodeAtF r.1 (D01O.getD 1 0)) 1))

def kindOkF (ly : Lay) (T : WTile) (pn : List CM) : Bool :=
  cond (Nat.beq T.kind 3) (and (mirOk ly T) (nzOkF ly T pn))
    (cond (Nat.beq T.kind 1) (colOk ly T pn) (cond (Nat.beq T.kind 2) (kiteOk ly T pn)
      (and (or (Nat.beq T.kind 0) (Nat.beq T.kind 5)) (killOkF ly T pn))))

def tileOkF (ly : Lay) (ns : Bool) (T : WTile) : Bool :=
  let pn := pinsOf ly T.x2c T.hw2 T.x3c T.hw3
  and (and (ile 1 T.hw2) (ile 1 T.hw3)) (and (tubeOkF ly T pn) (and (kindOkF ly T pn) (cond ns (nzOkF ly T pn) true)))

theorem isZ_eq {v : CM} (h : isZ v = true) : v = ⟨0, 0, 0, 0⟩ := by
  obtain ⟨re, im, L, e⟩ := v
  cases re with
  | ofNat m =>
    cases im with
    | ofNat k =>
      have h' : (Nat.beq m 0 && (Nat.beq k 0 && (Nat.beq L 0 && Nat.beq e 0))) = true := h
      simp only [Bool.and_eq_true, Nat.beq_eq] at h'
      obtain ⟨h1, h2, h3, h4⟩ := h'
      subst h1 h2 h3 h4
      rfl
    | negSucc k => exact absurd h (by show ¬ (false = true); decide)
  | negSucc m => exact absurd h (by show ¬ (false = true); decide)

theorem iadd_z (a : Int) : iadd a 0 = a := by cases a <;> rfl
theorem imul_z (a : Int) : imul a 0 = 0 := by cases a <;> rfl
theorem z_imul (b : Int) : imul 0 b = 0 := by
  cases b with
  | ofNat n => show Int.ofNat (Nat.mul 0 n) = 0; rw [Nat.mul_eq, Nat.zero_mul]; rfl
  | negSucc n => show inegOfNat (Nat.mul 0 (Nat.succ n)) = 0; rw [Nat.mul_eq, Nat.zero_mul]; rfl

theorem xadd_xmul_z (acc : XM) (a : CM) : xadd acc (xmul a ⟨0, 0, 0, 0⟩) = acc := by
  have h : xmul a ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
    show XM.mk (isub (imul 0 (iadd a.re a.im)) (imul a.im (iadd 0 0))) (iadd (imul 0 (iadd a.re a.im)) (imul a.re (isub 0 0)))
      (Nat.mul a.L 0) (Nat.add (Nat.mul a.e (Nat.add 0 0)) (Nat.mul 0 a.L)) = _
    have e1 : isub 0 0 = 0 := rfl
    have e2 : iadd 0 0 = 0 := rfl
    have e3 : Nat.mul 0 a.L = 0 := Nat.zero_mul _
    rw [e1, e2, z_imul, imul_z, imul_z, e1, e2, e3]
    rfl
  rw [h]
  show XM.mk (iadd acc.re 0) (iadd acc.im 0) (Nat.add acc.L 0) (Nat.add acc.e 0) = acc
  rw [iadd_z, iadd_z]
  rfl

theorem dotXF_eq : dotXF = dotX := by
  funext x0 row v
  have h : (fun (acc : XM) (p : CM × CM) => cond (isZ p.2) acc (xadd acc (xmul p.1 p.2))) = fun acc p => xadd acc (xmul p.1 p.2) := by
    funext acc p
    cases hz : isZ p.2 with
    | false => rfl
    | true => rw [isZ_eq hz, xadd_xmul_z]; rfl
  unfold dotXF dotX
  rw [h]

theorem rowCheckQF_eq : rowCheckQF = rowCheckQ := by
  funext ly Fc Jt rad q Yi i
  simp only [rowCheckQF, rowCheckQ, dotXF_eq]

theorem tubeOkF_eq : tubeOkF = tubeOk := by
  funext ly T pn
  simp only [tubeOkF, tubeOk, rowCheckQF_eq, PTMF.evalPF_eq, PTMF.nodeAtF_eq]

theorem killOkF_eq : killOkF = killOk := by
  funext ly T pn
  simp only [killOkF, killOk, PTMF.evalPF_eq, PTMF.nodeAtF_eq]

theorem nzOkF_eq : nzOkF = nzOk := by
  funext ly T pn
  simp only [nzOkF, nzOk, PTMF.evalPF_eq, PTMF.nodeAtF_eq]

theorem kindOkF_eq : kindOkF = kindOk := by
  funext ly T pn
  simp only [kindOkF, kindOk, killOkF_eq, nzOkF_eq]

theorem tileOkF_eq : tileOkF = tileOk := by
  funext ly ns T
  simp only [tileOkF, tileOk, tubeOkF_eq, kindOkF_eq, nzOkF_eq]

end

end F7W

#print axioms F7W.tileOkF_eq

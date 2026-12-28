import PTMDotF_v1
import PTMKill_v1
import PTMDiff_v1
import Lean
noncomputable section

set_option autoImplicit false

/-!
# The tile test with free degree (`F7Prog.lean`)

Definitions only, core Lean, on the engine `PTM` (packed Taylor models, any layout `ly` with two base variables u, v).
Unknowns `fv 0 .. 6` = W2, W3, v02, v12, v03, v13, v23. Pins: 0 x2, 1 x3, 2 i x2, 3 i x3, 4 i - x2, 5 -i - x2, 6 i - x3, 7 -i - x3,
with x2 = (x2c + hw2 u) / 2^SC, x3 = (x3c + hw3 v) / 2^SC. `one` = 2^SC.
Nothing is proved here (`F7JP_eq` only says that the Jacobian list is `diffP` of the equations).
-/

namespace F7W

open PTM PT

/-- closes `a = b` by `Eq.refl a`, checked by the kernel alone -/
elab "krefl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some (_, a, _) := (← Lean.instantiateMVars (← g.getType)).eq? | throwError "krefl: no equation"
  g.assign (← Lean.Meta.mkEqRefl a)

/-- the equations: outputs `F7O` = F0 .. F4 of F7Eval, 2 F5, 2 F6 -/
def F7P (one : Int) : List Node :=
  [.fv 0, .fv 1, .fv 2, .fv 3, .fv 4, .fv 5, .fv 6, .pv 0, .pv 1, .pv 2, .pv 3, .pv 4, .pv 5, .pv 6, .pv 7, .cst 0 one, .cst 0 (PT.ineg one), .cst one 0,
  .cst (PT.imul 4 one) 0, .sub 19 18, .sub 13 12, .mul 21 11, .mul 21 13, .sub 2 1, .sub 5 4, .sub 1 2, .add 3 2, .mul 25 25, .mul 25 25, .mul 25 25, .mul 25 25,
  .mul 25 25, .sub 17 32, .mul 22 1, .sub 18 34, .mul 23 1, .sub 21 35, .mul 24 1, .sub 22 37, .mul 25 1, .mul 21 20, .mul 14 8, .add 24 1, .mul 15 8, .add 26 1,
  .mul 16 8, .add 28 1, .mul 17 8, .add 30 1, .mul 18 9, .add 32 1, .mul 49 24, .mul 49 24, .mul 49 24, .mul 49 24, .mul 49 24, .sub 5 3, .mul 31 1, .sub 6 4, .mul 34 1,
  .sub 3 1, .mul 35 10, .mul 37 10, .sub 2 1, .add 13 10, .sub 1 10, .sub 1 49, .smul 2 44, .mul 17 14, .sub 1 14, .mul 3 1, .mul 8 5, .sub 2 1]
def F7O : List Nat := [42, 44, 46, 48, 50, 60, 72]

/-- the Jacobian program: `diffP one 7 (F7P one)` -/
def F7JP (one : Int) : List Node :=
  [.cst one 0, .cst 0 0, .fv 0, .fv 1, .fv 2, .fv 3, .fv 4, .fv 5, .fv 6, .pv 0, .pv 1, .pv 2, .pv 3, .pv 4, .pv 5, .pv 6, .pv 7, .cst 0 one, .cst 0 (PT.ineg one),
  .cst one 0, .cst (PT.imul 4 one) 0, .sub 19 18, .neg 22, .sub 14 13, .mul 22 12, .mul 25 13, .mul 23 15, .mul 27 16, .sub 4 2, .neg 2, .sub 9 7, .sub 1 3, .sub 32 7,
  .sub 11 4, .add 6 4, .add 10 35, .add 7 14, .mul 33 33, .mul 38 34, .mul 35 39, .add 2 1, .mul 36 36, .mul 42 37, .mul 38 43, .add 2 1, .mul 39 39, .mul 46 40,
  .mul 41 47, .add 2 1, .mul 42 42, .mul 50 43, .mul 44 51, .add 2 1, .mul 45 45, .mul 54 46, .mul 47 55, .add 2 1, .sub 40 55, .neg 58, .mul 46 2, .mul 47 2, .sub 43 59,
  .neg 62, .mul 49 2, .mul 50 2, .sub 48 62, .neg 66, .mul 52 2, .mul 53 2, .sub 51 66, .neg 70, .mul 55 2, .mul 56 2, .mul 52 50, .mul 74 51, .mul 53 52, .mul 39 17,
  .mul 40 17, .mul 38 19, .add 59 3, .mul 39 17, .mul 40 17, .mul 38 19, .add 63 3, .mul 39 17, .mul 40 17, .mul 38 19, .add 67 3, .mul 39 17, .mul 40 17, .mul 38 19,
  .add 71 3, .mul 39 19, .mul 40 19, .mul 41 19, .mul 39 22, .add 76 4, .mul 93 60, .mul 98 61, .mul 95 59, .add 2 1, .mul 96 60, .mul 102 61, .mul 98 59, .add 2 1,
  .mul 99 60, .mul 106 61, .mul 101 59, .add 2 1, .mul 102 60, .mul 110 61, .mul 104 59, .add 2 1, .mul 105 60, .mul 114 61, .mul 107 59, .add 2 1, .sub 20 12, .neg 10,
  .mul 85 2, .mul 85 3, .mul 85 4, .mul 88 22, .mul 89 5, .sub 23 15, .neg 13, .mul 95 2, .mul 95 3, .mul 95 4, .mul 98 25, .mul 99 5, .sub 12 5, .sub 12 5, .sub 12 5,
  .neg 5, .neg 5, .mul 102 39, .mul 102 40, .mul 102 41, .mul 105 39, .mul 109 39, .mul 109 40, .mul 109 41, .mul 112 39, .sub 8 4, .sub 8 4, .sub 8 4, .neg 4, .add 51 39,
  .sub 1 36, .neg 34, .sub 2 132, .smul 2 124, .smul 2 128, .smul 2 125, .mul 58 46, .mul 56 47, .mul 60 45, .sub 3 45, .neg 43, .mul 8 2, .mul 8 3, .mul 8 4, .mul 11 7,
  .mul 12 7, .mul 13 6, .mul 22 15, .mul 22 16, .mul 22 17, .mul 30 18, .mul 26 70, .add 2 1, .mul 25 21, .mul 29 61, .mul 30 24, .sub 15 9, .sub 15 9, .sub 15 9,
  .sub 15 7, .neg 7, .sub 16 7, .sub 16 7]
def F7JO : List (List Nat) := [[77, 1, 78, 1, 1, 1, 1], [81, 1, 1, 82, 1, 1, 1], [1, 85, 1, 1, 86, 1, 1], [1, 89, 1, 1, 1, 90, 1], [93, 94, 1, 1, 1, 1, 95], [132, 133, 122, 134, 123, 135, 1], [176, 177, 178, 179, 1, 180, 181]]

theorem F7JP_eq (one : Int) : (diffP one 7 (F7P one)).1 = F7JP one := by krefl
theorem F7JO_eq (one : Int) : jacOut (diffP one 7 (F7P one)).2 F7O 7 = F7JO := by krefl

/-! Exclusions: outputs `[n, e]`. For every solution in scope `n conj e` is real and not negative:
`which` 0: n = M2 e / 2, `which` 1: n = M3 e / 2, `which` 2: n = (x2 - M3 (x3 - x2) / 2) e.
Kind 0: n2 = 2 (W3 - x3)(iB - N), e2 = 4 d1 (iB a - N), n3 = 2 (x2 - W2)(iB - N), e3 = 4 d1 (iB c - N).
Kind 5: n2 = (W3 - x3)(1 - d), e2 = 2 d1 (a - e), n3 = (x2 - W2)(1 - b), e3 = 2 d1 (c - e).
`which` 2: n = x2 e3 - n3 (x3 - x2), e = e3. -/
def K00P (one : Int) : List Node :=
  [.fv 0, .fv 1, .fv 2, .fv 3, .pv 0, .pv 1, .pv 2, .pv 3, .sub 8 7, .sub 5 4, .mul 10 3, .mul 10 5, .sub 2 1, .sub 5 4, .sub 1 2, .add 3 2, .mul 14 14, .mul 15 1,
  .mul 15 15, .mul 16 1, .smul 2 8, .mul 6 4, .mul 8 3, .sub 2 1, .sub 4 1, .mul 8 5, .sub 1 3, .mul 12 1, .sub 27 23, .mul 5 1]
def K00O : List Nat := [29, 27]
def K01P (one : Int) : List Node :=
  [.fv 0, .fv 1, .fv 2, .fv 3, .fv 4, .pv 0, .pv 1, .pv 2, .pv 3, .sub 9 8, .sub 5 4, .mul 11 3, .mul 11 5, .sub 2 1, .sub 5 4, .sub 1 2, .add 3 2, .mul 15 15, .mul 16 1,
  .mul 16 16, .mul 17 1, .mul 17 17, .mul 18 1, .smul 2 10, .mul 8 6, .mul 10 5, .sub 2 1, .sub 4 1, .mul 6 5, .sub 1 3, .mul 14 1, .sub 26 31, .mul 5 1]
def K01O : List Nat := [32, 30]
def K02P (one : Int) : List Node :=
  [.fv 0, .fv 1, .fv 2, .fv 3, .fv 4, .pv 0, .pv 1, .pv 2, .pv 3, .sub 9 8, .sub 5 4, .mul 11 3, .mul 11 5, .sub 2 1, .sub 5 4, .sub 1 2, .add 3 2, .mul 15 15, .mul 16 1,
  .mul 16 16, .mul 17 1, .mul 17 17, .mul 18 1, .smul 2 10, .mul 8 6, .mul 10 5, .sub 2 1, .sub 4 1, .mul 6 5, .sub 1 3, .mul 14 1, .sub 26 31, .mul 5 1, .mul 28 3,
  .mul 24 2, .add 2 1]
def K02O : List Nat := [35, 30]
def K50P (one : Int) : List Node :=
  [.fv 0, .fv 1, .fv 2, .fv 5, .fv 6, .pv 0, .pv 1, .pv 2, .pv 3, .cst one 0, .sub 10 9, .sub 6 5, .mul 12 4, .mul 12 6, .sub 2 1, .sub 5 4, .add 2 1, .mul 15 15,
  .mul 16 1, .mul 16 16, .mul 17 1, .mul 17 17, .mul 18 1, .sub 14 3, .sub 6 2, .mul 9 1, .sub 25 20, .mul 4 1]
def K50O : List Nat := [27, 25]
def K51P (one : Int) : List Node :=
  [.fv 0, .fv 1, .fv 3, .fv 4, .fv 6, .pv 0, .pv 1, .pv 2, .pv 3, .cst one 0, .sub 10 9, .sub 6 5, .mul 12 4, .mul 12 6, .sub 2 1, .sub 5 4, .add 2 1, .mul 15 15,
  .mul 16 1, .mul 16 16, .mul 17 1, .mul 17 17, .mul 18 1, .sub 14 5, .sub 4 2, .mul 9 1, .sub 21 26, .mul 4 1]
def K51O : List Nat := [27, 25]
def K52P (one : Int) : List Node :=
  [.fv 0, .fv 1, .fv 3, .fv 4, .fv 6, .pv 0, .pv 1, .pv 2, .pv 3, .cst one 0, .sub 10 9, .sub 6 5, .mul 12 4, .mul 12 6, .sub 2 1, .sub 5 4, .add 2 1, .mul 15 15,
  .mul 16 1, .mul 16 16, .mul 17 1, .mul 17 17, .mul 18 1, .sub 14 5, .sub 4 2, .mul 9 1, .sub 21 26, .mul 4 1, .mul 23 3, .mul 18 2, .add 2 1]
def K52O : List Nat := [30, 25]

def KP (kind which : Nat) (one : Int) : List Node :=
  cond (Nat.beq kind 0) (cond (Nat.beq which 0) (K00P one) (cond (Nat.beq which 1) (K01P one) (K02P one)))
    (cond (Nat.beq which 0) (K50P one) (cond (Nat.beq which 1) (K51P one) (K52P one)))
def KO (kind which : Nat) : List Nat :=
  cond (Nat.beq kind 0) (cond (Nat.beq which 0) K00O (cond (Nat.beq which 1) K01O K02O))
    (cond (Nat.beq which 0) K50O (cond (Nat.beq which 1) K51O K52O))

/-- outputs `[2 d0, 2 d1]` = `[A - iB, A + iB]` -/
def D01P (one : Int) : List Node :=
  [.fv 0, .fv 1, .pv 0, .pv 1, .pv 2, .pv 3, .sub 6 5, .sub 5 4, .mul 8 3, .mul 8 5, .sub 2 1, .sub 5 4, .sub 1 2, .add 3 2]
def D01O : List Nat := [12, 13]

/-- the exact model of the monomial `c b_i / 2 ^ SC` (text of `PTM.monoCM` in PTMSemMono_v2) -/
def monoL (ly : Lay) (i : Nat) (c : Int) : CM := ⟨c * Int.ofNat (Nat.shiftLeft 1 (ly.VSH.getD i 0)), 0, natAbsI c, 0⟩

/-- `i x`, exact (text of `PTM.CL.timesI`) -/
def timesI (x : CM) : CM := ⟨ineg x.im, x.re, x.L, x.e⟩

def x2M (ly : Lay) (x2c hw2 : Int) : CM := add (cst x2c 0) (monoL ly 0 hw2)
def x3M (ly : Lay) (x3c hw3 : Int) : CM := add (cst x3c 0) (monoL ly 1 hw3)

/-- the pins 0 .. 7 -/
def pinsOf (ly : Lay) (x2c hw2 x3c hw3 : Int) : List CM :=
  let one := Int.ofNat ly.ONE
  let x2 := x2M ly x2c hw2
  let x3 := x3M ly x3c hw3
  [x2, x3, timesI x2, timesI x3, sub (cst 0 one) x2, sub (cst 0 (ineg one)) x2, sub (cst 0 one) x3, sub (cst 0 (ineg one)) x3]

/-- one tile. `cen`, `Y`: packed polynomials (re, im), `rad`: radii of the tube, `inr`: inner radii (the zero lies within them),
`kind` 0, 5 with `which` 0, 1, 2 and the direction `(p, q)`, `kind` 1 (collinear zero), 2 (real kite), 3 (the zero is its own mirror
image). For the kinds 1, 2 the field `p` is a lower bound of `|x2 - x3|` in units -/
structure WTile where
  x2c : Int
  hw2 : Int
  x3c : Int
  hw3 : Int
  cen : List (Int × Int)
  rad : List Nat
  inr : List Nat
  Y : List (List (Int × Int))
  kind : Nat
  which : Nat
  p : Nat
  q : Int

/-- row `i` of the Krawczyk test with inner radius `q`: `rho_i 2^SC + ∑_j B_ij r_j ≤ q 2^SC` and `q < r_i` -/
def rowCheckQ (ly : Lay) (Fc : List CM) (Jt : List (List CM)) (rad : List Nat) (q : Nat) (Yi : List CM) (i : Nat) : Bool :=
  let rh := xhi ly (dotX xzero Yi Fc)
  let bs := (List.range rad.length).foldl (fun acc j =>
      let bj := xhi ly (dotX (xdel ly i j) Yi (colOf Jt j))
      (Nat.add acc.1 (Nat.mul bj.1 (rad.getD j 0)), and acc.2 bj.2)) (0, true)
  and rh.2 (and bs.2 (and (Nat.ble (Nat.add (Nat.mul rh.1 ly.ONE) bs.1) (Nat.mul q ly.ONE)) (Nat.blt q (rad.getD i 0))))

/-- the Krawczyk part -/
def tubeOk (ly : Lay) (T : WTile) (pn : List CM) : Bool :=
  let one := Int.ofNat ly.ONE
  let cen := mkAll ly T.cen
  let Y := T.Y.map (mkAll ly)
  let rF := evalP ly (F7P one) cen.1 pn []
  let Fc := F7O.map (nodeAt rF.1)
  let rJ := evalP ly (F7JP one) (List.zipWith adde cen.1 T.rad) pn []
  let Jt := F7JO.map (fun row => row.map (nodeAt rJ.1))
  and (shapeOK 7 F7O F7JO T.rad T.Y) (and (Nat.beq T.cen.length 7) (and cen.2 (and (Y.all (fun r => r.2)) (and rF.2 (and rJ.2
    ((List.range 7).all (fun i => rowCheckQ ly Fc Jt T.rad (T.inr.getD i 0) ((Y.getD i ([], false)).1) i)))))))

/-- `Re f < 0` at REAL base points: constant term `r < 0` with `|r|` above the l1 of the other real coefficients plus `e` -/
def reNegR (ly : Lay) (x : CM) : Bool :=
  let r := dig0 ly x.re
  and (Nat.blt x.L ly.HALF) (and (ile r 0) (Nat.blt (Nat.add (Nat.sub (l1N ly x.re) (natAbsI r)) x.e) (natAbsI r)))

/-- `(p + i q) x` -/
def rot (p : Nat) (q : Int) (x : CM) : CM := add (smul (Int.ofNat p) x) (smul q (timesI x))

/-- exclusion of kind 0 or 5: `Re ((p + i q) n conj e) < 0` on the tube at real u, v -/
def killOk (ly : Lay) (T : WTile) (pn : List CM) : Bool :=
  let r := evalP ly (KP T.kind T.which (Int.ofNat ly.ONE)) (List.zipWith adde (mkAll ly T.cen).1 T.rad) pn []
  let KO := KO T.kind T.which
  let m := mul ly (nodeAt r.1 (KO.getD 0 0)) (conjR (nodeAt r.1 (KO.getD 1 0)))
  and r.2 (and m.2 (reNegR ly (rot T.p T.q m.1)))

/-- `d0 ≠ 0` and `d1 ≠ 0` on the tube -/
def nzOk (ly : Lay) (T : WTile) (pn : List CM) : Bool :=
  let r := evalP ly (D01P (Int.ofNat ly.ONE)) (List.zipWith adde (mkAll ly T.cen).1 T.rad) pn []
  and r.2 (and (loOk ly (nodeAt r.1 (D01O.getD 0 0)) 1) (loOk ly (nodeAt r.1 (D01O.getD 1 0)) 1))

/-- the mirror image of the zero lies in the tube: `|conj c_a - c_b| + inr_a ≤ rad_b` for the seven pairs -/
def mirOk (ly : Lay) (T : WTile) : Bool :=
  let c := (mkAll ly T.cen).1
  [(0, 0), (1, 1), (3, 2), (2, 3), (5, 4), (4, 5), (6, 6)].all (fun ab : Nat × Nat =>
    let x := norm ly (sub (conjR (c.getD ab.1 zero)) (c.getD ab.2 zero))
    and x.2 (Nat.ble (Nat.add (hi x.1) (T.inr.getD ab.1 0)) (T.rad.getD ab.2 0)))

/-- `|f| <= (r / 2^SC) (den / 2^SC)` from the l1 norm -/
def nearOk (ly : Lay) (x : CM × Bool) (r den : Nat) : Bool :=
  let y := norm ly x.1
  and x.2 (and y.2 (Nat.ble (Nat.mul (hi y.1) ly.ONE) (Nat.mul r den)))

/-- kind 1, the zero is the collinear one: W2 = x2, W3 = x3, v02 = ± 2 i / (i - x2), v12 = ± 2 i / (-i - x2), .., v23 = ± 2 i / (x2 - x3)
lies in the tube. `|i - x| >= 1`, `T.p` / 2^SC is a lower bound of `|x2 - x3|` -/
def colOk (ly : Lay) (T : WTile) (pn : List CM) : Bool :=
  let c := (mkAll ly T.cen).1
  let i2 := cst 0 (imul 2 (Int.ofNat ly.ONE))
  let x23 := sub (pn.getD 0 zero) (pn.getD 1 zero)
  let v := fun (j : Nat) (y : CM) (den : Nat) =>
    let m := mul ly (c.getD j zero) y
    or (nearOk ly (sub i2 m.1, m.2) (T.rad.getD j 0) den) (nearOk ly (add i2 m.1, m.2) (T.rad.getD j 0) den)
  and (nearOk ly (sub (pn.getD 0 zero) (c.getD 0 zero), true) (T.rad.getD 0 0) ly.ONE)
    (and (nearOk ly (sub (pn.getD 1 zero) (c.getD 1 zero), true) (T.rad.getD 1 0) ly.ONE)
      (and ([2, 3, 4, 5].all (fun j => v j (pn.getD (Nat.add j 2) zero) ly.ONE)) (and (loOk ly x23 T.p) (v 6 x23 T.p))))

/-- lower bound of `|Re f|` at real base points in units, 0 if there is none -/
def reLo (ly : Lay) (x : CM) : Nat :=
  let r := natAbsI (dig0 ly x.re)
  cond (Nat.blt x.L ly.HALF) (Nat.sub r (Nat.add (Nat.sub (l1N ly x.re) r) x.e)) 0

/-- kind 2, the zero is the real kite: W2 = -x2, W3 = -x3, v02 = v12 = ± 2 / sqrt (1 + x2^2), v03 = v13 = ± 2 / sqrt (1 + x3^2),
v23 = ± 2 / (x2 - x3) lies in the tube. `T.p` as in `colOk` -/
def kiteOk (ly : Lay) (T : WTile) (pn : List CM) : Bool :=
  let c := (mkAll ly T.cen).1
  let four := cst (imul 4 (Int.ofNat ly.ONE)) 0
  let two := cst (imul 2 (Int.ofNat ly.ONE)) 0
  let x23 := sub (pn.getD 0 zero) (pn.getD 1 zero)
  let v := fun (j : Nat) (y : CM × Bool) =>
    let q := mul ly (c.getD j zero) (c.getD j zero)
    let m := mul ly q.1 y.1
    nearOk ly (sub four m.1, and y.2 (and q.2 m.2)) (T.rad.getD j 0) (reLo ly (c.getD j zero))
  let same := fun (a b : Nat) => ile 1 (imul (dig0 ly (c.getD a zero).re) (dig0 ly (c.getD b zero).re))
  let y2 := mul ly (pn.getD 4 zero) (pn.getD 5 zero)
  let y3 := mul ly (pn.getD 6 zero) (pn.getD 7 zero)
  let m := mul ly (c.getD 6 zero) x23
  and (nearOk ly (add (pn.getD 0 zero) (c.getD 0 zero), true) (T.rad.getD 0 0) ly.ONE)
    (and (nearOk ly (add (pn.getD 1 zero) (c.getD 1 zero), true) (T.rad.getD 1 0) ly.ONE)
      (and (and (v 2 y2) (and (v 3 y2) (same 2 3))) (and (and (v 4 y3) (and (v 5 y3) (same 4 5)))
        (and (loOk ly x23 T.p) (or (nearOk ly (sub two m.1, m.2) (T.rad.getD 6 0) T.p) (nearOk ly (add two m.1, m.2) (T.rad.getD 6 0) T.p))))))

/-- the test of the kind: 0, 5 exclusion, 1 collinear, 2 real kite, 3 own mirror image -/
def kindOk (ly : Lay) (T : WTile) (pn : List CM) : Bool :=
  cond (Nat.beq T.kind 3) (and (mirOk ly T) (nzOk ly T pn))
    (cond (Nat.beq T.kind 1) (colOk ly T pn) (cond (Nat.beq T.kind 2) (kiteOk ly T pn)
      (and (or (Nat.beq T.kind 0) (Nat.beq T.kind 5)) (killOk ly T pn))))

/-- the whole test. `ns`: also `d0 d1 ≠ 0` (sheets with a mirror sheet) -/
def tileOk (ly : Lay) (ns : Bool) (T : WTile) : Bool :=
  let pn := pinsOf ly T.x2c T.hw2 T.x3c T.hw3
  and (and (ile 1 T.hw2) (ile 1 T.hw3)) (and (tubeOk ly T pn) (and (kindOk ly T pn) (cond ns (nzOk ly T pn) true)))

end F7W

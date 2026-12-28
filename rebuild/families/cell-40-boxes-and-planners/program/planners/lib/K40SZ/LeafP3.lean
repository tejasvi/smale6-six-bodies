import K40SZ.CenP1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40SZ.LeafP3` (stripLow1, 2026-12-24, written by k40fe/py/mk_leafp2.py, mk_leaf3.py): the two leaves of the fold for numbers of any size: the programs

`K40W.Flt.nzF` gives nothing for a number below `2 ^ -32` (its inverse is no register), and `K40W.Flt.fcG` gives nothing when a constant of the fold is above `2 ^ 32` (`D1 (6 (dq + dj) + 3 dp)`).
* `reF`: the same digits with another scale, **`nzS`**: not zero, for any size;
* **`fcS`**: the constants of the fold as `fcG`, with `D0d`, `D1s` divided by `2 ^ 20` and sums for all scales;
* `scF`: the constants of the second direction divided by `2 ^ 20` too (the fold number is linear in that direction); `da1S`: the first direction; `dbK2`, `dbT2`, **`dbS`**: the leaf at a double point (`K40SX.dbL`); `cnK2`, `cnT2`, **`cnS`**: the leaf at the centre (`K40SZ.cnL`).
-/

namespace K40SZ

open K40F K40COV PT PT.L35 K40W K40W.Flt K40G K40SX RGC.K40B.Curve

variable {A : Type}

/-- the same digits with the scale `q` -/
def reF (x : FR) (q : ℕ) : FR := ⟨x.a, x.b, x.m, q⟩
/-- not zero, for a number of any size -/
def nzS (x : FR) (K : Bool → Option A) : Option A := nzF (reF x (nat_lit 32)) K

/-- the sums of the logarithmic derivatives, as `K40W.Flt.fcA` -/
def fcSA (dp dq dj : FR) (K : FR → FR → FR → FR → FR → FR → FR → FR → Option A) : Option A :=
  subG dq dp fun k1 => subG dj dp fun k2 => addG dp dj fun a => addG dp dq fun b => addG dq dj fun e => smF 6 a fun a6 => smF 6 b fun b6 => smF 6 e fun e6 => smF 2 k1 fun t1 => smF 2 k2 fun t2 => smF 3 dp fun p3 => K k1 k2 a6 b6 e6 t1 t2 p3
/-- the products of direction 1, as `K40W.Flt.fcB` -/
def fcSB (P1 P2 P3 D0 D1 a6 b6 e6 t1 t2 p3 : FR) (K : FR → FR → FR → FR → FR → FR → FR → FR → Option A) : Option A :=
  addG a6 t2 fun s1 => mulF P1 s1 fun P1s => addG b6 t1 fun s2 => mulF P2 s2 fun P2s => addG e6 t2 fun s3 => mulF P3 s3 fun P3v => addG e6 t1 fun s4 => mulF P3 s4 fun P3u =>
    mulF P2 b6 fun P2d => mulF P1 a6 fun P1d => addG a6 p3 fun s5 => mulF (ngF D0) s5 fun D0d => addG e6 p3 fun s6 => mulF (ngF D1) s6 fun D1s => K P1s P2s P3v P3u P2d P1d D0d D1s
/-- the coefficients of `g` in direction 1, as `K40W.Flt.fcD` -/
def fcSD (yp yq yj ap aq aj t1 t2 : FR) (K : FR → FR → FR → Option A) : Option A :=
  subG yq yj fun bp => subG yj yp fun bq => subG yp yq fun bj => smF 6 bp fun bp => smF 6 bq fun bq => smF 6 bj fun bj =>
    addG t1 t2 fun t3 => mulF t3 ap fun ep => mulF t2 aq fun eq => mulF t1 aj fun ej => addG bp ep fun aps => addG bq eq fun aqs => addG bj ej fun ajs => K aps aqs ajs
/-- **all numbers of a chart**, `D0d` and `D1s` divided by `2 ^ 20` -/
def fcS (c : Fin 6) (R : MR2) (F : FB) (K : FC → Option A) : Option A :=
  fcSA (oP c zeF F.d2 F.d3) (oQ c zeF F.d2 F.d3) (oJ c zeF F.d2 F.d3) fun k1 k2 a6 b6 e6 t1 t2 p3 => fcSB (sP1 c R) (sP2 c R) (sP3 c R) (shF (sD0 c R) 20) (shF (sD1 c R) 20) a6 b6 e6 t1 t2 p3 fun P1s P2s P3v P3u P2d P1d D0d D1s =>
    fcSD (oP c zeF F.y1 F.x1) (oQ c zeF F.y1 F.x1) (oJ c zeF F.y1 F.x1) (sap c R) (saq c R) (saj c R) t1 t2 fun aps aqs ajs => smF 9 (oP c F.g1 F.g2 F.g3) fun lp => smF 9 (oQ c F.g1 F.g2 F.g3) fun lq => smF 9 (oJ c F.g1 F.g2 F.g3) fun lj =>
      mulF (sD1 c R) (snq c R) fun U1 => mulF (sD0 c R) (snp c R) fun W0 => smF 2 (sP1 c R) fun P1t => smF 2 (sP2 c R) fun P2t => smF 2 (sP3 c R) fun P3t => smF 3 (sD1 c R) fun D1t => smF 2 (sap c R) fun apt => smF 2 (saq c R) fun aqt => smF 2 (saj c R) fun ajt =>
        K ⟨P1s, P2s, P3v, P3u, P2d, P1d, D0d, D1s, aps, aqs, ajs, lp, lq, lj, k1, k2, U1, W0, P1t, P2t, P3t, D1t, apt, aqt, ajt⟩

/-- the constants of the second direction divided by `2 ^ 20` -/
def scF (F : FC) : FC := { F with U1 := shF F.U1 20, W0 := shF F.W0 20 }

/-- the first direction with the constants of `fcS` -/
def da1S (F : FC) (C : CM) (K : DA → Option A) : Option A :=
  mulF F.P1s C.v2 fun a => mulF F.P2s C.u2 fun b => subG a b fun B1 => mulF F.P3v C.v2 fun a => subG F.P2d a fun Bq1 => mulF F.P3u C.u2 fun a => subG a F.P1d fun Bj1 =>
  mulF F.aps C.w fun a => mulF F.aqs C.v2 fun b => addG a b fun a => mulF F.ajs C.u2 fun b => addG a b fun g1 => mulF F.D1s C.u3 fun a => subG F.D0d a fun D1 => K ⟨B1, Bq1, Bj1, g1, D1, F.k1, F.k2, some F.lp, some F.lq, some F.lj⟩

/-- the two numbers of a square for the missing letter `w` -/
def dbK2 (w : ℕ) (c : Fin 6) (R : MR2) (F : FC) (ka Lr U : FR) (K : FR → FR → Option A) : Option A :=
  comX c R ka Lr U fun C => sqX w c R C U fun S => da1S F C fun E1 => exX w C E1 S fun X1 => dirX C S E1 X1 fun Ry1 Rz1 Fy1 Fz1 => da2 (scF F) C fun E2 => exX w C E2 S fun X2 => dirX C S E2 X2 fun Ry2 Rz2 Fy2 Fz2 => twX Ry1 Rz1 Fy1 Fz1 Ry2 Rz2 Fy2 Fz2 K

/-- the test at a double point of the pair `w` -/
def dbT2 (w : ℕ) (c : Fin 6) (R : MR2) (F : FC) (ka Lr U : FR) : Option Bool := dbK2 w c R F ka Lr U fun p m => nzS p fun b => onlyIf b (nzS m fun b => onlyIf b (some true))

/-- **the leaf at a double point** -/
def dbS (ko lo : Option FR) (F : Option FC) (c : Fin 6) (R : MR2) (w : ℕ) (n : Nk) : Bool := match ko, lo, F with
  | some ka, some Lr, some F => isT (unkN n fun U => dbT2 w c R F ka Lr U)
  | _, _, _ => false

/-- the four numbers of a square at the centre -/
def cnK2 (c : Fin 6) (R : MR2) (F : FC) (ka Lr U : FR) (K : FR → FR → FR → FR → Option A) : Option A :=
  comX c R ka Lr U fun C => letC c R C fun S =>
  da1S F C fun E => lgC C S E fun ra rb rc => roC E.B1 C.B ra fun r1 => roC E.Bq1 C.Bq rb fun r2 => roC E.Bj1 C.Bj rc fun r3 => gaC C S E.g1 E.B1 E.D1 fun G => gmC S G E.ku rc fun g1 => gmC S G E.kv rb fun g2 =>
  da2 (scF F) C fun E => lgC C S E fun ra _ rc => roC E.B1 C.B ra fun s1 => roC E.Bj1 C.Bj rc fun s3 => gaC C S E.g1 E.B1 E.D1 fun G => gmC S G E.ku rc fun f1 =>
  daC (scF F) C S U fun D => roC D.Bq1 C.Bq D.rb fun s2 => gaC C S D.g1 D.B1 D.D1 fun G => gmC S G D.kv D.rb fun f2 =>
  fiC C S U r1 r2 r3 g1 g2 s1 s2 s3 f1 f2 fun P1 P2 P3 P4 => addG P1 P2 fun p => subG P1 P2 fun m => addG P3 P4 fun q => subG P3 P4 fun n =>
  addG p q fun x1 => subG p q fun x2 => addG m n fun x3 => subG m n fun x4 => K x1 x2 x3 x4

/-- the test at the centre -/
def cnT2 (c : Fin 6) (R : MR2) (F : FC) (ka Lr U : FR) : Option Bool := cnK2 c R F ka Lr U fun x1 x2 x3 x4 => nzS x1 fun b => onlyIf b (nzS x2 fun b => onlyIf b (nzS x3 fun b => onlyIf b (nzS x4 fun b => onlyIf b (some true))))

/-- **the leaf at the centre** -/
def cnS (ko lo : Option FR) (F : Option FC) (c : Fin 6) (R : MR2) (n : Nk) : Bool := match ko, lo, F with
  | some ka, some Lr, some F => isT (unkN n fun U => cnT2 c R F ka Lr U)
  | _, _, _ => false

end K40SZ

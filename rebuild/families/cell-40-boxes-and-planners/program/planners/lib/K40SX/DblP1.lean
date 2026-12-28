import K40SX.MissV1
import K40W.FilV4

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40SX.DblP1` (stripLow1, 2026-12-24): the fold number of a square next to a double point (two of `X1 ^ 2, X2 ^ 2, X3 ^ 2` meet): the program

With `a = u v h_p`, `b = v h_q`, `c = u h_j` the last equation is `R = B a + Bq b + Bj c = 0`, and the light mass is `g T / (B D)` with any of the three forms `T_p / B`, `T_q / Bq`, `T_j / Bj`:
`T_p = u ^ 2 c - v ^ 2 b`, `T_q = v ^ 2 a - c`, `T_j = b - u ^ 2 a` (they differ by multiples of `R`, because `B + u ^ 2 Bq + v ^ 2 Bj = 0`). The form of the letter `x` does not contain `h_x`.
The derivative of `R` contains `h_x` once, with the factor `1 / d_x`; `B_x d_x R'` is, with `R = 0`, a number without `h_x` and without `1 / d_x`. So the fold number times `B_x d_x` is regular on a square that holds the double point `d_x = 0`.
It depends only on the product of the signs of the two other letters: two numbers `X + Y`, `X - Y`. The denominator `D` (size up to `10 ^ 6` and more) is divided by `2 ^ 20`; the numbers are linear in it.
`comX`: the registers of the square; `da1`, `da2`: the two directions; `sqX`, `exX`: what belongs to the missing letter `w` (0, 1, 2 for `p`, `q`, `j`); `dirX`: the parts in one direction; **`dbT`**, **`dbL`**: the test.
-/

namespace K40SX

open K40F K40COV PT PT.L35 K40W K40W.Flt K40G RGC.K40B.Curve

variable {A : Type}

/-- the registers of a square: powers, differences, the polynomials, `w = u ^ 2 v ^ 2`, `D / 2 ^ 20` -/
structure CM where
  v : FR
  u2 : FR
  v2 : FR
  u3 : FR
  dp : FR
  dq : FR
  dj : FR
  B : FR
  Bq : FR
  Bj : FR
  w : FR
  g : FR
  D : FR

def polX (P1 P2 P3 ap aq aj D0 D1 : FR) (u2 v2 u3 : FR) (K : FR → FR → FR → FR → FR → FR → Option A) : Option A :=
  mulF P1 v2 fun a => mulF P2 u2 fun b => subG a b fun B => mulF P3 v2 fun a => subG P2 a fun Bq => mulF P3 u2 fun a => subG a P1 fun Bj =>
    mulF u2 v2 fun w => mulF ap w fun g1 => mulF aq v2 fun g2 => mulF aj u2 fun g3 => addG g1 g2 fun g4 => addG g4 g3 fun g => mulF D1 u3 fun d1 => subG D0 d1 fun D => K B Bq Bj w g (shF D 20)

def comX (c : Fin 6) (R : MR2) (ka Lr U : FR) (K : CM → Option A) : Option A :=
  nodM ka Lr U fun v u2 v2 dp dq dj => mulF u2 U fun u3 => polX (sP1 c R) (sP2 c R) (sP3 c R) (sap c R) (saq c R) (saj c R) (sD0 c R) (sD1 c R) u2 v2 u3 fun B Bq Bj w g D => K ⟨v, u2, v2, u3, dp, dq, dj, B, Bq, Bj, w, g, D⟩

/-- the numbers of a direction: derivatives of the polynomials (`D1 / 2 ^ 20`), logarithmic derivatives of `u`, `v`, `3 / 2 alpha la` for the three differences (`none` = 0) -/
structure DA where
  B1 : FR
  Bq1 : FR
  Bj1 : FR
  g1 : FR
  D1 : FR
  ku : FR
  kv : FR
  lp : Option FR
  lq : Option FR
  lj : Option FR

def da1 (F : FC) (C : CM) (K : DA → Option A) : Option A :=
  mulF F.P1s C.v2 fun a => mulF F.P2s C.u2 fun b => subG a b fun B1 => mulF F.P3v C.v2 fun a => subG F.P2d a fun Bq1 => mulF F.P3u C.u2 fun a => subG a F.P1d fun Bj1 =>
  mulF F.aps C.w fun a => mulF F.aqs C.v2 fun b => addG a b fun a => mulF F.ajs C.u2 fun b => addG a b fun g1 => mulF F.D1s C.u3 fun a => subG F.D0d a fun D1 => K ⟨B1, Bq1, Bj1, g1, shF D1 20, F.k1, F.k2, some F.lp, some F.lq, some F.lj⟩

def da2 (F : FC) (C : CM) (K : DA → Option A) : Option A :=
  mulF F.U1 C.u3 fun U => addG F.W0 U fun W => mulF F.P1t C.v2 fun a => mulF U a fun a => mulF F.P2t C.u2 fun b => mulF W b fun b => subG b a fun B1 => mulF F.P3t C.v2 fun a => mulF U a fun Bq1 => mulF F.P3t C.u2 fun a => mulF (ngF W) a fun Bj1 =>
  addG U W fun s => mulF F.apt C.w fun a => mulF a s fun a => mulF F.aqt C.v2 fun b => mulF b U fun b => addG a b fun a => mulF F.ajt C.u2 fun b => mulF b W fun b => addG a b fun g1 => mulF F.D1t C.u3 fun a => mulF W a fun D1 =>
    K ⟨B1, Bq1, Bj1, ngF g1, shF D1 20, ngF W, ngF U, none, none, none⟩

/-- the square for one missing letter `x`; `y`, `z` the two others: `Ty`, `Tz` the terms of the light mass form without `h_x`, `iy`, `iz` the inverses of their differences -/
structure XD where
  d : FR
  Bx : FR
  By : FR
  Bz : FR
  ty : FR
  tz : FR
  Ty : FR
  Tz : FR
  iy : FR
  iz : FR
  Bd : FR
  BD : FR
  gBD : FR

/-- a letter: `l s ^ 3` and `s ^ 2` from the difference -/
def leX (l d : FR) (K : FR → FR → Option A) : Option A := isqF d fun s => cuL l s fun h => mulF s s fun i => K h i

def finX (C : CM) (d Bx By Bz ty tz Ty Tz iy iz : FR) (K : XD → Option A) : Option A := mulF Bx d fun Bd => mulF Bx C.D fun BD => mulF C.g BD fun gBD => K ⟨d, Bx, By, Bz, ty, tz, Ty, Tz, iy, iz, Bd, BD, gBD⟩

def sqX (w : ℕ) (c : Fin 6) (R : MR2) (C : CM) (U : FR) (K : XD → Option A) : Option A :=
  bsel (Nat.beq w (nat_lit 0)) (leX (slq c R) C.dq fun hq iq => leX (slj c R) C.dj fun hj ij => mulF C.v hq fun tq => mulF U hj fun tj => mulF C.v2 tq fun Ty => mulF C.u2 tj fun Tz => finX C C.dp C.B C.Bq C.Bj tq tj (ngF Ty) Tz iq ij K)
    (nzF C.B fun nb => onlyIf nb (leX (slp c R) C.dp fun hp ip => mulF U C.v fun uv => mulF uv hp fun tp =>
      bsel (Nat.beq w (nat_lit 1)) (leX (slj c R) C.dj fun hj ij => mulF U hj fun tj => mulF C.v2 tp fun Ty => finX C C.dq C.Bq C.B C.Bj tp tj Ty (ngF tj) ip ij K)
        (leX (slq c R) C.dq fun hq iq => mulF C.v hq fun tq => mulF C.u2 tp fun Ty => finX C C.dj C.Bj C.B C.Bq tp tq (ngF Ty) tq ip iq K)))

/-- the direction for one missing letter: `Kx = d_x (log derivative of the term of x)`, the logarithmic derivatives of the two other terms and of `Ty`, `Tz` -/
structure XE where
  Bx1 : FR
  By1 : FR
  Bz1 : FR
  Kx : FR
  ly : FR
  lz : FR
  py : FR
  pz : FR

def suO (a : FR) (o : Option FR) (K : FR → Option A) : Option A := match o with
  | none => K a
  | some b => subG a b K
def muO (o : Option FR) (d : FR) (K : Option FR → Option A) : Option A := match o with
  | none => K none
  | some b => mulF b d fun z => K (some z)

def exX (w : ℕ) (C : CM) (E : DA) (S : XD) (K : XE → Option A) : Option A :=
  mulF E.ku C.u2 fun ku2 => mulF E.kv C.v2 fun kv2 => smF 3 ku2 fun a3j => smF 3 kv2 fun a3q => subG a3j a3q fun a3p => smF 2 E.ku fun du => smF 2 E.kv fun dv => addG E.ku E.kv fun kk =>
  bsel (Nat.beq w (nat_lit 0)) (muO E.lp S.d fun o => suO a3p o fun dl => mulF S.d kk fun e => addG e dl fun Kx => mulF a3q S.iy fun e => suO e E.lq fun lq => addG E.kv lq fun lb => mulF a3j S.iz fun e => suO (ngF e) E.lj fun lj => addG E.ku lj fun lc =>
      addG dv lb fun py => addG du lc fun pz => K ⟨E.B1, E.Bq1, E.Bj1, Kx, lb, lc, py, pz⟩)
    (mulF a3p S.iy fun e => suO e E.lp fun lp => addG kk lp fun la =>
      bsel (Nat.beq w (nat_lit 1)) (muO E.lq S.d fun o => suO a3q o fun dl => mulF S.d E.kv fun e => addG e dl fun Kx => mulF a3j S.iz fun e => suO (ngF e) E.lj fun lj => addG E.ku lj fun lc => addG dv la fun py => K ⟨E.Bq1, E.B1, E.Bj1, Kx, la, lc, py, lc⟩)
        (muO E.lj S.d fun o => suO (ngF a3j) o fun dl => mulF S.d E.ku fun e => addG e dl fun Kx => mulF a3q S.iz fun e => suO e E.lq fun lq => addG E.kv lq fun lb => addG du la fun py => K ⟨E.Bj1, E.B1, E.Bq1, Kx, la, lb, py, lb⟩))

/-- the parts of `B_x d_x R'` and of the light mass in one direction, by the two letters `y`, `z` -/
def dirX (C : CM) (S : XD) (E : DA) (X : XE) (K : FR → FR → FR → FR → Option A) : Option A :=
  mulF S.d X.Bx1 fun a => mulF S.Bx X.Kx fun b => addG a b fun M =>
  mulF S.By X.ly fun a => addG X.By1 a fun a => mulF S.Bd a fun a => mulF S.By M fun b => subG a b fun a => mulF S.ty a fun Ry =>
  mulF S.Bz X.lz fun a => addG X.Bz1 a fun a => mulF S.Bd a fun a => mulF S.Bz M fun b => subG a b fun a => mulF S.tz a fun Rz =>
  mulF X.Bx1 C.D fun a => mulF S.Bx E.D1 fun b => addG a b fun a => mulF C.g a fun a => mulF E.g1 S.BD fun b => subG b a fun F =>
  mulF S.gBD X.py fun a => addG F a fun a => mulF S.Ty a fun Fy => mulF S.gBD X.pz fun a => addG F a fun a => mulF S.Tz a fun Fz => K Ry Rz Fy Fz

/-- the two numbers `X + Y`, `X - Y` -/
def twX (Ry1 Rz1 Fy1 Fz1 Ry2 Rz2 Fy2 Fz2 : FR) (K : FR → FR → Option A) : Option A :=
  mulF Ry1 Fy2 fun a => mulF Rz1 Fz2 fun b => addG a b fun a => mulF Ry2 Fy1 fun b => mulF Rz2 Fz1 fun e => addG b e fun b => subG a b fun X =>
  mulF Ry1 Fz2 fun a => mulF Rz1 Fy2 fun b => addG a b fun a => mulF Ry2 Fz1 fun b => mulF Rz2 Fy1 fun e => addG b e fun b => subG a b fun Y => addG X Y fun p => subG X Y fun m => K p m

/-- the two numbers of a square for the missing letter `w` -/
def dbK (w : ℕ) (c : Fin 6) (R : MR2) (F : FC) (ka Lr U : FR) (K : FR → FR → Option A) : Option A :=
  comX c R ka Lr U fun C => sqX w c R C U fun S => da1 F C fun E1 => exX w C E1 S fun X1 => dirX C S E1 X1 fun Ry1 Rz1 Fy1 Fz1 => da2 F C fun E2 => exX w C E2 S fun X2 => dirX C S E2 X2 fun Ry2 Rz2 Fy2 Fz2 => twX Ry1 Rz1 Fy1 Fz1 Ry2 Rz2 Fy2 Fz2 K

/-- **the test at a double point** of the pair `w` -/
def dbT (w : ℕ) (c : Fin 6) (R : MR2) (F : FC) (ka Lr U : FR) : Option Bool := dbK w c R F ka Lr U fun p m => nzF p fun b => onlyIf b (nzF m fun b => onlyIf b (some true))

/-- **the leaf** -/
def dbL (ko lo : Option FR) (F : Option FC) (c : Fin 6) (R : MR2) (w : ℕ) (n : Nk) : Bool := match ko, lo, F with
  | some ka, some Lr, some F => isT (unkN n fun U => dbT w c R F ka Lr U)
  | _, _, _ => false

end K40SX

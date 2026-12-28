import K40SX.DblP1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40SZ.CenP1` (stripLow1, 2026-12-24): the fold number divided by the unknown `u` (centre `u = 0` of a chart: one letter is tiny): the program

The second direction of the fold (`K40W.CC.E2`) moves `u` along the cubic with `u' = - (W0 + U1 u ^ 3) u`, so every number of it has the factor `u` and the fold number `jG` is `u J`. A datum has `u <> 0`, so `J <> 0` ends the square, and `J` is regular at `u = 0`.
With `a = u a0`, `a0 = v h_p`, `b = v h_q`, `c = u c0`, `c0 = h_j`: `J = P1 + s P2 + t P3 + s t P4` with the products `s`, `t` of the signs of the letters: four numbers.
`letC`: letters and inverse differences; `lgC`: logarithmic derivatives of `a`, `b`, `c`; `roC`, `gaC`, `gmC`: relation and light mass in a direction; `daC`: the second direction divided by `u`; `fiC`: the four numbers; **`cnT`**, **`cnL`**: the test.
-/

namespace K40SZ

open K40F K40COV PT PT.L35 K40W K40W.Flt K40G K40SX RGC.K40B.Curve

variable {A : Type}

/-- letters `v h_p`, `v h_q`, `h_j`, the inverses of the three differences, `B D`, `g B D` -/
structure CN where
  a0 : FR
  b : FR
  c0 : FR
  ip : FR
  iq : FR
  ij : FR
  BD : FR
  gBD : FR

def letC (c : Fin 6) (R : MR2) (C : CM) (K : CN → Option A) : Option A :=
  leX (slp c R) C.dp fun hp ip => leX (slq c R) C.dq fun hq iq => leX (slj c R) C.dj fun hj ij => mulF C.v hp fun a0 => mulF C.v hq fun b => mulF C.B C.D fun BD => mulF C.g BD fun gBD => K ⟨a0, b, hj, ip, iq, ij, BD, gBD⟩

/-- the logarithmic derivatives of `a`, `b`, `c` in a direction -/
def lgC (C : CM) (S : CN) (E : DA) (K : FR → FR → FR → Option A) : Option A :=
  mulF E.ku C.u2 fun ku2 => mulF E.kv C.v2 fun kv2 => smF 3 ku2 fun a3j => smF 3 kv2 fun a3q => subG a3j a3q fun a3p =>
  mulF a3p S.ip fun e => suO e E.lp fun lp => mulF a3q S.iq fun e => suO e E.lq fun lq => mulF a3j S.ij fun e => suO (ngF e) E.lj fun lj =>
  addG E.ku E.kv fun kk => addG kk lp fun ra => addG E.kv lq fun rb => addG E.ku lj fun rc => K ra rb rc

/-- `X1 + X r` -/
def roC (X1 X r : FR) (K : FR → Option A) : Option A := mulF X r fun a => addG X1 a K
/-- `g1 B D - g (B1 D + B D1)` -/
def gaC (C : CM) (S : CN) (g1 B1 D1 : FR) (K : FR → Option A) : Option A := mulF B1 C.D fun a => mulF C.B D1 fun b => addG a b fun a => mulF C.g a fun a => mulF g1 S.BD fun b => subG b a K
/-- `G + g B D (2 k + r)` -/
def gmC (S : CN) (G k r : FR) (K : FR → Option A) : Option A := smF 2 k fun a => addG a r fun a => mulF S.gBD a fun a => addG G a K

/-- the second direction divided by `u`: `B1 / u`, `Bq1 / u`, `g1 / u`, `D1 / u`, `kv / u`, `(kv + lq) / u` -/
structure DU where
  B1 : FR
  Bq1 : FR
  g1 : FR
  D1 : FR
  kv : FR
  rb : FR

def daC (F : FC) (C : CM) (S : CN) (U : FR) (K : DU → Option A) : Option A :=
  mulF F.U1 C.u2 fun Ud => mulF Ud U fun Uu => addG F.W0 Uu fun W =>
  mulF F.P1t C.v2 fun a => mulF Ud a fun a => mulF F.P2t U fun b => mulF W b fun b => subG b a fun B1 =>
  mulF F.P3t C.v2 fun a => mulF Ud a fun Bq1 =>
  addG Uu W fun s => mulF U C.v2 fun wd => mulF F.apt wd fun a => mulF a s fun a => mulF F.aqt C.v2 fun b => mulF b Ud fun b => addG a b fun a => mulF F.ajt U fun b => mulF b W fun b => addG a b fun g1 =>
  mulF F.D1t C.u2 fun a => mulF W a fun D1 =>
  mulF Ud C.v2 fun a => mulF a S.iq fun a => smF 3 a fun a => addG Ud a fun rb => K ⟨B1, Bq1, ngF g1, shF D1 20, ngF Ud, ngF rb⟩

/-- `x y - z t` -/
def pr2 (x y z t : FR) (K : FR → Option A) : Option A := mulF x y fun a => mulF z t fun b => subG a b K

/-- the four parts `P1`, `P2`, `P3`, `P4` -/
def fiC (C : CM) (S : CN) (U r1 r2 r3 g1 g2 s1 s2 s3 f1 f2 : FR) (K : FR → FR → FR → FR → Option A) : Option A :=
  pr2 s2 g2 r2 f2 fun a => mulF C.v2 a fun a => mulF S.b S.b fun bb => mulF bb a fun a => pr2 r3 f1 s3 g1 fun b => mulF C.u3 b fun b => mulF S.c0 S.c0 fun cc => mulF cc b fun b => addG a b fun P1 =>
  mulF U r1 fun ur1 => pr2 s1 g2 ur1 f2 fun a => mulF C.v2 a fun a => mulF S.a0 S.b fun ab => mulF ab a fun P2 =>
  mulF U r3 fun ur3 => pr2 s3 g2 ur3 f2 fun a => mulF C.v2 a fun a => mulF U s2 fun us2 => pr2 r2 f1 us2 g1 fun b => mulF C.u2 b fun b => addG a b fun a => mulF S.b S.c0 fun bc => mulF bc a fun P3 =>
  pr2 r1 f1 s1 g1 fun a => mulF C.u3 a fun a => mulF S.a0 S.c0 fun ac => mulF ac a fun P4 => K P1 P2 P3 P4

/-- the four numbers of a square -/
def cnK (c : Fin 6) (R : MR2) (F : FC) (ka Lr U : FR) (K : FR → FR → FR → FR → Option A) : Option A :=
  comX c R ka Lr U fun C => letC c R C fun S =>
  da1 F C fun E => lgC C S E fun ra rb rc => roC E.B1 C.B ra fun r1 => roC E.Bq1 C.Bq rb fun r2 => roC E.Bj1 C.Bj rc fun r3 => gaC C S E.g1 E.B1 E.D1 fun G => gmC S G E.ku rc fun g1 => gmC S G E.kv rb fun g2 =>
  da2 F C fun E => lgC C S E fun ra _ rc => roC E.B1 C.B ra fun s1 => roC E.Bj1 C.Bj rc fun s3 => gaC C S E.g1 E.B1 E.D1 fun G => gmC S G E.ku rc fun f1 =>
  daC F C S U fun D => roC D.Bq1 C.Bq D.rb fun s2 => gaC C S D.g1 D.B1 D.D1 fun G => gmC S G D.kv D.rb fun f2 =>
  fiC C S U r1 r2 r3 g1 g2 s1 s2 s3 f1 f2 fun P1 P2 P3 P4 => addG P1 P2 fun p => subG P1 P2 fun m => addG P3 P4 fun q => subG P3 P4 fun n =>
  addG p q fun x1 => subG p q fun x2 => addG m n fun x3 => subG m n fun x4 => K x1 x2 x3 x4

/-- **the test at the centre** -/
def cnT (c : Fin 6) (R : MR2) (F : FC) (ka Lr U : FR) : Option Bool := cnK c R F ka Lr U fun x1 x2 x3 x4 => nzF x1 fun b => onlyIf b (nzF x2 fun b => onlyIf b (nzF x3 fun b => onlyIf b (nzF x4 fun b => onlyIf b (some true))))

/-- **the leaf** -/
def cnL (ko lo : Option FR) (F : Option FC) (c : Fin 6) (R : MR2) (n : Nk) : Bool := match ko, lo, F with
  | some ka, some Lr, some F => isT (unkN n fun U => cnT c R F ka Lr U)
  | _, _, _ => false

end K40SZ

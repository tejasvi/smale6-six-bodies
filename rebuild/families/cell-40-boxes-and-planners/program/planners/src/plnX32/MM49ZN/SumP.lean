import MM49ZN.ZonL2
import K40SX.MissV1
import K40W.CubCstV3
import K40W.FltV2
import K40S.Ev2C
import K40W.FilV6
import K40W.RootV1
import K40W.RootV2
import K40W.FilV8
import K40FE.ChartV1

set_option autoImplicit false
set_option maxRecDepth 100000

/-! # `MM49ZN.SumP`: the tests of the leaves `HGMS40.sumX`, `HGMS40.qmL` for the tree planner, text of `K40S.CutP11L`, only programs -/

namespace SCLU.SP

open K40W K40W.Flt PT PT.L35 K40S.Ev2C

/-- `K40W.Flt.nrmN`: the powers of `u`, `v` normalized -/
def nrmQ {A : Type} (N : NR) (K : NR → Option A) : Option A :=
  let n (x : FR) (K : FR → Option A) : Option A := finF x.a x.b x.m x.q K
  n N.u2 fun u2 => n N.v2 fun v2 => n N.u3 fun u3 => n N.v3 fun v3 => K ⟨N.u, N.v, u2, v2, u3, v3, N.hp, N.hq, N.hj⟩

/-- one class, `s2`, `s3` = signs of the letters of `q` and `j`: `BD` = `- D A_p A_q A_j`, `Tp, Tq, Tj` = the three parts of the sum, `cj, eq` = the letters with the factors of the energy, `q3 = (Q_H / (u^2 v^2))^3`; `true`: no datum -/
def sumC (H : HNum) (s2 s3 : Bool) (BD Tp Tq Tj cj eq wp q3 : FR) : Option Bool :=
  pmF s2 Tp Tq fun T1 => pmF s3 T1 Tj fun T => invF T fun i => mulF BD i fun x => bsel (imT x) (some true)
    (pmF (!s2) (bsel s3 cj (ngF cj)) eq fun k => mulF x k fun h => addF h wp fun h => mulF h h fun h2 => mulF h2 q3 fun W => some (orB (imT W) (orB (ngT W) (bgT H.K1 H.M1 H.P0 x W))))

/-- **the filter of the sum**: bits 0, 1, 2, 3 = the classes `(+,+)`, `(-,+)`, `(+,-)`, `(-,-)` of `(e2, e3)` -/
def sumF (c : Fin 6) (R : MR2) (H : HNum) (d : ℕ) (N : NR) : Option ℕ :=
  mulF (sD1 c R) N.u3 fun e => subF (sD0 c R) e fun D => mulF (sP2 c R) (oJ c oneF R.A2 R.A3) fun P => mulF (ngF D) P fun BD =>
    mulF N.u3 N.hj fun tj => mulF N.v3 N.hq fun tq => mulF N.v3 N.hp fun kp => mulF N.u3 kp fun tp =>
      mulF (sap c R) (oP c oneF R.A2 R.A3) fun a1 => mulF a1 tp fun Tp => mulF (saq c R) (oQ c oneF R.A2 R.A3) fun a2 => mulF a2 tq fun Tq => mulF (saj c R) (oJ c oneF R.A2 R.A3) fun a3 => mulF a3 tj fun Tj =>
        mulF N.u2 N.v2 fun w => qhF c R N w fun Q => cubQ Q w fun q3 => mulF (sCp c R) tj fun cj => mulF (sEp c R) tq fun eq =>
          frc (bsel (ddB d 0) 0 (bsel (orB2 (sumC H true true BD Tp Tq Tj cj eq (sWp c R) q3)) 1 0)) fun m0 => frc (bsel (ddB d 1) 0 (bsel (orB2 (sumC H false true BD Tp Tq Tj cj eq (sWp c R) q3)) 2 0)) fun m1 =>
            frc (bsel (ddB d 2) 0 (bsel (orB2 (sumC H true false BD Tp Tq Tj cj eq (sWp c R) q3)) 4 0)) fun m2 => frc (bsel (ddB d 3) 0 (bsel (orB2 (sumC H false false BD Tp Tq Tj cj eq (sWp c R) q3)) 8 0)) fun m3 =>
              some (Nat.lor (Nat.lor m0 m1) (Nat.lor m2 m3))

/-- the four comparisons; `a, U, q` in units of `2 ^ -40`, the numbers of the cell in units of `2 ^ -20` -/
def qsT (H : HNum) (a U q : ℕ) : Bool :=
  Nat.ble (Nat.succ (Nat.mul (Nat.mul H.M1 (Nat.mul a a)) q)) (Nat.shiftLeft (Nat.mul H.S0 (Nat.mul H.S0 H.S0)) 80) &&
  (Nat.ble (Nat.mul (Nat.add (Nat.mul H.K1 (Nat.mul a a)) (Nat.mul (Nat.mul 2 H.M1) (Nat.mul a U))) q) (Nat.shiftLeft (Nat.mul (Nat.mul 3 (Nat.mul H.S0 H.S0)) (Nat.mul H.K0 H.M0)) 60) &&
  (Nat.ble (Nat.mul (Nat.add (Nat.mul (Nat.mul 2 H.K1) (Nat.mul a U)) (Nat.mul H.M1 (Nat.mul U U))) q)
      (Nat.add (Nat.shiftLeft (Nat.mul (Nat.mul 3 (Nat.mul H.S0 H.S0)) H.P0) 80) (Nat.shiftLeft (Nat.mul (Nat.mul 3 H.S0) (Nat.mul (Nat.mul H.K0 H.M0) (Nat.mul H.K0 H.M0))) 40)) &&
  Nat.ble (Nat.mul (Nat.mul H.K1 (Nat.mul U U)) q)
      (Nat.add (Nat.shiftLeft (Nat.mul (Nat.mul H.K0 H.M0) (Nat.mul (Nat.mul H.K0 H.M0) (Nat.mul H.K0 H.M0))) 20) (Nat.shiftLeft (Nat.mul (Nat.mul 6 H.S0) (Nat.mul (Nat.mul H.K0 H.M0) H.P0)) 60))))

/-- **no light mass at all, by classes**: the multiplier without the light mass is `± (cj - eq)` for the classes 0, 3 and `± (cj + eq)` for 1, 2 -/
def qkF (c : Fin 6) (R : MR2) (H : HNum) (d : ℕ) (N : NR) : Option ℕ :=
  mulF N.u3 N.hj fun tj => mulF N.v3 N.hq fun tq => mulF (sCp c R) tj fun cj => mulF (sEp c R) tq fun eq => mulF N.u2 N.v2 fun w => qhF c R N w fun Q => cubQ Q w fun q3 => subF cj eq fun k => addF cj eq fun l =>
    frc (MM49ZN.upR (sWp c R)) fun U => frc (MM49ZN.upR q3) fun q => some (Nat.lor (bsel (ddB d 0 && ddB d 3) 0 (bsel (qsT H (MM49ZN.upR k) U q) 9 0)) (bsel (ddB d 1 && ddB d 2) 0 (bsel (qsT H (MM49ZN.upR l) U q) 6 0)))

/-- the three parts of the light mass; also `v ^ 3 h_p` -/
def smB {A : Type} (c : Fin 6) (R : MR2) (N : NR) (K : FR → FR → FR → FR → Option A) : Option A :=
  mulF (sD1 c R) N.u3 fun e => subF (sD0 c R) e fun D => mulF (sP2 c R) (oJ c oneF R.A2 R.A3) fun P => mulF (ngF D) P fun BD => invF BD fun I =>
    mulF N.u3 N.hj fun tj => mulF N.v3 N.hq fun tq => mulF N.v3 N.hp fun kp => mulF N.u3 kp fun tp =>
      mulF (sap c R) (oP c oneF R.A2 R.A3) fun a1 => mulF a1 tp fun Tp => mulF (saq c R) (oQ c oneF R.A2 R.A3) fun a2 => mulF a2 tq fun Tq => mulF (saj c R) (oJ c oneF R.A2 R.A3) fun a3 => mulF a3 tj fun Tj =>
        mulF I Tp fun fp => mulF I Tq fun fq => mulF I Tj fun fj => K fp fq fj kp

/-- one class: `f = f_p ± f_q ± f_j`, `V = (k + w f) ^ 2 q`; the light mass is not real, the energy is not real or not positive, or the Hoelder inequality fails -/
def smC (H : HNum) (s2 s3 : Bool) (fp fq fj k wz q : FR) : Option Bool :=
  pmF s2 fp fq fun a => pmF s3 a fj fun f => mulF wz f fun b => addF k b fun h => clsF H false f h q fun r => some r

/-- the filter with the energy from the row of `q` -/
def smQ (c : Fin 6) (R : MR2) (H : HNum) (d : ℕ) (N : NR) : Option ℕ :=
  smB c R N fun fp fq fj kp => mulF N.u2 N.v2 fun w => qhF c R N w fun Q => cubQ Q N.v2 fun q3 => mulF (sCq c R) kp fun cj => mulF (sEq c R) N.hj fun eq => subF cj eq fun k => addF cj eq fun l =>
    frc (bsel (ddB d 0) 0 (bsel (orB2 (smC H true true fp fq fj k (sWq c R) q3)) 1 0)) fun m0 => frc (bsel (ddB d 1) 0 (bsel (orB2 (smC H false true fp fq fj k (sWq c R) q3)) 2 0)) fun m1 =>
      frc (bsel (ddB d 2) 0 (bsel (orB2 (smC H true false fp fq fj l (sWq c R) q3)) 4 0)) fun m2 => frc (bsel (ddB d 3) 0 (bsel (orB2 (smC H false false fp fq fj l (sWq c R) q3)) 8 0)) fun m3 =>
        some (Nat.lor (Nat.lor m0 m1) (Nat.lor m2 m3))

/-- the filter with the energy from the row of `j` -/
def smJ (c : Fin 6) (R : MR2) (H : HNum) (d : ℕ) (N : NR) : Option ℕ :=
  smB c R N fun fp fq fj _ => mulF N.u2 N.v2 fun w => qhF c R N w fun Q => cubQ Q N.u2 fun q3 => mulF N.u3 N.hp fun tj => mulF (sEj c R) tj fun cj => mulF (sCj c R) N.hq fun eq => subF eq cj fun k => addF eq cj fun l =>
    frc (bsel (ddB d 0) 0 (bsel (orB2 (smC H true true fp fq fj k (sWj c R) q3)) 1 0)) fun m0 => frc (bsel (ddB d 1) 0 (bsel (orB2 (smC H false true fp fq fj (ngF l) (sWj c R) q3)) 2 0)) fun m1 =>
      frc (bsel (ddB d 2) 0 (bsel (orB2 (smC H true false fp fq fj k (sWj c R) q3)) 4 0)) fun m2 => frc (bsel (ddB d 3) 0 (bsel (orB2 (smC H false false fp fq fj (ngF l) (sWj c R) q3)) 8 0)) fun m3 =>
        some (Nat.lor (Nat.lor m0 m1) (Nat.lor m2 m3))

/-- `6 (la_p - δ_q - δ_j)` and so on -/
def cstS {A : Type} (dp dq dj lp lq lj : FR) (K : FR → FR → FR → Option A) : Option A :=
  addF dq dj fun a => subF lp a fun a => smF 6 a fun cp => addF dp dj fun a => subF lq a fun a => smF 6 a fun cq => addF dp dq fun a => subF lj a fun a => smF 6 a fun cj => K cp cq cj

/-- the three parts of the sum over the edges -/
def ssF {A : Type} (c : Fin 6) (R : MR2) (N : NR) (K : FR → FR → FR → Option A) : Option A :=
  mulF N.u3 N.hj fun tj => mulF N.v3 N.hq fun tq => mulF N.v3 N.hp fun kp => mulF N.u3 kp fun tp =>
    mulF (sap c R) (oP c oneF R.A2 R.A3) fun a1 => mulF a1 tp fun Tp => mulF (saq c R) (oQ c oneF R.A2 R.A3) fun a2 => mulF a2 tq fun Tq => mulF (saj c R) (oJ c oneF R.A2 R.A3) fun a3 => mulF a3 tj fun Tj => K Tp Tq Tj

/-- relation (parts `p, q, j`) and sum (parts `p, q, j`) along a direction -/
def dsF {A : Type} (P : PR) (d : DR) (Tp Tq Tj cp cq cj : FR) (K : FR → FR → FR → FR → FR → FR → Option A) : Option A :=
  addF d.ku d.kv fun s => addF s d.lp fun a => mulF P.B a fun b => addF d.B1 b fun b => mulF P.tp b fun rp =>
  addF d.kv d.lq fun a => mulF P.Bq a fun b => addF d.Bq1 b fun b => mulF P.tq b fun rq =>
  addF d.ku d.lj fun a => mulF P.Bj a fun b => addF d.Bj1 b fun b => mulF P.tj b fun rj =>
  smF 3 s fun k => addF k d.lp fun a => addF a cp fun a => mulF P.D a fun a => subF a d.D1 fun a => mulF Tp a fun np =>
  smF 3 d.kv fun k => addF k d.lq fun a => addF a cq fun a => mulF P.D a fun a => subF a d.D1 fun a => mulF Tq a fun nq =>
  smF 3 d.ku fun k => addF k d.lj fun a => addF a cj fun a => mulF P.D a fun a => subF a d.D1 fun a => mulF Tj a fun nj => K rp rq rj np nq nj

/-- one class of signs: the determinant is not 0 -/
def fsC (s2 s3 : Bool) (p1 q1 j1 n1 m1 l1 p2 q2 j2 n2 m2 l2 : FR) : Option Bool :=
  pmF s2 p1 q1 fun a => pmF s3 a j1 fun R1 => pmF s2 n2 m2 fun a => pmF s3 a l2 fun F2 => pmF s2 p2 q2 fun a => pmF s3 a j2 fun R2 => pmF s2 n1 m1 fun a => pmF s3 a l1 fun F1 =>
    mulF R1 F2 fun a => mulF R2 F1 fun b => subF a b fun J => nzF J fun r => some r

/-- **the regular fold test for the four classes** -/
def fdF (c : Fin 6) (R : MR2) (d : ℕ) (N : NR) : Option ℕ :=
  mulF R.n2 R.i2 fun x => mulF R.n3 R.i3 fun y => fbR x y R fun F0 => fcG c R F0 fun F =>
    cstS (oP c zeF F0.d2 F0.d3) (oQ c zeF F0.d2 F0.d3) (oJ c zeF F0.d2 F0.d3) (oP c F0.g1 F0.g2 F0.g3) (oQ c F0.g1 F0.g2 F0.g3) (oJ c F0.g1 F0.g2 F0.g3) fun cp cq cj => ssF c R N fun Tp Tq Tj => polF c R N fun P =>
      dir1F F N P fun d1 => dsF P d1 Tp Tq Tj cp cq cj fun p1 q1 j1 n1 m1 l1 => dir2F F N P fun d2 => dsF P d2 Tp Tq Tj zeF zeF zeF fun p2 q2 j2 n2 m2 l2 =>
        frc (bsel (ddB d 0) 0 (bsel (orB2 (fsC true true p1 q1 j1 n1 m1 l1 p2 q2 j2 n2 m2 l2)) 1 0)) fun m0 => frc (bsel (ddB d 1) 0 (bsel (orB2 (fsC false true p1 q1 j1 n1 m1 l1 p2 q2 j2 n2 m2 l2)) 2 0)) fun m1' =>
          frc (bsel (ddB d 2) 0 (bsel (orB2 (fsC true false p1 q1 j1 n1 m1 l1 p2 q2 j2 n2 m2 l2)) 4 0)) fun m2' => frc (bsel (ddB d 3) 0 (bsel (orB2 (fsC false false p1 q1 j1 n1 m1 l1 p2 q2 j2 n2 m2 l2)) 8 0)) fun m3 =>
            some (Nat.lor (Nat.lor m0 m1') (Nat.lor m2' m3))

/-- as `qkF`, from the row of `q` (letters `hp`, `hj`): the multiplier is `u ^ 3 (± cj ± eq + f z_q / A_q)`, the energy factor `(Q_H / v ^ 2) ^ 3` -/
def qkQ (c : Fin 6) (R : MR2) (H : HNum) (N : NR) : Option Bool :=
  mulF N.v3 N.hp fun tj => mulF (sCq c R) tj fun cj => mulF (sEq c R) N.hj fun eq => mulF N.u2 N.v2 fun w => qhF c R N w fun Q => cubQ Q N.v2 fun q3 => subF cj eq fun k => addF cj eq fun l =>
    frc (MM49ZN.upR (sWq c R)) fun U => frc (MM49ZN.upR q3) fun q => some (qsT H (MM49ZN.upR k) U q && qsT H (MM49ZN.upR l) U q)

/-- as `qkF`, from the row of `j` (letters `hp`, `hq`): the multiplier is `v ^ 3 (± eq ± cj + f z_j / A_j)`, the energy factor `(Q_H / u ^ 2) ^ 3` -/
def qkJ (c : Fin 6) (R : MR2) (H : HNum) (N : NR) : Option Bool :=
  mulF N.u3 N.hp fun tj => mulF (sEj c R) tj fun cj => mulF (sCj c R) N.hq fun eq => mulF N.u2 N.v2 fun w => qhF c R N w fun Q => cubQ Q N.u2 fun q3 => subF cj eq fun k => addF cj eq fun l =>
    frc (MM49ZN.upR (sWj c R)) fun U => frc (MM49ZN.upR q3) fun q => some (qsT H (MM49ZN.upR k) U q && qsT H (MM49ZN.upR l) U q)

/-- `qkF` for all four classes -/
def qkP (c : Fin 6) (R : MR2) (H : HNum) (N : NR) : Option Bool := match qkF c R H 0 N with | some m => some (Nat.beq (Nat.land m (nat_lit 15)) (nat_lit 15)) | none => none

/-- **one square with a missing letter**: `w` = 0, 1, 2: the letter of `p`, `q`, `j` is not made (its place holds one of the others) -/
def qmT (c : Fin 6) (R : MR2) (H : HNum) (w : ℕ) (ka Lr U : FR) : Option Bool := K40SX.nodM ka Lr U fun v u2 v2 dp dq dj => mulF u2 U fun u3 => mulF v2 v fun v3 =>
  bsel (Nat.beq w (nat_lit 0)) (isqF dq fun s2 => isqF dj fun s3 => K40SX.cuL (slq c R) s2 fun hq => K40SX.cuL (slj c R) s3 fun hj => nrmQ ⟨U, v, u2, v2, u3, v3, hq, hq, hj⟩ fun N => qkP c R H N)
    (bsel (Nat.beq w (nat_lit 1)) (isqF dp fun s1 => isqF dj fun s3 => K40SX.cuL (slp c R) s1 fun hp => K40SX.cuL (slj c R) s3 fun hj => nrmQ ⟨U, v, u2, v2, u3, v3, hp, hp, hj⟩ fun N => qkQ c R H N)
      (isqF dp fun s1 => isqF dq fun s2 => K40SX.cuL (slp c R) s1 fun hp => K40SX.cuL (slq c R) s2 fun hq => nrmQ ⟨U, v, u2, v2, u3, v3, hp, hq, hp⟩ fun N => qkJ c R H N))

/-- **the leaf: no light mass at all, one letter missing** -/
def qmL (ko lo : Option FR) (c : Fin 6) (R : MR2) (H : HNum) (w : ℕ) (n : Nk) : Bool := match ko, lo with
  | some ka, some Lr => K40G.isT (K40SX.unkN n fun U => qmT c R H w ka Lr U)
  | _, _ => false

/-- the ten tests of `HGMS40.sumX` (bit `2 ^ i` = test `i`): set and cost; `m5` = the answers of the first five tests on the same registers -/
def filX (c : Fin 6) (R : MR2) (H : HNum) (d0 : ℕ) (N : NR) (m5 : Array ℕ) : ℕ × ℕ :=
  let run (i : ℕ) (d : ℕ) : ℕ := match i with
    | 5 => orZ (sumF c R H d N) | 6 => orZ (qkF c R H d N) | 7 => orZ (smQ c R H d N) | 8 => orZ (smJ c R H d N) | _ => orZ (fdF c R d N)
  let u0 := (List.range 5).foldl (fun u i => u ||| m5.getD i 0) d0
  let u := [6, 5, 7, 8, 9].foldl (fun u i => if u == 15 then u else u ||| run i u) u0
  if u != 15 then (0, 0) else
  let costs : Array ℕ := #[100, 170, 165, 165, 165, 250, 120, 270, 270, 600]
  let ms := (Array.range 10).map fun i => if i < 5 then m5.getD i 0 else run i d0
  let best := (List.range 1024).foldl (fun (b : ℕ × ℕ) z =>
    let (u, k) := (List.range 10).foldl (fun (w : ℕ × ℕ) i => if (z >>> i) &&& 1 == 1 then (w.1 ||| ms[i]!, w.2 + costs[i]!) else w) (d0, 0)
    if u == 15 && k < b.2 then (z, k) else b) (0, 1000000)
  if best.2 == 1000000 then (0, 0) else best

/-- price of such a set in plain leaves -/
def prX (z : ℕ) : ℕ := (List.range 10).foldl (fun s i => if (z >>> i) &&& 1 == 1 then s + (#[10, 10, 15, 15, 15, 25, 12, 27, 27, 60] : Array ℕ)[i]! else s) 12

/-! ## the size inequality without the light mass -/

def nT (x : FR) : ℕ := tm (rs (wd x.a x.b) x.m)

def frN (H : HNum) (a i b j c l : ℕ) : Bool :=
  Bool.and (Nat.blt (Nat.shiftLeft (Nat.mul (Nat.mul c H.M1) (Nat.mul a a)) 40) (Nat.shiftLeft (Nat.mul H.S0 (Nat.mul H.S0 H.S0)) (Nat.add l (Nat.add i i))))
    (Bool.and (Nat.ble (Nat.shiftLeft (Nat.mul c (Nat.add (Nat.shiftLeft (Nat.mul 2 (Nat.mul H.M1 (Nat.mul a b))) i) (Nat.shiftLeft (Nat.mul H.K1 (Nat.mul a a)) j))) 60)
        (Nat.shiftLeft (Nat.mul 3 (Nat.mul (Nat.mul H.S0 H.S0) (Nat.mul H.K0 H.M0))) (Nat.add l (Nat.add (Nat.add i i) j))))
      (Bool.and (Nat.ble (Nat.shiftLeft (Nat.mul c (Nat.add (Nat.shiftLeft (Nat.mul H.M1 (Nat.mul b b)) i) (Nat.shiftLeft (Nat.mul 2 (Nat.mul H.K1 (Nat.mul a b))) j))) 80)
          (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.mul 3 (Nat.mul (Nat.mul H.S0 H.S0) H.P0)) 40) (Nat.mul 3 (Nat.mul H.S0 (Nat.mul (Nat.mul H.K0 H.K0) (Nat.mul H.M0 H.M0))))) (Nat.add l (Nat.add i (Nat.add j j)))))
        (Nat.ble (Nat.shiftLeft (Nat.mul (Nat.mul c H.K1) (Nat.mul b b)) 100)
          (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.mul 6 (Nat.mul (Nat.mul H.S0 H.K0) (Nat.mul H.M0 H.P0))) 40) (Nat.mul (Nat.mul H.K0 H.M0) (Nat.mul (Nat.mul H.K0 H.M0) (Nat.mul H.K0 H.M0)))) (Nat.add l (Nat.add j j))))))

def frT (H : HNum) (k w q : FR) : Bool := frc (nT k) fun a => frc (nT w) fun b => frc (nT q) fun c => frN H a k.q b w.q c q.q

def frP (c : Fin 6) (R : MR2) (H : HNum) (N : NR) : Option ℕ :=
  mulF N.u3 N.hj fun tj => mulF N.v3 N.hq fun tq => mulF N.u2 N.v2 fun w => qhF c R N w fun Q => cubQ Q w fun q3 => mulF (sCp c R) tj fun cj => mulF (sEp c R) tq fun eq => subF cj eq fun k => addF cj eq fun l =>
    frc (bsel (frT H k (sWp c R) q3) 9 0) fun m0 => frc (bsel (frT H l (sWp c R) q3) 6 0) fun m1 => some (Nat.lor m0 m1)

def frQ (c : Fin 6) (R : MR2) (H : HNum) (N : NR) : Option ℕ :=
  mulF N.v3 N.hp fun kp => mulF N.u2 N.v2 fun w => qhF c R N w fun Q => cubQ Q N.v2 fun q3 => mulF (sCq c R) kp fun cj => mulF (sEq c R) N.hj fun eq => subF cj eq fun k => addF cj eq fun l =>
    frc (bsel (frT H k (sWq c R) q3) 3 0) fun m0 => frc (bsel (frT H l (sWq c R) q3) 12 0) fun m1 => some (Nat.lor m0 m1)

def frJ (c : Fin 6) (R : MR2) (H : HNum) (N : NR) : Option ℕ :=
  mulF N.u3 N.hp fun tj => mulF N.u2 N.v2 fun w => qhF c R N w fun Q => cubQ Q N.u2 fun q3 => mulF (sEj c R) tj fun cj => mulF (sCj c R) N.hq fun eq => subF eq cj fun k => addF eq cj fun l =>
    frc (bsel (frT H k (sWj c R) q3) 5 0) fun m0 => frc (bsel (frT H l (sWj c R) q3) 10 0) fun m1 => some (Nat.lor m0 m1)

/-- the thirteen tests of `SCLU.SY.sumY` (kit U12): bits 0 to 8 = the nine tests, 9, 10, 11 = `frP`, `frQ`, `frJ`, 12 = `fdF`; set and cost; `m5` = the answers of the first five tests on the same registers -/
def filY (c : Fin 6) (R : MR2) (H : HNum) (d0 : ℕ) (N : NR) (m5 : Array ℕ) : ℕ × ℕ :=
  let run (i : ℕ) (d : ℕ) : ℕ := match i with
    | 9 => orZ (frP c R H N) | 10 => orZ (frQ c R H N) | 11 => orZ (frJ c R H N)
    | 5 => orZ (sumF c R H d N) | 6 => orZ (qkF c R H d N) | 7 => orZ (smQ c R H d N) | 8 => orZ (smJ c R H d N) | _ => orZ (fdF c R d N)
  let f3 := #[run 9 d0, run 10 d0, run 11 d0]
  let u0 := (List.range 5).foldl (fun u i => u ||| m5.getD i 0) (d0 ||| f3[0]! ||| f3[1]! ||| f3[2]!)
  let u := [6, 5, 7, 8, 12].foldl (fun u i => if u &&& 15 == 15 then u else u ||| run i u) u0
  if u &&& 15 != 15 then (0, 0) else
  let costs : Array ℕ := #[100, 170, 165, 165, 165, 250, 120, 270, 270, 130, 130, 130, 600]
  let full := u0 &&& 15 == 15
  -- the tests that say anything; the dear ones only when they were needed
  let L : List (ℕ × ℕ) := ((List.range 13).filterMap fun i =>
    let m := if i < 5 then m5.getD i 0 else if i ≥ 9 && i ≤ 11 then f3[i - 9]! else if full then 0 else run i d0
    if (m ||| d0) &&& 15 == d0 &&& 15 then none else some (i, m))
  let A := L.toArray
  let best := (List.range (2 ^ A.size)).foldl (fun (b : ℕ × ℕ) z =>
    let (u, k, w) := (List.range A.size).foldl (fun (w : ℕ × ℕ × ℕ) i => if (z >>> i) &&& 1 == 1 then (w.1 ||| A[i]!.2, w.2.1 + costs[A[i]!.1]!, w.2.2 ||| (1 <<< A[i]!.1)) else w) (d0, 0, 0)
    if u &&& 15 == 15 && k < b.2 then (w, k) else b) (0, 1000000)
  if best.2 == 1000000 then (0, 0) else best

/-- price of such a set in plain leaves -/
def prY (z : ℕ) : ℕ := (List.range 13).foldl (fun s i => if (z >>> i) &&& 1 == 1 then s + (#[10, 10, 15, 15, 15, 25, 12, 27, 27, 13, 13, 13, 60] : Array ℕ)[i]! else s) 12

/-! ## a close pair next to equal masses: dead by size -/

/-- `k |a| <= |b|` -/
def cmS (k : ℕ) (a b : FR) : Bool := Nat.ble (Nat.shiftLeft (Nat.mul k (tm a.m)) b.q) (Nat.shiftLeft (K40W.Miss.lo b.a b.b b.m) a.q)
/-- bodies 1 and `b`, third body `c`: `4 |1 - A_b| <= 1`, `4 |X_b^2 - X_1^2| <= |X_b^2|`, `2 |X_b^2 - X_1^2| |X_c^2| <= |X_c^2 - X_1^2| |X_b^2|`; `a, b, d` = the squares of `X_1, X_b, X_c` -/
def nrB (Ab a b d : FR) : Option Bool :=
  subF oneF Ab fun e => subF b a fun f => subF d a fun g => mulF f d fun l => mulF g b fun r => some (cmS 4 e oneF && (cmS 4 f b && cmS 2 l r))
/-- the test for the pairs (1,2) and (1,3) on the squares of the letters, all four classes; no register of a force is needed -/
def nrC (c : Fin 6) (R : MR2) (u2 v2 : FR) : Option Bool :=
  let X : FR × FR × FR := match c with | 0 => (oneF, v2, u2) | 1 => (oneF, u2, v2) | 2 => (u2, oneF, v2) | 3 => (v2, oneF, u2) | 4 => (v2, u2, oneF) | 5 => (u2, v2, oneF)
  let r2 := match nrB R.A2 X.1 X.2.1 X.2.2 with | some b => b | none => false
  if r2 then some true else nrB R.A3 X.1 X.2.2 X.2.1

/-- **the leaf of the close pair** (kit U13), before all registers of the forces -/
def npL (ko lo : Option FR) (c : Fin 6) (R : MR2) (n : Nk) : Bool := match ko, lo with
  | some ka, some Lr => K40G.isT (K40SX.unkN n fun U => K40SX.nodM ka Lr U fun _ u2 v2 _ _ _ => nrC c R u2 v2)
  | _, _ => false

/-- `p |a| <= q |b|` -/
def cmR (p q : ℕ) (a b : FR) : Bool := Nat.ble (Nat.shiftLeft (Nat.mul p (tm a.m)) b.q) (Nat.shiftLeft (Nat.mul q (K40W.Miss.lo b.a b.b b.m)) a.q)
/-- `p |a| <= q` -/
def ubR (p q : ℕ) (a : FR) : Bool := Nat.ble (Nat.mul p (tm a.m)) (Nat.shiftLeft q a.q)
/-- `X1 = +- X2` next to `x A2 = -1` (TRIAL, not proved): `k |X1^2 - X2^2| <= |X3^2|`, `.09 <= |X1^2 / X3^2| <= .81` -/
def pmC (k : ℕ) (c : Fin 6) (u2 v2 : FR) : Option Bool :=
  let X : FR × FR × FR := match c with | 0 => (oneF, v2, u2) | 1 => (oneF, u2, v2) | 2 => (u2, oneF, v2) | 3 => (v2, oneF, u2) | 4 => (v2, u2, oneF) | 5 => (u2, v2, oneF)
  subF X.1 X.2.1 fun f => some (cmR k 1 f X.2.2 && (cmR 9 100 X.2.2 X.1 && cmR 100 81 X.1 X.2.2))
/-- the place `MM49TF.PairX` (a theorem: `dead_pairX`; kernel leaf `SCLU.PX.pxL`), first form: `3 |X2^2 - X1^2| |X3^2| <= 2 |X3^2 - X1^2| |X2^2|`, `8 |X1^2| <= 5 |X3^2|` -/
def pnC (A3 : FR) (c : Fin 6) (u2 v2 dp dq dj : FR) : Bool :=
  let X : FR × FR × FR := match c with | 0 => (oneF, v2, u2) | 1 => (oneF, u2, v2) | 2 => (u2, oneF, v2) | 3 => (v2, oneF, u2) | 4 => (v2, u2, oneF) | 5 => (u2, v2, oneF)
  -- the differences of the registers: 1 - v^2, u^2 - 1, v^2 - u^2 = dq, dj, dp
  let D : FR × FR := match c with | 0 => (dq, dj) | 1 => (dj, dq) | 2 => (dj, dp) | 3 => (dq, dp) | 4 => (dp, dq) | 5 => (dp, dj)
  let lo (a : FR) : ℕ := K40W.Miss.lo a.a a.b a.m
  ((ubR 16 1 A3 && cmR 8 5 X.1 X.2.2) || (ubR 32 1 A3 && cmR 8 9 X.1 X.2.2) || (ubR 64 1 A3 && cmR 2 3 X.1 X.2.2)) && Nat.ble (Nat.shiftLeft (3 * (tm D.1.m * tm X.2.2.m)) (D.2.q + X.2.1.q)) (Nat.shiftLeft (2 * (lo D.2 * lo X.2.1)) (D.1.q + X.2.2.q))
def pmL (k : ℕ) (ko lo : Option FR) (c : Fin 6) (R : MR2) (n : Nk) : Bool := if k == 0 then false else
  if k == 1 && !ubR 16 1 R.A3 then false else if k != 1 && !cmR 1000 1 R.n3 oneF then false else match ko, lo with
  | some ka, some Lr => K40G.isT (K40SX.unkN n fun U => K40SX.nodM ka Lr U fun _ u2 v2 dp dq dj => if k == 1 then (if pnC R.A3 c u2 v2 dp dq dj then mulF R.n2 R.i2 fun x => mulF R.n3 R.i3 fun y => some (cmR 5 8 oneF x && (ubR 64 65 x && ubR 32 5 y)) else some false) else pmC k c u2 v2)
  | _, _ => false

/-- `p |a| |d| |b| <= q |e|` -/
def tr3 (p q : ℕ) (a d b e : FR) : Bool :=
  Nat.ble (Nat.shiftLeft (p * (tm a.m * (tm d.m * tm b.m))) e.q) (Nat.shiftLeft (q * K40W.Miss.lo e.a e.b e.m) (a.q + d.q + b.q))
/-- `p |d| |c| <= q |e| |b|` -/
def pr2 (p q : ℕ) (d c e b : FR) : Bool :=
  Nat.ble (Nat.shiftLeft (p * (tm d.m * tm c.m)) (e.q + b.q)) (Nat.shiftLeft (q * (K40W.Miss.lo e.a e.b e.m * K40W.Miss.lo b.a b.b b.m)) (d.q + c.q))
/-- the place next to the triple place (TRIAL until the theorem stands): with `F9 = X1^3 (9 X1^2 - 8 X3^2) + w2 X2^3 (9 X2^2 - 8 X3^2)`, `P = |X1^2 - X3^2| |X2^2|`, `Q = |X2^2 - X1^2| |X3^2|`, `N = |A2 X2^2 (X1^2 - X3^2) - X1^2 (X2^2 - X3^2)|`:
`3 |X1^2 - X3^2| <= |X1^2|`, `3 |X2^2 - X3^2| <= |X2^2|`, `|w3| |X3|^5 <= 2 |F9|`, and `3 P <= 2 Q`, `45 |A3| P <= N` or `2 P <= 3 Q`, `400 |A3| P <= N` -/
def f9C (md : ℕ) (R : MR2) (c : Fin 6) (U V u2 v2 dp dq dj : FR) : Option Bool :=
  let L : FR × FR × FR := match c with | 0 => (oneF, V, U) | 1 => (oneF, U, V) | 2 => (U, oneF, V) | 3 => (V, oneF, U) | 4 => (V, U, oneF) | 5 => (U, V, oneF)
  let X : FR × FR × FR := match c with | 0 => (oneF, v2, u2) | 1 => (oneF, u2, v2) | 2 => (u2, oneF, v2) | 3 => (v2, oneF, u2) | 4 => (v2, u2, oneF) | 5 => (u2, v2, oneF)
  -- X1^2 - X3^2, X2^2 - X3^2, X1^2 - X2^2 from dp = v^2 - u^2, dq = 1 - v^2, dj = u^2 - 1
  let D : FR × FR × FR := match c with | 0 => (ngF dj, dp, dq) | 1 => (dq, ngF dp, ngF dj) | 2 => (ngF dp, dq, dj) | 3 => (dp, ngF dj, ngF dq) | 4 => (ngF dq, dj, dp) | 5 => (dj, ngF dq, ngF dp)
  -- md = 3, 4 (trials): further out, 5 |X1^2 - X3^2| <= 3 |X1^2|; md = 4 without the condition on the masses
  if !(if md == 3 || md == 4 then cmR 5 3 D.1 X.1 && cmR 5 3 D.2.1 X.2.1 else cmR 3 1 D.1 X.1 && cmR 3 1 D.2.1 X.2.1) then some false else
  let okD (K : Option Bool) : Option Bool :=
    -- md = 2 (trial): in place of the comparisons of P, Q, N only 50 |A3| <= |1 - A2^2|: on a datum the relation gives them
    if md == 4 then K else if md == 2 || md == 3 then mulF R.A2 R.A2 fun q => subF oneF q fun q => if cmR 64 1 R.A3 q then K else some false else
    let s1 := pr2 3 2 D.1 X.2.1 D.2.2 X.2.2
    let s2 := pr2 2 3 D.1 X.2.1 D.2.2 X.2.2
    if !(s1 || s2) then some false else
    mulF R.A2 X.2.1 fun g => mulF g D.1 fun g => mulF X.1 D.2.1 fun h => subF g h fun N =>
    if (s1 && tr3 48 1 R.A3 D.1 X.2.1 N) || (pr2 5 6 D.1 X.2.1 D.2.2 X.2.2 && tr3 165 1 R.A3 D.1 X.2.1 N) || (s2 && tr3 450 1 R.A3 D.1 X.2.1 N) then K else some false
  okD <|
  let e8 (d : FR) (K : FR → Option Bool) : Option Bool := addF d d fun a => addF a a fun a => addF a a K
  e8 D.1 fun a => addF X.1 a fun a => mulF L.1 X.1 fun k => mulF k a fun f1 => e8 D.2.1 fun b => addF X.2.1 b fun b => mulF L.2.1 X.2.1 fun k => mulF k b fun f2 => mulF R.w2 f2 fun f2 => addF f1 f2 fun F =>
    mulF X.2.2 X.2.2 fun z => mulF L.2.2 z fun z => mulF R.w3 z fun z => some (cmR 1 2 z F)
/-- the trial leaf -/
def f9L (md : ℕ) (ko lo : Option FR) (c : Fin 6) (R : MR2) (n : Nk) : Bool := if !(ubR 200 1 R.A3 && cmR 9 10 oneF R.w3) then false else match ko, lo with
  | some ka, some Lr => K40G.isT (K40SX.unkN n fun U => K40SX.nodM ka Lr U fun V u2 v2 dp dq dj => mulF R.n2 R.i2 fun x => mulF R.n3 R.i3 fun y => if (if md == 5 then cmR 1 20 oneF x else cmR 5 8 oneF x) && (ubR 64 65 x && ubR 12 1 y) then f9C md R c U V u2 v2 dp dq dj else some false)
  | _, _ => false

/-! ## the leaf `SCLU.TX.txL` of kit U15 (text of `SCLU.TripL1`; the selectors are those of `K40FE`) -/

def onlyIf' {A : Type} (b : Bool) (k : Option A) : Option A := if b then k else none
def x1S (c : Fin 6) (a u v : FR) : FR := match c with | 0 => a | 1 => a | 2 => u | 3 => v | 4 => v | 5 => u
def x2S (c : Fin 6) (a u v : FR) : FR := match c with | 0 => v | 1 => u | 2 => a | 3 => a | 4 => u | 5 => v
def x3S (c : Fin 6) (a u v : FR) : FR := match c with | 0 => u | 1 => v | 2 => v | 3 => u | 4 => a | 5 => a
/-- eight times a register -/
def e8F {A : Type} (d : FR) (K : FR → Option A) : Option A := addF d d fun a => addF a a fun a => addF a a K
/-- the conditions of `TripY` -/
def txT (c : Fin 6) (R : MR2) (U V u2 v2 : FR) : Option Bool :=
  subF (x1S c oneF u2 v2) (x3S c oneF u2 v2) fun d1 => subF (x2S c oneF u2 v2) (x3S c oneF u2 v2) fun d2 =>
    onlyIf' (Bool.and (cmR (3) (1) d1 (x1S c oneF u2 v2)) (cmR (3) (1) d2 (x2S c oneF u2 v2)))
    (mulF R.A2 R.A2 fun q => subF oneF q fun q => onlyIf' (Bool.and (ubR (200) (1) R.A3) (Bool.and (cmR (9) (10) oneF R.w3) (cmR (64) (1) R.A3 q)))
    (mulF R.n2 R.i2 fun x => mulF R.n3 R.i3 fun y => onlyIf' (Bool.and (cmR (5) (8) oneF x) (Bool.and (ubR (64) (65) x) (ubR (12) (1) y)))
    (e8F d1 fun a => addF (x1S c oneF u2 v2) a fun a => mulF (x1S c oneF U V) (x1S c oneF u2 v2) fun k => mulF k a fun f1 =>
      e8F d2 fun b => addF (x2S c oneF u2 v2) b fun b => mulF (x2S c oneF U V) (x2S c oneF u2 v2) fun k => mulF k b fun f2 => mulF R.w2 f2 fun f2 => addF f1 f2 fun F =>
        mulF (x3S c oneF u2 v2) (x3S c oneF u2 v2) fun z => mulF (x3S c oneF U V) z fun z => mulF R.w3 z fun z => some (cmR (1) (2) z F))))

/-- **the leaf** -/
def txL (ko lo : Option FR) (c : Fin 6) (R : MR2) (n : Nk) : Bool := match ko, lo with
  | some ka, some Lr => K40G.isT (K40SX.unkN n fun U => K40SX.nodM ka Lr U fun V u2 v2 _ _ _ => txT c R U V u2 v2)
  | _, _ => false

/-! ## the leaf `SCLU.TY.tyL` of kit U16 (text of `SCLU.TripL2`) -/

/-- `p |a| |d| |b| <= q |e|` -/
def tr4 (p q : ℕ) (a d b e : FR) : Bool :=
  Nat.ble (Nat.shiftLeft (Nat.mul p (Nat.mul (tm a.m) (Nat.mul (tm d.m) (tm b.m)))) e.q) (Nat.shiftLeft (Nat.mul q (K40W.Miss.lo e.a e.b e.m)) (Nat.add a.q (Nat.add d.q b.q)))
/-- the range of the masses -/
def tyR (R : MR2) (x y : FR) : Bool := Bool.and (cmR (9) (10) oneF R.w3) (Bool.and (cmR (3) (16) oneF x) (Bool.and (ubR (64) (65) x) (Bool.and (ubR (12) (1) y) (ubR (200) (1) R.A3))))
/-- the three lines of (d); `d1 = X1^2 - X3^2`, `d3 = X2^2 - X1^2`, `N = A2 X2^2 d1 - X1^2 d2` -/
def tyD (A3 d1 x2 d3 x3 N : FR) : Bool :=
  Bool.or (Bool.and (pr2 (5) (6) d1 x2 d3 x3) (tr4 (165) (1) A3 d1 x2 N)) (Bool.or (Bool.and (pr2 (3) (2) d1 x2 d3 x3) (tr4 (48) (1) A3 d1 x2 N)) (Bool.and (pr2 (2) (3) d1 x2 d3 x3) (tr4 (450) (1) A3 d1 x2 N)))
/-- the conditions of `TripT` -/
def tyT (c : Fin 6) (R : MR2) (U V u2 v2 : FR) : Option Bool :=
  subF (x1S c oneF u2 v2) (x3S c oneF u2 v2) fun d1 => subF (x2S c oneF u2 v2) (x3S c oneF u2 v2) fun d2 =>
    onlyIf' (Bool.and (cmR (3) (1) d1 (x1S c oneF u2 v2)) (cmR (3) (1) d2 (x2S c oneF u2 v2)))
    (mulF R.n2 R.i2 fun x => mulF R.n3 R.i3 fun y => onlyIf' (tyR R x y)
    (subF (x2S c oneF u2 v2) (x1S c oneF u2 v2) fun d3 => mulF R.A2 (x2S c oneF u2 v2) fun g => mulF g d1 fun g => mulF (x1S c oneF u2 v2) d2 fun k => subF g k fun N => onlyIf' (tyD R.A3 d1 (x2S c oneF u2 v2) d3 (x3S c oneF u2 v2) N)
    (e8F d1 fun a => addF (x1S c oneF u2 v2) a fun a => mulF (x1S c oneF U V) (x1S c oneF u2 v2) fun k => mulF k a fun f1 =>
      e8F d2 fun b => addF (x2S c oneF u2 v2) b fun b => mulF (x2S c oneF U V) (x2S c oneF u2 v2) fun k => mulF k b fun f2 => mulF R.w2 f2 fun f2 => addF f1 f2 fun F =>
        mulF (x3S c oneF u2 v2) (x3S c oneF u2 v2) fun z => mulF (x3S c oneF U V) z fun z => mulF R.w3 z fun z => some (cmR (1) (2) z F))))

/-- **the leaf** -/
def tyL (ko lo : Option FR) (c : Fin 6) (R : MR2) (n : Nk) : Bool := match ko, lo with
  | some ka, some Lr => K40G.isT (K40SX.unkN n fun U => K40SX.nodM ka Lr U fun V u2 v2 _ _ _ => tyT c R U V u2 v2)
  | _, _ => false

/-! ## the leaf `SCLU.TZ.tzL` of kit U17 (text of `SCLU.TripL3`) -/

/-- the range of the masses -/
def tzR (R : MR2) (x y : FR) : Bool := Bool.and (cmR (9) (10) oneF R.w3) (Bool.and (ubR (64) (65) x) (Bool.and (ubR (100) (7) y) (ubR (200) (1) R.A3)))
/-- the three lines of (d); `d1 = X1^2 - X3^2`, `d3 = X2^2 - X1^2`, `N = A2 X2^2 d1 - X1^2 d2` -/
def tzD (A3 d1 x2 d3 x3 N : FR) : Bool :=
  Bool.or (Bool.and (pr2 (5) (6) d1 x2 d3 x3) (tr4 (165) (1) A3 d1 x2 N)) (Bool.or (Bool.and (pr2 (3) (2) d1 x2 d3 x3) (tr4 (48) (1) A3 d1 x2 N)) (Bool.and (pr2 (2) (3) d1 x2 d3 x3) (tr4 (450) (1) A3 d1 x2 N)))
/-- the conditions of `TripT` -/
def tzT (c : Fin 6) (R : MR2) (U V u2 v2 : FR) : Option Bool :=
  subF (x1S c oneF u2 v2) (x3S c oneF u2 v2) fun d1 => subF (x2S c oneF u2 v2) (x3S c oneF u2 v2) fun d2 =>
    onlyIf' (Bool.and (cmR (3) (1) d1 (x1S c oneF u2 v2)) (cmR (3) (1) d2 (x2S c oneF u2 v2)))
    (mulF R.n2 R.i2 fun x => mulF R.n3 R.i3 fun y => onlyIf' (tzR R x y)
    (subF (x2S c oneF u2 v2) (x1S c oneF u2 v2) fun d3 => mulF R.A2 (x2S c oneF u2 v2) fun g => mulF g d1 fun g => mulF (x1S c oneF u2 v2) d2 fun k => subF g k fun N => onlyIf' (tzD R.A3 d1 (x2S c oneF u2 v2) d3 (x3S c oneF u2 v2) N)
    (e8F d1 fun a => addF (x1S c oneF u2 v2) a fun a => mulF (x1S c oneF U V) (x1S c oneF u2 v2) fun k => mulF k a fun f1 =>
      e8F d2 fun b => addF (x2S c oneF u2 v2) b fun b => mulF (x2S c oneF U V) (x2S c oneF u2 v2) fun k => mulF k b fun f2 => mulF R.w2 f2 fun f2 => addF f1 f2 fun F =>
        mulF (x3S c oneF u2 v2) (x3S c oneF u2 v2) fun z => mulF (x3S c oneF U V) z fun z => mulF R.w3 z fun z => some (cmR (1) (2) z F))))

/-- **the leaf** -/
def tzL (ko lo : Option FR) (c : Fin 6) (R : MR2) (n : Nk) : Bool := match ko, lo with
  | some ka, some Lr => K40G.isT (K40SX.unkN n fun U => K40SX.nodM ka Lr U fun V u2 v2 _ _ _ => tzT c R U V u2 v2)
  | _, _ => false

/-! ## the leaf `SCLU.CL.cvL` of kit U18 (text of `SCLU.CubL1`) -/

def pPS (c : Fin 6) (q1 q2 q3 : FR) : FR := match c with | 0 => q1 | 1 => q1 | 2 => q2 | 3 => q2 | 4 => q3 | 5 => q3
def pQS (c : Fin 6) (q1 q2 q3 : FR) : FR := match c with | 0 => q3 | 1 => q2 | 2 => q1 | 3 => q3 | 4 => q2 | 5 => q1
def pJS (c : Fin 6) (q1 q2 q3 : FR) : FR := match c with | 0 => q2 | 1 => q3 | 2 => q3 | 3 => q1 | 4 => q1 | 5 => q2
/-- the relation is not 0 in the classes `++`, `-+`, `+-`, `--` of `hq`, `hj` -/
def rl4 {A : Type} (c : Fin 6) (A2 A3 u v hp hq hj : FR) (K : Bool → Bool → Bool → Bool → Option A) : Option A :=
  mulF (x1S c oneF u v) (x1S c oneF u v) fun a1 => mulF (x2S c oneF u v) (x2S c oneF u v) fun a2 => mulF (x3S c oneF u v) (x3S c oneF u v) fun a3 =>
    mulF A2 a2 fun p2 => mulF A3 a3 fun p3 => subF p2 p3 fun d1 => subF p3 a1 fun d2 => subF a1 p2 fun d3 =>
      mulF (x2S c oneF u v) (x3S c oneF u v) fun m1 => mulF (x1S c oneF u v) (x3S c oneF u v) fun m2 => mulF (x1S c oneF u v) (x2S c oneF u v) fun m3 =>
        mulF m1 d1 fun q1 => mulF m2 d2 fun n2 => mulF A2 n2 fun q2 => mulF m3 d3 fun n3 => mulF A3 n3 fun q3 =>
          mulF hp (pPS c q1 q2 q3) fun sP => mulF hq (pQS c q1 q2 q3) fun sQ => mulF hj (pJS c q1 q2 q3) fun sJ =>
            addF sP sQ fun a => subF sP sQ fun b => addF a sJ fun t0 => addF b sJ fun t1 => subF a sJ fun t2 => subF b sJ fun t3 => K (K40J.Sh.nz t0) (K40J.Sh.nz t1) (K40J.Sh.nz t2) (K40J.Sh.nz t3)
/-- in each class the relation, else the number of the second order -/
def cvG (c : Fin 6) (R : MR2) (N : NR) : Option ℕ := K40FE.cuM R fun U => rl4 c U.A2 U.A3 N.u N.v N.hp N.hq N.hj fun b0 b1 b2 b3 =>
  if (b0 || K40G.isT (K40FE.cuP c U N.u N.v N.hp N.hq N.hj)) && (b1 || K40G.isT (K40FE.cuP c U N.u N.v N.hp (ngF N.hq) N.hj)) &&
    (b2 || K40G.isT (K40FE.cuP c U N.u N.v N.hp N.hq (ngF N.hj))) && (b3 || K40G.isT (K40FE.cuP c U N.u N.v N.hp (ngF N.hq) (ngF N.hj))) then some 15 else none

/-- near the triple place with a light third body, roughly: here the squares that stay open are searched four levels deeper -/
def txN (ko lo : Option FR) (c : Fin 6) (R : MR2) (n : Nk) : Bool := if !(ubR 200 1 R.A3 && cmR 9 10 oneF R.w3) then false else match ko, lo with
  | some ka, some Lr => K40G.isT (K40SX.unkN n fun U => K40SX.nodM ka Lr U fun _ u2 v2 _ _ _ => subF (x1S c oneF u2 v2) (x3S c oneF u2 v2) fun d1 => subF (x2S c oneF u2 v2) (x3S c oneF u2 v2) fun d2 => some (cmR 5 2 d1 (x1S c oneF u2 v2) && cmR 5 2 d2 (x2S c oneF u2 v2)))
  | _, _ => false

/-- price of such a set in plain leaves -/
def prZ (z : ℕ) : ℕ := if z == 8197 then 160 else if z == 8198 then 240 else if z == 8199 then 400 else if z ≥ 8192 then 8 else prY z

/-- a number in base 16 with the letters a .. p -/
def hexS (z : ℕ) : String :=
  let n := (Nat.log2 z) / 4 + 1
  "[" ++ (List.range n).foldl (fun (s : String) i => s.push (Char.ofNat (97 + (z >>> (4 * (n - 1 - i))) % 16))) "" ++ "]"

end SCLU.SP

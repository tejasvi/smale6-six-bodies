import MM49ZN.ZonL2
import K40SX.MissV1
import K40S.Ev2C
import K40W.FilV6
import K40W.RootV1
import K40W.RootV2
import K40W.FilV8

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

/-- a number in base 16 with the letters a .. p -/
def hexS (z : ℕ) : String :=
  let n := (Nat.log2 z) / 4 + 1
  "[" ++ (List.range n).foldl (fun (s : String) i => s.push (Char.ofNat (97 + (z >>> (4 * (n - 1 - i))) % 16))) "" ++ "]"

end SCLU.SP

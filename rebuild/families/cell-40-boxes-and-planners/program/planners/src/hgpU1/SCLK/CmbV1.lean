import SCLK.FolS3
import K40G.SumV1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `SCLK.CmbV1`, programs only: for the planners; the theorems are in the module of the same name
-/

namespace SCLK.CB
open PT PT.L35 PT.T1b K40F K40COV K40W K40W.Flt K40SZ SCLK.V3
variable {A : Type}
/-- the real part is negative on the whole square -/
def ngS (x : FR) : Bool := Nat.blt (uVr x) (nat_lit 0x800000000000000000000)
/-- `s + k x`, `k = ((e1 - e2) + (f1 - f2) i) / 2 ^ 15`, `x` read with the scale 31 -/
def adC (e1 e2 f1 f2 : ℕ) (x s : FR) (K : FR → Option A) : Option A := cstF e1 e2 f1 f2 (nat_lit 15) fun k => mulF k (reF x (nat_lit 31)) fun p => K40G.addG s p K
/-- the register holds a number with a real part that is not negative -/
def Nn (μ : ℕ → ℂ) (s : FR) : Prop := ∃ z : ℂ, Ho μ s z ∧ 0 ≤ z.re
/-- light mass and energy: `f = ± (fj ± fq)`, `V = (k1 ± m2 ± m3) ^ 2 q3` -/
structure E6 where
  fj : FR
  fq : FR
  k1 : FR
  m2 : FR
  m3 : FR
  q3 : FR
/-- the parts of the relation and of the light mass in the two directions -/
structure J10 where
  p1 : FR
  q1 : FR
  j1 : FR
  fj1 : FR
  fq1 : FR
  p2 : FR
  q2 : FR
  j2 : FR
  fj2 : FR
  fq2 : FR
/-- the light mass, no energy -/
def gF (c : Fin 6) (R : MR2) (N : NR) : Option (FR × FR) := masF c R N fun _ fj fq => some (fj, fq)
/-- light mass and energy, the larger of `u`, `v` in the denominator (`K40W.Flt.mixA`) -/
def gFV (c : Fin 6) (R : MR2) (N : NR) : Option E6 := masF c R N fun w fj fq => qhF c R N w fun Q => bsel (Nat.ble (tm N.u.m) (tm N.v.m)) (enQ c R N Q fj fq fun k1 m2 m3 q3 => some ⟨fj, fq, k1, m2, m3, q3⟩) (enJ c R N Q fj fq fun k1 m2 m3 q3 => some ⟨fj, fq, k1, m2, m3, q3⟩)
/-- the three parts of the relation -/
def gR (c : Fin 6) (R : MR2) (N : NR) : Option (FR × FR × FR) :=
  mulF N.v N.hp fun a => mulF N.u a fun tp => mulF N.v N.hq fun tq => mulF N.u N.hj fun tj => mulF (sP1 c R) N.v2 fun a => mulF (sP2 c R) N.u2 fun b => subF a b fun B => mulF (sP3 c R) N.v2 fun a => subF (sP2 c R) a fun Bq =>
    mulF (sP3 c R) N.u2 fun a => subF a (sP1 c R) fun Bj => mulF B tp fun r0 => mulF Bq tq fun r1 => mulF Bj tj fun r2 => some (r0, r1, r2)
/-- the parts of the fold number, with the scales of `SCLK.V3.wiS` -/
def gJ (c : Fin 6) (R : MR2) (F : FC) (N : NR) : Option J10 :=
  wiS c R fun D0 D1 => polN c R D0 D1 N fun P => dir1F F N P fun d1 => dirF P d1 fun p1 q1 j1 fj1 fq1 => dir2F F N P fun d2 => dirF P d2 fun p2 q2 j2 fj2 fq2 => some ⟨p1, q1, j1, fj1, fq1, p2, q2, j2, fj2, fq2⟩
/-- 16 bits of `w` from the place `p` on, and their two parts with the offset `2 ^ 15` -/
def d16 (w p : ℕ) : ℕ := Nat.land (Nat.shiftRight w p) (nat_lit 65535)
def up16 (d : ℕ) : ℕ := Nat.sub d (nat_lit 32768)
def dn16 (d : ℕ) : ℕ := Nat.sub (nat_lit 32768) d
def stF (b : Bool) (a : ℕ) (sg : Bool) (G : Option (FR × FR)) (s : FR) (K : FR → Option A) : Option A :=
  bsel b (match G with | none => none | some p => pmF sg p.1 p.2 fun f => adC 0 0 (up16 a) (dn16 a) f s K) (K s)
def stV (b : Bool) (v1 v2 : ℕ) (s2 s3 : Bool) (E : Option E6) (s : FR) (K : FR → Option A) : Option A :=
  bsel b (match E with | none => none | some e => pmF (!s2) e.k1 e.m2 fun a => pmF s3 a e.m3 fun k => mulF k k fun k2 => mulF k2 e.q3 fun V => adC v1 0 (up16 v2) (dn16 v2) V s K) (K s)
def stR (b : Bool) (l1 l2 : ℕ) (s2 s3 : Bool) (Q : Option (FR × FR × FR)) (s : FR) (K : FR → Option A) : Option A :=
  bsel b (match Q with | none => none | some q => pmF s2 q.1 q.2.1 fun a => pmF s3 a q.2.2 fun r => adC (up16 l1) (dn16 l1) (up16 l2) (dn16 l2) r s K) (K s)
def stJ (b : Bool) (m1 m2 : ℕ) (s2 s3 : Bool) (J : Option J10) (s : FR) (K : FR → Option A) : Option A :=
  bsel b (match J with
    | none => none
    | some j => pmF s2 j.p1 j.q1 fun a => pmF s3 a j.j1 fun R1 => pmF s2 j.p2 j.q2 fun a => pmF s3 a j.j2 fun R2 => pmF (s2 == s3) j.fj1 (ngF j.fq1) fun F1 => pmF (s2 == s3) j.fj2 (ngF j.fq2) fun F2 =>
        mulF R1 F2 fun a => mulF R2 F1 fun b => subF a b fun z => adC (up16 m1) (dn16 m1) (up16 m2) (dn16 m2) z s K) (K s)
/-- one pair with its 116 bits -/
def cls (w : ℕ) (s2 s3 : Bool) (G : Option (FR × FR)) (E : Option E6) (Q : Option (FR × FR × FR)) (J : Option J10) : Option Bool :=
  cstF 0 0 0 0 (nat_lit 31) fun s => stF (ddB w 0) (d16 w 4) (s2 != s3) G s fun s => stV (ddB w 1) (d16 w 20) (d16 w 36) s2 s3 E s fun s => stR (ddB w 2) (d16 w 52) (d16 w 68) s2 s3 Q s fun s => stJ (ddB w 3) (d16 w 84) (d16 w 100) s2 s3 J s fun s => some (ngS s)
/-- one pair; a pair without data is alive -/
def cl (s : Bool) (w : ℕ) (s2 s3 : Bool) (G : Option (FR × FR)) (E : Option E6) (Q : Option (FR × FR × FR)) (J : Option J10) (K : Bool → Option ℕ) : Option ℕ :=
  bsel (s || Nat.beq w 0) (K false) (match cls w s2 s3 G E Q J with
    | none => K false
    | some b => K b)
/-- the bits of the pair `i` -/
def wP (w i : ℕ) : ℕ := Nat.land (Nat.shiftRight w (Nat.mul (nat_lit 116) i)) (nat_lit 0xfffffffffffffffffffffffffffff)
/-- a value, computed once -/
def wO {B : Type} (o : Option B) (K : Option B → Option ℕ) : Option ℕ := match o with
  | none => K none
  | some p => K (some p)
/-- **the combined test**; `w` = the multipliers, `d` = pairs that are dead already -/
def cmbF (w : ℕ) (c : Fin 6) (R : MR2) (F : FC) (d : ℕ) (N : NR) : Option ℕ :=
  frc (wP w 0) fun w0 => frc (wP w 1) fun w1 => frc (wP w 2) fun w2 => frc (wP w 3) fun w3 => frc (Nat.lor (Nat.lor w0 w1) (Nat.lor w2 w3)) fun u =>
    wO (bsel (ddB u 0) (gF c R N) none) fun G => wO (bsel (ddB u 1) (gFV c R N) none) fun E => wO (bsel (ddB u 2) (gR c R N) none) fun Q => wO (bsel (ddB u 3) (gJ c R F N) none) fun J =>
      cl (ddB d 0) w0 true true G E Q J fun b0 => cl (ddB d 1) w1 false true G E Q J fun b1 => cl (ddB d 2) w2 true false G E Q J fun b2 => cl (ddB d 3) w3 false false G E Q J fun b3 => some (bits b0 b1 b2 b3)
/-- the tests of the set `w mod 64` (`SCLK.V3.setS`), then the combined test with the multipliers `w / 64` -/
def setW (w : ℕ) (c : Fin 6) (R : MR2) (H : HNum) (F : FC) (d : ℕ) (N : NR) : Option ℕ :=
  stepF (!(Nat.beq (Nat.land w (nat_lit 63)) 0)) (fun d => setS (Nat.land w (nat_lit 63)) c R H F d N) d 0 fun m => stepF true (fun d => cmbF (Nat.shiftRight w 6) c R F d N) d m fun m => some m

end SCLK.CB

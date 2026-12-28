import K40S.CutP11L

set_option autoImplicit false
set_option maxRecDepth 100000

/-! # `HGM40.ChartM1`: the programs of the chart of the row for the native planner; text copied from the proved modules `HGM40.WReg1`, `WChart1`, `WRun1`, `WTree1` -/

namespace HGM40

open K40W K40W.Flt PT PT.L35

variable {A : Type}

def cjF (x : FR) : FR := ⟨x.a, (ngF x).b, x.m, x.q⟩

def zvF : FR := plF 43

def wcF (k i : ℕ) (t : FR) (K : FR → Option A) : Option A :=
  cstF (Nat.sub (Nat.add (Nat.mul 2 i) 1) (Nat.shiftLeft 8 k)) (Nat.sub (Nat.shiftLeft 8 k) (Nat.add (Nat.mul 2 i) 1)) 0 0 k fun c => addF c (shF t k) K

def gtF (x : FR) (N d : ℕ) : Bool := Nat.blt (Nat.add (Nat.shiftLeft (Nat.add (oth 80 X1 x.m) OF) d) (Nat.shiftLeft N x.q)) (Nat.shiftLeft (cz x.a) d)

def ltF (x : FR) (N d : ℕ) : Bool := Nat.blt (Nat.shiftLeft (Nat.add (cz x.a) (oth 80 X1 x.m)) d) (Nat.add (Nat.shiftLeft N x.q) (Nat.shiftLeft OF d))

def nwc (n : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | i + 1, x => frc (Nat.div (Nat.add (Nat.mul 2 x) (Nat.div n (Nat.mul x x))) 3) fun x' => nwc n i x'

def lamC (x : FR) (k : FR → Option A) : Option A :=
  frc (Nat.sub (cz x.a) OF) fun N => onlyIf (Nat.ble 1 N) (frc (Nat.mod (Nat.sub 3 (Nat.mod x.q 3)) 3) fun r => frc (Nat.div (Nat.add x.q r) 3) fun m =>
    frc (Nat.shiftLeft N (Nat.add r 60)) fun Z => frc (nwc Z 12 (nat_lit 4294967296)) fun C => onlyIf (Nat.ble 1 C) (frc (Nat.div (Nat.shiftLeft 1 60) C) fun L => onlyIf (Nat.ble m 40) (cstF L 0 0 0 (Nat.sub 40 m) k)))

def picF (e : FR) (k : FR → Option A) : Option A :=
  frc (tm e.m) fun E => onlyIf (Nat.ble (Nat.mul (nat_lit 4) E) (Nat.shiftLeft 1 e.q))
    (mulF (natF 14 28) e fun a1 => subF (natF 18 27) a1 fun a2 => mulF e a2 fun a3 => subF (natF 27 27) a3 fun a4 => mulF e a4 fun a5 => invF (natF 81 25) fun w => mulF a5 w fun a6 => subF oneF a6 fun p => slkF p (rem4 E e.q p.q) k)

def icF (v : FR) (K : FR → Option A) : Option A :=
  lamC v fun l => mulF l l fun l2 => mulF l2 l fun l3 => mulF l3 v fun g => subF g oneF fun e => picF e fun u => mulF l u K

def ihF (v : FR) (K : FR → Option A) : Option A := isqF v fun h => onlyIf (gtF h 0 0) (K h)

def sgF (g : FR) (d1 d2 : ℕ) (K : FR → Option A) : Option A :=
  cstF d1 128 128 d2 0 fun c => mulF g c fun p => bsel (gtF p 0 0) (K g) (onlyIf (ltF p 0 0) (K (ngF g)))

structure Sh where
  a1 : ℕ
  a2 : ℕ
  b1 : ℕ
  b2 : ℕ

def alF (b2 b3 : Bool) (B : MBox) (K : FR → FR → Option A) : Option A :=
  onlyIf (Nat.ble 3 B.k1) (onlyIf (Nat.ble 3 B.k2) (wcF (Nat.sub B.k1 3) B.i1 tF1 fun c1 => wcF (Nat.sub B.k2 3) B.i2 tF2 fun c2 => mulF iF c2 fun ic => addF c1 ic fun d =>
    bsel (b2 || b3) (subF oneF d fun be => K d be)
      (coF B.k3 B.i3 tF3 fun r => mulF r r fun r2 => addF oneF r2 fun q => invF q fun iv => addF iv d fun al => mulF r2 iv fun j => subF j d fun be => K al be)))

def chA (b2 b3 : Bool) (S : Sh) (B : MBox) (al be : FR) (K : FR → FR → FR → FR → Option A) : Option A :=
  isqF al fun ga => sgF ga S.a1 S.a2 fun a => isqF be fun gb => sgF gb S.b1 S.b2 fun b => coF B.k3 B.i3 tF3 fun r => mulF r r fun r2 => mulF r2 r fun r3 =>
    bsel b2
      (mulF r3 a fun ra => mulF iF ra fun w2 => addF oneF w2 fun z => invF z fun iz => mulF b iz fun u => mulF u (cjF u) fun V => icF V fun y => ihF V fun h => mulF h b fun w => mulF iF w fun w3 => K r2 y w2 w3)
      (bsel b3
        (mulF r3 b fun rb => mulF iF rb fun w3 => addF oneF w3 fun z => invF z fun iz => mulF a iz fun u => mulF u (cjF u) fun V => icF V fun x => ihF V fun h => mulF h a fun w => mulF iF w fun w2 => K x r2 w2 w3)
        (mulF r3 b fun rb => addF a rb fun z => mulF z (cjF z) fun V => icF V fun x => ihF V fun h => mulF r2 x fun y => mulF h a fun w => mulF h rb fun w' => mulF iF w fun w2 => mulF iF w' fun w3 => K x y w2 w3))

def chN (b2 b3 : Bool) (S : Sh) (B : MBox) (al be : FR) (K : FR → FR → FR → FR → Option A) : Option A :=
  isqF al fun ga => sgF ga S.a1 S.a2 fun a => isqF be fun gb => sgF gb S.b1 S.b2 fun b => coF B.k3 B.i3 tF3 fun r => K40S.CutP11L.mulN r r fun r2 => K40S.CutP11L.mulN r2 r fun r3 =>
    bsel b2
      (K40S.CutP11L.mulN r3 a fun ra => K40S.CutP11L.mulN iF ra fun w2 => addF oneF w2 fun z => invF z fun iz => K40S.CutP11L.mulN b iz fun u => K40S.CutP11L.mulN u (cjF u) fun V => icF V fun y => ihF V fun h => K40S.CutP11L.mulN h b fun w => K40S.CutP11L.mulN iF w fun w3 => K r2 y w2 w3)
      (bsel b3
        (K40S.CutP11L.mulN r3 b fun rb => K40S.CutP11L.mulN iF rb fun w3 => addF oneF w3 fun z => invF z fun iz => K40S.CutP11L.mulN a iz fun u => K40S.CutP11L.mulN u (cjF u) fun V => icF V fun x => ihF V fun h => K40S.CutP11L.mulN h a fun w => K40S.CutP11L.mulN iF w fun w2 => K x r2 w2 w3)
        (K40S.CutP11L.mulN r3 b fun rb => addF a rb fun z => K40S.CutP11L.mulN z (cjF z) fun V => icF V fun x => ihF V fun h => K40S.CutP11L.mulN r2 x fun y => K40S.CutP11L.mulN h a fun w => K40S.CutP11L.mulN h rb fun w' => K40S.CutP11L.mulN iF w fun w2 => K40S.CutP11L.mulN iF w' fun w3 => K x y w2 w3))

def bodN (m im w : FR) (K : FR → FR → FR → FR → FR → Option A) : Option A :=
  invF w fun j => K40S.CutP11L.mulN m j fun r => K40S.CutP11L.mulN r r fun a => K40S.CutP11L.mulN w im fun z => K40S.CutP11L.mulN z z fun i => K40S.CutP11L.mulN z i fun u => K j a i z u

def letN (a : FR) (K : FR → Option A) : Option A := isqF a fun r => K40S.CutP11L.mulN r r fun q => K40S.CutP11L.mulN q r K

def massT (x y w w3 : FR) (K : MR2 → Option A) : Option A :=
  invF x fun ix => invF y fun iy =>
    bodN x ix w fun j2 A2 i2 z2 u2 => bodN y iy w3 fun j3 A3 i3 z3 u3 => subF A2 A3 fun a1 => subF A3 oneF fun a2 => subF oneF A2 fun a3 => letN a1 fun l1 => letN a2 fun l2 => letN a3 fun l3 =>
      K40S.CutP11L.mulN iF l1 fun v1 => K40S.CutP11L.mulN iF l2 fun v2 => K40S.CutP11L.mulN iF l3 fun v3 => K40S.CutP11L.mulN x A2 fun n2 => K40S.CutP11L.mulN y A3 fun n3 =>
        K40S.CutP11L.mulN l1 A2 fun q12 => K40S.CutP11L.mulN l1 A3 fun q13 => K40S.CutP11L.mulN l2 A2 fun q21 => K40S.CutP11L.mulN q21 A3 fun q23 => K40S.CutP11L.mulN l3 A3 fun q31 => K40S.CutP11L.mulN q31 A2 fun q32 =>
          K40S.CutP11L.mulN x a3 fun c12 => K40S.CutP11L.mulN y a2 fun c13 => K40S.CutP11L.mulN a3 i2 fun c21 => K40S.CutP11L.mulN y a1 fun e1 => K40S.CutP11L.mulN e1 i2 fun c23 => K40S.CutP11L.mulN a2 i3 fun c31 => K40S.CutP11L.mulN x a1 fun e2 => K40S.CutP11L.mulN e2 i3 fun c32 =>
            K40S.CutP11L.mulN A2 A3 fun A23 => K40S.CutP11L.mulN ix i2 fun g2 => K40S.CutP11L.mulN iy i3 fun g3 => K40S.CutP11L.mulN u2 g3 fun f23 => K40S.CutP11L.mulN u3 g2 fun f32 =>
              K ⟨w, w3, j2, j3, A2, A3, i2, i3, z2, z3, u2, u3, a1, a2, a3, l1, l2, l3, v1, v2, v3, n2, n3, q12, q13, q21, q23, q31, q32, c12, c13, c21, c23, c31, c32, A23, g2, g3, f23, f32⟩

def c2W (ce : ℕ) (al be x y : FR) : Bool :=
  Nat.ble 1 ce && (match (invF x fun ix => invF y fun iy => mulF al ix fun a => mulF be iy fun b => subF b a fun a1 => addF b oneF fun a2 => addF oneF a fun a3 => some (K40S.CutP11L.smlN ce a1 a || (K40S.CutP11L.smlN ce a2 oneF || K40S.CutP11L.smlN ce a3 oneF)) : Option Bool) with
  | some true => true
  | _ => false)

def covW (b2 b3 : Bool) (S : Sh) (B : MBox) (cs : List Cas) : Bool :=
  match (alF b2 b3 B fun al be => chA b2 b3 S B al be fun _ _ w w3 => chkC w w3 cs 0 (chkC w w3 cs 1 (chkC w w3 cs 2 (chkC w w3 cs 3 (chkC w w3 cs 4 (chkC w w3 cs 5 (some true)))))) : Option Bool) with
  | none => false
  | some b => b

def rgF (lo hi d : ℕ) (K : FR → Option A) : Option A :=
  frc (Nat.div (Nat.shiftLeft (Nat.add lo hi) 30) (Nat.shiftLeft 1 (Nat.add d 1))) fun c => cstF c 0 0 0 30 fun z =>
    slkF z (Nat.add (Nat.div (Nat.shiftLeft (Nat.sub hi lo) z.q) (Nat.shiftLeft 1 (Nat.add d 1))) (Nat.add (Nat.shiftLeft 1 (Nat.sub z.q 30)) 2)) K

def nsF (x : FR) : FR := ⟨x.a, x.b, x.m, bsel (Nat.ble x.q 40) x.q 40⟩

def isT (o : Option Bool) : Bool := match o with
  | some true => true
  | _ => false

def dis (k i k' i' : ℕ) : Bool := Nat.blt (Nat.mul (Nat.add i 1) (Nat.pow 2 k')) (Nat.mul i' (Nat.pow 2 k)) || Nat.blt (Nat.mul (Nat.add i' 1) (Nat.pow 2 k)) (Nat.mul i (Nat.pow 2 k'))

def offR (b2 b3 : Bool) (C B : MBox) : Bool :=
  bif b2 then dis B.k3 B.i3 C.k1 C.i1 else bif b3 then dis B.k3 B.i3 C.k2 C.i2 else
    (Nat.blt (Nat.mul (Nat.mul (Nat.add B.i3 1) (Nat.add C.i1 1)) (Nat.pow 2 C.k2)) (Nat.mul C.i2 (Nat.pow 2 (Nat.add B.k3 C.k1))) || Nat.blt (Nat.mul (Nat.add C.i2 1) (Nat.pow 2 (Nat.add B.k3 C.k1))) (Nat.mul (Nat.mul B.i3 C.i1) (Nat.pow 2 C.k2)))

def offG (b2 b3 : Bool) (C B : MBox) : Bool := isT
  (alF b2 b3 B fun al be => rgF (Nat.pow C.i1 6) (Nat.pow (Nat.add C.i1 1) 6) (Nat.mul 6 C.k1) fun X => rgF (Nat.pow C.i2 6) (Nat.pow (Nat.add C.i2 1) 6) (Nat.mul 6 C.k2) fun Y =>
    coF C.k3 C.i3 zvF fun s => mulF iF s fun iS => addF oneF iS fun kp => subF oneF iS fun km => mulF kp kp fun kk => mulF km km fun kb => mulF kk kk fun k4 => mulF kb kb fun b4 =>
      mulF (selF b2 k4 b4) X fun p => mulF (selF b3 k4 b4) Y fun q => mulF al be fun ab => mulF k4 ab fun u => mulF p be fun v => mulF q al fun z => addF u v fun s1 => addF s1 z fun M => mulF M M fun M2 =>
        mulF p q fun pq => mulF pq ab fun N => mulF (natF 4 29) N fun N4 => subF M2 N4 fun G => nzF (nsF G) fun b => some b)

def offM (C : MBox) (x y : FR) : Bool :=
  (gtF x (Nat.mul (Nat.add C.i1 1) (Nat.add C.i1 1)) (Nat.mul 2 C.k1) || ltF x (Nat.mul C.i1 C.i1) (Nat.mul 2 C.k1)) || (gtF y (Nat.mul (Nat.add C.i2 1) (Nat.add C.i2 1)) (Nat.mul 2 C.k2) || ltF y (Nat.mul C.i2 C.i2) (Nat.mul 2 C.k2))

def offS (b2 b3 : Bool) (C : MBox) (w w' : FR) : Bool := isT
  (coF C.k3 C.i3 zvF fun s => mulF iF s fun iS => addF oneF iS fun kp => subF oneF iS fun km => mulF kp kp fun kk => mulF km km fun kb =>
    mulF w (selF b2 kk kb) fun e2 => mulF w' (selF b3 kk kb) fun e3 => addF kk e2 fun e => addF e e3 fun T => nzF T fun b => some b)

def offW (b2 b3 : Bool) (S : Sh) (C B : MBox) : Bool := isT (alF b2 b3 B fun al be => chA b2 b3 S B al be fun x y w w' => some (offM C x y || offS b2 b3 C w w'))

def Sh.op (S : Sh) (p q : Bool) : Sh := ⟨bif p then 256 - S.a1 else S.a1, bif p then 256 - S.a2 else S.a2, bif q then 256 - S.b1 else S.b1, bif q then 256 - S.b2 else S.b2⟩

def shC (b2 b3 : Bool) (S : Sh) (B : MBox) : Bool :=
  (Nat.ble S.a1 256 && Nat.ble S.a2 256 && (Nat.ble S.b1 256 && Nat.ble S.b2 256)) && isT (alF b2 b3 B fun al be => isqF al fun ga => cstF S.a1 128 128 S.a2 0 fun c => mulF ga c fun p => isqF be fun gb => cstF S.b1 128 128 S.b2 0 fun d => mulF gb d fun q =>
    some ((gtF p 0 0 || ltF p 0 0) && (gtF q 0 0 || ltF q 0 0)))

def offL (b2 b3 : Bool) (S : Sh) (C B : MBox) : Bool := isT
  (alF b2 b3 B fun al be => isqF al fun ga => sgF ga S.a1 S.a2 fun a => isqF be fun gb => sgF gb S.b1 S.b2 fun b => coF B.k3 B.i3 tF3 fun r => mulF r r fun r2 => mulF r2 r fun r3 =>
    rgF (bif b2 then Nat.pow C.i2 3 else Nat.pow C.i1 3) (bif b2 then Nat.pow (Nat.add C.i2 1) 3 else Nat.pow (Nat.add C.i1 1) 3) (bif b2 then Nat.mul 3 C.k2 else Nat.mul 3 C.k1) fun X =>
    coF C.k3 C.i3 zvF fun s => mulF iF s fun iS => addF oneF iS fun kp => subF oneF iS fun km => mulF kp kp fun kk => mulF km km fun kb =>
      mulF a (selF b2 kk kb) fun aK => mulF b (selF b3 kk kb) fun bK =>
      bsel b2
        (mulF r3 aK fun u => mulF X bK fun v => addF u v fun w => mulF iF w fun iw => addF kk iw fun T => nzF T fun b => some b)
        (bsel b3
          (mulF X aK fun u => mulF r3 bK fun v => addF u v fun w => mulF iF w fun iw => addF kk iw fun T => nzF T fun b => some b)
          (mulF r3 bK fun v => addF aK v fun w => mulF X w fun Xw => mulF iF Xw fun iw => addF kk iw fun T => nzF T fun b => some b)))

end HGM40

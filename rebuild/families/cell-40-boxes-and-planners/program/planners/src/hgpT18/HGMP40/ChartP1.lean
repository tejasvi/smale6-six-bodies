import HGM40.ChartM1

set_option autoImplicit false
set_option maxRecDepth 100000

/-! # `HGMP40.ChartP1`: the programs of the chart of the row for the native planner; text copied from the proved modules `HGM40.WReg1`, `WChart1`, `WRun1`, `WTree1` -/

namespace HGMP40

open K40W K40W.Flt PT PT.L35
open HGM40 (cjF zvF wcF gtF ltF icF ihF sgF rgF nsF isT offR offM offS massT c2W)

variable {A : Type}

structure Sh where
  a1 : ℕ
  a2 : ℕ
  b1 : ℕ
  b2 : ℕ

def alF (b2 b3 : Bool) (B : MBox) (K : FR → FR → Option A) : Option A :=
  onlyIf (Nat.ble 3 B.k1) (onlyIf (Nat.ble 3 B.k2) (wcF (Nat.sub B.k1 3) B.i1 tF1 fun c1 => wcF (Nat.sub B.k2 3) B.i2 tF2 fun c2 => mulF iF c2 fun ic => addF c1 ic fun d =>
    coF B.k3 B.i3 tF3 fun r => mulF r r fun r2 => mulF r2 d fun t => addF oneF t fun q => bsel (b2 || b3) (bsel b2 (K (ngF t) q) (K q (ngF t))) (invF q fun al => mulF t al fun be => K al be)))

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

def covW (b2 b3 : Bool) (S : Sh) (B : MBox) (cs : List Cas) : Bool :=
  match (alF b2 b3 B fun al be => chA b2 b3 S B al be fun _ _ w w3 => chkC w w3 cs 0 (chkC w w3 cs 1 (chkC w w3 cs 2 (chkC w w3 cs 3 (chkC w w3 cs 4 (chkC w w3 cs 5 (some true)))))) : Option Bool) with
  | none => false
  | some b => b

def offG (b2 b3 : Bool) (C B : MBox) : Bool := isT
  (alF b2 b3 B fun al be => rgF (Nat.pow C.i1 6) (Nat.pow (Nat.add C.i1 1) 6) (Nat.mul 6 C.k1) fun X => rgF (Nat.pow C.i2 6) (Nat.pow (Nat.add C.i2 1) 6) (Nat.mul 6 C.k2) fun Y =>
    coF C.k3 C.i3 zvF fun s => mulF iF s fun iS => addF oneF iS fun kp => subF oneF iS fun km => mulF kp kp fun kk => mulF km km fun kb => mulF kk kk fun k4 => mulF kb kb fun b4 =>
      mulF (selF b2 k4 b4) X fun p => mulF (selF b3 k4 b4) Y fun q => mulF al be fun ab => mulF k4 ab fun u => mulF p be fun v => mulF q al fun z => addF u v fun s1 => addF s1 z fun M => mulF M M fun M2 =>
        mulF p q fun pq => mulF pq ab fun N => mulF (natF 4 29) N fun N4 => subF M2 N4 fun G => nzF (nsF G) fun b => some b)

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

def tqF (B : MBox) (K : FR → FR → Option A) : Option A :=
  onlyIf (Nat.ble 3 B.k1) (onlyIf (Nat.ble 3 B.k2) (wcF (Nat.sub B.k1 3) B.i1 tF1 fun c1 => wcF (Nat.sub B.k2 3) B.i2 tF2 fun c2 => mulF iF c2 fun ic => addF c1 ic fun d =>
    coF B.k3 B.i3 tF3 fun r => mulF r r fun r2 => mulF r2 d fun t => addF oneF t fun q => K t q))

def offH (C B : MBox) : Bool := isT
  (tqF B fun t q => rgF (Nat.pow C.i1 6) (Nat.pow (Nat.add C.i1 1) 6) (Nat.mul 6 C.k1) fun X => rgF (Nat.pow C.i2 6) (Nat.pow (Nat.add C.i2 1) 6) (Nat.mul 6 C.k2) fun Y =>
    coF C.k3 C.i3 zvF fun s => mulF iF s fun iS => addF oneF iS fun kp => subF oneF iS fun km => mulF kp kp fun kk => mulF km km fun kb => mulF kk kk fun k4 => mulF kb kb fun b4 =>
      mulF b4 X fun p => mulF b4 Y fun u => mulF p t fun pt => addF pt u fun S1 => mulF q S1 fun qS => mulF k4 t fun kt => addF kt qS fun M => mulF M M fun M2 =>
        mulF p u fun pu => mulF pu t fun N1 => mulF q q fun q2 => mulF N1 q2 fun N => mulF (natF 4 29) N fun N4 => subF M2 N4 fun G => nzF (nsF G) fun b => some b)

def pqF (B : MBox) (K : FR → FR → FR → Option A) : Option A :=
  onlyIf (Nat.ble 3 B.k1) (onlyIf (Nat.ble 3 B.k2) (wcF (Nat.sub B.k1 3) B.i1 tF1 fun c1 => wcF (Nat.sub B.k2 3) B.i2 tF2 fun c2 => mulF iF c2 fun ic => addF c1 ic fun d =>
    coF B.k3 B.i3 tF3 fun r => mulF r r fun r2 => mulF r2 r2 fun r4 => mulF r2 d fun t => addF oneF t fun q => K d r4 q))

def offJ (b3 : Bool) (C B : MBox) : Bool := isT
  (pqF B fun d r4 q => rgF (Nat.pow C.i1 6) (Nat.pow (Nat.add C.i1 1) 6) (Nat.mul 6 C.k1) fun X =>
    coF C.k3 C.i3 zvF fun s => mulF iF s fun iS => addF oneF iS fun kp => subF oneF iS fun km => mulF kp kp fun kk => mulF km km fun kb => mulF kk kk fun k4 => mulF kb kb fun b4 => mulF b4 X fun p =>
      bsel b3
        (mulF k4 q fun a => addF a p fun a1 => mulF d a1 fun a2 => mulF k4 r4 fun c => mulF c q fun c1 => subF a2 c1 fun M => mulF M M fun M2 =>
          mulF p c1 fun e => mulF e d fun e1 => mulF (natF 4 29) e1 fun N4 => addF M2 N4 fun G => nzF (nsF G) fun b => some b)
        (mulF k4 d fun a => addF d r4 fun a1 => mulF q a1 fun a2 => mulF p a2 fun a3 => addF a a3 fun M => mulF M M fun M2 =>
          mulF p q fun c => mulF c c fun c2 => mulF r4 d fun e => mulF c2 e fun e1 => mulF (natF 4 29) e1 fun N4 => subF M2 N4 fun G => nzF (nsF G) fun b => some b))

def inP (b2 b3 : Bool) (B : MBox) : Bool := HGM40.isT
  (HGM40.alF b2 b3 B fun al be =>
    bsel (b2 || b3) (bsel b2 (some (lt4 al (Nat.mul 8 (Nat.mul B.i3 B.i3)) (Nat.mul 2 B.k3))) (some (lt4 be (Nat.mul 8 (Nat.mul B.i3 B.i3)) (Nat.mul 2 B.k3))))
      (invF al fun ia => mulF be ia fun z => some (lt4 z (Nat.mul 8 (Nat.mul B.i3 B.i3)) (Nat.mul 2 B.k3))))
where
  lt4 (z : FR) (N d : ℕ) : Bool := (HGM40.ltF z N d && HGM40.ltF (ngF z) N d) && HGM40.isT (mulF iF z fun y => some (HGM40.ltF y N d && HGM40.ltF (ngF y) N d))

def c23W (ce : ℕ) (al be x y : FR) : Bool := isT (invF x fun ix => invF y fun iy => mulF al ix fun a => mulF be iy fun b => subF b a fun a1 => some (K40S.CutP11L.smlN ce a1 a))

end HGMP40

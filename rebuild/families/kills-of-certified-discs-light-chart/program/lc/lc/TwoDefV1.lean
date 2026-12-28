import FE1THIN.RunV1
import FE1THIN.LabT
import KGT.TreeV1
import R0SC.LeafQ3
import R0SC.EvalV1
import FE1THIN.TreeDefV1

/-!
# FE1THIN.TwoDefV1 (maker12, 2026-12-24; input 3, core, fourth curve, the open pairs of kinds A2, B2): **THE BOOLEANS OF A PAIR WITH TWO EXACT SCALES** (definitions only)

The seven numbers are the certificate's own: A2 `(a, g, E, f, X12, d13, X23)`, B2 `(a, g, e, F, d12, X13, X23)`; the scale `S = E` / `F` is loose there.
* `pE`, `pF` : programs of the last row of the zero divided by `S²`: `S` from sharp numbers and `q³ = g q`;  `scS` : the model of `S`;
* `regs2` : the 15 inputs with the exact powers `q^f S^w`;  `run2` : the program with a model `Q` of `q` in the table of powers;
* `tst2` : sizes at `w`, `w²`, `|m5/m1| ≤ 1`, and one of the three ways at label 1 (`FE1THIN.LabT`);
* `leaf2` : one sub-box (maker09's `KGT.vOf`): `ro = 0` : `Q` = ball;  `ro = 1` / `2` : `Q = ± sqrt g` / `± i sqrt (-g)`, two runs;  `tree2` : a tree of halvings;  `num2` : signs of the numbers of the constant `C`.
What they prove: `FE1THIN.TwoV1`.
-/

set_option autoImplicit false
set_option linter.all false
set_option exponentiation.threshold 2000

namespace FE1THIN

open R0SC.Box R0SC.Prog MixTM5 MixTMS KGT

noncomputable section

/-- common part: `P⁴`, `k3²`, `a²`, `a⁴`, `g³`; inputs 0 ρ2, 1 ρ3, 2 s, 3 .. 9 the seven numbers, 10 `q³` -/
def pH : List Op := [.mul 2 2, .mul 11 2, .smul 0 1 1 12, .cadd 1 0 1 13, .neg 13, .cadd 1 0 1 15, .mul 16 0, .mul 17 3, .add 14 18, .mul 19 19, .mul 20 20, .mul 16 1, .mul 22 22, .mul 23 23, .mul 3 3, .mul 25 25, .mul 4 4, .mul 27 4]

/-- `E` (kind A2) from the last row -/
def pE : List Op := pH ++ [.mul 5 5, .mul 28 29, .mul 6 6, .mul 24 31, .sub 21 32, .mul 8 8, .mul 34 8, .mul 35 33, .mul 30 21, .mul 32 26, .sub 37 38, .mul 9 9, .mul 40 9, .mul 41 39, .sub 30 26, .mul 7 7, .mul 44 7, .mul 32 45, .mul 46 43,
  .mul 10 47, .sub 42 48, .inv 49, .mul 36 50]

/-- `F` (kind B2) from the last row -/
def pF : List Op := pH ++ [.mul 5 5, .mul 6 6, .mul 28 30, .sub 29 26, .mul 7 7, .mul 33 7, .mul 24 34, .mul 35 32, .mul 29 21, .mul 24 26, .mul 38 31, .sub 37 39, .mul 9 9, .mul 41 9, .mul 42 40, .mul 24 31, .sub 21 44, .mul 8 8, .mul 46 8,
  .mul 47 29, .mul 48 45, .mul 10 49, .sub 43 50, .inv 51, .mul 36 52]

/-- the program of a kind (`false` : A2, `true` : B2) -/
def pS (σ : Bool) : List Op := bif σ then pF else pE

/-- the model of the loose scale -/
def scS (σ : Bool) (V : List CT) (Q : CT) : Option CT :=
  match runS K5 NIT [] ((pS σ).map fun o => (o, (⟨0, 0, 0⟩ : Ann))) 11
    [⟨E4.zero, cmulC K5 (vG V 4) Q⟩, ⟨E4.zero, vG V 9⟩, ⟨E4.zero, vG V 8⟩, ⟨E4.zero, vG V 7⟩, ⟨E4.zero, vG V 6⟩, ⟨E4.zero, vG V 5⟩, ⟨E4.zero, vG V 4⟩, ⟨E4.zero, vG V 3⟩, ⟨E4.zero, vG V 2⟩, ⟨E4.zero, vG V 1⟩, ⟨E4.zero, vG V 0⟩] with
  | none => none
  | some R => bif decide ((rget R (11 + (pS σ).length) (10 + (pS σ).length)).e = E4.zero) then some (rget R (11 + (pS σ).length) (10 + (pS σ).length)).x else none

/-- the index of the loose scale among the seven numbers -/
def lS (σ : Bool) : ℕ := bif σ then 3 else 2
/-- its exponents in the numbers 2 .. 6 -/
def wS (σ : Bool) : List ℤ := bif σ then [0, 1, 0, 1, 1] else [1, 0, 1, 0, 1]
/-- the models of the numbers 2 .. 6 without it -/
def mS (σ : Bool) (V : List CT) : List CT := bif σ then [vG V 5, oneT, vG V 7, vG V 8, vG V 9] else [oneT, vG V 6, vG V 7, vG V 8, vG V 9]

/-- the 15 input registers, newest first -/
def regs2 (d : QX) (σ : Bool) (V : List CT) (aT : CT) : List SN :=
  [⟨E4.zero, ccst K5 d.sg 0⟩, ⟨E4.zero, cnj omT⟩, ⟨E4.zero, omT⟩, ⟨E4.zero, cnj aT⟩, ⟨E4.zero, aT⟩,
    ⟨⟨d.fr.getD 4 0, 0, (wS σ).getD 4 0, 0⟩, vG (mS σ V) 4⟩, ⟨⟨d.fr.getD 3 0, 0, (wS σ).getD 3 0, 0⟩, vG (mS σ V) 3⟩, ⟨⟨d.fr.getD 2 0, 0, (wS σ).getD 2 0, 0⟩, vG (mS σ V) 2⟩,
    ⟨⟨d.fr.getD 1 0, 0, (wS σ).getD 1 0, 0⟩, vG (mS σ V) 1⟩, ⟨⟨d.fr.getD 0 0, 0, (wS σ).getD 0 0, 0⟩, vG (mS σ V) 0⟩, ⟨⟨1, 0, 0, 0⟩, oneT⟩, ⟨E4.zero, vG V 3⟩, ⟨E4.zero, vG V 2⟩, ⟨E4.zero, vG V 1⟩, ⟨E4.zero, vG V 0⟩]

/-- data of one sub-box; the pairs belong to the two signs of `q` -/
structure L2 where
  QS : ℕ
  awr : Dig
  awi : Dig
  ro : ℕ
  gr : Dig
  gi : Dig
  j : ℕ × ℕ
  tn : ℕ × ℕ
  td : ℕ × ℕ

/-- the test of the factors, `XS` = data of the loose scale, `g` = model of `q²` -/
def tst2 (QS j tn td : ℕ) (XS : CD) (g : CT) (F : List CD) : Bool :=
  labWE K5 QS XS F && ((cE K5 XS (combC K5 F Lmu)).sizeLe K5 (rgQ QS) 1 1 &&
    (bif Nat.blt j 5 then way1 K5 QS (cls j).1 tn td XS F 13 && way1 K5 QS (cls j).1 tn td XS F 14
      else bif Nat.beq j 5 then (match facL K5 ⟨E4.zero, g⟩ with | none => false | some XG => way2 K5 XS XG F 13 && way2 K5 XS XG F 14)
        else way3 K5 QS tn td XS F 13 && way3 K5 QS tn td XS F 14))

/-- one run with a model `Q` of `q` -/
def run2 (d : QX) (σ : Bool) (V : List CT) (QS : ℕ) (aT Q : CT) (j tn td : ℕ) : Bool :=
  match scS σ V Q with
  | none => false
  | some X => match facL K5 ⟨E4.zero, X⟩ with
    | none => false
    | some XS => match tabS K5 NIT [Q, oneT, X] d.O [(⟨2, 0, 0, 0⟩, vG V 4)] with
      | none => false
      | some T => runT K5 NIT T (d.kd.p1.zip d.A1) (d.kd.p2.zip d.A2) 15 (regs2 d σ V aT) (d.kd.out.map fun i => (i, 0)) (tst2 QS j tn td XS (vG V 4))

/-- the numbers of a way at label 1: `θ C ≤ β` (ways 0 .. 4), `δ ≤ 1 - s` (way 6) -/
def okJ (d : QX) (dI aI bI : ℕ) (s : S3) (j tn td : ℕ) : Bool :=
  Nat.blt 0 td && (bif Nat.blt j 5 then decide (120000 * (tn : ℤ) * ((d.c3 - d.h3) + (d.c2 + d.h2)) * ((bI : ℤ) * bI * bI * aI * dI) ≤ ((cls j).2 : ℤ) * (td : ℤ) * (d.c3 - d.h3) * 2 ^ 640)
    else (bif Nat.beq j 5 then true else Nat.blt 0 tn && (decide (0 ≤ d.hs) && decide ((tn : ℤ) * 2 ^ (64 + s.k2) + (td : ℤ) * (d.cs * 2 ^ s.k2 + d.hs * (s.n2 + 1)) ≤ (td : ℤ) * 2 ^ (64 + s.k2)))))

/-- the model of a root of `q²`: `ro = 1` : of `g`;  else `i` times the root of `-g` -/
def rtG (ro : ℕ) (g P : CT) : Option CT := bif Nat.beq ro 1 then rootA K5 g P else (rootA K5 (cneg g) P).map fun w => ckmul K5 w 0 1

/-- **the test of one sub-box** -/
def leaf2 (d : QX) (σ : Bool) (dI aI bI : ℕ) (lift : Bool) (s : S3) (l : L2) : Bool :=
  (gdD d && (s.ok && (lowB l.awr && (lowB l.awi && (lowB l.gr && (lowB l.gi && (Nat.ble d.kd.p1.length d.A1.length && (Nat.ble d.kd.p2.length d.A2.length && (Nat.ble (cmag K5 (vG (vOf d lift s) 4)) (l.QS * l.QS) &&
    (okJ d dI aI bI s l.j.1 l.tn.1 l.td.1 && (okJ d dI aI bI s l.j.2 l.tn.2 l.td.2 && (facL K5 ⟨E4.zero, vG (vOf d lift s) (lS σ + 3)⟩).isSome))))))))))) &&
  match cinv K5 NIT (cmulC K5 (vG (vOf d lift s) 2) (vG (vOf d lift s) 2)) with
  | none => false
  | some is2 => match rootA K5 (rhoT (cmulC K5 (vG (vOf d lift s) 2) (vG (vOf d lift s) 2)) is2) (ppoly K5 l.awr, ppoly K5 l.awi) with
    | none => false
    | some aT => bif Nat.beq l.ro 0 then run2 d σ (vOf d lift s) l.QS aT (qT l.QS) l.j.1 l.tn.1 l.td.1
      else (match rtG l.ro (vG (vOf d lift s) 4) (ppoly K5 l.gr, ppoly K5 l.gi) with
        | none => false
        | some w => run2 d σ (vOf d lift s) l.QS aT w l.j.1 l.tn.1 l.td.1 && run2 d σ (vOf d lift s) l.QS aT (cneg w) l.j.2 l.tn.2 l.td.2)

/-- **the test of a tree** -/
def tree2 (d : QX) (σ : Bool) (dI aI bI : ℕ) (lift : Bool) (t : Tr L2) : Bool := genB (leaf2 d σ dI aI bI lift) t S3.root

/-- signs of the numbers of `C` -/
def num2 (d : QX) (dI aI bI : ℕ) : Bool := numT d dI aI bI 0 1

end

end FE1THIN

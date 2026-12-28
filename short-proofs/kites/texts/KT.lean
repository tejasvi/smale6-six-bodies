import KP

set_option autoImplicit false

/-!
# KT.lean: the tests of a box and the trees of boxes

`rest`: the tests of a kite after its chart, for one T1 relation `rel` (1 EE(+,-), 2 EE(-,-), 3 Mixed, 4 OO, 5 OO with the bodies exchanged, 7 antiphase (+,-), 8 antiphase (-,-)) and one mode:
1 `ka < 1/4` or `S2^2 < 0` or `B3 < 0`; 2 `F /= 0`; 3 no kite or the relation is not 0; 4 the same with the masses for large `n`; 5 the last signs of the curve;
6 the last signs without the form of the forcing (near a kite with `H = 0`). `rel = 9`: `pi < 0`, all relations at once, only the modes 1 to 4.
`leaf1`: chart 1 `(T, tau2, tau3)`; `leafC`: chart 3 `(sg, lam, tau3)` and chart 4 `(q, w, tau3)` near `Ph02 = 0`. `run`: a tree of boxes, its code is one number.
Definitions only, core Lean.
-/

noncomputable section

namespace KS

open PTM PT

section generic

variable {α β : Type} (A : Num α β)

def relG (rel : Nat) (j : SPrK α) (a : SPrM α) : α :=
  cond (Nat.beq rel 3) (g3 A a).G (bnd (prR A j a) fun r =>
    cond (Nat.beq rel 4) (g4 A a r).G (cond (Nat.beq rel 5) (g5 A a r).G (cond (Nat.beq rel 1) (g1 A a r).G (cond (Nat.beq rel 2) (g2 A a r).G
      (cond (Nat.beq rel 7) (g7 A a r).G (g8 A a r).G)))))
/-- `n y3` on the curve -/
def relT (rel : Nat) (a : SPrM α) (r : SPrR α) : α :=
  cond (Nat.beq rel 1) (g1 A a r).t3 (cond (Nat.beq rel 2) (g2 A a r).t3 (cond (Nat.beq rel 7) (g7 A a r).t3 (g8 A a r).t3))
def relW (rel : Nat) (j : SPrK α) (a : SPrW α) : α :=
  cond (Nat.beq rel 3) (w3 A j a).G (cond (Nat.beq rel 4) (w4 A j a).G (cond (Nat.beq rel 5) (w5 A j a).G (cond (Nat.beq rel 1) (w1 A j a).G (cond (Nat.beq rel 2) (w2 A j a).G
    (cond (Nat.beq rel 7) (w7 A j a).G (w8 A j a).G)))))

/-- the forcing of the classes EE (1, 2) and antiphase (7, 8), times `n^3` -/
def forc (rel : Nat) (k : SKit α) (a : SPrM α) (w : SPw α) : SPhi α :=
  cond (Nat.beq rel 1) (phi A k a w.cr w.c2 (A.neg w.c3)) (cond (Nat.beq rel 2) (phi A k a w.cr (A.neg w.c2) (A.neg w.c3))
    (cond (Nat.beq rel 7) (phi A k a w.ci (A.neg w.c2) w.c3) (phi A k a w.ci w.c2 w.c3)))
/-- the last signs of EE and antiphase; `t3 > 0` excludes the patterns (-,+) -/
def endE (rel : Nat) (hz : Bool) (k : SKit α) (j : SPrK α) (a : SPrM α) (r : SPrR α) (g : SForm α) (c : SCol α) : β :=
  bnd (relT A rel a r) fun t3 =>
  A.band (A.pos t3) <| A.band (cond (Nat.beq rel 1) (A.pos (abr1 A k j a r t3).Ab) (cond (Nat.beq rel 2) (A.pos (abr2 A k j a r t3).Ab) (A.pos g.Dh)))
    (cond hz (bnd (forc A rel k a (pw A a r t3)) fun x => A.nz (hh A c x x).H) (A.pos g.Dh))
/-- `S1 = N(B, B) - N(C, C)` and `S2 = N(B, C)` are not both 0 -/
def pat (c : SCol α) (b d : SPhi α) : β := A.bor (A.nz (A.nrm (A.sub (hh A c b b).H (hh A c d d).H))) (A.nz (hh A c b d).H)
def ph0 (x : SPhj α) : SPhi α := ⟨x.S, x.a_, x.b_⟩
def endM (k : SKit α) (a : SPrM α) (r : SPrR α) (c : SCol α) : β :=
  bnd (pw3 A a r) fun w =>
  bnd (for3pp A r w) fun p => bnd (for3pm A r w) fun q => bnd (for3mp A r w) fun s => bnd (for3mm A r w) fun t =>
  A.band (pat A c (phi A k a p.b0 p.b2 p.b3) (ph0 (phj A k a p.d2 p.d3))) (A.band (pat A c (phi A k a q.b0 q.b2 q.b3) (ph0 (phj A k a q.d2 q.d3)))
    (A.band (pat A c (phi A k a s.b0 s.b2 s.b3) (ph0 (phj A k a s.d2 s.d3))) (pat A c (phi A k a t.b0 t.b2 t.b3) (ph0 (phj A k a t.d2 t.d3)))))
def endO (k : SKit α) (a : SPrM α) (r : SPrR α) (c : SCol α) : β :=
  bnd (pw4 A a r) fun w => bnd (for4pp A r w) fun p => bnd (for4pm A r w) fun q =>
  A.band (pat A c (phi A k a p.b0 p.b2 p.b3) (phi A k a p.d0 p.d2 p.d3)) (pat A c (phi A k a q.b0 q.b2 q.b3) (phi A k a q.d0 q.d2 q.d3))

def endP (rel : Nat) (hz : Bool) (k : SKit α) (l : SKitE α) (f : SPrF α) (j : SPrK α) (a : SPrM α) (r : SPrR α) : β :=
  bnd (form A k l f a) fun g => bnd (col A k l f j a g) fun c =>
  A.band (A.pos g.Dh) (cond (Nat.beq rel 3) (endM A k a r c) (cond (Nat.beq rel 4) (endO A k a r c) (endE A rel hz k j a r g c)))

/-- the relation `rel` does not hold (`rel = 9`: no relation holds, or HoldC fails) -/
def noG (rel : Nat) (k : SKit α) (f : SPrF α) (j : SPrK α) (a : SPrM α) : β :=
  cond (Nat.beq rel 9) (A.bor (A.pos (hol A k f a).Hc) (bnd (prR A j a) fun r => A.pos (g9 A a r).G)) (A.nz (relG A rel j a))
def noW (rel : Nat) (j : SPrK α) (a : SPrW α) : β :=
  cond (Nat.beq rel 9) (A.pos (w9 A j a).G) (A.nz (relW A rel j a))

def rest (rel md : Nat) (ng : Bool) (k : SKit α) (l : SKitE α) : β :=
  cond (Nat.beq md 1) (A.bor (A.ng (A.nrm (A.sub k.ka (A.num 1 2)))) (A.bor (A.ng k.S22) (A.ng k.B3))) <|
  bnd (cond (Nat.beq rel 9) (prFn A k) (prF A k)) fun f =>
  cond (Nat.beq md 2) (A.nz f.F) <|
  bnd (cond ng (prKn A k f) (prK A k f)) fun j =>
  cond (Nat.beq md 4) (bnd (prW A k f j) fun a => A.bor (A.ng a.z3) (noW A rel j a)) <|
  bnd (prM A k f j) fun a =>
  A.band (A.pos f.om) (cond (Nat.beq md 3) (A.bor (A.ng j.kz) (noG A rel k f j a))
    (cond (or (Nat.beq rel 5) (Nat.beq rel 9)) (A.pos (A.num 0 0)) (bnd (prR A j a) fun r => endP A rel (Nat.beq md 5) k l f j a r)))

/-- the root free tests of chart 1 -/
def test0 (s a b : α) : β :=
  bnd (poly A s a) fun p => bnd (poly A s b) fun q =>
  A.bor (A.ng p.q) (A.bor (A.pos (corn A p).c) (A.bor (A.ng q.q) (A.bor (A.pos q.pj) (A.pos p.pj))))
def kit1 (T s : α) (x y : SBody α) (c : SChA α) : SKit α :=
  ⟨T, s, c.E, x.u, y.u, c.ka, c.B2, c.B3, c.d, c.S22, A.sqrt c.S22, c.S22, x.w, y.w⟩
def kitE1 (x y : SBody α) (a b : α) : SKitE α :=
  bnd (bodyE A x a) fun u => bnd (bodyE A y b) fun v => ⟨u.R, u.L, v.R, v.L, u.et, v.et⟩
def kitC (p : α) (c : SChC α) (y : SBody α) (d : SChD α) : SKit α :=
  ⟨c.T, c.s, c.E, c.u, y.u, d.ka, d.B2, d.B3, d.d, d.S22, A.sqrt d.S22, d.S22, A.mul p c.co, y.w⟩
def kitEC (z : SChZ α) (c : SChC α) (y : SBody α) (b : α) : SKitE α :=
  bnd (chE A z c) fun u => bnd (bodyE A y b) fun v => ⟨u.R2, u.L2, v.R, v.L, u.et2, v.et⟩

end generic

/-! ## Boxes -/

def SKit.lift (k : SKit RM) : SKit SM :=
  ⟨SM.lift k.T, SM.lift k.s, SM.lift k.E, SM.lift k.u, SM.lift k.v, SM.lift k.ka, SM.lift k.B2, SM.lift k.B3, SM.lift k.d, SM.lift k.S22,
    ⟨1, 0, RM.one⟩, ⟨2, 0, RM.one⟩, SM.lift k.a2, SM.lift k.a3⟩
def SKitE.lift (k : SKitE RM) : SKitE SM :=
  ⟨SM.lift k.R2, SM.lift k.L2, SM.lift k.R3, SM.lift k.L3, SM.lift k.et2, SM.lift k.et3⟩

/-- without the base `y` (chart 3 has `y = 1`) -/
def SM.y0 (a : SM) : SM := ⟨a.k, 0, a.h⟩
def SKit.y0 (k : SKit SM) : SKit SM :=
  ⟨k.T.y0, k.s.y0, k.E.y0, k.u.y0, k.v.y0, k.ka.y0, k.B2.y0, k.B3.y0, k.d.y0, k.S22.y0, ⟨ineg (SM.dv 2 k.S22.k), 1, RM.one⟩, ⟨k.S22.k, 2, RM.one⟩, k.a2.y0, k.a3.y0⟩
def SKitE.y0 (k : SKitE SM) : SKitE SM := ⟨k.R2.y0, k.L2.y0, k.R3.y0, k.L3.y0, k.et2.y0, k.et3.y0⟩

/-- the tests of chart 1 on a box; relation 3 with the powers of `S2` taken out -/
def leaf1 (rel md : Nat) (T a b : RM) : Bool :=
  bnd (RM.mul T T) fun s =>
  cond (Nat.beq md 0) (test0 numRM s a b) <|
  bnd (body numRM s a) fun x => bnd (body numRM s b) fun y => bnd (chA numRM s a b x y) fun c =>
  and (RM.pos c.c2) <| bnd (kit1 numRM T s x y c) fun k => bnd (kitE1 numRM x y a b) fun l =>
  cond (Nat.beq rel 3) (rest (numSM ⟨powL k.S2 c.S22 40, [RM.one]⟩) rel md false k.lift l.lift) (rest numRM rel md false k l)

/-- the tests of chart 3 (`ch = false`) and chart 4 (`ch = true`), `ep`: `arg Ph02 > 0`, that is `T < 0` -/
def leafC (ch ep : Bool) (rel md : Nat) (x y b0 : RM) : Bool :=
  bnd (Tab.mk (powL x (RM.mul x x) 40) (cond ch (powL y (RM.mul y y) 40) [RM.one])) fun t =>
  bnd (SM.mk 2 (cond ch 1 0) RM.one) fun p => bnd (SM.mk 2 0 (cond ch RM.one y)) fun dk => bnd (SM.lift b0) fun b =>
  bnd (chZ (numSM t) p dk b) fun z =>
  cond (Nat.beq md 0) (or (and ch (RM.pos (RM.nrm (RM.sub (RM.mul (RM.mul x x) y) (RM.num 9 4))))) (RM.ng z.d2.h)) <|
  bnd (SM.sqrt z.d2) fun s1 => bnd (cond ep s1 ⟨s1.k, s1.l, RM.neg s1.h⟩) fun s2 =>
  bnd (chC (numSM t) z p s2) fun c => bnd (body (numSM t) c.s b) fun u => bnd (chD (numSM t) z c dk b u) fun d =>
  bnd (kitC (numSM t) p c u d) fun k => bnd (kitEC (numSM t) z c u b) fun l =>
  cond (and (Nat.beq rel 3) (not ch))
    (and (SM.dvOk 2 k.S22.k) (rest (numSM ⟨t.X, powL (RM.sqrt k.S22.h) k.S22.h 40⟩) rel md ep k.y0 l.y0))
    (rest (numSM t) rel md ep k l)

/-- a box: centres and half widths in units `2^-40` -/
structure Bx where
  c0 : Int
  c1 : Int
  c2 : Int
  h0 : Nat
  h1 : Nat
  h2 : Nat

/-- the lower and the upper half of a box in the direction `i` -/
def Bx.lo (b : Bx) (i : Nat) : Bx :=
  cond (Nat.beq i 0) ⟨isub b.c0 (Int.ofNat (Nat.div b.h0 2)), b.c1, b.c2, Nat.div b.h0 2, b.h1, b.h2⟩
    (cond (Nat.beq i 1) ⟨b.c0, isub b.c1 (Int.ofNat (Nat.div b.h1 2)), b.c2, b.h0, Nat.div b.h1 2, b.h2⟩
      ⟨b.c0, b.c1, isub b.c2 (Int.ofNat (Nat.div b.h2 2)), b.h0, b.h1, Nat.div b.h2 2⟩)
def Bx.up (b : Bx) (i : Nat) : Bx :=
  cond (Nat.beq i 0) ⟨iadd b.c0 (Int.ofNat (Nat.div b.h0 2)), b.c1, b.c2, Nat.div b.h0 2, b.h1, b.h2⟩
    (cond (Nat.beq i 1) ⟨b.c0, iadd b.c1 (Int.ofNat (Nat.div b.h1 2)), b.c2, b.h0, Nat.div b.h1 2, b.h2⟩
      ⟨b.c0, b.c1, iadd b.c2 (Int.ofNat (Nat.div b.h2 2)), b.h0, b.h1, Nat.div b.h2 2⟩)
def Bx.ev (b : Bx) (i : Nat) : Bool :=
  Nat.beq (Nat.mod (cond (Nat.beq i 0) b.h0 (cond (Nat.beq i 1) b.h1 b.h2)) 2) 0

/-- a leaf of a tree: only the modes 0 to 5 -/
def lf1 (rel md : Nat) (b : Bx) : Bool := and (Nat.ble md 5) (leaf1 rel md (RM.var 0 b.c0 b.h0) (RM.var 1 b.c1 b.h1) (RM.var 2 b.c2 b.h2))
def lfC (ch ep : Bool) (rel md : Nat) (b : Bx) : Bool := and (Nat.ble md 5) (leafC ch ep rel md (RM.var 0 b.c0 b.h0) (RM.var 1 b.c1 b.h1) (RM.var 2 b.c2 b.h2))

/-- a tree of boxes: the code `x` is read digit by digit in base 16, `0 .. 7` a leaf with this mode, `8 + i` a cut in the direction `i`, first the lower half.
Result: the rest of the code, or nothing if a test fails -/
def run (lf : Nat → Bx → Bool) (n : Nat) : Nat → Bx → Option Nat :=
  Nat.rec (motive := fun _ => Nat → Bx → Option Nat) (fun _ _ => none)
    (fun _ go x b =>
      cond (Nat.blt (Nat.mod x 16) 8) (cond (lf (Nat.mod x 16) b) (some (Nat.div x 16)) none)
        (cond (Bx.ev b (Nat.sub (Nat.mod x 16) 8))
          (Option.bind (go (Nat.div x 16) (b.lo (Nat.sub (Nat.mod x 16) 8))) fun y => go y (b.up (Nat.sub (Nat.mod x 16) 8)))
          none)) n

def runOk (lf : Nat → Bx → Bool) (n x : Nat) (b : Bx) : Bool :=
  Option.elim (run lf n x b) false fun y => Nat.beq y 0

end KS

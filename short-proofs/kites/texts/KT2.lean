import KT
import KP2

set_option autoImplicit false

/-!
# KT2.lean: the tests at the isolated kites with `H = 0`

`spot rel sc`: at the end of the curve the sign of the cubic number `K0` of the full proof (relations 1, 2, 8), for the relation 7 the fourth case of `OO50K` or the four signs
that contradict the order four condition. `sc` is a positive constant that only sets the size of the numbers. `lfS`: the modes 0 to 6 of `lf1`, mode 7 = mode 6 and `spot`.
Definitions only, core Lean.
-/

noncomputable section

namespace KS

open PTM PT

section generic

variable {α β : Type} (A : Num α β)

/-- the forcing `(Re b0, Im b0, b2, b3)` of the relations 1, 2, 7, 8, times `n^3` -/
def f0r (rel : Nat) (w : SPw α) : α := cond (or (Nat.beq rel 1) (Nat.beq rel 2)) w.cr w.ci
def f0i (rel : Nat) (w : SPw α) : α := cond (or (Nat.beq rel 1) (Nat.beq rel 2)) w.ci (A.neg w.cr)
def f2 (rel : Nat) (w : SPw α) : α := cond (or (Nat.beq rel 1) (Nat.beq rel 8)) w.c2 (A.neg w.c2)
def f3 (rel : Nat) (w : SPw α) : α := cond (or (Nat.beq rel 7) (Nat.beq rel 8)) w.c3 (A.neg w.c3)

/-- the fourth case of `OO50K` -/
def alt4 (k : SKit α) (f : SPrF α) (a : SPrM α) (n : SFr α) (e : SSo α) (q : SCu α) (c : SAc7 α) : β :=
  bnd (a4 A k f a n e q c) fun y => A.band (A.ng q.Th) (A.band (A.pos y.cm) (A.band (A.pos y.E1) (A.band (A.pos y.F) (A.pos y.E2))))
/-- all four terms of the order four condition have one sign (`la < 0`) -/
def four (cr ci c2 c3 : α) (k : SKit α) (l : SKitE α) (f : SPrF α) (j : SPrK α) (a : SPrM α) (g : SForm α) (n : SFr α) (e : SSo α) (d : SDi α) (q : SCu α) : β :=
  bnd (ra A j n d) fun t => bnd (se A cr ci c2 c3 k f j a n e d t q) fun b => bnd (li A b.f2 b.f3 b.f0 b.g2 b.g3 k l f j a g n d) fun y =>
  bnd (di A y.e01 y.r2 y.j2 y.r3 y.j3 k l f j a n) fun h => bnd (ra A j n h) fun yr => bnd (t4 A cr ci c2 c3 k f j a n e q d t b h yr) fun o =>
  A.band (A.ng o.t1) (A.band (A.ng o.t2) (A.band (A.ng o.t3) (A.pos o.t4)))

def spot (rel : Nat) (sc : α) (k : SKit α) (l : SKitE α) (ta tb : α) : β :=
  bnd (prF A k) fun f => bnd (prK A k f) fun j => bnd (prM A k f j) fun a => bnd (prR A j a) fun r => bnd (form A k l f a) fun g => bnd (col A k l f j a g) fun c =>
  bnd (relT A rel a r) fun t3 => bnd (pw A a r t3) fun w => bnd (forc A rel k a w) fun x => bnd (fr A k f j a ta tb) fun n => bnd (so A sc k f j c x n) fun e =>
  bnd (di A e.e01 e.r2 e.j2 e.r3 e.j3 k l f j a n) fun d => bnd (cu A (f0r rel w) (f0i A rel w) (f2 A rel w) (f3 A rel w) k l f a r n e d) fun q =>
  A.band (A.ng e.la) (cond (or (Nat.beq rel 1) (Nat.beq rel 2)) (A.pos q.Th)
    (cond (Nat.beq rel 8) (bnd (ac8 A k j a r n w t3) fun v => A.band (A.ng q.Th) (A.band (A.pos v.At) (A.ng v.Ct)))
      (bnd (ac7 A k j a r n w t3) fun v => A.band (A.ng v.At) (A.band (A.ng v.Ct)
        (A.bor (alt4 A k f a n e q v) (four A (f0r rel w) (f0i A rel w) (f2 A rel w) (f3 A rel w) k l f j a g n e d q))))))

end generic

/-- chart 1 at a kite with `H = 0`: all tests of mode 6 and `spot` with `sc = m / 2^s` -/
def leafS (rel : Nat) (m : Int) (s : Nat) (T a b : RM) : Bool :=
  and (leaf1 rel 6 T a b) (bnd (RM.mul T T) fun s1 => bnd (body numRM s1 a) fun x => bnd (body numRM s1 b) fun y => bnd (chA numRM s1 a b x y) fun c =>
    bnd (kit1 numRM T s1 x y c) fun k => bnd (kitE1 numRM x y a b) fun l => spot numRM rel (RM.num m s) k l a b)

def lfS (rel : Nat) (m : Int) (s : Nat) (md : Nat) (b : Bx) : Bool :=
  cond (Nat.beq md 7) (leafS rel m s (RM.var 0 b.c0 b.h0) (RM.var 1 b.c1 b.h1) (RM.var 2 b.c2 b.h2)) (lf1 rel md b)

end KS

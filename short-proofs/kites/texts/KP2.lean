import KP

set_option autoImplicit false

/-!
# KP2.lean (written by a program): the programs at the isolated kites with `H = 0`

The first solution of the linearized core in the frame, the cubic number `K0`, the second solution and the four numbers of the order four condition.
-/

noncomputable section

namespace KS

structure SFr (α : Type) where
  (th ip ip2 ip4 ip5 ip8 ga ga2 ga4 ga8 t3 eta : α)
  (W2 W3 i2 i3 iz2 aa2 aa3 p2r p2i p3r p3i K23 : α)
  (iE t2 t3_ : α)

def fr {α β : Type} (O : Num α β) (k : SKit α) (f : SPrF α) (j : SPrK α) (a : SPrM α) (ta : α) (tb : α) : SFr α :=
  bnd (O.root 1 (O.num 3 0)) fun th =>
  bnd (O.smul 2 (O.mul k.ka f.iq)) fun ip =>
  bnd (O.mul ip ip) fun ip2 =>
  bnd (O.mul ip2 ip2) fun ip4 =>
  bnd (O.mul ip4 ip) fun ip5 =>
  bnd (O.mul ip4 ip4) fun ip8 =>
  bnd (O.mul f.nu k.d) fun ga =>
  bnd (O.mul ga ga) fun ga2 =>
  bnd (O.mul ga2 ga2) fun ga4 =>
  bnd (O.mul ga4 ga4) fun ga8 =>
  bnd (O.nrm (O.add (O.root 1 f.g3) (O.num (-1) 0))) fun t3 =>
  bnd (O.nrm (O.sub j.A j.xi)) fun eta =>
  bnd (O.nrm (O.sub (O.mul eta k.B2) k.T)) fun W2 =>
  bnd (O.nrm (O.sub (O.mul eta k.B3) k.T)) fun W3 =>
  bnd (O.root 1 (O.mul j.rt k.B2)) fun i2 =>
  bnd (O.root 1 (O.mul j.rt k.B3)) fun i3 =>
  bnd (O.root 1 a.z2) fun iz2 =>
  bnd (O.mul k.a2 k.a2) fun aa2 =>
  bnd (O.mul k.a3 k.a3) fun aa3 =>
  bnd (O.mul aa2 (O.nrm (O.sub (O.num 1 0) (O.mul k.s (O.mul ta ta))))) fun p2r =>
  bnd (O.smul 2 (O.mul aa2 (O.mul k.T ta))) fun p2i =>
  bnd (O.mul aa3 (O.nrm (O.sub (O.num 1 0) (O.mul k.s (O.mul tb tb))))) fun p3r =>
  bnd (O.smul 2 (O.mul aa3 (O.mul k.T tb))) fun p3i =>
  bnd (O.smul 2 (O.mul f.K th)) fun K23 =>
  bnd (O.root 1 k.E) fun iE =>
  bnd (O.nrm ta) fun t2 =>
  bnd (O.nrm tb) fun t3_ =>
  ⟨th, ip, ip2, ip4, ip5, ip8, ga, ga2, ga4, ga8, t3, eta, W2, W3, i2, i3, iz2, aa2, aa3, p2r, p2i, p3r, p3i, K23, iE, t2, t3_⟩

structure SSo (α : Type) where
  (A B c4 c5 C0 C1 C2 tE e01 uB vB r2 : α)
  (j2 r3 j3 e23 la : α)

def so {α β : Type} (O : Num α β) (sc : α) (k : SKit α) (f : SPrF α) (j : SPrK α) (c : SCol α) (x : SPhi α) (n : SFr α) : SSo α :=
  bnd (O.mul sc x.a_) fun A =>
  bnd (O.mul sc x.b_) fun B =>
  bnd (O.mul A c.wD) fun c4 =>
  bnd (O.mul B c.wD) fun c5 =>
  bnd (O.neg (O.mul k.T (O.nrm (O.add (O.mul A c.d0) (O.mul B c.e0))))) fun C0 =>
  bnd (O.neg (O.mul k.T (O.nrm (O.add (O.mul A c.d1) (O.mul B c.e1))))) fun C1 =>
  bnd (O.nrm (O.sub (O.neg (O.mul A c.d2)) (O.mul B c.e2))) fun C2 =>
  bnd (O.mul f.t0 n.iE) fun tE =>
  bnd (O.nrm (O.add (O.add (O.add (O.add (O.mul C0 (O.mul tE (O.nrm (O.sub (O.num 1 0) k.s)))) (O.mul C1 (O.mul f.t0 (O.nrm (O.add k.B2 k.B3))))) (O.smul 2 (O.mul C2 (O.mul tE k.T)))) (O.mul c4 c.f2)) (O.mul c5 c.f3))) fun e01 =>
  bnd (O.mul k.u k.B3) fun uB =>
  bnd (O.mul k.v k.B2) fun vB =>
  bnd (O.nrm (O.add (O.add (O.add (O.mul C0 k.u) (O.mul C1 uB)) c4) (O.mul c5 c.r3))) fun r2 =>
  bnd (O.nrm (O.add (O.sub (O.add (O.mul C1 (O.mul uB k.T)) (O.mul C2 k.u)) (O.mul c4 j.x2)) (O.mul c5 c.j3))) fun j2 =>
  bnd (O.nrm (O.add (O.mul C0 k.v) (O.mul C1 vB))) fun r3 =>
  bnd (O.nrm (O.add (O.mul C1 (O.mul vB k.T)) (O.mul C2 k.v))) fun j3 =>
  bnd (O.mul C0 n.t3) fun e23 =>
  bnd (O.smul 2 (O.mul (O.mul (O.mul sc j.rt) (O.mul k.B2 k.B3)) c.wD)) fun la =>
  ⟨A, B, c4, c5, C0, C1, C2, tE, e01, uB, vB, r2, j2, r3, j3, e23, la⟩

structure SDi (α : Type) where
  (s01 TL2 TL3 S2 U2 S3 U3 aT bT q a_ b_ : α)
  (q1 a1 b1 : α)

def di {α β : Type} (O : Num α β) (e01 : α) (r2 : α) (j2 : α) (r3 : α) (j3 : α) (k : SKit α) (l : SKitE α) (f : SPrF α) (j : SPrK α) (a : SPrM α) (n : SFr α) : SDi α :=
  bnd (O.neg (O.mul (O.mul (O.mul f.K e01) n.ip5) (O.mul (O.num 1 1) n.th))) fun s01 =>
  bnd (O.mul k.T l.L2) fun TL2 =>
  bnd (O.mul k.T l.L3) fun TL3 =>
  bnd (O.mul n.K23 (O.nrm (O.sub (O.mul r2 l.R2) (O.mul j2 TL2)))) fun S2 =>
  bnd (O.mul n.K23 (O.nrm (O.add (O.mul r2 TL2) (O.mul j2 l.R2)))) fun U2 =>
  bnd (O.mul n.K23 (O.nrm (O.sub (O.mul r3 l.R3) (O.mul j3 TL3)))) fun S3 =>
  bnd (O.mul n.K23 (O.nrm (O.add (O.mul r3 TL3) (O.mul j3 l.R3)))) fun U3 =>
  bnd (O.mul n.i2 (O.nrm (O.add (O.add (O.mul j.x2 U2) S2) (O.mul s01 (O.add (O.num 1 0) (O.mul j.x2 j.x2)))))) fun aT =>
  bnd (O.mul n.i3 (O.nrm (O.add (O.add (O.mul j.x3 U3) S3) (O.mul s01 (O.add (O.num 1 0) (O.mul j.x3 j.x3)))))) fun bT =>
  bnd (O.mul n.iz2 (O.nrm (O.sub (O.mul (O.add (O.num 2 0) a.n) aT) (O.mul a.n bT)))) fun q =>
  bnd (O.nrm (O.sub aT (O.mul j.x2 q))) fun a_ =>
  bnd (O.nrm (O.sub bT (O.mul j.x3 q))) fun b_ =>
  bnd (O.nrm (O.sub s01 q)) fun q1 =>
  bnd (O.nrm (O.add (O.sub (O.add U2 (O.mul j.x2 s01)) aT) (O.mul n.W2 q))) fun a1 =>
  bnd (O.nrm (O.add (O.sub (O.add U3 (O.mul j.x3 s01)) bT) (O.mul n.W3 q))) fun b1 =>
  ⟨s01, TL2, TL3, S2, U2, S3, U3, aT, bT, q, a_, b_, q1, a1, b1⟩

structure SCu (α : Type) where
  (g2r g2i g3r g3i h2r h2i h3r h3i c01 c23 A w2r : α)
  (w2i w3r w3i B yr yi zr zi dd L Th : α)

def cu {α β : Type} (O : Num α β) (cr : α) (ci : α) (c2 : α) (c3 : α) (k : SKit α) (l : SKitE α) (f : SPrF α) (a : SPrM α) (r : SPrR α) (n : SFr α) (e : SSo α) (d : SDi α) : SCu α :=
  bnd (O.nrm (O.sub (O.mul e.r2 l.R2) (O.mul e.j2 d.TL2))) fun g2r =>
  bnd (O.nrm (O.add (O.mul e.r2 d.TL2) (O.mul e.j2 l.R2))) fun g2i =>
  bnd (O.nrm (O.sub (O.mul e.r3 l.R3) (O.mul e.j3 d.TL3))) fun g3r =>
  bnd (O.nrm (O.add (O.mul e.r3 d.TL3) (O.mul e.j3 l.R3))) fun g3i =>
  bnd (O.nrm (O.sub (O.mul (O.nrm (O.sub (O.mul g2r g2r) (O.mul g2i g2i))) (O.nrm (O.sub (O.mul e.r2 n.p2r) (O.mul e.j2 n.p2i)))) (O.mul (O.nrm (O.add (O.mul g2r g2i) (O.mul g2i g2r))) (O.nrm (O.add (O.mul e.r2 n.p2i) (O.mul e.j2 n.p2r)))))) fun h2r =>
  bnd (O.nrm (O.add (O.mul (O.nrm (O.sub (O.mul g2r g2r) (O.mul g2i g2i))) (O.nrm (O.add (O.mul e.r2 n.p2i) (O.mul e.j2 n.p2r)))) (O.mul (O.nrm (O.add (O.mul g2r g2i) (O.mul g2i g2r))) (O.nrm (O.sub (O.mul e.r2 n.p2r) (O.mul e.j2 n.p2i)))))) fun h2i =>
  bnd (O.nrm (O.sub (O.mul (O.nrm (O.sub (O.mul g3r g3r) (O.mul g3i g3i))) (O.nrm (O.sub (O.mul e.r3 n.p3r) (O.mul e.j3 n.p3i)))) (O.mul (O.nrm (O.add (O.mul g3r g3i) (O.mul g3i g3r))) (O.nrm (O.add (O.mul e.r3 n.p3i) (O.mul e.j3 n.p3r)))))) fun h3r =>
  bnd (O.nrm (O.add (O.mul (O.nrm (O.sub (O.mul g3r g3r) (O.mul g3i g3i))) (O.nrm (O.add (O.mul e.r3 n.p3i) (O.mul e.j3 n.p3r)))) (O.mul (O.nrm (O.add (O.mul g3r g3i) (O.mul g3i g3r))) (O.nrm (O.sub (O.mul e.r3 n.p3r) (O.mul e.j3 n.p3i)))))) fun h3i =>
  bnd (O.mul (O.mul e.e01 e.e01) (O.mul e.e01 n.ip8)) fun c01 =>
  bnd (O.mul (O.mul e.e23 e.e23) (O.mul e.e23 n.ga8)) fun c23 =>
  bnd (O.nrm (O.add (O.add (O.add c01 (O.smul 2 (O.mul a.m h2r))) (O.smul 2 (O.mul a.n h3r))) (O.mul (O.mul a.m a.n) c23))) fun A =>
  bnd (O.nrm (O.sub (O.mul d.a_ d.a1) (O.mul d.q d.q1))) fun w2r =>
  bnd (O.nrm (O.add (O.mul d.a_ d.q1) (O.mul d.q d.a1))) fun w2i =>
  bnd (O.nrm (O.sub (O.mul d.b_ d.b1) (O.mul d.q d.q1))) fun w3r =>
  bnd (O.nrm (O.add (O.mul d.b_ d.q1) (O.mul d.q d.b1))) fun w3i =>
  bnd (O.nrm (O.add (O.add (O.add (O.smul (-4) (O.mul e.e01 (O.mul d.q d.q1))) (O.smul 2 (O.mul a.m (O.nrm (O.sub (O.mul e.r2 w2r) (O.mul e.j2 w2i)))))) (O.smul 2 (O.mul a.n (O.nrm (O.sub (O.mul e.r3 w3r) (O.mul e.j3 w3i)))))) (O.mul (O.mul a.m a.n) (O.mul e.e23 (O.mul (O.nrm (O.sub d.b_ d.a_)) (O.nrm (O.sub d.b1 d.a1))))))) fun B =>
  bnd (O.mul (O.num 1 2) (O.nrm (O.sub (O.mul r.R r.R) (O.mul r.J r.J)))) fun yr =>
  bnd (O.neg (O.mul (O.num 1 1) (O.mul r.R r.J))) fun yi =>
  bnd (O.nrm (O.sub (O.mul yr (O.nrm (O.sub (O.mul d.a_ d.a_) (O.mul d.q d.q)))) (O.mul yi (O.nrm (O.add (O.mul d.a_ d.q) (O.mul d.q d.a_)))))) fun zr =>
  bnd (O.nrm (O.add (O.mul yr (O.nrm (O.add (O.mul d.a_ d.q) (O.mul d.q d.a_)))) (O.mul yi (O.nrm (O.sub (O.mul d.a_ d.a_) (O.mul d.q d.q)))))) fun zi =>
  bnd (O.nrm (O.sub d.a_ d.b_)) fun dd =>
  bnd (O.nrm (O.add (O.smul 2 (O.nrm (O.sub (O.mul cr zr) (O.mul ci zi)))) (O.mul (O.mul a.n c3) (O.mul (O.mul dd dd) (O.root 1 a.z3))))) fun L =>
  bnd (O.nrm (O.add (O.add (O.smul (-10) (O.mul f.K A)) (O.smul (-54) B)) (O.smul 81 (O.mul (O.num 1 1) (O.mul (O.mul a.M a.M) (O.mul e.la L)))))) fun Th =>
  ⟨g2r, g2i, g3r, g3i, h2r, h2i, h3r, h3i, c01, c23, A, w2r, w2i, w3r, w3i, B, yr, yi, zr, zi, dd, L, Th⟩

structure SRa (α : Type) where
  (nx2 nx3 nW2 nW3 r2r r2i s2r s2i r3r r3i s3r s3i : α)
  (r1 s1 r4 s4 : α)

def ra {α β : Type} (O : Num α β) (j : SPrK α) (n : SFr α) (d : SDi α) : SRa α :=
  bnd (O.root 1 (O.add (O.num 1 0) (O.mul j.x2 j.x2))) fun nx2 =>
  bnd (O.root 1 (O.add (O.num 1 0) (O.mul j.x3 j.x3))) fun nx3 =>
  bnd (O.root 1 (O.add (O.num 1 0) (O.mul n.W2 n.W2))) fun nW2 =>
  bnd (O.root 1 (O.add (O.num 1 0) (O.mul n.W3 n.W3))) fun nW3 =>
  bnd (O.mul nx2 (O.nrm (O.sub d.q (O.mul j.x2 d.a_)))) fun r2r =>
  bnd (O.neg (O.mul nx2 (O.add d.a_ (O.mul j.x2 d.q)))) fun r2i =>
  bnd (O.mul nW2 (O.nrm (O.sub d.q1 (O.mul n.W2 d.a1)))) fun s2r =>
  bnd (O.neg (O.mul nW2 (O.add d.a1 (O.mul n.W2 d.q1)))) fun s2i =>
  bnd (O.mul nx3 (O.nrm (O.sub d.q (O.mul j.x3 d.b_)))) fun r3r =>
  bnd (O.neg (O.mul nx3 (O.add d.b_ (O.mul j.x3 d.q)))) fun r3i =>
  bnd (O.mul nW3 (O.nrm (O.sub d.q1 (O.mul n.W3 d.b1)))) fun s3r =>
  bnd (O.neg (O.mul nW3 (O.add d.b1 (O.mul n.W3 d.q1)))) fun s3i =>
  bnd d.q fun r1 =>
  bnd d.q1 fun s1 =>
  bnd (O.mul (O.nrm (O.sub d.b_ d.a_)) (O.root 1 (O.nrm (O.sub j.x2 j.x3)))) fun r4 =>
  bnd (O.mul (O.nrm (O.sub d.b1 d.a1)) (O.root 1 (O.nrm (O.sub n.W2 n.W3)))) fun s4 =>
  ⟨nx2, nx3, nW2, nW3, r2r, r2i, s2r, s2i, r3r, r3i, s3r, s3i, r1, s1, r4, s4⟩

structure SSe (α : Type) where
  (u2r u2i u3r u3i G2r G2i G3r G3i H2r H2i H3r H3i : α)
  (g33 G4 H4 p3 H1 g2 g3 b0r b0i LM b3 sb : α)
  (LM12 Sf f2 f3 f0 : α)

def se {α β : Type} (O : Num α β) (cr : α) (ci : α) (c2 : α) (c3 : α) (k : SKit α) (f : SPrF α) (j : SPrK α) (a : SPrM α) (n : SFr α) (e : SSo α) (d : SDi α) (t : SRa α) (z : SCu α) : SSe α :=
  bnd (O.nrm (O.sub (O.mul n.p2r k.a2) (O.mul n.p2i (O.mul k.a2 (O.mul k.T n.t2))))) fun u2r =>
  bnd (O.nrm (O.add (O.mul n.p2r (O.mul k.a2 (O.mul k.T n.t2))) (O.mul n.p2i k.a2))) fun u2i =>
  bnd (O.nrm (O.sub (O.mul n.p3r k.a3) (O.mul n.p3i (O.mul k.a3 (O.mul k.T n.t3_))))) fun u3r =>
  bnd (O.nrm (O.add (O.mul n.p3r (O.mul k.a3 (O.mul k.T n.t3_))) (O.mul n.p3i k.a3))) fun u3i =>
  bnd (O.nrm (O.sub (O.mul u2r (O.nrm (O.sub (O.mul (O.neg j.x2) (O.nrm (O.add (O.add (O.smul 3 (O.nrm (O.sub (O.mul t.r2r t.r2r) (O.mul t.r2i t.r2i)))) (O.smul 6 (O.nrm (O.sub (O.mul t.r2r t.s2r) (O.mul t.r2i t.s2i))))) (O.smul 15 (O.nrm (O.sub (O.mul t.s2r t.s2r) (O.mul t.s2i t.s2i))))))) (O.mul (O.num 1 0) (O.nrm (O.add (O.add (O.smul 3 (O.nrm (O.add (O.mul t.r2r t.r2i) (O.mul t.r2i t.r2r)))) (O.smul 6 (O.nrm (O.add (O.mul t.r2r t.s2i) (O.mul t.r2i t.s2r))))) (O.smul 15 (O.nrm (O.add (O.mul t.s2r t.s2i) (O.mul t.s2i t.s2r)))))))))) (O.mul u2i (O.nrm (O.add (O.mul (O.neg j.x2) (O.nrm (O.add (O.add (O.smul 3 (O.nrm (O.add (O.mul t.r2r t.r2i) (O.mul t.r2i t.r2r)))) (O.smul 6 (O.nrm (O.add (O.mul t.r2r t.s2i) (O.mul t.r2i t.s2r))))) (O.smul 15 (O.nrm (O.add (O.mul t.s2r t.s2i) (O.mul t.s2i t.s2r))))))) (O.mul (O.num 1 0) (O.nrm (O.add (O.add (O.smul 3 (O.nrm (O.sub (O.mul t.r2r t.r2r) (O.mul t.r2i t.r2i)))) (O.smul 6 (O.nrm (O.sub (O.mul t.r2r t.s2r) (O.mul t.r2i t.s2i))))) (O.smul 15 (O.nrm (O.sub (O.mul t.s2r t.s2r) (O.mul t.s2i t.s2i)))))))))))) fun G2r =>
  bnd (O.nrm (O.add (O.mul u2r (O.nrm (O.add (O.mul (O.neg j.x2) (O.nrm (O.add (O.add (O.smul 3 (O.nrm (O.add (O.mul t.r2r t.r2i) (O.mul t.r2i t.r2r)))) (O.smul 6 (O.nrm (O.add (O.mul t.r2r t.s2i) (O.mul t.r2i t.s2r))))) (O.smul 15 (O.nrm (O.add (O.mul t.s2r t.s2i) (O.mul t.s2i t.s2r))))))) (O.mul (O.num 1 0) (O.nrm (O.add (O.add (O.smul 3 (O.nrm (O.sub (O.mul t.r2r t.r2r) (O.mul t.r2i t.r2i)))) (O.smul 6 (O.nrm (O.sub (O.mul t.r2r t.s2r) (O.mul t.r2i t.s2i))))) (O.smul 15 (O.nrm (O.sub (O.mul t.s2r t.s2r) (O.mul t.s2i t.s2i)))))))))) (O.mul u2i (O.nrm (O.sub (O.mul (O.neg j.x2) (O.nrm (O.add (O.add (O.smul 3 (O.nrm (O.sub (O.mul t.r2r t.r2r) (O.mul t.r2i t.r2i)))) (O.smul 6 (O.nrm (O.sub (O.mul t.r2r t.s2r) (O.mul t.r2i t.s2i))))) (O.smul 15 (O.nrm (O.sub (O.mul t.s2r t.s2r) (O.mul t.s2i t.s2i))))))) (O.mul (O.num 1 0) (O.nrm (O.add (O.add (O.smul 3 (O.nrm (O.add (O.mul t.r2r t.r2i) (O.mul t.r2i t.r2r)))) (O.smul 6 (O.nrm (O.add (O.mul t.r2r t.s2i) (O.mul t.r2i t.s2r))))) (O.smul 15 (O.nrm (O.add (O.mul t.s2r t.s2i) (O.mul t.s2i t.s2r)))))))))))) fun G2i =>
  bnd (O.nrm (O.sub (O.mul u3r (O.nrm (O.sub (O.mul (O.neg j.x3) (O.nrm (O.add (O.add (O.smul 3 (O.nrm (O.sub (O.mul t.r3r t.r3r) (O.mul t.r3i t.r3i)))) (O.smul 6 (O.nrm (O.sub (O.mul t.r3r t.s3r) (O.mul t.r3i t.s3i))))) (O.smul 15 (O.nrm (O.sub (O.mul t.s3r t.s3r) (O.mul t.s3i t.s3i))))))) (O.mul (O.num 1 0) (O.nrm (O.add (O.add (O.smul 3 (O.nrm (O.add (O.mul t.r3r t.r3i) (O.mul t.r3i t.r3r)))) (O.smul 6 (O.nrm (O.add (O.mul t.r3r t.s3i) (O.mul t.r3i t.s3r))))) (O.smul 15 (O.nrm (O.add (O.mul t.s3r t.s3i) (O.mul t.s3i t.s3r)))))))))) (O.mul u3i (O.nrm (O.add (O.mul (O.neg j.x3) (O.nrm (O.add (O.add (O.smul 3 (O.nrm (O.add (O.mul t.r3r t.r3i) (O.mul t.r3i t.r3r)))) (O.smul 6 (O.nrm (O.add (O.mul t.r3r t.s3i) (O.mul t.r3i t.s3r))))) (O.smul 15 (O.nrm (O.add (O.mul t.s3r t.s3i) (O.mul t.s3i t.s3r))))))) (O.mul (O.num 1 0) (O.nrm (O.add (O.add (O.smul 3 (O.nrm (O.sub (O.mul t.r3r t.r3r) (O.mul t.r3i t.r3i)))) (O.smul 6 (O.nrm (O.sub (O.mul t.r3r t.s3r) (O.mul t.r3i t.s3i))))) (O.smul 15 (O.nrm (O.sub (O.mul t.s3r t.s3r) (O.mul t.s3i t.s3i)))))))))))) fun G3r =>
  bnd (O.nrm (O.add (O.mul u3r (O.nrm (O.add (O.mul (O.neg j.x3) (O.nrm (O.add (O.add (O.smul 3 (O.nrm (O.add (O.mul t.r3r t.r3i) (O.mul t.r3i t.r3r)))) (O.smul 6 (O.nrm (O.add (O.mul t.r3r t.s3i) (O.mul t.r3i t.s3r))))) (O.smul 15 (O.nrm (O.add (O.mul t.s3r t.s3i) (O.mul t.s3i t.s3r))))))) (O.mul (O.num 1 0) (O.nrm (O.add (O.add (O.smul 3 (O.nrm (O.sub (O.mul t.r3r t.r3r) (O.mul t.r3i t.r3i)))) (O.smul 6 (O.nrm (O.sub (O.mul t.r3r t.s3r) (O.mul t.r3i t.s3i))))) (O.smul 15 (O.nrm (O.sub (O.mul t.s3r t.s3r) (O.mul t.s3i t.s3i)))))))))) (O.mul u3i (O.nrm (O.sub (O.mul (O.neg j.x3) (O.nrm (O.add (O.add (O.smul 3 (O.nrm (O.sub (O.mul t.r3r t.r3r) (O.mul t.r3i t.r3i)))) (O.smul 6 (O.nrm (O.sub (O.mul t.r3r t.s3r) (O.mul t.r3i t.s3i))))) (O.smul 15 (O.nrm (O.sub (O.mul t.s3r t.s3r) (O.mul t.s3i t.s3i))))))) (O.mul (O.num 1 0) (O.nrm (O.add (O.add (O.smul 3 (O.nrm (O.add (O.mul t.r3r t.r3i) (O.mul t.r3i t.r3r)))) (O.smul 6 (O.nrm (O.add (O.mul t.r3r t.s3i) (O.mul t.r3i t.s3r))))) (O.smul 15 (O.nrm (O.add (O.mul t.s3r t.s3i) (O.mul t.s3i t.s3r)))))))))))) fun G3i =>
  bnd (O.nrm (O.sub (O.mul u2r (O.nrm (O.sub (O.mul (O.neg n.W2) (O.nrm (O.add (O.add (O.smul 15 (O.nrm (O.sub (O.mul t.r2r t.r2r) (O.mul t.r2i t.r2i)))) (O.smul 6 (O.nrm (O.sub (O.mul t.r2r t.s2r) (O.mul t.r2i t.s2i))))) (O.smul 3 (O.nrm (O.sub (O.mul t.s2r t.s2r) (O.mul t.s2i t.s2i))))))) (O.mul (O.num 1 0) (O.nrm (O.add (O.add (O.smul 15 (O.nrm (O.add (O.mul t.r2r t.r2i) (O.mul t.r2i t.r2r)))) (O.smul 6 (O.nrm (O.add (O.mul t.r2r t.s2i) (O.mul t.r2i t.s2r))))) (O.smul 3 (O.nrm (O.add (O.mul t.s2r t.s2i) (O.mul t.s2i t.s2r)))))))))) (O.mul u2i (O.nrm (O.add (O.mul (O.neg n.W2) (O.nrm (O.add (O.add (O.smul 15 (O.nrm (O.add (O.mul t.r2r t.r2i) (O.mul t.r2i t.r2r)))) (O.smul 6 (O.nrm (O.add (O.mul t.r2r t.s2i) (O.mul t.r2i t.s2r))))) (O.smul 3 (O.nrm (O.add (O.mul t.s2r t.s2i) (O.mul t.s2i t.s2r))))))) (O.mul (O.num 1 0) (O.nrm (O.add (O.add (O.smul 15 (O.nrm (O.sub (O.mul t.r2r t.r2r) (O.mul t.r2i t.r2i)))) (O.smul 6 (O.nrm (O.sub (O.mul t.r2r t.s2r) (O.mul t.r2i t.s2i))))) (O.smul 3 (O.nrm (O.sub (O.mul t.s2r t.s2r) (O.mul t.s2i t.s2i)))))))))))) fun H2r =>
  bnd (O.nrm (O.add (O.mul u2r (O.nrm (O.add (O.mul (O.neg n.W2) (O.nrm (O.add (O.add (O.smul 15 (O.nrm (O.add (O.mul t.r2r t.r2i) (O.mul t.r2i t.r2r)))) (O.smul 6 (O.nrm (O.add (O.mul t.r2r t.s2i) (O.mul t.r2i t.s2r))))) (O.smul 3 (O.nrm (O.add (O.mul t.s2r t.s2i) (O.mul t.s2i t.s2r))))))) (O.mul (O.num 1 0) (O.nrm (O.add (O.add (O.smul 15 (O.nrm (O.sub (O.mul t.r2r t.r2r) (O.mul t.r2i t.r2i)))) (O.smul 6 (O.nrm (O.sub (O.mul t.r2r t.s2r) (O.mul t.r2i t.s2i))))) (O.smul 3 (O.nrm (O.sub (O.mul t.s2r t.s2r) (O.mul t.s2i t.s2i)))))))))) (O.mul u2i (O.nrm (O.sub (O.mul (O.neg n.W2) (O.nrm (O.add (O.add (O.smul 15 (O.nrm (O.sub (O.mul t.r2r t.r2r) (O.mul t.r2i t.r2i)))) (O.smul 6 (O.nrm (O.sub (O.mul t.r2r t.s2r) (O.mul t.r2i t.s2i))))) (O.smul 3 (O.nrm (O.sub (O.mul t.s2r t.s2r) (O.mul t.s2i t.s2i))))))) (O.mul (O.num 1 0) (O.nrm (O.add (O.add (O.smul 15 (O.nrm (O.add (O.mul t.r2r t.r2i) (O.mul t.r2i t.r2r)))) (O.smul 6 (O.nrm (O.add (O.mul t.r2r t.s2i) (O.mul t.r2i t.s2r))))) (O.smul 3 (O.nrm (O.add (O.mul t.s2r t.s2i) (O.mul t.s2i t.s2r)))))))))))) fun H2i =>
  bnd (O.nrm (O.sub (O.mul u3r (O.nrm (O.sub (O.mul (O.neg n.W3) (O.nrm (O.add (O.add (O.smul 15 (O.nrm (O.sub (O.mul t.r3r t.r3r) (O.mul t.r3i t.r3i)))) (O.smul 6 (O.nrm (O.sub (O.mul t.r3r t.s3r) (O.mul t.r3i t.s3i))))) (O.smul 3 (O.nrm (O.sub (O.mul t.s3r t.s3r) (O.mul t.s3i t.s3i))))))) (O.mul (O.num 1 0) (O.nrm (O.add (O.add (O.smul 15 (O.nrm (O.add (O.mul t.r3r t.r3i) (O.mul t.r3i t.r3r)))) (O.smul 6 (O.nrm (O.add (O.mul t.r3r t.s3i) (O.mul t.r3i t.s3r))))) (O.smul 3 (O.nrm (O.add (O.mul t.s3r t.s3i) (O.mul t.s3i t.s3r)))))))))) (O.mul u3i (O.nrm (O.add (O.mul (O.neg n.W3) (O.nrm (O.add (O.add (O.smul 15 (O.nrm (O.add (O.mul t.r3r t.r3i) (O.mul t.r3i t.r3r)))) (O.smul 6 (O.nrm (O.add (O.mul t.r3r t.s3i) (O.mul t.r3i t.s3r))))) (O.smul 3 (O.nrm (O.add (O.mul t.s3r t.s3i) (O.mul t.s3i t.s3r))))))) (O.mul (O.num 1 0) (O.nrm (O.add (O.add (O.smul 15 (O.nrm (O.sub (O.mul t.r3r t.r3r) (O.mul t.r3i t.r3i)))) (O.smul 6 (O.nrm (O.sub (O.mul t.r3r t.s3r) (O.mul t.r3i t.s3i))))) (O.smul 3 (O.nrm (O.sub (O.mul t.s3r t.s3r) (O.mul t.s3i t.s3i)))))))))))) fun H3r =>
  bnd (O.nrm (O.add (O.mul u3r (O.nrm (O.add (O.mul (O.neg n.W3) (O.nrm (O.add (O.add (O.smul 15 (O.nrm (O.add (O.mul t.r3r t.r3i) (O.mul t.r3i t.r3r)))) (O.smul 6 (O.nrm (O.add (O.mul t.r3r t.s3i) (O.mul t.r3i t.s3r))))) (O.smul 3 (O.nrm (O.add (O.mul t.s3r t.s3i) (O.mul t.s3i t.s3r))))))) (O.mul (O.num 1 0) (O.nrm (O.add (O.add (O.smul 15 (O.nrm (O.sub (O.mul t.r3r t.r3r) (O.mul t.r3i t.r3i)))) (O.smul 6 (O.nrm (O.sub (O.mul t.r3r t.s3r) (O.mul t.r3i t.s3i))))) (O.smul 3 (O.nrm (O.sub (O.mul t.s3r t.s3r) (O.mul t.s3i t.s3i)))))))))) (O.mul u3i (O.nrm (O.sub (O.mul (O.neg n.W3) (O.nrm (O.add (O.add (O.smul 15 (O.nrm (O.sub (O.mul t.r3r t.r3r) (O.mul t.r3i t.r3i)))) (O.smul 6 (O.nrm (O.sub (O.mul t.r3r t.s3r) (O.mul t.r3i t.s3i))))) (O.smul 3 (O.nrm (O.sub (O.mul t.s3r t.s3r) (O.mul t.s3i t.s3i))))))) (O.mul (O.num 1 0) (O.nrm (O.add (O.add (O.smul 15 (O.nrm (O.add (O.mul t.r3r t.r3i) (O.mul t.r3i t.r3r)))) (O.smul 6 (O.nrm (O.add (O.mul t.r3r t.s3i) (O.mul t.r3i t.s3r))))) (O.smul 3 (O.nrm (O.add (O.mul t.s3r t.s3i) (O.mul t.s3i t.s3r)))))))))))) fun H3i =>
  bnd (O.nrm (O.add n.t3 (O.num 1 0))) fun g33 =>
  bnd (O.mul g33 (O.mul (O.nrm (O.sub j.x2 j.x3)) (O.nrm (O.add (O.add (O.smul 3 (O.mul t.r4 t.r4)) (O.smul 6 (O.mul t.r4 t.s4))) (O.smul 15 (O.mul t.s4 t.s4)))))) fun G4 =>
  bnd (O.mul g33 (O.mul (O.nrm (O.sub n.W2 n.W3)) (O.nrm (O.add (O.add (O.smul 15 (O.mul t.r4 t.r4)) (O.smul 6 (O.mul t.r4 t.s4))) (O.smul 3 (O.mul t.s4 t.s4)))))) fun H4 =>
  bnd (O.nrm (O.add f.t0 (O.num 1 0))) fun p3 =>
  bnd (O.smul 2 (O.mul p3 (O.nrm (O.add (O.add (O.smul 15 (O.mul t.r1 t.r1)) (O.smul 6 (O.mul t.r1 t.s1))) (O.smul 3 (O.mul t.s1 t.s1)))))) fun H1 =>
  bnd (O.nrm (O.add (O.smul (-2) G2r) (O.mul a.n G4))) fun g2 =>
  bnd (O.nrm (O.sub (O.smul (-2) G3r) (O.mul a.m G4))) fun g3 =>
  bnd (O.nrm (O.sub (O.mul cr (O.nrm (O.sub (O.mul d.a_ z.yr) (O.mul d.q z.yi)))) (O.mul ci (O.nrm (O.add (O.mul d.a_ z.yi) (O.mul d.q z.yr)))))) fun b0r =>
  bnd (O.nrm (O.add (O.mul cr (O.nrm (O.add (O.mul d.a_ z.yi) (O.mul d.q z.yr)))) (O.mul ci (O.nrm (O.sub (O.mul d.a_ z.yr) (O.mul d.q z.yi)))))) fun b0i =>
  bnd (O.mul e.la a.M) fun LM =>
  bnd (O.mul (O.mul c3 z.dd) (O.root 1 a.z3)) fun b3 =>
  bnd (O.nrm (O.add (O.smul 2 b0r) (O.mul a.n b3))) fun sb =>
  bnd (O.smul 12 LM) fun LM12 =>
  bnd (O.neg (O.mul LM12 sb)) fun Sf =>
  bnd (O.nrm (O.sub (O.add (O.smul (-2) H2r) (O.mul a.n H4)) Sf)) fun f2 =>
  bnd (O.nrm (O.sub (O.sub (O.sub (O.smul (-2) H3r) (O.mul a.m H4)) (O.mul (O.mul a.M LM12) b3)) Sf)) fun f3 =>
  bnd (O.nrm (O.sub (O.add (O.add H1 (O.mul a.m H2i)) (O.mul a.n H3i)) (O.mul (O.mul a.M LM12) b0i))) fun f0 =>
  ⟨u2r, u2i, u3r, u3i, G2r, G2i, G3r, G3i, H2r, H2i, H3r, H3i, g33, G4, H4, p3, H1, g2, g3, b0r, b0i, LM, b3, sb, LM12, Sf, f2, f3, f0⟩

structure SLi (α : Type) where
  (c4 c5 c6 c7 u0 y1 y2 z2 y3 z3 S2 U2 : α)
  (S3 U3 A1 tE q0 q1 q2 iD C0 C1 C2 e01 : α)
  (uB vB r2 j2 r3 j3 : α)

def li {α β : Type} (O : Num α β) (f2 : α) (f3 : α) (f0 : α) (g2 : α) (g3 : α) (k : SKit α) (l : SKitE α) (f : SPrF α) (j : SPrK α) (a : SPrM α) (g : SForm α) (n : SFr α) (d : SDi α) : SLi α :=
  bnd (O.mul (O.num 1 1) (O.mul f2 n.i2)) fun c4 =>
  bnd (O.mul (O.num 1 1) (O.mul f3 n.i3)) fun c5 =>
  bnd (O.neg (O.mul (O.num 1 1) (O.mul g2 n.i2))) fun c6 =>
  bnd (O.neg (O.mul (O.num 1 1) (O.mul g3 n.i3))) fun c7 =>
  bnd (O.mul (O.num 1 2) (O.nrm (O.add (O.add (O.mul a.m (O.mul j.x2 f2)) (O.mul a.n (O.mul j.x3 f3))) (O.smul (-2) f0)))) fun u0 =>
  bnd (O.nrm (O.sub (O.sub u0 (O.mul (O.num 1 1) (O.mul a.m (O.nrm (O.add (O.mul (O.add (O.num 1 0) (O.mul j.x2 j.x2)) c4) (O.mul (O.add (O.num 1 0) (O.mul n.W2 n.W2)) c6)))))) (O.mul (O.num 1 1) (O.mul a.n (O.nrm (O.add (O.mul (O.add (O.num 1 0) (O.mul j.x3 j.x3)) c5) (O.mul (O.add (O.num 1 0) (O.mul n.W3 n.W3)) c7))))))) fun y1 =>
  bnd (O.nrm (O.add c4 c6)) fun y2 =>
  bnd (O.nrm (O.sub (O.neg (O.mul j.x2 c4)) (O.mul n.W2 c6))) fun z2 =>
  bnd (O.nrm (O.add c5 c7)) fun y3 =>
  bnd (O.nrm (O.sub (O.neg (O.mul j.x3 c5)) (O.mul n.W3 c7))) fun z3 =>
  bnd (O.nrm (O.sub (O.mul y2 l.R2) (O.mul z2 d.TL2))) fun S2 =>
  bnd (O.nrm (O.add (O.mul y2 d.TL2) (O.mul z2 l.R2))) fun U2 =>
  bnd (O.nrm (O.sub (O.mul y3 l.R3) (O.mul z3 d.TL3))) fun S3 =>
  bnd (O.nrm (O.add (O.mul y3 d.TL3) (O.mul z3 l.R3))) fun U3 =>
  bnd (O.mul n.ip5 y1) fun A1 =>
  bnd (O.mul f.t0 n.iE) fun tE =>
  bnd (O.nrm (O.add (O.add (O.mul A1 (O.mul tE (O.nrm (O.sub (O.num 1 0) k.s)))) (O.smul 2 (O.mul (O.mul a.m k.u) S2))) (O.smul 2 (O.mul (O.mul a.n k.v) S3)))) fun q0 =>
  bnd (O.nrm (O.add (O.add (O.mul A1 (O.mul f.t0 (O.nrm (O.add k.B2 k.B3)))) (O.smul 2 (O.mul (O.mul (O.mul a.m k.u) k.B3) (O.nrm (O.sub S2 (O.mul k.T U2)))))) (O.smul 2 (O.mul (O.mul (O.mul a.n k.v) k.B2) (O.nrm (O.sub S3 (O.mul k.T U3))))))) fun q1 =>
  bnd (O.mul (O.nrm (O.add (O.add (O.smul 2 (O.mul A1 (O.mul tE k.T))) (O.smul (-2) (O.mul (O.mul a.m k.u) U2))) (O.smul (-2) (O.mul (O.mul a.n k.v) U3)))) (O.root 1 k.T)) fun q2 =>
  bnd (O.root 1 (O.mul f.t0 g.Dh)) fun iD =>
  bnd (O.neg (O.mul iD (O.nrm (O.add (O.add (O.mul g.c11 q0) (O.mul g.c12 q1)) (O.mul g.c13 q2))))) fun C0 =>
  bnd (O.neg (O.mul iD (O.nrm (O.add (O.add (O.mul g.c12 q0) (O.mul g.c22 q1)) (O.mul g.c23 q2))))) fun C1 =>
  bnd (O.neg (O.mul (O.mul iD (O.nrm (O.add (O.add (O.mul g.c13 q0) (O.mul g.c23 q1)) (O.mul g.c33 q2)))) (O.root 1 k.T))) fun C2 =>
  bnd (O.nrm (O.add (O.add (O.add y1 (O.mul C0 (O.mul tE (O.nrm (O.sub (O.num 1 0) k.s))))) (O.mul C1 (O.mul f.t0 (O.nrm (O.add k.B2 k.B3))))) (O.smul 2 (O.mul C2 (O.mul tE k.T))))) fun e01 =>
  bnd (O.mul k.u k.B3) fun uB =>
  bnd (O.mul k.v k.B2) fun vB =>
  bnd (O.nrm (O.add (O.add y2 (O.mul C0 k.u)) (O.mul C1 uB))) fun r2 =>
  bnd (O.nrm (O.add (O.add z2 (O.mul C1 (O.mul uB k.T))) (O.mul C2 k.u))) fun j2 =>
  bnd (O.nrm (O.add (O.add y3 (O.mul C0 k.v)) (O.mul C1 vB))) fun r3 =>
  bnd (O.nrm (O.add (O.add z3 (O.mul C1 (O.mul vB k.T))) (O.mul C2 k.v))) fun j3 =>
  ⟨c4, c5, c6, c7, u0, y1, y2, z2, y3, z3, S2, U2, S3, U3, A1, tE, q0, q1, q2, iD, C0, C1, C2, e01, uB, vB, r2, j2, r3, j3⟩

structure ST4 (α : Type) where
  (Sm z0 w0 w2 w3 t1 e0 A0r A0i dw2 dw3 t2 : α)
  (t3 D0r D0i U0r U0i hd i3 s1 s2 X2r X2i X3r : α)
  (X3i X1 X4 gi pi g4 LK t4 : α)

def t4 {α β : Type} (O : Num α β) (cr : α) (ci : α) (c2 : α) (c3 : α) (k : SKit α) (f : SPrF α) (j : SPrK α) (a : SPrM α) (n : SFr α) (e : SSo α) (z : SCu α) (d : SDi α) (t : SRa α) (b : SSe α) (h : SDi α) (y : SRa α) : ST4 α :=
  bnd (O.nrm (O.add (O.add (O.smul 2 cr) (O.mul a.m c2)) (O.mul a.n c3))) fun Sm =>
  bnd (O.nrm (O.sub (O.neg (O.mul a.m j.x2)) (O.mul a.n j.x3))) fun z0 =>
  bnd (O.nrm (O.sub (O.neg (O.mul a.m n.W2)) (O.mul a.n n.W3))) fun w0 =>
  bnd (O.nrm (O.add (O.mul a.M n.W2) w0)) fun w2 =>
  bnd (O.nrm (O.add (O.mul a.M n.W3) w0)) fun w3 =>
  bnd (O.mul (O.nrm (O.sub (O.mul cr z0) (O.mul ci a.M))) Sm) fun t1 =>
  bnd (O.nrm (O.add (O.add (O.mul e.la Sm) (O.mul a.m d.a1)) (O.mul a.n d.b1))) fun e0 =>
  bnd (O.nrm (O.sub (O.mul cr (O.nrm (O.sub (O.smul 2 (O.nrm (O.sub (O.mul z0 e0) (O.mul a.M (O.mul a.M d.q1))))) (O.mul (O.nrm (O.sub (O.mul w0 d.a_) (O.mul a.M d.q))) a.M)))) (O.mul ci (O.nrm (O.sub (O.smul 2 (O.nrm (O.add (O.mul z0 (O.mul a.M d.q1)) (O.mul a.M e0)))) (O.mul (O.nrm (O.add (O.mul w0 d.q) (O.mul a.M d.a_))) a.M)))))) fun A0r =>
  bnd (O.nrm (O.add (O.mul cr (O.nrm (O.sub (O.smul 2 (O.nrm (O.add (O.mul z0 (O.mul a.M d.q1)) (O.mul a.M e0)))) (O.mul (O.nrm (O.add (O.mul w0 d.q) (O.mul a.M d.a_))) a.M)))) (O.mul ci (O.nrm (O.sub (O.smul 2 (O.nrm (O.sub (O.mul z0 e0) (O.mul a.M (O.mul a.M d.q1))))) (O.mul (O.nrm (O.sub (O.mul w0 d.a_) (O.mul a.M d.q))) a.M)))))) fun A0i =>
  bnd (O.nrm (O.sub e0 (O.mul a.M d.a1))) fun dw2 =>
  bnd (O.nrm (O.sub e0 (O.mul a.M d.b1))) fun dw3 =>
  bnd (O.nrm (O.add (O.add (O.smul (-2) A0r) (O.smul 2 (O.mul (O.mul a.m c2) (O.mul a.z2 dw2)))) (O.mul (O.mul a.n c3) (O.nrm (O.sub (O.smul 2 (O.mul a.z3 dw3)) (O.mul a.M (O.mul w3 z.dd))))))) fun t2 =>
  bnd (O.nrm (O.add (O.smul (-2) b.b0r) (O.mul a.n b.b3))) fun t3 =>
  bnd (O.nrm (O.sub (O.mul b.b0r h.a_) (O.mul b.b0i h.q))) fun D0r =>
  bnd (O.nrm (O.add (O.mul b.b0r h.q) (O.mul b.b0i h.a_))) fun D0i =>
  bnd (O.nrm (O.sub (O.mul b.b0r (O.nrm (O.sub (O.mul (O.nrm (O.sub (O.mul d.a_ d.a_) (O.mul d.q d.q))) z.yr) (O.mul (O.nrm (O.add (O.mul d.a_ d.q) (O.mul d.q d.a_))) z.yi)))) (O.mul b.b0i (O.nrm (O.add (O.mul (O.nrm (O.sub (O.mul d.a_ d.a_) (O.mul d.q d.q))) z.yi) (O.mul (O.nrm (O.add (O.mul d.a_ d.q) (O.mul d.q d.a_))) z.yr)))))) fun U0r =>
  bnd (O.nrm (O.add (O.mul b.b0r (O.nrm (O.add (O.mul (O.nrm (O.sub (O.mul d.a_ d.a_) (O.mul d.q d.q))) z.yi) (O.mul (O.nrm (O.add (O.mul d.a_ d.q) (O.mul d.q d.a_))) z.yr)))) (O.mul b.b0i (O.nrm (O.sub (O.mul (O.nrm (O.sub (O.mul d.a_ d.a_) (O.mul d.q d.q))) z.yr) (O.mul (O.nrm (O.add (O.mul d.a_ d.q) (O.mul d.q d.a_))) z.yi)))))) fun U0i =>
  bnd (O.nrm (O.sub h.a_ h.b_)) fun hd =>
  bnd (O.mul z.dd (O.root 1 a.z3)) fun i3 =>
  bnd (O.nrm (O.add (O.smul 2 D0r) (O.mul a.n (O.mul b.b3 hd)))) fun s1 =>
  bnd (O.nrm (O.add (O.smul 2 U0r) (O.mul a.n (O.mul b.b3 (O.mul z.dd i3))))) fun s2 =>
  bnd (O.nrm (O.sub (O.mul k.a2 (O.nrm (O.sub (O.sub (O.add (O.smul 3 (O.mul (O.nrm (O.sub (O.mul (O.nrm (O.add (O.add (O.smul 5 (O.nrm (O.sub (O.mul t.r2r t.r2r) (O.mul t.r2i t.r2i)))) (O.smul 2 (O.nrm (O.sub (O.mul t.r2r t.s2r) (O.mul t.r2i t.s2i))))) (O.nrm (O.sub (O.mul t.s2r t.s2r) (O.mul t.s2i t.s2i))))) y.r2r) (O.mul (O.nrm (O.add (O.add (O.smul 5 (O.nrm (O.add (O.mul t.r2r t.r2i) (O.mul t.r2i t.r2r)))) (O.smul 2 (O.nrm (O.add (O.mul t.r2r t.s2i) (O.mul t.r2i t.s2r))))) (O.nrm (O.add (O.mul t.s2r t.s2i) (O.mul t.s2i t.s2r))))) y.r2i))) (O.num 1 1))) (O.smul 3 (O.mul (O.nrm (O.sub (O.mul (O.nrm (O.add (O.add (O.nrm (O.sub (O.mul t.r2r t.r2r) (O.mul t.r2i t.r2i))) (O.smul 2 (O.nrm (O.sub (O.mul t.r2r t.s2r) (O.mul t.r2i t.s2i))))) (O.smul 5 (O.nrm (O.sub (O.mul t.s2r t.s2r) (O.mul t.s2i t.s2i)))))) y.s2r) (O.mul (O.nrm (O.add (O.add (O.nrm (O.add (O.mul t.r2r t.r2i) (O.mul t.r2i t.r2r))) (O.smul 2 (O.nrm (O.add (O.mul t.r2r t.s2i) (O.mul t.r2i t.s2r))))) (O.smul 5 (O.nrm (O.add (O.mul t.s2r t.s2i) (O.mul t.s2i t.s2r)))))) y.s2i))) (O.num 1 1)))) (O.nrm (O.sub (O.mul (O.nrm (O.add (O.add (O.smul 35 (O.nrm (O.sub (O.mul t.r2r t.r2r) (O.mul t.r2i t.r2i)))) (O.smul 20 (O.nrm (O.sub (O.mul t.r2r t.s2r) (O.mul t.r2i t.s2i))))) (O.smul 18 (O.nrm (O.sub (O.mul t.s2r t.s2r) (O.mul t.s2i t.s2i)))))) (O.nrm (O.sub (O.mul t.r2r t.r2r) (O.mul t.r2i t.r2i)))) (O.mul (O.nrm (O.add (O.add (O.smul 35 (O.nrm (O.add (O.mul t.r2r t.r2i) (O.mul t.r2i t.r2r)))) (O.smul 20 (O.nrm (O.add (O.mul t.r2r t.s2i) (O.mul t.r2i t.s2r))))) (O.smul 18 (O.nrm (O.add (O.mul t.s2r t.s2i) (O.mul t.s2i t.s2r)))))) (O.nrm (O.add (O.mul t.r2r t.r2i) (O.mul t.r2i t.r2r))))))) (O.nrm (O.sub (O.mul (O.nrm (O.add (O.smul 20 (O.nrm (O.sub (O.mul t.r2r t.s2r) (O.mul t.r2i t.s2i)))) (O.smul 35 (O.nrm (O.sub (O.mul t.s2r t.s2r) (O.mul t.s2i t.s2i)))))) (O.nrm (O.sub (O.mul t.s2r t.s2r) (O.mul t.s2i t.s2i)))) (O.mul (O.nrm (O.add (O.smul 20 (O.nrm (O.add (O.mul t.r2r t.s2i) (O.mul t.r2i t.s2r)))) (O.smul 35 (O.nrm (O.add (O.mul t.s2r t.s2i) (O.mul t.s2i t.s2r)))))) (O.nrm (O.add (O.mul t.s2r t.s2i) (O.mul t.s2i t.s2r))))))))) (O.mul (O.mul k.a2 (O.mul k.T n.t2)) (O.nrm (O.sub (O.sub (O.add (O.smul 3 (O.mul (O.nrm (O.add (O.mul (O.nrm (O.add (O.add (O.smul 5 (O.nrm (O.sub (O.mul t.r2r t.r2r) (O.mul t.r2i t.r2i)))) (O.smul 2 (O.nrm (O.sub (O.mul t.r2r t.s2r) (O.mul t.r2i t.s2i))))) (O.nrm (O.sub (O.mul t.s2r t.s2r) (O.mul t.s2i t.s2i))))) y.r2i) (O.mul (O.nrm (O.add (O.add (O.smul 5 (O.nrm (O.add (O.mul t.r2r t.r2i) (O.mul t.r2i t.r2r)))) (O.smul 2 (O.nrm (O.add (O.mul t.r2r t.s2i) (O.mul t.r2i t.s2r))))) (O.nrm (O.add (O.mul t.s2r t.s2i) (O.mul t.s2i t.s2r))))) y.r2r))) (O.num 1 1))) (O.smul 3 (O.mul (O.nrm (O.add (O.mul (O.nrm (O.add (O.add (O.nrm (O.sub (O.mul t.r2r t.r2r) (O.mul t.r2i t.r2i))) (O.smul 2 (O.nrm (O.sub (O.mul t.r2r t.s2r) (O.mul t.r2i t.s2i))))) (O.smul 5 (O.nrm (O.sub (O.mul t.s2r t.s2r) (O.mul t.s2i t.s2i)))))) y.s2i) (O.mul (O.nrm (O.add (O.add (O.nrm (O.add (O.mul t.r2r t.r2i) (O.mul t.r2i t.r2r))) (O.smul 2 (O.nrm (O.add (O.mul t.r2r t.s2i) (O.mul t.r2i t.s2r))))) (O.smul 5 (O.nrm (O.add (O.mul t.s2r t.s2i) (O.mul t.s2i t.s2r)))))) y.s2r))) (O.num 1 1)))) (O.nrm (O.add (O.mul (O.nrm (O.add (O.add (O.smul 35 (O.nrm (O.sub (O.mul t.r2r t.r2r) (O.mul t.r2i t.r2i)))) (O.smul 20 (O.nrm (O.sub (O.mul t.r2r t.s2r) (O.mul t.r2i t.s2i))))) (O.smul 18 (O.nrm (O.sub (O.mul t.s2r t.s2r) (O.mul t.s2i t.s2i)))))) (O.nrm (O.add (O.mul t.r2r t.r2i) (O.mul t.r2i t.r2r)))) (O.mul (O.nrm (O.add (O.add (O.smul 35 (O.nrm (O.add (O.mul t.r2r t.r2i) (O.mul t.r2i t.r2r)))) (O.smul 20 (O.nrm (O.add (O.mul t.r2r t.s2i) (O.mul t.r2i t.s2r))))) (O.smul 18 (O.nrm (O.add (O.mul t.s2r t.s2i) (O.mul t.s2i t.s2r)))))) (O.nrm (O.sub (O.mul t.r2r t.r2r) (O.mul t.r2i t.r2i))))))) (O.nrm (O.add (O.mul (O.nrm (O.add (O.smul 20 (O.nrm (O.sub (O.mul t.r2r t.s2r) (O.mul t.r2i t.s2i)))) (O.smul 35 (O.nrm (O.sub (O.mul t.s2r t.s2r) (O.mul t.s2i t.s2i)))))) (O.nrm (O.add (O.mul t.s2r t.s2i) (O.mul t.s2i t.s2r)))) (O.mul (O.nrm (O.add (O.smul 20 (O.nrm (O.add (O.mul t.r2r t.s2i) (O.mul t.r2i t.s2r)))) (O.smul 35 (O.nrm (O.add (O.mul t.s2r t.s2i) (O.mul t.s2i t.s2r)))))) (O.nrm (O.sub (O.mul t.s2r t.s2r) (O.mul t.s2i t.s2i))))))))))) fun X2r =>
  bnd (O.nrm (O.add (O.mul k.a2 (O.nrm (O.sub (O.sub (O.add (O.smul 3 (O.mul (O.nrm (O.add (O.mul (O.nrm (O.add (O.add (O.smul 5 (O.nrm (O.sub (O.mul t.r2r t.r2r) (O.mul t.r2i t.r2i)))) (O.smul 2 (O.nrm (O.sub (O.mul t.r2r t.s2r) (O.mul t.r2i t.s2i))))) (O.nrm (O.sub (O.mul t.s2r t.s2r) (O.mul t.s2i t.s2i))))) y.r2i) (O.mul (O.nrm (O.add (O.add (O.smul 5 (O.nrm (O.add (O.mul t.r2r t.r2i) (O.mul t.r2i t.r2r)))) (O.smul 2 (O.nrm (O.add (O.mul t.r2r t.s2i) (O.mul t.r2i t.s2r))))) (O.nrm (O.add (O.mul t.s2r t.s2i) (O.mul t.s2i t.s2r))))) y.r2r))) (O.num 1 1))) (O.smul 3 (O.mul (O.nrm (O.add (O.mul (O.nrm (O.add (O.add (O.nrm (O.sub (O.mul t.r2r t.r2r) (O.mul t.r2i t.r2i))) (O.smul 2 (O.nrm (O.sub (O.mul t.r2r t.s2r) (O.mul t.r2i t.s2i))))) (O.smul 5 (O.nrm (O.sub (O.mul t.s2r t.s2r) (O.mul t.s2i t.s2i)))))) y.s2i) (O.mul (O.nrm (O.add (O.add (O.nrm (O.add (O.mul t.r2r t.r2i) (O.mul t.r2i t.r2r))) (O.smul 2 (O.nrm (O.add (O.mul t.r2r t.s2i) (O.mul t.r2i t.s2r))))) (O.smul 5 (O.nrm (O.add (O.mul t.s2r t.s2i) (O.mul t.s2i t.s2r)))))) y.s2r))) (O.num 1 1)))) (O.nrm (O.add (O.mul (O.nrm (O.add (O.add (O.smul 35 (O.nrm (O.sub (O.mul t.r2r t.r2r) (O.mul t.r2i t.r2i)))) (O.smul 20 (O.nrm (O.sub (O.mul t.r2r t.s2r) (O.mul t.r2i t.s2i))))) (O.smul 18 (O.nrm (O.sub (O.mul t.s2r t.s2r) (O.mul t.s2i t.s2i)))))) (O.nrm (O.add (O.mul t.r2r t.r2i) (O.mul t.r2i t.r2r)))) (O.mul (O.nrm (O.add (O.add (O.smul 35 (O.nrm (O.add (O.mul t.r2r t.r2i) (O.mul t.r2i t.r2r)))) (O.smul 20 (O.nrm (O.add (O.mul t.r2r t.s2i) (O.mul t.r2i t.s2r))))) (O.smul 18 (O.nrm (O.add (O.mul t.s2r t.s2i) (O.mul t.s2i t.s2r)))))) (O.nrm (O.sub (O.mul t.r2r t.r2r) (O.mul t.r2i t.r2i))))))) (O.nrm (O.add (O.mul (O.nrm (O.add (O.smul 20 (O.nrm (O.sub (O.mul t.r2r t.s2r) (O.mul t.r2i t.s2i)))) (O.smul 35 (O.nrm (O.sub (O.mul t.s2r t.s2r) (O.mul t.s2i t.s2i)))))) (O.nrm (O.add (O.mul t.s2r t.s2i) (O.mul t.s2i t.s2r)))) (O.mul (O.nrm (O.add (O.smul 20 (O.nrm (O.add (O.mul t.r2r t.s2i) (O.mul t.r2i t.s2r)))) (O.smul 35 (O.nrm (O.add (O.mul t.s2r t.s2i) (O.mul t.s2i t.s2r)))))) (O.nrm (O.sub (O.mul t.s2r t.s2r) (O.mul t.s2i t.s2i))))))))) (O.mul (O.mul k.a2 (O.mul k.T n.t2)) (O.nrm (O.sub (O.sub (O.add (O.smul 3 (O.mul (O.nrm (O.sub (O.mul (O.nrm (O.add (O.add (O.smul 5 (O.nrm (O.sub (O.mul t.r2r t.r2r) (O.mul t.r2i t.r2i)))) (O.smul 2 (O.nrm (O.sub (O.mul t.r2r t.s2r) (O.mul t.r2i t.s2i))))) (O.nrm (O.sub (O.mul t.s2r t.s2r) (O.mul t.s2i t.s2i))))) y.r2r) (O.mul (O.nrm (O.add (O.add (O.smul 5 (O.nrm (O.add (O.mul t.r2r t.r2i) (O.mul t.r2i t.r2r)))) (O.smul 2 (O.nrm (O.add (O.mul t.r2r t.s2i) (O.mul t.r2i t.s2r))))) (O.nrm (O.add (O.mul t.s2r t.s2i) (O.mul t.s2i t.s2r))))) y.r2i))) (O.num 1 1))) (O.smul 3 (O.mul (O.nrm (O.sub (O.mul (O.nrm (O.add (O.add (O.nrm (O.sub (O.mul t.r2r t.r2r) (O.mul t.r2i t.r2i))) (O.smul 2 (O.nrm (O.sub (O.mul t.r2r t.s2r) (O.mul t.r2i t.s2i))))) (O.smul 5 (O.nrm (O.sub (O.mul t.s2r t.s2r) (O.mul t.s2i t.s2i)))))) y.s2r) (O.mul (O.nrm (O.add (O.add (O.nrm (O.add (O.mul t.r2r t.r2i) (O.mul t.r2i t.r2r))) (O.smul 2 (O.nrm (O.add (O.mul t.r2r t.s2i) (O.mul t.r2i t.s2r))))) (O.smul 5 (O.nrm (O.add (O.mul t.s2r t.s2i) (O.mul t.s2i t.s2r)))))) y.s2i))) (O.num 1 1)))) (O.nrm (O.sub (O.mul (O.nrm (O.add (O.add (O.smul 35 (O.nrm (O.sub (O.mul t.r2r t.r2r) (O.mul t.r2i t.r2i)))) (O.smul 20 (O.nrm (O.sub (O.mul t.r2r t.s2r) (O.mul t.r2i t.s2i))))) (O.smul 18 (O.nrm (O.sub (O.mul t.s2r t.s2r) (O.mul t.s2i t.s2i)))))) (O.nrm (O.sub (O.mul t.r2r t.r2r) (O.mul t.r2i t.r2i)))) (O.mul (O.nrm (O.add (O.add (O.smul 35 (O.nrm (O.add (O.mul t.r2r t.r2i) (O.mul t.r2i t.r2r)))) (O.smul 20 (O.nrm (O.add (O.mul t.r2r t.s2i) (O.mul t.r2i t.s2r))))) (O.smul 18 (O.nrm (O.add (O.mul t.s2r t.s2i) (O.mul t.s2i t.s2r)))))) (O.nrm (O.add (O.mul t.r2r t.r2i) (O.mul t.r2i t.r2r))))))) (O.nrm (O.sub (O.mul (O.nrm (O.add (O.smul 20 (O.nrm (O.sub (O.mul t.r2r t.s2r) (O.mul t.r2i t.s2i)))) (O.smul 35 (O.nrm (O.sub (O.mul t.s2r t.s2r) (O.mul t.s2i t.s2i)))))) (O.nrm (O.sub (O.mul t.s2r t.s2r) (O.mul t.s2i t.s2i)))) (O.mul (O.nrm (O.add (O.smul 20 (O.nrm (O.add (O.mul t.r2r t.s2i) (O.mul t.r2i t.s2r)))) (O.smul 35 (O.nrm (O.add (O.mul t.s2r t.s2i) (O.mul t.s2i t.s2r)))))) (O.nrm (O.add (O.mul t.s2r t.s2i) (O.mul t.s2i t.s2r))))))))))) fun X2i =>
  bnd (O.nrm (O.sub (O.mul k.a3 (O.nrm (O.sub (O.sub (O.add (O.smul 3 (O.mul (O.nrm (O.sub (O.mul (O.nrm (O.add (O.add (O.smul 5 (O.nrm (O.sub (O.mul t.r3r t.r3r) (O.mul t.r3i t.r3i)))) (O.smul 2 (O.nrm (O.sub (O.mul t.r3r t.s3r) (O.mul t.r3i t.s3i))))) (O.nrm (O.sub (O.mul t.s3r t.s3r) (O.mul t.s3i t.s3i))))) y.r3r) (O.mul (O.nrm (O.add (O.add (O.smul 5 (O.nrm (O.add (O.mul t.r3r t.r3i) (O.mul t.r3i t.r3r)))) (O.smul 2 (O.nrm (O.add (O.mul t.r3r t.s3i) (O.mul t.r3i t.s3r))))) (O.nrm (O.add (O.mul t.s3r t.s3i) (O.mul t.s3i t.s3r))))) y.r3i))) (O.num 1 1))) (O.smul 3 (O.mul (O.nrm (O.sub (O.mul (O.nrm (O.add (O.add (O.nrm (O.sub (O.mul t.r3r t.r3r) (O.mul t.r3i t.r3i))) (O.smul 2 (O.nrm (O.sub (O.mul t.r3r t.s3r) (O.mul t.r3i t.s3i))))) (O.smul 5 (O.nrm (O.sub (O.mul t.s3r t.s3r) (O.mul t.s3i t.s3i)))))) y.s3r) (O.mul (O.nrm (O.add (O.add (O.nrm (O.add (O.mul t.r3r t.r3i) (O.mul t.r3i t.r3r))) (O.smul 2 (O.nrm (O.add (O.mul t.r3r t.s3i) (O.mul t.r3i t.s3r))))) (O.smul 5 (O.nrm (O.add (O.mul t.s3r t.s3i) (O.mul t.s3i t.s3r)))))) y.s3i))) (O.num 1 1)))) (O.nrm (O.sub (O.mul (O.nrm (O.add (O.add (O.smul 35 (O.nrm (O.sub (O.mul t.r3r t.r3r) (O.mul t.r3i t.r3i)))) (O.smul 20 (O.nrm (O.sub (O.mul t.r3r t.s3r) (O.mul t.r3i t.s3i))))) (O.smul 18 (O.nrm (O.sub (O.mul t.s3r t.s3r) (O.mul t.s3i t.s3i)))))) (O.nrm (O.sub (O.mul t.r3r t.r3r) (O.mul t.r3i t.r3i)))) (O.mul (O.nrm (O.add (O.add (O.smul 35 (O.nrm (O.add (O.mul t.r3r t.r3i) (O.mul t.r3i t.r3r)))) (O.smul 20 (O.nrm (O.add (O.mul t.r3r t.s3i) (O.mul t.r3i t.s3r))))) (O.smul 18 (O.nrm (O.add (O.mul t.s3r t.s3i) (O.mul t.s3i t.s3r)))))) (O.nrm (O.add (O.mul t.r3r t.r3i) (O.mul t.r3i t.r3r))))))) (O.nrm (O.sub (O.mul (O.nrm (O.add (O.smul 20 (O.nrm (O.sub (O.mul t.r3r t.s3r) (O.mul t.r3i t.s3i)))) (O.smul 35 (O.nrm (O.sub (O.mul t.s3r t.s3r) (O.mul t.s3i t.s3i)))))) (O.nrm (O.sub (O.mul t.s3r t.s3r) (O.mul t.s3i t.s3i)))) (O.mul (O.nrm (O.add (O.smul 20 (O.nrm (O.add (O.mul t.r3r t.s3i) (O.mul t.r3i t.s3r)))) (O.smul 35 (O.nrm (O.add (O.mul t.s3r t.s3i) (O.mul t.s3i t.s3r)))))) (O.nrm (O.add (O.mul t.s3r t.s3i) (O.mul t.s3i t.s3r))))))))) (O.mul (O.mul k.a3 (O.mul k.T n.t3_)) (O.nrm (O.sub (O.sub (O.add (O.smul 3 (O.mul (O.nrm (O.add (O.mul (O.nrm (O.add (O.add (O.smul 5 (O.nrm (O.sub (O.mul t.r3r t.r3r) (O.mul t.r3i t.r3i)))) (O.smul 2 (O.nrm (O.sub (O.mul t.r3r t.s3r) (O.mul t.r3i t.s3i))))) (O.nrm (O.sub (O.mul t.s3r t.s3r) (O.mul t.s3i t.s3i))))) y.r3i) (O.mul (O.nrm (O.add (O.add (O.smul 5 (O.nrm (O.add (O.mul t.r3r t.r3i) (O.mul t.r3i t.r3r)))) (O.smul 2 (O.nrm (O.add (O.mul t.r3r t.s3i) (O.mul t.r3i t.s3r))))) (O.nrm (O.add (O.mul t.s3r t.s3i) (O.mul t.s3i t.s3r))))) y.r3r))) (O.num 1 1))) (O.smul 3 (O.mul (O.nrm (O.add (O.mul (O.nrm (O.add (O.add (O.nrm (O.sub (O.mul t.r3r t.r3r) (O.mul t.r3i t.r3i))) (O.smul 2 (O.nrm (O.sub (O.mul t.r3r t.s3r) (O.mul t.r3i t.s3i))))) (O.smul 5 (O.nrm (O.sub (O.mul t.s3r t.s3r) (O.mul t.s3i t.s3i)))))) y.s3i) (O.mul (O.nrm (O.add (O.add (O.nrm (O.add (O.mul t.r3r t.r3i) (O.mul t.r3i t.r3r))) (O.smul 2 (O.nrm (O.add (O.mul t.r3r t.s3i) (O.mul t.r3i t.s3r))))) (O.smul 5 (O.nrm (O.add (O.mul t.s3r t.s3i) (O.mul t.s3i t.s3r)))))) y.s3r))) (O.num 1 1)))) (O.nrm (O.add (O.mul (O.nrm (O.add (O.add (O.smul 35 (O.nrm (O.sub (O.mul t.r3r t.r3r) (O.mul t.r3i t.r3i)))) (O.smul 20 (O.nrm (O.sub (O.mul t.r3r t.s3r) (O.mul t.r3i t.s3i))))) (O.smul 18 (O.nrm (O.sub (O.mul t.s3r t.s3r) (O.mul t.s3i t.s3i)))))) (O.nrm (O.add (O.mul t.r3r t.r3i) (O.mul t.r3i t.r3r)))) (O.mul (O.nrm (O.add (O.add (O.smul 35 (O.nrm (O.add (O.mul t.r3r t.r3i) (O.mul t.r3i t.r3r)))) (O.smul 20 (O.nrm (O.add (O.mul t.r3r t.s3i) (O.mul t.r3i t.s3r))))) (O.smul 18 (O.nrm (O.add (O.mul t.s3r t.s3i) (O.mul t.s3i t.s3r)))))) (O.nrm (O.sub (O.mul t.r3r t.r3r) (O.mul t.r3i t.r3i))))))) (O.nrm (O.add (O.mul (O.nrm (O.add (O.smul 20 (O.nrm (O.sub (O.mul t.r3r t.s3r) (O.mul t.r3i t.s3i)))) (O.smul 35 (O.nrm (O.sub (O.mul t.s3r t.s3r) (O.mul t.s3i t.s3i)))))) (O.nrm (O.add (O.mul t.s3r t.s3i) (O.mul t.s3i t.s3r)))) (O.mul (O.nrm (O.add (O.smul 20 (O.nrm (O.add (O.mul t.r3r t.s3i) (O.mul t.r3i t.s3r)))) (O.smul 35 (O.nrm (O.add (O.mul t.s3r t.s3i) (O.mul t.s3i t.s3r)))))) (O.nrm (O.sub (O.mul t.s3r t.s3r) (O.mul t.s3i t.s3i))))))))))) fun X3r =>
  bnd (O.nrm (O.add (O.mul k.a3 (O.nrm (O.sub (O.sub (O.add (O.smul 3 (O.mul (O.nrm (O.add (O.mul (O.nrm (O.add (O.add (O.smul 5 (O.nrm (O.sub (O.mul t.r3r t.r3r) (O.mul t.r3i t.r3i)))) (O.smul 2 (O.nrm (O.sub (O.mul t.r3r t.s3r) (O.mul t.r3i t.s3i))))) (O.nrm (O.sub (O.mul t.s3r t.s3r) (O.mul t.s3i t.s3i))))) y.r3i) (O.mul (O.nrm (O.add (O.add (O.smul 5 (O.nrm (O.add (O.mul t.r3r t.r3i) (O.mul t.r3i t.r3r)))) (O.smul 2 (O.nrm (O.add (O.mul t.r3r t.s3i) (O.mul t.r3i t.s3r))))) (O.nrm (O.add (O.mul t.s3r t.s3i) (O.mul t.s3i t.s3r))))) y.r3r))) (O.num 1 1))) (O.smul 3 (O.mul (O.nrm (O.add (O.mul (O.nrm (O.add (O.add (O.nrm (O.sub (O.mul t.r3r t.r3r) (O.mul t.r3i t.r3i))) (O.smul 2 (O.nrm (O.sub (O.mul t.r3r t.s3r) (O.mul t.r3i t.s3i))))) (O.smul 5 (O.nrm (O.sub (O.mul t.s3r t.s3r) (O.mul t.s3i t.s3i)))))) y.s3i) (O.mul (O.nrm (O.add (O.add (O.nrm (O.add (O.mul t.r3r t.r3i) (O.mul t.r3i t.r3r))) (O.smul 2 (O.nrm (O.add (O.mul t.r3r t.s3i) (O.mul t.r3i t.s3r))))) (O.smul 5 (O.nrm (O.add (O.mul t.s3r t.s3i) (O.mul t.s3i t.s3r)))))) y.s3r))) (O.num 1 1)))) (O.nrm (O.add (O.mul (O.nrm (O.add (O.add (O.smul 35 (O.nrm (O.sub (O.mul t.r3r t.r3r) (O.mul t.r3i t.r3i)))) (O.smul 20 (O.nrm (O.sub (O.mul t.r3r t.s3r) (O.mul t.r3i t.s3i))))) (O.smul 18 (O.nrm (O.sub (O.mul t.s3r t.s3r) (O.mul t.s3i t.s3i)))))) (O.nrm (O.add (O.mul t.r3r t.r3i) (O.mul t.r3i t.r3r)))) (O.mul (O.nrm (O.add (O.add (O.smul 35 (O.nrm (O.add (O.mul t.r3r t.r3i) (O.mul t.r3i t.r3r)))) (O.smul 20 (O.nrm (O.add (O.mul t.r3r t.s3i) (O.mul t.r3i t.s3r))))) (O.smul 18 (O.nrm (O.add (O.mul t.s3r t.s3i) (O.mul t.s3i t.s3r)))))) (O.nrm (O.sub (O.mul t.r3r t.r3r) (O.mul t.r3i t.r3i))))))) (O.nrm (O.add (O.mul (O.nrm (O.add (O.smul 20 (O.nrm (O.sub (O.mul t.r3r t.s3r) (O.mul t.r3i t.s3i)))) (O.smul 35 (O.nrm (O.sub (O.mul t.s3r t.s3r) (O.mul t.s3i t.s3i)))))) (O.nrm (O.add (O.mul t.s3r t.s3i) (O.mul t.s3i t.s3r)))) (O.mul (O.nrm (O.add (O.smul 20 (O.nrm (O.add (O.mul t.r3r t.s3i) (O.mul t.r3i t.s3r)))) (O.smul 35 (O.nrm (O.add (O.mul t.s3r t.s3i) (O.mul t.s3i t.s3r)))))) (O.nrm (O.sub (O.mul t.s3r t.s3r) (O.mul t.s3i t.s3i))))))))) (O.mul (O.mul k.a3 (O.mul k.T n.t3_)) (O.nrm (O.sub (O.sub (O.add (O.smul 3 (O.mul (O.nrm (O.sub (O.mul (O.nrm (O.add (O.add (O.smul 5 (O.nrm (O.sub (O.mul t.r3r t.r3r) (O.mul t.r3i t.r3i)))) (O.smul 2 (O.nrm (O.sub (O.mul t.r3r t.s3r) (O.mul t.r3i t.s3i))))) (O.nrm (O.sub (O.mul t.s3r t.s3r) (O.mul t.s3i t.s3i))))) y.r3r) (O.mul (O.nrm (O.add (O.add (O.smul 5 (O.nrm (O.add (O.mul t.r3r t.r3i) (O.mul t.r3i t.r3r)))) (O.smul 2 (O.nrm (O.add (O.mul t.r3r t.s3i) (O.mul t.r3i t.s3r))))) (O.nrm (O.add (O.mul t.s3r t.s3i) (O.mul t.s3i t.s3r))))) y.r3i))) (O.num 1 1))) (O.smul 3 (O.mul (O.nrm (O.sub (O.mul (O.nrm (O.add (O.add (O.nrm (O.sub (O.mul t.r3r t.r3r) (O.mul t.r3i t.r3i))) (O.smul 2 (O.nrm (O.sub (O.mul t.r3r t.s3r) (O.mul t.r3i t.s3i))))) (O.smul 5 (O.nrm (O.sub (O.mul t.s3r t.s3r) (O.mul t.s3i t.s3i)))))) y.s3r) (O.mul (O.nrm (O.add (O.add (O.nrm (O.add (O.mul t.r3r t.r3i) (O.mul t.r3i t.r3r))) (O.smul 2 (O.nrm (O.add (O.mul t.r3r t.s3i) (O.mul t.r3i t.s3r))))) (O.smul 5 (O.nrm (O.add (O.mul t.s3r t.s3i) (O.mul t.s3i t.s3r)))))) y.s3i))) (O.num 1 1)))) (O.nrm (O.sub (O.mul (O.nrm (O.add (O.add (O.smul 35 (O.nrm (O.sub (O.mul t.r3r t.r3r) (O.mul t.r3i t.r3i)))) (O.smul 20 (O.nrm (O.sub (O.mul t.r3r t.s3r) (O.mul t.r3i t.s3i))))) (O.smul 18 (O.nrm (O.sub (O.mul t.s3r t.s3r) (O.mul t.s3i t.s3i)))))) (O.nrm (O.sub (O.mul t.r3r t.r3r) (O.mul t.r3i t.r3i)))) (O.mul (O.nrm (O.add (O.add (O.smul 35 (O.nrm (O.add (O.mul t.r3r t.r3i) (O.mul t.r3i t.r3r)))) (O.smul 20 (O.nrm (O.add (O.mul t.r3r t.s3i) (O.mul t.r3i t.s3r))))) (O.smul 18 (O.nrm (O.add (O.mul t.s3r t.s3i) (O.mul t.s3i t.s3r)))))) (O.nrm (O.add (O.mul t.r3r t.r3i) (O.mul t.r3i t.r3r))))))) (O.nrm (O.sub (O.mul (O.nrm (O.add (O.smul 20 (O.nrm (O.sub (O.mul t.r3r t.s3r) (O.mul t.r3i t.s3i)))) (O.smul 35 (O.nrm (O.sub (O.mul t.s3r t.s3r) (O.mul t.s3i t.s3i)))))) (O.nrm (O.sub (O.mul t.s3r t.s3r) (O.mul t.s3i t.s3i)))) (O.mul (O.nrm (O.add (O.smul 20 (O.nrm (O.add (O.mul t.r3r t.s3i) (O.mul t.r3i t.s3r)))) (O.smul 35 (O.nrm (O.add (O.mul t.s3r t.s3i) (O.mul t.s3i t.s3r)))))) (O.nrm (O.add (O.mul t.s3r t.s3i) (O.mul t.s3i t.s3r))))))))))) fun X3i =>
  bnd (O.nrm (O.sub (O.sub (O.add (O.smul 3 (O.mul (O.mul (O.nrm (O.add (O.add (O.smul 5 (O.mul t.r1 t.r1)) (O.smul 2 (O.mul t.r1 t.s1))) (O.mul t.s1 t.s1))) y.r1) (O.num 1 1))) (O.smul 3 (O.mul (O.mul (O.nrm (O.add (O.add (O.mul t.r1 t.r1) (O.smul 2 (O.mul t.r1 t.s1))) (O.smul 5 (O.mul t.s1 t.s1)))) y.s1) (O.num 1 1)))) (O.mul (O.nrm (O.add (O.add (O.smul 35 (O.mul t.r1 t.r1)) (O.smul 20 (O.mul t.r1 t.s1))) (O.smul 18 (O.mul t.s1 t.s1)))) (O.mul t.r1 t.r1))) (O.mul (O.nrm (O.add (O.smul 20 (O.mul t.r1 t.s1)) (O.smul 35 (O.mul t.s1 t.s1)))) (O.mul t.s1 t.s1)))) fun X1 =>
  bnd (O.nrm (O.sub (O.sub (O.add (O.smul 3 (O.mul (O.mul (O.nrm (O.add (O.add (O.smul 5 (O.mul t.r4 t.r4)) (O.smul 2 (O.mul t.r4 t.s4))) (O.mul t.s4 t.s4))) y.r4) (O.num 1 1))) (O.smul 3 (O.mul (O.mul (O.nrm (O.add (O.add (O.mul t.r4 t.r4) (O.smul 2 (O.mul t.r4 t.s4))) (O.smul 5 (O.mul t.s4 t.s4)))) y.s4) (O.num 1 1)))) (O.mul (O.nrm (O.add (O.add (O.smul 35 (O.mul t.r4 t.r4)) (O.smul 20 (O.mul t.r4 t.s4))) (O.smul 18 (O.mul t.s4 t.s4)))) (O.mul t.r4 t.r4))) (O.mul (O.nrm (O.add (O.smul 20 (O.mul t.r4 t.s4)) (O.smul 35 (O.mul t.s4 t.s4)))) (O.mul t.s4 t.s4)))) fun X4 =>
  bnd (O.root 1 n.ga) fun gi =>
  bnd (O.mul (O.num 1 1) f.iq) fun pi =>
  bnd (O.nrm (O.add (O.add (O.add (O.mul pi X1) (O.smul 2 (O.mul a.m X2r))) (O.smul 2 (O.mul a.n X3r))) (O.mul (O.mul a.m a.n) (O.mul gi X4)))) fun g4 =>
  bnd (O.mul (O.mul b.LM a.M) k.ka) fun LK =>
  bnd (O.nrm (O.sub (O.add (O.smul (-3) (O.mul LK s1)) (O.smul 20 (O.mul (O.mul LK a.M) s2))) (O.mul (O.num 1 1) g4))) fun t4 =>
  ⟨Sm, z0, w0, w2, w3, t1, e0, A0r, A0i, dw2, dw3, t2, t3, D0r, D0i, U0r, U0i, hd, i3, s1, s2, X2r, X2i, X3r, X3i, X1, X4, gi, pi, g4, LK, t4⟩

structure SAc7 (α : Type) where
  (dW w2 w3 w0 At Ct : α)

def ac7 {α β : Type} (O : Num α β) (k : SKit α) (j : SPrK α) (a : SPrM α) (r : SPrR α) (n : SFr α) (w : SPw α) (t3 : α) : SAc7 α :=
  bnd (O.mul n.eta k.d) fun dW =>
  bnd (O.nrm (O.add (O.smul 2 n.W2) (O.mul a.n dW))) fun w2 =>
  bnd (O.nrm (O.sub (O.smul 2 n.W3) (O.mul a.m dW))) fun w3 =>
  bnd (O.nrm (O.add (O.mul a.m n.W2) (O.mul a.n n.W3))) fun w0 =>
  bnd (O.nrm (O.sub (O.add (O.add (O.mul a.M r.R) (O.mul w0 r.J)) (O.mul w2 r.t2)) (O.mul w3 t3))) fun At =>
  bnd (O.nrm (O.sub (O.add (O.smul 2 w.ci) (O.mul a.m w.c2)) (O.mul a.n w.c3))) fun Ct =>
  ⟨dW, w2, w3, w0, At, Ct⟩


def ac8 {α β : Type} (O : Num α β) (k : SKit α) (j : SPrK α) (a : SPrM α) (r : SPrR α) (n : SFr α) (w : SPw α) (t3 : α) : SAc7 α :=
  bnd (O.mul n.eta k.d) fun dW =>
  bnd (O.nrm (O.add (O.smul 2 n.W2) (O.mul a.n dW))) fun w2 =>
  bnd (O.nrm (O.sub (O.smul 2 n.W3) (O.mul a.m dW))) fun w3 =>
  bnd (O.nrm (O.add (O.mul a.m n.W2) (O.mul a.n n.W3))) fun w0 =>
  bnd (O.nrm (O.sub (O.sub (O.add (O.mul a.M r.R) (O.mul w0 r.J)) (O.mul w2 r.t2)) (O.mul w3 t3))) fun At =>
  bnd (O.nrm (O.sub (O.sub (O.smul 2 w.ci) (O.mul a.m w.c2)) (O.mul a.n w.c3))) fun Ct =>
  ⟨dW, w2, w3, w0, At, Ct⟩

structure SA4 (α : Type) where
  (s4 H is4 cr Pc Qc cm n3 P2 Q2 C1 MM : α)
  (KM C3 A2 E1 il kt sm F G E2 : α)

def a4 {α β : Type} (O : Num α β) (k : SKit α) (f : SPrF α) (a : SPrM α) (n : SFr α) (e : SSo α) (z : SCu α) (c : SAc7 α) : SA4 α :=
  bnd (O.nrm (O.add (O.add (O.num 1 0) (O.smul 2 (O.add a.m a.n))) (O.mul a.m a.n))) fun s4 =>
  bnd (O.nrm (O.add (O.add (O.add (O.mul (O.num 1 1) f.iq) (O.smul 2 (O.mul a.m k.a2))) (O.smul 2 (O.mul a.n k.a3))) (O.mul (O.mul a.m a.n) (O.root 1 n.ga)))) fun H =>
  bnd (O.root 1 s4) fun is4 =>
  bnd (O.mul H is4) fun cr =>
  bnd (O.nrm (O.add (O.num 22 0) (O.smul (-3) cr))) fun Pc =>
  bnd (O.smul 9 (O.nrm (O.add cr (O.num (-1) 0)))) fun Qc =>
  bnd (O.nrm (O.add (O.smul 31 (O.num 1 0)) (O.smul (-12) cr))) fun cm =>
  bnd (O.mul (O.mul a.n a.n) a.n) fun n3 =>
  bnd (O.mul Pc Pc) fun P2 =>
  bnd (O.mul Qc Qc) fun Q2 =>
  bnd (O.neg (O.mul c.Ct (O.root 1 n3))) fun C1 =>
  bnd (O.mul a.M a.M) fun MM =>
  bnd (O.mul f.K MM) fun KM =>
  bnd (O.mul (O.mul (O.mul C1 KM) (O.mul C1 KM)) (O.mul C1 KM)) fun C3 =>
  bnd (O.mul c.At c.At) fun A2 =>
  bnd (O.nrm (O.sub (O.smul (-64) (O.mul P2 (O.mul A2 c.At))) (O.mul Q2 C3))) fun E1 =>
  bnd (O.mul f.K (O.root 1 (O.mul e.la n3))) fun il =>
  bnd (O.mul (O.mul (O.mul il il) il) (O.mul z.Th MM)) fun kt =>
  bnd (O.num 1 12) fun sm =>
  bnd (O.nrm (O.sub (O.smul (-108) (O.mul sm (O.mul c.At P2))) (O.mul (O.mul sm (O.mul Q2 MM)) kt))) fun F =>
  bnd (O.mul (O.mul sm (O.mul Q2 C3)) (O.mul sm (O.mul P2 P2))) fun G =>
  bnd (O.nrm (O.add (O.mul (O.mul F F) F) (O.smul (-19683) (O.mul sm G)))) fun E2 =>
  ⟨s4, H, is4, cr, Pc, Qc, cm, n3, P2, Q2, C1, MM, KM, C3, A2, E1, il, kt, sm, F, G, E2⟩

end KS

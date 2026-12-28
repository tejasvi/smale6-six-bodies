import PE
import KT2

set_option autoImplicit false
set_option linter.all false

/-!
# PE2.lean (written by a program out of KP2.lean)

The stages at the kites with `H = 0` over the real numbers, written out as in PE.lean.
-/

namespace KSL

open KS

/-- the equations of `fr` -/
structure Efr (k : SKit ℝ) (f : SPrF ℝ) (j : SPrK ℝ) (a : SPrM ℝ) (ta : ℝ) (tb : ℝ) (o : SFr ℝ) : Prop where
  th : o.th = (3 : ℝ)⁻¹
  ip : o.ip = (2 : ℝ) * (k.ka * f.iq)
  ip2 : o.ip2 = o.ip * o.ip
  ip4 : o.ip4 = o.ip2 * o.ip2
  ip5 : o.ip5 = o.ip4 * o.ip
  ip8 : o.ip8 = o.ip4 * o.ip4
  ga : o.ga = f.nu * k.d
  ga2 : o.ga2 = o.ga * o.ga
  ga4 : o.ga4 = o.ga2 * o.ga2
  ga8 : o.ga8 = o.ga4 * o.ga4
  t3 : o.t3 = (f.g3⁻¹) + (-1 : ℝ)
  eta : o.eta = j.A - j.xi
  W2 : o.W2 = (o.eta * k.B2) - k.T
  W3 : o.W3 = (o.eta * k.B3) - k.T
  i2 : o.i2 = (j.rt * k.B2)⁻¹
  i3 : o.i3 = (j.rt * k.B3)⁻¹
  iz2 : o.iz2 = a.z2⁻¹
  aa2 : o.aa2 = k.a2 * k.a2
  aa3 : o.aa3 = k.a3 * k.a3
  p2r : o.p2r = o.aa2 * ((1 : ℝ) - (k.s * (ta * ta)))
  p2i : o.p2i = (2 : ℝ) * (o.aa2 * (k.T * ta))
  p3r : o.p3r = o.aa3 * ((1 : ℝ) - (k.s * (tb * tb)))
  p3i : o.p3i = (2 : ℝ) * (o.aa3 * (k.T * tb))
  K23 : o.K23 = (2 : ℝ) * (f.K * o.th)
  iE : o.iE = k.E⁻¹
  t2 : o.t2 = ta
  t3_ : o.t3_ = tb
theorem fr_E (k : SKit ℝ) (f : SPrF ℝ) (j : SPrK ℝ) (a : SPrM ℝ) (ta : ℝ) (tb : ℝ) : Efr k f j a ta tb (fr numR k f j a ta tb) where
  th := (show (fr numR k f j a ta tb).th = rroot 1 (((3 : ℤ) : ℝ) / 2 ^ 0) from rfl).trans (by simp only [rroot1, rroot2]; push_cast <;> ring)
  ip := (show (fr numR k f j a ta tb).ip = ((2 : ℤ) : ℝ) * (k.ka * f.iq) from rfl).trans (by push_cast <;> ring)
  ip2 := rfl
  ip4 := rfl
  ip5 := rfl
  ip8 := rfl
  ga := rfl
  ga2 := rfl
  ga4 := rfl
  ga8 := rfl
  t3 := (show (fr numR k f j a ta tb).t3 = (rroot 1 f.g3) + (((-1 : ℤ) : ℝ) / 2 ^ 0) from rfl).trans (by simp only [rroot1, rroot2]; push_cast <;> ring)
  eta := rfl
  W2 := rfl
  W3 := rfl
  i2 := (show (fr numR k f j a ta tb).i2 = rroot 1 (j.rt * k.B2) from rfl).trans (by simp only [rroot1, rroot2])
  i3 := (show (fr numR k f j a ta tb).i3 = rroot 1 (j.rt * k.B3) from rfl).trans (by simp only [rroot1, rroot2])
  iz2 := (show (fr numR k f j a ta tb).iz2 = rroot 1 a.z2 from rfl).trans (by simp only [rroot1, rroot2])
  aa2 := rfl
  aa3 := rfl
  p2r := (show (fr numR k f j a ta tb).p2r = (fr numR k f j a ta tb).aa2 * ((((1 : ℤ) : ℝ) / 2 ^ 0) - (k.s * (ta * ta))) from rfl).trans (by push_cast <;> ring)
  p2i := (show (fr numR k f j a ta tb).p2i = ((2 : ℤ) : ℝ) * ((fr numR k f j a ta tb).aa2 * (k.T * ta)) from rfl).trans (by push_cast <;> ring)
  p3r := (show (fr numR k f j a ta tb).p3r = (fr numR k f j a ta tb).aa3 * ((((1 : ℤ) : ℝ) / 2 ^ 0) - (k.s * (tb * tb))) from rfl).trans (by push_cast <;> ring)
  p3i := (show (fr numR k f j a ta tb).p3i = ((2 : ℤ) : ℝ) * ((fr numR k f j a ta tb).aa3 * (k.T * tb)) from rfl).trans (by push_cast <;> ring)
  K23 := (show (fr numR k f j a ta tb).K23 = ((2 : ℤ) : ℝ) * (f.K * (fr numR k f j a ta tb).th) from rfl).trans (by push_cast <;> ring)
  iE := (show (fr numR k f j a ta tb).iE = rroot 1 k.E from rfl).trans (by simp only [rroot1, rroot2])
  t2 := rfl
  t3_ := rfl

/-- the equations of `so` -/
structure Eso (sc : ℝ) (k : SKit ℝ) (f : SPrF ℝ) (j : SPrK ℝ) (c : SCol ℝ) (x : SPhi ℝ) (n : SFr ℝ) (o : SSo ℝ) : Prop where
  A : o.A = sc * x.a_
  B : o.B = sc * x.b_
  c4 : o.c4 = o.A * c.wD
  c5 : o.c5 = o.B * c.wD
  C0 : o.C0 = -(k.T * ((o.A * c.d0) + (o.B * c.e0)))
  C1 : o.C1 = -(k.T * ((o.A * c.d1) + (o.B * c.e1)))
  C2 : o.C2 = (-(o.A * c.d2)) - (o.B * c.e2)
  tE : o.tE = f.t0 * n.iE
  e01 : o.e01 = ((((o.C0 * (o.tE * ((1 : ℝ) - k.s))) + (o.C1 * (f.t0 * (k.B2 + k.B3)))) + ((2 : ℝ) * (o.C2 * (o.tE * k.T)))) + (o.c4 * c.f2)) + (o.c5 * c.f3)
  uB : o.uB = k.u * k.B3
  vB : o.vB = k.v * k.B2
  r2 : o.r2 = (((o.C0 * k.u) + (o.C1 * o.uB)) + o.c4) + (o.c5 * c.r3)
  j2 : o.j2 = (((o.C1 * (o.uB * k.T)) + (o.C2 * k.u)) - (o.c4 * j.x2)) + (o.c5 * c.j3)
  r3 : o.r3 = (o.C0 * k.v) + (o.C1 * o.vB)
  j3 : o.j3 = (o.C1 * (o.vB * k.T)) + (o.C2 * k.v)
  e23 : o.e23 = o.C0 * n.t3
  la : o.la = (2 : ℝ) * (((sc * j.rt) * (k.B2 * k.B3)) * c.wD)
theorem so_E (sc : ℝ) (k : SKit ℝ) (f : SPrF ℝ) (j : SPrK ℝ) (c : SCol ℝ) (x : SPhi ℝ) (n : SFr ℝ) : Eso sc k f j c x n (so numR sc k f j c x n) where
  A := rfl
  B := rfl
  c4 := rfl
  c5 := rfl
  C0 := rfl
  C1 := rfl
  C2 := rfl
  tE := rfl
  e01 := (show (so numR sc k f j c x n).e01 = (((((so numR sc k f j c x n).C0 * ((so numR sc k f j c x n).tE * ((((1 : ℤ) : ℝ) / 2 ^ 0) - k.s))) + ((so numR sc k f j c x n).C1 * (f.t0 * (k.B2 + k.B3)))) + (((2 : ℤ) : ℝ) * ((so numR sc k f j c x n).C2 * ((so numR sc k f j c x n).tE * k.T)))) + ((so numR sc k f j c x n).c4 * c.f2)) + ((so numR sc k f j c x n).c5 * c.f3) from rfl).trans (by push_cast <;> ring)
  uB := rfl
  vB := rfl
  r2 := rfl
  j2 := rfl
  r3 := rfl
  j3 := rfl
  e23 := rfl
  la := (show (so numR sc k f j c x n).la = ((2 : ℤ) : ℝ) * (((sc * j.rt) * (k.B2 * k.B3)) * c.wD) from rfl).trans (by push_cast <;> ring)

/-- the equations of `di` -/
structure Edi (e01 : ℝ) (r2 : ℝ) (j2 : ℝ) (r3 : ℝ) (j3 : ℝ) (k : SKit ℝ) (l : SKitE ℝ) (f : SPrF ℝ) (j : SPrK ℝ) (a : SPrM ℝ) (n : SFr ℝ) (o : SDi ℝ) : Prop where
  s01 : o.s01 = -(((f.K * e01) * n.ip5) * ((1 / 2 : ℝ) * n.th))
  TL2 : o.TL2 = k.T * l.L2
  TL3 : o.TL3 = k.T * l.L3
  S2 : o.S2 = n.K23 * ((r2 * l.R2) - (j2 * o.TL2))
  U2 : o.U2 = n.K23 * ((r2 * o.TL2) + (j2 * l.R2))
  S3 : o.S3 = n.K23 * ((r3 * l.R3) - (j3 * o.TL3))
  U3 : o.U3 = n.K23 * ((r3 * o.TL3) + (j3 * l.R3))
  aT : o.aT = n.i2 * (((j.x2 * o.U2) + o.S2) + (o.s01 * ((1 : ℝ) + (j.x2 * j.x2))))
  bT : o.bT = n.i3 * (((j.x3 * o.U3) + o.S3) + (o.s01 * ((1 : ℝ) + (j.x3 * j.x3))))
  q : o.q = n.iz2 * ((((2 : ℝ) + a.n) * o.aT) - (a.n * o.bT))
  a_ : o.a_ = o.aT - (j.x2 * o.q)
  b_ : o.b_ = o.bT - (j.x3 * o.q)
  q1 : o.q1 = o.s01 - o.q
  a1 : o.a1 = ((o.U2 + (j.x2 * o.s01)) - o.aT) + (n.W2 * o.q)
  b1 : o.b1 = ((o.U3 + (j.x3 * o.s01)) - o.bT) + (n.W3 * o.q)
theorem di_E (e01 : ℝ) (r2 : ℝ) (j2 : ℝ) (r3 : ℝ) (j3 : ℝ) (k : SKit ℝ) (l : SKitE ℝ) (f : SPrF ℝ) (j : SPrK ℝ) (a : SPrM ℝ) (n : SFr ℝ) : Edi e01 r2 j2 r3 j3 k l f j a n (di numR e01 r2 j2 r3 j3 k l f j a n) where
  s01 := (show (di numR e01 r2 j2 r3 j3 k l f j a n).s01 = -(((f.K * e01) * n.ip5) * ((((1 : ℤ) : ℝ) / 2 ^ 1) * n.th)) from rfl).trans (by push_cast <;> ring)
  TL2 := rfl
  TL3 := rfl
  S2 := rfl
  U2 := rfl
  S3 := rfl
  U3 := rfl
  aT := (show (di numR e01 r2 j2 r3 j3 k l f j a n).aT = n.i2 * (((j.x2 * (di numR e01 r2 j2 r3 j3 k l f j a n).U2) + (di numR e01 r2 j2 r3 j3 k l f j a n).S2) + ((di numR e01 r2 j2 r3 j3 k l f j a n).s01 * ((((1 : ℤ) : ℝ) / 2 ^ 0) + (j.x2 * j.x2)))) from rfl).trans (by push_cast <;> ring)
  bT := (show (di numR e01 r2 j2 r3 j3 k l f j a n).bT = n.i3 * (((j.x3 * (di numR e01 r2 j2 r3 j3 k l f j a n).U3) + (di numR e01 r2 j2 r3 j3 k l f j a n).S3) + ((di numR e01 r2 j2 r3 j3 k l f j a n).s01 * ((((1 : ℤ) : ℝ) / 2 ^ 0) + (j.x3 * j.x3)))) from rfl).trans (by push_cast <;> ring)
  q := (show (di numR e01 r2 j2 r3 j3 k l f j a n).q = n.iz2 * ((((((2 : ℤ) : ℝ) / 2 ^ 0) + a.n) * (di numR e01 r2 j2 r3 j3 k l f j a n).aT) - (a.n * (di numR e01 r2 j2 r3 j3 k l f j a n).bT)) from rfl).trans (by push_cast <;> ring)
  a_ := rfl
  b_ := rfl
  q1 := rfl
  a1 := rfl
  b1 := rfl

/-- the equations of `cu` -/
structure Ecu (cr : ℝ) (ci : ℝ) (c2 : ℝ) (c3 : ℝ) (k : SKit ℝ) (l : SKitE ℝ) (f : SPrF ℝ) (a : SPrM ℝ) (r : SPrR ℝ) (n : SFr ℝ) (e : SSo ℝ) (d : SDi ℝ) (o : SCu ℝ) : Prop where
  g2r : o.g2r = (e.r2 * l.R2) - (e.j2 * d.TL2)
  g2i : o.g2i = (e.r2 * d.TL2) + (e.j2 * l.R2)
  g3r : o.g3r = (e.r3 * l.R3) - (e.j3 * d.TL3)
  g3i : o.g3i = (e.r3 * d.TL3) + (e.j3 * l.R3)
  h2r : o.h2r = (((o.g2r * o.g2r) - (o.g2i * o.g2i)) * ((e.r2 * n.p2r) - (e.j2 * n.p2i))) - (((o.g2r * o.g2i) + (o.g2i * o.g2r)) * ((e.r2 * n.p2i) + (e.j2 * n.p2r)))
  h2i : o.h2i = (((o.g2r * o.g2r) - (o.g2i * o.g2i)) * ((e.r2 * n.p2i) + (e.j2 * n.p2r))) + (((o.g2r * o.g2i) + (o.g2i * o.g2r)) * ((e.r2 * n.p2r) - (e.j2 * n.p2i)))
  h3r : o.h3r = (((o.g3r * o.g3r) - (o.g3i * o.g3i)) * ((e.r3 * n.p3r) - (e.j3 * n.p3i))) - (((o.g3r * o.g3i) + (o.g3i * o.g3r)) * ((e.r3 * n.p3i) + (e.j3 * n.p3r)))
  h3i : o.h3i = (((o.g3r * o.g3r) - (o.g3i * o.g3i)) * ((e.r3 * n.p3i) + (e.j3 * n.p3r))) + (((o.g3r * o.g3i) + (o.g3i * o.g3r)) * ((e.r3 * n.p3r) - (e.j3 * n.p3i)))
  c01 : o.c01 = (e.e01 * e.e01) * (e.e01 * n.ip8)
  c23 : o.c23 = (e.e23 * e.e23) * (e.e23 * n.ga8)
  A : o.A = ((o.c01 + ((2 : ℝ) * (a.m * o.h2r))) + ((2 : ℝ) * (a.n * o.h3r))) + ((a.m * a.n) * o.c23)
  w2r : o.w2r = (d.a_ * d.a1) - (d.q * d.q1)
  w2i : o.w2i = (d.a_ * d.q1) + (d.q * d.a1)
  w3r : o.w3r = (d.b_ * d.b1) - (d.q * d.q1)
  w3i : o.w3i = (d.b_ * d.q1) + (d.q * d.b1)
  B : o.B = ((((-4 : ℝ) * (e.e01 * (d.q * d.q1))) + ((2 : ℝ) * (a.m * ((e.r2 * o.w2r) - (e.j2 * o.w2i))))) + ((2 : ℝ) * (a.n * ((e.r3 * o.w3r) - (e.j3 * o.w3i))))) + ((a.m * a.n) * (e.e23 * ((d.b_ - d.a_) * (d.b1 - d.a1))))
  yr : o.yr = (1 / 4 : ℝ) * ((r.R * r.R) - (r.J * r.J))
  yi : o.yi = -((1 / 2 : ℝ) * (r.R * r.J))
  zr : o.zr = (o.yr * ((d.a_ * d.a_) - (d.q * d.q))) - (o.yi * ((d.a_ * d.q) + (d.q * d.a_)))
  zi : o.zi = (o.yr * ((d.a_ * d.q) + (d.q * d.a_))) + (o.yi * ((d.a_ * d.a_) - (d.q * d.q)))
  dd : o.dd = d.a_ - d.b_
  L : o.L = ((2 : ℝ) * ((cr * o.zr) - (ci * o.zi))) + ((a.n * c3) * ((o.dd * o.dd) * (a.z3⁻¹)))
  Th : o.Th = (((-10 : ℝ) * (f.K * o.A)) + ((-54 : ℝ) * o.B)) + ((81 : ℝ) * ((1 / 2 : ℝ) * ((a.M * a.M) * (e.la * o.L))))
theorem cu_E (cr : ℝ) (ci : ℝ) (c2 : ℝ) (c3 : ℝ) (k : SKit ℝ) (l : SKitE ℝ) (f : SPrF ℝ) (a : SPrM ℝ) (r : SPrR ℝ) (n : SFr ℝ) (e : SSo ℝ) (d : SDi ℝ) : Ecu cr ci c2 c3 k l f a r n e d (cu numR cr ci c2 c3 k l f a r n e d) where
  g2r := rfl
  g2i := rfl
  g3r := rfl
  g3i := rfl
  h2r := rfl
  h2i := rfl
  h3r := rfl
  h3i := rfl
  c01 := rfl
  c23 := rfl
  A := (show (cu numR cr ci c2 c3 k l f a r n e d).A = (((cu numR cr ci c2 c3 k l f a r n e d).c01 + (((2 : ℤ) : ℝ) * (a.m * (cu numR cr ci c2 c3 k l f a r n e d).h2r))) + (((2 : ℤ) : ℝ) * (a.n * (cu numR cr ci c2 c3 k l f a r n e d).h3r))) + ((a.m * a.n) * (cu numR cr ci c2 c3 k l f a r n e d).c23) from rfl).trans (by push_cast <;> ring)
  w2r := rfl
  w2i := rfl
  w3r := rfl
  w3i := rfl
  B := (show (cu numR cr ci c2 c3 k l f a r n e d).B = (((((-4 : ℤ) : ℝ) * (e.e01 * (d.q * d.q1))) + (((2 : ℤ) : ℝ) * (a.m * ((e.r2 * (cu numR cr ci c2 c3 k l f a r n e d).w2r) - (e.j2 * (cu numR cr ci c2 c3 k l f a r n e d).w2i))))) + (((2 : ℤ) : ℝ) * (a.n * ((e.r3 * (cu numR cr ci c2 c3 k l f a r n e d).w3r) - (e.j3 * (cu numR cr ci c2 c3 k l f a r n e d).w3i))))) + ((a.m * a.n) * (e.e23 * ((d.b_ - d.a_) * (d.b1 - d.a1)))) from rfl).trans (by push_cast <;> ring)
  yr := (show (cu numR cr ci c2 c3 k l f a r n e d).yr = (((1 : ℤ) : ℝ) / 2 ^ 2) * ((r.R * r.R) - (r.J * r.J)) from rfl).trans (by push_cast <;> ring)
  yi := (show (cu numR cr ci c2 c3 k l f a r n e d).yi = -((((1 : ℤ) : ℝ) / 2 ^ 1) * (r.R * r.J)) from rfl).trans (by push_cast <;> ring)
  zr := rfl
  zi := rfl
  dd := rfl
  L := (show (cu numR cr ci c2 c3 k l f a r n e d).L = (((2 : ℤ) : ℝ) * ((cr * (cu numR cr ci c2 c3 k l f a r n e d).zr) - (ci * (cu numR cr ci c2 c3 k l f a r n e d).zi))) + ((a.n * c3) * (((cu numR cr ci c2 c3 k l f a r n e d).dd * (cu numR cr ci c2 c3 k l f a r n e d).dd) * (rroot 1 a.z3))) from rfl).trans (by simp only [rroot1, rroot2]; push_cast <;> ring)
  Th := (show (cu numR cr ci c2 c3 k l f a r n e d).Th = ((((-10 : ℤ) : ℝ) * (f.K * (cu numR cr ci c2 c3 k l f a r n e d).A)) + (((-54 : ℤ) : ℝ) * (cu numR cr ci c2 c3 k l f a r n e d).B)) + (((81 : ℤ) : ℝ) * ((((1 : ℤ) : ℝ) / 2 ^ 1) * ((a.M * a.M) * (e.la * (cu numR cr ci c2 c3 k l f a r n e d).L)))) from rfl).trans (by push_cast <;> ring)

/-- the equations of `ac7` -/
structure Eac7 (k : SKit ℝ) (j : SPrK ℝ) (a : SPrM ℝ) (r : SPrR ℝ) (n : SFr ℝ) (w : SPw ℝ) (t3 : ℝ) (o : SAc7 ℝ) : Prop where
  dW : o.dW = n.eta * k.d
  w2 : o.w2 = ((2 : ℝ) * n.W2) + (a.n * o.dW)
  w3 : o.w3 = ((2 : ℝ) * n.W3) - (a.m * o.dW)
  w0 : o.w0 = (a.m * n.W2) + (a.n * n.W3)
  At : o.At = (((a.M * r.R) + (o.w0 * r.J)) + (o.w2 * r.t2)) - (o.w3 * t3)
  Ct : o.Ct = (((2 : ℝ) * w.ci) + (a.m * w.c2)) - (a.n * w.c3)
theorem ac7_E (k : SKit ℝ) (j : SPrK ℝ) (a : SPrM ℝ) (r : SPrR ℝ) (n : SFr ℝ) (w : SPw ℝ) (t3 : ℝ) : Eac7 k j a r n w t3 (ac7 numR k j a r n w t3) where
  dW := rfl
  w2 := (show (ac7 numR k j a r n w t3).w2 = (((2 : ℤ) : ℝ) * n.W2) + (a.n * (ac7 numR k j a r n w t3).dW) from rfl).trans (by push_cast <;> ring)
  w3 := (show (ac7 numR k j a r n w t3).w3 = (((2 : ℤ) : ℝ) * n.W3) - (a.m * (ac7 numR k j a r n w t3).dW) from rfl).trans (by push_cast <;> ring)
  w0 := rfl
  At := rfl
  Ct := (show (ac7 numR k j a r n w t3).Ct = ((((2 : ℤ) : ℝ) * w.ci) + (a.m * w.c2)) - (a.n * w.c3) from rfl).trans (by push_cast <;> ring)

/-- the equations of `ac8` -/
structure Eac8 (k : SKit ℝ) (j : SPrK ℝ) (a : SPrM ℝ) (r : SPrR ℝ) (n : SFr ℝ) (w : SPw ℝ) (t3 : ℝ) (o : SAc7 ℝ) : Prop where
  dW : o.dW = n.eta * k.d
  w2 : o.w2 = ((2 : ℝ) * n.W2) + (a.n * o.dW)
  w3 : o.w3 = ((2 : ℝ) * n.W3) - (a.m * o.dW)
  w0 : o.w0 = (a.m * n.W2) + (a.n * n.W3)
  At : o.At = (((a.M * r.R) + (o.w0 * r.J)) - (o.w2 * r.t2)) - (o.w3 * t3)
  Ct : o.Ct = (((2 : ℝ) * w.ci) - (a.m * w.c2)) - (a.n * w.c3)
theorem ac8_E (k : SKit ℝ) (j : SPrK ℝ) (a : SPrM ℝ) (r : SPrR ℝ) (n : SFr ℝ) (w : SPw ℝ) (t3 : ℝ) : Eac8 k j a r n w t3 (ac8 numR k j a r n w t3) where
  dW := rfl
  w2 := (show (ac8 numR k j a r n w t3).w2 = (((2 : ℤ) : ℝ) * n.W2) + (a.n * (ac8 numR k j a r n w t3).dW) from rfl).trans (by push_cast <;> ring)
  w3 := (show (ac8 numR k j a r n w t3).w3 = (((2 : ℤ) : ℝ) * n.W3) - (a.m * (ac8 numR k j a r n w t3).dW) from rfl).trans (by push_cast <;> ring)
  w0 := rfl
  At := rfl
  Ct := (show (ac8 numR k j a r n w t3).Ct = ((((2 : ℤ) : ℝ) * w.ci) - (a.m * w.c2)) - (a.n * w.c3) from rfl).trans (by push_cast <;> ring)

/-- the equations of `a4` -/
structure Ea4 (k : SKit ℝ) (f : SPrF ℝ) (a : SPrM ℝ) (n : SFr ℝ) (e : SSo ℝ) (z : SCu ℝ) (c : SAc7 ℝ) (o : SA4 ℝ) : Prop where
  s4 : o.s4 = ((1 : ℝ) + ((2 : ℝ) * (a.m + a.n))) + (a.m * a.n)
  H : o.H = ((((1 / 2 : ℝ) * f.iq) + ((2 : ℝ) * (a.m * k.a2))) + ((2 : ℝ) * (a.n * k.a3))) + ((a.m * a.n) * (n.ga⁻¹))
  is4 : o.is4 = o.s4⁻¹
  cr : o.cr = o.H * o.is4
  Pc : o.Pc = (22 : ℝ) + ((-3 : ℝ) * o.cr)
  Qc : o.Qc = (9 : ℝ) * (o.cr + (-1 : ℝ))
  cm : o.cm = ((31 : ℝ) * (1 : ℝ)) + ((-12 : ℝ) * o.cr)
  n3 : o.n3 = (a.n * a.n) * a.n
  P2 : o.P2 = o.Pc * o.Pc
  Q2 : o.Q2 = o.Qc * o.Qc
  C1 : o.C1 = -(c.Ct * (o.n3⁻¹))
  MM : o.MM = a.M * a.M
  KM : o.KM = f.K * o.MM
  C3 : o.C3 = ((o.C1 * o.KM) * (o.C1 * o.KM)) * (o.C1 * o.KM)
  A2 : o.A2 = c.At * c.At
  E1 : o.E1 = ((-64 : ℝ) * (o.P2 * (o.A2 * c.At))) - (o.Q2 * o.C3)
  il : o.il = f.K * ((e.la * o.n3)⁻¹)
  kt : o.kt = ((o.il * o.il) * o.il) * (z.Th * o.MM)
  sm : o.sm = (1 / 4096 : ℝ)
  F : o.F = ((-108 : ℝ) * (o.sm * (c.At * o.P2))) - ((o.sm * (o.Q2 * o.MM)) * o.kt)
  G : o.G = (o.sm * (o.Q2 * o.C3)) * (o.sm * (o.P2 * o.P2))
  E2 : o.E2 = ((o.F * o.F) * o.F) + ((-19683 : ℝ) * (o.sm * o.G))
theorem a4_E (k : SKit ℝ) (f : SPrF ℝ) (a : SPrM ℝ) (n : SFr ℝ) (e : SSo ℝ) (z : SCu ℝ) (c : SAc7 ℝ) : Ea4 k f a n e z c (a4 numR k f a n e z c) where
  s4 := (show (a4 numR k f a n e z c).s4 = ((((1 : ℤ) : ℝ) / 2 ^ 0) + (((2 : ℤ) : ℝ) * (a.m + a.n))) + (a.m * a.n) from rfl).trans (by push_cast <;> ring)
  H := (show (a4 numR k f a n e z c).H = ((((((1 : ℤ) : ℝ) / 2 ^ 1) * f.iq) + (((2 : ℤ) : ℝ) * (a.m * k.a2))) + (((2 : ℤ) : ℝ) * (a.n * k.a3))) + ((a.m * a.n) * (rroot 1 n.ga)) from rfl).trans (by simp only [rroot1, rroot2]; push_cast <;> ring)
  is4 := (show (a4 numR k f a n e z c).is4 = rroot 1 (a4 numR k f a n e z c).s4 from rfl).trans (by simp only [rroot1, rroot2])
  cr := rfl
  Pc := (show (a4 numR k f a n e z c).Pc = (((22 : ℤ) : ℝ) / 2 ^ 0) + (((-3 : ℤ) : ℝ) * (a4 numR k f a n e z c).cr) from rfl).trans (by push_cast <;> ring)
  Qc := (show (a4 numR k f a n e z c).Qc = ((9 : ℤ) : ℝ) * ((a4 numR k f a n e z c).cr + (((-1 : ℤ) : ℝ) / 2 ^ 0)) from rfl).trans (by push_cast <;> ring)
  cm := (show (a4 numR k f a n e z c).cm = (((31 : ℤ) : ℝ) * (((1 : ℤ) : ℝ) / 2 ^ 0)) + (((-12 : ℤ) : ℝ) * (a4 numR k f a n e z c).cr) from rfl).trans (by push_cast <;> ring)
  n3 := rfl
  P2 := rfl
  Q2 := rfl
  C1 := (show (a4 numR k f a n e z c).C1 = -(c.Ct * (rroot 1 (a4 numR k f a n e z c).n3)) from rfl).trans (by simp only [rroot1, rroot2])
  MM := rfl
  KM := rfl
  C3 := rfl
  A2 := rfl
  E1 := (show (a4 numR k f a n e z c).E1 = (((-64 : ℤ) : ℝ) * ((a4 numR k f a n e z c).P2 * ((a4 numR k f a n e z c).A2 * c.At))) - ((a4 numR k f a n e z c).Q2 * (a4 numR k f a n e z c).C3) from rfl).trans (by push_cast <;> ring)
  il := (show (a4 numR k f a n e z c).il = f.K * (rroot 1 (e.la * (a4 numR k f a n e z c).n3)) from rfl).trans (by simp only [rroot1, rroot2])
  kt := rfl
  sm := (show (a4 numR k f a n e z c).sm = ((1 : ℤ) : ℝ) / 2 ^ 12 from rfl).trans (by push_cast <;> ring)
  F := (show (a4 numR k f a n e z c).F = (((-108 : ℤ) : ℝ) * ((a4 numR k f a n e z c).sm * (c.At * (a4 numR k f a n e z c).P2))) - (((a4 numR k f a n e z c).sm * ((a4 numR k f a n e z c).Q2 * (a4 numR k f a n e z c).MM)) * (a4 numR k f a n e z c).kt) from rfl).trans (by push_cast <;> ring)
  G := rfl
  E2 := (show (a4 numR k f a n e z c).E2 = (((a4 numR k f a n e z c).F * (a4 numR k f a n e z c).F) * (a4 numR k f a n e z c).F) + (((-19683 : ℤ) : ℝ) * ((a4 numR k f a n e z c).sm * (a4 numR k f a n e z c).G)) from rfl).trans (by push_cast <;> ring)

end KSL

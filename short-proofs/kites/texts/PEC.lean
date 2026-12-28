import PE

set_option autoImplicit false
set_option linter.all false

/-!
# PEC.lean (written by a program out of KP.lean)

The stages of the charts over the real numbers, written out as in PE.lean.
-/

namespace KSL

open KS

/-- the equations of `body` -/
structure Ebody (s : ℝ) (t : ℝ) (o : SBody ℝ) : Prop where
  st : o.st = s * t
  z : o.z = o.st * t
  q : o.q = (((1 : ℝ) + ((-3 : ℝ) * t)) + ((-3 : ℝ) * o.z)) + (o.z * t)
  D : o.D = (1 : ℝ) + o.z
  La : o.La = ((1 : ℝ) + ((2 : ℝ) * o.st)) - o.z
  w : o.w = rroot 3 o.q
  w2 : o.w2 = o.w * o.w
  rr : o.rr = o.q * o.w2
  iD : o.iD = o.D⁻¹
  e : o.e = o.rr * o.iD
  ee : o.ee = o.e * o.e
  i : o.i = (-2 : ℝ) * (t * o.ee)
  J : o.J = o.ee * o.La
  u : o.u = (t * ((3 : ℝ) - o.z)) * (o.w2 * o.w)
theorem body_E (s : ℝ) (t : ℝ) : Ebody s t (body numR s t) where
  st := rfl
  z := rfl
  q := (show (body numR s t).q = (((((1 : ℤ) : ℝ) / 2 ^ 0) + (((-3 : ℤ) : ℝ) * t)) + (((-3 : ℤ) : ℝ) * (body numR s t).z)) + ((body numR s t).z * t) from rfl).trans (by push_cast <;> ring)
  D := (show (body numR s t).D = (((1 : ℤ) : ℝ) / 2 ^ 0) + (body numR s t).z from rfl).trans (by push_cast <;> ring)
  La := (show (body numR s t).La = ((((1 : ℤ) : ℝ) / 2 ^ 0) + (((2 : ℤ) : ℝ) * (body numR s t).st)) - (body numR s t).z from rfl).trans (by push_cast <;> ring)
  w := (show (body numR s t).w = rroot 3 (body numR s t).q from rfl).trans (by simp only [rroot1, rroot2])
  w2 := rfl
  rr := rfl
  iD := (show (body numR s t).iD = rroot 1 (body numR s t).D from rfl).trans (by simp only [rroot1, rroot2])
  e := rfl
  ee := rfl
  i := (show (body numR s t).i = ((-2 : ℤ) : ℝ) * (t * (body numR s t).ee) from rfl).trans (by push_cast <;> ring)
  J := rfl
  u := (show (body numR s t).u = (t * ((((3 : ℤ) : ℝ) / 2 ^ 0) - (body numR s t).z)) * ((body numR s t).w2 * (body numR s t).w) from rfl).trans (by push_cast <;> ring)

/-- the equations of `poly` -/
structure Epoly (s : ℝ) (t : ℝ) (o : SPoly ℝ) : Prop where
  st : o.st = s * t
  z : o.z = o.st * t
  q : o.q = (((1 : ℝ) + ((-3 : ℝ) * t)) + ((-3 : ℝ) * o.z)) + (o.z * t)
  D : o.D = (1 : ℝ) + o.z
  La : o.La = ((1 : ℝ) + ((2 : ℝ) * o.st)) - o.z
  W : o.W = ((1 : ℝ) + s) * (o.D * o.D)
  pj : o.pj = ((o.W * o.W) * o.W) + ((-64 : ℝ) * ((o.q * o.q) * ((o.La * o.La) * o.La)))
theorem poly_E (s : ℝ) (t : ℝ) : Epoly s t (poly numR s t) where
  st := rfl
  z := rfl
  q := (show (poly numR s t).q = (((((1 : ℤ) : ℝ) / 2 ^ 0) + (((-3 : ℤ) : ℝ) * t)) + (((-3 : ℤ) : ℝ) * (poly numR s t).z)) + ((poly numR s t).z * t) from rfl).trans (by push_cast <;> ring)
  D := (show (poly numR s t).D = (((1 : ℤ) : ℝ) / 2 ^ 0) + (poly numR s t).z from rfl).trans (by push_cast <;> ring)
  La := (show (poly numR s t).La = ((((1 : ℤ) : ℝ) / 2 ^ 0) + (((2 : ℤ) : ℝ) * (poly numR s t).st)) - (poly numR s t).z from rfl).trans (by push_cast <;> ring)
  W := (show (poly numR s t).W = ((((1 : ℤ) : ℝ) / 2 ^ 0) + s) * ((poly numR s t).D * (poly numR s t).D) from rfl).trans (by push_cast <;> ring)
  pj := (show (poly numR s t).pj = (((poly numR s t).W * (poly numR s t).W) * (poly numR s t).W) + (((-64 : ℤ) : ℝ) * (((poly numR s t).q * (poly numR s t).q) * (((poly numR s t).La * (poly numR s t).La) * (poly numR s t).La))) from rfl).trans (by push_cast <;> ring)

/-- the equations of `corn` -/
structure Ecorn (a : SPoly ℝ) (o : SCorn ℝ) : Prop where
  c : o.c = ((531441 / 16777216 : ℝ) * (a.q * a.q)) - ((a.D * a.D) * a.D)
theorem corn_E (a : SPoly ℝ) : Ecorn a (corn numR a) where
  c := (show (corn numR a).c = ((((531441 : ℤ) : ℝ) / 2 ^ 24) * (a.q * a.q)) - ((a.D * a.D) * a.D) from rfl).trans (by push_cast <;> ring)

/-- the equations of `chA` -/
structure EchA (s : ℝ) (a : ℝ) (b : ℝ) (c : SBody ℝ) (e : SBody ℝ) (o : SChA ℝ) : Prop where
  E : o.E = (1 : ℝ) + s
  De : o.De = b - a
  ab : o.ab = a + b
  sab : o.sab = s * o.ab
  q23 : o.q23 = (((-3 : ℝ) + ((-3 : ℝ) * o.sab)) + (o.sab * o.ab)) - (c.st * b)
  ir : o.ir = (((c.rr * c.rr) + (c.rr * e.rr)) + (e.rr * e.rr))⁻¹
  dr : o.dr = o.q23 * o.ir
  de : o.de = ((o.dr * c.D) - (c.rr * o.sab)) * (c.iD * e.iD)
  dee : o.dee = o.de * (c.e + e.e)
  dt : o.dt = ((2 : ℝ) * e.ee) + ((2 : ℝ) * (a * o.dee))
  d : o.d = o.De * o.dt
  jt : o.jt = (-(o.dee * c.La)) - (e.ee * (((2 : ℝ) * s) - o.sab))
  dis : o.dis = o.dt * (c.i + e.i)
  c2 : o.c2 = ((4 : ℝ) * o.jt) + ((4 : ℝ) * (o.E * o.dt))
  c1 : o.c1 = (((4 : ℝ) * (o.jt * e.i)) + ((-4 : ℝ) * (e.J * o.dt))) + (o.E * o.dis)
  c0 : o.c0 = (o.jt * (e.i * e.i)) - (e.J * o.dis)
  di : o.di = (o.c1 * o.c1) + ((-4 : ℝ) * (o.c2 * o.c0))
  rt : o.rt = o.di * ((Real.sqrt o.di)⁻¹)
  ka : o.ka = (o.rt - o.c1) * (((2 : ℝ) * o.c2)⁻¹)
  kan : o.kan = o.ka
  S22 : o.S22 = c.J - (o.E * o.ka)
  B2 : o.B2 = c.i + ((2 : ℝ) * o.ka)
  B3 : o.B3 = e.i + ((2 : ℝ) * o.ka)
theorem chA_E (s : ℝ) (a : ℝ) (b : ℝ) (c : SBody ℝ) (e : SBody ℝ) : EchA s a b c e (chA numR s a b c e) where
  E := (show (chA numR s a b c e).E = (((1 : ℤ) : ℝ) / 2 ^ 0) + s from rfl).trans (by push_cast <;> ring)
  De := rfl
  ab := rfl
  sab := rfl
  q23 := (show (chA numR s a b c e).q23 = (((((-3 : ℤ) : ℝ) / 2 ^ 0) + (((-3 : ℤ) : ℝ) * (chA numR s a b c e).sab)) + ((chA numR s a b c e).sab * (chA numR s a b c e).ab)) - (c.st * b) from rfl).trans (by push_cast <;> ring)
  ir := (show (chA numR s a b c e).ir = rroot 1 (((c.rr * c.rr) + (c.rr * e.rr)) + (e.rr * e.rr)) from rfl).trans (by simp only [rroot1, rroot2])
  dr := rfl
  de := rfl
  dee := rfl
  dt := (show (chA numR s a b c e).dt = (((2 : ℤ) : ℝ) * e.ee) + (((2 : ℤ) : ℝ) * (a * (chA numR s a b c e).dee)) from rfl).trans (by push_cast <;> ring)
  d := rfl
  jt := (show (chA numR s a b c e).jt = (-((chA numR s a b c e).dee * c.La)) - (e.ee * ((((2 : ℤ) : ℝ) * s) - (chA numR s a b c e).sab)) from rfl).trans (by push_cast <;> ring)
  dis := rfl
  c2 := (show (chA numR s a b c e).c2 = (((4 : ℤ) : ℝ) * (chA numR s a b c e).jt) + (((4 : ℤ) : ℝ) * ((chA numR s a b c e).E * (chA numR s a b c e).dt)) from rfl).trans (by push_cast <;> ring)
  c1 := (show (chA numR s a b c e).c1 = ((((4 : ℤ) : ℝ) * ((chA numR s a b c e).jt * e.i)) + (((-4 : ℤ) : ℝ) * (e.J * (chA numR s a b c e).dt))) + ((chA numR s a b c e).E * (chA numR s a b c e).dis) from rfl).trans (by push_cast <;> ring)
  c0 := rfl
  di := (show (chA numR s a b c e).di = ((chA numR s a b c e).c1 * (chA numR s a b c e).c1) + (((-4 : ℤ) : ℝ) * ((chA numR s a b c e).c2 * (chA numR s a b c e).c0)) from rfl).trans (by push_cast <;> ring)
  rt := (show (chA numR s a b c e).rt = (chA numR s a b c e).di * (rroot 2 (chA numR s a b c e).di) from rfl).trans (by simp only [rroot1, rroot2])
  ka := (show (chA numR s a b c e).ka = ((chA numR s a b c e).rt - (chA numR s a b c e).c1) * (rroot 1 (((2 : ℤ) : ℝ) * (chA numR s a b c e).c2)) from rfl).trans (by simp only [rroot1, rroot2]; push_cast <;> ring)
  kan := rfl
  S22 := rfl
  B2 := (show (chA numR s a b c e).B2 = c.i + (((2 : ℤ) : ℝ) * (chA numR s a b c e).ka) from rfl).trans (by push_cast <;> ring)
  B3 := (show (chA numR s a b c e).B3 = e.i + (((2 : ℤ) : ℝ) * (chA numR s a b c e).ka) from rfl).trans (by push_cast <;> ring)

/-- the equations of `bodyE` -/
structure EbodyE (b : SBody ℝ) (t : ℝ) (o : SBodyE ℝ) : Prop where
  zz : o.zz = b.z * b.z
  e5 : o.e5 = (b.ee * b.ee) * b.e
  R : o.R = o.e5 * (((1 : ℝ) + ((-10 : ℝ) * b.z)) + ((5 : ℝ) * o.zz))
  L : o.L = -((t * o.e5) * (((5 : ℝ) + ((-10 : ℝ) * b.z)) + o.zz))
  et : o.et = (-8 : ℝ) * (((t * t) * t) * ((b.ee * (((5 : ℝ) + ((-2 : ℝ) * b.z)) + o.zz)) * ((b.iD * b.iD) * b.iD)))
theorem bodyE_E (b : SBody ℝ) (t : ℝ) : EbodyE b t (bodyE numR b t) where
  zz := rfl
  e5 := rfl
  R := (show (bodyE numR b t).R = (bodyE numR b t).e5 * (((((1 : ℤ) : ℝ) / 2 ^ 0) + (((-10 : ℤ) : ℝ) * b.z)) + (((5 : ℤ) : ℝ) * (bodyE numR b t).zz)) from rfl).trans (by push_cast <;> ring)
  L := (show (bodyE numR b t).L = -((t * (bodyE numR b t).e5) * (((((5 : ℤ) : ℝ) / 2 ^ 0) + (((-10 : ℤ) : ℝ) * b.z)) + (bodyE numR b t).zz)) from rfl).trans (by push_cast <;> ring)
  et := (show (bodyE numR b t).et = ((-8 : ℤ) : ℝ) * (((t * t) * t) * ((b.ee * (((((5 : ℤ) : ℝ) / 2 ^ 0) + (((-2 : ℤ) : ℝ) * b.z)) + (bodyE numR b t).zz)) * ((b.iD * b.iD) * b.iD))) from rfl).trans (by push_cast <;> ring)

/-- the equations of `chZ` -/
structure EchZ (p : ℝ) (dk : ℝ) (b : ℝ) (o : SChZ ℝ) : Prop where
  r33 : o.r33 = (1 : ℝ) + ((-3 : ℝ) * b)
  wr : o.wr = rroot 3 o.r33
  rs : o.rs = o.r33 * (o.wr * o.wr)
  rr2 : o.rr2 = o.rs * o.rs
  kap : o.kap = o.rr2 + dk
  p2 : o.p2 = p * p
  p3 : o.p3 = o.p2 * p
  c2 : o.c2 = o.p2 * o.kap
  d2 : o.d2 = (1 : ℝ) - (o.c2 * o.c2)
theorem chZ_E (p : ℝ) (dk : ℝ) (b : ℝ) : EchZ p dk b (chZ numR p dk b) where
  r33 := (show (chZ numR p dk b).r33 = (((1 : ℤ) : ℝ) / 2 ^ 0) + (((-3 : ℤ) : ℝ) * b) from rfl).trans (by push_cast <;> ring)
  wr := (show (chZ numR p dk b).wr = rroot 3 (chZ numR p dk b).r33 from rfl).trans (by simp only [rroot1, rroot2])
  rs := rfl
  rr2 := rfl
  kap := rfl
  p2 := rfl
  p3 := rfl
  c2 := rfl
  d2 := (show (chZ numR p dk b).d2 = (((1 : ℤ) : ℝ) / 2 ^ 0) - ((chZ numR p dk b).c2 * (chZ numR p dk b).c2) from rfl).trans (by push_cast <;> ring)

/-- the equations of `chC` -/
structure EchC (z : SChZ ℝ) (p : ℝ) (s2 : ℝ) (o : SChC ℝ) : Prop where
  ch : o.ch = (1 / 2 : ℝ) * ((1 : ℝ) + z.c2)
  ic : o.ic = (Real.sqrt o.ch)⁻¹
  co : o.co = o.ch * o.ic
  si : o.si = (1 / 2 : ℝ) * (s2 * o.ic)
  c3 : o.c3 = o.co * (((2 : ℝ) * z.c2) + (-1 : ℝ))
  t21 : o.t21 = ((2 : ℝ) * z.c2) + (1 : ℝ)
  s3 : o.s3 = o.si * o.t21
  uh : o.uh = (1 : ℝ) - (z.p3 * o.c3)
  iu : o.iu = o.uh⁻¹
  Th : o.Th = -(o.s3 * o.iu)
  T : o.T = z.p3 * o.Th
  s : o.s = o.T * o.T
  E : o.E = (1 : ℝ) + o.s
  u : o.u = -o.uh
  i2h : o.i2h = (2 : ℝ) * (o.co * (o.uh * (o.t21⁻¹)))
  ip : o.ip = p⁻¹
  ip2 : o.ip2 = o.ip * o.ip
  ip5 : o.ip5 = (o.ip2 * o.ip2) * o.ip
  i2 : o.i2 = o.ip5 * o.i2h
  pch : o.pch = p * (-(o.Th * s2))
  J2 : o.J2 = z.kap - o.pch
  ii : o.ii = (z.p2 * z.p3) * (o.iu * (((1 / 2 : ℝ) * o.t21) * o.ic))
  ij : o.ij = o.ii * o.ii
theorem chC_E (z : SChZ ℝ) (p : ℝ) (s2 : ℝ) : EchC z p s2 (chC numR z p s2) where
  ch := (show (chC numR z p s2).ch = (((1 : ℤ) : ℝ) / 2 ^ 1) * ((((1 : ℤ) : ℝ) / 2 ^ 0) + z.c2) from rfl).trans (by push_cast <;> ring)
  ic := (show (chC numR z p s2).ic = rroot 2 (chC numR z p s2).ch from rfl).trans (by simp only [rroot1, rroot2])
  co := rfl
  si := (show (chC numR z p s2).si = (((1 : ℤ) : ℝ) / 2 ^ 1) * (s2 * (chC numR z p s2).ic) from rfl).trans (by push_cast <;> ring)
  c3 := (show (chC numR z p s2).c3 = (chC numR z p s2).co * ((((2 : ℤ) : ℝ) * z.c2) + (((-1 : ℤ) : ℝ) / 2 ^ 0)) from rfl).trans (by push_cast <;> ring)
  t21 := (show (chC numR z p s2).t21 = (((2 : ℤ) : ℝ) * z.c2) + (((1 : ℤ) : ℝ) / 2 ^ 0) from rfl).trans (by push_cast <;> ring)
  s3 := rfl
  uh := (show (chC numR z p s2).uh = (((1 : ℤ) : ℝ) / 2 ^ 0) - (z.p3 * (chC numR z p s2).c3) from rfl).trans (by push_cast <;> ring)
  iu := (show (chC numR z p s2).iu = rroot 1 (chC numR z p s2).uh from rfl).trans (by simp only [rroot1, rroot2])
  Th := rfl
  T := rfl
  s := rfl
  E := (show (chC numR z p s2).E = (((1 : ℤ) : ℝ) / 2 ^ 0) + (chC numR z p s2).s from rfl).trans (by push_cast <;> ring)
  u := rfl
  i2h := (show (chC numR z p s2).i2h = ((2 : ℤ) : ℝ) * ((chC numR z p s2).co * ((chC numR z p s2).uh * (rroot 1 (chC numR z p s2).t21))) from rfl).trans (by simp only [rroot1, rroot2]; push_cast <;> ring)
  ip := (show (chC numR z p s2).ip = rroot 1 p from rfl).trans (by simp only [rroot1, rroot2])
  ip2 := rfl
  ip5 := rfl
  i2 := rfl
  pch := rfl
  J2 := rfl
  ii := (show (chC numR z p s2).ii = (z.p2 * z.p3) * ((chC numR z p s2).iu * (((((1 : ℤ) : ℝ) / 2 ^ 1) * (chC numR z p s2).t21) * (chC numR z p s2).ic)) from rfl).trans (by push_cast <;> ring)
  ij := rfl

/-- the equations of `chD` -/
structure EchD (z : SChZ ℝ) (c : SChC ℝ) (dk : ℝ) (b : ℝ) (e : SBody ℝ) (o : SChD ℝ) : Prop where
  bb : o.bb = b * b
  ig : o.ig = (((e.rr * e.rr) + (e.rr * z.rs)) + z.rr2)⁻¹
  g : o.g = (o.bb * (b + (-3 : ℝ))) * ((e.rr + z.rs) * o.ig)
  de : o.de = ((o.g * e.La) + (z.rr2 * ((((2 : ℝ) * b) + ((-3 : ℝ) * o.bb)) - (e.z * o.bb)))) * (e.iD * e.iD)
  ie : o.ie = e.i * e.i
  C1 : o.C1 = (c.E + ((-4 : ℝ) * (e.J * c.ii))) + (c.ij * (((4 : ℝ) * (c.J2 * e.i)) - (c.E * o.ie)))
  C0 : o.C0 = e.J - (c.ij * (c.J2 * o.ie))
  C2 : o.C2 = ((4 : ℝ) * (c.E * c.ii)) + ((4 : ℝ) * (c.ij * ((c.J2 - e.J) - (c.E * e.i))))
  di : o.di = (o.C1 * o.C1) + ((4 : ℝ) * (o.C2 * o.C0))
  rt : o.rt = o.di * ((Real.sqrt o.di)⁻¹)
  ka : o.ka = (2 : ℝ) * (o.C0 * ((o.C1 + o.rt)⁻¹))
  B2 : o.B2 = c.i2 + ((2 : ℝ) * o.ka)
  B3 : o.B3 = e.i + ((2 : ℝ) * o.ka)
  d : o.d = c.i2 - e.i
  x : o.x = o.B3 * (o.B2⁻¹)
  S22 : o.S22 = ((dk - c.pch) - (c.s * o.de)) * (((1 : ℝ) - (o.x * o.x))⁻¹)
theorem chD_E (z : SChZ ℝ) (c : SChC ℝ) (dk : ℝ) (b : ℝ) (e : SBody ℝ) : EchD z c dk b e (chD numR z c dk b e) where
  bb := rfl
  ig := (show (chD numR z c dk b e).ig = rroot 1 (((e.rr * e.rr) + (e.rr * z.rs)) + z.rr2) from rfl).trans (by simp only [rroot1, rroot2])
  g := (show (chD numR z c dk b e).g = ((chD numR z c dk b e).bb * (b + (((-3 : ℤ) : ℝ) / 2 ^ 0))) * ((e.rr + z.rs) * (chD numR z c dk b e).ig) from rfl).trans (by push_cast <;> ring)
  de := (show (chD numR z c dk b e).de = (((chD numR z c dk b e).g * e.La) + (z.rr2 * (((((2 : ℤ) : ℝ) * b) + (((-3 : ℤ) : ℝ) * (chD numR z c dk b e).bb)) - (e.z * (chD numR z c dk b e).bb)))) * (e.iD * e.iD) from rfl).trans (by push_cast <;> ring)
  ie := rfl
  C1 := (show (chD numR z c dk b e).C1 = (c.E + (((-4 : ℤ) : ℝ) * (e.J * c.ii))) + (c.ij * ((((4 : ℤ) : ℝ) * (c.J2 * e.i)) - (c.E * (chD numR z c dk b e).ie))) from rfl).trans (by push_cast <;> ring)
  C0 := rfl
  C2 := (show (chD numR z c dk b e).C2 = (((4 : ℤ) : ℝ) * (c.E * c.ii)) + (((4 : ℤ) : ℝ) * (c.ij * ((c.J2 - e.J) - (c.E * e.i)))) from rfl).trans (by push_cast <;> ring)
  di := (show (chD numR z c dk b e).di = ((chD numR z c dk b e).C1 * (chD numR z c dk b e).C1) + (((4 : ℤ) : ℝ) * ((chD numR z c dk b e).C2 * (chD numR z c dk b e).C0)) from rfl).trans (by push_cast <;> ring)
  rt := (show (chD numR z c dk b e).rt = (chD numR z c dk b e).di * (rroot 2 (chD numR z c dk b e).di) from rfl).trans (by simp only [rroot1, rroot2])
  ka := (show (chD numR z c dk b e).ka = ((2 : ℤ) : ℝ) * ((chD numR z c dk b e).C0 * (rroot 1 ((chD numR z c dk b e).C1 + (chD numR z c dk b e).rt))) from rfl).trans (by simp only [rroot1, rroot2]; push_cast <;> ring)
  B2 := (show (chD numR z c dk b e).B2 = c.i2 + (((2 : ℤ) : ℝ) * (chD numR z c dk b e).ka) from rfl).trans (by push_cast <;> ring)
  B3 := (show (chD numR z c dk b e).B3 = e.i + (((2 : ℤ) : ℝ) * (chD numR z c dk b e).ka) from rfl).trans (by push_cast <;> ring)
  d := rfl
  x := (show (chD numR z c dk b e).x = (chD numR z c dk b e).B3 * (rroot 1 (chD numR z c dk b e).B2) from rfl).trans (by simp only [rroot1, rroot2])
  S22 := (show (chD numR z c dk b e).S22 = ((dk - c.pch) - (c.s * (chD numR z c dk b e).de)) * (rroot 1 ((((1 : ℤ) : ℝ) / 2 ^ 0) - ((chD numR z c dk b e).x * (chD numR z c dk b e).x))) from rfl).trans (by simp only [rroot1, rroot2]; push_cast <;> ring)

/-- the equations of `chE` -/
structure EchE (z : SChZ ℝ) (c : SChC ℝ) (o : SChE ℝ) : Prop where
  cc : o.cc = (4 : ℝ) * (z.c2 * z.c2)
  c5 : o.c5 = c.co * ((o.cc + ((-2 : ℝ) * z.c2)) + (-1 : ℝ))
  s5 : o.s5 = c.si * ((o.cc + ((2 : ℝ) * z.c2)) + (-1 : ℝ))
  R2 : o.R2 = c.ip5 * o.c5
  iT : o.iT = c.Th⁻¹
  p8 : o.p8 = c.ip5 * (c.ip2 * c.ip)
  L2 : o.L2 = -(o.p8 * (o.s5 * o.iT))
  et2 : o.et2 = (o.p8 * (c.ip2 * c.ip)) * ((((3 / 2 : ℝ) * c.i2h) - (c.uh * o.c5)) * (o.iT * o.iT))
theorem chE_E (z : SChZ ℝ) (c : SChC ℝ) : EchE z c (chE numR z c) where
  cc := (show (chE numR z c).cc = ((4 : ℤ) : ℝ) * (z.c2 * z.c2) from rfl).trans (by push_cast <;> ring)
  c5 := (show (chE numR z c).c5 = c.co * (((chE numR z c).cc + (((-2 : ℤ) : ℝ) * z.c2)) + (((-1 : ℤ) : ℝ) / 2 ^ 0)) from rfl).trans (by push_cast <;> ring)
  s5 := (show (chE numR z c).s5 = c.si * (((chE numR z c).cc + (((2 : ℤ) : ℝ) * z.c2)) + (((-1 : ℤ) : ℝ) / 2 ^ 0)) from rfl).trans (by push_cast <;> ring)
  R2 := rfl
  iT := (show (chE numR z c).iT = rroot 1 c.Th from rfl).trans (by simp only [rroot1, rroot2])
  p8 := rfl
  L2 := rfl
  et2 := (show (chE numR z c).et2 = ((chE numR z c).p8 * (c.ip2 * c.ip)) * ((((((3 : ℤ) : ℝ) / 2 ^ 1) * c.i2h) - (c.uh * (chE numR z c).c5)) * ((chE numR z c).iT * (chE numR z c).iT)) from rfl).trans (by push_cast <;> ring)

end KSL

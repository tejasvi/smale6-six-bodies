import KR

set_option autoImplicit false
set_option linter.all false

/-!
# PE.lean (written by a program out of KP.lean)

The program of the kite over the real numbers, written out: for every stage `S` a structure `ES` of equations between the numbers of the stage and the theorem `S_E`.
-/

namespace KSL

open KS

theorem rroot1 (x : ℝ) : rroot 1 x = x⁻¹ := by unfold rroot; simp
theorem rroot2 (x : ℝ) : rroot 2 x = (Real.sqrt x)⁻¹ := by unfold rroot; simp

/-- the equations of `prF` -/
structure EprF (k : SKit ℝ) (o : SPrF ℝ) : Prop where
  iq : o.iq = (Real.sqrt k.ka)⁻¹
  K : o.K = o.iq * o.iq
  t0 : o.t0 = ((1 / 8 : ℝ) * (o.K * o.iq)) + (-1 : ℝ)
  iB2 : o.iB2 = k.B2⁻¹
  nu : o.nu = k.S2 * o.iB2
  x : o.x = o.iB2 * k.d
  ga2 : o.ga2 = k.Sq * (o.x * o.x)
  g3 : o.g3 = (k.S2 * o.x) * o.ga2
  om : o.om = (1 : ℝ) - o.g3
  F : o.F = (o.t0 * o.om) - ((k.u * k.v) * (k.E * o.g3))
theorem prF_E (k : SKit ℝ) : EprF k (prF numR k) where
  iq := (show (prF numR k).iq = rroot 2 k.ka from rfl).trans (by simp only [rroot1, rroot2])
  K := rfl
  t0 := (show (prF numR k).t0 = ((((1 : ℤ) : ℝ) / 2 ^ 3) * ((prF numR k).K * (prF numR k).iq)) + (((-1 : ℤ) : ℝ) / 2 ^ 0) from rfl).trans (by push_cast <;> ring)
  iB2 := (show (prF numR k).iB2 = rroot 1 k.B2 from rfl).trans (by simp only [rroot1, rroot2])
  nu := rfl
  x := rfl
  ga2 := rfl
  g3 := rfl
  om := (show (prF numR k).om = (((1 : ℤ) : ℝ) / 2 ^ 0) - (prF numR k).g3 from rfl).trans (by push_cast <;> ring)
  F := rfl

/-- the equations of `prFn` -/
structure EprFn (k : SKit ℝ) (o : SPrF ℝ) : Prop where
  iq : o.iq = (Real.sqrt k.ka)⁻¹
  K : o.K = o.iq * o.iq
  t0 : o.t0 = (-((1 / 8 : ℝ) * (o.K * o.iq))) + (-1 : ℝ)
  iB2 : o.iB2 = k.B2⁻¹
  nu : o.nu = k.S2 * o.iB2
  x : o.x = o.iB2 * k.d
  ga2 : o.ga2 = k.Sq * (o.x * o.x)
  g3 : o.g3 = (k.S2 * o.x) * o.ga2
  om : o.om = (1 : ℝ) - o.g3
  F : o.F = (o.t0 * o.om) - ((k.u * k.v) * (k.E * o.g3))
theorem prFn_E (k : SKit ℝ) : EprFn k (prFn numR k) where
  iq := (show (prFn numR k).iq = rroot 2 k.ka from rfl).trans (by simp only [rroot1, rroot2])
  K := rfl
  t0 := (show (prFn numR k).t0 = (-((((1 : ℤ) : ℝ) / 2 ^ 3) * ((prFn numR k).K * (prFn numR k).iq))) + (((-1 : ℤ) : ℝ) / 2 ^ 0) from rfl).trans (by push_cast <;> ring)
  iB2 := (show (prFn numR k).iB2 = rroot 1 k.B2 from rfl).trans (by simp only [rroot1, rroot2])
  nu := rfl
  x := rfl
  ga2 := rfl
  g3 := rfl
  om := (show (prFn numR k).om = (((1 : ℤ) : ℝ) / 2 ^ 0) - (prFn numR k).g3 from rfl).trans (by push_cast <;> ring)
  F := rfl

/-- the equations of `prK` -/
structure EprK (k : SKit ℝ) (f : SPrF ℝ) (o : SPrK ℝ) : Prop where
  A : o.A = k.T * f.K
  n2 : o.n2 = k.Sq * (f.iB2 * f.iB2)
  w : o.w = (o.A * o.A) + ((4 : ℝ) * (f.K * o.n2))
  rt : o.rt = o.w * ((Real.sqrt o.w)⁻¹)
  xi : o.xi = (1 / 2 : ℝ) * (o.A + o.rt)
  X2 : o.X2 = o.xi * k.B2
  X3 : o.X3 = o.xi * k.B3
  x2 : o.x2 = o.X2 - k.T
  x3 : o.x3 = o.X3 - k.T
  L : o.L = o.xi * k.d
  gd : o.gd = f.ga2 * f.nu
  vB : o.vB = k.v * k.B3
  kz : o.kz = (o.x3 * f.om) - (o.vB * (o.gd * o.L))
theorem prK_E (k : SKit ℝ) (f : SPrF ℝ) : EprK k f (prK numR k f) where
  A := rfl
  n2 := rfl
  w := (show (prK numR k f).w = ((prK numR k f).A * (prK numR k f).A) + (((4 : ℤ) : ℝ) * (f.K * (prK numR k f).n2)) from rfl).trans (by push_cast <;> ring)
  rt := (show (prK numR k f).rt = (prK numR k f).w * (rroot 2 (prK numR k f).w) from rfl).trans (by simp only [rroot1, rroot2])
  xi := (show (prK numR k f).xi = (((1 : ℤ) : ℝ) / 2 ^ 1) * ((prK numR k f).A + (prK numR k f).rt) from rfl).trans (by push_cast <;> ring)
  X2 := rfl
  X3 := rfl
  x2 := rfl
  x3 := rfl
  L := rfl
  gd := rfl
  vB := rfl
  kz := rfl

/-- the equations of `prKn` -/
structure EprKn (k : SKit ℝ) (f : SPrF ℝ) (o : SPrK ℝ) : Prop where
  A : o.A = k.T * f.K
  n2 : o.n2 = k.Sq * (f.iB2 * f.iB2)
  w : o.w = (o.A * o.A) + ((4 : ℝ) * (f.K * o.n2))
  rt : o.rt = o.w * ((Real.sqrt o.w)⁻¹)
  xi : o.xi = (2 : ℝ) * ((f.K * o.n2) * ((o.rt - o.A)⁻¹))
  X2 : o.X2 = o.xi * k.B2
  X3 : o.X3 = o.xi * k.B3
  x2 : o.x2 = o.X2 - k.T
  x3 : o.x3 = o.X3 - k.T
  L : o.L = o.xi * k.d
  gd : o.gd = f.ga2 * f.nu
  vB : o.vB = k.v * k.B3
  kz : o.kz = (o.x3 * f.om) - (o.vB * (o.gd * o.L))
theorem prKn_E (k : SKit ℝ) (f : SPrF ℝ) : EprKn k f (prKn numR k f) where
  A := rfl
  n2 := rfl
  w := (show (prKn numR k f).w = ((prKn numR k f).A * (prKn numR k f).A) + (((4 : ℤ) : ℝ) * (f.K * (prKn numR k f).n2)) from rfl).trans (by push_cast <;> ring)
  rt := (show (prKn numR k f).rt = (prKn numR k f).w * (rroot 2 (prKn numR k f).w) from rfl).trans (by simp only [rroot1, rroot2])
  xi := (show (prKn numR k f).xi = ((2 : ℤ) : ℝ) * ((f.K * (prKn numR k f).n2) * (rroot 1 ((prKn numR k f).rt - (prKn numR k f).A))) from rfl).trans (by simp only [rroot1, rroot2]; push_cast <;> ring)
  X2 := rfl
  X3 := rfl
  x2 := rfl
  x3 := rfl
  L := rfl
  gd := rfl
  vB := rfl
  kz := rfl

/-- the equations of `prM` -/
structure EprM (k : SKit ℝ) (f : SPrF ℝ) (j : SPrK ℝ) (o : SPrM ℝ) : Prop where
  io : o.io = f.om⁻¹
  go : o.go = j.gd * o.io
  m : o.m = (2 : ℝ) * (j.vB * o.go)
  n : o.n = (-2 : ℝ) * ((k.u * k.B2) * o.go)
  M : o.M = ((2 : ℝ) + o.m) + o.n
  z2 : o.z2 = ((2 : ℝ) * j.x2) + (o.n * j.L)
  z3 : o.z3 = ((2 : ℝ) * j.x3) - (o.m * j.L)
  nn : o.nn = o.n * o.n
theorem prM_E (k : SKit ℝ) (f : SPrF ℝ) (j : SPrK ℝ) : EprM k f j (prM numR k f j) where
  io := (show (prM numR k f j).io = rroot 1 f.om from rfl).trans (by simp only [rroot1, rroot2])
  go := rfl
  m := (show (prM numR k f j).m = ((2 : ℤ) : ℝ) * (j.vB * (prM numR k f j).go) from rfl).trans (by push_cast <;> ring)
  n := (show (prM numR k f j).n = ((-2 : ℤ) : ℝ) * ((k.u * k.B2) * (prM numR k f j).go) from rfl).trans (by push_cast <;> ring)
  M := (show (prM numR k f j).M = ((((2 : ℤ) : ℝ) / 2 ^ 0) + (prM numR k f j).m) + (prM numR k f j).n from rfl).trans (by push_cast <;> ring)
  z2 := (show (prM numR k f j).z2 = (((2 : ℤ) : ℝ) * j.x2) + ((prM numR k f j).n * j.L) from rfl).trans (by push_cast <;> ring)
  z3 := (show (prM numR k f j).z3 = (((2 : ℤ) : ℝ) * j.x3) - ((prM numR k f j).m * j.L) from rfl).trans (by push_cast <;> ring)
  nn := rfl

/-- the equations of `prR` -/
structure EprR (j : SPrK ℝ) (a : SPrM ℝ) (o : SPrR ℝ) : Prop where
  c0 : o.c0 = (a.m * j.x2) + (a.n * j.x3)
  h : o.h = (o.c0 * o.c0) + (a.M * a.M)
  ir : o.ir = (Real.sqrt o.h)⁻¹
  rho : o.rho = o.h * o.ir
  y2 : o.y2 = (Real.sqrt a.z2)⁻¹
  t2 : o.t2 = a.m * o.y2
  hq : o.hq = (1 / 2 : ℝ) * (o.rho + o.c0)
  iq0 : o.iq0 = (Real.sqrt o.hq)⁻¹
  R : o.R = (a.M * o.iq0) * o.ir
  J : o.J = (2 : ℝ) * ((o.hq * o.iq0) * o.ir)
theorem prR_E (j : SPrK ℝ) (a : SPrM ℝ) : EprR j a (prR numR j a) where
  c0 := rfl
  h := rfl
  ir := (show (prR numR j a).ir = rroot 2 (prR numR j a).h from rfl).trans (by simp only [rroot1, rroot2])
  rho := rfl
  y2 := (show (prR numR j a).y2 = rroot 2 a.z2 from rfl).trans (by simp only [rroot1, rroot2])
  t2 := rfl
  hq := (show (prR numR j a).hq = (((1 : ℤ) : ℝ) / 2 ^ 1) * ((prR numR j a).rho + (prR numR j a).c0) from rfl).trans (by push_cast <;> ring)
  iq0 := (show (prR numR j a).iq0 = rroot 2 (prR numR j a).hq from rfl).trans (by simp only [rroot1, rroot2])
  R := rfl
  J := (show (prR numR j a).J = ((2 : ℤ) : ℝ) * (((prR numR j a).hq * (prR numR j a).iq0) * (prR numR j a).ir) from rfl).trans (by push_cast <;> ring)

/-- the equations of `g1` -/
structure Eg1 (a : SPrM ℝ) (r : SPrR ℝ) (o : SG1 ℝ) : Prop where
  t3 : o.t3 = r.R + r.t2
  G : o.G = a.nn - (a.z3 * (o.t3 * o.t3))
theorem g1_E (a : SPrM ℝ) (r : SPrR ℝ) : Eg1 a r (g1 numR a r) where
  t3 := rfl
  G := rfl

/-- the equations of `g2` -/
structure Eg2 (a : SPrM ℝ) (r : SPrR ℝ) (o : SG2 ℝ) : Prop where
  t3 : o.t3 = r.R - r.t2
  G : o.G = a.nn - (a.z3 * (o.t3 * o.t3))
theorem g2_E (a : SPrM ℝ) (r : SPrR ℝ) : Eg2 a r (g2 numR a r) where
  t3 := rfl
  G := rfl

/-- the equations of `g3` -/
structure Eg3 (a : SPrM ℝ) (o : SG3 ℝ) : Prop where
  G : o.G = (a.nn * a.z2) - ((a.m * a.m) * a.z3)
theorem g3_E (a : SPrM ℝ) : Eg3 a (g3 numR a) where
  G := rfl

/-- the equations of `g4` -/
structure Eg4 (a : SPrM ℝ) (r : SPrR ℝ) (o : SG4 ℝ) : Prop where
  s2 : o.s2 = (r.t2 * r.t2) + (r.J * r.J)
  G : o.G = a.nn - (a.z3 * o.s2)
theorem g4_E (a : SPrM ℝ) (r : SPrR ℝ) : Eg4 a r (g4 numR a r) where
  s2 := rfl
  G := rfl

/-- the equations of `g5` -/
structure Eg5 (a : SPrM ℝ) (r : SPrR ℝ) (o : SG5 ℝ) : Prop where
  s2 : o.s2 = (r.t2 * r.t2) - (r.J * r.J)
  G : o.G = a.nn - (a.z3 * o.s2)
theorem g5_E (a : SPrM ℝ) (r : SPrR ℝ) : Eg5 a r (g5 numR a r) where
  s2 := rfl
  G := rfl

/-- the equations of `g7` -/
structure Eg7 (a : SPrM ℝ) (r : SPrR ℝ) (o : SG7 ℝ) : Prop where
  t3 : o.t3 = r.J + r.t2
  G : o.G = a.nn - (a.z3 * (o.t3 * o.t3))
theorem g7_E (a : SPrM ℝ) (r : SPrR ℝ) : Eg7 a r (g7 numR a r) where
  t3 := rfl
  G := rfl

/-- the equations of `g8` -/
structure Eg8 (a : SPrM ℝ) (r : SPrR ℝ) (o : SG8 ℝ) : Prop where
  t3 : o.t3 = r.J - r.t2
  G : o.G = a.nn - (a.z3 * (o.t3 * o.t3))
theorem g8_E (a : SPrM ℝ) (r : SPrR ℝ) : Eg8 a r (g8 numR a r) where
  t3 := rfl
  G := rfl

/-- the equations of `g9` -/
structure Eg9 (a : SPrM ℝ) (r : SPrR ℝ) (o : SG9 ℝ) : Prop where
  t3 : o.t3 = (r.R + r.J) + r.t2
  G : o.G = a.nn - (a.z3 * (o.t3 * o.t3))
theorem g9_E (a : SPrM ℝ) (r : SPrR ℝ) : Eg9 a r (g9 numR a r) where
  t3 := rfl
  G := rfl

/-- the equations of `hol` -/
structure Ehol (k : SKit ℝ) (f : SPrF ℝ) (a : SPrM ℝ) (o : SHol ℝ) : Prop where
  c : o.c = f.nu * k.d
  Hc : o.Hc = (o.c * ((((1 : ℝ) + ((1 / 2 : ℝ) * f.iq)) + ((2 : ℝ) * (a.m * ((1 : ℝ) - k.a2)))) + ((2 : ℝ) * (a.n * ((1 : ℝ) - k.a3))))) - ((a.m * a.n) * ((1 : ℝ) - o.c))
theorem hol_E (k : SKit ℝ) (f : SPrF ℝ) (a : SPrM ℝ) : Ehol k f a (hol numR k f a) where
  c := rfl
  Hc := (show (hol numR k f a).Hc = ((hol numR k f a).c * ((((((1 : ℤ) : ℝ) / 2 ^ 0) + ((((1 : ℤ) : ℝ) / 2 ^ 1) * f.iq)) + (((2 : ℤ) : ℝ) * (a.m * ((((1 : ℤ) : ℝ) / 2 ^ 0) - k.a2)))) + (((2 : ℤ) : ℝ) * (a.n * ((((1 : ℤ) : ℝ) / 2 ^ 0) - k.a3))))) - ((a.m * a.n) * ((((1 : ℤ) : ℝ) / 2 ^ 0) - (hol numR k f a).c)) from rfl).trans (by push_cast <;> ring)

/-- the equations of `prW` -/
structure EprW (k : SKit ℝ) (f : SPrF ℝ) (j : SPrK ℝ) (o : SPrW ℝ) : Prop where
  ed : o.ed = k.E * k.d
  w : o.w = -((1 / 2 : ℝ) * ((k.v * o.ed) * ((f.t0 * k.B2)⁻¹)))
  mw : o.mw = -(j.vB * ((k.u * k.B2)⁻¹))
  m : o.m = (2 : ℝ) * ((f.t0 * k.B3) * ((k.u * o.ed)⁻¹))
  z3 : o.z3 = ((2 : ℝ) * j.x3) - (o.m * j.L)
  z2 : o.z2 = ((2 : ℝ) * (o.w * j.x2)) + j.L
  w3 : o.w3 = o.w * (o.w * o.w)
theorem prW_E (k : SKit ℝ) (f : SPrF ℝ) (j : SPrK ℝ) : EprW k f j (prW numR k f j) where
  ed := rfl
  w := (show (prW numR k f j).w = -((((1 : ℤ) : ℝ) / 2 ^ 1) * ((k.v * (prW numR k f j).ed) * (rroot 1 (f.t0 * k.B2)))) from rfl).trans (by simp only [rroot1, rroot2]; push_cast <;> ring)
  mw := (show (prW numR k f j).mw = -(j.vB * (rroot 1 (k.u * k.B2))) from rfl).trans (by simp only [rroot1, rroot2])
  m := (show (prW numR k f j).m = ((2 : ℤ) : ℝ) * ((f.t0 * k.B3) * (rroot 1 (k.u * (prW numR k f j).ed))) from rfl).trans (by simp only [rroot1, rroot2]; push_cast <;> ring)
  z3 := (show (prW numR k f j).z3 = (((2 : ℤ) : ℝ) * j.x3) - ((prW numR k f j).m * j.L) from rfl).trans (by push_cast <;> ring)
  z2 := (show (prW numR k f j).z2 = (((2 : ℤ) : ℝ) * ((prW numR k f j).w * j.x2)) + j.L from rfl).trans (by push_cast <;> ring)
  w3 := rfl

/-- the equations of `w1` -/
structure Ew1 (j : SPrK ℝ) (a : SPrW ℝ) (o : SW1 ℝ) : Prop where
  M : o.M = ((1 : ℝ) + ((2 : ℝ) * a.w)) + a.mw
  c0 : o.c0 = (a.mw * j.x2) + j.x3
  h : o.h = (o.c0 * o.c0) + (o.M * o.M)
  ir : o.ir = (Real.sqrt o.h)⁻¹
  rho : o.rho = o.h * o.ir
  y2 : o.y2 = (Real.sqrt a.z2)⁻¹
  t2 : o.t2 = a.m * o.y2
  hq : o.hq = (1 / 2 : ℝ) * (o.rho + o.c0)
  iq0 : o.iq0 = (Real.sqrt o.hq)⁻¹
  y0 : o.y0 = (o.M * o.iq0) * o.ir
  t3 : o.t3 = o.y0 + o.t2
  G : o.G = (1 : ℝ) - (a.w3 * (a.z3 * (o.t3 * o.t3)))
theorem w1_E (j : SPrK ℝ) (a : SPrW ℝ) : Ew1 j a (w1 numR j a) where
  M := (show (w1 numR j a).M = ((((1 : ℤ) : ℝ) / 2 ^ 0) + (((2 : ℤ) : ℝ) * a.w)) + a.mw from rfl).trans (by push_cast <;> ring)
  c0 := rfl
  h := rfl
  ir := (show (w1 numR j a).ir = rroot 2 (w1 numR j a).h from rfl).trans (by simp only [rroot1, rroot2])
  rho := rfl
  y2 := (show (w1 numR j a).y2 = rroot 2 a.z2 from rfl).trans (by simp only [rroot1, rroot2])
  t2 := rfl
  hq := (show (w1 numR j a).hq = (((1 : ℤ) : ℝ) / 2 ^ 1) * ((w1 numR j a).rho + (w1 numR j a).c0) from rfl).trans (by push_cast <;> ring)
  iq0 := (show (w1 numR j a).iq0 = rroot 2 (w1 numR j a).hq from rfl).trans (by simp only [rroot1, rroot2])
  y0 := rfl
  t3 := rfl
  G := (show (w1 numR j a).G = (((1 : ℤ) : ℝ) / 2 ^ 0) - (a.w3 * (a.z3 * ((w1 numR j a).t3 * (w1 numR j a).t3))) from rfl).trans (by push_cast <;> ring)

/-- the equations of `w2` -/
structure Ew2 (j : SPrK ℝ) (a : SPrW ℝ) (o : SW2 ℝ) : Prop where
  M : o.M = ((1 : ℝ) + ((2 : ℝ) * a.w)) + a.mw
  c0 : o.c0 = (a.mw * j.x2) + j.x3
  h : o.h = (o.c0 * o.c0) + (o.M * o.M)
  ir : o.ir = (Real.sqrt o.h)⁻¹
  rho : o.rho = o.h * o.ir
  y2 : o.y2 = (Real.sqrt a.z2)⁻¹
  t2 : o.t2 = a.m * o.y2
  hq : o.hq = (1 / 2 : ℝ) * (o.rho + o.c0)
  iq0 : o.iq0 = (Real.sqrt o.hq)⁻¹
  y0 : o.y0 = (o.M * o.iq0) * o.ir
  t3 : o.t3 = o.y0 - o.t2
  G : o.G = (1 : ℝ) - (a.w3 * (a.z3 * (o.t3 * o.t3)))
theorem w2_E (j : SPrK ℝ) (a : SPrW ℝ) : Ew2 j a (w2 numR j a) where
  M := (show (w2 numR j a).M = ((((1 : ℤ) : ℝ) / 2 ^ 0) + (((2 : ℤ) : ℝ) * a.w)) + a.mw from rfl).trans (by push_cast <;> ring)
  c0 := rfl
  h := rfl
  ir := (show (w2 numR j a).ir = rroot 2 (w2 numR j a).h from rfl).trans (by simp only [rroot1, rroot2])
  rho := rfl
  y2 := (show (w2 numR j a).y2 = rroot 2 a.z2 from rfl).trans (by simp only [rroot1, rroot2])
  t2 := rfl
  hq := (show (w2 numR j a).hq = (((1 : ℤ) : ℝ) / 2 ^ 1) * ((w2 numR j a).rho + (w2 numR j a).c0) from rfl).trans (by push_cast <;> ring)
  iq0 := (show (w2 numR j a).iq0 = rroot 2 (w2 numR j a).hq from rfl).trans (by simp only [rroot1, rroot2])
  y0 := rfl
  t3 := rfl
  G := (show (w2 numR j a).G = (((1 : ℤ) : ℝ) / 2 ^ 0) - (a.w3 * (a.z3 * ((w2 numR j a).t3 * (w2 numR j a).t3))) from rfl).trans (by push_cast <;> ring)

/-- the equations of `w3` -/
structure Ew3 (j : SPrK ℝ) (a : SPrW ℝ) (o : SW3 ℝ) : Prop where
  G : o.G = a.z2 - (a.w3 * ((a.m * a.m) * a.z3))
theorem w3_E (j : SPrK ℝ) (a : SPrW ℝ) : Ew3 j a (w3 numR j a) where
  G := rfl

/-- the equations of `w4` -/
structure Ew4 (j : SPrK ℝ) (a : SPrW ℝ) (o : SW4 ℝ) : Prop where
  M : o.M = ((1 : ℝ) + ((2 : ℝ) * a.w)) + a.mw
  c0 : o.c0 = (a.mw * j.x2) + j.x3
  h : o.h = (o.c0 * o.c0) + (o.M * o.M)
  ir : o.ir = (Real.sqrt o.h)⁻¹
  rho : o.rho = o.h * o.ir
  y2 : o.y2 = (Real.sqrt a.z2)⁻¹
  t2 : o.t2 = a.m * o.y2
  hq : o.hq = (1 / 2 : ℝ) * (o.rho + o.c0)
  s2 : o.s2 = (o.t2 * o.t2) + ((4 : ℝ) * (o.hq * (o.ir * o.ir)))
  G : o.G = (1 : ℝ) - (a.w3 * (a.z3 * o.s2))
theorem w4_E (j : SPrK ℝ) (a : SPrW ℝ) : Ew4 j a (w4 numR j a) where
  M := (show (w4 numR j a).M = ((((1 : ℤ) : ℝ) / 2 ^ 0) + (((2 : ℤ) : ℝ) * a.w)) + a.mw from rfl).trans (by push_cast <;> ring)
  c0 := rfl
  h := rfl
  ir := (show (w4 numR j a).ir = rroot 2 (w4 numR j a).h from rfl).trans (by simp only [rroot1, rroot2])
  rho := rfl
  y2 := (show (w4 numR j a).y2 = rroot 2 a.z2 from rfl).trans (by simp only [rroot1, rroot2])
  t2 := rfl
  hq := (show (w4 numR j a).hq = (((1 : ℤ) : ℝ) / 2 ^ 1) * ((w4 numR j a).rho + (w4 numR j a).c0) from rfl).trans (by push_cast <;> ring)
  s2 := (show (w4 numR j a).s2 = ((w4 numR j a).t2 * (w4 numR j a).t2) + (((4 : ℤ) : ℝ) * ((w4 numR j a).hq * ((w4 numR j a).ir * (w4 numR j a).ir))) from rfl).trans (by push_cast <;> ring)
  G := (show (w4 numR j a).G = (((1 : ℤ) : ℝ) / 2 ^ 0) - (a.w3 * (a.z3 * (w4 numR j a).s2)) from rfl).trans (by push_cast <;> ring)

/-- the equations of `w5` -/
structure Ew5 (j : SPrK ℝ) (a : SPrW ℝ) (o : SW5 ℝ) : Prop where
  M : o.M = ((1 : ℝ) + ((2 : ℝ) * a.w)) + a.mw
  c0 : o.c0 = (a.mw * j.x2) + j.x3
  h : o.h = (o.c0 * o.c0) + (o.M * o.M)
  ir : o.ir = (Real.sqrt o.h)⁻¹
  rho : o.rho = o.h * o.ir
  y2 : o.y2 = (Real.sqrt a.z2)⁻¹
  t2 : o.t2 = a.m * o.y2
  hq : o.hq = (1 / 2 : ℝ) * (o.rho + o.c0)
  s2 : o.s2 = (o.t2 * o.t2) + ((-4 : ℝ) * (o.hq * (o.ir * o.ir)))
  G : o.G = (1 : ℝ) - (a.w3 * (a.z3 * o.s2))
theorem w5_E (j : SPrK ℝ) (a : SPrW ℝ) : Ew5 j a (w5 numR j a) where
  M := (show (w5 numR j a).M = ((((1 : ℤ) : ℝ) / 2 ^ 0) + (((2 : ℤ) : ℝ) * a.w)) + a.mw from rfl).trans (by push_cast <;> ring)
  c0 := rfl
  h := rfl
  ir := (show (w5 numR j a).ir = rroot 2 (w5 numR j a).h from rfl).trans (by simp only [rroot1, rroot2])
  rho := rfl
  y2 := (show (w5 numR j a).y2 = rroot 2 a.z2 from rfl).trans (by simp only [rroot1, rroot2])
  t2 := rfl
  hq := (show (w5 numR j a).hq = (((1 : ℤ) : ℝ) / 2 ^ 1) * ((w5 numR j a).rho + (w5 numR j a).c0) from rfl).trans (by push_cast <;> ring)
  s2 := (show (w5 numR j a).s2 = ((w5 numR j a).t2 * (w5 numR j a).t2) + (((-4 : ℤ) : ℝ) * ((w5 numR j a).hq * ((w5 numR j a).ir * (w5 numR j a).ir))) from rfl).trans (by push_cast <;> ring)
  G := (show (w5 numR j a).G = (((1 : ℤ) : ℝ) / 2 ^ 0) - (a.w3 * (a.z3 * (w5 numR j a).s2)) from rfl).trans (by push_cast <;> ring)

/-- the equations of `w7` -/
structure Ew7 (j : SPrK ℝ) (a : SPrW ℝ) (o : SW7 ℝ) : Prop where
  M : o.M = ((1 : ℝ) + ((2 : ℝ) * a.w)) + a.mw
  c0 : o.c0 = (a.mw * j.x2) + j.x3
  h : o.h = (o.c0 * o.c0) + (o.M * o.M)
  ir : o.ir = (Real.sqrt o.h)⁻¹
  rho : o.rho = o.h * o.ir
  y2 : o.y2 = (Real.sqrt a.z2)⁻¹
  t2 : o.t2 = a.m * o.y2
  hq : o.hq = (1 / 2 : ℝ) * (o.rho + o.c0)
  iq0 : o.iq0 = (Real.sqrt o.hq)⁻¹
  y0 : o.y0 = (2 : ℝ) * ((o.hq * o.iq0) * o.ir)
  t3 : o.t3 = o.y0 + o.t2
  G : o.G = (1 : ℝ) - (a.w3 * (a.z3 * (o.t3 * o.t3)))
theorem w7_E (j : SPrK ℝ) (a : SPrW ℝ) : Ew7 j a (w7 numR j a) where
  M := (show (w7 numR j a).M = ((((1 : ℤ) : ℝ) / 2 ^ 0) + (((2 : ℤ) : ℝ) * a.w)) + a.mw from rfl).trans (by push_cast <;> ring)
  c0 := rfl
  h := rfl
  ir := (show (w7 numR j a).ir = rroot 2 (w7 numR j a).h from rfl).trans (by simp only [rroot1, rroot2])
  rho := rfl
  y2 := (show (w7 numR j a).y2 = rroot 2 a.z2 from rfl).trans (by simp only [rroot1, rroot2])
  t2 := rfl
  hq := (show (w7 numR j a).hq = (((1 : ℤ) : ℝ) / 2 ^ 1) * ((w7 numR j a).rho + (w7 numR j a).c0) from rfl).trans (by push_cast <;> ring)
  iq0 := (show (w7 numR j a).iq0 = rroot 2 (w7 numR j a).hq from rfl).trans (by simp only [rroot1, rroot2])
  y0 := (show (w7 numR j a).y0 = ((2 : ℤ) : ℝ) * (((w7 numR j a).hq * (w7 numR j a).iq0) * (w7 numR j a).ir) from rfl).trans (by push_cast <;> ring)
  t3 := rfl
  G := (show (w7 numR j a).G = (((1 : ℤ) : ℝ) / 2 ^ 0) - (a.w3 * (a.z3 * ((w7 numR j a).t3 * (w7 numR j a).t3))) from rfl).trans (by push_cast <;> ring)

/-- the equations of `w8` -/
structure Ew8 (j : SPrK ℝ) (a : SPrW ℝ) (o : SW8 ℝ) : Prop where
  M : o.M = ((1 : ℝ) + ((2 : ℝ) * a.w)) + a.mw
  c0 : o.c0 = (a.mw * j.x2) + j.x3
  h : o.h = (o.c0 * o.c0) + (o.M * o.M)
  ir : o.ir = (Real.sqrt o.h)⁻¹
  rho : o.rho = o.h * o.ir
  y2 : o.y2 = (Real.sqrt a.z2)⁻¹
  t2 : o.t2 = a.m * o.y2
  hq : o.hq = (1 / 2 : ℝ) * (o.rho + o.c0)
  iq0 : o.iq0 = (Real.sqrt o.hq)⁻¹
  y0 : o.y0 = (2 : ℝ) * ((o.hq * o.iq0) * o.ir)
  t3 : o.t3 = o.y0 - o.t2
  G : o.G = (1 : ℝ) - (a.w3 * (a.z3 * (o.t3 * o.t3)))
theorem w8_E (j : SPrK ℝ) (a : SPrW ℝ) : Ew8 j a (w8 numR j a) where
  M := (show (w8 numR j a).M = ((((1 : ℤ) : ℝ) / 2 ^ 0) + (((2 : ℤ) : ℝ) * a.w)) + a.mw from rfl).trans (by push_cast <;> ring)
  c0 := rfl
  h := rfl
  ir := (show (w8 numR j a).ir = rroot 2 (w8 numR j a).h from rfl).trans (by simp only [rroot1, rroot2])
  rho := rfl
  y2 := (show (w8 numR j a).y2 = rroot 2 a.z2 from rfl).trans (by simp only [rroot1, rroot2])
  t2 := rfl
  hq := (show (w8 numR j a).hq = (((1 : ℤ) : ℝ) / 2 ^ 1) * ((w8 numR j a).rho + (w8 numR j a).c0) from rfl).trans (by push_cast <;> ring)
  iq0 := (show (w8 numR j a).iq0 = rroot 2 (w8 numR j a).hq from rfl).trans (by simp only [rroot1, rroot2])
  y0 := (show (w8 numR j a).y0 = ((2 : ℤ) : ℝ) * (((w8 numR j a).hq * (w8 numR j a).iq0) * (w8 numR j a).ir) from rfl).trans (by push_cast <;> ring)
  t3 := rfl
  G := (show (w8 numR j a).G = (((1 : ℤ) : ℝ) / 2 ^ 0) - (a.w3 * (a.z3 * ((w8 numR j a).t3 * (w8 numR j a).t3))) from rfl).trans (by push_cast <;> ring)

/-- the equations of `w9` -/
structure Ew9 (j : SPrK ℝ) (a : SPrW ℝ) (o : SW9 ℝ) : Prop where
  M : o.M = ((1 : ℝ) + ((2 : ℝ) * a.w)) + a.mw
  c0 : o.c0 = (a.mw * j.x2) + j.x3
  h : o.h = (o.c0 * o.c0) + (o.M * o.M)
  ir : o.ir = (Real.sqrt o.h)⁻¹
  rho : o.rho = o.h * o.ir
  y2 : o.y2 = (Real.sqrt a.z2)⁻¹
  t2 : o.t2 = a.m * o.y2
  hq : o.hq = (1 / 2 : ℝ) * (o.rho + o.c0)
  iq0 : o.iq0 = (Real.sqrt o.hq)⁻¹
  t3 : o.t3 = (((o.M * o.iq0) * o.ir) + ((2 : ℝ) * ((o.hq * o.iq0) * o.ir))) + o.t2
  G : o.G = (1 : ℝ) - (a.w3 * (a.z3 * (o.t3 * o.t3)))
theorem w9_E (j : SPrK ℝ) (a : SPrW ℝ) : Ew9 j a (w9 numR j a) where
  M := (show (w9 numR j a).M = ((((1 : ℤ) : ℝ) / 2 ^ 0) + (((2 : ℤ) : ℝ) * a.w)) + a.mw from rfl).trans (by push_cast <;> ring)
  c0 := rfl
  h := rfl
  ir := (show (w9 numR j a).ir = rroot 2 (w9 numR j a).h from rfl).trans (by simp only [rroot1, rroot2])
  rho := rfl
  y2 := (show (w9 numR j a).y2 = rroot 2 a.z2 from rfl).trans (by simp only [rroot1, rroot2])
  t2 := rfl
  hq := (show (w9 numR j a).hq = (((1 : ℤ) : ℝ) / 2 ^ 1) * ((w9 numR j a).rho + (w9 numR j a).c0) from rfl).trans (by push_cast <;> ring)
  iq0 := (show (w9 numR j a).iq0 = rroot 2 (w9 numR j a).hq from rfl).trans (by simp only [rroot1, rroot2])
  t3 := (show (w9 numR j a).t3 = ((((w9 numR j a).M * (w9 numR j a).iq0) * (w9 numR j a).ir) + (((2 : ℤ) : ℝ) * (((w9 numR j a).hq * (w9 numR j a).iq0) * (w9 numR j a).ir))) + (w9 numR j a).t2 from rfl).trans (by push_cast <;> ring)
  G := (show (w9 numR j a).G = (((1 : ℤ) : ℝ) / 2 ^ 0) - (a.w3 * (a.z3 * ((w9 numR j a).t3 * (w9 numR j a).t3))) from rfl).trans (by push_cast <;> ring)

/-- the equations of `form` -/
structure Eform (k : SKit ℝ) (l : SKitE ℝ) (f : SPrF ℝ) (a : SPrM ℝ) (o : SForm ℝ) : Prop where
  t0 : o.t0 = (k.u * k.v) * (k.E * (f.g3 * a.io))
  k1 : o.k1 = (32 : ℝ) * (((k.ka * k.ka) * k.ka) * f.iq)
  id : o.id = k.d⁻¹
  iE : o.iE = k.E⁻¹
  w : o.w = (4 : ℝ) * (o.iE * o.id)
  P2 : o.P2 = o.w * (k.u * k.B3)
  P3 : o.P3 = o.w * (k.v * k.B2)
  us : o.us = (1 : ℝ) - k.s
  tk : o.tk = o.t0 * o.k1
  uE : o.uE = o.us * o.iE
  Bs : o.Bs = k.B2 + k.B3
  BB : o.BB = k.B2 * k.B3
  x : o.x = k.B3 * f.iB2
  sL2 : o.sL2 = k.s * l.L2
  sL3 : o.sL3 = k.s * l.L3
  P2b : o.P2b = o.P2 * k.B3
  P3b : o.P3b = o.P3 * k.B2
  ee : o.ee = ((((o.tk * (o.uE * o.uE)) + (o.P2 * l.R2)) - (o.P3 * l.R3)) + ((-4 : ℝ) * ((f.om * (k.S22 * o.x)) * o.iE))) + ((-12 : ℝ) * ((k.s * k.ka) * o.iE))
  ew : o.ew = (((o.tk * (o.uE * o.Bs)) + (o.P2b * (l.R2 - o.sL2))) - (o.P3b * (l.R3 - o.sL3))) + ((6 : ℝ) * ((k.s * o.BB) * o.iE))
  ea : o.ea = ((((2 : ℝ) * (o.tk * (o.uE * o.iE))) - (o.P2 * l.L2)) + (o.P3 * l.L3)) + ((12 : ℝ) * (k.ka * o.iE))
  ww : o.ww = (((o.tk * (o.Bs * o.Bs)) + ((o.P2b * k.B3) * ((o.us * l.R2) + ((-2 : ℝ) * o.sL2)))) - ((o.P3b * k.B2) * ((o.us * l.R3) + ((-2 : ℝ) * o.sL3)))) + ((12 : ℝ) * ((k.S22 * (k.B3 * k.B3)) * o.iE))
  wa : o.wa = ((((2 : ℝ) * (o.tk * (o.Bs * o.iE))) - (o.P2b * (l.R2 + l.L2))) + (o.P3b * (l.R3 + l.L3))) + ((-6 : ℝ) * (o.BB * o.iE))
  aa : o.aa = (4 : ℝ) * (o.iE * ((o.tk * o.iE) - (((k.B3 * l.et2) - (k.B2 * l.et3)) * o.id)))
  c11 : o.c11 = (o.ww * o.aa) - (o.wa * o.wa)
  c12 : o.c12 = (o.wa * o.ea) - (o.ew * o.aa)
  c13 : o.c13 = (o.ew * o.wa) - (o.ww * o.ea)
  c22 : o.c22 = (o.ee * o.aa) - (o.ea * o.ea)
  c23 : o.c23 = (o.ew * o.ea) - (o.ee * o.wa)
  c33 : o.c33 = (o.ee * o.ww) - (o.ew * o.ew)
  Dh : o.Dh = ((o.ee * o.c11) + (o.ew * o.c12)) + (o.ea * o.c13)
theorem form_E (k : SKit ℝ) (l : SKitE ℝ) (f : SPrF ℝ) (a : SPrM ℝ) : Eform k l f a (form numR k l f a) where
  t0 := rfl
  k1 := (show (form numR k l f a).k1 = ((32 : ℤ) : ℝ) * (((k.ka * k.ka) * k.ka) * f.iq) from rfl).trans (by push_cast <;> ring)
  id := (show (form numR k l f a).id = rroot 1 k.d from rfl).trans (by simp only [rroot1, rroot2])
  iE := (show (form numR k l f a).iE = rroot 1 k.E from rfl).trans (by simp only [rroot1, rroot2])
  w := (show (form numR k l f a).w = ((4 : ℤ) : ℝ) * ((form numR k l f a).iE * (form numR k l f a).id) from rfl).trans (by push_cast <;> ring)
  P2 := rfl
  P3 := rfl
  us := (show (form numR k l f a).us = (((1 : ℤ) : ℝ) / 2 ^ 0) - k.s from rfl).trans (by push_cast <;> ring)
  tk := rfl
  uE := rfl
  Bs := rfl
  BB := rfl
  x := rfl
  sL2 := rfl
  sL3 := rfl
  P2b := rfl
  P3b := rfl
  ee := (show (form numR k l f a).ee = (((((form numR k l f a).tk * ((form numR k l f a).uE * (form numR k l f a).uE)) + ((form numR k l f a).P2 * l.R2)) - ((form numR k l f a).P3 * l.R3)) + (((-4 : ℤ) : ℝ) * ((f.om * (k.S22 * (form numR k l f a).x)) * (form numR k l f a).iE))) + (((-12 : ℤ) : ℝ) * ((k.s * k.ka) * (form numR k l f a).iE)) from rfl).trans (by push_cast <;> ring)
  ew := (show (form numR k l f a).ew = ((((form numR k l f a).tk * ((form numR k l f a).uE * (form numR k l f a).Bs)) + ((form numR k l f a).P2b * (l.R2 - (form numR k l f a).sL2))) - ((form numR k l f a).P3b * (l.R3 - (form numR k l f a).sL3))) + (((6 : ℤ) : ℝ) * ((k.s * (form numR k l f a).BB) * (form numR k l f a).iE)) from rfl).trans (by push_cast <;> ring)
  ea := (show (form numR k l f a).ea = (((((2 : ℤ) : ℝ) * ((form numR k l f a).tk * ((form numR k l f a).uE * (form numR k l f a).iE))) - ((form numR k l f a).P2 * l.L2)) + ((form numR k l f a).P3 * l.L3)) + (((12 : ℤ) : ℝ) * (k.ka * (form numR k l f a).iE)) from rfl).trans (by push_cast <;> ring)
  ww := (show (form numR k l f a).ww = ((((form numR k l f a).tk * ((form numR k l f a).Bs * (form numR k l f a).Bs)) + (((form numR k l f a).P2b * k.B3) * (((form numR k l f a).us * l.R2) + (((-2 : ℤ) : ℝ) * (form numR k l f a).sL2)))) - (((form numR k l f a).P3b * k.B2) * (((form numR k l f a).us * l.R3) + (((-2 : ℤ) : ℝ) * (form numR k l f a).sL3)))) + (((12 : ℤ) : ℝ) * ((k.S22 * (k.B3 * k.B3)) * (form numR k l f a).iE)) from rfl).trans (by push_cast <;> ring)
  wa := (show (form numR k l f a).wa = (((((2 : ℤ) : ℝ) * ((form numR k l f a).tk * ((form numR k l f a).Bs * (form numR k l f a).iE))) - ((form numR k l f a).P2b * (l.R2 + l.L2))) + ((form numR k l f a).P3b * (l.R3 + l.L3))) + (((-6 : ℤ) : ℝ) * ((form numR k l f a).BB * (form numR k l f a).iE)) from rfl).trans (by push_cast <;> ring)
  aa := (show (form numR k l f a).aa = ((4 : ℤ) : ℝ) * ((form numR k l f a).iE * (((form numR k l f a).tk * (form numR k l f a).iE) - (((k.B3 * l.et2) - (k.B2 * l.et3)) * (form numR k l f a).id))) from rfl).trans (by push_cast <;> ring)
  c11 := rfl
  c12 := rfl
  c13 := rfl
  c22 := rfl
  c23 := rfl
  c33 := rfl
  Dh := rfl

/-- the equations of `col` -/
structure Ecol (k : SKit ℝ) (l : SKitE ℝ) (f : SPrF ℝ) (j : SPrK ℝ) (a : SPrM ℝ) (g : SForm ℝ) (o : SCol ℝ) : Prop where
  iv : o.iv = k.v⁻¹
  TK : o.TK = (1 / 2 : ℝ) * ((k.T * f.K) * g.BB)
  SB : o.SB = f.K * (k.S22 * (k.B3 * k.B3))
  cc : o.cc = (12 : ℝ) * ((g.t0 * k.ka) * g.iE)
  TL : o.TL = k.T * l.L2
  h : o.h = j.X3 - (g.x * k.T)
  gg : o.gg = k.u * o.iv
  f2 : o.f2 = -((1 / 2 : ℝ) * (a.m * ((1 : ℝ) + (j.x2 * j.x2))))
  f3 : o.f3 = -((1 / 2 : ℝ) * (a.n * ((o.h * o.h) + (g.x * g.x))))
  r3 : o.r3 = -(o.gg * g.x)
  j3 : o.j3 = o.gg * o.h
  om : o.om = -(o.iv * f.iB2)
  al : o.al = j.X3 * o.iv
  mu : o.mu = (2 : ℝ) * (a.m * k.u)
  mB : o.mB = o.mu * k.B3
  tuE : o.tuE = (g.tk * g.us) * g.iE
  tB : o.tB = g.tk * g.Bs
  tT : o.tT = (2 : ℝ) * ((g.tk * k.T) * g.iE)
  ao : o.ao = o.al + (o.TK * o.om)
  a0 : o.a0 = k.T * ((o.tuE * o.f2) + (o.mu * (l.R2 + (j.x2 * o.TL))))
  a1 : o.a1 = k.T * ((o.tB * o.f2) + (o.mB * ((((1 : ℝ) + (k.T * j.x2)) * l.R2) + ((j.x2 - k.T) * o.TL))))
  a2 : o.a2 = (o.tT * o.f2) + (o.mu * ((j.x2 * l.R2) - o.TL))
  b0 : o.b0 = k.T * (((o.tuE * o.f3) + (o.mu * ((o.r3 * l.R2) - (o.j3 * o.TL)))) + (o.cc * (k.T * o.ao)))
  b1 : o.b1 = k.T * (((o.tB * o.f3) + (o.mB * (((o.r3 - (k.T * o.j3)) * l.R2) - ((o.j3 + (k.T * o.r3)) * o.TL)))) - (o.cc * ((o.TK * o.al) - (o.SB * o.om))))
  b2 : o.b2 = ((o.tT * o.f3) - (o.mu * ((o.j3 * l.R2) + (o.r3 * o.TL)))) - (o.cc * o.ao)
  q22 : o.q22 = ((o.f2 * o.f2) * g.k1) + ((2 : ℝ) * (a.m * ((((1 : ℝ) - (j.x2 * j.x2)) * l.R2) + ((2 : ℝ) * (j.x2 * o.TL)))))
  q23 : o.q23 = ((o.f2 * o.f3) * g.k1) + ((2 : ℝ) * (a.m * (((o.r3 + (j.x2 * o.j3)) * l.R2) - ((o.j3 - (j.x2 * o.r3)) * o.TL))))
  q33 : o.q33 = (((o.f3 * o.f3) * g.k1) + ((2 : ℝ) * (a.m * ((((o.r3 * o.r3) - (o.j3 * o.j3)) * l.R2) + ((-2 : ℝ) * ((o.r3 * o.j3) * o.TL)))))) - (o.cc * (((o.al * o.al) + ((2 : ℝ) * (o.TK * (o.al * o.om)))) - (o.SB * (o.om * o.om))))
  d0 : o.d0 = ((g.c11 * o.a0) + (g.c12 * o.a1)) + (g.c13 * o.a2)
  d1 : o.d1 = ((g.c12 * o.a0) + (g.c22 * o.a1)) + (g.c23 * o.a2)
  d2 : o.d2 = ((g.c13 * o.a0) + (g.c23 * o.a1)) + (g.c33 * o.a2)
  e0 : o.e0 = ((g.c11 * o.b0) + (g.c12 * o.b1)) + (g.c13 * o.b2)
  e1 : o.e1 = ((g.c12 * o.b0) + (g.c22 * o.b1)) + (g.c23 * o.b2)
  e2 : o.e2 = ((g.c13 * o.b0) + (g.c23 * o.b1)) + (g.c33 * o.b2)
  wD : o.wD = (g.t0 * k.s) * g.Dh
  n22 : o.n22 = (((o.wD * o.q22) - (o.a0 * o.d0)) - (o.a1 * o.d1)) - (o.a2 * o.d2)
  n23 : o.n23 = (((o.wD * o.q23) - (o.b0 * o.d0)) - (o.b1 * o.d1)) - (o.b2 * o.d2)
  n33 : o.n33 = (((o.wD * o.q33) - (o.b0 * o.e0)) - (o.b1 * o.e1)) - (o.b2 * o.e2)
theorem col_E (k : SKit ℝ) (l : SKitE ℝ) (f : SPrF ℝ) (j : SPrK ℝ) (a : SPrM ℝ) (g : SForm ℝ) : Ecol k l f j a g (col numR k l f j a g) where
  iv := (show (col numR k l f j a g).iv = rroot 1 k.v from rfl).trans (by simp only [rroot1, rroot2])
  TK := (show (col numR k l f j a g).TK = (((1 : ℤ) : ℝ) / 2 ^ 1) * ((k.T * f.K) * g.BB) from rfl).trans (by push_cast <;> ring)
  SB := rfl
  cc := (show (col numR k l f j a g).cc = ((12 : ℤ) : ℝ) * ((g.t0 * k.ka) * g.iE) from rfl).trans (by push_cast <;> ring)
  TL := rfl
  h := rfl
  gg := rfl
  f2 := (show (col numR k l f j a g).f2 = -((((1 : ℤ) : ℝ) / 2 ^ 1) * (a.m * ((((1 : ℤ) : ℝ) / 2 ^ 0) + (j.x2 * j.x2)))) from rfl).trans (by push_cast <;> ring)
  f3 := (show (col numR k l f j a g).f3 = -((((1 : ℤ) : ℝ) / 2 ^ 1) * (a.n * (((col numR k l f j a g).h * (col numR k l f j a g).h) + (g.x * g.x)))) from rfl).trans (by push_cast <;> ring)
  r3 := rfl
  j3 := rfl
  om := rfl
  al := rfl
  mu := (show (col numR k l f j a g).mu = ((2 : ℤ) : ℝ) * (a.m * k.u) from rfl).trans (by push_cast <;> ring)
  mB := rfl
  tuE := rfl
  tB := rfl
  tT := (show (col numR k l f j a g).tT = ((2 : ℤ) : ℝ) * ((g.tk * k.T) * g.iE) from rfl).trans (by push_cast <;> ring)
  ao := rfl
  a0 := rfl
  a1 := (show (col numR k l f j a g).a1 = k.T * (((col numR k l f j a g).tB * (col numR k l f j a g).f2) + ((col numR k l f j a g).mB * ((((((1 : ℤ) : ℝ) / 2 ^ 0) + (k.T * j.x2)) * l.R2) + ((j.x2 - k.T) * (col numR k l f j a g).TL)))) from rfl).trans (by push_cast <;> ring)
  a2 := rfl
  b0 := rfl
  b1 := rfl
  b2 := rfl
  q22 := (show (col numR k l f j a g).q22 = (((col numR k l f j a g).f2 * (col numR k l f j a g).f2) * g.k1) + (((2 : ℤ) : ℝ) * (a.m * ((((((1 : ℤ) : ℝ) / 2 ^ 0) - (j.x2 * j.x2)) * l.R2) + (((2 : ℤ) : ℝ) * (j.x2 * (col numR k l f j a g).TL))))) from rfl).trans (by push_cast <;> ring)
  q23 := (show (col numR k l f j a g).q23 = (((col numR k l f j a g).f2 * (col numR k l f j a g).f3) * g.k1) + (((2 : ℤ) : ℝ) * (a.m * ((((col numR k l f j a g).r3 + (j.x2 * (col numR k l f j a g).j3)) * l.R2) - (((col numR k l f j a g).j3 - (j.x2 * (col numR k l f j a g).r3)) * (col numR k l f j a g).TL)))) from rfl).trans (by push_cast <;> ring)
  q33 := (show (col numR k l f j a g).q33 = ((((col numR k l f j a g).f3 * (col numR k l f j a g).f3) * g.k1) + (((2 : ℤ) : ℝ) * (a.m * (((((col numR k l f j a g).r3 * (col numR k l f j a g).r3) - ((col numR k l f j a g).j3 * (col numR k l f j a g).j3)) * l.R2) + (((-2 : ℤ) : ℝ) * (((col numR k l f j a g).r3 * (col numR k l f j a g).j3) * (col numR k l f j a g).TL)))))) - ((col numR k l f j a g).cc * ((((col numR k l f j a g).al * (col numR k l f j a g).al) + (((2 : ℤ) : ℝ) * ((col numR k l f j a g).TK * ((col numR k l f j a g).al * (col numR k l f j a g).om)))) - ((col numR k l f j a g).SB * ((col numR k l f j a g).om * (col numR k l f j a g).om)))) from rfl).trans (by push_cast <;> ring)
  d0 := rfl
  d1 := rfl
  d2 := rfl
  e0 := rfl
  e1 := rfl
  e2 := rfl
  wD := rfl
  n22 := rfl
  n23 := rfl
  n33 := rfl

/-- the equations of `pw` -/
structure Epw (a : SPrM ℝ) (r : SPrR ℝ) (t3 : ℝ) (o : SPw ℝ) : Prop where
  ny : o.ny = a.n * r.y2
  c2 : o.c2 = o.ny * (o.ny * o.ny)
  c3 : o.c3 = t3 * (t3 * t3)
  p : o.p = (1 / 2 : ℝ) * r.R
  q : o.q = -((1 / 2 : ℝ) * r.J)
  pp : o.pp = o.p * o.p
  qq : o.qq = o.q * o.q
  n3 : o.n3 = a.nn * a.n
  cr : o.cr = o.n3 * (o.p * (o.pp + ((-3 : ℝ) * o.qq)))
  ci : o.ci = o.n3 * (o.q * (((3 : ℝ) * o.pp) - o.qq))
theorem pw_E (a : SPrM ℝ) (r : SPrR ℝ) (t3 : ℝ) : Epw a r t3 (pw numR a r t3) where
  ny := rfl
  c2 := rfl
  c3 := rfl
  p := (show (pw numR a r t3).p = (((1 : ℤ) : ℝ) / 2 ^ 1) * r.R from rfl).trans (by push_cast <;> ring)
  q := (show (pw numR a r t3).q = -((((1 : ℤ) : ℝ) / 2 ^ 1) * r.J) from rfl).trans (by push_cast <;> ring)
  pp := rfl
  qq := rfl
  n3 := rfl
  cr := (show (pw numR a r t3).cr = (pw numR a r t3).n3 * ((pw numR a r t3).p * ((pw numR a r t3).pp + (((-3 : ℤ) : ℝ) * (pw numR a r t3).qq))) from rfl).trans (by push_cast <;> ring)
  ci := (show (pw numR a r t3).ci = (pw numR a r t3).n3 * ((pw numR a r t3).q * ((((3 : ℤ) : ℝ) * (pw numR a r t3).pp) - (pw numR a r t3).qq)) from rfl).trans (by push_cast <;> ring)

/-- the equations of `pw3` -/
structure Epw3 (a : SPrM ℝ) (r : SPrR ℝ) (o : SPw3 ℝ) : Prop where
  t3 : o.t3 = r.t2
  y3 : o.y3 = r.t2 * (a.n⁻¹)
  c2 : o.c2 = r.y2 * (r.y2 * r.y2)
  c3 : o.c3 = o.y3 * (o.y3 * o.y3)
  p : o.p = (1 / 2 : ℝ) * r.R
  q : o.q = -((1 / 2 : ℝ) * r.J)
  pp : o.pp = o.p * o.p
  qq : o.qq = o.q * o.q
  cr : o.cr = o.p * (o.pp + ((-3 : ℝ) * o.qq))
  ci : o.ci = o.q * (((3 : ℝ) * o.pp) - o.qq)
theorem pw3_E (a : SPrM ℝ) (r : SPrR ℝ) : Epw3 a r (pw3 numR a r) where
  t3 := rfl
  y3 := (show (pw3 numR a r).y3 = r.t2 * (rroot 1 a.n) from rfl).trans (by simp only [rroot1, rroot2])
  c2 := rfl
  c3 := rfl
  p := (show (pw3 numR a r).p = (((1 : ℤ) : ℝ) / 2 ^ 1) * r.R from rfl).trans (by push_cast <;> ring)
  q := (show (pw3 numR a r).q = -((((1 : ℤ) : ℝ) / 2 ^ 1) * r.J) from rfl).trans (by push_cast <;> ring)
  pp := rfl
  qq := rfl
  cr := (show (pw3 numR a r).cr = (pw3 numR a r).p * ((pw3 numR a r).pp + (((-3 : ℤ) : ℝ) * (pw3 numR a r).qq)) from rfl).trans (by push_cast <;> ring)
  ci := (show (pw3 numR a r).ci = (pw3 numR a r).q * ((((3 : ℤ) : ℝ) * (pw3 numR a r).pp) - (pw3 numR a r).qq) from rfl).trans (by push_cast <;> ring)

/-- the equations of `pw4` -/
structure Epw4 (a : SPrM ℝ) (r : SPrR ℝ) (o : SPw4 ℝ) : Prop where
  h : o.h = (r.t2 * r.t2) + (r.J * r.J)
  t3 : o.t3 = o.h * ((Real.sqrt o.h)⁻¹)
  ny : o.ny = a.n * r.y2
  c2 : o.c2 = o.ny * (o.ny * o.ny)
  c3 : o.c3 = o.t3 * (o.t3 * o.t3)
  p : o.p = (1 / 2 : ℝ) * r.R
  q : o.q = -((1 / 2 : ℝ) * r.J)
  pp : o.pp = o.p * o.p
  qq : o.qq = o.q * o.q
  n3 : o.n3 = a.nn * a.n
  cr : o.cr = o.n3 * (o.p * (o.pp + ((-3 : ℝ) * o.qq)))
  ci : o.ci = o.n3 * (o.q * (((3 : ℝ) * o.pp) - o.qq))
theorem pw4_E (a : SPrM ℝ) (r : SPrR ℝ) : Epw4 a r (pw4 numR a r) where
  h := rfl
  t3 := (show (pw4 numR a r).t3 = (pw4 numR a r).h * (rroot 2 (pw4 numR a r).h) from rfl).trans (by simp only [rroot1, rroot2])
  ny := rfl
  c2 := rfl
  c3 := rfl
  p := (show (pw4 numR a r).p = (((1 : ℤ) : ℝ) / 2 ^ 1) * r.R from rfl).trans (by push_cast <;> ring)
  q := (show (pw4 numR a r).q = -((((1 : ℤ) : ℝ) / 2 ^ 1) * r.J) from rfl).trans (by push_cast <;> ring)
  pp := rfl
  qq := rfl
  n3 := rfl
  cr := (show (pw4 numR a r).cr = (pw4 numR a r).n3 * ((pw4 numR a r).p * ((pw4 numR a r).pp + (((-3 : ℤ) : ℝ) * (pw4 numR a r).qq))) from rfl).trans (by push_cast <;> ring)
  ci := (show (pw4 numR a r).ci = (pw4 numR a r).n3 * ((pw4 numR a r).q * ((((3 : ℤ) : ℝ) * (pw4 numR a r).pp) - (pw4 numR a r).qq)) from rfl).trans (by push_cast <;> ring)

/-- the equations of `abr1` -/
structure Eabr1 (k : SKit ℝ) (j : SPrK ℝ) (a : SPrM ℝ) (r : SPrR ℝ) (t3 : ℝ) (o : SAbr1 ℝ) : Prop where
  et : o.et = j.A - j.xi
  W2 : o.W2 = (o.et * k.B2) - k.T
  W3 : o.W3 = (o.et * k.B3) - k.T
  dW : o.dW = o.et * k.d
  w2 : o.w2 = ((2 : ℝ) * o.W2) + (a.n * o.dW)
  w3 : o.w3 = ((2 : ℝ) * o.W3) - (a.m * o.dW)
  w0 : o.w0 = (a.m * o.W2) + (a.n * o.W3)
  Ab : o.Ab = (((a.M * r.J) - (o.w0 * r.R)) + (o.w2 * r.t2)) - (o.w3 * t3)
theorem abr1_E (k : SKit ℝ) (j : SPrK ℝ) (a : SPrM ℝ) (r : SPrR ℝ) (t3 : ℝ) : Eabr1 k j a r t3 (abr1 numR k j a r t3) where
  et := rfl
  W2 := rfl
  W3 := rfl
  dW := rfl
  w2 := (show (abr1 numR k j a r t3).w2 = (((2 : ℤ) : ℝ) * (abr1 numR k j a r t3).W2) + (a.n * (abr1 numR k j a r t3).dW) from rfl).trans (by push_cast <;> ring)
  w3 := (show (abr1 numR k j a r t3).w3 = (((2 : ℤ) : ℝ) * (abr1 numR k j a r t3).W3) - (a.m * (abr1 numR k j a r t3).dW) from rfl).trans (by push_cast <;> ring)
  w0 := rfl
  Ab := rfl

/-- the equations of `abr2` -/
structure Eabr2 (k : SKit ℝ) (j : SPrK ℝ) (a : SPrM ℝ) (r : SPrR ℝ) (t3 : ℝ) (o : SAbr2 ℝ) : Prop where
  et : o.et = j.A - j.xi
  W2 : o.W2 = (o.et * k.B2) - k.T
  W3 : o.W3 = (o.et * k.B3) - k.T
  dW : o.dW = o.et * k.d
  w2 : o.w2 = ((2 : ℝ) * o.W2) + (a.n * o.dW)
  w3 : o.w3 = ((2 : ℝ) * o.W3) - (a.m * o.dW)
  w0 : o.w0 = (a.m * o.W2) + (a.n * o.W3)
  Ab : o.Ab = (((a.M * r.J) - (o.w0 * r.R)) - (o.w2 * r.t2)) - (o.w3 * t3)
theorem abr2_E (k : SKit ℝ) (j : SPrK ℝ) (a : SPrM ℝ) (r : SPrR ℝ) (t3 : ℝ) : Eabr2 k j a r t3 (abr2 numR k j a r t3) where
  et := rfl
  W2 := rfl
  W3 := rfl
  dW := rfl
  w2 := (show (abr2 numR k j a r t3).w2 = (((2 : ℤ) : ℝ) * (abr2 numR k j a r t3).W2) + (a.n * (abr2 numR k j a r t3).dW) from rfl).trans (by push_cast <;> ring)
  w3 := (show (abr2 numR k j a r t3).w3 = (((2 : ℤ) : ℝ) * (abr2 numR k j a r t3).W3) - (a.m * (abr2 numR k j a r t3).dW) from rfl).trans (by push_cast <;> ring)
  w0 := rfl
  Ab := rfl

/-- the equations of `phi` -/
structure Ephi (k : SKit ℝ) (a : SPrM ℝ) (c0 : ℝ) (c2 : ℝ) (c3 : ℝ) (o : SPhi ℝ) : Prop where
  S : o.S = (((2 : ℝ) * c0) + (a.m * c2)) + (a.n * c3)
  a_ : o.a_ = ((a.M * c2) - o.S) * k.B3
  b_ : o.b_ = ((a.M * c3) - o.S) * k.B2
theorem phi_E (k : SKit ℝ) (a : SPrM ℝ) (c0 : ℝ) (c2 : ℝ) (c3 : ℝ) : Ephi k a c0 c2 c3 (phi numR k a c0 c2 c3) where
  S := (show (phi numR k a c0 c2 c3).S = ((((2 : ℤ) : ℝ) * c0) + (a.m * c2)) + (a.n * c3) from rfl).trans (by push_cast <;> ring)
  a_ := rfl
  b_ := rfl

/-- the equations of `phj` -/
structure Ephj (k : SKit ℝ) (a : SPrM ℝ) (c2 : ℝ) (c3 : ℝ) (o : SPhj ℝ) : Prop where
  S : o.S = (a.m * c2) + (a.n * c3)
  a_ : o.a_ = ((a.M * c2) - o.S) * k.B3
  b_ : o.b_ = ((a.M * c3) - o.S) * k.B2
theorem phj_E (k : SKit ℝ) (a : SPrM ℝ) (c2 : ℝ) (c3 : ℝ) : Ephj k a c2 c3 (phj numR k a c2 c3) where
  S := rfl
  a_ := rfl
  b_ := rfl

/-- the equations of `hh` -/
structure Ehh (c : SCol ℝ) (x : SPhi ℝ) (y : SPhi ℝ) (o : SHh ℝ) : Prop where
  H : o.H = ((c.n22 * (x.a_ * y.a_)) + (c.n23 * ((x.a_ * y.b_) + (x.b_ * y.a_)))) + (c.n33 * (x.b_ * y.b_))
theorem hh_E (c : SCol ℝ) (x : SPhi ℝ) (y : SPhi ℝ) : Ehh c x y (hh numR c x y) where
  H := rfl

/-- the equations of `for3pp` -/
structure Efor3pp (r : SPrR ℝ) (w : SPw3 ℝ) (o : SFor3pp ℝ) : Prop where
  Pr : o.Pr = (r.R + r.t2) + w.t3
  b0 : o.b0 = (-(r.J * w.cr)) - (o.Pr * w.ci)
  b2 : o.b2 = -(r.J * w.c2)
  b3 : o.b3 = -(r.J * w.c3)
  d2 : o.d2 = o.Pr * w.c2
  d3 : o.d3 = -(o.Pr * w.c3)
theorem for3pp_E (r : SPrR ℝ) (w : SPw3 ℝ) : Efor3pp r w (for3pp numR r w) where
  Pr := rfl
  b0 := rfl
  b2 := rfl
  b3 := rfl
  d2 := rfl
  d3 := rfl

/-- the equations of `for3pm` -/
structure Efor3pm (r : SPrR ℝ) (w : SPw3 ℝ) (o : SFor3pm ℝ) : Prop where
  Pr : o.Pr = (r.R + r.t2) - w.t3
  b0 : o.b0 = (-(r.J * w.cr)) - (o.Pr * w.ci)
  b2 : o.b2 = -(r.J * w.c2)
  b3 : o.b3 = r.J * w.c3
  d2 : o.d2 = o.Pr * w.c2
  d3 : o.d3 = -(o.Pr * w.c3)
theorem for3pm_E (r : SPrR ℝ) (w : SPw3 ℝ) : Efor3pm r w (for3pm numR r w) where
  Pr := rfl
  b0 := rfl
  b2 := rfl
  b3 := rfl
  d2 := rfl
  d3 := rfl

/-- the equations of `for3mp` -/
structure Efor3mp (r : SPrR ℝ) (w : SPw3 ℝ) (o : SFor3mp ℝ) : Prop where
  Pr : o.Pr = (r.R - r.t2) + w.t3
  b0 : o.b0 = (-(r.J * w.cr)) - (o.Pr * w.ci)
  b2 : o.b2 = r.J * w.c2
  b3 : o.b3 = -(r.J * w.c3)
  d2 : o.d2 = o.Pr * w.c2
  d3 : o.d3 = -(o.Pr * w.c3)
theorem for3mp_E (r : SPrR ℝ) (w : SPw3 ℝ) : Efor3mp r w (for3mp numR r w) where
  Pr := rfl
  b0 := rfl
  b2 := rfl
  b3 := rfl
  d2 := rfl
  d3 := rfl

/-- the equations of `for3mm` -/
structure Efor3mm (r : SPrR ℝ) (w : SPw3 ℝ) (o : SFor3mm ℝ) : Prop where
  Pr : o.Pr = (r.R - r.t2) - w.t3
  b0 : o.b0 = (-(r.J * w.cr)) - (o.Pr * w.ci)
  b2 : o.b2 = r.J * w.c2
  b3 : o.b3 = r.J * w.c3
  d2 : o.d2 = o.Pr * w.c2
  d3 : o.d3 = -(o.Pr * w.c3)
theorem for3mm_E (r : SPrR ℝ) (w : SPw3 ℝ) : Efor3mm r w (for3mm numR r w) where
  Pr := rfl
  b0 := rfl
  b2 := rfl
  b3 := rfl
  d2 := rfl
  d3 := rfl

/-- the equations of `for4pp` -/
structure Efor4pp (r : SPrR ℝ) (w : SPw4 ℝ) (o : SFor4pp ℝ) : Prop where
  Sa : o.Sa = r.t2 + w.t3
  b0 : o.b0 = -(r.J * w.ci)
  b2 : o.b2 = o.Sa * w.c2
  b3 : o.b3 = -(o.Sa * w.c3)
  d0 : o.d0 = o.Sa * w.ci
  d2 : o.d2 = r.J * w.c2
  d3 : o.d3 = r.J * w.c3
theorem for4pp_E (r : SPrR ℝ) (w : SPw4 ℝ) : Efor4pp r w (for4pp numR r w) where
  Sa := rfl
  b0 := rfl
  b2 := rfl
  b3 := rfl
  d0 := rfl
  d2 := rfl
  d3 := rfl

/-- the equations of `for4pm` -/
structure Efor4pm (r : SPrR ℝ) (w : SPw4 ℝ) (o : SFor4pm ℝ) : Prop where
  Sa : o.Sa = r.t2 - w.t3
  b0 : o.b0 = -(r.J * w.ci)
  b2 : o.b2 = o.Sa * w.c2
  b3 : o.b3 = o.Sa * w.c3
  d0 : o.d0 = o.Sa * w.ci
  d2 : o.d2 = r.J * w.c2
  d3 : o.d3 = -(r.J * w.c3)
theorem for4pm_E (r : SPrR ℝ) (w : SPw4 ℝ) : Efor4pm r w (for4pm numR r w) where
  Sa := rfl
  b0 := rfl
  b2 := rfl
  b3 := rfl
  d0 := rfl
  d2 := rfl
  d3 := rfl

end KSL

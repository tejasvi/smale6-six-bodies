import KD

set_option autoImplicit false

/-!
# KF.lean: the functions of a kite that the boxes decide

Definitions only (formulas in PROOF.md):
the determinant `D3` and the bordered determinants `N22, N23, N33` of the linearized core, the square roots `KT` of the T1 data, the relations,
the number `Abr` (its sign is the sign of `-A` of the full proof), the forcings of the classes.
-/

namespace KS

namespace KD

variable (k : KD)

noncomputable def M : ℝ := 2 + k.m + k.n
noncomputable def K : ℝ := 4 * k.pi ^ 2
noncomputable def E : ℝ := 1 + k.T ^ 2
noncomputable def t0 : ℝ := k.pi ^ 3 - 1
noncomputable def t3 : ℝ := k.g ^ 3 - 1
noncomputable def X2 : ℝ := k.x2 + k.T
noncomputable def X3 : ℝ := k.x3 + k.T
noncomputable def Y2 : ℝ := k.W2 + k.T
noncomputable def Y3 : ℝ := k.W3 + k.T
/-- `B_j = Im (Ph0j^-2) / T + 2 / K` -/
noncomputable def B2 : ℝ := (k.X2 + k.Y2) / (k.T * k.K)
noncomputable def B3 : ℝ := (k.X3 + k.Y3) / (k.T * k.K)
/-- `S_2^2 = Re (Ph02^-2) - T Im (Ph02^-2) - E / K` -/
noncomputable def S22 : ℝ := -(k.X2 * k.Y2) / k.K

/-- real and imaginary part of `(a + i b)^-5` -/
noncomputable def k5r (a b : ℝ) : ℝ := (a ^ 5 - 10 * a ^ 3 * b ^ 2 + 5 * a * b ^ 4) / (a ^ 2 + b ^ 2) ^ 5
noncomputable def k5i (a b : ℝ) : ℝ := -(5 * a ^ 4 * b - 10 * a ^ 2 * b ^ 3 + b ^ 5) / (a ^ 2 + b ^ 2) ^ 5

/-- a vector `(e01, e02, e03, e23)` with its coordinates `(eps, om, al)` -/
structure Vec where
  e01 : ℝ
  r02 : ℝ
  j02 : ℝ
  r03 : ℝ
  j03 : ℝ
  e23 : ℝ
  eps : ℝ
  om : ℝ
  al : ℝ

noncomputable def Xe : Vec := ⟨k.t0 * (1 - k.T ^ 2) / k.E, k.u, 0, k.v, 0, k.t3, 1, 0, 0⟩
noncomputable def Xw : Vec := ⟨k.t0 * (k.B2 + k.B3), k.u * k.B3, k.u * k.B3 * k.T, k.v * k.B2, k.v * k.B2 * k.T, 0, 0, 1, 0⟩
noncomputable def Xa : Vec := ⟨2 * k.t0 * k.T / k.E, 0, k.u, 0, k.v, 0, 0, 0, 1⟩
noncomputable def F2 : Vec := ⟨-(k.m / 2) * (1 + k.x2 ^ 2), 1, -k.x2, 0, 0, 0, 0, 0, 0⟩
noncomputable def F3 : Vec := ⟨-(k.n / 2) * (1 + k.x3 ^ 2), 0, 0, 1, -k.x3, 0, 0, 0, 0⟩

/-- the part of the form in the coordinates `(eps, om, al)` -/
noncomputable def AC (x y : Vec) : ℝ :=
  x.al * y.al + k.T ^ 2 * (x.eps * y.eps) - k.T * (x.al * y.eps + x.eps * y.al) +
    k.T * k.K * k.B2 * k.B3 / 2 * (x.al * y.om + x.om * y.al) - k.T ^ 2 * k.K * k.B2 * k.B3 / 2 * (x.eps * y.om + x.om * y.eps) -
    k.K * k.S22 * k.B3 ^ 2 * (x.om * y.om)

/-- the symmetric form `Q` -/
noncomputable def Q (x y : Vec) : ℝ :=
  k.K * (x.e01 * y.e01 / k.pi ^ 5 +
    2 * k.m * ((x.r02 * y.r02 - x.j02 * y.j02) * k5r k.a2 k.b2 - (x.r02 * y.j02 + x.j02 * y.r02) * k5i k.a2 k.b2) +
    2 * k.n * ((x.r03 * y.r03 - x.j03 * y.j03) * k5r k.a3 k.b3 - (x.r03 * y.j03 + x.j03 * y.r03) * k5i k.a3 k.b3) +
    k.m * k.n / k.g ^ 5 * (x.e23 * y.e23)) - 12 * k.t0 / k.E * k.AC x y

noncomputable def D3 : ℝ :=
  Matrix.det !![k.Q k.Xe k.Xe, k.Q k.Xe k.Xw, k.Q k.Xe k.Xa;
    k.Q k.Xw k.Xe, k.Q k.Xw k.Xw, k.Q k.Xw k.Xa;
    k.Q k.Xa k.Xe, k.Q k.Xa k.Xw, k.Q k.Xa k.Xa]

/-- the bordered determinant with `f` in the last column and `f'` in the last row -/
noncomputable def N (f f' : Vec) : ℝ :=
  Matrix.det !![k.Q k.Xe k.Xe, k.Q k.Xe k.Xw, k.Q k.Xe k.Xa, k.Q k.Xe f;
    k.Q k.Xw k.Xe, k.Q k.Xw k.Xw, k.Q k.Xw k.Xa, k.Q k.Xw f;
    k.Q k.Xa k.Xe, k.Q k.Xa k.Xw, k.Q k.Xa k.Xa, k.Q k.Xa f;
    k.Q f' k.Xe, k.Q f' k.Xw, k.Q f' k.Xa, k.Q f' f]

/-- the bilinear form of the forcings: `f = (f2, f3)`, `f' = (f2', f3')` with `f_j = M beta_j - sum m_l beta_l` -/
noncomputable def H (f2 f3 g2 g3 : ℝ) : ℝ :=
  k.N k.F2 k.F2 * (f2 / k.B2) * (g2 / k.B2) + k.N k.F2 k.F3 * ((f2 / k.B2) * (g3 / k.B3) + (f3 / k.B3) * (g2 / k.B2)) +
    k.N k.F3 k.F3 * (f3 / k.B3) * (g3 / k.B3)

/-- `M` times the centred positions of the bodies 2, 3 and real part of body 0 (imaginary part `M`) -/
noncomputable def z2 : ℝ := 2 * k.x2 + k.n * (k.x2 - k.x3)
noncomputable def z3 : ℝ := 2 * k.x3 - k.m * (k.x2 - k.x3)
noncomputable def z0 : ℝ := -(k.m * k.x2 + k.n * k.x3)
noncomputable def w2 : ℝ := 2 * k.W2 + k.n * (k.W2 - k.W3)
noncomputable def w3 : ℝ := 2 * k.W3 - k.m * (k.W2 - k.W3)
noncomputable def w0 : ℝ := -(k.m * k.W2 + k.n * k.W3)

end KD

/-- the square roots of the T1 data: `y2 = z2^(-1/2)`, `y3 = z3^(-1/2)`, `p + i q = (z0 + i M)^(-1/2)`, `p > 0 > q` -/
structure KT extends KD where
  y2 : ℝ
  y3 : ℝ
  p : ℝ
  q : ℝ
  hy2 : 0 < y2
  hy3 : 0 < y3
  hp : 0 < p
  hq : q < 0
  hy2s : y2 ^ 2 * toKD.z2 = 1
  hy3s : y3 ^ 2 * toKD.z3 = 1
  hpr : (p ^ 2 - q ^ 2) * toKD.z0 - 2 * p * q * toKD.M = 1
  hpi : (p ^ 2 - q ^ 2) * toKD.M + 2 * p * q * toKD.z0 = 0

namespace KT

variable (k : KT)

/-- real and imaginary part of `y0^3` -/
noncomputable def cr : ℝ := k.p ^ 3 - 3 * k.p * k.q ^ 2
noncomputable def ci : ℝ := 3 * k.p ^ 2 * k.q - k.q ^ 3

/-- the T1 relations: `s2, s3` the signs `al2, al3` of the canonical class (`al0 = 1`, `y0, y2, y3` as above) -/
def EE (s2 s3 : ℝ) : Prop := 2 * k.p + s2 * (k.m * k.y2) + s3 * (k.n * k.y3) = 0
def Mx : Prop := k.m * k.y2 = k.n * k.y3
def OO : Prop := (k.m * k.y2) ^ 2 - (k.n * k.y3) ^ 2 + 4 * k.q ^ 2 = 0
def Anti (s2 s3 : ℝ) : Prop := -2 * k.q + s2 * (k.m * k.y2) + s3 * (k.n * k.y3) = 0

/-- `2 Re (w0 y0) + s2 m w2 y2 + s3 n w3 y3` in this frame: a negative multiple of the full proof's `A` in the class EE -/
noncomputable def Abr (s2 s3 : ℝ) : ℝ :=
  2 * (k.toKD.w0 * k.p - k.toKD.M * k.q) + s2 * (k.m * k.toKD.w2 * k.y2) + s3 * (k.n * k.toKD.w3 * k.y3)

/-- the forcing `f_j = M beta_j - sum m_l beta_l` for `beta = (c0 + i c0', c0 - i c0', c2, c3)` -/
noncomputable def f2 (c0 c2 c3 : ℝ) : ℝ := k.toKD.M * c2 - (2 * c0 + k.m * c2 + k.n * c3)
noncomputable def f3 (c0 c2 c3 : ℝ) : ℝ := k.toKD.M * c3 - (2 * c0 + k.m * c2 + k.n * c3)
/-- the form on two forcings given by `(Re beta0, beta2, beta3)` -/
noncomputable def HH (c d : ℝ × ℝ × ℝ) : ℝ :=
  k.toKD.H (k.f2 c.1 c.2.1 c.2.2) (k.f3 c.1 c.2.1 c.2.2) (k.f2 d.1 d.2.1 d.2.2) (k.f3 d.1 d.2.1 d.2.2)

/-- the full proof's forcing `b0` of the class EE and of the antiphase class -/
noncomputable def bEE (s2 s3 : ℝ) : ℝ × ℝ × ℝ := (k.cr, s2 * k.y2 ^ 3, s3 * k.y3 ^ 3)
noncomputable def bAnti (s2 s3 : ℝ) : ℝ × ℝ × ℝ := (k.ci, -s2 * k.y2 ^ 3, -s3 * k.y3 ^ 3)

/-- the two forcings of the Mixed class, `al = (1, 1, s2, s3)`, `be = (1, -1, 1, -1)` (up to signs) -/
noncomputable def PreMx (s2 s3 : ℝ) : ℝ := 2 * k.p + s2 * (k.m * k.y2) + s3 * (k.n * k.y3)
noncomputable def BMx (s2 s3 : ℝ) : ℝ × ℝ × ℝ :=
  (2 * k.q * k.cr - k.PreMx s2 s3 * k.ci, 2 * k.q * s2 * k.y2 ^ 3, 2 * k.q * s3 * k.y3 ^ 3)
noncomputable def CMx (s2 s3 : ℝ) : ℝ × ℝ × ℝ := (0, k.PreMx s2 s3 * k.y2 ^ 3, -(k.PreMx s2 s3 * k.y3 ^ 3))

/-- the two forcings of the class OO, `al = (1, -1, s2, s3)`, `be = (1, -1, s2, -s3)` (up to signs) -/
noncomputable def SaOO (s2 s3 : ℝ) : ℝ := s2 * (k.m * k.y2) + s3 * (k.n * k.y3)
noncomputable def BOO (s2 s3 : ℝ) : ℝ × ℝ × ℝ :=
  (2 * k.q * k.ci, k.SaOO s2 s3 * s2 * k.y2 ^ 3, -(k.SaOO s2 s3 * s3 * k.y3 ^ 3))
noncomputable def COO (s2 s3 : ℝ) : ℝ × ℝ × ℝ :=
  (k.SaOO s2 s3 * k.ci, -(2 * k.q * s2 * k.y2 ^ 3), -(2 * k.q * s3 * k.y3 ^ 3))

end KT

end KS

import LinDefs

set_option autoImplicit false
set_option linter.unusedVariables false

/-! # TileLetters (INPUT 32): the equations of the tiles of the strip as functions of the letters

`TL`: all letters of a tile. `posF`: the 15 equations of the positions and hats. `Xn`: the split unknowns of the linear layer.
`linF`: the 9 equations of the linear layer and of the two outputs `oA, oB`. `nhv`: the output of the cut by `HoldR`.
The programs of `SysP, SysR, SysX` compute exactly these functions (`SemP, SemR, SemX`). -/

namespace P32T
open P32L

/-- all letters of a tile: the position letters `Pt`, `T`, the light bodies, the hats, the small numbers, the signs -/
structure TL (K : Type*) extends Pt K where
  (T y2 y3 y0h y1h rr mh mu y0 y1 eJ N1 Mp Y1S s2c s3c t2c t3c : K)

section
variable {K : Type*} [Field K]

namespace TL
variable (q : TL K)
def a2 : K := q.t - q.u * (1 + q.S)
def a3 : K := q.t + q.v * (1 + q.S)
/-- the two sums of signs in the hat equations -/
def Sg : K := q.s2c * (q.ve2 * q.y2) + q.s3c * (q.ue3 * q.y3)
def Sp : K := q.t2c * (q.ve2 * q.y2) + q.t3c * (q.ue3 * q.y3)
end TL

/-- the 15 equations of the positions and hats -/
def posF (q : TL K) : ℕ → K
  | 0 => (1 + q.T^2) * q.S - 2 * q.T
  | 1 => (1 + q.T^2) * q.c - (1 - q.T^2)
  | 2 => q.t * q.a12 - (1 + q.t) * q.R * q.a02
  | 3 => q.t * q.a13 - (1 + q.t) * q.R * q.a03
  | 4 => q.x12^2 * ((q.t - q.u)^2 - (q.u * q.S)^2) - 1
  | 5 => q.x13^2 * ((q.t + q.v)^2 - (q.v * q.S)^2) - 1
  | 6 => q.x02^2 * ((1 + (q.t - q.u))^2 - (q.u * q.S)^2) - 1
  | 7 => q.x03^2 * ((1 + (q.t + q.v))^2 - (q.v * q.S)^2) - 1
  | 8 => q.y2^2 * (q.N1 + q.Mp * q.a2) - 1
  | 9 => q.y3^2 * (q.N1 + q.Mp * q.a3) - 1
  | 10 => q.J * (1 + q.t) * q.eJ - 1
  | 11 => q.y0h * (1 + q.y0) + (q.ve2 * (1 + q.a2) + q.ue3 * (1 + q.a3)) * q.y0^2
  | 12 => q.y1h * (1 + q.y1) + (q.rr - (q.ve2 * q.a2 + q.ue3 * q.a3)) * q.y1^2
  | 13 => q.rr * q.mu * q.y0 + q.mh * q.y0 + q.y0h - (q.y1h + q.Sg)
  | 14 => q.rr * q.y0 + q.y0h - (q.mh * q.Y1S + q.y1h + q.Sp)
  | _ => 0

/-- the outputs of a position tile: `(value - base) / c^3` for L R mu y0 y1 eJ N1 Mp Y1S l2 l3 -/
def outF (q : TL K) : ℕ → K
  | 0 => -(q.rho^3 * q.a02 * q.a13 * q.J * (1 + q.t))
  | 1 => q.rho^2 * q.rr
  | 2 => q.rho^2 * q.mh
  | 3 => q.rho^2 * q.y0h
  | 4 => q.rho^2 * q.y1h
  | 5 => q.L * q.rho^3
  | 6 => q.rho^2 * (q.rr - (q.ve2 * q.a2 + q.ue3 * q.a3))
  | 7 => q.rho^2 * (q.rr + q.ve2 + q.ue3)
  | 8 => q.rho^2 * (q.y1h + q.Sp)
  | 9 => q.rho^2 * q.ve2
  | 10 => q.rho^2 * q.ue3
  | _ => 0

/-- the bracket `R (3 L (Ds - De) - ((1-L)/om) (1 + om De))` of STRIP.md section 7 -/
def RDs (p : Pt K) : K := (p.ve2 + p.ue3) * (p.R + 1) + p.om * (p.ve2 * p.ue3)
def RDe (p : Pt K) : K := p.R * (p.ue3 * p.x03 - p.ve2 * p.x02) + (p.ve2 * p.x12 + p.ue3 * p.x13) - p.rho * p.c^2 * (p.ve2 * p.ue3)
def RNH (p : Pt K) : K := 3 * (p.L * (RDs p - RDe p)) - p.rho * (1 + p.t) * p.J * p.a02 * p.a13 * (p.R + p.om * RDe p)
/-- the output of the cut -/
def nhv (p : Pt K) : K := 250 * RNH p - 1000 * p.v + 52

/-- the split unknowns: `U = S U1 + v U2`, `La = S L1 + v L2` -/
structure Xn (K : Type*) where
  (U1 U2 L1 L2 W G Q oA oB : K)

variable (p : Pt K) (x : Xn K)
def d02 : K := 3 * p.x02^5 * (1 + p.s2)
def d12 : K := 3 * p.x12^5 * p.s2
def d03 : K := 3 * p.x03^5 * (1 + p.s3)
def d13 : K := 3 * p.x13^5 * p.s3
/-- the unknowns of the linear layer -/
def un : Un K := ⟨p.S * x.U1 + p.v * x.U2, p.S * x.L1 + p.v * x.L2, x.W, x.G, x.Q⟩
def V4 : K := x.W + p.c^2 * x.Q
def K20a : K := (1 + p.s2) * (x.U1 + p.om * x.L1) + p.u * p.S * x.G
def K21a : K := p.s2 * x.U1 + p.u * p.S * x.G
def K30a : K := (1 + p.s3) * (x.U1 + p.om * x.L1) - p.v * p.S * x.G
def K31a : K := p.s3 * x.U1 - p.v * p.S * x.G
def X2a : K := p.R * (d02 p * K20a p x - p.a02 * (p.om * x.L1)) - d12 p * K21a p x
def X3a : K := -(p.R * (d03 p * K30a p x + p.a03 * (p.om * x.L1)) + d13 p * K31a p x)
def P2 : K := p.v * x.U2 + p.u * x.W
def P2p : K := P2 p x + p.v * (p.om * x.L2)
def P3 : K := x.U2 - x.W
def P3p : K := P3 x + p.om * x.L2
def K20b : K := (1 + p.s2) * P2p p x + p.u^2 * V4 p x
def K21b : K := p.s2 * P2 p x + p.u^2 * V4 p x
def K30b : K := (1 + p.s3) * P3p p x + p.v * V4 p x
def K31b : K := p.s3 * P3 x + p.v * V4 p x
def Y2 : K := p.R * (d02 p * K20b p x - p.a02 * p.v * (p.om * x.L2)) - d12 p * K21b p x
def Y3 : K := -(p.R * (d03 p * K30b p x + p.a03 * (p.om * x.L2)) + d13 p * K31b p x)

/-- the 9 equations: the two parts of `v a13 (S2) + u a12 (S3)`, the two parts of `(Z0)`, `a13 (S2) - a12 (S3)`, `(N2)`, `(N3)`, the outputs.
`q2 = ph_2, q3 = ph_3, h0 = ph_0/om` -/
def linF (q2 q3 h0 : K) : ℕ → K
  | 0 => 2 * (p.rho * (p.a12 * p.a13) * x.U1) + (1 + p.t) * (p.v * p.a13 * (2 * X2a p x + q2) + p.u * p.a12 * (2 * X3a p x + q3))
  | 1 => p.rho * (p.a12 * p.a13) * x.U2 + (1 + p.t) * (p.a13 * Y2 p x + p.u * p.a12 * Y3 p x)
  | 2 => 2 * ((2 + p.L) * x.L1 + p.ve2 * (p.a02 * (x.U1 + p.om * x.L1) - d02 p * K20a p x) + p.ue3 * (p.a03 * (x.U1 + p.om * x.L1) + d03 p * K30a p x)) + h0
  | 3 => (2 + p.L) * x.L2 + p.a13 * p.J * (p.a02 * P2p p x - d02 p * K20b p x) + p.ue3 * (p.a03 * P3p p x + d03 p * K30b p x)
  | 4 => p.a13 * (2 * X2 p (un p x) + p.S * q2) - p.a12 * (2 * X3 p (un p x) + p.S * q3) - 6 * (p.rho * p.a13 * p.J * p.a12 * x.Q)
  | 5 => 2 * (p.a12 * x.G) - (1 + p.t) * (2 * (p.u * (p.R * (3 * p.x02^5) * K20 p (un p x) - 3 * p.x12^5 * K21 p (un p x))) + 6 * (p.ue3 * x.Q) + q2)
  | 6 => 2 * (p.a13 * x.G) - (1 + p.t) * (2 * (p.v * (p.R * (3 * p.x03^5) * K30 p (un p x) + 3 * p.x13^5 * K31 p (un p x))) - 6 * (p.ve2 * x.Q) + q3)
  | 7 => p.u * (p.a13 * p.J * q2 - p.a12 * p.J * q3) * (V4 p x + p.S * x.W) + p.S * (p.ve2 * q2 + p.ue3 * q3) * x.U2 - p.S * (p.R * p.om * h0) * x.L2 - x.oA
  | 8 => (p.ve2 * q2 + p.ue3 * q3) * (x.U1 + x.G) - p.R * p.om * h0 * x.L1 - x.oB
  | _ => 0

/-- the 2 x 2 matrix of `(U1, L1)` in the equations 0 and 2 -/
def dA : K := 2 * (p.rho * (p.a12 * p.a13)) + 2 * ((1 + p.t) * (p.v * p.a13 * (p.R * d02 p * (1 + p.s2) - d12 p * p.s2) - p.u * p.a12 * (p.R * d03 p * (1 + p.s3) + d13 p * p.s3)))
def dB : K := 2 * ((1 + p.t) * (p.om * p.R * (p.v * p.a13 * (d02 p * (1 + p.s2) - p.a02) - p.u * p.a12 * (d03 p * (1 + p.s3) + p.a03))))
def dC : K := 2 * (p.ve2 * (p.a02 - d02 p * (1 + p.s2)) + p.ue3 * (p.a03 + d03 p * (1 + p.s3)))
def dD : K := 2 * (2 + p.L + p.om * (p.ve2 * (p.a02 - d02 p * (1 + p.s2)) + p.ue3 * (p.a03 + d03 p * (1 + p.s3))))
end

/-! ## The forcing in the letters of a tile, over the complex numbers -/

section
variable (q : TL ℂ) (l2 l3 : ℂ)
open Complex
noncomputable def F0 : ℂ := f0 I q.mu q.y0
noncomputable def F1 : ℂ := f1 I q.mu q.y1
noncomputable def F2 : ℂ := fk I q.mu q.s2c q.t2c q.y2
noncomputable def F3 : ℂ := fk I q.mu q.s3c q.t3c q.y3
noncomputable def PH2 : ℂ := ph2 q.R l3 (F0 q) (F1 q) (F2 q) (F3 q)
noncomputable def PH3 : ℂ := ph3 q.R l2 (F0 q) (F1 q) (F2 q) (F3 q)
/-- `ph_0 / om` with the hats -/
noncomputable def PH0 : ℂ := (q.mu + I) * (1 + q.y0 + q.y0^2) * q.y0h - (1 + I * q.mu) * (1 + q.y1 + q.y1^2) * q.y1h + (1 - I) * q.mh
  + q.ve2 * (F0 q - F2 q) + q.ue3 * (F0 q - F3 q)
end

end P32T

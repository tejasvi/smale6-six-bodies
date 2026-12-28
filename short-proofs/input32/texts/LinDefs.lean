import Mathlib

set_option autoImplicit false
set_option linter.unusedVariables false

/-! # LinDefs (INPUT 32): the linear layer of STRIP.md, section 8, and `H` of section 9, as definitions

`Pt`: the position letters. `Un`: the five unknowns of the linear layer. `Rhs`: a right side.
`Lin p r z`: the five equations, multiplied by `1 + t`. `HH`: the letter form of `H`. The letters `f`, `ph` of the first order. -/

namespace P32L

/-- the position letters -/
@[ext] structure Pt (K : Type*) where
  (S c v L R t u x12 x13 x02 x03 J : K)

/-- the unknowns of the linear layer -/
@[ext] structure Un (K : Type*) where
  (U La W G Q : K)

/-- a right side: `ps_2, ps_3, pn_2, pn_3, ps_0/om` -/
structure Rhs (K : Type*) where
  (r2 r3 n2 n3 z0 : K)

variable {K : Type*} [Field K]

namespace Pt
variable (p : Pt K)
def s2 : K := p.t - p.u
def s3 : K := p.t + p.v
def rho : K := p.u + p.v
def om : K := p.rho^2 * p.c^3
def a12 : K := p.x12^3 - p.L
def a13 : K := p.x13^3 - p.L
def a02 : K := p.L + p.x02^3
def a03 : K := p.L - p.x03^3
def ve2 : K := p.v * p.a13 * p.J
def ue3 : K := p.u * p.a12 * p.J
def l2 : K := p.om * p.ve2
def l3 : K := p.om * p.ue3
end Pt

variable (p : Pt K) (z : Un K)
def Vv : K := z.W + p.c^2 * z.Q
def oL : K := p.om * z.La
def Nu2 : K := p.S^2 * z.G + p.u * Vv p z
def Nu3 : K := p.S^2 * z.G - p.v * Vv p z
def K20 : K := (1 + p.s2) * (z.U + p.u * z.W + oL p z) + p.u * Nu2 p z
def K21 : K := p.s2 * (z.U + p.u * z.W) + p.u * Nu2 p z
def K30 : K := (1 + p.s3) * (z.U - p.v * z.W + oL p z) - p.v * Nu3 p z
def K31 : K := p.s3 * (z.U - p.v * z.W) - p.v * Nu3 p z
def X2 : K := p.R * (3 * p.x02^5 * (1 + p.s2) * K20 p z - p.a02 * oL p z) - 3 * p.x12^5 * p.s2 * K21 p z
def X3 : K := -(p.R * (3 * p.x03^5 * (1 + p.s3) * K30 p z + p.a03 * oL p z) + 3 * p.x13^5 * p.s3 * K31 p z)

/-- the five equations of the linear layer, multiplied by `1 + t` -/
structure Lin (p : Pt K) (r : Rhs K) (z : Un K) : Prop where
  S2 : p.a12 * z.U + (1 + p.t) * (X2 p z - 3 * p.ue3 * z.Q) = (1 + p.t) * (p.S * r.r2)
  S3 : p.a13 * z.U + (1 + p.t) * (X3 p z + 3 * p.ve2 * z.Q) = (1 + p.t) * (p.S * r.r3)
  N2 : p.a12 * z.G - (1 + p.t) * (p.u * (3 * p.R * p.x02^5 * K20 p z - 3 * p.x12^5 * K21 p z) + 3 * p.ue3 * z.Q) = (1 + p.t) * r.n2
  N3 : p.a13 * z.G - (1 + p.t) * (p.v * (3 * p.R * p.x03^5 * K30 p z + 3 * p.x13^5 * K31 p z) - 3 * p.ve2 * z.Q) = (1 + p.t) * r.n3
  Z0 : (2 + p.L) * z.La + p.ve2 * (p.a02 * (z.U + p.u * z.W + oL p z) - 3 * p.x02^5 * (1 + p.s2) * K20 p z)
        + p.ue3 * (p.a03 * (z.U - p.v * z.W + oL p z) + 3 * p.x03^5 * (1 + p.s3) * K30 p z) = p.S * r.z0

/-! ## First order: the forcing. `i` is an element of `K` (later `Complex.I`) -/

/-- `f_0, f_1, f_2, f_3` of STRIP.md section 8 -/
def f0 (i mu y0 : K) : K := (mu + i) * y0^3
def f1 (i mu y1 : K) : K := (1 + i * mu) * y1^3
def fk (i mu s t y : K) : K := (s + i * mu * t) * y^3

/-- `ph_k = sum_j m'_j (f_k - f_j)` with the masses `R, 1, l2, l3` -/
def ph2 (R l3 f0 f1 f2 f3 : K) : K := R * (f2 - f0) + (f2 - f1) + l3 * (f2 - f3)
def ph3 (R l2 f0 f1 f2 f3 : K) : K := R * (f3 - f0) + (f3 - f1) + l2 * (f3 - f2)
def ph0 (l2 l3 f0 f1 f2 f3 : K) : K := (f0 - f1) + l2 * (f0 - f2) + l3 * (f0 - f3)

/-- the right side of the first order: `pa = 0`, `pb_i = -ph_i` -/
def rhs1 (om q0 q2 q3 : K) : Rhs K := ⟨-q2 / 2, -q3 / 2, q2 / 2, q3 / 2, -q0 / (2 * om)⟩

/-- `S^2/(m1 om) * sum b_k dz_k` in the letters, STRIP.md section 9 -/
def HH (q0 q2 q3 : K) : K :=
  p.S * (p.ve2 * q2 + p.ue3 * q3) * z.U + p.S^2 * (p.ve2 * q2 + p.ue3 * q3) * z.G
    + (p.u * p.ve2 * q2 - p.v * p.ue3 * q3) * (Vv p z + p.S * z.W) - p.S * p.R * q0 * z.La

end P32L

import Mathlib

set_option autoImplicit false
set_option linter.unusedVariables false

/-! # StripDefs (INPUT 32, the strip): the letters of STRIP.md as structures

`Pos`: the six equations of the positions.  `Strip`: everything in units gap 0-1 = 1, `P01 = 1`, `m1 = 1`.
`Rel`: how the letters give back the variables of the full proof. -/

namespace P32S

/-- the equations of the positions for given slope `(S, c)`, `v`, `L`, `R` (the tile program has exactly these forms) -/
structure Pos (S c v L R t u x12 x13 x02 x03 : ℝ) : Prop where
  E1  : t*(x12^3 - L) = (1+t)*R*(L + x02^3)
  E2  : t*(x13^3 - L) = (1+t)*R*(L - x03^3)
  q12 : x12^2*((t-u)^2 - (u*S)^2) = 1
  q13 : x13^2*((t+v)^2 - (v*S)^2) = 1
  q02 : x02^2*((1+(t-u))^2 - (u*S)^2) = 1
  q03 : x03^2*((1+(t+v))^2 - (v*S)^2) = 1

/-- the strip: everything in units gap 0-1 = 1, `P01 = 1`, `m1 = 1` -/
structure Strip (T S c v L R l2 l3 t u x12 x13 x02 x03 J : ℝ) : Prop where
  pos : Pos S c v L R t u x12 x13 x02 x03
  hS  : (1+T^2)*S = 2*T
  hc  : (1+T^2)*c = 1 - T^2
  sc  : S^2 + c^2 = 1
  T1  : |T| < 1
  S0  : S ≠ 0
  c0  : 0 < c
  v0  : 0 < v
  v1  : v ≤ 886/10000
  u0  : 0 < u
  t0  : 617/1000 ≤ t
  t1  : t ≤ 7/10
  w1  : (u+v)*c ≤ 83/1000
  x12p : 0 < x12
  x13p : 0 < x13
  x02p : 0 < x02
  x03p : 0 < x03
  L0  : 998/1000 ≤ L
  L1  : L < 1
  R0  : 998/1000 ≤ R
  R1  : R ≤ 1003/1000
  a2p : 0 < t - u*(1+S)
  b2p : 0 < t - u*(1-S)
  hJ  : J*(1+t)*(1 + L*((u+v)^3*c^3)) = 1
  hl2 : l2 = (u+v)^2*c^3*(v*(x13^3-L)*J)
  hl3 : l3 = (u+v)^2*c^3*(u*(x12^3-L)*J)
  hL  : 1 - L = (u+v)^2*c^3*((u+v)*(L+x02^3)*(x13^3-L)*J*(1+t))
  l2p : 0 < l2
  l3p : 0 < l3
  l2le : l2 ≤ R/1000
  l3le : l3 ≤ R/1000

/-- the variables of the full proof in the letters of the strip -/
structure Rel (A B m : Fin 4 → ℝ) (P : Fin 4 → Fin 4 → ℝ) (lam S c v L R l2 l3 t u x12 x13 x02 x03 : ℝ) : Prop where
  A2 : A 2 = A 1 + (A 1 - A 0)*(t - u*(1+S))
  B2 : B 2 = B 1 + (B 1 - B 0)*(t - u*(1-S))
  A3 : A 3 = A 1 + (A 1 - A 0)*(t + v*(1+S))
  B3 : B 3 = B 1 + (B 1 - B 0)*(t + v*(1-S))
  P12 : P 1 2 = P 0 1*x12
  P13 : P 1 3 = P 0 1*x13
  P02 : P 0 2 = -(P 0 1*x02)
  P03 : P 0 3 = P 0 1*x03
  P23 : P 2 3*((u+v)*c) = -P 0 1
  hlam : lam = L*P 0 1^3
  m0 : m 0 = R*m 1
  m2 : m 2 = l2*m 1
  m3 : m 3 = l3*m 1

end P32S

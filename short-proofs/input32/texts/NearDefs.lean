import LinDefs

set_option autoImplicit false
set_option linter.unusedVariables false

/-! # NearDefs (INPUT 32, the four real classes): the second order and `T4` in regular letters on the curve `H = 0`

On the curve `S^2 Bh + v Ah = 0` the number `wo = v / S^2` is a bounded letter. `Nd`: positions, `y_k`, `M = R+1+l2+l3`, forcing `g_k = s_k y_k^3`
and the first order letters `Uh = U/S, Lh = La/S, W, G, Q, wo` (gauge: body 0 fixed in `a`).
`N2`: the second order letters `Ut = S U2, Lt = S La2, Wt = S^3 W2, Gt = S G2, Qt = S^3 Q2`, all times 4.
`Near d s`: the five equations of the second order. `q8 d s` = `8 L^2 M^2 Q_r S^6 / om` (STRIP.md section 10).
The formulas were also compared in numbers with the literal `coreT4`. -/

namespace P32N
open P32L

/-- first order data -/
structure Nd (K : Type*) extends Pt K where
  (y0 y1 y2 y3 M g0 g1 g2 g3 Uh Lh W G Q wo : K)

/-- second order letters (with a factor 4) -/
structure N2 (K : Type*) where
  (Ut Lt Wt Gt Qt : K)

variable {K : Type*} [Field K] (d : Nd K) (s : N2 K)

/-! ## First order displacements in the gauge `al_0 = 0`; body 2 is of size `1/S^2` -/

/-- `l2 = om S^2 e2w` -/
def e2w : K := d.wo * (d.a13 * d.J)
def Vn : K := d.W + d.c^2 * d.Q
/-- `S sig_2` -/
def Sg2 : K := d.S * d.Uh + d.u * d.W
/-- `S^2 nu_2` -/
def Nn2 : K := d.S^2 * d.G + d.u * Vn d
/-- `sig_3, nu_3` -/
def sg3 : K := d.Uh - d.wo * d.S * d.W
def nn3 : K := d.G - d.wo * Vn d
/-- the rotation is `om * tau` -/
def tau : K := -((d.Lh * (1 + d.l2 + d.l3) + e2w d * (d.S * Sg2 d + Nn2 d) + d.ue3 * (sg3 d + nn3 d)) * d.y0^2)
def th : K := d.om * tau d
def la : K := d.om * d.Lh
def sl2 : K := Sg2 d + d.S * la d
def sl3 : K := sg3 d + la d
/-- `S^2 al_2, al_3, S^2 be_2, be_3` relative to body 0 -/
def A2 : K := d.S * Sg2 d + Nn2 d + d.S^2 * (la d + th d * (1 + (d.t - d.u * (1 + d.S))))
def A3 : K := sg3 d + nn3 d + la d + th d * (1 + (d.t + d.v * (1 + d.S)))
def B2 : K := d.S * Sg2 d - Nn2 d + d.S^2 * (la d - th d * (1 + (d.t - d.u * (1 - d.S))))
def B3 : K := sg3 d - nn3 d + la d - th d * (1 + (d.t + d.v * (1 - d.S)))

/-! ## `kappa, nu` of the pairs. With body 2: `S kappa, S^4 nu` -/
def k21 : K := (d.s2 * Sg2 d + d.u * Nn2 d) * d.x12^2
def k20 : K := ((1 + d.s2) * sl2 d + d.u * Nn2 d) * d.x02^2
def n21 : K := (d.S^2 * Sg2 d^2 - Nn2 d^2 - 2 * (th d * d.S^2 * (d.u * d.S^2 * Sg2 d + d.s2 * Nn2 d))) * d.x12^2 - th d^2 * d.S^4
def n20 : K := (d.S^2 * sl2 d^2 - Nn2 d^2 - 2 * (th d * d.S^2 * (d.u * d.S^2 * sl2 d + (1 + d.s2) * Nn2 d))) * d.x02^2 - th d^2 * d.S^4
def n23 : K := 2 * (th d * d.S^2 * (d.W + d.Q)) - (d.W^2 + 2 * (d.W * d.Q) + d.c^2 * d.Q^2) - th d^2 * d.S^4
def k31 : K := (d.s3 * sg3 d - d.v * d.S * nn3 d) * d.x13^2
def k30 : K := ((1 + d.s3) * sl3 d - d.v * d.S * nn3 d) * d.x03^2
def n31 : K := (sg3 d^2 - nn3 d^2 - 2 * (th d * (d.s3 * nn3 d - d.v * d.S * sg3 d))) * d.x13^2 - th d^2
def n30 : K := (sl3 d^2 - nn3 d^2 - 2 * (th d * ((1 + d.s3) * nn3 d - d.v * d.S * sl3 d))) * d.x03^2 - th d^2

/-! ## The sources, 4 times: `P2s = 4 S^4 ps_2, P2n = 4 S^3 pn_2, P3s = 4 S^2 ps_3, P3n = 4 S pn_3, P0s = 4 S^2 ps_0/om` -/

/-- `2 (15/2 kappa^2 - 3/2 nu)` for a pair with body 2 and for the others -/
def b2 (n k : K) : K := 15 * (d.S^2 * k^2) - 3 * n
def b1 (n k : K) : K := 15 * k^2 - 3 * n
/-- `2/om` times the mean of the `g` term -/
def rb1 : K := -(3 * (d.M * (d.g1 * (d.Lh + tau d) * d.y1^2 + e2w d * d.g2 * A2 d * d.y2^2 + d.ue3 * d.g3 * A3 d * d.y3^2)))
def gt2 : K := -(3 * (d.M^2 * d.g2 * A2 d * d.y2^2)) - d.S^2 * (d.om * rb1 d)
def gt3 : K := -(3 * (d.M^2 * d.g3 * A3 d * d.y3^2)) - d.om * rb1 d
def u21 : K := Sg2 d - th d * d.u * d.S^2
def u20 : K := sl2 d - th d * d.u * d.S^2
def u23 : K := d.W - th d * d.S^2
def w21 : K := Nn2 d + d.S^2 * (th d * d.s2)
def w20 : K := Nn2 d + d.S^2 * (th d * (1 + d.s2))
def w23 : K := Vn d - d.S^2 * th d
def j21 : K := d.x12^3 * (b2 d (n21 d) (k21 d) * d.s2 - 6 * (d.S^2 * k21 d * u21 d))
def j20 : K := d.x02^3 * (b2 d (n20 d) (k20 d) * (1 + d.s2) - 6 * (d.S^2 * k20 d * u20 d))
def j23 : K := b2 d (n23 d) d.Q + 6 * (d.S^2 * d.Q * u23 d)
def h21 : K := d.x12^3 * (d.u * b2 d (n21 d) (k21 d) + 6 * (k21 d * w21 d))
def h20 : K := d.x02^3 * (d.u * b2 d (n20 d) (k20 d) + 6 * (k20 d * w20 d))
def h23 : K := b2 d (n23 d) d.Q + 6 * (d.Q * w23 d)
def qs2 : K := j21 d - d.R * j20 d + d.ue3 * j23 d
def qn2 : K := d.R * h20 d - h21 d + d.ue3 * h23 d
def P2s : K := -(2 * qs2 d + d.S^2 * gt2 d)
def P2n : K := d.S * gt2 d - 2 * qn2 d
def j31 : K := d.x13^3 * (b1 (n31 d) (k31 d) * d.s3 - 6 * (k31 d * (sg3 d + th d * d.v * d.S)))
def j30 : K := d.x03^3 * (b1 (n30 d) (k30 d) * (1 + d.s3) - 6 * (k30 d * (sl3 d + th d * d.v * d.S)))
def h31 : K := d.x13^3 * (b1 (n31 d) (k31 d) * (d.v * d.S) - 6 * (k31 d * (nn3 d + th d * d.s3)))
def h30 : K := d.x03^3 * (b1 (n30 d) (k30 d) * (d.v * d.S) - 6 * (k30 d * (nn3 d + th d * (1 + d.s3))))
def qs3 : K := d.S^2 * (j31 d + d.R * j30 d) - e2w d * j23 d
def qn3 : K := d.S * (h31 d + d.R * h30 d) - e2w d * h23 d
def P3s : K := -(2 * qs3 d + d.S^2 * gt3 d)
def P3n : K := d.S * gt3 d - 2 * qn3 d
def qs0 : K := e2w d * j20 d - d.S^2 * (d.ue3 * j30 d) - d.S^2 * (d.om * (6 * d.Lh^2 + 3 * tau d^2))
def P0s : K := d.S^2 * rb1 d - 2 * qs0 d

/-! ## The second order equations -/
def Vt : K := s.Wt + d.c^2 * s.Qt
def z2 : K := d.S^2 * s.Ut + d.u * s.Wt
def m2 : K := d.S^4 * s.Gt + d.u * Vt d s
def z3 : K := s.Ut - d.wo * s.Wt
def m3 : K := d.S^2 * s.Gt - d.wo * Vt d s
def oLt : K := d.om * s.Lt
def t20 : K := (1 + d.s2) * (z2 d s + d.S^2 * oLt d s) + d.u * m2 d s
def t21 : K := d.s2 * z2 d s + d.u * m2 d s
def t30 : K := (1 + d.s3) * (z3 d s + oLt d s) - d.v * m3 d s
def t31 : K := d.s3 * z3 d s - d.v * m3 d s

structure Near : Prop where
  S2 : d.a12 * (d.S^2 * s.Ut) + (1 + d.t) * (d.R * (3 * d.x02^5 * (1 + d.s2) * t20 d s - d.a02 * (d.S^2 * oLt d s)) - 3 * d.x12^5 * d.s2 * t21 d s - 3 * (d.ue3 * s.Qt)) = (1 + d.t) * P2s d
  S3 : d.a13 * s.Ut - (1 + d.t) * (d.R * (3 * d.x03^5 * (1 + d.s3) * t30 d s + d.a03 * oLt d s) + 3 * d.x13^5 * d.s3 * t31 d s - 3 * (e2w d * s.Qt)) = (1 + d.t) * P3s d
  N2 : d.a12 * (d.S^2 * s.Gt) - (1 + d.t) * (d.u * (d.R * (3 * d.x02^5) * t20 d s - 3 * d.x12^5 * t21 d s) + 3 * (d.ue3 * s.Qt)) = (1 + d.t) * P2n d
  N3 : d.a13 * s.Gt - (1 + d.t) * (d.wo * d.S^2 * (d.R * (3 * d.x03^5) * t30 d s + 3 * d.x13^5 * t31 d s) - 3 * (e2w d * s.Qt)) = (1 + d.t) * P3n d
  Z0 : (2 + d.L) * s.Lt + e2w d * (d.a02 * (z2 d s + d.S^2 * oLt d s) - 3 * d.x02^5 * (1 + d.s2) * t20 d s) + d.ue3 * (d.a03 * (z3 d s + oLt d s) + 3 * d.x03^5 * (1 + d.s3) * t30 d s) = P0s d

/-! ## The value -/
def f2 (n k : K) : K := 3 * n^2 - 30 * (d.S^2 * k^2 * n) + 35 * (d.S^4 * k^4)
def f1 (n k : K) : K := 3 * n^2 - 30 * (k^2 * n) + 35 * k^4
/-- `8 q4` -/
def q48 : K := 4 * (e2w d * (d.x12 * f2 d (n21 d) (k21 d) - d.R * d.x02 * f2 d (n20 d) (k20 d) - d.rho * d.c^2 * d.ue3 * f2 d (n23 d) d.Q))
  + 4 * (d.S^6 * (d.ue3 * (d.x13 * f1 (n31 d) (k31 d) + d.R * d.x03 * f1 (n30 d) (k30 d)) + d.R * (d.om^3 * f1 (d.Lh^2 - tau d^2) d.Lh)))
  - 10 * (d.M^3 * (d.S^2 * (e2w d * d.g2 * A2 d^3 * d.y2^4) + d.S^6 * (d.g1 * (d.om^2 * (d.Lh + tau d)^3) * d.y1^4 + d.ue3 * d.g3 * A3 d^3 * d.y3^4)))
/-- `8 L^2 M^2 Q_r S^6 / om` -/
def q8 : K := q48 d + e2w d * (P2s d * z2 d s - P2n d * m2 d s) + d.S^2 * (d.ue3 * (P3s d * z3 d s - P3n d * m3 d s)) - d.R * (d.om * (d.S^2 * (P0s d * s.Lt)))

/-! ## `c1` and `c2` of `T4 / n0 = c0 + n (2 L c0 + om e1) - (1/2) M^2 om rb1 n r^2 - (1/2) M^4 L^2 (om/S^6) q8 n^3`, `r^3 = 2 n` -/
def a2v : K := d.t - d.u * (1 + d.S)
def a3v : K := d.t + d.v * (1 + d.S)
def b2v : K := d.t - d.u * (1 - d.S)
def b3v : K := d.t + d.v * (1 - d.S)
def N1a : K := d.R - d.l2 * a2v d - d.l3 * a3v d
def N1b : K := d.R - d.l2 * b2v d - d.l3 * b3v d
def e1 : K := 2 * (d.M * (d.g1 * ((d.Lh + tau d) * N1b d - 2 * ((d.Lh - tau d) * N1a d))
    + e2w d * d.g2 * (A2 d * (N1b d + d.M * b2v d) - 2 * (B2 d * (N1a d + d.M * a2v d)))
    + d.ue3 * d.g3 * (A3 d * (N1b d + d.M * b3v d) - 2 * (B3 d * (N1a d + d.M * a3v d)))))
  + 8 * (d.R * d.y0 * (d.Lh - tau d + e2w d * B2 d + d.ue3 * B3 d))
/-- `c0 = -4 R y0 Gam / L^2` -/
def Gam : K := d.R * d.g0 + d.g1 + d.l2 * d.g2 + d.l3 * d.g3

end P32N

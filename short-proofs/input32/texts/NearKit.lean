import NearDefs
import RealDefs

set_option autoImplicit false
set_option linter.unusedVariables false

/-! # NearKit (INPUT 32, the four real classes): the pairs of bodies in the regular letters

`PairD`: a pair with midpoint `m`, half difference `n`, displacement `(th, si, nu)`, its sources and its quartic term in `kappa, nu`.
`Geo`: what the algebra needs of the positions.  `Fst d al be W1 V1`: `(al, be)` is the displacement with the first order letters of `d`.
`z21 .. z10`: sources and quartic terms of the six pairs = the functions of NearDefs. -/

namespace P32N
open P32L
variable {K : Type*} [Field K]

/-! ## A pair -/

/-- a pair: positions `a = m + n, b = m - n`, displacements `X, Y` with rotation `th`, `x = P i j`, `kappa`, `nu` -/
structure PairD (x a b X Y m n th si nu ka kn : K) : Prop where
  ha : a = m + n
  hb : b = m - n
  hX : X = th * a + si + nu
  hY : Y = -(th * b) + si - nu
  hx : x^2 * (m^2 - n^2) = 1
  hk : ka = x^2 * (m*si - n*nu)
  hn : kn = x^2 * (si^2 - nu^2 + 2*(th*(n*si - m*nu))) - th^2

/-- the sources of a pair, and its quartic term -/
def sz (x a b X Y : K) : K := x^3 * a * (3/8 * (X*b*x^2)^2 + 3/4 * (X*b*x^2) * (Y*a*x^2) + 15/8 * (Y*a*x^2)^2)
def sw (x a b X Y : K) : K := x^3 * b * (15/8 * (X*b*x^2)^2 + 3/4 * (X*b*x^2) * (Y*a*x^2) + 3/8 * (Y*a*x^2)^2)
def s4 (x a b X Y : K) : K :=
  x * (1/16 * (35 * (X*b*x^2)^4 + 20 * (X*b*x^2)^3 * (Y*a*x^2) + 18 * (X*b*x^2)^2 * (Y*a*x^2)^2 + 20 * (X*b*x^2) * (Y*a*x^2)^3 + 35 * (Y*a*x^2)^4))

section
variable {x a b X Y m n th si nu ka kn : K} (h : PairD x a b X Y m n th si nu ka kn)
include h

theorem PairD.one : x^2 * (a*b) = 1 := by
  rw [h.ha, h.hb]; linear_combination h.hx
theorem PairD.add : X*b*x^2 + Y*a*x^2 = 2*ka := by
  rw [h.hk, h.hX, h.hY, h.ha, h.hb]; ring
theorem PairD.mul : (X*b*x^2) * (Y*a*x^2) = kn := by
  obtain ⟨rfl, rfl, rfl, rfl, hx, rfl, rfl⟩ := h
  linear_combination (x^2*(th*(m+n)+si+nu)*(-(th*(m-n))+si-nu) - th^2) * hx
theorem PairD.za : X*b*x^2*a = X := by linear_combination X * h.one
theorem PairD.wb : Y*a*x^2*b = Y := by linear_combination Y * h.one

variable [CharZero K]

theorem PairD.sz_eq : sz x a b X Y = x^3 * ((15/2*ka^2 - 3/2*kn)*a - 3*(ka*X)) := by
  have h1 := h.add; have h2 := h.mul; have h3 := h.za
  unfold sz
  generalize X*b*x^2 = c at h1 h2 h3 ⊢
  generalize Y*a*x^2 = e at h1 h2 ⊢
  linear_combination x^3 * (a*(15/8*(c+e+2*ka) - 3/2*c)) * h1 - x^3 * (3/2*a) * h2 - x^3 * (3*ka) * h3
theorem PairD.sw_eq : sw x a b X Y = x^3 * ((15/2*ka^2 - 3/2*kn)*b - 3*(ka*Y)) := by
  have h1 := h.add; have h2 := h.mul; have h3 := h.wb
  unfold sw
  generalize Y*a*x^2 = e at h1 h2 h3 ⊢
  generalize X*b*x^2 = c at h1 h2 ⊢
  linear_combination x^3 * (b*(15/8*(c+e+2*ka) - 3/2*e)) * h1 - x^3 * (3/2*b) * h2 - x^3 * (3*ka) * h3
theorem PairD.szw_add : sz x a b X Y + sw x a b X Y = x^3 * ((15*ka^2 - 3*kn)*m - 6*(ka*(th*n + si))) := by
  rw [h.sz_eq, h.sw_eq, h.hX, h.hY, h.ha, h.hb]; ring
theorem PairD.szw_sub : sz x a b X Y - sw x a b X Y = x^3 * ((15*ka^2 - 3*kn)*n - 6*(ka*(th*m + nu))) := by
  rw [h.sz_eq, h.sw_eq, h.hX, h.hY, h.ha, h.hb]; ring
theorem PairD.s4_eq : s4 x a b X Y = x * (3*kn^2 - 30*(ka^2*kn) + 35*ka^4) := by
  have h1 := h.add; have h2 := h.mul
  unfold s4
  generalize X*b*x^2 = c at h1 h2 ⊢
  generalize Y*a*x^2 = e at h1 h2 ⊢
  have e1 : 1/16*(35*c^4 + 20*c^3*e + 18*c^2*e^2 + 20*c*e^3 + 35*e^4) = 35/16*(c+e)^4 - 15/2*(c+e)^2*(c*e) + 3*(c*e)^2 := by ring
  rw [e1, h1, h2]; ring
end

/-! ## Positions and first order -/

/-- what the algebra needs of the positions -/
structure Geo (p : Pt K) : Prop where
  good : Good p
  sc : p.S^2 + p.c^2 = 1
  q12 : p.x12^2 * (p.s2^2 - (p.u*p.S)^2) = 1
  q13 : p.x13^2 * (p.s3^2 - (p.v*p.S)^2) = 1
  q02 : p.x02^2 * ((1+p.s2)^2 - (p.u*p.S)^2) = 1
  q03 : p.x03^2 * ((1+p.s3)^2 - (p.v*p.S)^2) = 1
  hL : 1 - p.L = p.om * (p.rho*p.a02*p.a13*p.J*(1+p.t))

/-- the letters of `d` are the first order letters of `(al, be)`, in the gauge `al 0 = 0`, `sum m' al = 0` -/
structure IsFst (d : Nd K) (al be : Fin 4 → K) : Prop where
  Uh : d.Uh = U1L d.toPt al be
  Lh : d.om * d.Lh = laL al be
  W : d.W = d.S * W1L d.toPt al be
  G : d.G = G1L d.toPt al be
  Q : d.c^2 * d.Q = d.S^2 * V1L d.toPt al be - d.S * W1L d.toPt al be
  wo : d.wo * d.S^2 = d.v
  a0 : al 0 = 0
  am : sm d.toPt al = 0
  y0 : d.y0^2 * (1 + d.l2*(1+d.a2) + d.l3*(1+d.a3)) = 1

/-- `(al, be)` written with the first order letters of `d` -/
structure Fst (d : Nd K) (al be : Fin 4 → K) (W1 V1 : K) : Prop where
  wo : d.wo * d.S^2 = d.v
  hW : d.W = d.S * W1
  hV : Vn d = d.S^2 * V1
  a0 : al 0 = 0
  a1 : al 1 - al 0 = la d + th d
  b1 : be 1 - be 0 = la d - th d
  a2 : al 2 - al 1 = th d * d.a2 + (d.Uh + d.u*W1) + (d.G + d.u*V1)
  b2 : be 2 - be 1 = -(th d * d.b2) + (d.Uh + d.u*W1) - (d.G + d.u*V1)
  a3 : al 3 - al 1 = th d * d.a3 + sg3 d + nn3 d
  b3 : be 3 - be 1 = -(th d * d.b3) + sg3 d - nn3 d

variable {d : Nd K} {al be : Fin 4 → K} {W1 V1 : K}

theorem om_e2w (hw : d.wo * d.S^2 = d.v) : d.om * (d.S^2 * e2w d) = d.l2 := by
  unfold e2w Pt.l2 Pt.ve2; rw [← hw]; ring
theorem ve2_e2w (hw : d.wo * d.S^2 = d.v) : d.ve2 = d.S^2 * e2w d := by
  unfold e2w Pt.ve2; rw [← hw]; ring

theorem fst_of [CharZero K] (g : Geo d.toPt) (h : IsFst d al be) : Fst d al be (W1L d.toPt al be) (V1L d.toPt al be) := by
  have ho : d.om ≠ 0 := om_ne g.good
  have k := kin_letters g.good al be
  have hV : Vn d = d.S^2 * V1L d.toPt al be := by unfold Vn; linear_combination h.W + h.Q
  have hs2 : Sg2 d = d.S * (d.Uh + d.u * W1L d.toPt al be) := by unfold Sg2; rw [h.W]; ring
  have hn2 : Nn2 d = d.S^2 * (d.G + d.u * V1L d.toPt al be) := by unfold Nn2; rw [hV]; ring
  have hs3 : sg3 d = d.Uh - d.v * W1L d.toPt al be := by unfold sg3; rw [h.W, ← h.wo]; ring
  have hn3 : nn3 d = d.G - d.v * V1L d.toPt al be := by unfold nn3; rw [hV, ← h.wo]; ring
  have hla : la d = laL al be := h.Lh
  have d0 := k.d0; have e0 := k.e0; have d2 := k.d2; have e2 := k.e2; have d3 := k.d3; have e3 := k.e3
  rw [← h.Uh] at d2 e2 d3 e3
  rw [show (letters d.toPt al be).G = d.G from h.G.symm] at d2 e2 d3 e3
  have hth : th d = thL al be := by
    have e : th d = -((la d * (1 + d.l2 + d.l3) + d.l2 * ((d.Uh + d.u * W1L d.toPt al be) + (d.G + d.u * V1L d.toPt al be)) + d.l3 * (sg3 d + nn3 d)) * d.y0^2) := by
      unfold th tau la; rw [hs2, hn2, ← om_e2w h.wo, show d.l3 = d.om * d.ue3 from rfl]; ring
    have ham : d.R * al 0 + al 1 + d.l2 * al 2 + d.l3 * al 3 = 0 := h.am
    rw [e, hla, hs3, hn3]
    linear_combination thL al be * h.y0 + d.y0^2 * (-ham + (d.R + 1 + d.l2 + d.l3) * h.a0 - (1 + d.l2 + d.l3) * d0 + d.l2 * d2 + d.l3 * d3)
  refine ⟨h.wo, h.W, hV, h.a0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hth, hla]; linear_combination -d0
  · rw [hth, hla]; linear_combination -e0
  · rw [hth]; exact d2
  · rw [hth]; exact e2
  · rw [hth, hs3, hn3]; linear_combination d3
  · rw [hth, hs3, hn3]; linear_combination e3

theorem Fst.s2 (h : Fst d al be W1 V1) : d.S * (d.Uh + d.u*W1) = Sg2 d := by unfold Sg2; rw [h.hW]; ring
theorem Fst.n2 (h : Fst d al be W1 V1) : d.S^2 * (d.G + d.u*V1) = Nn2 d := by unfold Nn2; rw [h.hV]; ring
theorem Fst.s3 (h : Fst d al be W1 V1) : sg3 d = d.Uh - d.v*W1 := by unfold sg3; rw [h.hW, ← h.wo]; ring
theorem Fst.n3 (h : Fst d al be W1 V1) : nn3 d = d.G - d.v*V1 := by unfold nn3; rw [h.hV, ← h.wo]; ring

/-- the displacements relative to body 0 -/
theorem Fst.A2 (h : Fst d al be W1 V1) : P32N.A2 d = d.S^2 * al 2 := by
  have e : al 2 = th d * d.a2 + (d.Uh + d.u*W1) + (d.G + d.u*V1) + (la d + th d) := by linear_combination h.a2 + h.a1 + h.a0
  rw [e]; unfold P32N.A2; rw [← h.s2, ← h.n2]; unfold Pt.a2; ring
theorem Fst.A3 (h : Fst d al be W1 V1) : P32N.A3 d = al 3 := by
  have e : al 3 = th d * d.a3 + sg3 d + nn3 d + (la d + th d) := by linear_combination h.a3 + h.a1 + h.a0
  rw [e]; unfold P32N.A3 Pt.a3; ring
theorem Fst.B2 (h : Fst d al be W1 V1) : P32N.B2 d = d.S^2 * (be 2 - be 0) := by
  have e : be 2 - be 0 = -(th d * d.b2) + (d.Uh + d.u*W1) - (d.G + d.u*V1) + (la d - th d) := by linear_combination h.b2 + h.b1
  rw [e]; unfold P32N.B2; rw [← h.s2, ← h.n2]; unfold Pt.b2; ring
theorem Fst.B3 (h : Fst d al be W1 V1) : P32N.B3 d = be 3 - be 0 := by
  have e : be 3 - be 0 = -(th d * d.b3) + sg3 d - nn3 d + (la d - th d) := by linear_combination h.b3 + h.b1
  rw [e]; unfold P32N.B3 Pt.b3; ring

/-! ## The six pairs -/

theorem Fst.p21 (g : Geo d.toPt) (h : Fst d al be W1 V1) :
    ∃ ka kn, PairD d.x12 (d.a2 - 0) (d.b2 - 0) (al 2 - al 1) (be 2 - be 1) d.s2 (-(d.u*d.S)) (th d) (d.Uh + d.u*W1) (d.G + d.u*V1) ka kn
      ∧ d.S * ka = k21 d ∧ d.S^4 * kn = n21 d := by
  refine ⟨_, _, ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl⟩, ?_, ?_⟩
  · unfold Pt.a2 Pt.s2; ring
  · unfold Pt.b2 Pt.s2; ring
  · rw [h.a2]; ring
  · rw [h.b2]; ring
  · linear_combination g.q12
  · unfold k21; rw [← h.s2, ← h.n2]; ring
  · unfold n21; rw [← h.s2, ← h.n2]; ring

theorem Fst.p20 (g : Geo d.toPt) (h : Fst d al be W1 V1) :
    ∃ ka kn, PairD (-d.x02) (d.a2 - -1) (d.b2 - -1) (al 2 - al 0) (be 2 - be 0) (1 + d.s2) (-(d.u*d.S)) (th d) (d.Uh + d.u*W1 + la d) (d.G + d.u*V1) ka kn
      ∧ d.S * ka = k20 d ∧ d.S^4 * kn = n20 d := by
  refine ⟨_, _, ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl⟩, ?_, ?_⟩
  · unfold Pt.a2 Pt.s2; ring
  · unfold Pt.b2 Pt.s2; ring
  · linear_combination h.a2 + h.a1
  · linear_combination h.b2 + h.b1
  · linear_combination g.q02
  · unfold k20 sl2; rw [← h.s2, ← h.n2]; ring
  · unfold n20 sl2; rw [← h.s2, ← h.n2]; ring

theorem Fst.p31 (g : Geo d.toPt) (h : Fst d al be W1 V1) :
    PairD d.x13 (d.a3 - 0) (d.b3 - 0) (al 3 - al 1) (be 3 - be 1) d.s3 (d.v*d.S) (th d) (sg3 d) (nn3 d) (k31 d) (n31 d) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Pt.a3 Pt.s3; ring
  · unfold Pt.b3 Pt.s3; ring
  · rw [h.a3]; ring
  · rw [h.b3]; ring
  · linear_combination g.q13
  · unfold k31; ring
  · unfold n31; ring

theorem Fst.p30 (g : Geo d.toPt) (h : Fst d al be W1 V1) :
    PairD d.x03 (d.a3 - -1) (d.b3 - -1) (al 3 - al 0) (be 3 - be 0) (1 + d.s3) (d.v*d.S) (th d) (sl3 d) (nn3 d) (k30 d) (n30 d) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Pt.a3 Pt.s3; ring
  · unfold Pt.b3 Pt.s3; ring
  · unfold sl3; linear_combination h.a3 + h.a1
  · unfold sl3; linear_combination h.b3 + h.b1
  · linear_combination g.q03
  · unfold k30; ring
  · unfold n30; ring

theorem Fst.p10 (h : Fst d al be W1 V1) :
    PairD 1 (0 - -1) (0 - -1) (al 1 - al 0) (be 1 - be 0) 1 0 (th d) (la d) 0 (la d) (la d^2 - th d^2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ring
  · ring
  · rw [h.a1]; ring
  · rw [h.b1]; ring
  · ring
  · ring
  · ring

/-- `y23^2 rho^2 c^2 = 1` and its forms with `om = rho^2 c^3` -/
theorem Geo.y2 {p : Pt K} (g : Geo p) : p.y23^2 * (p.rho^2 * p.c^2) = 1 := by
  have hr := g.good.r0; have hc := g.good.c0; unfold Pt.y23; field_simp
theorem Geo.yo {p : Pt K} (g : Geo p) : p.y23 * p.om = p.rho * p.c^2 := by
  have hr := g.good.r0; have hc := g.good.c0; unfold Pt.y23 Pt.om; field_simp
theorem Geo.yo3 {p : Pt K} (g : Geo p) : p.y23^3 * (p.om * p.rho) = 1 := by
  have hr := g.good.r0; have hc := g.good.c0; unfold Pt.y23 Pt.om; field_simp

theorem Fst.p23 (g : Geo d.toPt) (h : Fst d al be W1 V1) :
    ∃ ka kn, PairD (-d.y23) (d.a2 - d.a3) (d.b2 - d.b3) (al 2 - al 3) (be 2 - be 3) (-d.rho) (-(d.rho*d.S)) (th d) (d.rho*W1) (d.rho*V1) ka kn
      ∧ d.S * ka = d.Q ∧ d.S^4 * kn = n23 d := by
  have hy : d.y23^2 * (d.rho^2 * d.c^2) = 1 := g.y2
  have hc := g.good.c0
  have hV : d.W + d.c^2 * d.Q = d.S^2 * V1 := h.hV
  have hW := h.hW
  have sc := g.sc
  refine ⟨_, _, ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl⟩, ?_, ?_⟩
  · unfold Pt.a2 Pt.a3 Pt.rho; ring
  · unfold Pt.b2 Pt.b3 Pt.rho; ring
  · have a2 := h.a2; have a3 := h.a3; rw [h.s3, h.n3] at a3; unfold Pt.rho; linear_combination a2 - a3
  · have b2 := h.b2; have b3 := h.b3; rw [h.s3, h.n3] at b3; unfold Pt.rho; linear_combination b2 - b3
  · linear_combination hy - d.y23^2 * d.rho^2 * sc
  · linear_combination d.Q * hy - d.y23^2 * d.rho^2 * hV + d.y23^2 * d.rho^2 * hW
  · have e : d.S^4 * ((d.rho*W1)^2 - (d.rho*V1)^2 + 2*(th d*(-(d.rho*d.S)*(d.rho*W1) - -d.rho*(d.rho*V1))))
        = d.rho^2 * d.c^2 * (2 * (th d * d.S^2 * (d.W + d.Q)) - (d.W^2 + 2 * (d.W * d.Q) + d.c^2 * d.Q^2)) := by
      have e1 : d.S^4 * ((d.rho*W1)^2 - (d.rho*V1)^2 + 2*(th d*(-(d.rho*d.S)*(d.rho*W1) - -d.rho*(d.rho*V1))))
          = d.rho^2 * (d.S^2 * (d.S*W1)^2 - (d.S^2*V1)^2 + 2*(th d * d.S^2 * (d.S^2*V1 - d.S^2*(d.S*W1)))) := by ring
      rw [e1, ← hV, ← hW]
      linear_combination d.rho^2 * (d.W^2 - 2*(th d * d.S^2 * d.W)) * sc
    unfold n23
    linear_combination d.y23^2 * e + (2 * (th d * d.S^2 * (d.W + d.Q)) - (d.W^2 + 2 * (d.W * d.Q) + d.c^2 * d.Q^2)) * hy

/-! ## Sources and quartic terms of the pairs -/

/-- the quartic term of the pair `i, j` -/
def pq (p : Pt K) (al be : Fin 4 → K) (i j : Fin 4) : K := s4 (p.xx i j) (p.aa i - p.aa j) (p.bb i - p.bb j) (al i - al j) (be i - be j)

theorem Fst.z21 [CharZero K] (g : Geo d.toPt) (h : Fst d al be W1 V1) :
    d.S^4 * (qz d.toPt al be 2 1 + qw d.toPt al be 2 1) = j21 d ∧ d.S^3 * (qz d.toPt al be 2 1 - qw d.toPt al be 2 1) = -h21 d
      ∧ d.S^8 * pq d.toPt al be 2 1 = d.x12 * f2 d (n21 d) (k21 d) := by
  obtain ⟨ka, kn, P, hk, hn⟩ := h.p21 g
  have e1 : qz d.toPt al be 2 1 = sz d.x12 (d.a2 - 0) (d.b2 - 0) (al 2 - al 1) (be 2 - be 1) := rfl
  have e2 : qw d.toPt al be 2 1 = sw d.x12 (d.a2 - 0) (d.b2 - 0) (al 2 - al 1) (be 2 - be 1) := rfl
  have e3 : pq d.toPt al be 2 1 = s4 d.x12 (d.a2 - 0) (d.b2 - 0) (al 2 - al 1) (be 2 - be 1) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, e2, P.szw_add]; unfold j21 P32N.b2 u21; rw [← hk, ← hn, ← h.s2]; ring
  · rw [e1, e2, P.szw_sub]; unfold h21 P32N.b2 w21; rw [← hk, ← hn, ← h.n2]; ring
  · rw [e3, P.s4_eq]; unfold f2; rw [← hk, ← hn]; ring

theorem Fst.z20 [CharZero K] (g : Geo d.toPt) (h : Fst d al be W1 V1) :
    d.S^4 * (qz d.toPt al be 2 0 + qw d.toPt al be 2 0) = -j20 d ∧ d.S^3 * (qz d.toPt al be 2 0 - qw d.toPt al be 2 0) = h20 d
      ∧ d.S^8 * pq d.toPt al be 2 0 = -(d.x02 * f2 d (n20 d) (k20 d)) := by
  obtain ⟨ka, kn, P, hk, hn⟩ := h.p20 g
  have e1 : qz d.toPt al be 2 0 = sz (-d.x02) (d.a2 - -1) (d.b2 - -1) (al 2 - al 0) (be 2 - be 0) := rfl
  have e2 : qw d.toPt al be 2 0 = sw (-d.x02) (d.a2 - -1) (d.b2 - -1) (al 2 - al 0) (be 2 - be 0) := rfl
  have e3 : pq d.toPt al be 2 0 = s4 (-d.x02) (d.a2 - -1) (d.b2 - -1) (al 2 - al 0) (be 2 - be 0) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, e2, P.szw_add]; unfold j20 P32N.b2 u20 sl2; rw [← hk, ← hn, ← h.s2]; ring
  · rw [e1, e2, P.szw_sub]; unfold h20 P32N.b2 w20; rw [← hk, ← hn, ← h.n2]; ring
  · rw [e3, P.s4_eq]; unfold f2; rw [← hk, ← hn]; ring

theorem Fst.z31 [CharZero K] (g : Geo d.toPt) (h : Fst d al be W1 V1) :
    qz d.toPt al be 3 1 + qw d.toPt al be 3 1 = j31 d ∧ qz d.toPt al be 3 1 - qw d.toPt al be 3 1 = h31 d
      ∧ pq d.toPt al be 3 1 = d.x13 * f1 (n31 d) (k31 d) := by
  have P := h.p31 g
  have e1 : qz d.toPt al be 3 1 = sz d.x13 (d.a3 - 0) (d.b3 - 0) (al 3 - al 1) (be 3 - be 1) := rfl
  have e2 : qw d.toPt al be 3 1 = sw d.x13 (d.a3 - 0) (d.b3 - 0) (al 3 - al 1) (be 3 - be 1) := rfl
  have e3 : pq d.toPt al be 3 1 = s4 d.x13 (d.a3 - 0) (d.b3 - 0) (al 3 - al 1) (be 3 - be 1) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, e2, P.szw_add]; unfold j31 P32N.b1; ring
  · rw [e1, e2, P.szw_sub]; unfold h31 P32N.b1; ring
  · rw [e3, P.s4_eq]; rfl

theorem Fst.z30 [CharZero K] (g : Geo d.toPt) (h : Fst d al be W1 V1) :
    qz d.toPt al be 3 0 + qw d.toPt al be 3 0 = j30 d ∧ qz d.toPt al be 3 0 - qw d.toPt al be 3 0 = h30 d
      ∧ pq d.toPt al be 3 0 = d.x03 * f1 (n30 d) (k30 d) := by
  have P := h.p30 g
  have e1 : qz d.toPt al be 3 0 = sz d.x03 (d.a3 - -1) (d.b3 - -1) (al 3 - al 0) (be 3 - be 0) := rfl
  have e2 : qw d.toPt al be 3 0 = sw d.x03 (d.a3 - -1) (d.b3 - -1) (al 3 - al 0) (be 3 - be 0) := rfl
  have e3 : pq d.toPt al be 3 0 = s4 d.x03 (d.a3 - -1) (d.b3 - -1) (al 3 - al 0) (be 3 - be 0) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, e2, P.szw_add]; unfold j30 P32N.b1; ring
  · rw [e1, e2, P.szw_sub]; unfold h30 P32N.b1; ring
  · rw [e3, P.s4_eq]; rfl

theorem Fst.z10 [CharZero K] (h : Fst d al be W1 V1) :
    qz d.toPt al be 1 0 + qw d.toPt al be 1 0 = d.om^2 * (6 * d.Lh^2 + 3 * tau d^2)
      ∧ pq d.toPt al be 1 0 = d.om^4 * f1 (d.Lh^2 - tau d^2) d.Lh := by
  have P := h.p10
  have e1 : qz d.toPt al be 1 0 = sz 1 (0 - -1) (0 - -1) (al 1 - al 0) (be 1 - be 0) := rfl
  have e2 : qw d.toPt al be 1 0 = sw 1 (0 - -1) (0 - -1) (al 1 - al 0) (be 1 - be 0) := rfl
  have e3 : pq d.toPt al be 1 0 = s4 1 (0 - -1) (0 - -1) (al 1 - al 0) (be 1 - be 0) := rfl
  refine ⟨?_, ?_⟩
  · rw [e1, e2, P.szw_add]; unfold la th; ring
  · rw [e3, P.s4_eq]; unfold f1 la th; ring

theorem Fst.z23 [CharZero K] (g : Geo d.toPt) (h : Fst d al be W1 V1) :
    d.S^4 * (d.om * (qz d.toPt al be 2 3 + qw d.toPt al be 2 3)) = j23 d ∧ d.S^3 * (d.om * (qz d.toPt al be 2 3 - qw d.toPt al be 2 3)) = h23 d
      ∧ d.S^8 * (d.om * pq d.toPt al be 2 3) = -(d.rho * d.c^2 * f2 d (n23 d) d.Q) := by
  obtain ⟨ka, kn, P, hk, hn⟩ := h.p23 g
  have y1 : d.y23 * d.om = d.rho * d.c^2 := g.yo
  have y3 : d.y23^3 * (d.om * d.rho) = 1 := g.yo3
  have hV := h.hV
  have e1 : qz d.toPt al be 2 3 = sz (-d.y23) (d.a2 - d.a3) (d.b2 - d.b3) (al 2 - al 3) (be 2 - be 3) := rfl
  have e2 : qw d.toPt al be 2 3 = sw (-d.y23) (d.a2 - d.a3) (d.b2 - d.b3) (al 2 - al 3) (be 2 - be 3) := rfl
  have e3 : pq d.toPt al be 2 3 = s4 (-d.y23) (d.a2 - d.a3) (d.b2 - d.b3) (al 2 - al 3) (be 2 - be 3) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, e2, P.szw_add]; unfold j23 P32N.b2 u23; rw [← hk, ← hn, h.hW]
    linear_combination (d.S^4 * ((15*ka^2 - 3*kn) + 6*(ka*(W1 - th d*d.S)))) * y3
  · rw [e1, e2, P.szw_sub]; unfold h23 P32N.b2 w23; rw [← hk, ← hn, hV]
    linear_combination (d.S^3 * ((15*ka^2 - 3*kn)*d.S + 6*(ka*(V1 - th d)))) * y3
  · rw [e3, P.s4_eq]; unfold f2; rw [← hk, ← hn]
    linear_combination (-(d.S^8 * (3*kn^2 - 30*(ka^2*kn) + 35*ka^4))) * y1

end P32N

#print axioms P32N.fst_of
#print axioms P32N.Fst.z21
#print axioms P32N.Fst.z20
#print axioms P32N.Fst.z31
#print axioms P32N.Fst.z30
#print axioms P32N.Fst.z10
#print axioms P32N.Fst.z23

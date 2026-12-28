import NearLin

set_option autoImplicit false
set_option linter.unusedVariables false

/-! # NearQ (INPUT 32, the four real classes): theorem N3, `T4` in the regular letters

`k4_split`: a pair of `T4` = quartic term and twice the pairing of the sources with the second order displacement.
`q4_sum`: the pairing is a sum over the bodies of the right sides of the second order rows.  `rot_zero`: the operator of the rows kills the
rotation, `sr_letters`: the sum in the letters `sig, nu, la` of the second order.  `q8_eq`: `4 S^6 (k^9 bracket of T4L) = om * q8`.
`e1_eq2`, `rb1_eq`: the `k^3` and the `k^5` bracket.  `T4L_eq`, `T4_regular`: the whole formula. -/

namespace P32N
open P32L
variable {K : Type*} [Field K]

/-! ## The pairs of `T4` -/
section
variable (p : Pt K) (al be al2 be2 : Fin 4 → K)

/-- the part of a pair that is linear in the second order -/
def lq (i j : Fin 4) : K := qz p al be i j * (be2 i - be2 j) + qw p al be i j * (al2 i - al2 j)

theorem k4_split [CharZero K] (i j : Fin 4) : k4 p al be al2 be2 i j = 2 * lq p al be al2 be2 i j - pq p al be i j := by
  unfold k4 lq qz qw pq s4 uu ww
  generalize p.aa i - p.aa j = a
  generalize p.bb i - p.bb j = b
  generalize al i - al j = X
  generalize be i - be j = Y
  generalize al2 i - al2 j = X2
  generalize be2 i - be2 j = Y2
  generalize p.xx i j = x
  ring

theorem lq_symm (i j : Fin 4) : lq p al be al2 be2 i j = lq p al be al2 be2 j i := by
  unfold lq; rw [qz_anti p al be i j, qw_anti p al be i j]; ring
theorem s4_neg (x a b X Y : K) : s4 x (-a) (-b) (-X) (-Y) = s4 x a b X Y := by
  unfold s4
  rw [show -X * -b * x^2 = X*b*x^2 by ring, show -Y * -a * x^2 = Y*a*x^2 by ring]
theorem pq_symm (i j : Fin 4) : pq p al be i j = pq p al be j i := by
  unfold pq
  rw [xx_symm p i j, ← neg_sub (p.aa j) (p.aa i), ← neg_sub (p.bb j) (p.bb i), ← neg_sub (al j) (al i), ← neg_sub (be j) (be i), s4_neg]

/-- the quartic terms of the six pairs -/
def pqs : K := p.R * pq p al be 1 0 + p.R * p.l2 * pq p al be 2 0 + p.R * p.l3 * pq p al be 3 0 + p.l2 * pq p al be 2 1 + p.l3 * pq p al be 3 1
  + p.l2 * p.l3 * pq p al be 2 3
def lqs : K := p.R * lq p al be al2 be2 1 0 + p.R * p.l2 * lq p al be al2 be2 2 0 + p.R * p.l3 * lq p al be al2 be2 3 0 + p.l2 * lq p al be al2 be2 2 1
  + p.l3 * lq p al be al2 be2 3 1 + p.l2 * p.l3 * lq p al be al2 be2 2 3

theorem smp_k4 [CharZero K] : smp p (k4 p al be al2 be2) = 2 * lqs p al be al2 be2 - pqs p al be := by
  unfold smp lqs pqs
  rw [k4_split, k4_split, k4_split, k4_split, k4_split, k4_split, lq_symm p al be al2 be2 0 1, lq_symm p al be al2 be2 0 2, lq_symm p al be al2 be2 0 3,
    lq_symm p al be al2 be2 1 2, lq_symm p al be al2 be2 1 3, pq_symm p al be 0 1, pq_symm p al be 0 2, pq_symm p al be 0 3, pq_symm p al be 1 2,
    pq_symm p al be 1 3]
  ring

/-- the sum over the bodies of the right sides of the second order rows with the second order displacement -/
def srs (y0 y1 y2 y3 s2 s3 : K) : K :=
  p.R * (be2 0 * r2A p al be 0 + al2 0 * r2B p y0 y1 y2 y3 s2 s3 al be 0) + (be2 1 * r2A p al be 1 + al2 1 * r2B p y0 y1 y2 y3 s2 s3 al be 1)
    + p.l2 * (be2 2 * r2A p al be 2 + al2 2 * r2B p y0 y1 y2 y3 s2 s3 al be 2) + p.l3 * (be2 3 * r2A p al be 3 + al2 3 * r2B p y0 y1 y2 y3 s2 s3 al be 3)

theorem lqs_eq [CharZero K] (y0 y1 y2 y3 s2 s3 : K) (h : sm p al2 = 0) :
    2 * lqs p al be al2 be2 = 3 * p.Mp^2 * sm p (fun i => e5 y0 y1 y2 y3 s2 s3 i * al i * al2 i) - 2 * srs p al be al2 be2 y0 y1 y2 y3 s2 s3 := by
  have e1 : sm p (fun i => e5 y0 y1 y2 y3 s2 s3 i * al i * al2 i)
      = p.R * (-y0^5 * al 0 * al2 0) + y1^5 * al 1 * al2 1 + p.l2 * (s2*y2^5 * al 2 * al2 2) + p.l3 * (s3*y3^5 * al 3 * al2 3) := rfl
  have e2 : p.R * al2 0 + al2 1 + p.l2 * al2 2 + p.l3 * al2 3 = 0 := h
  unfold lqs srs lq
  rw [e1, r2A0, r2A1, r2A2, r2A3, r2B0, r2B1, r2B2, r2B3]
  generalize gm p al y0 y1 y2 y3 s2 s3 = G
  linear_combination (-(3 * p.Mp * G)) * e2

/-- the `k^9` bracket of `T4L` -/
def Q4 (y0 y1 y2 y3 s2 s3 : K) : K :=
  3 * p.Mp^2 * sm p (fun i => e5 y0 y1 y2 y3 s2 s3 i * al i * al2 i) - 5/2 * p.Mp^3 * sm p (fun i => w7 y0 y1 y2 y3 s2 s3 i * al i ^ 3)
      - smp p (k4 p al be al2 be2)

theorem q4_sum [CharZero K] (y0 y1 y2 y3 s2 s3 : K) (h : sm p al2 = 0) :
    Q4 p al be al2 be2 y0 y1 y2 y3 s2 s3
      = pqs p al be - 5/2 * p.Mp^3 * sm p (fun i => w7 y0 y1 y2 y3 s2 s3 i * al i ^ 3) + 2 * srs p al be al2 be2 y0 y1 y2 y3 s2 s3 := by
  unfold Q4; rw [smp_k4, lqs_eq p al be al2 be2 y0 y1 y2 y3 s2 s3 h]; ring

/-! ## The sums of the right sides are 0 -/
theorem r2A_sum : p.R * r2A p al be 0 + r2A p al be 1 + p.l2 * r2A p al be 2 + p.l3 * r2A p al be 3 = 0 := by
  rw [r2A0, r2A1, r2A2, r2A3]; ring
theorem r2B_sum [CharZero K] (y0 y1 y2 y3 s2 s3 : K) : p.R * r2B p y0 y1 y2 y3 s2 s3 al be 0 + r2B p y0 y1 y2 y3 s2 s3 al be 1
    + p.l2 * r2B p y0 y1 y2 y3 s2 s3 al be 2 + p.l3 * r2B p y0 y1 y2 y3 s2 s3 al be 3 = 0 := by
  have m : p.Mp = p.R + 1 + p.l2 + p.l3 := rfl
  have e := gm_eq p al y0 y1 y2 y3 s2 s3
  rw [r2B0, r2B1, r2B2, r2B3]
  generalize gm p al y0 y1 y2 y3 s2 s3 = G at e ⊢
  generalize p.Mp = M at m ⊢
  linear_combination (-(3/2 * M^2)) * e + (3/2 * M * G) * m
end

/-! ## The rotation -/

theorem one_t {p : Pt K} (g : Geo p) : 1 + p.t ≠ 0 := by
  intro h; have e := g.good.hJ; rw [h] at e; simp at e

section
variable {p : Pt K} (g : Geo p) (e : K)
include g

/-- the equations of a central configuration in one coordinate, body 2 at `t - u e`, body 3 at `t + v e` -/
theorem cc0 : p.l2 * p.a02 * (1 + (p.t - p.u*e)) + p.l3 * p.a03 * (1 + (p.t + p.v*e)) - (1 - p.L) = 0 := by
  have E1 := g.good.E1; have E2 := g.good.E2; have hL := g.hL
  have hx : p.a12 * p.a03 = p.a13 * p.a02 := by
    apply mul_left_cancel₀ g.good.t0; linear_combination p.a03 * E1 - p.a02 * E2
  have h2 : p.l2 = p.om * (p.v * p.a13 * p.J) := rfl
  have h3 : p.l3 = p.om * (p.u * p.a12 * p.J) := rfl
  have hr : p.rho = p.u + p.v := rfl
  rw [hr] at hL; rw [h2, h3]
  linear_combination -hL + (p.om * p.J * p.u * (1 + (p.t + p.v*e))) * hx

theorem cc2 : -(p.R * p.a02 * (1 + (p.t - p.u*e))) + p.a12 * (p.t - p.u*e) + p.l3 * ((p.y23^3 + p.L) * p.rho) * e = 0 := by
  have E1 := g.good.E1; have M3 := fM3 g.good
  apply mul_left_cancel₀ (one_t g)
  linear_combination (1 + (p.t - p.u*e)) * E1 + e * M3

theorem cc3 : -(p.R * p.a03 * (1 + (p.t + p.v*e))) + p.a13 * (p.t + p.v*e) - p.l2 * ((p.y23^3 + p.L) * p.rho) * e = 0 := by
  have E2 := g.good.E2; have M2 := fM2 g.good
  apply mul_left_cancel₀ (one_t g)
  linear_combination (1 + (p.t + p.v*e)) * E2 - e * M2
end

theorem prot (L x a b X Y : K) : a * pr L x b a Y X - b * pr L x a b X Y = (x^3 - L) * (a*Y - b*X) := by unfold pr; ring
theorem pr_neg (L x a b X Y : K) : pr L x (-a) (-b) (-X) (-Y) = -pr L x a b X Y := by unfold pr; ring

section
variable (p : Pt K) (al be : Fin 4 → K)

theorem rowA0' : rowA p al be 0 = -(pr p.L 1 (0 - -1) (0 - -1) (al 1 - al 0) (be 1 - be 0)
    + p.l2 * pr p.L (-p.x02) (p.a2 - -1) (p.b2 - -1) (al 2 - al 0) (be 2 - be 0)
    + p.l3 * pr p.L p.x03 (p.a3 - -1) (p.b3 - -1) (al 3 - al 0) (be 3 - be 0)) := by
  rw [rowA0, ← neg_sub (0:K) (-1), ← neg_sub (al 1) (al 0), ← neg_sub (be 1) (be 0), ← neg_sub p.a2 (-1), ← neg_sub p.b2 (-1), ← neg_sub (al 2) (al 0),
    ← neg_sub (be 2) (be 0), ← neg_sub p.a3 (-1), ← neg_sub p.b3 (-1), ← neg_sub (al 3) (al 0), ← neg_sub (be 3) (be 0), pr_neg, pr_neg, pr_neg]; ring
theorem rowB0' : rowB p al be 0 = -(pr p.L 1 (0 - -1) (0 - -1) (be 1 - be 0) (al 1 - al 0)
    + p.l2 * pr p.L (-p.x02) (p.b2 - -1) (p.a2 - -1) (be 2 - be 0) (al 2 - al 0)
    + p.l3 * pr p.L p.x03 (p.b3 - -1) (p.a3 - -1) (be 3 - be 0) (al 3 - al 0)) := by
  rw [rowB0, ← neg_sub (0:K) (-1), ← neg_sub (al 1) (al 0), ← neg_sub (be 1) (be 0), ← neg_sub p.a2 (-1), ← neg_sub p.b2 (-1), ← neg_sub (al 2) (al 0),
    ← neg_sub (be 2) (be 0), ← neg_sub p.a3 (-1), ← neg_sub p.b3 (-1), ← neg_sub (al 3) (al 0), ← neg_sub (be 3) (be 0), pr_neg, pr_neg, pr_neg]; ring
theorem rowA3' : rowA p al be 3 = p.R * pr p.L p.x03 (p.a3 - -1) (p.b3 - -1) (al 3 - al 0) (be 3 - be 0)
    + pr p.L p.x13 (p.a3 - 0) (p.b3 - 0) (al 3 - al 1) (be 3 - be 1)
    - p.l2 * pr p.L (-p.y23) (p.a2 - p.a3) (p.b2 - p.b3) (al 2 - al 3) (be 2 - be 3) := by
  rw [rowA3, ← neg_sub p.a2 p.a3, ← neg_sub p.b2 p.b3, ← neg_sub (al 2) (al 3), ← neg_sub (be 2) (be 3), pr_neg]; ring
theorem rowB3' : rowB p al be 3 = p.R * pr p.L p.x03 (p.b3 - -1) (p.a3 - -1) (be 3 - be 0) (al 3 - al 0)
    + pr p.L p.x13 (p.b3 - 0) (p.a3 - 0) (be 3 - be 1) (al 3 - al 1)
    - p.l2 * pr p.L (-p.y23) (p.b2 - p.b3) (p.a2 - p.a3) (be 2 - be 3) (al 2 - al 3) := by
  rw [rowB3, ← neg_sub p.a2 p.a3, ← neg_sub p.b2 p.b3, ← neg_sub (al 2) (al 3), ← neg_sub (be 2) (be 3), pr_neg]; ring

/-- the rows against the rotation: only the forces of the positions are left -/
theorem rot_pairs : p.R * (rowA p al be 0 - rowB p al be 0) + p.l2 * (p.a2 * rowB p al be 2 - p.b2 * rowA p al be 2)
      + p.l3 * (p.a3 * rowB p al be 3 - p.b3 * rowA p al be 3)
    = p.R * ((1^3 - p.L) * ((0 - -1)*(be 1 - be 0) - (0 - -1)*(al 1 - al 0)))
      + p.R * p.l2 * (((-p.x02)^3 - p.L) * ((p.a2 - -1)*(be 2 - be 0) - (p.b2 - -1)*(al 2 - al 0)))
      + p.R * p.l3 * ((p.x03^3 - p.L) * ((p.a3 - -1)*(be 3 - be 0) - (p.b3 - -1)*(al 3 - al 0)))
      + p.l2 * ((p.x12^3 - p.L) * ((p.a2 - 0)*(be 2 - be 1) - (p.b2 - 0)*(al 2 - al 1)))
      + p.l3 * ((p.x13^3 - p.L) * ((p.a3 - 0)*(be 3 - be 1) - (p.b3 - 0)*(al 3 - al 1)))
      + p.l2 * p.l3 * (((-p.y23)^3 - p.L) * ((p.a2 - p.a3)*(be 2 - be 3) - (p.b2 - p.b3)*(al 2 - al 3))) := by
  rw [rowA0', rowB0', rowA2, rowB2, rowA3', rowB3', ← prot, ← prot, ← prot, ← prot, ← prot, ← prot]; ring
end

/-- the operator of the rows kills the rotation -/
theorem rot_zero {p : Pt K} (g : Geo p) (al be : Fin 4 → K) :
    p.R * (rowA p al be 0 - rowB p al be 0) + p.l2 * (p.a2 * rowB p al be 2 - p.b2 * rowA p al be 2)
      + p.l3 * (p.a3 * rowB p al be 3 - p.b3 * rowA p al be 3) = 0 := by
  have c0p := cc0 g (1 + p.S); have c0m := cc0 g (1 - p.S)
  have c2p := cc2 g (1 + p.S); have c2m := cc2 g (1 - p.S)
  have c3p := cc3 g (1 + p.S); have c3m := cc3 g (1 - p.S)
  rw [rot_pairs]
  unfold Pt.a02 Pt.a03 at c0p c0m
  unfold Pt.a02 Pt.a12 Pt.rho at c2p c2m
  unfold Pt.a03 Pt.a13 Pt.rho at c3p c3m
  unfold Pt.a2 Pt.b2 Pt.a3 Pt.b3
  linear_combination p.R*(be 0 - be 1) * c0p + p.l2*(be 2 - be 1) * c2p + p.l3*(be 3 - be 1) * c3p
    - p.R*(al 0 - al 1) * c0m - p.l2*(al 2 - al 1) * c2m - p.l3*(al 3 - al 1) * c3m

/-! ## The sum in the letters of the second order -/

theorem sr_letters {p : Pt K} {al2 be2 : Fin 4 → K} {z : Un K} {th la U1 W1 V1 : K} (k : Kin p al2 be2 z th la U1 W1 V1) {a b : Fin 4 → K}
    (hA : p.R * a 0 + a 1 + p.l2 * a 2 + p.l3 * a 3 = 0) (hB : p.R * b 0 + b 1 + p.l2 * b 2 + p.l3 * b 3 = 0)
    (hR : p.R * (a 0 - b 0) + p.l2 * (p.a2 * b 2 - p.b2 * a 2) + p.l3 * (p.a3 * b 3 - p.b3 * a 3) = 0) :
    p.R * (be2 0 * a 0 + al2 0 * b 0) + (be2 1 * a 1 + al2 1 * b 1) + p.l2 * (be2 2 * a 2 + al2 2 * b 2) + p.l3 * (be2 3 * a 3 + al2 3 * b 3)
      = p.l2 * ((U1 + p.u*W1) * (a 2 + b 2) - (z.G + p.u*V1) * (a 2 - b 2)) + p.l3 * ((U1 - p.v*W1) * (a 3 + b 3) - (z.G - p.v*V1) * (a 3 - b 3))
        - p.R * (la * (a 0 + b 0)) := by
  linear_combination be2 1 * hA + al2 1 * hB + th * hR + p.R * (a 0 * k.e0 + b 0 * k.d0) + p.l2 * (a 2 * k.e2 + b 2 * k.d2) + p.l3 * (a 3 * k.e3 + b 3 * k.d3)

section
variable {d : Nd K} {al be : Fin 4 → K} {W1 V1 s2 s3 : K}

/-- the terms without second order: `q48` -/
theorem q48_eq [CharZero K] (g : Geo d.toPt) (f : Frc d s2 s3) (h : Fst d al be W1 V1) :
    4*d.S^6 * (pqs d.toPt al be - 5/2 * d.Mp^3 * sm d.toPt (fun i => w7 d.y0 d.y1 d.y2 d.y3 s2 s3 i * al i ^ 3)) = d.om * q48 d := by
  obtain ⟨-, -, b21⟩ := h.z21 g; obtain ⟨-, -, b20⟩ := h.z20 g; obtain ⟨-, -, b31⟩ := h.z31 g; obtain ⟨-, -, b30⟩ := h.z30 g
  obtain ⟨-, b10⟩ := h.z10; obtain ⟨-, -, b23⟩ := h.z23 g
  have e7 : sm d.toPt (fun i => w7 d.y0 d.y1 d.y2 d.y3 s2 s3 i * al i ^ 3)
      = d.R * (d.y0^7 * al 0 ^ 3) + d.y1^7 * al 1 ^ 3 + d.l2 * (s2*d.y2^7 * al 2 ^ 3) + d.l3 * (s3*d.y3^7 * al 3 ^ 3) := rfl
  unfold pqs q48
  rw [e7, h.A2, h.A3, h.a0, h.al1, f.g1, f.g2, f.g3, ← f.M, ← om_e2w h.wo, show d.l3 = d.om * d.ue3 from rfl]
  linear_combination 4*d.S^6*d.R * b10 + 4*d.R*d.om*e2w d * b20 + 4*d.S^6*d.R*d.om*d.ue3 * b30 + 4*d.om*e2w d * b21 + 4*d.S^6*d.om*d.ue3 * b31
    + 4*d.om*e2w d*d.ue3 * b23

/-- the letters `z2, m2, z3, m3` of the second order -/
theorem n2_letters (hw : d.wo * d.S^2 = d.v) {al2 be2 : Fin 4 → K} {th la U1 W2 V2 : K} (k : Kin d.toPt al2 be2 (letters d.toPt al2 be2) th la U1 W2 V2) :
    z2 d (n2Of d.toPt al2 be2) = 4*d.S^4*(U1 + d.u*W2) ∧ m2 d (n2Of d.toPt al2 be2) = 4*d.S^5*((letters d.toPt al2 be2).G + d.u*V2)
      ∧ z3 d (n2Of d.toPt al2 be2) = 4*d.S^2*(U1 - d.v*W2) ∧ m3 d (n2Of d.toPt al2 be2) = 4*d.S^3*((letters d.toPt al2 be2).G - d.v*V2)
      ∧ d.om * (n2Of d.toPt al2 be2).Lt = 4*d.S^2*la := by
  have hU := k.hU; have hW := k.hW; have hL := k.hL; have hV := k.hV
  unfold oL at hL; unfold Vv at hV
  have eU : (n2Of d.toPt al2 be2).Ut = 4*d.S*(letters d.toPt al2 be2).U := rfl
  have eL : (n2Of d.toPt al2 be2).Lt = 4*d.S*(letters d.toPt al2 be2).La := rfl
  have eW : (n2Of d.toPt al2 be2).Wt = 4*d.S^3*(letters d.toPt al2 be2).W := rfl
  have eG : (n2Of d.toPt al2 be2).Gt = 4*d.S*(letters d.toPt al2 be2).G := rfl
  have eQ : (n2Of d.toPt al2 be2).Qt = 4*d.S^3*(letters d.toPt al2 be2).Q := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold z2; rw [eU, eW, hU, hW]; ring
  · unfold m2 Vt; rw [eG, eW, eQ]; linear_combination 4*d.S^3*d.u * hV
  · unfold z3; rw [eU, eW, hU, hW, ← hw]; ring
  · unfold m3 Vt; rw [eG, eW, eQ, ← hw]; linear_combination (-(4*d.S^3*d.wo)) * hV
  · rw [eL]; linear_combination 4*d.S * hL

/-- **N3**: the `k^9` bracket of `T4` in the regular letters -/
theorem q8_eq [CharZero K] {al2 be2 : Fin 4 → K} (g : Geo d.toPt) (f : Frc d s2 s3) (h : IsFst d al be) (ha2 : sm d.toPt al2 = 0)
    (hA : ∀ i, rowA d.toPt al2 be2 i = r2A d.toPt al be i) (hB : ∀ i, rowB d.toPt al2 be2 i = r2B d.toPt d.y0 d.y1 d.y2 d.y3 s2 s3 al be i) :
    4*d.S^6 * Q4 d.toPt al be al2 be2 d.y0 d.y1 d.y2 d.y3 s2 s3 = d.om * q8 d (n2Of d.toPt al2 be2) := by
  have F := fst_of g h
  have k := kin_letters g.good al2 be2
  have hR := rot_zero g al2 be2
  rw [hA 0, hB 0, hA 2, hB 2, hA 3, hB 3] at hR
  have e := sr_letters k (r2A_sum d.toPt al be) (r2B_sum d.toPt al be d.y0 d.y1 d.y2 d.y3 s2 s3) hR
  have e48 := q48_eq g f F
  obtain ⟨hz2, hm2, hz3, hm3, hL⟩ := n2_letters h.wo k
  have p0 := P0s_eq g f F
  have e' : srs d.toPt al be al2 be2 d.y0 d.y1 d.y2 d.y3 s2 s3 = _ := e
  rw [q4_sum d.toPt al be al2 be2 d.y0 d.y1 d.y2 d.y3 s2 s3 ha2, e']
  unfold q8
  rw [hz2, hm2, hz3, hm3, ← P2s_eq g f F, ← P2n_eq g f F, ← P3s_eq g f F, ← P3n_eq g f F, ← om_e2w h.wo, show d.l3 = d.om * d.ue3 from rfl]
  generalize r2A d.toPt al be 0 = A0 at p0 ⊢
  generalize r2B d.toPt d.y0 d.y1 d.y2 d.y3 s2 s3 al be 0 = B0 at p0 ⊢
  linear_combination e48 - d.R*d.S^2*(d.om * (n2Of d.toPt al2 be2).Lt) * p0 + 2*d.R*d.S^4*(A0 + B0) * hL
end

end P32N

#print axioms P32N.rot_zero
#print axioms P32N.q48_eq
#print axioms P32N.q8_eq

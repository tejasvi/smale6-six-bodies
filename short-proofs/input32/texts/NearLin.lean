import NearKit

set_option autoImplicit false
set_option linter.unusedVariables false

/-! # NearLin (INPUT 32, the four real classes): theorem N2, the second order letters satisfy `Near`

The sources of the rows 0, 2, 3 are sums over the six pairs, times powers of `S` they are `P2s, P2n, P3s, P3n, P0s` of NearDefs.
`near_of_lin`: `Lin` of the second order, times `4 S^3` and `4 S`, is `Near`. -/

namespace P32N
open P32L
variable {K : Type*} [Field K]

/-! ## the sources of the rows in the six pairs -/

theorem xx_symm (p : Pt K) (i j : Fin 4) : p.xx i j = p.xx j i := by fin_cases i <;> fin_cases j <;> rfl

section
variable (p : Pt K) (al be : Fin 4 → K)

theorem qz_anti (i j : Fin 4) : qz p al be i j = -qz p al be j i := by
  unfold qz uu ww; rw [xx_symm p i j]; ring
theorem qw_anti (i j : Fin 4) : qw p al be i j = -qw p al be j i := by
  unfold qw uu ww; rw [xx_symm p i j]; ring
theorem qz_self (i : Fin 4) : qz p al be i i = 0 := by unfold qz; rw [sub_self]; ring
theorem qw_self (i : Fin 4) : qw p al be i i = 0 := by unfold qw; rw [sub_self]; ring

theorem r2A0 : r2A p al be 0 = qz p al be 1 0 + p.l2 * qz p al be 2 0 + p.l3 * qz p al be 3 0 := by
  unfold r2A
  rw [Fin.sum_univ_four, qz_self p al be 0, qz_anti p al be 0 1, qz_anti p al be 0 2, qz_anti p al be 0 3, Pt.mm1, Pt.mm2, Pt.mm3]; ring
theorem r2A1 : r2A p al be 1 = -(p.R * qz p al be 1 0) + p.l2 * qz p al be 2 1 + p.l3 * qz p al be 3 1 := by
  unfold r2A
  rw [Fin.sum_univ_four, qz_self p al be 1, qz_anti p al be 1 2, qz_anti p al be 1 3, Pt.mm0, Pt.mm2, Pt.mm3]; ring
theorem r2A2 : r2A p al be 2 = -(p.R * qz p al be 2 0 + qz p al be 2 1 + p.l3 * qz p al be 2 3) := by
  unfold r2A
  rw [Fin.sum_univ_four, qz_self p al be 2, Pt.mm0, Pt.mm1, Pt.mm3]; ring
theorem r2A3 : r2A p al be 3 = -(p.R * qz p al be 3 0 + qz p al be 3 1 - p.l2 * qz p al be 2 3) := by
  unfold r2A
  rw [Fin.sum_univ_four, qz_self p al be 3, qz_anti p al be 3 2, Pt.mm0, Pt.mm1, Pt.mm2]; ring

/-- `sum m' eps s y^5 al` -/
def gm (y0 y1 y2 y3 s2 s3 : K) : K := sm p (fun j => e5 y0 y1 y2 y3 s2 s3 j * al j)
theorem gm_eq (y0 y1 y2 y3 s2 s3 : K) :
    gm p al y0 y1 y2 y3 s2 s3 = p.R * (-y0^5 * al 0) + y1^5 * al 1 + p.l2 * (s2*y2^5 * al 2) + p.l3 * (s3*y3^5 * al 3) := rfl

variable (y0 y1 y2 y3 s2 s3 : K)
theorem r2B0 : r2B p y0 y1 y2 y3 s2 s3 al be 0 = qw p al be 1 0 + p.l2 * qw p al be 2 0 + p.l3 * qw p al be 3 0
    + 3/2 * p.Mp * (p.Mp * (-y0^5 * al 0) - gm p al y0 y1 y2 y3 s2 s3) := by
  have e : e5 y0 y1 y2 y3 s2 s3 0 = -y0^5 := rfl
  unfold r2B gm
  rw [Fin.sum_univ_four, qw_self p al be 0, qw_anti p al be 0 1, qw_anti p al be 0 2, qw_anti p al be 0 3, Pt.mm1, Pt.mm2, Pt.mm3, e]; ring
theorem r2B1 : r2B p y0 y1 y2 y3 s2 s3 al be 1 = -(p.R * qw p al be 1 0) + p.l2 * qw p al be 2 1 + p.l3 * qw p al be 3 1
    + 3/2 * p.Mp * (p.Mp * (y1^5 * al 1) - gm p al y0 y1 y2 y3 s2 s3) := by
  have e : e5 y0 y1 y2 y3 s2 s3 1 = y1^5 := rfl
  unfold r2B gm
  rw [Fin.sum_univ_four, qw_self p al be 1, qw_anti p al be 1 2, qw_anti p al be 1 3, Pt.mm0, Pt.mm2, Pt.mm3, e]; ring
theorem r2B2 : r2B p y0 y1 y2 y3 s2 s3 al be 2 = -(p.R * qw p al be 2 0 + qw p al be 2 1 + p.l3 * qw p al be 2 3)
    + 3/2 * p.Mp * (p.Mp * (s2*y2^5 * al 2) - gm p al y0 y1 y2 y3 s2 s3) := by
  have e : e5 y0 y1 y2 y3 s2 s3 2 = s2*y2^5 := rfl
  unfold r2B gm
  rw [Fin.sum_univ_four, qw_self p al be 2, Pt.mm0, Pt.mm1, Pt.mm3, e]; ring
theorem r2B3 : r2B p y0 y1 y2 y3 s2 s3 al be 3 = -(p.R * qw p al be 3 0 + qw p al be 3 1 - p.l2 * qw p al be 2 3)
    + 3/2 * p.Mp * (p.Mp * (s3*y3^5 * al 3) - gm p al y0 y1 y2 y3 s2 s3) := by
  have e : e5 y0 y1 y2 y3 s2 s3 3 = s3*y3^5 := rfl
  unfold r2B gm
  rw [Fin.sum_univ_four, qw_self p al be 3, qw_anti p al be 3 2, Pt.mm0, Pt.mm1, Pt.mm2, e]; ring
end

/-! ## the sources in regular letters -/

/-- the forcing letters of `d` -/
structure Frc (d : Nd K) (s2 s3 : K) : Prop where
  M : d.M = d.Mp
  g0 : d.g0 = d.y0^3
  g1 : d.g1 = d.y1^3
  g2 : d.g2 = s2*d.y2^3
  g3 : d.g3 = s3*d.y3^3

section
variable {d : Nd K} {al be : Fin 4 → K} {W1 V1 s2 s3 : K}

theorem Fst.al1 (h : Fst d al be W1 V1) : al 1 = d.om * (d.Lh + tau d) := by
  have e := h.a1; have e0 := h.a0; unfold la th at e; linear_combination e + e0

theorem rb1_eq (f : Frc d s2 s3) (h : Fst d al be W1 V1) : d.om * rb1 d = -(3 * d.M * gm d.toPt al d.y0 d.y1 d.y2 d.y3 s2 s3) := by
  unfold rb1
  rw [gm_eq, h.A2, h.A3, h.al1, h.a0, f.g1, f.g2, f.g3, ← om_e2w h.wo, show d.l3 = d.om * d.ue3 from rfl]; ring

variable [CharZero K] (g : Geo d.toPt) (f : Frc d s2 s3) (h : Fst d al be W1 V1)
include g f h

theorem P2s_eq : 2*d.S^4*(r2A d.toPt al be 2 + r2B d.toPt d.y0 d.y1 d.y2 d.y3 s2 s3 al be 2) = P2s d := by
  obtain ⟨a1, -, -⟩ := h.z21 g; obtain ⟨a0, -, -⟩ := h.z20 g; obtain ⟨a3, -, -⟩ := h.z23 g
  have rb := rb1_eq f h
  rw [r2A2, r2B2]; unfold P2s qs2 gt2; rw [h.A2, f.g2, ← f.M, show d.l3 = d.om * d.ue3 from rfl]
  linear_combination (-(2*d.R)) * a0 - 2 * a1 - 2*d.ue3 * a3 - d.S^4 * rb

theorem P2n_eq : 2*d.S^3*(r2A d.toPt al be 2 - r2B d.toPt d.y0 d.y1 d.y2 d.y3 s2 s3 al be 2) = P2n d := by
  obtain ⟨-, a1, -⟩ := h.z21 g; obtain ⟨-, a0, -⟩ := h.z20 g; obtain ⟨-, a3, -⟩ := h.z23 g
  have rb := rb1_eq f h
  rw [r2A2, r2B2]; unfold P2n qn2 gt2; rw [h.A2, f.g2, ← f.M, show d.l3 = d.om * d.ue3 from rfl]
  linear_combination (-(2*d.R)) * a0 - 2 * a1 - 2*d.ue3 * a3 + d.S^3 * rb

theorem P3s_eq : 2*d.S^2*(r2A d.toPt al be 3 + r2B d.toPt d.y0 d.y1 d.y2 d.y3 s2 s3 al be 3) = P3s d := by
  obtain ⟨a1, -, -⟩ := h.z31 g; obtain ⟨a0, -, -⟩ := h.z30 g; obtain ⟨a3, -, -⟩ := h.z23 g
  have rb := rb1_eq f h
  rw [r2A3, r2B3]; unfold P3s qs3 gt3; rw [h.A3, f.g3, ← f.M, ← om_e2w h.wo]
  linear_combination (-(2*d.S^2*d.R)) * a0 - 2*d.S^2 * a1 + 2*e2w d * a3 - d.S^2 * rb

theorem P3n_eq : 2*d.S*(r2A d.toPt al be 3 - r2B d.toPt d.y0 d.y1 d.y2 d.y3 s2 s3 al be 3) = P3n d := by
  obtain ⟨-, a1, -⟩ := h.z31 g; obtain ⟨-, a0, -⟩ := h.z30 g; obtain ⟨-, a3, -⟩ := h.z23 g
  have rb := rb1_eq f h
  rw [r2A3, r2B3]; unfold P3n qn3 gt3; rw [h.A3, f.g3, ← f.M, ← om_e2w h.wo]
  linear_combination (-(2*d.S*d.R)) * a0 - 2*d.S * a1 + 2*e2w d * a3 + d.S * rb

theorem P0s_eq : 2*d.S^2*(r2A d.toPt al be 0 + r2B d.toPt d.y0 d.y1 d.y2 d.y3 s2 s3 al be 0) = d.om * P0s d := by
  obtain ⟨a1, -⟩ := h.z10; obtain ⟨a0, -, -⟩ := h.z20 g; obtain ⟨a3, -, -⟩ := h.z30 g
  have rb := rb1_eq f h
  rw [r2A0, r2B0]; unfold P0s qs0; rw [h.a0, ← f.M, ← om_e2w h.wo, show d.l3 = d.om * d.ue3 from rfl]
  linear_combination (2*d.S^2) * a1 + 2*d.om*e2w d * a0 + 2*d.S^2*d.om*d.ue3 * a3 - d.S^2 * rb
end

/-! ## from `Lin` to `Near` -/

section
variable {d : Nd K} {s : N2 K} {z : Un K} {r : Rhs K}

/-- `s` = the letters `z` times powers of `S` -/
structure Sc (d : Nd K) (s : N2 K) (z : Un K) : Prop where
  Ut : s.Ut = 4*d.S*z.U
  Lt : s.Lt = 4*d.S*z.La
  Wt : s.Wt = 4*d.S^3*z.W
  Gt : s.Gt = 4*d.S*z.G
  Qt : s.Qt = 4*d.S^3*z.Q

variable (hw : d.wo * d.S^2 = d.v) (h : Sc d s z)
include h

theorem Sc.t20 : P32N.t20 d s = 4*d.S^3 * K20 d.toPt z := by
  unfold P32N.t20 P32N.z2 P32N.m2 P32N.oLt P32N.Vt K20 Nu2 oL Vv; rw [h.Ut, h.Lt, h.Wt, h.Gt, h.Qt]; ring
theorem Sc.t21 : P32N.t21 d s = 4*d.S^3 * K21 d.toPt z := by
  unfold P32N.t21 P32N.z2 P32N.m2 P32N.Vt K21 Nu2 Vv; rw [h.Ut, h.Wt, h.Gt, h.Qt]; ring
theorem Sc.z2 : P32N.z2 d s + d.S^2 * oLt d s = 4*d.S^3 * (z.U + d.u*z.W + oL d.toPt z) := by
  unfold P32N.z2 oLt oL; rw [h.Ut, h.Lt, h.Wt]; ring
include hw
theorem Sc.t30 : P32N.t30 d s = 4*d.S * K30 d.toPt z := by
  unfold P32N.t30 P32N.z3 P32N.m3 P32N.oLt P32N.Vt K30 Nu3 oL Vv; rw [h.Ut, h.Lt, h.Wt, h.Gt, h.Qt, ← hw]; ring
theorem Sc.t31 : P32N.t31 d s = 4*d.S * K31 d.toPt z := by
  unfold P32N.t31 P32N.z3 P32N.m3 P32N.Vt K31 Nu3 Vv; rw [h.Ut, h.Wt, h.Gt, h.Qt, ← hw]; ring
theorem Sc.z3 : P32N.z3 d s + oLt d s = 4*d.S * (z.U - d.v*z.W + oL d.toPt z) := by
  unfold P32N.z3 oLt oL; rw [h.Ut, h.Lt, h.Wt, ← hw]; ring

theorem near_of_lin (hl : Lin d.toPt r z) (h2 : 4*d.S^4*r.r2 = P2s d) (n2 : 4*d.S^3*r.n2 = P2n d) (h3 : 4*d.S^2*r.r3 = P3s d)
    (n3 : 4*d.S*r.n3 = P3n d) (h0 : 4*d.S^2*r.z0 = P0s d) : Near d s := by
  have e := ve2_e2w hw
  constructor
  · have k := hl.S2; unfold X2 oL at k
    rw [h.t20, h.t21, ← h2, h.Ut, h.Qt]; unfold oLt; rw [h.Lt]
    linear_combination 4*d.S^3 * k
  · have k := hl.S3; unfold X3 oL at k; rw [e] at k
    rw [h.t30 hw, h.t31 hw, ← h3, h.Ut, h.Qt]; unfold oLt; rw [h.Lt]
    linear_combination 4*d.S * k
  · have k := hl.N2
    rw [h.t20, h.t21, ← n2, h.Gt, h.Qt]
    linear_combination 4*d.S^3 * k
  · have k := hl.N3; rw [e] at k
    rw [h.t30 hw, h.t31 hw, ← n3, h.Gt, h.Qt, hw]
    linear_combination 4*d.S * k
  · have k := hl.Z0; rw [e] at k
    rw [h.z2, h.z3 hw, h.t20, h.t30 hw, ← h0, h.Lt]
    linear_combination 4*d.S * k
end

/-- the second order letters of a displacement, `4 S, 4 S, 4 S^3, 4 S, 4 S^3` times `letters` -/
def n2Of (p : Pt K) (al be : Fin 4 → K) : N2 K :=
  ⟨4*p.S*(letters p al be).U, 4*p.S*(letters p al be).La, 4*p.S^3*(letters p al be).W, 4*p.S*(letters p al be).G, 4*p.S^3*(letters p al be).Q⟩

theorem half_om [CharZero K] {o S x P : K} (ho : o ≠ 0) (e : 2*S^2*x = o*P) : 4*S^2*(x/(2*o)) = P := by
  have h2 : (2:K) * o ≠ 0 := mul_ne_zero two_ne_zero ho
  have e1 : 4*S^2*(x/(2*o)) = 4*S^2*x/(2*o) := by ring
  rw [e1, div_eq_iff h2]; linear_combination 2*e

/-- **N2**: the letters of the second order displacement satisfy the five equations `Near` -/
theorem near_of_second [CharZero K] {d : Nd K} {al be al2 be2 : Fin 4 → K} {s2 s3 : K} (g : Geo d.toPt) (f : Frc d s2 s3) (h : IsFst d al be)
    (hA : ∀ i, rowA d.toPt al2 be2 i = r2A d.toPt al be i) (hB : ∀ i, rowB d.toPt al2 be2 i = r2B d.toPt d.y0 d.y1 d.y2 d.y3 s2 s3 al be i) :
    Near d (n2Of d.toPt al2 be2) := by
  have F := fst_of g h
  have hl := lin_of_kin g.good (kin_letters g.good al2 be2) hA hB
  have ho : d.om ≠ 0 := om_ne g.good
  refine near_of_lin h.wo ⟨rfl, rfl, rfl, rfl, rfl⟩ hl ?_ ?_ ?_ ?_ ?_
  · show 4*d.S^4*((r2A d.toPt al be 2 + r2B d.toPt d.y0 d.y1 d.y2 d.y3 s2 s3 al be 2)/2) = _; rw [← P2s_eq g f F]; ring
  · show 4*d.S^3*((r2A d.toPt al be 2 - r2B d.toPt d.y0 d.y1 d.y2 d.y3 s2 s3 al be 2)/2) = _; rw [← P2n_eq g f F]; ring
  · show 4*d.S^2*((r2A d.toPt al be 3 + r2B d.toPt d.y0 d.y1 d.y2 d.y3 s2 s3 al be 3)/2) = _; rw [← P3s_eq g f F]; ring
  · show 4*d.S*((r2A d.toPt al be 3 - r2B d.toPt d.y0 d.y1 d.y2 d.y3 s2 s3 al be 3)/2) = _; rw [← P3n_eq g f F]; ring
  · show 4*d.S^2*((r2A d.toPt al be 0 + r2B d.toPt d.y0 d.y1 d.y2 d.y3 s2 s3 al be 0)/(2*d.om)) = _
    exact half_om ho (P0s_eq g f F)

end P32N

#print axioms P32N.P2s_eq
#print axioms P32N.near_of_lin
#print axioms P32N.near_of_second

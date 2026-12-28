import NearQ

set_option autoImplicit false
set_option linter.unusedVariables false

/-! # NearT4 (INPUT 32, the four real classes): `T4L` in the regular letters

`e1_eq2`: the `k^3` bracket (needs the numbers `N_k` and T1).  `T4L_eq`: the whole of `T4L`.  `T4_regular`: `T4L = 0` in the form of NearDefs,
`c0 + n (2 L c0 + om e1) - 1/2 M^2 om rb1 n r^2 - 1/2 M^4 L^2 (om/S^6) q8 n^3 = 0`, `r^3 = 2 n`, `c0 = -4 R y0 Gam / L^2`. -/

namespace P32N
open P32L
variable {K : Type*} [Field K]

/-- the numbers `N_k` and T1 in the letters of `d` -/
structure Nrm (d : Nd K) (s2 s3 : K) : Prop where
  n1 : d.y1^2 * N1a d = 1
  n2 : d.y2^2 * (N1a d + d.M*d.a2) = 1
  n3 : d.y3^2 * (N1a d + d.M*d.a3) = 1
  T1 : d.y1 + d.l2*(s2*d.y2) + d.l3*(s3*d.y3) = d.R*d.y0

section
variable {d : Nd K} {al be : Fin 4 → K} {W1 V1 s2 s3 : K}

theorem Fst.be1 (h : Fst d al be W1 V1) : be 1 = be 0 + d.om * (d.Lh - tau d) := by
  have e := h.b1; unfold la th at e; linear_combination e

/-- the `k^3` bracket: `om e1 = 2 M (sum eps s y^3 al Nb - 2 sum s y be) + 8 R y0 sum be` -/
theorem e1_eq2 (f : Frc d s2 s3) (h : Fst d al be W1 V1) (N : Nrm d s2 s3) :
    d.om * e1 d = 2*d.M*(sm d.toPt (fun i => e3 d.y0 d.y1 d.y2 d.y3 s2 s3 i * al i * d.nb i) - 2 * sm d.toPt (fun i => w1 d.y0 d.y1 d.y2 d.y3 s2 s3 i * be i))
      + 8*d.R*d.y0 * sm d.toPt be := by
  have e3' : sm d.toPt (fun i => e3 d.y0 d.y1 d.y2 d.y3 s2 s3 i * al i * d.nb i)
      = d.R * (-d.y0^3 * al 0 * d.nb 0) + d.y1^3 * al 1 * N1b d + d.l2 * (s2*d.y2^3 * al 2 * (N1b d + d.Mp*d.b2)) + d.l3 * (s3*d.y3^3 * al 3 * (N1b d + d.Mp*d.b3)) := rfl
  have e1' : sm d.toPt (fun i => w1 d.y0 d.y1 d.y2 d.y3 s2 s3 i * be i)
      = d.R * (d.y0 * be 0) + d.y1 * be 1 + d.l2 * (s2*d.y2 * be 2) + d.l3 * (s3*d.y3 * be 3) := rfl
  have eb : sm d.toPt be = d.R * be 0 + be 1 + d.l2 * be 2 + d.l3 * be 3 := rfl
  have m : d.M = d.R + 1 + d.l2 + d.l3 := f.M
  have n1 := N.n1; have n2 := N.n2; have n3 := N.n3; have T1 := N.T1
  have ha2 : a2v d = d.a2 := rfl
  have ha3 : a3v d = d.a3 := rfl
  have hb2 : b2v d = d.b2 := rfl
  have hb3 : b3v d = d.b3 := rfl
  unfold e1
  rw [e3', e1', eb, h.A2, h.A3, h.B2, h.B3, h.al1, h.be1, h.a0, f.g1, f.g2, f.g3, ha2, ha3, hb2, hb3, ← f.M]
  have l2 := om_e2w h.wo
  have l3 : d.om * d.ue3 = d.l3 := rfl
  rw [← l2, ← l3] at T1 m ⊢
  generalize N1a d = Na at n1 n2 n3 ⊢
  generalize N1b d = Nb
  linear_combination (-(4*d.M*d.y1*(d.om*(d.Lh - tau d)))) * n1 - 4*d.M*(d.om*(d.S^2*e2w d))*s2*d.y2*(be 2 - be 0) * n2
    - 4*d.M*(d.om*d.ue3)*s3*d.y3*(be 3 - be 0) * n3 + 4*d.M*be 0 * T1 + 8*d.R*d.y0*be 0 * m

/-- **the whole of `T4L` in the regular letters** -/
theorem T4L_eq [CharZero K] {al2 be2 : Fin 4 → K} (g : Geo d.toPt) (f : Frc d s2 s3) (N : Nrm d s2 s3) (h : IsFst d al be)
    (hb : d.L * sm d.toPt be = sm d.toPt (w3 d.y0 d.y1 d.y2 d.y3 s2 s3)) (ha2 : sm d.toPt al2 = 0)
    (hA : ∀ i, rowA d.toPt al2 be2 i = r2A d.toPt al be i) (hB : ∀ i, rowB d.toPt al2 be2 i = r2B d.toPt d.y0 d.y1 d.y2 d.y3 s2 s3 al be i) (k : K) :
    d.S^6 * T4L d.toPt d.y0 d.y1 d.y2 d.y3 s2 s3 k al be al2 be2
      = d.S^6 * (16*d.R*d.y0*Gam d*(1 + k^3*d.L) - 2*k^3*d.L^2*(d.om*e1 d) + k^5*d.L^2*d.M^2*(d.om*rb1 d))
        + 1/4*k^9*d.L^4*d.M^4*(d.om*q8 d (n2Of d.toPt al2 be2)) := by
  have F := fst_of g h
  have hq := q8_eq g f h ha2 hA hB
  have he := e1_eq2 f F N
  have hr := rb1_eq f F
  have hG : sm d.toPt (w3 d.y0 d.y1 d.y2 d.y3 s2 s3) = Gam d := by
    have e : sm d.toPt (w3 d.y0 d.y1 d.y2 d.y3 s2 s3) = d.R * d.y0^3 + d.y1^3 + d.l2 * (s2*d.y2^3) + d.l3 * (s3*d.y3^3) := rfl
    rw [e]; unfold Gam; rw [f.g0, f.g1, f.g2, f.g3]
  have h5 : sm d.toPt (fun i => w5 d.y0 d.y1 d.y2 d.y3 s2 s3 i * al i) = gm d.toPt al d.y0 d.y1 d.y2 d.y3 s2 s3 := by
    have e : sm d.toPt (fun i => w5 d.y0 d.y1 d.y2 d.y3 s2 s3 i * al i)
        = d.R * (d.y0^5 * al 0) + d.y1^5 * al 1 + d.l2 * (s2*d.y2^5 * al 2) + d.l3 * (s3*d.y3^5 * al 3) := rfl
    rw [e, gm_eq, F.a0]; ring
  have hT : T4L d.toPt d.y0 d.y1 d.y2 d.y3 s2 s3 k al be al2 be2
      = 16*d.R*d.y0*sm d.toPt (w3 d.y0 d.y1 d.y2 d.y3 s2 s3)
        + 4*k^3*d.L^2*d.Mp*(2*sm d.toPt (fun i => w1 d.y0 d.y1 d.y2 d.y3 s2 s3 i * be i) - sm d.toPt (fun i => e3 d.y0 d.y1 d.y2 d.y3 s2 s3 i * al i * d.nb i)
          - 3/4*k^2*d.Mp^2*sm d.toPt (fun i => w5 d.y0 d.y1 d.y2 d.y3 s2 s3 i * al i))
        + k^9*d.L^4*d.Mp^4*Q4 d.toPt al be al2 be2 d.y0 d.y1 d.y2 d.y3 s2 s3 := rfl
  rw [hG] at hb
  rw [hT, hG, h5, ← f.M]
  generalize Q4 d.toPt al be al2 be2 d.y0 d.y1 d.y2 d.y3 s2 s3 = q at hq ⊢
  generalize sm d.toPt (fun i => w1 d.y0 d.y1 d.y2 d.y3 s2 s3 i * be i) = w at he ⊢
  generalize sm d.toPt (fun i => e3 d.y0 d.y1 d.y2 d.y3 s2 s3 i * al i * d.nb i) = e at he ⊢
  generalize gm d.toPt al d.y0 d.y1 d.y2 d.y3 s2 s3 = gg at hr ⊢
  linear_combination 1/4*k^9*d.L^4*d.M^4 * hq + 2*k^3*d.L^2*d.S^6 * he - k^5*d.L^2*d.M^2*d.S^6 * hr + 16*k^3*d.L*d.R*d.y0*d.S^6 * hb

/-- **`T4 = 0` in the regular letters** (`c1`, `c2`, `c3` of the skeleton) -/
theorem T4_regular [CharZero K] {al2 be2 : Fin 4 → K} (g : Geo d.toPt) (f : Frc d s2 s3) (N : Nrm d s2 s3) (h : IsFst d al be) (hL : d.L ≠ 0)
    (hb : d.L * sm d.toPt be = sm d.toPt (w3 d.y0 d.y1 d.y2 d.y3 s2 s3)) (ha2 : sm d.toPt al2 = 0)
    (hA : ∀ i, rowA d.toPt al2 be2 i = r2A d.toPt al be i) (hB : ∀ i, rowB d.toPt al2 be2 i = r2B d.toPt d.y0 d.y1 d.y2 d.y3 s2 s3 al be i)
    {n r c0 : K} (hr : r^3 = 2*n) (hc : c0 = -(4*d.R*d.y0*Gam d)/d.L^2) (hT : T4L d.toPt d.y0 d.y1 d.y2 d.y3 s2 s3 r al be al2 be2 = 0) :
    c0 + n*(2*d.L*c0 + d.om*e1 d) - 1/2*d.M^2*d.om*rb1 d*n*r^2 - 1/2*d.M^4*d.L^2*(d.om/d.S^6)*q8 d (n2Of d.toPt al2 be2)*n^3 = 0 := by
  have hS := g.good.S0
  have e := T4L_eq g f N h hb ha2 hA hB r
  rw [hT, mul_zero] at e
  have hc' : d.L^2*c0 = -(4*d.R*d.y0*Gam d) := by rw [hc]; field_simp
  have h5 : r^5 = 2*n*r^2 := by linear_combination r^2 * hr
  have h9 : r^9 = 8*n^3 := by linear_combination (r^6 + r^3*(2*n) + (2*n)^2) * hr
  rw [hr, h5, h9] at e
  have h6 : d.S^6 * (d.om/d.S^6) = d.om := by field_simp
  have h4 : (4:K) ≠ 0 := by norm_num
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 2 hL)) (pow_ne_zero 6 hS))
  rw [mul_zero]
  generalize d.om/d.S^6 = o at h6 ⊢
  linear_combination e + 4*d.S^6*(1 + 2*n*d.L) * hc' - 2*d.L^4*d.M^4*q8 d (n2Of d.toPt al2 be2)*n^3 * h6
end

end P32N

#print axioms P32N.e1_eq2
#print axioms P32N.T4L_eq
#print axioms P32N.T4_regular

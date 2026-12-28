import NearT4

set_option autoImplicit false
set_option linter.unusedVariables false

/-! # NearReal (INPUT 32, the four real classes): from `RealOrd` to the regular letters

`dOf p .. z`: the first order data of `NearDefs` from the five letters `z` of the first order.
`near_of_realOrd`: a `RealOrd` over any field gives `z` with `Lin`, `HH = 0`, and `s` with `Near (dOf ..) s` and the equation of `T4`. -/

namespace P32N
open P32L
variable {K : Type*} [Field K]

/-- the data of `NearDefs` from the letters `z` of the first order: `Uh = U/S, Lh = La/S, wo = v/S^2`, `g_k = s_k y_k^3` -/
def dOf (p : Pt K) (y0 y1 y2 y3 s2 s3 : K) (z : Un K) : Nd K :=
  { toPt := p, y0 := y0, y1 := y1, y2 := y2, y3 := y3, M := p.Mp, g0 := y0^3, g1 := y1^3, g2 := s2*y2^3, g3 := s3*y3^3,
    Uh := z.U/p.S, Lh := z.La/p.S, W := z.W, G := z.G, Q := z.Q, wo := p.v/p.S^2 }

/-- the sums `sum_j m'_j (g_k - g_j)` of the forcing `g_k = s_k y_k^3` -/
def qq0 (p : Pt K) (y0 y1 y2 y3 s2 s3 : K) : K := ph0 p.l2 p.l3 (y0^3) (y1^3) (s2*y2^3) (s3*y3^3)
def qq2 (p : Pt K) (y0 y1 y2 y3 s2 s3 : K) : K := ph2 p.R p.l3 (y0^3) (y1^3) (s2*y2^3) (s3*y3^3)
def qq3 (p : Pt K) (y0 y1 y2 y3 s2 s3 : K) : K := ph3 p.R p.l2 (y0^3) (y1^3) (s2*y2^3) (s3*y3^3)

/-- the numbers of a real class: `y_k^2 |N_k| = 1` and T1 -/
structure RCls (p : Pt K) (y0 y1 y2 y3 s2 s3 : K) : Prop where
  e0 : y0^2*(1 + p.l2*(1+p.a2) + p.l3*(1+p.a3)) = 1
  e1 : y1^2*(p.R - p.l2*p.a2 - p.l3*p.a3) = 1
  e2 : y2^2*((p.R - p.l2*p.a2 - p.l3*p.a3) + (p.R + 1 + p.l2 + p.l3)*p.a2) = 1
  e3 : y3^2*((p.R - p.l2*p.a2 - p.l3*p.a3) + (p.R + 1 + p.l2 + p.l3)*p.a3) = 1
  T1 : y1 + p.l2*(s2*y2) + p.l3*(s3*y3) = p.R*y0

section
variable {p : Pt K} {y0 y1 y2 y3 s2 s3 k : K} {al be al2 be2 : Fin 4 → K}

theorem isFst_dOf (g : Geo p) (C : RCls p y0 y1 y2 y3 s2 s3) (h0 : al 0 = 0) (ha : sm p al = 0) : IsFst (dOf p y0 y1 y2 y3 s2 s3 (letters p al be)) al be := by
  have hS := g.good.S0; have hc := g.good.c0; have ho := om_ne g.good
  refine ⟨?_, ?_, rfl, rfl, ?_, ?_, h0, ha, C.e0⟩
  · show p.S * U1L p al be / p.S = U1L p al be; field_simp
  · show p.om * (p.S * laL al be / p.om / p.S) = laL al be; field_simp
  · show p.c^2 * ((p.S^2 * V1L p al be - p.S * W1L p al be) / p.c^2) = p.S^2 * V1L p al be - p.S * W1L p al be; field_simp
  · show p.v/p.S^2 * p.S^2 = p.v; field_simp

theorem frc_dOf (z : Un K) : Frc (dOf p y0 y1 y2 y3 s2 s3 z) s2 s3 := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem nrm_dOf (C : RCls p y0 y1 y2 y3 s2 s3) (z : Un K) : Nrm (dOf p y0 y1 y2 y3 s2 s3 z) s2 s3 := ⟨C.e1, C.e2, C.e3, C.T1⟩

/-- the first order: `Lin` with the forcing `g_k` -/
theorem lin_of_realOrd [CharZero K] (g : Geo p) (h : RealOrd p y0 y1 y2 y3 s2 s3 k al be al2 be2) :
    Lin p (rhs1 p.om (qq0 p y0 y1 y2 y3 s2 s3) (qq2 p y0 y1 y2 y3 s2 s3) (qq3 p y0 y1 y2 y3 s2 s3)) (letters p al be) := by
  have hl := lin_of_kin g.good (kin_letters g.good al be) (pa := fun _ => 0) h.A1 h.B1
  have w0 : w3 y0 y1 y2 y3 s2 s3 0 = y0^3 := rfl
  have w1' : w3 y0 y1 y2 y3 s2 s3 1 = y1^3 := rfl
  have w2 : w3 y0 y1 y2 y3 s2 s3 2 = s2*y2^3 := rfl
  have w3' : w3 y0 y1 y2 y3 s2 s3 3 = s3*y3^3 := rfl
  have b0 : -∑ j, p.mm j * (w3 y0 y1 y2 y3 s2 s3 0 - w3 y0 y1 y2 y3 s2 s3 j) = -qq0 p y0 y1 y2 y3 s2 s3 := by
    rw [Fin.sum_univ_four, w0, w1', w2, w3', Pt.mm0, Pt.mm1, Pt.mm2, Pt.mm3]; unfold qq0 ph0; ring
  have b2 : -∑ j, p.mm j * (w3 y0 y1 y2 y3 s2 s3 2 - w3 y0 y1 y2 y3 s2 s3 j) = -qq2 p y0 y1 y2 y3 s2 s3 := by
    rw [Fin.sum_univ_four, w0, w1', w2, w3', Pt.mm0, Pt.mm1, Pt.mm2, Pt.mm3]; unfold qq2 ph2; ring
  have b3 : -∑ j, p.mm j * (w3 y0 y1 y2 y3 s2 s3 3 - w3 y0 y1 y2 y3 s2 s3 j) = -qq3 p y0 y1 y2 y3 s2 s3 := by
    rw [Fin.sum_univ_four, w0, w1', w2, w3', Pt.mm0, Pt.mm1, Pt.mm2, Pt.mm3]; unfold qq3 ph3; ring
  simp only [b0, b2, b3] at hl
  have e : (⟨(0 + -qq2 p y0 y1 y2 y3 s2 s3) / 2, (0 + -qq3 p y0 y1 y2 y3 s2 s3) / 2, (0 - -qq2 p y0 y1 y2 y3 s2 s3) / 2, (0 - -qq3 p y0 y1 y2 y3 s2 s3) / 2,
      (0 + -qq0 p y0 y1 y2 y3 s2 s3) / (2 * p.om)⟩ : Rhs K) = rhs1 p.om (qq0 p y0 y1 y2 y3 s2 s3) (qq2 p y0 y1 y2 y3 s2 s3) (qq3 p y0 y1 y2 y3 s2 s3) := by
    unfold rhs1; simp only [zero_add, zero_sub, neg_neg]
  rwa [e] at hl

/-- the first order: `H = 0` with the forcing `g_k` -/
theorem HH_of_realOrd [CharZero K] (g : Geo p) (C : RCls p y0 y1 y2 y3 s2 s3) (h : RealOrd p y0 y1 y2 y3 s2 s3 k al be al2 be2) :
    HH p (letters p al be) (qq0 p y0 y1 y2 y3 s2 s3) (qq2 p y0 y1 y2 y3 s2 s3) (qq3 p y0 y1 y2 y3 s2 s3) = 0 := by
  have ha : p.R * al 0 + al 1 + p.l2 * al 2 + p.l3 * al 3 = 0 := h.a1
  have hH : p.R * (y0^3 * al 0) + y1^3 * al 1 + p.l2 * (s2*y2^3 * al 2) + p.l3 * (s3*y3^3 * al 3) = 0 := h.H1
  have e0 := C.e0; have e1 := C.e1; have e2 := C.e2; have e3 := C.e3; have T1 := C.T1
  refine HH_of_kin g.good (kin_letters g.good al be) (q1 := p.R*(y1^3 - y0^3) + p.l2*(y1^3 - s2*y2^3) + p.l3*(y1^3 - s3*y3^3)) ?_ ?_ ?_
  · unfold qq0 qq2 qq3 ph0 ph2 ph3
    linear_combination (p.R + 1 + p.l2 + p.l3) * hH - (p.R*y0^3 + y1^3 + p.l2*(s2*y2^3) + p.l3*(s3*y3^3)) * ha
  · unfold qq0 qq2 qq3 ph0 ph2 ph3; ring
  · unfold qq0 qq2 qq3 ph0 ph2 ph3
    linear_combination (-(p.R*y0)) * e0 + y1 * e1 + p.l2*(s2*y2) * e2 + p.l3*(s3*y3) * e3 + T1

/-- **N2 + N3 for a `RealOrd`**: the letters `z` of the first order, the letters `s` of the second order, and `T4` -/
theorem near_of_realOrd [CharZero K] (g : Geo p) (hL : p.L ≠ 0) (C : RCls p y0 y1 y2 y3 s2 s3) (h : RealOrd p y0 y1 y2 y3 s2 s3 k al be al2 be2) :
    ∃ z : Un K, Lin p (rhs1 p.om (qq0 p y0 y1 y2 y3 s2 s3) (qq2 p y0 y1 y2 y3 s2 s3) (qq3 p y0 y1 y2 y3 s2 s3)) z ∧
      HH p z (qq0 p y0 y1 y2 y3 s2 s3) (qq2 p y0 y1 y2 y3 s2 s3) (qq3 p y0 y1 y2 y3 s2 s3) = 0 ∧
      ∃ s : N2 K, Near (dOf p y0 y1 y2 y3 s2 s3 z) s ∧ ∀ n c0 : K, k^3 = 2*n → c0 = -(4*p.R*y0*Gam (dOf p y0 y1 y2 y3 s2 s3 z))/p.L^2 →
        c0 + n*(2*p.L*c0 + p.om*e1 (dOf p y0 y1 y2 y3 s2 s3 z)) - 1/2*p.Mp^2*p.om*rb1 (dOf p y0 y1 y2 y3 s2 s3 z)*n*k^2
          - 1/2*p.Mp^4*p.L^2*(p.om/p.S^6)*q8 (dOf p y0 y1 y2 y3 s2 s3 z) s*n^3 = 0 := by
  have F := isFst_dOf (be := be) g C h.g1 h.a1
  refine ⟨letters p al be, lin_of_realOrd g h, HH_of_realOrd g C h, n2Of p al2 be2, near_of_second g (frc_dOf _) F h.A2 h.B2, fun n c0 hn hc => ?_⟩
  exact T4_regular (d := dOf p y0 y1 y2 y3 s2 s3 (letters p al be)) g (frc_dOf _) (nrm_dOf C _) F hL h.b1 h.a2 h.A2 h.B2 hn hc h.T4
end

/-- **N4, the algebra**: a `RealOrd` over ℝ gives real letters `z` of the first order (`Lin` and `HH = 0` with the forcing `g_k = s_k y_k^3`), real letters `s`
of the second order (`Near`), and `T4 = 0` with `n, r > 0`, `r^3 = 2 n` -/
theorem T4_near_real {p : Pt ℝ} {y0 y1 y2 y3 s2 s3 k : ℝ} {al be al2 be2 : Fin 4 → ℝ} (g : Geo p) (hL : p.L ≠ 0) (hk : 0 < k)
    (C : RCls p y0 y1 y2 y3 s2 s3) (h : RealOrd p y0 y1 y2 y3 s2 s3 k al be al2 be2) :
    ∃ z : Un ℝ, Lin p (rhs1 p.om (qq0 p y0 y1 y2 y3 s2 s3) (qq2 p y0 y1 y2 y3 s2 s3) (qq3 p y0 y1 y2 y3 s2 s3)) z ∧
      HH p z (qq0 p y0 y1 y2 y3 s2 s3) (qq2 p y0 y1 y2 y3 s2 s3) (qq3 p y0 y1 y2 y3 s2 s3) = 0 ∧
      ∃ (d : Nd ℝ) (s : N2 ℝ) (n r : ℝ), d = dOf p y0 y1 y2 y3 s2 s3 z ∧ 0 < n ∧ 0 < r ∧ r^3 = 2*n ∧ Near d s ∧
        ∀ c0 : ℝ, c0 = -(4*d.R*d.y0*Gam d)/d.L^2 →
          c0 + n*(2*d.L*c0 + d.om*e1 d) - 1/2*d.M^2*d.om*rb1 d*n*r^2 - 1/2*d.M^4*d.L^2*(d.om/d.S^6)*q8 d s*n^3 = 0 := by
  obtain ⟨z, hl, hh, s, hN, hT⟩ := near_of_realOrd g hL C h
  exact ⟨z, hl, hh, _, s, k^3/2, k, rfl, by positivity, hk, by ring, hN, fun c0 hc => hT (k^3/2) c0 (by ring) hc⟩

end P32N

#print axioms P32N.near_of_realOrd
#print axioms P32N.T4_near_real

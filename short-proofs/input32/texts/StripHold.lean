import PartA8
import StripDefs

set_option autoImplicit false

/-! # StripHold (INPUT 32, the strip): S4, HoldR in the letters (STRIP.md section 7)

`EK4R`, `HoldR`: same text as in C127AsmMinkHold_race31a_v1. -/

namespace P32S

/-- The K4 energy `sum_{k<l} m_k m_l P_kl`. -/
def EK4R (m : Fin 4 → ℝ) (P : Fin 4 → Fin 4 → ℝ) : ℝ :=
  m 0 * m 1 * P 0 1 + m 0 * m 2 * P 0 2 + m 0 * m 3 * P 0 3 + m 1 * m 2 * P 1 2 + m 1 * m 3 * P 1 3 + m 2 * m 3 * P 2 3

/-- HolderE at the core: `0 < E_K4` and `R_K4 < 1`. -/
def HoldR (m : Fin 4 → ℝ) (P : Fin 4 → Fin 4 → ℝ) : Prop :=
  0 < EK4R m P ∧
    (m 0 * m 1 + m 0 * m 2 + m 0 * m 3 + m 1 * m 2 + m 1 * m 3 + m 2 * m 3) ^ 3 < (m 0 + m 1 + m 2 + m 3) * EK4R m P ^ 3

/-- `L A^3 < B^3` gives `3 L (A - B) < (1 - L) B`: `A^3 ≥ (3 A - 2 B) B^2`. -/
theorem cube_line {L A B : ℝ} (hL : 0 < L) (hA : 0 < A) (hB : 0 < B) (h : L*A^3 < B^3) : 3*L*(A-B) < (1-L)*B := by
  have h1 : 0 ≤ (A-B)^2*(A+2*B) := mul_nonneg (sq_nonneg _) (by linarith)
  have h2 : (3*A-2*B)*B^2 ≤ A^3 := by linarith
  have h3 : L*((3*A-2*B)*B^2) ≤ L*A^3 := mul_le_mul_of_nonneg_left h2 hL.le
  have h4 : (L*(3*A-2*B))*B^2 < B*B^2 := by
    calc (L*(3*A-2*B))*B^2 = L*((3*A-2*B)*B^2) := by ring
      _ < B^3 := h3.trans_lt h
      _ = B*B^2 := by ring
  have h5 := lt_of_mul_lt_mul_right h4 (sq_nonneg B)
  linarith

section
variable {A B m : Fin 4 → ℝ} {P : Fin 4 → Fin 4 → ℝ} {lam c0 sig : ℝ}
variable {T S c v L R l2 l3 t u x12 x13 x02 x03 J : ℝ}

/-- HoldR in units `m 1 = 1`, `P 0 1 = 1`: `L F^3 < E^3` and `0 < E`, `x23 = 1/((u+v) c)`. -/
theorem hold_units (hm : ∀ k, 0 < m k) (hP : 0 < P 0 1) (hlam : lam = 1 / (m 0 + m 1 + m 2 + m 3)) (hH : HoldR m P)
    (hr : Rel A B m P lam S c v L R l2 l3 t u x12 x13 x02 x03) (hs : Strip T S c v L R l2 l3 t u x12 x13 x02 x03 J)
    {x23 : ℝ} (hx : x23*((u+v)*c) = 1) :
    0 < R - R*l2*x02 + R*l3*x03 + l2*x12 + l3*x13 - l2*l3*x23 ∧
      L*(R + R*l2 + R*l3 + l2 + l3 + l2*l3)^3 < (R - R*l2*x02 + R*l3*x03 + l2*x12 + l3*x13 - l2*l3*x23)^3 := by
  obtain ⟨p, hp⟩ : ∃ p, P 0 1 = p := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, m 1 = n := ⟨_, rfl⟩
  have p0 : 0 < p := by rw [← hp]; exact hP
  have n0 : 0 < n := by rw [← hn]; exact hm 1
  have w0 : 0 < (u+v)*c := mul_pos (add_pos hs.u0 hs.v0) hs.c0
  have hP23 : P 2 3 = -(p*x23) := by
    apply mul_right_cancel₀ w0.ne'
    have := hr.P23
    rw [hp] at this
    linear_combination this + p*hx
  obtain ⟨M, hM⟩ : ∃ M, M = m 0 + m 1 + m 2 + m 3 := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; have := hm 0; have := hm 1; have := hm 2; have := hm 3; positivity
  have hLM : L*p^3*M = 1 := by
    have h1 := hr.hlam
    rw [hp, hlam, ← hM] at h1
    rw [← h1]; exact one_div_mul_cancel M0.ne'
  obtain ⟨E, hE⟩ : ∃ E, E = R - R*l2*x02 + R*l3*x03 + l2*x12 + l3*x13 - l2*l3*x23 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = R + R*l2 + R*l3 + l2 + l3 + l2*l3 := ⟨_, rfl⟩
  have eE : EK4R m P = n^2*p*E := by
    unfold EK4R
    rw [hr.m0, hr.m2, hr.m3, hr.P12, hr.P13, hr.P02, hr.P03, hP23, hp, hn, hE]; ring
  have eF : m 0 * m 1 + m 0 * m 2 + m 0 * m 3 + m 1 * m 2 + m 1 * m 3 + m 2 * m 3 = n^2*F := by
    rw [hr.m0, hr.m2, hr.m3, hn, hF]; ring
  obtain ⟨h1, h2⟩ := hH
  rw [eE] at h1
  rw [eE, eF, ← hM] at h2
  have K1 : 0 < n^2*p := by positivity
  have K2 : 0 < n^6 := by positivity
  have E0 : 0 < E := (mul_pos_iff_of_pos_left K1).mp h1
  have L0 : 0 < L := by linarith [hs.L0]
  have h3 : F^3 < p^3*M*E^3 := by
    have h4 : n^6*F^3 < n^6*(p^3*M*E^3) := by
      calc n^6*F^3 = (n^2*F)^3 := by ring
        _ < M*(n^2*p*E)^3 := h2
        _ = n^6*(p^3*M*E^3) := by ring
    exact lt_of_mul_lt_mul_left h4 K2.le
  rw [← hE, ← hF]
  refine ⟨E0, ?_⟩
  calc L*F^3 < L*(p^3*M*E^3) := mul_lt_mul_of_pos_left h3 L0
    _ = (L*p^3*M)*E^3 := by ring
    _ = E^3 := by rw [hLM, one_mul]

/-- **S4**: HoldR in the letters. -/
theorem hold_cut (hm : ∀ k, 0 < m k) (hP : 0 < P 0 1) (hlam : lam = 1 / (m 0 + m 1 + m 2 + m 3)) (hH : HoldR m P)
    (hr : Rel A B m P lam S c v L R l2 l3 t u x12 x13 x02 x03) (hs : Strip T S c v L R l2 l3 t u x12 x13 x02 x03 J)
    {om ve2 ue3 Ds De : ℝ} (hom : om = (u+v)^2*c^3) (hve : ve2 = v*(x13^3-L)*J) (hue : ue3 = u*(x12^3-L)*J)
    (hDs : Ds = (ve2+ue3)*(R+1)/R + om*ve2*ue3/R)
    (hDe : De = -ve2*x02 + ue3*x03 + (ve2*x12 + ue3*x13)/R - (u+v)*c^2*ve2*ue3/R) :
    3*L*(Ds - De) < (u+v)*(L+x02^3)*(x13^3-L)*J*(1+t)*(1 + om*De) := by
  have r0 : 0 < u + v := add_pos hs.u0 hs.v0
  have w0 : 0 < (u+v)*c := mul_pos r0 hs.c0
  have om0 : 0 < om := by rw [hom]; exact mul_pos (pow_pos r0 2) (pow_pos hs.c0 3)
  have L0 : 0 < L := by linarith [hs.L0]
  have R0 : 0 < R := by linarith [hs.R0]
  have Rne := R0.ne'
  obtain ⟨x23, hx⟩ : ∃ x23, x23*((u+v)*c) = 1 := ⟨1/((u+v)*c), one_div_mul_cancel w0.ne'⟩
  obtain ⟨h1, h2⟩ := hold_units hm hP hlam hH hr hs hx
  have hl2 : l2 = om*ve2 := by rw [hom, hve]; exact hs.hl2
  have hl3 : l3 = om*ue3 := by rw [hom, hue]; exact hs.hl3
  have ox : om*x23 = (u+v)*c^2 := by rw [hom]; linear_combination ((u+v)*c^2)*hx
  have eF : R + R*l2 + R*l3 + l2 + l3 + l2*l3 = R*(1+om*Ds) := by
    have h3 : R*Ds = (ve2+ue3)*(R+1) + om*ve2*ue3 := by
      rw [hDs]; field_simp <;> ring
    rw [hl2, hl3]; linear_combination (-om)*h3
  have eE : R - R*l2*x02 + R*l3*x03 + l2*x12 + l3*x13 - l2*l3*x23 = R*(1+om*De) := by
    have h3 : R*De = R*(-ve2*x02 + ue3*x03) + (ve2*x12 + ue3*x13) - (u+v)*c^2*ve2*ue3 := by
      rw [hDe]; field_simp <;> ring
    rw [hl2, hl3]; linear_combination (-om)*h3 - (om*ve2*ue3)*ox
  have F0 : 0 < R + R*l2 + R*l3 + l2 + l3 + l2*l3 := by have := hs.l2p; have := hs.l3p; positivity
  rw [eF] at F0 h2
  rw [eE] at h1 h2
  have A0 : 0 < 1+om*Ds := (mul_pos_iff_of_pos_left R0).mp F0
  have B0 : 0 < 1+om*De := (mul_pos_iff_of_pos_left R0).mp h1
  have h4 : L*(1+om*Ds)^3 < (1+om*De)^3 := by
    have h5 : R^3*(L*(1+om*Ds)^3) < R^3*(1+om*De)^3 := by
      calc R^3*(L*(1+om*Ds)^3) = L*(R*(1+om*Ds))^3 := by ring
        _ < (R*(1+om*De))^3 := h2
        _ = R^3*(1+om*De)^3 := by ring
    exact lt_of_mul_lt_mul_left h5 (pow_pos R0 3).le
  have h6 := cube_line L0 A0 B0 h4
  have hL := hs.hL
  rw [← hom] at hL
  rw [hL] at h6
  have h7 : om*(3*L*(Ds-De)) < om*((u+v)*(L+x02^3)*(x13^3-L)*J*(1+t)*(1 + om*De)) := by
    calc om*(3*L*(Ds-De)) = 3*L*((1+om*Ds)-(1+om*De)) := by ring
      _ < om*((u+v)*(L+x02^3)*(x13^3-L)*J*(1+t))*(1+om*De) := h6
      _ = _ := by ring
  exact lt_of_mul_lt_mul_left h7 om0.le

/-- S4 from `Hyp` of part A. -/
theorem hold_cut_hyp (h : P32A.Hyp A B m P lam c0 sig) (hH : HoldR m P)
    (hr : Rel A B m P lam S c v L R l2 l3 t u x12 x13 x02 x03) (hs : Strip T S c v L R l2 l3 t u x12 x13 x02 x03 J)
    {om ve2 ue3 Ds De : ℝ} (hom : om = (u+v)^2*c^3) (hve : ve2 = v*(x13^3-L)*J) (hue : ue3 = u*(x12^3-L)*J)
    (hDs : Ds = (ve2+ue3)*(R+1)/R + om*ve2*ue3/R)
    (hDe : De = -ve2*x02 + ue3*x03 + (ve2*x12 + ue3*x13)/R - (u+v)*c^2*ve2*ue3/R) :
    3*L*(Ds - De) < (u+v)*(L+x02^3)*(x13^3-L)*J*(1+t)*(1 + om*De) :=
  hold_cut h.mpos h.P01 h.hlam hH hr hs hom hve hue hDs hDe

end

end P32S

#print axioms P32S.hold_cut
#print axioms P32S.hold_cut_hyp

import StripDefs

set_option autoImplicit false

/-! # StripNorm (INPUT 32, the strip): from the normal form to the letters (STRIP.md 0 to 3)

`Norm`: section 0, coordinates `a_k b_k` of bodies 2 and 3 from body 1 in units of the gap 0-1, masses in units `m1`,
`x_kl = |P_kl|/P01`, `L = lam/P01^3`, the rows (N2), the size bounds (N3) and the area type (N4).
`strip_of_norm`: the letters of section 1, the equations of section 2, the box of section 3. -/

namespace P32S

/-- the normal form (N1) to (N4) -/
structure Norm (a2 a3 b2 b3 x12 x13 x02 x03 x23 L R l2 l3 : ℝ) : Prop where
  a20 : 0 < a2
  a23 : a2 < a3
  b20 : 0 < b2
  b23 : b2 < b3
  x12p : 0 < x12
  x13p : 0 < x13
  x02p : 0 < x02
  x03p : 0 < x03
  x23p : 0 < x23
  q12 : x12^2*(a2*b2) = 1
  q13 : x13^2*(a3*b3) = 1
  q02 : x02^2*((1+a2)*(1+b2)) = 1
  q03 : x03^2*((1+a3)*(1+b3)) = 1
  q23 : x23^2*((a3-a2)*(b3-b2)) = 1
  rA1 : R*(1-L) - l2*(x12^3-L)*a2 - l3*(x13^3-L)*a3 = 0
  rA2 : -(R*(L+x02^3)*(1+a2)) + (x12^3-L)*a2 + l3*(x23^3+L)*(a3-a2) = 0
  rB2 : -(R*(L+x02^3)*(1+b2)) + (x12^3-L)*b2 + l3*(x23^3+L)*(b3-b2) = 0
  rA3 : -(R*(L-x03^3)*(1+a3)) + (x13^3-L)*a3 - l2*(x23^3+L)*(a3-a2) = 0
  rB3 : -(R*(L-x03^3)*(1+b3)) + (x13^3-L)*b3 - l2*(x23^3+L)*(b3-b2) = 0
  L0  : 998/1000 ≤ L
  L1  : L < 1
  R0  : 998/1000 ≤ R
  R1  : R ≤ 1003/1000
  l2p : 0 < l2
  l3p : 0 < l3
  l2le : l2 ≤ R/1000
  l3le : l3 ≤ R/1000
  h12 : (617/1000)^2 ≤ a2*b2
  h13 : a3*b3 ≤ (7/10)^2
  sgn : (0 < a3-b3 ∧ 0 < b2-a2) ∨ (a3-b3 < 0 ∧ b2-a2 < 0)

/-- the slope: `c = sqrt (1-S^2)`, `T = S/(1+c)` -/
theorem slope {S : ℝ} (h0 : -1 < S) (h1 : S < 1) :
    ∃ T c : ℝ, (1+T^2)*S = 2*T ∧ (1+T^2)*c = 1-T^2 ∧ S^2+c^2 = 1 ∧ |T| < 1 ∧ 0 < c := by
  have hS : 0 < 1 - S^2 := by nlinarith
  obtain ⟨c, hc⟩ : ∃ c, c = √(1-S^2) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; exact Real.sqrt_pos.mpr hS
  have c2 : c^2 = 1 - S^2 := by rw [hc]; exact Real.sq_sqrt hS.le
  have hc1 : 0 < 1 + c := by linarith
  have hT : S/(1+c)*(1+c) = S := div_mul_cancel₀ _ hc1.ne'
  obtain ⟨T, hTe⟩ : ∃ T, T = S/(1+c) := ⟨_, rfl⟩
  rw [← hTe] at hT
  have hT2 : T^2*(1+c) = 1 - c := by
    have h3 : (1+c)*(T^2*(1+c)) = (1+c)*(1-c) := by
      calc (1+c)*(T^2*(1+c)) = (T*(1+c))^2 := by ring
        _ = S^2 := by rw [hT]
        _ = (1+c)*(1-c) := by linear_combination c2
    exact mul_left_cancel₀ hc1.ne' h3
  refine ⟨T, c, ?_, ?_, by linarith, ?_, c0⟩
  · linear_combination (-(1+T^2))*hT + T*hT2
  · linear_combination hT2
  · rw [abs_lt]
    constructor
    · by_contra hh
      push Not at hh
      have := mul_le_mul_of_nonneg_right hh hc1.le
      linarith
    · by_contra hh
      push Not at hh
      have := mul_le_mul_of_nonneg_right hh hc1.le
      linarith

/-- section 1: the letters `S u v t` of the four coordinates -/
theorem letters {a2 a3 b2 b3 : ℝ} (ha : a2 < a3) (hb : b2 < b3)
    (hsgn : (0 < a3-b3 ∧ 0 < b2-a2) ∨ (a3-b3 < 0 ∧ b2-a2 < 0)) :
    ∃ S v t u : ℝ, -1 < S ∧ S < 1 ∧ S ≠ 0 ∧ 0 < v ∧ 0 < u ∧ a2 = t - u*(1+S) ∧ b2 = t - u*(1-S) ∧
      a3 = t + v*(1+S) ∧ b3 = t + v*(1-S) := by
  obtain ⟨p, hp⟩ : ∃ p, p = a3 - a2 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = b3 - b2 := ⟨_, rfl⟩
  have p0 : 0 < p := by linarith
  have q0 : 0 < q := by linarith
  have pq : 0 < p + q := by linarith
  obtain ⟨S, hS⟩ : ∃ S, S = (p-q)/(p+q) := ⟨_, rfl⟩
  have eS : S*(p+q) = p - q := by rw [hS]; exact div_mul_cancel₀ _ pq.ne'
  have S0 : -1 < S := by rw [hS, lt_div_iff₀ pq]; linarith
  have S1 : S < 1 := by rw [hS, div_lt_one pq]; linarith
  -- p - q = (a3-b3) + (b2-a2)
  have hpq : p - q = (a3-b3) + (b2-a2) := by rw [hp, hq]; ring
  have key : S ≠ 0 ∧ 0 < (a3-b3)/(2*S) ∧ 0 < (b2-a2)/(2*S) := by
    rcases hsgn with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : 0 < S := by rw [hS]; exact div_pos (by linarith) pq
      exact ⟨this.ne', div_pos h1 (by linarith), div_pos h2 (by linarith)⟩
    · have : S < 0 := by rw [hS]; exact div_neg_of_neg_of_pos (by linarith) pq
      exact ⟨this.ne, div_pos_of_neg_of_neg h1 (by linarith), div_pos_of_neg_of_neg h2 (by linarith)⟩
  obtain ⟨Sne, v0, u0⟩ := key
  have S2 : 2*S ≠ 0 := mul_ne_zero two_ne_zero Sne
  obtain ⟨v, hv⟩ : ∃ v, v = (a3-b3)/(2*S) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = (b2-a2)/(2*S) := ⟨_, rfl⟩
  have ev : v*(2*S) = a3 - b3 := by rw [hv]; exact div_mul_cancel₀ _ S2
  have eu : u*(2*S) = b2 - a2 := by rw [hu]; exact div_mul_cancel₀ _ S2
  have euv : 2*(u+v) = p + q := by
    have h1 : (2*(u+v))*S = (p+q)*S := by linear_combination ev + eu - eS - hpq
    exact mul_right_cancel₀ Sne h1
  refine ⟨S, v, a2 + u*(1+S), u, S0, S1, Sne, by rw [hv]; exact v0, by rw [hu]; exact u0, by ring, ?_, ?_, ?_⟩
  · linear_combination -eu
  · linear_combination (-(1/2)*(1+S))*euv - (1/2)*eS - hp
  · linear_combination (-(1/2)*(1-S))*euv + (1/2)*eS - eu - hq

/-- section 3: the box -/
theorem box3 {S c u v t : ℝ} (sc : S^2+c^2 = 1) (c0 : 0 < c) (u0 : 0 < u) (v0 : 0 < v) (a2p : 0 < t - u*(1+S))
    (b2p : 0 < t - u*(1-S)) (h12 : (617/1000)^2 ≤ (t - u*(1+S))*(t - u*(1-S)))
    (h13 : (t + v*(1+S))*(t + v*(1-S)) ≤ (7/10)^2) :
    617/1000 ≤ t ∧ t ≤ 7/10 ∧ v ≤ 886/10000 ∧ (u+v)*c ≤ 83/1000 := by
  have htu : 0 < t - u := by linarith
  have t0 : 0 < t := by linarith
  have c1 : c ≤ 1 := by
    by_contra hh
    push Not at hh
    nlinarith [sq_nonneg S]
  have e12 : (t - u*(1+S))*(t - u*(1-S)) = t^2 - 2*(t*u) + (u*c)^2 := by linear_combination (-(u^2))*sc
  have e13 : (t + v*(1+S))*(t + v*(1-S)) = t^2 + 2*(t*v) + (v*c)^2 := by linear_combination (-(v^2))*sc
  rw [e12] at h12
  rw [e13] at h13
  have tu : 0 < t*u := mul_pos t0 u0
  have tv : 0 < t*v := mul_pos t0 v0
  have uc : u*c ≤ u := by nlinarith
  have uc0 : 0 < u*c := mul_pos u0 c0
  have vc0 : 0 < v*c := mul_pos v0 c0
  have g1 : 617/1000 ≤ t - u*c := by
    refine (pow_le_pow_iff_left₀ (by norm_num) (by linarith) two_ne_zero).mp ?_
    have h1 : t*(u*c) ≤ t*u := mul_le_mul_of_nonneg_left uc t0.le
    calc (617/1000)^2 ≤ t^2 - 2*(t*u) + (u*c)^2 := h12
      _ ≤ t^2 - 2*(t*(u*c)) + (u*c)^2 := by linarith
      _ = (t-u*c)^2 := by ring
  have g2 : t + v*c ≤ 7/10 := by
    refine (pow_le_pow_iff_left₀ (by linarith) (by norm_num) two_ne_zero).mp ?_
    have h1 : t*(v*c) ≤ t*v := by
      have : v*c ≤ v := by nlinarith
      exact mul_le_mul_of_nonneg_left this t0.le
    calc (t+v*c)^2 = t^2 + 2*(t*(v*c)) + (v*c)^2 := by ring
      _ ≤ t^2 + 2*(t*v) + (v*c)^2 := by linarith
      _ ≤ (7/10)^2 := h13
  have g3 : 617/1000 ≤ t := by linarith
  refine ⟨g3, by linarith, ?_, by linarith⟩
  have h1 : (617/1000)^2 ≤ t^2 := pow_le_pow_left₀ (by norm_num) g3 2
  have h2 : 617/1000*v ≤ t*v := mul_le_mul_of_nonneg_right g3 v0.le
  have h3 : 0 ≤ (v*c)^2 := sq_nonneg _
  have h4 : (617/1000:ℝ)^2 = 380689/1000000 := by norm_num
  have h5 : (7/10:ℝ)^2 = 49/100 := by norm_num
  rw [h4] at h1
  rw [h5] at h13
  linarith

section
variable {a2 a3 b2 b3 x12 x13 x02 x03 x23 L R l2 l3 : ℝ}

/-- **Sections 1 to 3**: the normal form gives the strip. -/
theorem strip_of_norm (h : Norm a2 a3 b2 b3 x12 x13 x02 x03 x23 L R l2 l3) :
    ∃ T S c v t u J : ℝ, Strip T S c v L R l2 l3 t u x12 x13 x02 x03 J ∧ a2 = t - u*(1+S) ∧ b2 = t - u*(1-S) ∧
      a3 = t + v*(1+S) ∧ b3 = t + v*(1-S) ∧ x23*((u+v)*c) = 1 := by
  obtain ⟨S, v, t, u, S0, S1, Sne, v0, u0, ea2, eb2, ea3, eb3⟩ := letters h.a23 h.b23 h.sgn
  obtain ⟨T, c, hTS, hTc, sc, T1, c0⟩ := slope S0 S1
  subst ea2 eb2 ea3 eb3
  have a2p := h.a20
  have b2p := h.b20
  have h12 := h.h12
  have h13 := h.h13
  have q12 := h.q12
  have q13 := h.q13
  have q02 := h.q02
  have q03 := h.q03
  have q23 := h.q23
  have rA1 := h.rA1
  have rA2 := h.rA2
  have rB2 := h.rB2
  have rA3 := h.rA3
  have rB3 := h.rB3
  obtain ⟨t0, t1, v1, w1⟩ := box3 sc c0 u0 v0 a2p b2p h12 h13
  have L0 := h.L0
  have Lp : 0 < L := by linarith
  have R0 := h.R0
  have Rp : 0 < R := by linarith
  have tp : 0 < 1 + t := by linarith
  have r0 : 0 < u + v := add_pos u0 v0
  have w0 : 0 < (u+v)*c := mul_pos r0 c0
  have S2 : 2*S ≠ 0 := mul_ne_zero two_ne_zero Sne
  -- x23 w = 1
  have ex : x23*((u+v)*c) = 1 := by
    have h1 : (x23*((u+v)*c))^2 = 1^2 := by linear_combination q23 + x23^2*(u+v)^2*sc
    exact (pow_left_inj₀ (mul_pos h.x23p w0).le zero_le_one two_ne_zero).mp h1
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = x23^3 + L := ⟨_, rfl⟩
  rw [← hZ] at rA2 rB2 rA3 rB3
  have eZ : Z*((u+v)^3*c^3) = 1 + L*((u+v)^3*c^3) := by
    have h1 : x23^3*((u+v)^3*c^3) = 1 := by
      calc x23^3*((u+v)^3*c^3) = (x23*((u+v)*c))^3 := by ring
        _ = 1 := by rw [ex, one_pow]
    rw [hZ]; linear_combination h1
  -- the equations E1, E2 and M2, M3
  have E1 : t*(x12^3 - L) = (1+t)*R*(L + x02^3) := by
    apply mul_left_cancel₀ S2
    linear_combination (1+S)*rB2 - (1-S)*rA2
  have E2 : t*(x13^3 - L) = (1+t)*R*(L - x03^3) := by
    apply mul_left_cancel₀ S2
    linear_combination (1+S)*rB3 - (1-S)*rA3
  have M3 : l3*Z*(u+v)*(1+t) = u*(x12^3-L) := by
    apply mul_left_cancel₀ S2
    linear_combination (1+t)*rA2 - (1+t)*rB2 + (2*S*u)*E1
  have M2 : l2*Z*(u+v)*(1+t) = v*(x13^3-L) := by
    apply mul_left_cancel₀ S2
    linear_combination (-(1+t))*rA3 + (1+t)*rB3 + (2*S*v)*E2
  -- J
  have eJ0 : 0 < 1 + L*((u+v)^3*c^3) := by positivity
  obtain ⟨J, hJe⟩ : ∃ J, J = 1/((1+t)*(1 + L*((u+v)^3*c^3))) := ⟨_, rfl⟩
  have hJ : J*(1+t)*(1 + L*((u+v)^3*c^3)) = 1 := by
    rw [mul_assoc, hJe]; exact one_div_mul_cancel (mul_pos tp eJ0).ne'
  have hl2 : l2 = (u+v)^2*c^3*(v*(x13^3-L)*J) := by
    linear_combination (-l2)*hJ + ((u+v)^2*c^3*J)*M2 - (l2*J*(1+t))*eZ
  have hl3 : l3 = (u+v)^2*c^3*(u*(x12^3-L)*J) := by
    linear_combination (-l3)*hJ + ((u+v)^2*c^3*J)*M3 - (l3*J*(1+t))*eZ
  have hL : 1 - L = (u+v)^2*c^3*((u+v)*(L+x02^3)*(x13^3-L)*J*(1+t)) := by
    apply mul_left_cancel₀ Rp.ne'
    linear_combination rA1 + ((x12^3-L)*(t - u*(1+S)))*hl2 + ((x13^3-L)*(t + v*(1+S)))*hl3 +
      ((u+v)^2*c^3*J*(u+v)*(x13^3-L))*E1
  refine ⟨T, S, c, v, t, u, J, ⟨⟨E1, E2, ?_, ?_, ?_, ?_⟩, hTS, hTc, sc, T1, Sne, c0, v0, v1, u0, t0, t1, w1, h.x12p, h.x13p,
    h.x02p, h.x03p, L0, h.L1, R0, h.R1, a2p, b2p, hJ, hl2, hl3, hL, h.l2p, h.l3p, h.l2le, h.l3le⟩, rfl, rfl, rfl, rfl, ex⟩
  · linear_combination q12
  · linear_combination q13
  · linear_combination q02
  · linear_combination q03

end

end P32S

#print axioms P32S.strip_of_norm

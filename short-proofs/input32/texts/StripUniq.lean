import StripDefs

set_option autoImplicit false

/-! # StripUniq (INPUT 32, the strip): S2, the positions are unique for given `S`, `v`, `L`, `R`

STRIP.md section 6.  `E2` minus its right side falls strictly in `t` (`fall`), then `E1` rises strictly in `u`. -/

namespace P32S

/-- `x^2 q = 1`, `q = (τ+v)^2 - (v S)^2`: `τ x^3` falls strictly in `τ`. -/
theorem fall {τ τ' v S x x' : ℝ} (h0 : 0 < τ) (hlt : τ < τ') (hv : 0 ≤ v) (hS : S^2 ≤ 1) (hvτ : v ≤ τ) (hx : 0 < x)
    (hx' : 0 < x') (h : x^2*((τ+v)^2 - (v*S)^2) = 1) (h' : x'^2*((τ'+v)^2 - (v*S)^2) = 1) : τ'*x'^3 < τ*x^3 := by
  have h0' : 0 < τ' := h0.trans hlt
  obtain ⟨K, hK⟩ : ∃ K, K = v^2*(1-S^2) := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; exact mul_nonneg (sq_nonneg v) (by linarith)
  have K1 : K ≤ τ^2 := by
    calc K = v^2*(1-S^2) := hK
      _ ≤ v^2*1 := mul_le_mul_of_nonneg_left (by linarith [sq_nonneg S]) (sq_nonneg v)
      _ = v^2 := mul_one _
      _ ≤ τ^2 := pow_le_pow_left₀ hv hvτ 2
  obtain ⟨p, hp⟩ : ∃ p, p = τ^2 + 2*τ*v + K := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p', p' = τ'^2 + 2*τ'*v + K := ⟨_, rfl⟩
  have e : x^2*p = 1 := by rw [← h, hp, hK]; ring
  have e' : x'^2*p' = 1 := by rw [← h', hp', hK]; ring
  have p0 : 0 < p := by rw [hp]; positivity
  have p0' : 0 < p' := by rw [hp']; positivity
  have hpp : p < p' := by
    have h1 : τ^2 < τ'^2 := pow_lt_pow_left₀ hlt h0.le two_ne_zero
    have h2 : τ*v ≤ τ'*v := mul_le_mul_of_nonneg_right hlt.le hv
    rw [hp, hp']; linarith
  have h1 : τ'*p ≤ τ*p' := by
    have h2 : 0 ≤ (τ'-τ)*(τ*τ' - K) := by
      apply mul_nonneg (by linarith)
      have : τ^2 ≤ τ*τ' := by rw [sq]; exact mul_le_mul_of_nonneg_left hlt.le h0.le
      linarith
    rw [hp, hp']; linarith
  have h2 : τ'*x'^2 ≤ τ*x^2 := by
    have h3 : (p*p')*(τ'*x'^2) ≤ (p*p')*(τ*x^2) := by
      calc (p*p')*(τ'*x'^2) = (τ'*p)*(x'^2*p') := by ring
        _ = τ'*p := by rw [e', mul_one]
        _ ≤ τ*p' := h1
        _ = (τ*p')*(x^2*p) := by rw [e, mul_one]
        _ = (p*p')*(τ*x^2) := by ring
    exact le_of_mul_le_mul_left h3 (mul_pos p0 p0')
  have h4 : x'^2 < x^2 := by
    have h3 : (p*p')*x'^2 < (p*p')*x^2 := by
      calc (p*p')*x'^2 = p*(x'^2*p') := by ring
        _ = p := by rw [e', mul_one]
        _ < p' := hpp
        _ = p'*(x^2*p) := by rw [e, mul_one]
        _ = (p*p')*x^2 := by ring
    exact lt_of_mul_lt_mul_left h3 (mul_pos p0 p0').le
  have h5 : x' < x := lt_of_pow_lt_pow_left₀ 2 hx.le h4
  calc τ'*x'^3 = (τ'*x'^2)*x' := by ring
    _ ≤ (τ*x^2)*x' := mul_le_mul_of_nonneg_right h2 hx'.le
    _ < (τ*x^2)*x := mul_lt_mul_of_pos_left h5 (by positivity)
    _ = τ*x^3 := by ring

/-- `x^2 q = 1 = x'^2 q'`, `q' ≤ q`: `x ≤ x'` and `x'^3 - x^3` lies between `(3/2) x^5 (q-q')` and `(3/2) x'^5 (q-q')`. -/
theorem cube_diff {x x' q q' : ℝ} (hx : 0 < x) (hx' : 0 < x') (h : x^2*q = 1) (h' : x'^2*q' = 1) (hq : q' ≤ q) :
    3/2*x^5*(q-q') ≤ x'^3 - x^3 ∧ x'^3 - x^3 ≤ 3/2*x'^5*(q-q') := by
  have key : x'^2 - x^2 = x^2*x'^2*(q-q') := by linear_combination x^2*h' - x'^2*h
  have hd : 0 ≤ q - q' := by linarith
  have h1 : x^2 ≤ x'^2 := by
    have : 0 ≤ x^2*x'^2*(q-q') := mul_nonneg (by positivity) hd
    linarith
  have h2 : x ≤ x' := (pow_le_pow_iff_left₀ hx.le hx'.le two_ne_zero).mp h1
  constructor
  · have h3 : 0 ≤ (x'-x)^2*(x'+x/2) := mul_nonneg (sq_nonneg _) (by positivity)
    have h4 : 3/2*x*(x'^2-x^2) ≤ x'^3 - x^3 := by linarith
    calc 3/2*x^5*(q-q') = 3/2*x*(x^2*x^2*(q-q')) := by ring
      _ ≤ 3/2*x*(x^2*x'^2*(q-q')) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ hd
          exact mul_le_mul_of_nonneg_left h1 (sq_nonneg x)
      _ = 3/2*x*(x'^2-x^2) := by rw [key]
      _ ≤ _ := h4
  · have h3 : 0 ≤ (x'-x)^2*(x'/2+x) := mul_nonneg (sq_nonneg _) (by positivity)
    have h4 : x'^3 - x^3 ≤ 3/2*x'*(x'^2-x^2) := by linarith
    calc x'^3 - x^3 ≤ 3/2*x'*(x'^2-x^2) := h4
      _ = 3/2*x'*(x^2*x'^2*(q-q')) := by rw [key]
      _ ≤ 3/2*x'*(x'^2*x'^2*(q-q')) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ hd
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg x')
      _ = 3/2*x'^5*(q-q') := by ring

section
variable {S c v L R t u x12 x13 x02 x03 t' u' x12' x13' x02' x03' : ℝ}

/-- `t < t'` is impossible (`E2`). -/
theorem no_t_lt (h : Pos S c v L R t u x12 x13 x02 x03) (h' : Pos S c v L R t' u' x12' x13' x02' x03')
    (hS : S^2 ≤ 1) (hv0 : 0 ≤ v) (hvt : v ≤ t) (hL : 0 ≤ L) (hR : 0 ≤ R) (ht : 0 < t)
    (p13 : 0 < x13) (p03 : 0 < x03) (p13' : 0 < x13') (p03' : 0 < x03') (hlt : t < t') : False := by
  have f1 := fall ht hlt hv0 hS hvt p13 p13' h.q13 h'.q13
  have f2 := fall (τ := 1+t) (τ' := 1+t') (by linarith) (by linarith) hv0 hS (by linarith) p03 p03'
    (by linear_combination h.q03) (by linear_combination h'.q03)
  have e := h.E2
  have e' := h'.E2
  have g1 := mul_le_mul_of_nonneg_left f2.le hR
  have g2 : 0 ≤ L*((t'-t) + R*(t'-t)) :=
    mul_nonneg hL (add_nonneg (by linarith) (mul_nonneg hR (by linarith)))
  linarith

/-- `u < u'` is impossible at the same `t` (`E1`). -/
theorem no_u_lt (h : Pos S c v L R t u x12 x13 x02 x03) (h' : Pos S c v L R t u' x12' x13' x02' x03')
    (hS : S^2 ≤ 1) (hR0 : 0 ≤ R) (hR1 : R ≤ 101/100) (ht0 : 59/100 ≤ t) (ht1 : t ≤ 71/100)
    (hu0 : -3/100 ≤ u) (hu1' : u' ≤ 1/10) (p12 : 0 < x12) (p02 : 0 < x02) (p12' : 0 < x12') (p02' : 0 < x02')
    (hlt : u < u') : False := by
  obtain ⟨K, hK⟩ : ∃ K, K = 1-S^2 := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; linarith
  have K1 : K ≤ 1 := by rw [hK]; linarith [sq_nonneg S]
  have hd : 0 < u' - u := by linarith
  have q12 := h.q12
  have q12' := h'.q12
  have q02 := h.q02
  have q02' := h'.q02
  -- differences of the q
  have d12 : ((t-u)^2 - (u*S)^2) - ((t-u')^2 - (u'*S)^2) = (u'-u)*(2*t - (u+u')*K) := by rw [hK]; ring
  have d02 : ((1+(t-u))^2 - (u*S)^2) - ((1+(t-u'))^2 - (u'*S)^2) = (u'-u)*(2*(1+t) - (u+u')*K) := by rw [hK]; ring
  have w1 : (u+u')*K ≤ 2/10 := by
    rcases le_or_gt 0 (u+u') with hh | hh
    · calc (u+u')*K ≤ (u+u')*1 := mul_le_mul_of_nonneg_left K1 hh
        _ ≤ 2/10 := by linarith
    · have := mul_nonneg (neg_nonneg.mpr hh.le) K0
      linarith
  have w2 : -(6/100) ≤ (u+u')*K := by
    rcases le_or_gt 0 (u+u') with hh | hh
    · have := mul_nonneg hh K0
      linarith
    · have : (-(u+u'))*K ≤ (-(u+u'))*1 := mul_le_mul_of_nonneg_left K1 (by linarith)
      linarith
  have a12 : (u'-u)*(98/100) ≤ ((t-u)^2 - (u*S)^2) - ((t-u')^2 - (u'*S)^2) := by
    rw [d12]; exact mul_le_mul_of_nonneg_left (by linarith) hd.le
  have a02 : ((1+(t-u))^2 - (u*S)^2) - ((1+(t-u'))^2 - (u'*S)^2) ≤ (u'-u)*(348/100) := by
    rw [d02]; exact mul_le_mul_of_nonneg_left (by linarith) hd.le
  have a02' : 0 ≤ ((1+(t-u))^2 - (u*S)^2) - ((1+(t-u'))^2 - (u'*S)^2) := by
    rw [d02]; exact mul_nonneg hd.le (by linarith)
  have b12 := (cube_diff p12 p12' q12 q12' (by linarith)).1
  have b02 := (cube_diff p02 p02' q02 q02' (by linarith)).2
  -- size of x12 and x02'
  have s12 : 27/20 ≤ x12 := by
    by_contra hc
    push Not at hc
    have h1 : (t-u)^2 - (u*S)^2 ≤ (74/100)^2 := by
      have : (t-u)^2 ≤ (74/100)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      linarith [sq_nonneg (u*S)]
    have h2 : x12^2 ≤ (27/20)^2 := pow_le_pow_left₀ p12.le hc.le 2
    have h3 : x12^2*((t-u)^2 - (u*S)^2) ≤ (27/20)^2*(74/100)^2 := by
      calc x12^2*((t-u)^2 - (u*S)^2) ≤ x12^2*(74/100)^2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ ≤ (27/20)^2*(74/100)^2 := mul_le_mul_of_nonneg_right h2 (by norm_num)
    rw [q12] at h3
    norm_num at h3
  have s02 : x02' ≤ 68/100 := by
    by_contra hc
    push Not at hc
    have h1 : 22/10 ≤ (1+(t-u'))^2 - (u'*S)^2 := by
      have g1 : 22201/10000 ≤ (1+(t-u'))^2 := by
        calc (22201/10000:ℝ) = (149/100)^2 := by norm_num
          _ ≤ (1+(t-u'))^2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
      have g2 : (u'*S)^2 ≤ 1/100 := by
        calc (u'*S)^2 = u'^2*S^2 := by ring
          _ ≤ u'^2*1 := mul_le_mul_of_nonneg_left hS (sq_nonneg _)
          _ = u'^2 := mul_one _
          _ ≤ (1/10)^2 := sq_le_sq' (by linarith) hu1'
          _ = 1/100 := by norm_num
      linarith
    have h2 : (68/100)^2 ≤ x02'^2 := pow_le_pow_left₀ (by norm_num) hc.le 2
    have h3 : (68/100)^2*(22/10) ≤ x02'^2*((1+(t-u'))^2 - (u'*S)^2) :=
      mul_le_mul h2 h1 (by norm_num) (sq_nonneg _)
    rw [q02'] at h3
    norm_num at h3
  have z12 : (27/20)^5 ≤ x12^5 := pow_le_pow_left₀ (by norm_num) s12 5
  have z02 : x02'^5 ≤ (68/100)^5 := pow_le_pow_left₀ p02'.le s02 5
  -- lower bound of t (x12'^3 - x12^3)
  have c12 : 59/100*(3/2*(27/20)^5*((u'-u)*(98/100))) ≤ t*(x12'^3 - x12^3) := by
    have h1 : 3/2*(27/20)^5*((u'-u)*(98/100)) ≤ x12'^3 - x12^3 :=
      le_trans (mul_le_mul (mul_le_mul_of_nonneg_left z12 (by norm_num)) a12 (by positivity) (by positivity)) b12
    exact mul_le_mul ht0 h1 (by positivity) (by linarith)
  have c02 : (1+t)*R*(x02'^3 - x02^3) ≤ 171/100*(101/100)*(3/2*(68/100)^5*((u'-u)*(348/100))) := by
    have h1 : x02'^3 - x02^3 ≤ 3/2*(68/100)^5*((u'-u)*(348/100)) :=
      le_trans b02 (mul_le_mul (mul_le_mul_of_nonneg_left z02 (by norm_num)) a02 a02' (by positivity))
    have h2 : (1+t)*R ≤ 171/100*(101/100) := mul_le_mul (by linarith) hR1 hR0 (by norm_num)
    have h3 : 0 ≤ (1+t)*R := mul_nonneg (by linarith) hR0
    calc (1+t)*R*(x02'^3 - x02^3) ≤ (1+t)*R*(3/2*(68/100)^5*((u'-u)*(348/100))) := mul_le_mul_of_nonneg_left h1 h3
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)
  have e := h.E1
  have e' := h'.E1
  have e'' : t*(x12'^3 - x12^3) = (1+t)*R*(x02'^3 - x02^3) := by linear_combination e' - e
  rw [e''] at c12
  have h9 := c12.trans c02
  have n1 : (38/10:ℝ) ≤ 59/100*(3/2*(27/20)^5*(98/100)) := by norm_num
  have n2 : 171/100*(101/100)*(3/2*(68/100)^5*(348/100)) ≤ (14/10:ℝ) := by norm_num
  have h10 : 38/10*(u'-u) ≤ 14/10*(u'-u) := by
    calc 38/10*(u'-u) ≤ 59/100*(3/2*(27/20)^5*(98/100))*(u'-u) := mul_le_mul_of_nonneg_right n1 hd.le
      _ = 59/100*(3/2*(27/20)^5*((u'-u)*(98/100))) := by ring
      _ ≤ 171/100*(101/100)*(3/2*(68/100)^5*((u'-u)*(348/100))) := h9
      _ = 171/100*(101/100)*(3/2*(68/100)^5*(348/100))*(u'-u) := by ring
      _ ≤ 14/10*(u'-u) := mul_le_mul_of_nonneg_right n2 hd.le
  linarith

theorem sq_unique {x x' q : ℝ} (hx : 0 < x) (hx' : 0 < x') (h : x^2*q = 1) (h' : x'^2*q = 1) : x = x' := by
  have q0 : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    exact zero_ne_one h
  have h1 : x^2 = x'^2 := mul_right_cancel₀ q0 (h.trans h'.symm)
  exact (pow_left_inj₀ hx.le hx'.le two_ne_zero).mp h1

/-- **S2**: for given `S`, `v`, `L`, `R` the six equations have one solution in the window
`t ∈ [.59, .71]`, `u ∈ [-.03, .1]`, `x > 0`. -/
theorem pos_unique (h : Pos S c v L R t u x12 x13 x02 x03) (h' : Pos S c v L R t' u' x12' x13' x02' x03')
    (sc : S^2 + c^2 = 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 9/100) (hL : 99/100 ≤ L) (hR0 : 99/100 ≤ R) (hR1 : R ≤ 101/100)
    (ht0 : 59/100 ≤ t) (ht1 : t ≤ 71/100) (ht0' : 59/100 ≤ t') (ht1' : t' ≤ 71/100)
    (hu0 : -3/100 ≤ u) (hu1 : u ≤ 1/10) (hu0' : -3/100 ≤ u') (hu1' : u' ≤ 1/10)
    (p12 : 0 < x12) (p13 : 0 < x13) (p02 : 0 < x02) (p03 : 0 < x03)
    (p12' : 0 < x12') (p13' : 0 < x13') (p02' : 0 < x02') (p03' : 0 < x03') :
    t = t' ∧ u = u' ∧ x12 = x12' ∧ x13 = x13' ∧ x02 = x02' ∧ x03 = x03' := by
  have hS : S^2 ≤ 1 := by linarith [sq_nonneg c]
  have et : t = t' := by
    rcases lt_trichotomy t t' with hh | hh | hh
    · exact (no_t_lt h h' hS hv0 (by linarith) (by linarith) (by linarith) (by linarith) p13 p03 p13' p03' hh).elim
    · exact hh
    · exact (no_t_lt h' h hS hv0 (by linarith) (by linarith) (by linarith) (by linarith) p13' p03' p13 p03 hh).elim
  subst et
  have eu : u = u' := by
    rcases lt_trichotomy u u' with hh | hh | hh
    · exact (no_u_lt h h' hS (by linarith) hR1 ht0 ht1 hu0 hu1' p12 p02 p12' p02' hh).elim
    · exact hh
    · exact (no_u_lt h' h hS (by linarith) hR1 ht0 ht1 hu0' hu1 p12' p02' p12 p02 hh).elim
  subst eu
  exact ⟨rfl, rfl, sq_unique p12 p12' h.q12 h'.q12, sq_unique p13 p13' h.q13 h'.q13, sq_unique p02 p02' h.q02 h'.q02,
    sq_unique p03 p03' h.q03 h'.q03⟩

end

end P32S

#print axioms P32S.pos_unique

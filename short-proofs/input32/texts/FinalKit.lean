import StripAct
import StripHold
import RowsMain
import LinAlg

set_option autoImplicit false

/-!
# FinalKit (INPUT 32): the small lemmas of `Final.lean`

`del_eq`: the full proof's `Del` is the one of part A. `u_le`: `u ≤ 7/80` in the strip. `rnh_neg`: HoldR in the form of the tile.
`ph0_eq`, `rhs_glue`: the right side `rhs1` of the first order is the right side `rhsH` of the tile, with the hats.
-/

namespace P32F
open P32T P32L Complex

/-- the full proof's `Del` is the one of part A -/
theorem del_eq (A B : Fin 4 → ℝ) (k : Fin 4) : C127Asm.Del A B k = P32A.Del A B k := by
  fin_cases k
  · show -B 1 * A 2 + B 1 * A 3 + B 2 * A 1 - B 2 * A 3 - B 3 * A 1 + B 3 * A 2 = P32A.Del A B 0
    rw [P32A.Del0]
    ring
  · show B 0 * A 2 - B 0 * A 3 - B 2 * A 0 + B 2 * A 3 + B 3 * A 0 - B 3 * A 2 = P32A.Del A B 1
    rw [P32A.Del1]
    ring
  · show -B 0 * A 1 + B 0 * A 3 + B 1 * A 0 - B 1 * A 3 - B 3 * A 0 + B 3 * A 1 = P32A.Del A B 2
    rw [P32A.Del2]
    ring
  · show B 0 * A 1 - B 0 * A 2 - B 1 * A 0 + B 1 * A 2 + B 2 * A 0 - B 2 * A 1 = P32A.Del A B 3
    rw [P32A.Del3]
    ring

section
variable {T S c v L R l2 l3 t u x12 x13 x02 x03 J : ℝ}

/-- `u ≤ 7/80`: `x02 ≤ 1` bounds `x12` by the first row, so `t - u` from below, so `x02`, and once more. -/
theorem u_le (h : P32S.Strip T S c v L R l2 l3 t u x12 x13 x02 x03 J) : u ≤ 7/80 := by
  obtain ⟨E1, -, q12, -, q02, -⟩ := h.pos
  have t0 := h.t0
  have t1 := h.t1
  have R0 := h.R0
  have R1 := h.R1
  have L0 := h.L0
  have L1 := h.L1
  have p12 := h.x12p
  have p02 := h.x02p
  obtain ⟨w, hw⟩ : ∃ w, w = t - u := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = (t-u)^2 - (u*S)^2 := ⟨_, rfl⟩
  have w0 : 0 < w := by
    have h1 := h.a2p
    have h2 := h.b2p
    rw [hw]
    linarith
  have E0 : 0 < E := by
    have h1 := mul_pos h.a2p h.b2p
    have h2 : (t - u*(1+S))*(t - u*(1-S)) = E := by rw [hE]; ring
    rwa [h2] at h1
  have Ew : E ≤ w^2 := by
    rw [hE, hw]
    linarith [sq_nonneg (u*S)]
  have q1 : x12^2*E = 1 := by rw [hE]; exact q12
  have q2 : x02^2*(1 + 2*w + E) = 1 := by rw [hE, hw]; linear_combination q02
  -- one round: a bound of `x02` gives a bound of `t - u`
  have step : ∀ a b d : ℝ, x02 ≤ a → 0 < b → 1 + 2628863/1000000*(1+a^3) ≤ b^3 → 0 < d → d^2*b^2 ≤ 1 → d^2 ≤ E ∧ d ≤ w := by
    intro a b d ha hb hab hd hdb
    have k0 : 0 < x02^3 := pow_pos p02 3
    have k1 : x02^3 ≤ a^3 := pow_le_pow_left₀ p02.le ha 3
    have k2 : (1+t)*R*(L + x02^3) ≤ (1+t)*(1003/1000)*(1 + a^3) :=
      mul_le_mul (mul_le_mul_of_nonneg_left R1 (by linarith)) (by linarith) (by linarith) (by linarith)
    have k3 : (1+t)*(1003/1000)*(1 + a^3) ≤ t*(2628863/1000000*(1+a^3)) := by
      have h1 : 1 + t ≤ (2621/1000)*t := by linarith
      have h2 : 0 ≤ (1003/1000)*(1+a^3) := by linarith
      have h3 := mul_le_mul_of_nonneg_right h1 h2
      linarith
    have k4 : t*(x12^3 - L) ≤ t*(2628863/1000000*(1+a^3)) := by
      rw [E1]
      exact k2.trans k3
    have k5 := le_of_mul_le_mul_left k4 (by linarith : 0 < t)
    have k6 : x12^3 ≤ b^3 := by linarith
    have k7 : x12 ≤ b := (pow_le_pow_iff_left₀ p12.le hb.le (by norm_num)).mp k6
    have k8 : x12^2 ≤ b^2 := pow_le_pow_left₀ p12.le k7 2
    have k9 : 1 ≤ b^2*E := by
      rw [← q1]
      exact mul_le_mul_of_nonneg_right k8 E0.le
    have k10 : d^2 ≤ E := le_of_mul_le_mul_right (by linarith : d^2*b^2 ≤ E*b^2) (pow_pos hb 2)
    exact ⟨k10, (pow_le_pow_iff_left₀ hd.le w0.le two_ne_zero).mp (k10.trans Ew)⟩
  have s0 : x02 ≤ 1 := by
    by_contra hc
    push_neg at hc
    have h1 : 1 < x02^2 := one_lt_pow₀ hc two_ne_zero
    have h2 : 1 < 1 + 2*w + E := by linarith
    have h3 := mul_lt_mul'' h1 h2 zero_le_one zero_le_one
    rw [q2] at h3
    linarith
  obtain ⟨g1, g2⟩ := step 1 (1845/1000) (5419/10000) s0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s1 : x02 ≤ 6486/10000 := by
    by_contra hc
    push_neg at hc
    have h1 : (6486/10000 : ℝ)^2 < x02^2 := pow_lt_pow_left₀ hc (by norm_num) two_ne_zero
    have h2 : (23774/10000 : ℝ) < 1 + 2*w + E := by
      norm_num at g1
      linarith
    have h3 := mul_lt_mul'' h1 h2 (by norm_num) (by norm_num)
    rw [q2] at h3
    norm_num at h3
  obtain ⟨-, g4⟩ := step (6486/10000) (16325/10000) (6125/10000) s1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

/-! ## HoldR in the form of the tile -/

theorem rnh_alg {a02 a13 ve2 ue3 om Ds De : ℝ} (R0 : 0 < R) (hDs : Ds = (ve2+ue3)*(R+1)/R + om*ve2*ue3/R)
    (hDe : De = -ve2*x02 + ue3*x03 + (ve2*x12 + ue3*x13)/R - (u+v)*c^2*ve2*ue3/R)
    (h : 3*L*(Ds - De) < (u+v)*a02*a13*J*(1+t)*(1 + om*De)) :
    3*(L*(((ve2+ue3)*(R+1) + om*(ve2*ue3)) - (R*(ue3*x03 - ve2*x02) + (ve2*x12+ue3*x13) - (u+v)*c^2*(ve2*ue3)))) -
      (u+v)*(1+t)*J*a02*a13*(R + om*(R*(ue3*x03 - ve2*x02) + (ve2*x12+ue3*x13) - (u+v)*c^2*(ve2*ue3))) < 0 := by
  have Rne : R ≠ 0 := R0.ne'
  have e1 : R*Ds = (ve2+ue3)*(R+1) + om*(ve2*ue3) := by
    rw [hDs]
    field_simp <;> ring
  have e2 : R*De = R*(ue3*x03 - ve2*x02) + (ve2*x12+ue3*x13) - (u+v)*c^2*(ve2*ue3) := by
    rw [hDe]
    field_simp <;> ring
  have h1 := mul_lt_mul_of_pos_left h R0
  rw [← e1, ← e2]
  linarith

theorem rnh_neg {A B m : Fin 4 → ℝ} {P : Fin 4 → Fin 4 → ℝ} {lam c0 sig : ℝ} (h : P32A.Hyp A B m P lam c0 sig) (hH : P32S.HoldR m P)
    (hr : P32S.Rel A B m P lam S c v L R l2 l3 t u x12 x13 x02 x03) (hs : P32S.Strip T S c v L R l2 l3 t u x12 x13 x02 x03 J) :
    RNH (ptR S c v L R t u x12 x13 x02 x03 J) < 0 :=
  rnh_alg (L := L) (R := R) (t := t) (u := u) (v := v) (c := c) (J := J) (x02 := x02) (x03 := x03) (x12 := x12) (x13 := x13)
    (a02 := L+x02^3) (a13 := x13^3-L) (ve2 := v*(x13^3-L)*J) (ue3 := u*(x12^3-L)*J) (om := (u+v)^2*c^3) (by linarith [hs.R0]) rfl rfl
    (P32S.hold_cut_hyp h hH hr hs rfl rfl rfl rfl rfl)

/-! ## The right side with the hats -/

theorem rhs_glue {om h0 : ℂ} (q2 q3 : ℂ) (h : om ≠ 0) : rhs1 om (om*h0) q2 q3 = rhsH q2 q3 h0 := by
  have e : -(om*h0)/(2*om) = -h0/2 := by field_simp
  unfold rhs1 rhsH
  rw [e]

/-- `om (ph_0/om) = ph_0` in letters: `y0h, y1h, mh, e2, e3` are the hats of `y0, y1, mu, l2, l3`. -/
theorem ph0_alg {om mu y0 y1 y0h y1h mh e2 e3 l2 l3 f2 f3 : ℂ} (h0 : om*y0h = y0 - 1) (h1 : om*y1h = y1 - 1) (hm : om*mh = mu - 1)
    (h2 : om*e2 = l2) (h3 : om*e3 = l3) :
    om*((mu + I)*(1 + y0 + y0^2)*y0h - (1 + I*mu)*(1 + y1 + y1^2)*y1h + (1 - I)*mh + e2*(f0 I mu y0 - f2) + e3*(f0 I mu y0 - f3)) =
      ph0 l2 l3 (f0 I mu y0) (f1 I mu y1) f2 f3 := by
  simp only [ph0, f0, f1]
  linear_combination ((mu + I)*(1 + y0 + y0^2))*h0 - ((1 + I*mu)*(1 + y1 + y1^2))*h1 + (1 - I)*hm + ((mu + I)*y0^3 - f2)*h2 +
    ((mu + I)*y0^3 - f3)*h3
end

end P32F

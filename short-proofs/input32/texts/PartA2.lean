import PartA0

set_option autoImplicit false

/-! # PartA2 (INPUT 32, part A): the reduced system in `r = d12/d01`, `s = d13/d01`, `t = d01^3` and its numbers

`Red`: what steps 0 to 7 leave (units `m 0 = 1`, `lam = 1`): `zeta = (E-1)/(X-1)`, `eta = (E-1)/(Y-1)`, mass ratios `μ1 μ2 μ3`,
T1 terms `p1 p2 p3` (first inequality) and `q` (second inequality).
Steps 8 to 10: `Red` forces `.617 ≤ r`, `s ≤ .7`, `.9984 ≤ t < 1`, `.997 ≤ μ1 ≤ 1.002`, `μ2, μ3 ≤ .001`. -/

namespace P32A

/-- The reduced system of part A. -/
structure Red (r s t ζ η μ1 μ2 μ3 p1 p2 p3 q : ℝ) : Prop where
  r0 : 0 < r
  rs : r < s
  s1 : s < 1
  t0 : 0 < t
  t1 : t < 1
  z0 : 0 < ζ
  ze : ζ ≤ η
  e1 : η < 1
  m1 : 0 < μ1
  m2 : 0 < μ2
  m3 : 0 < μ3
  third : (1+r)^3*t*(s^3-r^3) ≤ s^3 + r^3 - 2*t*r^3*s^3
  zeq : ζ*(1-t*r^3) = (1-t)*r^3
  zle : ζ ≤ (s-r)^3
  eeq : η*(1-t*s^3) = (1-t)*s^3
  ele : η*((1+r)^3*(1+(s-r)^3)) ≤ (s-r)^3*(1+(1+r)^3)
  mu1 : μ1*((1-r^3)*(1+r)^2) ≤ r^2*(1+(1+r)^3)
  mu2 : μ2*r ≤ ζ
  mu3 : μ3*s ≤ η
  p1n : 0 ≤ p1
  p2n : 0 ≤ p2
  p3n : 0 ≤ p3
  T1a : 1 ≤ p1 + p2 + p3
  p1le : p1^2*(1-η) ≤ μ1^2*(μ1+μ2+μ3+η)
  p2le : p2^2*r^3 ≤ ζ^2
  p3le : p3^2*s^3 ≤ η^2
  qn : 0 ≤ q
  T1b : μ1 ≤ q + μ2 + μ3
  qle : q^2*μ1 ≤ 1
  hs : s^2*((1+s)^3*t - 1) ≤ μ1*(1+s)^2*(1-t*s^3)

/-! ## small tools -/

theorem cube_ratio {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    a^3*(1+b^3)^2 ≤ b^3*(1+a^3)^2 := by
  have h1 : a^3 ≤ b^3 := pow_le_pow_left₀ ha hab 3
  have h2 : a^3 ≤ 1 := pow_le_one₀ ha (hab.trans hb)
  have h3 : b^3 ≤ 1 := pow_le_one₀ (ha.trans hab) hb
  have h4 : 0 ≤ a^3 := pow_nonneg ha 3
  have h5 : a^3*b^3 ≤ 1 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h5)]

theorem sq_ratio {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    a^2*(1+b^3) ≤ b^2*(1+a^3) := by
  have hb0 : 0 ≤ b := ha.trans hab
  have h1 : a^2*b^2 ≤ b := by
    have : a^2 ≤ 1 := pow_le_one₀ ha (hab.trans hb)
    have : b^2 ≤ b := by nlinarith
    nlinarith [sq_nonneg a, sq_nonneg b]
  have h2 : 0 ≤ (b-a)*(b + a - a^2*b^2) := mul_nonneg (sub_nonneg.mpr hab) (by linarith)
  nlinarith

/-- step 5: `eta s^(-3/2) ≤ k`, in the form `p ≤ k` for `p^2 s^3 ≤ eta^2`. -/
theorem p3_le_k {a b s g η p : ℝ} (ha : 0 < a) (hab : a ≤ s*b) (hb0 : 0 < b) (hb : b ≤ 1) (hs0 : 0 < s) (hs : s ≤ 1)
    (hg : 0 < g) (hη0 : 0 ≤ η) (hη : η*(g*(1+a^3)) ≤ a^3*(1+g)) (hp : 0 ≤ p) (hp2 : p^2*s^3 ≤ η^2) :
    p*(g*(1+b^3)) ≤ b^3*(1+g) := by
  have hab' : a ≤ b := hab.trans (by nlinarith)
  have ha3 : 0 < a^3 := pow_pos ha 3
  have hb3 : 0 < b^3 := pow_pos hb0 3
  have h1 : a^3 ≤ s^3*b^3 := by
    have := pow_le_pow_left₀ ha.le hab 3
    rwa [mul_pow] at this
  have h2 : (η*(g*(1+a^3)))^2 ≤ (a^3*(1+g))^2 := pow_le_pow_left₀ (by positivity) hη 2
  -- p^2 a^3 g^2 (1+a^3)^2 ≤ a^6 b^3 (1+g)^2
  have h3 : p^2*a^3 ≤ η^2*b^3 := by
    calc p^2*a^3 ≤ p^2*(s^3*b^3) := mul_le_mul_of_nonneg_left h1 (sq_nonneg p)
      _ = (p^2*s^3)*b^3 := by ring
      _ ≤ η^2*b^3 := mul_le_mul_of_nonneg_right hp2 hb3.le
  have h4 : a^3*(p^2*(g*(1+a^3))^2) ≤ a^3*(a^3*b^3*(1+g)^2) := by
    calc a^3*(p^2*(g*(1+a^3))^2) = (p^2*a^3)*(g*(1+a^3))^2 := by ring
      _ ≤ (η^2*b^3)*(g*(1+a^3))^2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      _ = (η*(g*(1+a^3)))^2*b^3 := by ring
      _ ≤ (a^3*(1+g))^2*b^3 := mul_le_mul_of_nonneg_right h2 hb3.le
      _ = a^3*(a^3*b^3*(1+g)^2) := by ring
  have h5 : p^2*(g*(1+a^3))^2 ≤ a^3*b^3*(1+g)^2 := le_of_mul_le_mul_left h4 ha3
  have h6 := cube_ratio ha.le hab' hb
  have h7 : (1+a^3)^2*(p*(g*(1+b^3)))^2 ≤ (1+a^3)^2*(b^3*(1+g))^2 := by
    calc (1+a^3)^2*(p*(g*(1+b^3)))^2 = (p^2*(g*(1+a^3))^2)*(1+b^3)^2 := by ring
      _ ≤ (a^3*b^3*(1+g)^2)*(1+b^3)^2 := mul_le_mul_of_nonneg_right h5 (sq_nonneg _)
      _ = (a^3*(1+b^3)^2)*(b^3*(1+g)^2) := by ring
      _ ≤ (b^3*(1+a^3)^2)*(b^3*(1+g)^2) := mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = (1+a^3)^2*(b^3*(1+g))^2 := by ring
  have h8 : (p*(g*(1+b^3)))^2 ≤ (b^3*(1+g))^2 := le_of_mul_le_mul_left h7 (by positivity)
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h8

theorem m3_le_k {a b s g η μ : ℝ} (ha : 0 < a) (hab : a ≤ s*b) (hb0 : 0 < b) (hb : b ≤ 1) (hs0 : 0 < s) (hs : s ≤ 1)
    (hg : 0 < g) (hη : η*(g*(1+a^3)) ≤ a^3*(1+g)) (hμ : μ*s ≤ η) :
    μ*(g*(1+b^3)) ≤ b^3*(1+g) := by
  have hab' : a ≤ b := hab.trans (by nlinarith)
  have h1 : s*(μ*(g*(1+a^3))) ≤ s*(b*a^2*(1+g)) := by
    calc s*(μ*(g*(1+a^3))) = (μ*s)*(g*(1+a^3)) := by ring
      _ ≤ η*(g*(1+a^3)) := mul_le_mul_of_nonneg_right hμ (by positivity)
      _ ≤ a^3*(1+g) := hη
      _ = a*(a^2*(1+g)) := by ring
      _ ≤ (s*b)*(a^2*(1+g)) := mul_le_mul_of_nonneg_right hab (by positivity)
      _ = s*(b*a^2*(1+g)) := by ring
  have h2 : μ*(g*(1+a^3)) ≤ b*a^2*(1+g) := le_of_mul_le_mul_left h1 hs0
  have h3 := sq_ratio ha.le hab' hb
  have h4 : (1+a^3)*(μ*(g*(1+b^3))) ≤ (1+a^3)*(b^3*(1+g)) := by
    calc (1+a^3)*(μ*(g*(1+b^3))) = (μ*(g*(1+a^3)))*(1+b^3) := by ring
      _ ≤ (b*a^2*(1+g))*(1+b^3) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (a^2*(1+b^3))*(b*(1+g)) := by ring
      _ ≤ (b^2*(1+a^3))*(b*(1+g)) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = (1+a^3)*(b^3*(1+g)) := by ring
  exact le_of_mul_le_mul_left h4 (by positivity)

section
variable {r s t ζ η μ1 μ2 μ3 p1 p2 p3 q : ℝ}

theorem Red.r1 (h : Red r s t ζ η μ1 μ2 μ3 p1 p2 p3 q) : r < 1 := h.rs.trans h.s1

theorem Red.sr (h : Red r s t ζ η μ1 μ2 μ3 p1 p2 p3 q) : s - r ≤ s*(1-r) := by
  nlinarith [mul_nonneg h.r0.le (sub_nonneg.mpr h.s1.le)]

/-- step 6: `zeta ≤ r^3`. -/
theorem Red.zr (h : Red r s t ζ η μ1 μ2 μ3 p1 p2 p3 q) : ζ ≤ r^3 := by
  have hr3 : 0 < r^3 := pow_pos h.r0 3
  have hr31 : r^3 < 1 := pow_lt_one₀ h.r0.le h.r1 (by norm_num)
  have h1 : 0 < 1 - t*r^3 := by nlinarith [h.t0, h.t1]
  have h2 : ζ*(1-t*r^3) ≤ r^3*(1-t*r^3) := by
    rw [h.zeq]
    nlinarith [mul_nonneg h.t0.le hr3.le, mul_nonneg (mul_nonneg h.t0.le hr3.le) (sub_nonneg.mpr hr31.le)]
  exact le_of_mul_le_mul_right h2 h1

/-- step 8, first cut: `r > .44`. -/
theorem Red.cutA (h : Red r s t ζ η μ1 μ2 μ3 p1 p2 p3 q) : 11/25 < r := by
  by_contra hc
  push Not at hc
  have hr0 := h.r0
  have hr1 := h.r1
  have hs0 : 0 < s := hr0.trans h.rs
  have hη0 : 0 < η := lt_of_lt_of_le h.z0 h.ze
  have ha : 0 < s - r := sub_pos.mpr h.rs
  have hb0 : 0 < 1 - r := by linarith
  have hb1 : 1 - r ≤ 1 := by linarith
  have hg : 0 < (1+r)^3 := by positivity
  have hb3 : 0 < (1-r)^3 := pow_pos hb0 3
  have hD : 0 < (1+r)^3*(1+(1-r)^3) := by positivity
  obtain ⟨k, hk⟩ : ∃ k, k = (1-r)^3*(1+(1+r)^3)/((1+r)^3*(1+(1-r)^3)) := ⟨_, rfl⟩
  have hkD : k*((1+r)^3*(1+(1-r)^3)) = (1-r)^3*(1+(1+r)^3) := by rw [hk]; field_simp
  have hp3 : p3 ≤ k := by
    have := p3_le_k ha h.sr hb0 hb1 hs0 h.s1.le hg hη0.le h.ele h.p3n h.p3le
    rw [← hkD] at this
    exact le_of_mul_le_mul_right this hD
  have hm3 : μ3 ≤ k := by
    have := m3_le_k ha h.sr hb0 hb1 hs0 h.s1.le hg h.ele h.mu3
    rw [← hkD] at this
    exact le_of_mul_le_mul_right this hD
  have he : η ≤ k := by
    have := m3_le_k (μ := η) ha h.sr hb0 hb1 hs0 h.s1.le hg h.ele (by nlinarith [h.s1])
    rw [← hkD] at this
    exact le_of_mul_le_mul_right this hD
  -- 1 - k ≥ r U
  have hk1 : r*(27/10 - 21/10*r) ≤ 1 - k := by
    have h1 := poly_u hr0.le hc
    have h2 : (r*(27/10 - 21/10*r))*((1+r)^3*(1+(1-r)^3)) ≤ (1-k)*((1+r)^3*(1+(1-r)^3)) := by
      have e1 : (1-k)*((1+r)^3*(1+(1-r)^3)) = r*(2*(3+r^2)) := by
        rw [sub_mul, hkD]; ring
      rw [e1, mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 hr0.le
    exact le_of_mul_le_mul_right h2 hD
  have hM : μ1 ≤ 211/100*r^2 := by
    have h1 := poly_M hr0.le hc
    have h0 : 0 < (1-r^3)*(1+r)^2 := by
      have : r^3 < 1 := pow_lt_one₀ hr0.le hr1 (by norm_num)
      have : 0 < 1 - r^3 := by linarith
      positivity
    have h2 : μ1*((1-r^3)*(1+r)^2) ≤ (211/100*r^2)*((1-r^3)*(1+r)^2) := by
      calc _ ≤ r^2*(1+(1+r)^3) := h.mu1
        _ ≤ r^2*(211/100*((1-r^3)*(1+r)^2)) := mul_le_mul_of_nonneg_left h1 (sq_nonneg r)
        _ = _ := by ring
    exact le_of_mul_le_mul_right h2 h0
  have hm2 : μ2 ≤ r^2 := by
    have h1 : μ2*r ≤ r^2*r := by
      calc μ2*r ≤ ζ := h.mu2
        _ ≤ r^3 := h.zr
        _ = r^2*r := by ring
    exact le_of_mul_le_mul_right h1 hr0
  -- w = sqrt r
  obtain ⟨w, hw0, hwr⟩ : ∃ w : ℝ, 0 < w ∧ w^2 = r := ⟨Real.sqrt r, Real.sqrt_pos.mpr hr0, Real.sq_sqrt hr0.le⟩
  have hw1 : w ≤ 83/125 := by
    by_contra hcw
    push Not at hcw
    nlinarith
  have hp2 : p2 ≤ w^3 := by
    have h1 : p2^2*r^3 ≤ r^3*r^3 := by
      calc p2^2*r^3 ≤ ζ^2 := h.p2le
        _ ≤ (r^3)^2 := pow_le_pow_left₀ h.z0.le h.zr 2
        _ = r^3*r^3 := by ring
    have h2 : p2^2 ≤ (w^3)^2 := by
      have := le_of_mul_le_mul_right h1 (pow_pos hr0 3)
      calc p2^2 ≤ r^3 := this
        _ = (w^3)^2 := by rw [← hwr]; ring
    exact (pow_le_pow_iff_left₀ h.p2n (by positivity) two_ne_zero).mp h2
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = 27/10 - 21/10*r := ⟨_, rfl⟩
  have hUw : 1 ≤ U - w := by rw [hU]; linarith
  have hU0 : 0 < U := by linarith
  have hp1 : r*(U-w) ≤ p1 := by
    have h1 := h.T1a
    have h2 : r*(U-w) = r*U - w^3 := by rw [← hwr]; ring
    rw [h2]
    rw [← hU] at hk1
    linarith
  have hm : (r*(U-w))^2*(r*U) ≤ (211/100*r^2)^2*(311/100*r^2 + 2*(1-r*U)) := by
    rw [← hU] at hk1
    have hrU : 0 < r*U := mul_pos hr0 hU0
    have hrUw : 0 < r*(U-w) := mul_pos hr0 (by linarith)
    have hη1 := h.e1
    calc (r*(U-w))^2*(r*U) ≤ p1^2*(1-η) :=
          mul_le_mul (pow_le_pow_left₀ hrUw.le hp1 2) (by linarith) hrU.le (sq_nonneg _)
      _ ≤ μ1^2*(μ1+μ2+μ3+η) := h.p1le
      _ ≤ (211/100*r^2)^2*(311/100*r^2 + 2*(1-r*U)) :=
          mul_le_mul (pow_le_pow_left₀ h.m1.le hM 2) (by linarith) (by linarith [h.m1, h.m2, h.m3]) (sq_nonneg _)
  have hfin := poly_cut1 hw0.le hw1
  have hr3 : 0 < r^3 := pow_pos hr0 3
  have h9 : r^3*((U-w)^2*U) ≤ r^3*((211/100)^2*r*(311/100*r^2 + 2*(1-r*U))) := by
    calc r^3*((U-w)^2*U) = (r*(U-w))^2*(r*U) := by ring
      _ ≤ _ := hm
      _ = _ := by ring
  have h10 := le_of_mul_le_mul_left h9 hr3
  rw [hU, ← hwr] at h10
  have e4 : (w^2)^2 = w^4 := by ring
  rw [e4] at h10
  linarith

end

end P32A

#print axioms P32A.Red.cutA

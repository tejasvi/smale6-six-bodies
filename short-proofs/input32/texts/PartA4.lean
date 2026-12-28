import PartA2

set_option autoImplicit false

/-! # PartA4 (INPUT 32, part A): steps 9 and 10, the numbers of the reduced system

After the first cut `r > .44` three rounds of the third product squeeze `t = d01^3` to `[.9984, 1)`; T1 then gives the
bounds of `r`, `s` and of the mass ratios (`Red.final`). -/

namespace P32A

/-- One round: `r ≥ r0`, `t ≥ t0` give `s ≤ q0 r` (the third product, `W ≤ (e+x)^-3`, `V ≤ (e+x)^-3`). -/
theorem round {r s t r0 t0 q0 : ℝ} (hr0 : 0 < r0) (hr : r0 ≤ r) (ht0 : 0 < t0) (ht : t0 ≤ t) (hrs : r < s)
    (third : (1+r)^3*t*(s^3-r^3) ≤ s^3 + r^3 - 2*t*r^3*s^3) (hq : 1 ≤ q0)
    (num : 1 + t0*(1+r0)^3 ≤ q0^3*(t0*(1+r0)^3 + 2*(t0*r0^3) - 1)) : s ≤ q0*r := by
  by_contra hc
  push Not at hc
  have hrp : 0 < r := hr0.trans_le hr
  have hs : 0 < s := hrp.trans hrs
  have h1 : q0^3*r^3 < s^3 := by
    have := pow_lt_pow_left₀ hc (by positivity) three_ne_zero
    rwa [mul_pow] at this
  have hC : t0*(1+r0)^3 ≤ (1+r)^3*t := by
    calc t0*(1+r0)^3 ≤ t*(1+r)^3 :=
          mul_le_mul ht (pow_le_pow_left₀ (by linarith) (by linarith) 3) (by positivity) (by linarith)
      _ = _ := mul_comm _ _
  have hD : t0*r0^3 ≤ t*r^3 := mul_le_mul ht (pow_le_pow_left₀ hr0.le hr 3) (by positivity) (by linarith)
  have hr3 : 0 < r^3 := pow_pos hrp 3
  have hs3 : 0 < s^3 := pow_pos hs 3
  have hsr : 0 ≤ s^3 - r^3 := sub_nonneg.mpr (pow_le_pow_left₀ hrp.le hrs.le 3)
  obtain ⟨C, hCe⟩ : ∃ C, C = t0*(1+r0)^3 := ⟨_, rfl⟩
  obtain ⟨D, hDe⟩ : ∃ D, D = t0*r0^3 := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hCe]; positivity
  rw [← hCe] at hC num
  rw [← hDe] at hD num
  have h2a := mul_le_mul_of_nonneg_right hC hsr
  have h2b := mul_le_mul_of_nonneg_right hD hs3.le
  have h3 : s^3*(C + 2*D - 1) ≤ r^3*(1+C) := by linarith
  have hK : 0 < C + 2*D - 1 := by
    by_contra hK
    push Not at hK
    have : q0^3*(C + 2*D - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hK
    linarith
  have h4 := mul_le_mul_of_nonneg_left num hr3.le
  have h5 := mul_lt_mul_of_pos_right h1 hK
  have h6 : r^3*(q0^3*(C + 2*D - 1)) = q0^3*r^3*(C + 2*D - 1) := by ring
  linarith

/-- The new bound of `1 - t` after a round. -/
theorem tnew {r s t ζ r0 t0 q0 d : ℝ} (hr0 : 0 < r0) (hr : r0 ≤ r) (ht0 : 0 < t0) (ht : t0 ≤ t) (ht1 : t < 1)
    (hr1 : r < 1) (hrs : r < s) (hq : 1 ≤ q0) (hs : s ≤ q0*r) (zle : ζ ≤ (s-r)^3) (zeq : ζ*(1-t*r^3) = (1-t)*r^3)
    (num : (q0-1)^3*(1-t0*r0^3) ≤ d) : 1 - t ≤ d := by
  have hrp : 0 < r := hr0.trans_le hr
  have hr3 : 0 < r^3 := pow_pos hrp 3
  have hr31 : r^3 < 1 := pow_lt_one₀ hrp.le hr1 three_ne_zero
  have hD : t0*r0^3 ≤ t*r^3 := mul_le_mul ht (pow_le_pow_left₀ hr0.le hr 3) (by positivity) (by linarith)
  have ht : 0 < 1 - t*r^3 := by nlinarith
  have h1 : (s-r)^3 ≤ (q0-1)^3*r^3 := by
    have := pow_le_pow_left₀ (sub_nonneg.mpr hrs.le) (show s - r ≤ (q0-1)*r by linarith) 3
    rwa [mul_pow] at this
  have hq3 : 0 ≤ (q0-1)^3 := pow_nonneg (by linarith) 3
  have h2 : (1-t)*r^3 ≤ d*r^3 := by
    calc (1-t)*r^3 = ζ*(1-t*r^3) := zeq.symm
      _ ≤ ((q0-1)^3*r^3)*(1-t*r^3) := mul_le_mul_of_nonneg_right (zle.trans h1) ht.le
      _ ≤ ((q0-1)^3*r^3)*(1-t0*r0^3) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ((q0-1)^3*(1-t0*r0^3))*r^3 := by ring
      _ ≤ d*r^3 := mul_le_mul_of_nonneg_right num hr3.le
  exact le_of_mul_le_mul_right h2 hr3

/-- `eta ≤ (1 + 1/g0) (s-r)^3` for `(1+r)^3 ≥ g0`. -/
theorem eta_cube {r s η g0 c : ℝ} (hrs : r < s) (hη : 0 < η) (hg0 : 0 < g0) (hg : g0 ≤ (1+r)^3)
    (hc : 1 + g0 ≤ c*g0) (ele : η*((1+r)^3*(1+(s-r)^3)) ≤ (s-r)^3*(1+(1+r)^3)) : η ≤ c*(s-r)^3 := by
  have hd : 0 < (s-r)^3 := pow_pos (sub_pos.mpr hrs) 3
  have hG : 0 < (1+r)^3 := hg0.trans_le hg
  have hc1 : 0 ≤ c - 1 := by
    by_contra hh
    push Not at hh
    nlinarith
  have h1 : 1 + (1+r)^3 ≤ c*(1+r)^3 := by nlinarith
  have h2 : (1+r)^3*η ≤ (1+r)^3*(c*(s-r)^3) := by
    calc (1+r)^3*η ≤ η*((1+r)^3*(1+(s-r)^3)) := by nlinarith [mul_pos (mul_pos hη hG) hd]
      _ ≤ (s-r)^3*(1+(1+r)^3) := ele
      _ ≤ (s-r)^3*(c*(1+r)^3) := mul_le_mul_of_nonneg_left h1 hd.le
      _ = _ := by ring
  exact le_of_mul_le_mul_left h2 hG

section
variable {r s t ζ η μ1 μ2 μ3 p1 p2 p3 q : ℝ}

/-- step 9, start: `t ≥ .765`. -/
theorem Red.t_a (h : Red r s t ζ η μ1 μ2 μ3 p1 p2 p3 q) : 153/200 ≤ t := by
  have hr := h.cutA
  have hr0 := h.r0
  have hs0 : 0 < s := hr0.trans h.rs
  have hs3 : 0 < s^3 := pow_pos hs0 3
  have hη0 : 0 < η := lt_of_lt_of_le h.z0 h.ze
  have hd : 0 < (s-r)^3 := pow_pos (sub_pos.mpr h.rs) 3
  have hG : 0 < (1+r)^3 := by positivity
  have h1 : (1-t)*s^3 ≤ η := by
    rw [← h.eeq]
    nlinarith [mul_pos h.t0 hs3]
  have h2 : (s-r)^3 ≤ s^3*(1-r)^3 := by
    have := pow_le_pow_left₀ (sub_nonneg.mpr h.rs.le) h.sr 3
    rwa [mul_pow] at this
  have h3 : s^3*((1-t)*(1+r)^3) ≤ s^3*(47/200*(1+r)^3) := by
    calc s^3*((1-t)*(1+r)^3) = ((1-t)*s^3)*(1+r)^3 := by ring
      _ ≤ η*(1+r)^3 := mul_le_mul_of_nonneg_right h1 hG.le
      _ ≤ η*((1+r)^3*(1+(s-r)^3)) := by nlinarith [mul_pos (mul_pos hη0 hG) hd]
      _ ≤ (s-r)^3*(1+(1+r)^3) := h.ele
      _ ≤ (s^3*(1-r)^3)*(1+(1+r)^3) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = s^3*((1-r)^3*(1+(1+r)^3)) := by ring
      _ ≤ s^3*(47/200*(1+r)^3) := mul_le_mul_of_nonneg_left (poly_t0 hr.le h.r1.le) hs3.le
  have h4 := le_of_mul_le_mul_right (le_of_mul_le_mul_left h3 hs3) hG
  linarith

theorem Red.t_b (h : Red r s t ζ η μ1 μ2 μ3 p1 p2 p3 q) : 387/400 ≤ t := by
  have h1 := round (q0 := 53/40) (by norm_num) h.cutA.le (by norm_num) h.t_a h.rs h.third (by norm_num) (by norm_num)
  have h2 := tnew (d := 13/400) (by norm_num) h.cutA.le (by norm_num) h.t_a h.t1 h.r1 h.rs (by norm_num) h1 h.zle h.zeq
    (by norm_num)
  linarith

theorem Red.q_c (h : Red r s t ζ η μ1 μ2 μ3 p1 p2 p3 q) : s ≤ 619/500*r :=
  round (by norm_num) h.cutA.le (by norm_num) h.t_b h.rs h.third (by norm_num) (by norm_num)

theorem Red.t_c (h : Red r s t ζ η μ1 μ2 μ3 p1 p2 p3 q) : 987/1000 ≤ t := by
  have h2 := tnew (d := 13/1000) (by norm_num) h.cutA.le (by norm_num) h.t_b h.t1 h.r1 h.rs (by norm_num) h.q_c h.zle h.zeq
    (by norm_num)
  linarith

/-- second cut: `r ≥ .614`. -/
theorem Red.r_c (h : Red r s t ζ η μ1 μ2 μ3 p1 p2 p3 q) : 307/500 ≤ r := by
  by_contra hc
  push Not at hc
  have hr0 := h.r0
  have hs0 : 0 < s := hr0.trans h.rs
  have hη0 : 0 < η := lt_of_lt_of_le h.z0 h.ze
  have hr3 : 0 < r^3 := pow_pos hr0 3
  have hs3 : 0 < s^3 := pow_pos hs0 3
  have hrs3 : r^3 ≤ s^3 := pow_le_pow_left₀ hr0.le h.rs.le 3
  have hr3u : r^3 ≤ 463/2000 := by
    calc r^3 ≤ (307/500)^3 := pow_le_pow_left₀ hr0.le hc.le 3
      _ ≤ 463/2000 := by norm_num
  have hr2u : r^2 ≤ 377/1000 := by
    calc r^2 ≤ (307/500)^2 := pow_le_pow_left₀ hr0.le hc.le 2
      _ ≤ 377/1000 := by norm_num
  have hd : (s-r)^3 ≤ 27/2000*r^3 := by
    have h1 := pow_le_pow_left₀ (sub_nonneg.mpr h.rs.le) (show s - r ≤ 119/500*r by linarith [h.q_c]) 3
    rw [mul_pow] at h1
    calc (s-r)^3 ≤ (119/500)^3*r^3 := h1
      _ ≤ 27/2000*r^3 := mul_le_mul_of_nonneg_right (by norm_num) hr3.le
  have hz : ζ ≤ 27/2000*r^3 := h.zle.trans hd
  have he : η ≤ 181/10000*r^3 := by
    have h1 := eta_cube (g0 := 298/100) (c := 134/100) h.rs hη0 (by norm_num)
      (by calc (298/100:ℝ) ≤ (1+11/25)^3 := by norm_num
            _ ≤ (1+r)^3 := pow_le_pow_left₀ (by norm_num) (by linarith [h.cutA]) 3) (by norm_num) h.ele
    linarith
  have hp2 : p2 ≤ 13/2000 := by
    have h1 : p2^2*r^3 ≤ (27/2000)^2*r^3*r^3 := by
      calc p2^2*r^3 ≤ ζ^2 := h.p2le
        _ ≤ (27/2000*r^3)^2 := pow_le_pow_left₀ h.z0.le hz 2
        _ = (27/2000)^2*r^3*r^3 := by ring
    have h2 := le_of_mul_le_mul_right h1 hr3
    refine (pow_le_pow_iff_left₀ h.p2n (by norm_num) two_ne_zero).mp ?_
    calc p2^2 ≤ (27/2000)^2*r^3 := h2
      _ ≤ (27/2000)^2*(463/2000) := mul_le_mul_of_nonneg_left hr3u (by norm_num)
      _ ≤ (13/2000)^2 := by norm_num
  have hp3 : p3 ≤ 11/1250 := by
    have h1 : p3^2*s^3 ≤ (181/10000)^2*r^3*s^3 := by
      calc p3^2*s^3 ≤ η^2 := h.p3le
        _ ≤ (181/10000*r^3)^2 := pow_le_pow_left₀ hη0.le he 2
        _ = (181/10000)^2*r^3*r^3 := by ring
        _ ≤ (181/10000)^2*r^3*s^3 := mul_le_mul_of_nonneg_left hrs3 (by positivity)
    have h2 := le_of_mul_le_mul_right h1 hs3
    refine (pow_le_pow_iff_left₀ h.p3n (by norm_num) two_ne_zero).mp ?_
    calc p3^2 ≤ (181/10000)^2*r^3 := h2
      _ ≤ (181/10000)^2*(463/2000) := mul_le_mul_of_nonneg_left hr3u (by norm_num)
      _ ≤ (11/1250)^2 := by norm_num
  have hm2 : μ2 ≤ 51/10000 := by
    have h1 : μ2*r ≤ (27/2000*r^2)*r := by
      calc μ2*r ≤ ζ := h.mu2
        _ ≤ 27/2000*r^3 := hz
        _ = _ := by ring
    have h2 := le_of_mul_le_mul_right h1 hr0
    linarith
  have hm3 : μ3 ≤ 69/10000 := by
    have h1 : μ3*s ≤ (181/10000*r^2)*s := by
      calc μ3*s ≤ η := h.mu3
        _ ≤ 181/10000*r^3 := he
        _ = (181/10000*r^2)*r := by ring
        _ ≤ (181/10000*r^2)*s := mul_le_mul_of_nonneg_left h.rs.le (by positivity)
    have h2 := le_of_mul_le_mul_right h1 hs0
    linarith
  have he2 : η ≤ 43/10000 := by linarith
  have hM : μ1 ≤ 9801/10000 := by
    have h0 : 0 < (1-r^3)*(1+r)^2 := by
      have : 0 < 1 - r^3 := by linarith
      positivity
    exact le_of_mul_le_mul_right (h.mu1.trans (poly_M614 hr0.le hc.le)) h0
  have hp1 : 9847/10000 ≤ p1 := by linarith [h.T1a]
  have h9 := h.p1le
  have h10 : (9847/10000)^2*(1-43/10000) ≤ p1^2*(1-η) :=
    mul_le_mul (pow_le_pow_left₀ (by norm_num) hp1 2) (by linarith) (by norm_num) (sq_nonneg _)
  have h11 : μ1^2*(μ1+μ2+μ3+η) ≤ (9801/10000)^2*(9801/10000+163/10000) :=
    mul_le_mul (pow_le_pow_left₀ h.m1.le hM 2) (by linarith) (by linarith [h.m1, h.m2, h.m3]) (by norm_num)
  have h12 := h10.trans (h9.trans h11)
  norm_num at h12

theorem Red.t_d (h : Red r s t ζ η μ1 μ2 μ3 p1 p2 p3 q) : 624/625 ≤ t := by
  have h1 := round (q0 := 11265/10000) (by norm_num) h.r_c (by norm_num) h.t_c h.rs h.third (by norm_num) (by norm_num)
  have h2 := tnew (d := 1/625) (by norm_num) h.r_c (by norm_num) h.t_c h.t1 h.r1 h.rs (by norm_num) h1 h.zle h.zeq
    (by norm_num)
  linarith

theorem Red.q_d (h : Red r s t ζ η μ1 μ2 μ3 p1 p2 p3 q) : s ≤ 11241/10000*r :=
  round (by norm_num) h.r_c (by norm_num) h.t_d h.rs h.third (by norm_num) (by norm_num)

theorem Red.eta_fine (h : Red r s t ζ η μ1 μ2 μ3 p1 p2 p3 q) : η ≤ 12381/10000*(s-r)^3 :=
  eta_cube (g0 := 42/10) h.rs (lt_of_lt_of_le h.z0 h.ze) (by norm_num)
    (by calc (42/10:ℝ) ≤ (1+307/500)^3 := by norm_num
          _ ≤ (1+r)^3 := pow_le_pow_left₀ (by norm_num) (by linarith [h.r_c]) 3) (by norm_num) h.ele

/-- step 10: `s ≤ .7`. -/
theorem Red.s_e (h : Red r s t ζ η μ1 μ2 μ3 p1 p2 p3 q) : s ≤ 7/10 := by
  have hr0 := h.r0
  have hs0 : 0 < s := hr0.trans h.rs
  have hr3 : 0 < r^3 := pow_pos hr0 3
  have hr21 : r^2 ≤ 1 := pow_le_one₀ hr0.le h.r1.le
  have hd : (s-r)^3 ≤ 192/100000*r^3 := by
    have h1 := pow_le_pow_left₀ (sub_nonneg.mpr h.rs.le) (show s - r ≤ 1241/10000*r by linarith [h.q_d]) 3
    rw [mul_pow] at h1
    calc (s-r)^3 ≤ (1241/10000)^3*r^3 := h1
      _ ≤ 192/100000*r^3 := mul_le_mul_of_nonneg_right (by norm_num) hr3.le
  have hz : ζ ≤ 192/100000*r^3 := h.zle.trans hd
  have he : η ≤ 238/100000*r^3 := by have := h.eta_fine; linarith
  have hm2 : μ2 ≤ 192/100000 := by
    have h1 : μ2*r ≤ (192/100000*r^2)*r := by
      calc μ2*r ≤ ζ := h.mu2
        _ ≤ 192/100000*r^3 := hz
        _ = _ := by ring
    have h2 := le_of_mul_le_mul_right h1 hr0
    linarith
  have hm3 : μ3 ≤ 238/100000 := by
    have h1 : μ3*s ≤ (238/100000*r^2)*s := by
      calc μ3*s ≤ η := h.mu3
        _ ≤ 238/100000*r^3 := he
        _ = (238/100000*r^2)*r := by ring
        _ ≤ (238/100000*r^2)*s := mul_le_mul_of_nonneg_left h.rs.le (by positivity)
    have h2 := le_of_mul_le_mul_right h1 hs0
    linarith
  have hm1 : μ1 ≤ 1003/1000 := by
    by_contra hc
    push Not at hc
    have hq : q ≤ 9986/10000 := by
      by_contra hq
      push Not at hq
      have h1 : (9986/10000:ℝ)^2*(1003/1000) ≤ q^2*μ1 :=
        mul_le_mul (pow_le_pow_left₀ (by norm_num) hq.le 2) hc.le (by norm_num) (sq_nonneg _)
      have h2 := h1.trans h.qle
      norm_num at h2
    linarith [h.T1b]
  by_contra hc
  push Not at hc
  have h1 := poly_s7 hc.le h.s1.le
  have hs3 : 0 < s^3 := pow_pos hs0 3
  have hs31 : s^3 ≤ 1 := pow_le_one₀ hs0.le h.s1.le
  have ht := h.t_d
  have h2 : s^2*((1+s)^3*(624/625) - 1) ≤ s^2*((1+s)^3*t - 1) := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg s)
    have : (1+s)^3*(624/625) ≤ (1+s)^3*t := mul_le_mul_of_nonneg_left ht (by positivity)
    linarith
  have h3 : μ1*(1+s)^2*(1-t*s^3) ≤ 1003/1000*(1+s)^2*(1-624/625*s^3) := by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_right hm1 (by positivity)
    · have := mul_le_mul_of_nonneg_right ht hs3.le
      linarith
    · have := mul_le_mul h.t1.le hs31 hs3.le (by norm_num : (0:ℝ) ≤ 1)
      linarith
    · positivity
  have h4 := h.hs
  linarith

/-- the numbers of the reduced system -/
theorem Red.final (h : Red r s t ζ η μ1 μ2 μ3 p1 p2 p3 q) :
    247/400 ≤ r ∧ s ≤ 7/10 ∧ s ≤ 11241/10000*r ∧ 624/625 ≤ t ∧ 399/400 ≤ μ1 ∧ μ1 ≤ 10011/10000 ∧ μ2 ≤ 3/4000 ∧
      μ3 ≤ 41/50000 ∧ η ≤ 29/50000 := by
  have hr0 := h.r0
  have hs0 : 0 < s := hr0.trans h.rs
  have hη0 : 0 < η := lt_of_lt_of_le h.z0 h.ze
  have hs7 := h.s_e
  have hq := h.q_d
  have hr3 : 0 < r^3 := pow_pos hr0 3
  have hs3 : 0 < s^3 := pow_pos hs0 3
  have hs2u : s^2 ≤ 49/100 := by
    calc s^2 ≤ (7/10)^2 := pow_le_pow_left₀ hs0.le hs7 2
      _ = 49/100 := by norm_num
  have hs3u : s^3 ≤ 343/1000 := by
    calc s^3 ≤ (7/10)^3 := pow_le_pow_left₀ hs0.le hs7 3
      _ = 343/1000 := by norm_num
  have hd : (s-r)^3 ≤ 13456/10000000*s^3 := by
    have h1 := pow_le_pow_left₀ (sub_nonneg.mpr h.rs.le) (show s - r ≤ 1104/10000*s by linarith) 3
    rw [mul_pow] at h1
    calc (s-r)^3 ≤ (1104/10000)^3*s^3 := h1
      _ ≤ 13456/10000000*s^3 := mul_le_mul_of_nonneg_right (by norm_num) hs3.le
  have hz : ζ ≤ 13456/10000000*s^3 := h.zle.trans hd
  have he : η ≤ 1666/1000000*s^3 := by have := h.eta_fine; linarith
  have hm2 : μ2 ≤ 3/4000 := by
    have h1 : μ2*r ≤ (13456/10000000*(11241/10000)*s^2)*r := by
      calc μ2*r ≤ ζ := h.mu2
        _ ≤ 13456/10000000*s^3 := hz
        _ = (13456/10000000*s^2)*s := by ring
        _ ≤ (13456/10000000*s^2)*(11241/10000*r) := mul_le_mul_of_nonneg_left hq (by positivity)
        _ = _ := by ring
    have h2 := le_of_mul_le_mul_right h1 hr0
    linarith
  have hm3 : μ3 ≤ 41/50000 := by
    have h1 : μ3*s ≤ (1666/1000000*s^2)*s := by
      calc μ3*s ≤ η := h.mu3
        _ ≤ 1666/1000000*s^3 := he
        _ = _ := by ring
    have h2 := le_of_mul_le_mul_right h1 hs0
    linarith
  have he2 : η ≤ 29/50000 := by linarith
  have hs3r : s^3 ≤ (11241/10000)^3*r^3 := by
    have := pow_le_pow_left₀ hs0.le hq 3
    rwa [mul_pow] at this
  have hp2 : p2 ≤ 94/100000 := by
    have h1 : p2^2*r^3 ≤ ((13456/10000000)^2*(11241/10000)^3*s^3)*r^3 := by
      calc p2^2*r^3 ≤ ζ^2 := h.p2le
        _ ≤ (13456/10000000*s^3)^2 := pow_le_pow_left₀ h.z0.le hz 2
        _ = ((13456/10000000)^2*s^3)*s^3 := by ring
        _ ≤ ((13456/10000000)^2*s^3)*((11241/10000)^3*r^3) := mul_le_mul_of_nonneg_left hs3r (by positivity)
        _ = _ := by ring
    have h2 := le_of_mul_le_mul_right h1 hr3
    refine (pow_le_pow_iff_left₀ h.p2n (by norm_num) two_ne_zero).mp ?_
    calc p2^2 ≤ (13456/10000000)^2*(11241/10000)^3*s^3 := h2
      _ ≤ (13456/10000000)^2*(11241/10000)^3*(343/1000) := mul_le_mul_of_nonneg_left hs3u (by positivity)
      _ ≤ (94/100000)^2 := by norm_num
  have hp3 : p3 ≤ 98/100000 := by
    have h1 : p3^2*s^3 ≤ ((1666/1000000)^2*s^3)*s^3 := by
      calc p3^2*s^3 ≤ η^2 := h.p3le
        _ ≤ (1666/1000000*s^3)^2 := pow_le_pow_left₀ hη0.le he 2
        _ = _ := by ring
    have h2 := le_of_mul_le_mul_right h1 hs3
    refine (pow_le_pow_iff_left₀ h.p3n (by norm_num) two_ne_zero).mp ?_
    calc p3^2 ≤ (1666/1000000)^2*s^3 := h2
      _ ≤ (1666/1000000)^2*(343/1000) := mul_le_mul_of_nonneg_left hs3u (by positivity)
      _ ≤ (98/100000)^2 := by norm_num
  have hp1 : 99808/100000 ≤ p1 := by linarith [h.T1a]
  have hm1l : 399/400 ≤ μ1 := by
    by_contra hc
    push Not at hc
    have h10 : (99808/100000:ℝ)^2*(1-29/50000) ≤ p1^2*(1-η) :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) hp1 2) (by linarith) (by norm_num) (sq_nonneg _)
    have h11 : μ1^2*(μ1+μ2+μ3+η) ≤ (399/400)^2*(399/400+215/100000) :=
      mul_le_mul (pow_le_pow_left₀ h.m1.le hc.le 2) (by linarith) (by linarith [h.m1, h.m2, h.m3]) (by norm_num)
    have h12 := h10.trans (h.p1le.trans h11)
    norm_num at h12
  have hm1u : μ1 ≤ 10011/10000 := by
    by_contra hc
    push Not at hc
    have hq : q ≤ 99946/100000 := by
      by_contra hq
      push Not at hq
      have h1 : (99946/100000:ℝ)^2*(10011/10000) ≤ q^2*μ1 :=
        mul_le_mul (pow_le_pow_left₀ (by norm_num) hq.le 2) hc.le (by norm_num) (sq_nonneg _)
      have h2 := h1.trans h.qle
      norm_num at h2
    linarith [h.T1b]
  have hr6 : 247/400 ≤ r := by
    by_contra hc
    push Not at hc
    have hr31 : r^3 < 1 := pow_lt_one₀ hr0.le h.r1 three_ne_zero
    have h0 : 0 < (1-r^3)*(1+r)^2 := by
      have : 0 < 1 - r^3 := by linarith
      positivity
    have h1 := le_of_mul_le_mul_right (h.mu1.trans (poly_M6175 hr0.le hc.le)) h0
    linarith
  exact ⟨hr6, hs7, hq, h.t_d, hm1l, hm1u, hm2, hm3, he2⟩

end

end P32A

#print axioms P32A.Red.final

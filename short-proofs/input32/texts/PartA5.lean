import PartA3

set_option autoImplicit false

/-! # PartA5 (INPUT 32, part A): `Core.red`, the core with the T1 ratios gives the reduced system -/

namespace P32A

/-- step 4: `β = min (ρ, ρ')` type bound, `β^2 (a/b) ≤ r^-3` with `r^2 = b b' / (a a')`. -/
theorem beta_pow {a b a' b' r β : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b') (hr0 : 0 < r) (hβ : 0 < β)
    (hr : a*a'*r^2 = b*b') (h1 : β*b ≤ a) (h2 : β*b' ≤ a') : β^2*a*r^3 ≤ b := by
  have h3 : (β*b)*(β*b')^3 ≤ a*a'^3 :=
    mul_le_mul h1 (pow_le_pow_left₀ (by positivity) h2 3) (by positivity) ha.le
  have h4 : (a*a')^3*(β^2*a*r^3)^2 ≤ (a*a')^3*b^2 := by
    calc (a*a')^3*(β^2*a*r^3)^2 = β^4*a^2*(a*a'*r^2)^3 := by ring
      _ = a^2*b^2*((β*b)*(β*b')^3) := by rw [hr]; ring
      _ ≤ a^2*b^2*(a*a'^3) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (a*a')^3*b^2 := by ring
  have h5 := le_of_mul_le_mul_left h4 (by positivity)
  exact (pow_le_pow_iff_left₀ (by positivity) hb.le two_ne_zero).mp h5

/-! ## the fields of `Red`, each over few variables -/

theorem mul_lt_one' {t u : ℝ} (t0 : 0 < t) (t1 : t < 1) (u0 : 0 < u) (u1 : u < 1) : t*u < 1 := by
  calc t*u < 1*u := mul_lt_mul_of_pos_right t1 u0
    _ < 1 := by linarith

theorem red_third {r s t V W X Y : ℝ} (r3 : 0 < r^3) (s3 : 0 < s^3) (tr1 : t*r^3 < 1) (ts1 : t*s^3 < 1)
    (h1 : (1+V)*(Y-1) = (1-W)*(X-1)) (hX : X*(t*r^3) = 1) (hY : Y*(t*s^3) = 1) (hV : V*(t*(1+r)^3) ≤ 1)
    (hW : W*(t*(1+r)^3) ≤ 1) : (1+r)^3*t*(s^3-r^3) ≤ s^3 + r^3 - 2*t*r^3*s^3 := by
  have h2 : s^3 - r^3 = V*(r^3*(1-t*s^3)) + W*(s^3*(1-t*r^3)) := by
    linear_combination (-(t*r^3*s^3))*h1 + ((1+V)*r^3)*hY - ((1-W)*s^3)*hX
  have h3 : 0 ≤ r^3*(1-t*s^3) := mul_nonneg r3.le (by linarith)
  have h4 : 0 ≤ s^3*(1-t*r^3) := mul_nonneg s3.le (by linarith)
  have h5 := mul_le_mul_of_nonneg_right hV h3
  have h6 := mul_le_mul_of_nonneg_right hW h4
  calc (1+r)^3*t*(s^3-r^3) = V*(t*(1+r)^3)*(r^3*(1-t*s^3)) + W*(t*(1+r)^3)*(s^3*(1-t*r^3)) := by rw [h2]; ring
    _ ≤ 1*(r^3*(1-t*s^3)) + 1*(s^3*(1-t*r^3)) := add_le_add h5 h6
    _ = _ := by ring

theorem red_zle {ζ Z W t d : ℝ} (z0 : 0 < ζ) (W0 : 0 < W) (zZ : 1 - W = ζ*(1+Z)) (t0 : 0 < t) (t1 : t < 1) (hd : 0 < d)
    (hZ : 1 ≤ Z*(t*d)) : ζ ≤ d := by
  have h1 : ζ*Z ≤ 1 := by linarith
  calc ζ = ζ*1 := (mul_one _).symm
    _ ≤ ζ*(Z*(t*d)) := mul_le_mul_of_nonneg_left hZ z0.le
    _ = (ζ*Z)*(t*d) := by ring
    _ ≤ 1*(t*d) := mul_le_mul_of_nonneg_right h1 (mul_pos t0 hd).le
    _ ≤ 1*(1*d) := by rw [one_mul, one_mul]; exact mul_le_mul_of_nonneg_right t1.le hd.le
    _ = d := by ring

theorem red_ele {η Z V t d g : ℝ} (e0 : 0 < η) (e1 : η < 1) (t1 : t < 1) (hd : 0 < d) (hG : 0 < g)
    (eZ : 1 + V = η*(1+Z)) (hZ : 1 ≤ Z*(t*d)) (hV : V*(t*g) ≤ 1) : η*(g*(1+d)) ≤ d*(1+g) := by
  have h1 : η ≤ d*(t*(1+V-η)) := by
    calc η = η*1 := (mul_one _).symm
      _ ≤ η*(Z*(t*d)) := mul_le_mul_of_nonneg_left hZ e0.le
      _ = d*(t*(η*(1+Z) - η)) := by ring
      _ = d*(t*(1+V-η)) := by rw [← eZ]
  have h2 : t*((1-η)*g) ≤ 1*((1-η)*g) := mul_le_mul_of_nonneg_right t1.le (mul_pos (by linarith) hG).le
  have h3 : g*(t*(1+V-η)) ≤ 1 + (1-η)*g := by
    have : g*(t*(1+V-η)) = V*(t*g) + t*((1-η)*g) := by ring
    linarith
  have h4 : g*η ≤ d*(1 + (1-η)*g) := by
    calc g*η ≤ g*(d*(t*(1+V-η))) := mul_le_mul_of_nonneg_left h1 hG.le
      _ = d*(g*(t*(1+V-η))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hd.le
  linarith

theorem red_mu1 {r t V X μ α : ℝ} (r0 : 0 < r) (r1 : r < 1) (t1 : t < 1) (m1 : 0 < μ) (a0 : 0 < α)
    (alr : r ≤ α*(1+r)) (h1 : μ*α*(X-1) = 1 + V) (hX : X*(t*r^3) = 1) (hV : V*(t*(1+r)^3) ≤ 1) :
    μ*((1-r^3)*(1+r)^2) ≤ r^2*(1+(1+r)^3) := by
  have r3 : 0 < r^3 := pow_pos r0 3
  have r31 : r^3 < 1 := pow_lt_one₀ r0.le r1 three_ne_zero
  have hG : 0 < (1+r)^3 := by positivity
  have h2 : μ*α*(1-t*r^3) = r^3*(t + V*t) := by
    linear_combination (t*r^3)*h1 - μ*α*hX
  have h5 : t*r^3 ≤ 1*r^3 := mul_le_mul_of_nonneg_right t1.le r3.le
  have h6 : t*(1+r)^3 ≤ 1*(1+r)^3 := mul_le_mul_of_nonneg_right t1.le hG.le
  have h3 : r*(μ*(1-r^3)) ≤ (1+r)*(r^3*(t+V*t)) := by
    calc r*(μ*(1-r^3)) ≤ (α*(1+r))*(μ*(1-r^3)) :=
          mul_le_mul_of_nonneg_right alr (mul_nonneg m1.le (by linarith))
      _ ≤ (α*(1+r))*(μ*(1-t*r^3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) m1.le) (by positivity)
      _ = (1+r)*(μ*α*(1-t*r^3)) := by ring
      _ = (1+r)*(r^3*(t+V*t)) := by rw [h2]
  have h4 : r*(μ*((1-r^3)*(1+r)^2)) ≤ r*(r^2*(1+(1+r)^3)) := by
    calc r*(μ*((1-r^3)*(1+r)^2)) = (r*(μ*(1-r^3)))*(1+r)^2 := by ring
      _ ≤ ((1+r)*(r^3*(t+V*t)))*(1+r)^2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      _ = r^3*(t*(1+r)^3 + V*(t*(1+r)^3)) := by ring
      _ ≤ r^3*(1*(1+r)^3 + 1) := mul_le_mul_of_nonneg_left (add_le_add h6 hV) r3.le
      _ = r*(r^2*(1+(1+r)^3)) := by ring
  exact le_of_mul_le_mul_left h4 r0

theorem red_hs {s t W Y μ α : ℝ} (s0 : 0 < s) (ts1 : t*s^3 < 1) (m1 : 0 < μ) (als : α*(1+s) ≤ s)
    (h1 : μ*α*(Y-1) = 1 - W) (hY : Y*(t*s^3) = 1) (hW : W*(t*(1+s)^3) ≤ 1) :
    s^2*((1+s)^3*t - 1) ≤ μ*(1+s)^2*(1-t*s^3) := by
  have h2 : μ*α*(1-t*s^3) = s^3*(t - W*t) := by
    linear_combination (t*s^3)*h1 - μ*α*hY
  have h3 : (1+s)*(s^3*(t-W*t)) ≤ s*(μ*(1-t*s^3)) := by
    calc (1+s)*(s^3*(t-W*t)) = (α*(1+s))*(μ*(1-t*s^3)) := by rw [← h2]; ring
      _ ≤ s*(μ*(1-t*s^3)) := mul_le_mul_of_nonneg_right als (mul_nonneg m1.le (by linarith))
  have h4 : s*(s^2*((1+s)^3*t-1)) ≤ s*(μ*(1+s)^2*(1-t*s^3)) := by
    calc s*(s^2*((1+s)^3*t-1)) ≤ s*(s^2*((1+s)^3*t - W*(t*(1+s)^3))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)) s0.le
      _ = ((1+s)*(s^3*(t-W*t)))*(1+s)^2 := by ring
      _ ≤ (s*(μ*(1-t*s^3)))*(1+s)^2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      _ = _ := by ring
  exact le_of_mul_le_mul_left h4 s0

theorem red_p1 {p a b c μ1 μ2 μ3 η : ℝ} (ha : 0 < a) (hN : (1-η)*a ≤ a - μ2*b - μ3*c)
    (hp1 : p^2*(a - μ2*b - μ3*c) = μ1^2*(μ1*a + μ2*(a+b) + μ3*(a+c))) : p^2*(1-η) ≤ μ1^2*(μ1+μ2+μ3+η) := by
  have h1 : a*(p^2*(1-η)) ≤ a*(μ1^2*(μ1+μ2+μ3+η)) := by
    calc a*(p^2*(1-η)) = p^2*((1-η)*a) := by ring
      _ ≤ p^2*(a - μ2*b - μ3*c) := mul_le_mul_of_nonneg_left hN (sq_nonneg _)
      _ = μ1^2*(μ1*a + μ2*(a+b) + μ3*(a+c)) := hp1
      _ ≤ μ1^2*(a*(μ1+μ2+μ3+η)) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = a*(μ1^2*(μ1+μ2+μ3+η)) := by ring
  exact le_of_mul_le_mul_left h1 ha

theorem red_q {q a b c μ1 μ2 μ3 : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (m2 : 0 < μ2) (m3 : 0 < μ3)
    (hq : q^2*(μ1*a + μ2*(a+b) + μ3*(a+c)) = a - μ2*b - μ3*c) : q^2*μ1 ≤ 1 := by
  have h0 : 0 < μ2*(a+b) + μ3*(a+c) := by positivity
  have h2 : 0 < μ2*b + μ3*c := by positivity
  have h1 : a*(q^2*μ1) ≤ a*1 := by
    calc a*(q^2*μ1) = q^2*(μ1*a) := by ring
      _ ≤ q^2*(μ1*a + μ2*(a+b) + μ3*(a+c)) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = a - μ2*b - μ3*c := hq
      _ ≤ a*1 := by linarith
  exact le_of_mul_le_mul_left h1 ha

section
variable {e x y z v w E X Y Z V W a b c a' b' c' α0 α2 α3 μ1 μ2 μ3 T : ℝ}

/-- inverse cube against a lower bound of the distance -/
theorem inv_le_one {d D d1 : ℝ} (hd1 : 0 ≤ d1) (hd : d1 ≤ d) (hD : 0 < D) (h : D*d^3 = 1) : D*d1^3 ≤ 1 := by
  rw [← h]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd1 hd 3) hD.le

namespace Core
variable (h : Core e x y z v w E X Y Z V W a b c a' b' c' α0 α2 α3 μ1 μ2 μ3 T)
include h

/-- T1, a light body `j`: `p_j^2 r^3 ≤ (α0 μ_j/α_j)^2`, `r = d_1j/d_01`. -/
theorem light {β μ b b' r p N0 Nj M : ℝ} (hb : 0 < b) (hb' : 0 < b') (hr0 : 0 < r) (hβ : 0 < β) (hμ : 0 < μ)
    (hr : a*a'*r^2 = b*b') (h1 : β*b ≤ α0*a) (h2 : β*b' ≤ α0*a') (hM : 0 < M) (hN0 : N0 ≤ M*a) (hN : M*b ≤ Nj)
    (hp : p^2*Nj = μ^2*N0) : p^2*r^3 ≤ (α0*μ/β)^2 := by
  have h0 := h.al0
  have ha := h.a0
  have g1 : p^2*b ≤ μ^2*a := by
    have : M*(p^2*b) ≤ M*(μ^2*a) := by
      calc M*(p^2*b) = p^2*(M*b) := by ring
        _ ≤ p^2*Nj := mul_le_mul_of_nonneg_left hN (sq_nonneg p)
        _ = μ^2*N0 := hp
        _ ≤ μ^2*(M*a) := mul_le_mul_of_nonneg_left hN0 (sq_nonneg μ)
        _ = M*(μ^2*a) := by ring
    exact le_of_mul_le_mul_left this hM
  have g2 : (β/α0)^2*a*r^3 ≤ b := by
    refine beta_pow ha hb h.a0' hb' hr0 (div_pos hβ h0) hr ?_ ?_
    · rw [div_mul_eq_mul_div, div_le_iff₀ h0]; linarith
    · rw [div_mul_eq_mul_div, div_le_iff₀ h0]; linarith
  have g3 : μ = β/α0*(α0*μ/β) := by field_simp
  have g4 : b*(p^2*r^3) ≤ b*(α0*μ/β)^2 := by
    calc b*(p^2*r^3) = (p^2*b)*r^3 := by ring
      _ ≤ (μ^2*a)*r^3 := mul_le_mul_of_nonneg_right g1 (by positivity)
      _ = ((β/α0*(α0*μ/β))^2*a)*r^3 := by rw [← g3]
      _ = (α0*μ/β)^2*((β/α0)^2*a*r^3) := by ring
      _ ≤ (α0*μ/β)^2*b := mul_le_mul_of_nonneg_left g2 (sq_nonneg _)
      _ = b*(α0*μ/β)^2 := by ring
  exact le_of_mul_le_mul_left g4 hb

set_option maxHeartbeats 1000000 in
/-- **Steps 0 to 7**: the core with the T1 ratios gives the reduced system in `r = x/e`, `s = y/e`, `t = e^3`. -/
theorem red {p1 p2 p3 q : ℝ} (p1n : 0 ≤ p1) (p2n : 0 ≤ p2) (p3n : 0 ≤ p3) (hT : 1 ≤ p1 + p2 + p3)
    (hp1 : p1^2*(a - μ2*b - μ3*c) = μ1^2*(μ1*a + μ2*(a+b) + μ3*(a+c)))
    (hp2 : p2^2*(a - μ2*b - μ3*c + (1+μ1+μ2+μ3)*b) = μ2^2*(μ1*a + μ2*(a+b) + μ3*(a+c)))
    (hp3 : p3^2*(a - μ2*b - μ3*c + (1+μ1+μ2+μ3)*c) = μ3^2*(μ1*a + μ2*(a+b) + μ3*(a+c)))
    (qn : 0 ≤ q) (hT2 : μ1 ≤ q + μ2 + μ3) (hq : q^2*(μ1*a + μ2*(a+b) + μ3*(a+c)) = a - μ2*b - μ3*c) :
    Red (x/e) (y/e) (e^3) (α0*μ2/α2) (α0*μ3/α3) μ1 μ2 μ3 p1 p2 p3 q := by
  have he := h.e0
  have he' := he.ne'
  obtain ⟨r, hr⟩ : ∃ r, r = x/e := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = y/e := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = e^3 := ⟨_, rfl⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = α0*μ2/α2 := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η, η = α0*μ3/α3 := ⟨_, rfl⟩
  have xr : x = e*r := by rw [hr]; field_simp
  have ys : y = e*s := by rw [hs]; field_simp
  have r0 : 0 < r := by rw [hr]; exact div_pos h.x0 he
  have rs : r < s := by rw [hr, hs]; exact div_lt_div_of_pos_right h.xy he
  have s0 : 0 < s := r0.trans rs
  have s1 : s < 1 := by rw [hs, div_lt_one he]; exact h.ye
  have t0 : 0 < t := by rw [ht]; positivity
  have t1 : t < 1 := by rw [ht]; exact pow_lt_one₀ he.le h.e1 three_ne_zero
  have r1 : r < 1 := rs.trans s1
  have r3 : 0 < r^3 := pow_pos r0 3
  have s3 : 0 < s^3 := pow_pos s0 3
  have r31 : r^3 < 1 := pow_lt_one₀ r0.le r1 three_ne_zero
  have s31 : s^3 < 1 := pow_lt_one₀ s0.le s1 three_ne_zero
  have tr1 : t*r^3 < 1 := mul_lt_one' t0 t1 r3 r31
  have ts1 : t*s^3 < 1 := mul_lt_one' t0 t1 s3 s31
  have hE : E*t = 1 := by rw [ht]; exact h.hE
  have hX : X*(t*r^3) = 1 := by rw [ht, ← mul_pow, ← xr]; exact h.hX
  have hY : Y*(t*s^3) = 1 := by rw [ht, ← mul_pow, ← ys]; exact h.hY
  have hG : 0 < (1+r)^3 := by positivity
  have hG' : 0 < (1+s)^3 := by positivity
  have hd : 0 < (s-r)^3 := pow_pos (sub_pos.mpr rs) 3
  have V0 := h.V0
  have W0 := h.W0
  have Z0 := h.Z0
  have hV : V*(t*(1+r)^3) ≤ 1 := by
    rw [ht, ← mul_pow]
    exact inv_le_one (by positivity) (by have := h.tri_v; rw [xr] at this; linarith) V0 h.hV
  have hW' : W*(t*(1+s)^3) ≤ 1 := by
    rw [ht, ← mul_pow]
    exact inv_le_one (by positivity) (by have := h.tri_w; rw [ys] at this; linarith) W0 h.hW
  have hW : W*(t*(1+r)^3) ≤ 1 := by
    refine le_trans ?_ hW'
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 3) t0.le) W0.le
  have hZ : 1 ≤ Z*(t*(s-r)^3) := by
    rw [ht, ← mul_pow, ← h.hZ]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.z0.le ?_ 3) Z0.le
    have := h.tri_y; rw [xr, ys] at this; linarith
  have zX := h.zeta_X
  have zZ := h.zeta_Z
  have eY := h.eta_Y
  have eZ := h.eta_Z
  have z0 := h.zeta0
  have e0 := h.eta0
  have ze := h.zeta_eta
  have e1 := h.eta1
  rw [← hζ] at zX zZ z0 ze
  rw [← hη] at eY eZ e0 ze e1
  have al0 := h.al0
  have alr : r ≤ α0*(1+r) := by
    have h1 := h.al_lower
    rw [xr] at h1
    have h2 : e*((1-α0)*r) ≤ e*α0 := by linarith
    have h3 := le_of_mul_le_mul_left h2 he
    linarith
  have als : α0*(1+s) ≤ s := by
    have h1 := h.al_upper
    rw [ys] at h1
    have h2 : e*α0 ≤ e*((1-α0)*s) := by linarith
    have h3 := le_of_mul_le_mul_left h2 he
    linarith
  have hN := h.N1_ge
  rw [← hη] at hN
  have ha := h.a0
  have hb := h.b0
  have hc := h.c0
  have m1 := h.m1
  have m2 := h.m2
  have m3 := h.m3
  have hN1 := h.N1_pos
  have hbc : 0 < μ2*b + μ3*c := by positivity
  rw [← hr, ← hs, ← ht, ← hζ, ← hη]
  refine ⟨r0, rs, s1, t0, t1, z0, ze, e1, m1, m2, m3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, p1n, p2n, p3n, hT, ?_, ?_, ?_,
    qn, hT2, ?_, ?_⟩
  · exact red_third r3 s3 tr1 ts1 (h.prod12.symm.trans h.prod13) hX hY hV hW
  · linear_combination (-(t*r^3))*zX - ζ*hX + r^3*hE
  · exact red_zle z0 W0 zZ t0 t1 hd hZ
  · linear_combination (-(t*s^3))*eY - η*hY + s^3*hE
  · exact red_ele e0 e1 t1 hd hG eZ hZ hV
  · exact red_mu1 r0 r1 t1 m1 al0 alr h.mass1_X hX hV
  · -- mu2
    have h1 := h.al2x
    rw [xr] at h1
    have h2 : α2*r ≤ α0 := le_of_mul_le_mul_left (show e*(α2*r) ≤ e*α0 by linarith) he
    rw [hζ, le_div_iff₀ h.al2]
    have h3 := mul_le_mul_of_nonneg_left h2 m2.le
    linarith
  · -- mu3
    have h1 := h.al3y
    rw [ys] at h1
    have h2 : α3*s ≤ α0 := le_of_mul_le_mul_left (show e*(α3*s) ≤ e*α0 by linarith) he
    rw [hη, le_div_iff₀ h.al3]
    have h3 := mul_le_mul_of_nonneg_left h2 m3.le
    linarith
  · exact red_p1 ha hN hp1
  · -- p2le
    rw [hζ]
    refine h.light (M := 1+μ1+μ2+μ3) hb h.b0' r0 h.al2 m2 ?_ h.al2b h.al2b' (by positivity) (by linarith) (by linarith) hp2
    rw [h.g01, h.g12, xr]; ring
  · -- p3le
    rw [hη]
    refine h.light (M := 1+μ1+μ2+μ3) hc h.c0' s0 h.al3 m3 ?_ h.al3c h.al3c' (by positivity) (by linarith) (by linarith) hp3
    rw [h.g01, h.g13, ys]; ring
  · exact red_q ha hb hc m2 m3 hq
  · exact red_hs s0 ts1 m1 als h.mass1_Y hY hW'

end Core
end

end P32A

#print axioms P32A.Core.red

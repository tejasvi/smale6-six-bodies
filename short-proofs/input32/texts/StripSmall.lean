import StripDefs

set_option autoImplicit false

/-! # StripSmall (INPUT 32, the strip): S3, the balls of the small letters and the hat equations

STRIP.md section 5.  `small_of_strip`: T1 in the letters (`e0 .. e3`, `E1`, `E2`) gives the balls of `y0 y1 mu eJ N1 Mp Y1S`
and the four linear equations of the hats `y0h = (y0-1)/om`, `y1h = (y1-1)/om`, `rr = (R-1)/om`, `mh = (mu-1)/om`. -/

namespace P32S

/-- `y^2 D = 1`, `D ≤ D1`, `b^2 D1 ≤ 1`: `b ≤ y`. -/
theorem lo_of {y D D1 b : ℝ} (hy : 0 < y) (h : y^2*D = 1) (hD : D ≤ D1) (hD1 : 0 < D1) (hb : b^2*D1 ≤ 1) : b ≤ y := by
  by_contra hc
  push Not at hc
  have h1 : y^2 < b^2 := pow_lt_pow_left₀ hc hy.le two_ne_zero
  have h2 : y^2*D ≤ y^2*D1 := mul_le_mul_of_nonneg_left hD (sq_nonneg y)
  have h3 : y^2*D1 < b^2*D1 := mul_lt_mul_of_pos_right h1 hD1
  linarith

/-- `y^2 D = 1`, `D0 ≤ D`, `1 ≤ b^2 D0`: `y ≤ b`. -/
theorem hi_of {y D D0 b : ℝ} (h : y^2*D = 1) (hD : D0 ≤ D) (hD0 : 0 < D0) (hb0 : 0 ≤ b) (hb : 1 ≤ b^2*D0) : y ≤ b := by
  by_contra hc
  push Not at hc
  have h1 : b^2 < y^2 := pow_lt_pow_left₀ hc hb0 two_ne_zero
  have h2 : y^2*D0 ≤ y^2*D := mul_le_mul_of_nonneg_left hD (sq_nonneg y)
  have h3 : b^2*D0 < y^2*D0 := mul_lt_mul_of_pos_right h1 hD0
  linarith

theorem sign_bd {s x b : ℝ} (hs : s = 1 ∨ s = -1) (h0 : 0 ≤ x) (hb : x ≤ b) : -b ≤ s*x ∧ s*x ≤ b := by
  rcases hs with rfl | rfl
  · constructor <;> linarith
  · constructor <;> linarith

/-- The hat equations: pure algebra, times `om`. -/
theorem hats_alg {om ve2 ue3 l2 l3 a2 a3 R y0 y1 y2 y3 mu s2 s3 t2 t3 y0h y1h rr mh : ℝ} (hom : om ≠ 0)
    (hl2 : l2 = om*ve2) (hl3 : l3 = om*ue3) (h0 : om*y0h = y0 - 1) (h1 : om*y1h = y1 - 1) (hr : om*rr = R - 1)
    (hm : om*mh = mu - 1) (e0 : y0^2*(1 + l2*(1+a2) + l3*(1+a3)) = 1) (e1 : y1^2*(R - l2*a2 - l3*a3) = 1)
    (E1 : mu*R*y0 = y1 + s2*l2*y2 + s3*l3*y3) (E2 : R*y0 = mu*(y1 + t2*l2*y2 + t3*l3*y3)) :
    y0h*(1+y0) + (ve2*(1+a2) + ue3*(1+a3))*y0^2 = 0 ∧ y1h*(1+y1) + (rr - (ve2*a2 + ue3*a3))*y1^2 = 0 ∧
      rr*mu*y0 + mh*y0 + y0h = y1h + (s2*(ve2*y2) + s3*(ue3*y3)) ∧
      rr*y0 + y0h = mh*(y1 + t2*l2*y2 + t3*l3*y3) + y1h + (t2*(ve2*y2) + t3*(ue3*y3)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply mul_left_cancel₀ hom
  · linear_combination (1+y0)*h0 + e0 - (1+a2)*y0^2*hl2 - (1+a3)*y0^2*hl3
  · linear_combination (1+y1)*h1 + y1^2*hr + e1 + a2*y1^2*hl2 + a3*y1^2*hl3
  · linear_combination mu*y0*hr + y0*hm + h0 - h1 + E1 + s2*y2*hl2 + s3*y3*hl3
  · linear_combination y0*hr + h0 - (y1 + t2*l2*y2 + t3*l3*y3)*hm - h1 + E2 + t2*y2*hl2 + t3*y3*hl3

section
variable {T S c v L R l2 l3 t u x12 x13 x02 x03 J : ℝ}

theorem Strip.S_lt (h : Strip T S c v L R l2 l3 t u x12 x13 x02 x03 J) : -1 < S ∧ S < 1 := by
  have h1 : S^2 < 1 := by have := h.sc; have := pow_pos h.c0 2; linarith
  exact abs_lt.mp ((sq_lt_one_iff_abs_lt_one S).mp h1)

theorem Strip.om0 (h : Strip T S c v L R l2 l3 t u x12 x13 x02 x03 J) : 0 < (u+v)^2*c^3 :=
  mul_pos (pow_pos (add_pos h.u0 h.v0) 2) (pow_pos h.c0 3)

/-- bounds of the null coordinates of bodies 2 and 3 -/
theorem Strip.a_bd (h : Strip T S c v L R l2 l3 t u x12 x13 x02 x03 J) :
    0 < t - u*(1+S) ∧ t - u*(1+S) ≤ 7/10 ∧ 0 < t + v*(1+S) ∧ t + v*(1+S) ≤ 8772/10000 := by
  obtain ⟨s0, s1⟩ := h.S_lt
  have h1 : 0 < u*(1+S) := mul_pos h.u0 (by linarith)
  have h2 : 0 < v*(1+S) := mul_pos h.v0 (by linarith)
  have h3 : v*(1+S) ≤ v*2 := mul_le_mul_of_nonneg_left (by linarith) h.v0.le
  have := h.t0; have := h.t1; have := h.v1
  exact ⟨h.a2p, by linarith, by linarith, by linarith⟩

/-- `eJ = 1 + L w^3`, `w = (u+v) c ≤ .083` -/
theorem Strip.eJ_bd (h : Strip T S c v L R l2 l3 t u x12 x13 x02 x03 J) :
    1 ≤ 1 + L*((u+v)^3*c^3) ∧ 1 + L*((u+v)^3*c^3) ≤ 10006/10000 := by
  have w0 : 0 < (u+v)*c := mul_pos (add_pos h.u0 h.v0) h.c0
  have h1 : ((u+v)*c)^3 ≤ (83/1000)^3 := pow_le_pow_left₀ w0.le h.w1 3
  have h2 : (u+v)^3*c^3 = ((u+v)*c)^3 := by ring
  have h3 : 0 < ((u+v)*c)^3 := pow_pos w0 3
  have L0 : 0 < L := by linarith [h.L0]
  have h4 : L*((u+v)*c)^3 ≤ 1*(83/1000)^3 := mul_le_mul h.L1.le h1 h3.le (by norm_num)
  have h5 : (1:ℝ)*(83/1000)^3 ≤ 6/10000 := by norm_num
  rw [h2]
  exact ⟨by linarith [mul_pos L0 h3], by linarith⟩

/-- **S3**: the balls of the small letters and the hat equations. -/
theorem small_of_strip {y0 y1 y2 y3 mu s2 s3 t2 t3 a2 a3 N1 Mp : ℝ}
    (h : Strip T S c v L R l2 l3 t u x12 x13 x02 x03 J)
    (y0p : 0 < y0) (y1p : 0 < y1) (y2p : 0 < y2) (y3p : 0 < y3) (mup : 0 < mu)
    (hs2 : s2 = 1 ∨ s2 = -1) (hs3 : s3 = 1 ∨ s3 = -1) (ht2 : t2 = 1 ∨ t2 = -1) (ht3 : t3 = 1 ∨ t3 = -1)
    (ha2 : a2 = t - u*(1+S)) (ha3 : a3 = t + v*(1+S)) (hN1 : N1 = R - l2*a2 - l3*a3) (hMp : Mp = R + 1 + l2 + l3)
    (e0 : y0^2*(1 + l2*(1+a2) + l3*(1+a3)) = 1) (e1 : y1^2*N1 = 1) (e2 : y2^2*(N1 + Mp*a2) = 1)
    (e3 : y3^2*(N1 + Mp*a3) = 1)
    (E1 : mu*R*y0 = y1 + s2*l2*y2 + s3*l3*y3) (E2 : R*y0 = mu*(y1 + t2*l2*y2 + t3*l3*y3)) :
    ((9982/10000 ≤ y0 ∧ y0 ≤ 1) ∧ (9985/10000 ≤ y1 ∧ y1 ≤ 10019/10000) ∧ (9978/10000 ≤ mu ∧ mu ≤ 10022/10000) ∧
      (1 ≤ 1 + L*((u+v)^3*c^3) ∧ 1 + L*((u+v)^3*c^3) ≤ 10006/10000) ∧ (9964/10000 ≤ N1 ∧ N1 ≤ 1003/1000) ∧
      (1998/1000 ≤ Mp ∧ Mp ≤ 20051/10000) ∧
      (9964/10000 ≤ y1 + t2*l2*y2 + t3*l3*y3 ∧ y1 + t2*l2*y2 + t3*l3*y3 ≤ 1004/1000)) ∧
    (∀ om ve2 ue3 y0h y1h rr mh : ℝ, om = (u+v)^2*c^3 → ve2 = v*(x13^3-L)*J → ue3 = u*(x12^3-L)*J →
      y0h = (y0-1)/om → y1h = (y1-1)/om → rr = (R-1)/om → mh = (mu-1)/om →
      y0h*(1+y0) + (ve2*(1+a2) + ue3*(1+a3))*y0^2 = 0 ∧ y1h*(1+y1) + (rr - (ve2*a2 + ue3*a3))*y1^2 = 0 ∧
        rr*mu*y0 + mh*y0 + y0h = y1h + (s2*(ve2*y2) + s3*(ue3*y3)) ∧
        rr*y0 + y0h = mh*(y1 + t2*l2*y2 + t3*l3*y3) + y1h + (t2*(ve2*y2) + t3*(ue3*y3))) := by
  obtain ⟨a20, a21, a30, a31⟩ := h.a_bd
  rw [← ha2] at a20 a21
  rw [← ha3] at a30 a31
  have R0 := h.R0
  have R1 := h.R1
  have l20 := h.l2p
  have l30 := h.l3p
  have l21 := h.l2le
  have l31 := h.l3le
  have R0' : 0 ≤ R/1000 := by linarith
  -- products with the light masses
  have p1 : l2*(1+a2) ≤ 1003/1000000*(17/10) := mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  have p2 : l3*(1+a3) ≤ 1003/1000000*(18772/10000) := mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  have p3 : 0 < l2*(1+a2) := mul_pos l20 (by linarith)
  have p4 : 0 < l3*(1+a3) := mul_pos l30 (by linarith)
  have p5 : l2*a2 ≤ R/1000*(7/10) := mul_le_mul l21 a21 a20.le R0'
  have p6 : l3*a3 ≤ R/1000*(8772/10000) := mul_le_mul l31 a31 a30.le R0'
  have p7 : 0 < l2*a2 := mul_pos l20 a20
  have p8 : 0 < l3*a3 := mul_pos l30 a30
  -- N1, Mp
  have n0 : 9964/10000 ≤ N1 := by rw [hN1]; linarith
  have n1 : N1 ≤ 1003/1000 := by rw [hN1]; linarith
  have q0 : 1998/1000 ≤ Mp := by rw [hMp]; linarith
  have q1 : Mp ≤ 20051/10000 := by rw [hMp]; linarith
  -- y0, y1, y2, y3
  have b00 : 9982/10000 ≤ y0 := lo_of (D1 := 1003589/1000000) y0p e0 (by linarith) (by norm_num) (by norm_num)
  have b01 : y0 ≤ 1 := hi_of (D0 := 1) e0 (by linarith) (by norm_num) (by norm_num) (by norm_num)
  have b10 : 9985/10000 ≤ y1 := lo_of y1p e1 n1 (by norm_num) (by norm_num)
  have b11 : y1 ≤ 10019/10000 := hi_of e1 n0 (by norm_num) (by norm_num) (by norm_num)
  have b21 : y2 ≤ 10019/10000 :=
    hi_of e2 (by have := mul_pos (show 0 < Mp by linarith) a20; linarith : (9964/10000:ℝ) ≤ _) (by norm_num) (by norm_num)
      (by norm_num)
  have b31 : y3 ≤ 10019/10000 :=
    hi_of e3 (by have := mul_pos (show 0 < Mp by linarith) a30; linarith : (9964/10000:ℝ) ≤ _) (by norm_num) (by norm_num)
      (by norm_num)
  have r2 : l2*y2 ≤ 1005/1000000 := by
    calc l2*y2 ≤ 1003/1000000*(10019/10000) := mul_le_mul (by linarith) b21 y2p.le (by norm_num)
      _ ≤ 1005/1000000 := by norm_num
  have r3 : l3*y3 ≤ 1005/1000000 := by
    calc l3*y3 ≤ 1003/1000000*(10019/10000) := mul_le_mul (by linarith) b31 y3p.le (by norm_num)
      _ ≤ 1005/1000000 := by norm_num
  have r20 : 0 ≤ l2*y2 := (mul_pos l20 y2p).le
  have r30 : 0 ≤ l3*y3 := (mul_pos l30 y3p).le
  obtain ⟨g1, g2⟩ := sign_bd hs2 r20 r2
  obtain ⟨g3, g4⟩ := sign_bd hs3 r30 r3
  obtain ⟨g5, g6⟩ := sign_bd ht2 r20 r2
  obtain ⟨g7, g8⟩ := sign_bd ht3 r30 r3
  obtain ⟨Y, hY⟩ : ∃ Y, Y = y1 + t2*l2*y2 + t3*l3*y3 := ⟨_, rfl⟩
  obtain ⟨Y', hY'⟩ : ∃ Y', Y' = y1 + s2*l2*y2 + s3*l3*y3 := ⟨_, rfl⟩
  have k1 : y1 - 201/100000 ≤ Y := by rw [hY]; linarith
  have k2 : Y ≤ y1 + 201/100000 := by rw [hY]; linarith
  have k3 : y1 - 201/100000 ≤ Y' := by rw [hY']; linarith
  have k4 : Y' ≤ y1 + 201/100000 := by rw [hY']; linarith
  have Y0 : 0 < Y := by linarith
  have hmu : Y' = mu^2*Y := by
    rw [← hY] at E2
    rw [← hY'] at E1
    calc Y' = mu*(R*y0) := by rw [← E1]; ring
      _ = mu^2*Y := by rw [E2]; ring
  have m1 : mu ≤ 10022/10000 := by
    by_contra hc
    push Not at hc
    have h1 : (10022/10000)^2 ≤ mu^2 := pow_le_pow_left₀ (by norm_num) hc.le 2
    have h2 : (10022/10000)^2*Y ≤ mu^2*Y := mul_le_mul_of_nonneg_right h1 Y0.le
    have h3 : (100440484/100000000:ℝ) = (10022/10000)^2 := by norm_num
    rw [← h3, ← hmu] at h2
    linarith
  have m0 : 9978/10000 ≤ mu := by
    by_contra hc
    push Not at hc
    have h1 : mu^2 ≤ (9978/10000)^2 := pow_le_pow_left₀ mup.le hc.le 2
    have h2 : mu^2*Y ≤ (9978/10000)^2*Y := mul_le_mul_of_nonneg_right h1 Y0.le
    have h3 : (99560484/100000000:ℝ) = (9978/10000)^2 := by norm_num
    rw [← h3, ← hmu] at h2
    linarith
  refine ⟨⟨⟨b00, b01⟩, ⟨b10, b11⟩, ⟨m0, m1⟩, h.eJ_bd, ⟨n0, n1⟩, ⟨q0, q1⟩, ?_, ?_⟩, ?_⟩
  · rw [← hY]; linarith
  · rw [← hY]; linarith
  · intro om ve2 ue3 y0h y1h rr mh hom hve hue h0 h1 hr hm
    have om0 : om ≠ 0 := by rw [hom]; exact h.om0.ne'
    rw [hN1] at e1
    exact hats_alg om0 (by rw [hom, hve]; exact h.hl2) (by rw [hom, hue]; exact h.hl3) (by rw [h0]; field_simp)
      (by rw [h1]; field_simp) (by rw [hr]; field_simp) (by rw [hm]; field_simp) e0 e1 E1 E2

end

end P32S

#print axioms P32S.small_of_strip

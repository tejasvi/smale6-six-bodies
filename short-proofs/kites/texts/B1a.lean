import KD

set_option autoImplicit false

/-!
# B1a.lean: from the real equations of a scaled symmetric core to `KS.KD`

`degen`: `Ph02^3 = 1` is impossible under HoldC and the positive axis. `exists_KD`: the numbers `T, u, v` exist and all fields of `KD` hold.
Only the real rows and distances are used (no theorem of Dziobek).
-/

namespace KSB

open KS

theorem cube_eq_one {a : ℝ} (h : a ^ 3 = 1) : a = 1 := by
  have h1 : (a - 1) * (a ^ 2 + a + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h1 with h2 | h2
  · linarith
  · nlinarith [sq_nonneg (a + 1 / 2)]

theorem re_le_one {a b : ℝ} (h1 : a ^ 3 - 3 * a * b ^ 2 = 1) (h2 : 3 * a ^ 2 * b - b ^ 3 = 0) : a ≤ 1 := by
  by_contra h
  have h' : 1 < a := not_le.mp h
  have h3 : 1 < a ^ 3 := by nlinarith [sq_nonneg (a - 1), sq_nonneg a]
  have h4 : b * (3 * a ^ 2 - b ^ 2) = 0 := by linear_combination h2
  rcases mul_eq_zero.mp h4 with h5 | h5
  · rw [h5] at h1; nlinarith
  · have h6 : b ^ 2 = 3 * a ^ 2 := by linarith
    rw [h6] at h1; nlinarith

/-- the stratum `Ph02^3 = 1` (then `Ph23 = 1`) is excluded by HoldC and the positive axis -/
theorem degen {m n pi g a2 b2 a3 b3 x2 x3 W3 C D : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hpi : pi ≠ 0) (hA : a2 ^ 3 - 3 * a2 * b2 ^ 2 = 1) (hB : 3 * a2 ^ 2 * b2 - b2 ^ 3 = 0)
    (hC : a3 ^ 3 - 3 * a3 * b3 ^ 2 = 1 + C) (hD : 3 * a3 ^ 2 * b3 - b3 ^ 3 = D)
    (ht3 : g ^ 3 - 1 = 0) (z3 : C * x3 + D = 0) (w3 : C * W3 + D = 0)
    (z0 : 2 * (pi ^ 3 - 1) + n * (C - D * x3) = 0)
    (d3r : (a3 ^ 2 - b3 ^ 2) * (x3 * W3 - 1) + 2 * a3 * b3 * (x3 + W3) = -4 * pi ^ 2)
    (d3i : 2 * a3 * b3 * (x3 * W3 - 1) - (a3 ^ 2 - b3 ^ 2) * (x3 + W3) = 0)
    (kz2 : 0 < 2 * x2 + n * (x2 - x3)) (kz3 : 0 < 2 * x3 - m * (x2 - x3))
    (hH : 1 + 2 * m + 2 * n + m * n < pi + 2 * m * a2 + 2 * n * a3 + m * n * g) : False := by
  have hg : g = 1 := cube_eq_one (by linarith)
  have ha2 : a2 ≤ 1 := re_le_one hA hB
  have hma : m * a2 ≤ m := by nlinarith
  rw [hg] at hH
  by_cases hC0 : C = 0
  · rw [hC0] at z3 hC z0
    have hD0 : D = 0 := by linarith
    rw [hD0] at hD z0
    have hp1 : pi = 1 := cube_eq_one (by linarith)
    have ha3 : a3 ≤ 1 := re_le_one (by linarith) hD
    have hna : n * a3 ≤ n := by nlinarith
    rw [hp1] at hH
    linarith
  · have hx : W3 = x3 := by
      have h1 : C * (W3 - x3) = 0 := by linear_combination w3 - z3
      have h2 := (mul_eq_zero.mp h1).resolve_left hC0
      linarith
    rw [hx] at d3r d3i
    have hDe : D = -(C * x3) := by linarith
    have hpp : 0 < pi ^ 2 := by positivity
    have hrs : (a3 * x3 + b3) * (a3 - b3 * x3) = 0 := by linear_combination (-1 / 2) * d3i
    have hsr : (a3 - b3 * x3) ^ 2 - (a3 * x3 + b3) ^ 2 = 4 * pi ^ 2 := by linear_combination (-1) * d3r
    have hr : a3 * x3 + b3 = 0 := by
      rcases mul_eq_zero.mp hrs with h | h
      · exact h
      · exfalso
        have h1 : -(a3 * x3 + b3) ^ 2 = 4 * pi ^ 2 := by linear_combination hsr - (a3 - b3 * x3) * h
        have h2 := sq_nonneg (a3 * x3 + b3)
        linarith
    have hb3 : b3 = -(a3 * x3) := by linarith
    rw [hr] at hsr
    rw [hb3] at hC hD hsr
    rw [hDe] at hD z0
    have hq : a3 ^ 2 * (1 + x3 ^ 2) ^ 2 = 4 * pi ^ 2 := by linear_combination hsr
    have h3 : x3 * (a3 ^ 3 * (x3 ^ 2 - 3) + C) = 0 := by linear_combination hD
    rcases mul_eq_zero.mp h3 with h4 | h4
    · rw [h4] at kz2 kz3
      have h5 : 0 < x2 := by
        by_contra h
        have h6 : (2 + n) * x2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.mp h)
        linarith
      have h7 : 0 < m * x2 := mul_pos hm h5
      linarith
    · have hCe : C = a3 ^ 3 * (3 - x3 ^ 2) := by linarith
      rw [hCe] at hC z0
      have h6 : a3 ^ 3 * (1 + x3 ^ 2) = -1 / 2 := by linear_combination (-1 / 2) * hC
      have ha3 : a3 < 0 := by
        by_contra h
        have h7 : 0 ≤ a3 := not_lt.mp h
        have h8 : 0 ≤ a3 ^ 3 * (1 + x3 ^ 2) := by positivity
        linarith
      have hz : 2 * (pi ^ 3 - 1) = n / 2 * (3 - x3 ^ 2) := by
        linear_combination z0 - n * (3 - x3 ^ 2) * h6
      have hna : n * a3 < 0 := mul_neg_of_pos_of_neg hn ha3
      have hp1 : 1 < pi := by linarith
      have hp3 : 1 < pi ^ 3 := one_lt_pow₀ hp1 (by norm_num)
      have hx3 : x3 ^ 2 < 3 := by
        by_contra h
        have h9 : n / 2 * (3 - x3 ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [not_lt.mp h])
        linarith
      have h10 : 256 * pi ^ 6 = (1 + x3 ^ 2) ^ 4 := by
        have e1 : 64 * pi ^ 6 = (a3 ^ 2 * (1 + x3 ^ 2) ^ 2) ^ 3 := by rw [hq]; ring
        have e2 : (a3 ^ 2 * (1 + x3 ^ 2) ^ 2) ^ 3 = (a3 ^ 3 * (1 + x3 ^ 2)) ^ 2 * (1 + x3 ^ 2) ^ 4 := by ring
        rw [e2, h6] at e1
        linarith
      have h11 : (1 + x3 ^ 2) ^ 4 < 4 ^ 4 := by
        apply pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
      have h12 : 1 < pi ^ 6 := one_lt_pow₀ hp1 (by norm_num)
      norm_num at h11
      linarith

/-- The real equations of a scaled symmetric core give a `KD`. `A + i B = Ph02^3 - 1`, `C + i D = Ph03^3 - 1`. -/
theorem exists_KD {m n pi g a2 b2 a3 b3 x2 x3 W2 W3 A B C D : ℝ} (hm : 0 < m) (hn : 0 < n) (hpi : pi ≠ 0)
    (hA : a2 ^ 3 - 3 * a2 * b2 ^ 2 = 1 + A) (hB : 3 * a2 ^ 2 * b2 - b2 ^ 3 = B)
    (hC : a3 ^ 3 - 3 * a3 * b3 ^ 2 = 1 + C) (hD : 3 * a3 ^ 2 * b3 - b3 ^ 3 = D)
    (z2 : 2 * (A * x2 + B) + n * (g ^ 3 - 1) * (x2 - x3) = 0)
    (z3 : 2 * (C * x3 + D) - m * (g ^ 3 - 1) * (x2 - x3) = 0)
    (z0 : 2 * (pi ^ 3 - 1) + m * (A - B * x2) + n * (C - D * x3) = 0)
    (w2 : 2 * (A * W2 + B) + n * (g ^ 3 - 1) * (W2 - W3) = 0)
    (w3 : 2 * (C * W3 + D) - m * (g ^ 3 - 1) * (W2 - W3) = 0)
    (w0 : 2 * (pi ^ 3 - 1) + m * (A - B * W2) + n * (C - D * W3) = 0)
    (d2r : (a2 ^ 2 - b2 ^ 2) * (x2 * W2 - 1) + 2 * a2 * b2 * (x2 + W2) = -4 * pi ^ 2)
    (d2i : 2 * a2 * b2 * (x2 * W2 - 1) - (a2 ^ 2 - b2 ^ 2) * (x2 + W2) = 0)
    (d3r : (a3 ^ 2 - b3 ^ 2) * (x3 * W3 - 1) + 2 * a3 * b3 * (x3 + W3) = -4 * pi ^ 2)
    (d3i : 2 * a3 * b3 * (x3 * W3 - 1) - (a3 ^ 2 - b3 ^ 2) * (x3 + W3) = 0)
    (d23 : g ^ 2 * ((x2 - x3) * (W2 - W3)) = -4 * pi ^ 2)
    (kz2 : 0 < 2 * x2 + n * (x2 - x3)) (kz3 : 0 < 2 * x3 - m * (x2 - x3))
    (hH : 1 + 2 * m + 2 * n + m * n < pi + 2 * m * a2 + 2 * n * a3 + m * n * g)
    (hNR : ¬ (b2 = 0 ∧ b3 = 0 ∧ W2 = -x2 ∧ W3 = -x3)) :
    ∃ k : KD, k.m = m ∧ k.n = n ∧ k.pi = pi ∧ k.g = g ∧ k.a2 = a2 ∧ k.b2 = b2 ∧ k.a3 = a3 ∧ k.b3 = b3 ∧
      k.x2 = x2 ∧ k.x3 = x3 ∧ k.W2 = W2 ∧ k.W3 = W3 := by
  have hpp : 0 < pi ^ 2 := by positivity
  -- the two differences have opposite signs
  have hneg : (x2 - x3) * (W2 - W3) < 0 := by
    by_contra h
    have h1 : 0 ≤ g ^ 2 * ((x2 - x3) * (W2 - W3)) := mul_nonneg (sq_nonneg g) (not_lt.mp h)
    linarith
  have hx23 : x2 - x3 ≠ 0 := by
    intro h; rw [h, zero_mul] at hneg; exact lt_irrefl 0 hneg
  have hde : (x2 - W2) - (x3 - W3) ≠ 0 := by
    intro h
    have h1 : W2 - W3 = x2 - x3 := by linarith
    rw [h1] at hneg
    have h2 := mul_self_nonneg (x2 - x3)
    linarith
  -- differences of the rows
  have e1 : 2 * A * (x2 - W2) + n * (g ^ 3 - 1) * ((x2 - W2) - (x3 - W3)) = 0 := by linear_combination z2 - w2
  have e2 : 2 * C * (x3 - W3) - m * (g ^ 3 - 1) * ((x2 - W2) - (x3 - W3)) = 0 := by linear_combination z3 - w3
  have e3 : m * B * (x2 - W2) + n * D * (x3 - W3) = 0 := by linear_combination w0 - z0
  -- `t3 = 0` leads to the degenerate strata
  have ht3 : g ^ 3 - 1 ≠ 0 := by
    intro h0
    rw [h0] at e1 e2 z2 z3 w2 w3
    have f1 : A * (x2 - W2) = 0 := by linarith
    have f2 : C * (x3 - W3) = 0 := by linarith
    by_cases h2 : x2 - W2 = 0
    · have h3 : x3 - W3 ≠ 0 := by
        intro h3; apply hde; rw [h2, h3, sub_zero]
      have hC0 : C = 0 := (mul_eq_zero.mp f2).resolve_right h3
      have hD0 : D = 0 := by rw [hC0] at z3; linarith
      rw [hC0] at hC; rw [hD0] at hD
      refine degen (m := n) (n := m) (g := g) (x2 := x3) (x3 := x2) (W3 := W2) (C := A) (D := B) hn hm hpi (by linarith) hD hA hB h0
        (by linarith) (by linarith) ?_ d2r d2i ?_ ?_ ?_
      · rw [hC0, hD0] at z0; linarith
      · linarith
      · linarith
      · linarith
    · have hA0 : A = 0 := (mul_eq_zero.mp f1).resolve_right h2
      have hB0 : B = 0 := by rw [hA0] at z2; linarith
      rw [hA0] at hA; rw [hB0] at hB
      refine degen (m := m) (n := n) (g := g) (x2 := x2) (x3 := x3) (W3 := W3) (C := C) (D := D) hm hn hpi (by linarith) hB hC hD h0
        (by linarith) (by linarith) ?_ d3r d3i kz2 kz3 hH
      rw [hA0, hB0] at z0; linarith
  have hA0 : A ≠ 0 := by
    intro h; rw [h] at e1
    have : n * (g ^ 3 - 1) * ((x2 - W2) - (x3 - W3)) = 0 := by linarith
    exact (mul_ne_zero (mul_ne_zero hn.ne' ht3) hde) this
  have hC0 : C ≠ 0 := by
    intro h; rw [h] at e2
    have : m * (g ^ 3 - 1) * ((x2 - W2) - (x3 - W3)) = 0 := by linarith
    exact (mul_ne_zero (mul_ne_zero hm.ne' ht3) hde) this
  have hd2 : x2 - W2 ≠ 0 := by
    intro h; rw [h] at e1
    have h1 : (0 - (x3 - W3)) ≠ 0 := by intro h1; apply hde; rw [h]; exact h1
    have : n * (g ^ 3 - 1) * (0 - (x3 - W3)) = 0 := by linarith
    exact (mul_ne_zero (mul_ne_zero hn.ne' ht3) h1) this
  -- the two numbers are on one line through 0
  have hcol : A * D = B * C := by
    have h1 : m * (x2 - W2) * (A * D - B * C) = 0 := by
      linear_combination (m * D / 2) * e1 + (n * D / 2) * e2 - C * e3
    have h2 := (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hm.ne' hd2)
    linarith
  obtain ⟨T, hT⟩ : ∃ T : ℝ, B = A * T := ⟨B / A, by field_simp⟩
  have hDT : D = C * T := by
    have : A * (D - C * T) = 0 := by rw [hT] at hcol; linear_combination hcol
    have := (mul_eq_zero.mp this).resolve_left hA0
    linarith
  rw [hT] at hB z2 w2 z0 w0
  rw [hDT] at hD z3 w3 z0 w0
  have ht : (pi ^ 3 - 1) * (g ^ 3 - 1) = A * C * (1 + T ^ 2) := by
    have h1 : (x2 - x3) * ((pi ^ 3 - 1) * (g ^ 3 - 1) - A * C * (1 + T ^ 2)) = 0 := by
      linear_combination ((g ^ 3 - 1) * (x2 - x3) / 2) * z0 + (A * (1 - T * x2) / 2) * z3 - (C * (1 - T * x3) / 2) * z2
    have := (mul_eq_zero.mp h1).resolve_left hx23
    linarith
  have ht0 : pi ^ 3 - 1 ≠ 0 := by
    intro h; rw [h, zero_mul] at ht
    have h1 : 0 < 1 + T ^ 2 := by positivity
    exact (mul_ne_zero (mul_ne_zero hA0 hC0) h1.ne') ht.symm
  -- `T = 0` forces a real core
  have hreal : ∀ {a b x w y w' : ℝ} (U c : ℝ), U ≠ 0 → 3 * a ^ 2 * b - b ^ 3 = 0 →
      2 * (U * x) + c * (x - y) = 0 → 2 * (U * w) + c * (w - w') = 0 → (x - y) * (w - w') < 0 →
      (a ^ 2 - b ^ 2) * (x * w - 1) + 2 * a * b * (x + w) = -4 * pi ^ 2 →
      2 * a * b * (x * w - 1) - (a ^ 2 - b ^ 2) * (x + w) = 0 → b = 0 ∧ w = -x := by
    intro a b x w y w' U c hU hb hx hw hxw hr hi
    have hxw0 : x * w ≤ 0 := by
      have h1 : (2 * U) ^ 2 * (x * w) = c ^ 2 * ((x - y) * (w - w')) := by
        linear_combination (2 * U * w) * hx - (c * (x - y)) * hw
      have h2 : c ^ 2 * ((x - y) * (w - w')) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hxw.le
      have h3 : 0 < (2 * U) ^ 2 := by positivity
      by_contra h
      have h4 := mul_pos h3 (not_le.mp h)
      linarith
    have hb0 : b = 0 := by
      by_contra hb0
      have h1 : b * (3 * a ^ 2 - b ^ 2) = 0 := by linear_combination hb
      have h2 : b ^ 2 = 3 * a ^ 2 := by
        have := (mul_eq_zero.mp h1).resolve_left hb0; linarith
      have ha : 0 < a ^ 2 := by
        have : 0 < b ^ 2 := by positivity
        linarith
      have h3 : (x * w - 1) * ((a ^ 2 - b ^ 2) ^ 2 + 4 * (a ^ 2 * b ^ 2)) = -4 * pi ^ 2 * (a ^ 2 - b ^ 2) := by
        linear_combination (a ^ 2 - b ^ 2) * hr + (2 * a * b) * hi
      rw [h2] at h3
      have h4 : a ^ 2 * (2 * a ^ 2 * (x * w - 1) - pi ^ 2) = 0 := by linear_combination h3 / 8
      have h5 := (mul_eq_zero.mp h4).resolve_left ha.ne'
      have h6 : a ^ 2 * (x * w - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith)
      linarith
    refine ⟨hb0, ?_⟩
    rw [hb0] at hr hi
    have ha : a ^ 2 ≠ 0 := by
      intro h; rw [h] at hr; norm_num at hr; exact hpi hr
    have h1 : a ^ 2 * (x + w) = 0 := by linear_combination -hi
    have := (mul_eq_zero.mp h1).resolve_left ha
    linarith
  have hT0 : T ≠ 0 := by
    intro h
    apply hNR
    have r2 := hreal (a := a2) (b := b2) (x := x2) (w := W2) (y := x3) (w' := W3) A (n * (g ^ 3 - 1)) hA0
      (by rw [hB, h, mul_zero]) (by rw [h] at z2; linarith) (by rw [h] at w2; linarith) hneg d2r d2i
    have r3 := hreal (a := a3) (b := b3) (x := x3) (w := W3) (y := x2) (w' := W2) C (m * (g ^ 3 - 1)) hC0
      (by rw [hD, h, mul_zero]) (by rw [h] at z3; linarith) (by rw [h] at w3; linarith)
      (by linarith) d3r d3i
    exact ⟨r2.1, r3.1, r2.2, r3.2⟩
  exact ⟨{
    m := m, n := n, pi := pi, g := g, T := T, u := A, v := C, a2 := a2, b2 := b2, a3 := a3, b3 := b3
    x2 := x2, x3 := x3, W2 := W2, W3 := W3, hm := hm, hn := hn, hT := hT0, hu := hA0, hv := hC0, ht0 := ht0, ht3 := ht3
    c2r := hA, c2i := hB, c3r := hC, c3i := hD, ht := ht, d2r := d2r, d2i := d2i, d3r := d3r, d3i := d3i, d23 := d23
    f2z := (by linear_combination z2), f2w := (by linear_combination w2), f3z := (by linear_combination z3)
    f3w := (by linear_combination w3), kz2 := kz2, kz3 := kz3, hH := hH },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end KSB

#print axioms KSB.exists_KD

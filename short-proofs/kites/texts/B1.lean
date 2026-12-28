import MD
import B1a
import KF

set_option autoImplicit false

/-!
# B1.lean: the full proof's symmetric core gives a `KS.KD`

`Frame k m0 c c' q Z W P`: the core written in the numbers of `k` (scales `c > 0 > c'` of the positions, `q` of the pair numbers, `q^3 = m0 M`).
`kd_of_core`: for `Im Z0 > 0`. `swap01_core`: if `Im Z0 < 0`, exchange the bodies 0 and 1 (`Z o s`, `W o s`, `P o s`, `s = Equiv.swap 0 1`), the hypotheses stay.
-/

namespace KSB

open KS KSM

/-- the core `(Z, W, P)` with masses `(m0, m0, m0 m, m0 n)` in the numbers of `k` -/
structure Frame (k : KD) (m0 c c' q : ℝ) (Z W : Fin 4 → ℂ) (P : Fin 4 → Fin 4 → ℂ) : Prop where
  hm0 : 0 < m0
  hq : 0 < q
  hq3 : q ^ 3 = m0 * k.M
  hc : 0 < c
  hc' : c' < 0
  hcc : c * c' * (k.K * k.M ^ 2) = -q ^ 2
  hZ0 : Z 0 = (c : ℂ) * ((k.z0 : ℂ) + (k.M : ℂ) * Complex.I)
  hZ1 : Z 1 = (c : ℂ) * ((k.z0 : ℂ) - (k.M : ℂ) * Complex.I)
  hZ2 : Z 2 = (c : ℂ) * (k.z2 : ℂ)
  hZ3 : Z 3 = (c : ℂ) * (k.z3 : ℂ)
  hW0 : W 0 = (c' : ℂ) * ((k.w0 : ℂ) + (k.M : ℂ) * Complex.I)
  hW1 : W 1 = (c' : ℂ) * ((k.w0 : ℂ) - (k.M : ℂ) * Complex.I)
  hW2 : W 2 = (c' : ℂ) * (k.w2 : ℂ)
  hW3 : W 3 = (c' : ℂ) * (k.w3 : ℂ)
  hP01 : (q : ℂ) * P 0 1 = (k.pi : ℂ)
  hP23 : (q : ℂ) * P 2 3 = (k.g : ℂ)
  hP02 : (q : ℂ) * P 0 2 = (k.a2 : ℂ) + (k.b2 : ℂ) * Complex.I
  hP12 : (q : ℂ) * P 1 2 = (k.a2 : ℂ) - (k.b2 : ℂ) * Complex.I
  hP03 : (q : ℂ) * P 0 3 = (k.a3 : ℂ) + (k.b3 : ℂ) * Complex.I
  hP13 : (q : ℂ) * P 1 3 = (k.a3 : ℂ) - (k.b3 : ℂ) * Complex.I
  hsym : ∀ i j, P i j = P j i

/-! ### real and imaginary parts of the rows and distances -/

theorem row0_parts {m0 m2 m3 : ℝ} (hm0 : m0 ≠ 0) {zr zi z2 z3 : ℝ} {c01 c02 c03 : ℂ}
    (h : (m0 : ℂ) * ⟨zr, zi⟩ - ((m0 : ℂ) * (m0 : ℂ) * c01 * ((⟨zr, zi⟩ : ℂ) - ⟨zr, -zi⟩) + (m0 : ℂ) * (m2 : ℂ) * c02 * ((⟨zr, zi⟩ : ℂ) - ⟨z2, 0⟩) +
      (m0 : ℂ) * (m3 : ℂ) * c03 * ((⟨zr, zi⟩ : ℂ) - ⟨z3, 0⟩)) = 0) :
    zr - (-(2 * m0 * (c01.im * zi)) + m2 * (c02.re * (zr - z2) - c02.im * zi) + m3 * (c03.re * (zr - z3) - c03.im * zi)) = 0 ∧
    zi - (2 * m0 * (c01.re * zi) + m2 * (c02.re * zi + c02.im * (zr - z2)) + m3 * (c03.re * zi + c03.im * (zr - z3))) = 0 := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_re, Complex.zero_im] at hr hi
  constructor
  · apply mul_left_cancel₀ hm0; linear_combination hr
  · apply mul_left_cancel₀ hm0; linear_combination hi

theorem row1_parts {m0 m2 m3 : ℝ} (hm0 : m0 ≠ 0) {zr zi z2 z3 : ℝ} {c01 c02 c03 : ℂ}
    (h : (m0 : ℂ) * ⟨zr, -zi⟩ - ((m0 : ℂ) * (m0 : ℂ) * c01 * ((⟨zr, -zi⟩ : ℂ) - ⟨zr, zi⟩) +
      (m0 : ℂ) * (m2 : ℂ) * starRingEnd ℂ c02 * ((⟨zr, -zi⟩ : ℂ) - ⟨z2, 0⟩) +
      (m0 : ℂ) * (m3 : ℂ) * starRingEnd ℂ c03 * ((⟨zr, -zi⟩ : ℂ) - ⟨z3, 0⟩)) = 0) :
    zr - (2 * m0 * (c01.im * zi) + m2 * (c02.re * (zr - z2) - c02.im * zi) + m3 * (c03.re * (zr - z3) - c03.im * zi)) = 0 := by
  have hr := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_re, Complex.conj_re, Complex.conj_im] at hr
  apply mul_left_cancel₀ hm0; linear_combination hr

theorem row2_parts {m0 m2 m3 : ℝ} (hm2 : m2 ≠ 0) {zr zi z2 z3 : ℝ} {c02 c23 : ℂ}
    (h : (m2 : ℂ) * ⟨z2, 0⟩ - ((m2 : ℂ) * (m0 : ℂ) * c02 * ((⟨z2, 0⟩ : ℂ) - ⟨zr, zi⟩) +
      (m2 : ℂ) * (m0 : ℂ) * starRingEnd ℂ c02 * ((⟨z2, 0⟩ : ℂ) - ⟨zr, -zi⟩) +
      (m2 : ℂ) * (m3 : ℂ) * c23 * ((⟨z2, 0⟩ : ℂ) - ⟨z3, 0⟩)) = 0) :
    z2 - (2 * m0 * (c02.re * (z2 - zr) + c02.im * zi) + m3 * (c23.re * (z2 - z3))) = 0 ∧ m3 * (c23.im * (z2 - z3)) = 0 := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_re, Complex.zero_im, Complex.conj_re, Complex.conj_im] at hr hi
  constructor
  · apply mul_left_cancel₀ hm2; linear_combination hr
  · apply mul_left_cancel₀ hm2; linear_combination -hi

theorem dist01_parts {p : ℂ} {zr zi wr wi : ℝ}
    (h : p ^ 2 * ((⟨zr, zi⟩ : ℂ) - ⟨zr, -zi⟩) * ((⟨wr, wi⟩ : ℂ) - ⟨wr, -wi⟩) = 1) :
    (p.re ^ 2 - p.im ^ 2) * (-4 * (zi * wi)) = 1 ∧ p.re * p.im * (zi * wi) = 0 := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [pow_two, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im] at hr hi
  constructor
  · linear_combination hr
  · linear_combination (-1 / 8) * hi

theorem dist23_parts {p : ℂ} {z2 z3 w2 w3 : ℝ}
    (h : p ^ 2 * ((⟨z2, 0⟩ : ℂ) - ⟨z3, 0⟩) * ((⟨w2, 0⟩ : ℂ) - ⟨w3, 0⟩) = 1) :
    (p.re ^ 2 - p.im ^ 2) * ((z2 - z3) * (w2 - w3)) = 1 ∧ p.re * p.im * ((z2 - z3) * (w2 - w3)) = 0 := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [pow_two, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im] at hr hi
  constructor
  · linear_combination hr
  · linear_combination (1 / 2) * hi

theorem dist02_parts {p : ℂ} {zr zi z2 wr wi w2 : ℝ}
    (h : p ^ 2 * ((⟨zr, zi⟩ : ℂ) - ⟨z2, 0⟩) * ((⟨wr, wi⟩ : ℂ) - ⟨w2, 0⟩) = 1) :
    (p.re ^ 2 - p.im ^ 2) * ((zr - z2) * (wr - w2) - zi * wi) - 2 * p.re * p.im * ((zr - z2) * wi + (wr - w2) * zi) = 1 ∧
    (p.re ^ 2 - p.im ^ 2) * ((zr - z2) * wi + (wr - w2) * zi) + 2 * p.re * p.im * ((zr - z2) * (wr - w2) - zi * wi) = 0 := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [pow_two, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im] at hr hi
  constructor
  · linear_combination hr
  · linear_combination hi

theorem cube_re (p : ℂ) : (p ^ 3).re = p.re ^ 3 - 3 * p.re * p.im ^ 2 := by
  simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]; ring

theorem cube_im (p : ℂ) : (p ^ 3).im = 3 * p.re ^ 2 * p.im - p.im ^ 3 := by
  simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]; ring

/-- a number whose square and cube are real is real -/
theorem im_zero_of_sq_cube {a b : ℝ} (h2 : a * b = 0) (h3 : 3 * a ^ 2 * b - b ^ 3 = 0) : b = 0 := by
  rcases mul_eq_zero.mp h2 with h | h
  · rw [h] at h3
    have h4 : b ^ 3 = 0 := by linarith
    exact pow_eq_zero_iff (three_ne_zero) |>.mp h4
  · exact h

/-- the real rows of the core -/
theorem core_real {m0 m2 m3 : ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} (hk : ComplexKiteSym m0 m2 m3 Z W P) :
    ∃ zr zi z2 z3 wr wi w2 w3 p s r2 j2 r3 j3 : ℝ,
      Z 0 = ⟨zr, zi⟩ ∧ Z 1 = ⟨zr, -zi⟩ ∧ Z 2 = ⟨z2, 0⟩ ∧ Z 3 = ⟨z3, 0⟩ ∧ W 0 = ⟨wr, wi⟩ ∧ W 1 = ⟨wr, -wi⟩ ∧ W 2 = ⟨w2, 0⟩ ∧ W 3 = ⟨w3, 0⟩ ∧
      P 0 1 = ⟨p, 0⟩ ∧ P 2 3 = ⟨s, 0⟩ ∧ P 0 2 = ⟨r2, j2⟩ ∧ P 0 3 = ⟨r3, j3⟩ ∧ P 1 2 = ⟨r2, -j2⟩ ∧ P 1 3 = ⟨r3, -j3⟩ ∧
      p ^ 2 * (-4 * (zi * wi)) = 1 ∧ s ^ 2 * ((z2 - z3) * (w2 - w3)) = 1 ∧
      ((r2 ^ 2 - j2 ^ 2) * ((zr - z2) * (wr - w2) - zi * wi) - 2 * r2 * j2 * ((zr - z2) * wi + (wr - w2) * zi) = 1 ∧
        (r2 ^ 2 - j2 ^ 2) * ((zr - z2) * wi + (wr - w2) * zi) + 2 * r2 * j2 * ((zr - z2) * (wr - w2) - zi * wi) = 0) ∧
      ((r3 ^ 2 - j3 ^ 2) * ((zr - z3) * (wr - w3) - zi * wi) - 2 * r3 * j3 * ((zr - z3) * wi + (wr - w3) * zi) = 1 ∧
        (r3 ^ 2 - j3 ^ 2) * ((zr - z3) * wi + (wr - w3) * zi) + 2 * r3 * j3 * ((zr - z3) * (wr - w3) - zi * wi) = 0) ∧
      (∀ zr zi z2 z3 : ℝ, (Z 0 = ⟨zr, zi⟩ ∧ Z 1 = ⟨zr, -zi⟩ ∧ Z 2 = ⟨z2, 0⟩ ∧ Z 3 = ⟨z3, 0⟩) ∨ (W 0 = ⟨zr, zi⟩ ∧ W 1 = ⟨zr, -zi⟩ ∧ W 2 = ⟨z2, 0⟩ ∧ W 3 = ⟨z3, 0⟩) →
        2 * m0 * zr + m2 * z2 + m3 * z3 = 0 ∧
        zi - (2 * m0 * (p ^ 3 * zi) + m2 * ((r2 ^ 3 - 3 * r2 * j2 ^ 2) * zi + (3 * r2 ^ 2 * j2 - j2 ^ 3) * (zr - z2)) +
          m3 * ((r3 ^ 3 - 3 * r3 * j3 ^ 2) * zi + (3 * r3 ^ 2 * j3 - j3 ^ 3) * (zr - z3))) = 0 ∧
        z2 - (2 * m0 * ((r2 ^ 3 - 3 * r2 * j2 ^ 2) * (z2 - zr) + (3 * r2 ^ 2 * j2 - j2 ^ 3) * zi) + m3 * (s ^ 3 * (z2 - z3))) = 0 ∧
        z3 - (2 * m0 * ((r3 ^ 3 - 3 * r3 * j3 ^ 2) * (z3 - zr) + (3 * r3 ^ 2 * j3 - j3 ^ 3) * zi) + m2 * (s ^ 3 * (z3 - z2))) = 0) := by
  obtain ⟨hm0, hm2, hm3, hcore, hZ1, hZ0im, hZ2im, hZ3im, hW1, hW2im, hW3im, hP12, hP13⟩ := hk
  obtain ⟨-, hsym, hdist, hfz, hfw⟩ := hcore
  have cZ0 : Z 0 = ⟨(Z 0).re, (Z 0).im⟩ := (Complex.eta _).symm
  have cZ1 : Z 1 = ⟨(Z 0).re, -(Z 0).im⟩ := by rw [hZ1]; rfl
  have cZ2 : Z 2 = ⟨(Z 2).re, 0⟩ := Complex.ext rfl hZ2im
  have cZ3 : Z 3 = ⟨(Z 3).re, 0⟩ := Complex.ext rfl hZ3im
  have cW0 : W 0 = ⟨(W 0).re, (W 0).im⟩ := (Complex.eta _).symm
  have cW1 : W 1 = ⟨(W 0).re, -(W 0).im⟩ := by rw [hW1]; rfl
  have cW2 : W 2 = ⟨(W 2).re, 0⟩ := Complex.ext rfl hW2im
  have cW3 : W 3 = ⟨(W 3).re, 0⟩ := Complex.ext rfl hW3im
  -- the distances
  have hd01 := hdist 0 1 (by decide)
  have hd23 := hdist 2 3 (by decide)
  have hd02 := hdist 0 2 (by decide)
  have hd03 := hdist 0 3 (by decide)
  rw [cZ0, cZ1, cW0, cW1] at hd01
  rw [cZ2, cZ3, cW2, cW3] at hd23
  rw [cZ0, cZ2, cW0, cW2] at hd02
  rw [cZ0, cZ3, cW0, cW3] at hd03
  obtain ⟨d1, d1'⟩ := dist01_parts hd01
  obtain ⟨d4, d4'⟩ := dist23_parts hd23
  have d2 := dist02_parts hd02
  have d3 := dist02_parts hd03
  have hzw : (Z 0).im * (W 0).im ≠ 0 := by
    intro h; rw [h] at d1; norm_num at d1
  have hzw' : ((Z 2).re - (Z 3).re) * ((W 2).re - (W 3).re) ≠ 0 := by
    intro h; rw [h] at d4; norm_num at d4
  have hz23 : (Z 2).re - (Z 3).re ≠ 0 := left_ne_zero_of_mul hzw'
  -- the rows of an arbitrary one of the two vectors
  have hrow : ∀ (U : Fin 4 → ℂ), (∀ i : Fin 4, ((((![m0, m0, m2, m3] : Fin 4 → ℝ) i : ℝ) : ℂ) * U i -
      Finset.univ.sum (fun j : Fin 4 => if j = i then (0 : ℂ)
        else (((![m0, m0, m2, m3] : Fin 4 → ℝ) i : ℝ) : ℂ) * (((![m0, m0, m2, m3] : Fin 4 → ℝ) j : ℝ) : ℂ) * P i j ^ 3 * (U i - U j))) = 0) →
      ((m0 : ℂ) * U 0 - ((m0 : ℂ) * (m0 : ℂ) * P 0 1 ^ 3 * (U 0 - U 1) + (m0 : ℂ) * (m2 : ℂ) * P 0 2 ^ 3 * (U 0 - U 2) + (m0 : ℂ) * (m3 : ℂ) * P 0 3 ^ 3 * (U 0 - U 3)) = 0) ∧
      ((m0 : ℂ) * U 1 - ((m0 : ℂ) * (m0 : ℂ) * P 0 1 ^ 3 * (U 1 - U 0) + (m0 : ℂ) * (m2 : ℂ) * starRingEnd ℂ (P 0 2 ^ 3) * (U 1 - U 2) +
        (m0 : ℂ) * (m3 : ℂ) * starRingEnd ℂ (P 0 3 ^ 3) * (U 1 - U 3)) = 0) ∧
      ((m2 : ℂ) * U 2 - ((m2 : ℂ) * (m0 : ℂ) * P 0 2 ^ 3 * (U 2 - U 0) + (m2 : ℂ) * (m0 : ℂ) * starRingEnd ℂ (P 0 2 ^ 3) * (U 2 - U 1) +
        (m2 : ℂ) * (m3 : ℂ) * P 2 3 ^ 3 * (U 2 - U 3)) = 0) ∧
      ((m3 : ℂ) * U 3 - ((m3 : ℂ) * (m0 : ℂ) * P 0 3 ^ 3 * (U 3 - U 0) + (m3 : ℂ) * (m0 : ℂ) * starRingEnd ℂ (P 0 3 ^ 3) * (U 3 - U 1) +
        (m3 : ℂ) * (m2 : ℂ) * P 2 3 ^ 3 * (U 3 - U 2)) = 0) := by
    intro U hU
    have h0 := hU 0
    have h1 := hU 1
    have h2 := hU 2
    have h3 := hU 3
    simp only [Fin.sum_univ_four, ite_true, ite_false,
      show ¬ ((1 : Fin 4) = 0) by decide, show ¬ ((2 : Fin 4) = 0) by decide, show ¬ ((3 : Fin 4) = 0) by decide,
      show ¬ ((0 : Fin 4) = 1) by decide, show ¬ ((2 : Fin 4) = 1) by decide, show ¬ ((3 : Fin 4) = 1) by decide,
      show ¬ ((0 : Fin 4) = 2) by decide, show ¬ ((1 : Fin 4) = 2) by decide, show ¬ ((3 : Fin 4) = 2) by decide,
      show ¬ ((0 : Fin 4) = 3) by decide, show ¬ ((1 : Fin 4) = 3) by decide, show ¬ ((2 : Fin 4) = 3) by decide] at h0 h1 h2 h3
    change (m0 : ℂ) * U 0 - (0 + (m0 : ℂ) * (m0 : ℂ) * P 0 1 ^ 3 * (U 0 - U 1) + (m0 : ℂ) * (m2 : ℂ) * P 0 2 ^ 3 * (U 0 - U 2) + (m0 : ℂ) * (m3 : ℂ) * P 0 3 ^ 3 * (U 0 - U 3)) = 0 at h0
    change (m0 : ℂ) * U 1 - ((m0 : ℂ) * (m0 : ℂ) * P 1 0 ^ 3 * (U 1 - U 0) + 0 + (m0 : ℂ) * (m2 : ℂ) * P 1 2 ^ 3 * (U 1 - U 2) + (m0 : ℂ) * (m3 : ℂ) * P 1 3 ^ 3 * (U 1 - U 3)) = 0 at h1
    change (m2 : ℂ) * U 2 - ((m2 : ℂ) * (m0 : ℂ) * P 2 0 ^ 3 * (U 2 - U 0) + (m2 : ℂ) * (m0 : ℂ) * P 2 1 ^ 3 * (U 2 - U 1) + 0 + (m2 : ℂ) * (m3 : ℂ) * P 2 3 ^ 3 * (U 2 - U 3)) = 0 at h2
    change (m3 : ℂ) * U 3 - ((m3 : ℂ) * (m0 : ℂ) * P 3 0 ^ 3 * (U 3 - U 0) + (m3 : ℂ) * (m0 : ℂ) * P 3 1 ^ 3 * (U 3 - U 1) + (m3 : ℂ) * (m2 : ℂ) * P 3 2 ^ 3 * (U 3 - U 2) + 0) = 0 at h3
    rw [hsym 1 0, hP12, hP13] at h1
    rw [hsym 2 0, hsym 2 1, hP12] at h2
    rw [hsym 3 0, hsym 3 1, hsym 3 2, hP13] at h3
    simp only [map_pow]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination h0
    · linear_combination h1
    · linear_combination h2
    · linear_combination h3
  have hzR := hrow Z hfz
  have hwR := hrow W hfw
  -- `P01` and `P23` are real
  have hc01 : (P 0 1 ^ 3).im = 0 := by
    have h0 := hzR.1
    have h1 := hzR.2.1
    rw [cZ0, cZ1, cZ2, cZ3] at h0 h1
    have r0 := (row0_parts hm0.ne' h0).1
    have r1 := row1_parts hm0.ne' h1
    have h2 : m0 * (Z 0).im * (P 0 1 ^ 3).im = 0 := by linear_combination (r0 - r1) / 4
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero hm0.ne' hZ0im)
  have hc23 : (P 2 3 ^ 3).im = 0 := by
    have h2 := hzR.2.2.1
    rw [cZ0, cZ1, cZ2, cZ3] at h2
    have r2 := (row2_parts hm2.ne' h2).2
    have h3 := (mul_eq_zero.mp r2).resolve_left hm3.ne'
    exact (mul_eq_zero.mp h3).resolve_right hz23
  have hp01 : (P 0 1).im = 0 := by
    apply im_zero_of_sq_cube (a := (P 0 1).re)
    · exact (mul_eq_zero.mp d1').resolve_right hzw
    · rw [← cube_im]; exact hc01
  have hp23 : (P 2 3).im = 0 := by
    apply im_zero_of_sq_cube (a := (P 2 3).re)
    · exact (mul_eq_zero.mp d4').resolve_right hzw'
    · rw [← cube_im]; exact hc23
  rw [hp01] at d1
  rw [hp23] at d4
  have hr01 : (P 0 1 ^ 3).re = (P 0 1).re ^ 3 := by rw [cube_re, hp01]; ring
  have hr23 : (P 2 3 ^ 3).re = (P 2 3).re ^ 3 := by rw [cube_re, hp23]; ring
  have cP02 : P 0 2 = ⟨(P 0 2).re, (P 0 2).im⟩ := (Complex.eta _).symm
  have cP03 : P 0 3 = ⟨(P 0 3).re, (P 0 3).im⟩ := (Complex.eta _).symm
  refine ⟨(Z 0).re, (Z 0).im, (Z 2).re, (Z 3).re, (W 0).re, (W 0).im, (W 2).re, (W 3).re, (P 0 1).re, (P 2 3).re, (P 0 2).re, (P 0 2).im, (P 0 3).re, (P 0 3).im,
    cZ0, cZ1, cZ2, cZ3, cW0, cW1, cW2, cW3, Complex.ext rfl hp01, Complex.ext rfl hp23, cP02, cP03, by rw [hP12]; rfl, by rw [hP13]; rfl,
    by linear_combination d1, by linear_combination d4, d2, d3, ?_⟩
  -- the rows for both vectors
  have key : ∀ (U : Fin 4 → ℂ) (zr zi z2 z3 : ℝ), (U 0 = ⟨zr, zi⟩ ∧ U 1 = ⟨zr, -zi⟩ ∧ U 2 = ⟨z2, 0⟩ ∧ U 3 = ⟨z3, 0⟩) →
      ((m0 : ℂ) * U 0 - ((m0 : ℂ) * (m0 : ℂ) * P 0 1 ^ 3 * (U 0 - U 1) + (m0 : ℂ) * (m2 : ℂ) * P 0 2 ^ 3 * (U 0 - U 2) + (m0 : ℂ) * (m3 : ℂ) * P 0 3 ^ 3 * (U 0 - U 3)) = 0) →
      ((m2 : ℂ) * U 2 - ((m2 : ℂ) * (m0 : ℂ) * P 0 2 ^ 3 * (U 2 - U 0) + (m2 : ℂ) * (m0 : ℂ) * starRingEnd ℂ (P 0 2 ^ 3) * (U 2 - U 1) +
        (m2 : ℂ) * (m3 : ℂ) * P 2 3 ^ 3 * (U 2 - U 3)) = 0) →
      ((m3 : ℂ) * U 3 - ((m3 : ℂ) * (m0 : ℂ) * P 0 3 ^ 3 * (U 3 - U 0) + (m3 : ℂ) * (m0 : ℂ) * starRingEnd ℂ (P 0 3 ^ 3) * (U 3 - U 1) +
        (m3 : ℂ) * (m2 : ℂ) * P 2 3 ^ 3 * (U 3 - U 2)) = 0) →
      2 * m0 * zr + m2 * z2 + m3 * z3 = 0 ∧
        zi - (2 * m0 * ((P 0 1).re ^ 3 * zi) + m2 * (((P 0 2).re ^ 3 - 3 * (P 0 2).re * (P 0 2).im ^ 2) * zi + (3 * (P 0 2).re ^ 2 * (P 0 2).im - (P 0 2).im ^ 3) * (zr - z2)) +
          m3 * (((P 0 3).re ^ 3 - 3 * (P 0 3).re * (P 0 3).im ^ 2) * zi + (3 * (P 0 3).re ^ 2 * (P 0 3).im - (P 0 3).im ^ 3) * (zr - z3))) = 0 ∧
        z2 - (2 * m0 * (((P 0 2).re ^ 3 - 3 * (P 0 2).re * (P 0 2).im ^ 2) * (z2 - zr) + (3 * (P 0 2).re ^ 2 * (P 0 2).im - (P 0 2).im ^ 3) * zi) + m3 * ((P 2 3).re ^ 3 * (z2 - z3))) = 0 ∧
        z3 - (2 * m0 * (((P 0 3).re ^ 3 - 3 * (P 0 3).re * (P 0 3).im ^ 2) * (z3 - zr) + (3 * (P 0 3).re ^ 2 * (P 0 3).im - (P 0 3).im ^ 3) * zi) + m2 * ((P 2 3).re ^ 3 * (z3 - z2))) = 0 := by
    intro U zr zi z2 z3 ⟨u0, u1, u2, u3⟩ h0 h2 h3
    rw [u0, u1, u2, u3] at h0 h2 h3
    have r0 := row0_parts hm0.ne' h0
    have r2 := (row2_parts hm2.ne' h2).1
    have r3 := (row2_parts hm3.ne' h3).1
    rw [hc01, hr01] at r0
    rw [hr23] at r2 r3
    rw [cube_re, cube_im, cube_re, cube_im] at r0
    rw [cube_re, cube_im] at r2 r3
    refine ⟨?_, r0.2, r2, r3⟩
    linear_combination (2 * m0) * r0.1 + m2 * r2 + m3 * r3
  intro zr zi z2 z3 hU
  rcases hU with hU | hU
  · exact key Z zr zi z2 z3 hU hzR.1 hzR.2.2.1 hzR.2.2.2
  · exact key W zr zi z2 z3 hU hwR.1 hwR.2.2.1 hwR.2.2.2

/-- **B1**: a symmetric core of the full proof with HoldC, not real, bodies 2 and 3 on the positive axis and `Im Z0 > 0` gives a `KD` with its frame. -/
theorem kd_of_core {m0 m2 m3 : ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ}
    (hk : ComplexKiteSym m0 m2 m3 Z W P) (hH : HoldC ![m0, m0, m2, m3] P) (hN : NonRealKite Z W P)
    (h2 : 0 < (Z 2).re) (h3 : 0 < (Z 3).re) (h0 : 0 < (Z 0).im) :
    ∃ (k : KD) (c c' q : ℝ), k.m = m2 / m0 ∧ k.n = m3 / m0 ∧ Frame k m0 c c' q Z W P := by
  have hm0 := hk.hm0
  have hm2 := hk.hm2
  have hm3 := hk.hm3
  have hsym := hk.hcore.hp_sym
  obtain ⟨zr, zi, z2, z3, wr, wi, w2, w3, p, s, r2, j2, r3, j3, cZ0, cZ1, cZ2, cZ3, cW0, cW1, cW2, cW3, cP01, cP23, cP02, cP03, cP12, cP13,
    d1, d4, ⟨d2, d2'⟩, ⟨d3, d3'⟩, hrow⟩ := core_real hk
  obtain ⟨comZ, zz0, zz2, zz3⟩ := hrow zr zi z2 z3 (Or.inl ⟨cZ0, cZ1, cZ2, cZ3⟩)
  obtain ⟨comW, ww0, ww2, ww3⟩ := hrow wr wi w2 w3 (Or.inr ⟨cW0, cW1, cW2, cW3⟩)
  clear hrow
  rw [cZ0] at h0; rw [cZ2] at h2; rw [cZ3] at h3
  change 0 < z2 at h2
  change 0 < z3 at h3
  change 0 < zi at h0
  -- masses and coordinates
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m2 = m0 * m := ⟨m2 / m0, by field_simp⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, m3 = m0 * n := ⟨m3 / m0, by field_simp⟩
  subst hm hn
  have hmp : 0 < m := (mul_pos_iff_of_pos_left hm0).mp hm2
  have hnp : 0 < n := (mul_pos_iff_of_pos_left hm0).mp hm3
  have hzw : zi * wi < 0 := by
    by_contra h
    have h4 : 0 ≤ p ^ 2 * (zi * wi) := mul_nonneg (sq_nonneg p) (not_lt.mp h)
    linarith
  have hwi : wi < 0 := by
    by_contra h
    have h4 : 0 ≤ zi * wi := mul_nonneg h0.le (not_lt.mp h)
    linarith
  have hp0 : p ≠ 0 := by
    intro h; rw [h] at d1; norm_num at d1
  obtain ⟨x2, hx2⟩ : ∃ x : ℝ, z2 = zr + x * zi := ⟨(z2 - zr) / zi, by field_simp; ring⟩
  obtain ⟨x3, hx3⟩ : ∃ x : ℝ, z3 = zr + x * zi := ⟨(z3 - zr) / zi, by field_simp; ring⟩
  obtain ⟨W2, hW2⟩ : ∃ x : ℝ, w2 = wr + x * wi := ⟨(w2 - wr) / wi, by field_simp [hwi.ne]; ring⟩
  obtain ⟨W3, hW3⟩ : ∃ x : ℝ, w3 = wr + x * wi := ⟨(w3 - wr) / wi, by field_simp [hwi.ne]; ring⟩
  have hMp : 0 < 2 + m + n := by linarith
  -- the scale of the pair numbers
  obtain ⟨q, hq, hq3⟩ : ∃ q : ℝ, 0 < q ∧ q ^ 3 = m0 * (2 + m + n) := by
    have hpos : 0 < m0 * (2 + m + n) := mul_pos hm0 hMp
    refine ⟨(m0 * (2 + m + n)) ^ ((1 : ℝ) / 3), by positivity, ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
  have hE : (k4CoreEnergy ![m0, m0, m0 * m, m0 * n] P).re = m0 * m0 * p + 2 * (m0 * (m0 * m)) * r2 + 2 * (m0 * (m0 * n)) * r3 + m0 * m * (m0 * n) * s := by
    have h : k4CoreEnergy ![m0, m0, m0 * m, m0 * n] P = ((m0 * m0 : ℝ) : ℂ) * P 0 1 + ((m0 * (m0 * m) : ℝ) : ℂ) * P 0 2 + ((m0 * (m0 * n) : ℝ) : ℂ) * P 0 3 +
        ((m0 * (m0 * m) : ℝ) : ℂ) * P 1 2 + ((m0 * (m0 * n) : ℝ) : ℂ) * P 1 3 + ((m0 * m * (m0 * n) : ℝ) : ℂ) * P 2 3 := rfl
    rw [h, cP01, cP02, cP03, cP12, cP13, cP23]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hH2 : (m0 * m0 + m0 * (m0 * m) + m0 * (m0 * n) + m0 * (m0 * m) + m0 * (m0 * n) + m0 * m * (m0 * n)) ^ 3 <
      (m0 + m0 + m0 * m + m0 * n) * (k4CoreEnergy ![m0, m0, m0 * m, m0 * n] P).re ^ 3 := hH.2
  have hH1 := hH.1
  rw [hE] at hH1 hH2
  rw [hx2, hx3] at comZ zz0 zz2 zz3
  rw [hW2, hW3] at comW ww0 ww2 ww3
  rw [hx2, hx3, hW2, hW3] at d4
  rw [hx2, hW2] at d2 d2'
  rw [hx3, hW3] at d3 d3'
  have hzi : m0 * zi ≠ 0 := (mul_pos hm0 h0).ne'
  have hwi' : m0 * wi ≠ 0 := (mul_neg_of_pos_of_neg hm0 hwi).ne
  have hMz2 : zi * (2 * x2 + n * (x2 - x3)) = (2 + m + n) * z2 := by
    rw [hx2]; apply mul_left_cancel₀ hm0.ne'; linear_combination -comZ
  have hMz3 : zi * (2 * x3 - m * (x2 - x3)) = (2 + m + n) * z3 := by
    rw [hx3]; apply mul_left_cancel₀ hm0.ne'; linear_combination -comZ
  have hMz0 : zi * (-(m * x2 + n * x3)) = (2 + m + n) * zr := by
    apply mul_left_cancel₀ hm0.ne'; linear_combination -comZ
  have hMw2 : wi * (2 * W2 + n * (W2 - W3)) = (2 + m + n) * w2 := by
    rw [hW2]; apply mul_left_cancel₀ hm0.ne'; linear_combination -comW
  have hMw3 : wi * (2 * W3 - m * (W2 - W3)) = (2 + m + n) * w3 := by
    rw [hW3]; apply mul_left_cancel₀ hm0.ne'; linear_combination -comW
  have hMw0 : wi * (-(m * W2 + n * W3)) = (2 + m + n) * wr := by
    apply mul_left_cancel₀ hm0.ne'; linear_combination -comW
  obtain ⟨k, km, kn, kpi, kg, ka2, kb2, ka3, kb3, kx2, kx3, kW2, kW3⟩ :=
    exists_KD (m := m) (n := n) (pi := q * p) (g := q * s) (a2 := q * r2) (b2 := q * j2) (a3 := q * r3) (b3 := q * j3) (x2 := x2) (x3 := x3) (W2 := W2) (W3 := W3)
      (A := (q * r2) ^ 3 - 3 * (q * r2) * (q * j2) ^ 2 - 1) (B := 3 * (q * r2) ^ 2 * (q * j2) - (q * j2) ^ 3)
      (C := (q * r3) ^ 3 - 3 * (q * r3) * (q * j3) ^ 2 - 1) (D := 3 * (q * r3) ^ 2 * (q * j3) - (q * j3) ^ 3)
      hmp hnp (mul_ne_zero hq.ne' hp0) (by ring) rfl (by ring) rfl
      (by apply mul_left_cancel₀ hzi; linear_combination comZ + (zr + x2 * zi) * hq3 - q ^ 3 * zz2)
      (by apply mul_left_cancel₀ hzi; linear_combination comZ + (zr + x3 * zi) * hq3 - q ^ 3 * zz3)
      (by apply mul_left_cancel₀ hzi; linear_combination zi * hq3 - q ^ 3 * zz0)
      (by apply mul_left_cancel₀ hwi'; linear_combination comW + (wr + W2 * wi) * hq3 - q ^ 3 * ww2)
      (by apply mul_left_cancel₀ hwi'; linear_combination comW + (wr + W3 * wi) * hq3 - q ^ 3 * ww3)
      (by apply mul_left_cancel₀ hwi'; linear_combination wi * hq3 - q ^ 3 * ww0)
      (by apply mul_left_cancel₀ hzw.ne; linear_combination q ^ 2 * d2 - q ^ 2 * d1)
      (by apply mul_left_cancel₀ hzw.ne; linear_combination q ^ 2 * d2')
      (by apply mul_left_cancel₀ hzw.ne; linear_combination q ^ 2 * d3 - q ^ 2 * d1)
      (by apply mul_left_cancel₀ hzw.ne; linear_combination q ^ 2 * d3')
      (by apply mul_left_cancel₀ hzw.ne; linear_combination q ^ 2 * d4 - q ^ 2 * d1)
      (by
        have h : 0 < zi * (2 * x2 + n * (x2 - x3)) := by rw [hMz2]; exact mul_pos hMp h2
        exact (mul_pos_iff_of_pos_left h0).mp h)
      (by
        have h : 0 < zi * (2 * x3 - m * (x2 - x3)) := by rw [hMz3]; exact mul_pos hMp h3
        exact (mul_pos_iff_of_pos_left h0).mp h)
      (by
        have h4 : (m0 ^ 2 * (1 + 2 * m + 2 * n + m * n)) ^ 3 < (m0 ^ 2 * (q * p + 2 * m * (q * r2) + 2 * n * (q * r3) + m * n * (q * s))) ^ 3 := by
          have e1 : (m0 ^ 2 * (q * p + 2 * m * (q * r2) + 2 * n * (q * r3) + m * n * (q * s))) ^ 3 =
              q ^ 3 * (m0 * m0 * p + 2 * (m0 * (m0 * m)) * r2 + 2 * (m0 * (m0 * n)) * r3 + m0 * m * (m0 * n) * s) ^ 3 := by ring
          rw [e1, hq3]
          linarith
        have h5 : 0 ≤ m0 ^ 2 * (q * p + 2 * m * (q * r2) + 2 * n * (q * r3) + m * n * (q * s)) := by
          have e1 : m0 ^ 2 * (q * p + 2 * m * (q * r2) + 2 * n * (q * r3) + m * n * (q * s)) =
              q * (m0 * m0 * p + 2 * (m0 * (m0 * m)) * r2 + 2 * (m0 * (m0 * n)) * r3 + m0 * m * (m0 * n) * s) := by ring
          rw [e1]; exact (mul_pos hq hH1).le
        have h6 := lt_of_pow_lt_pow_left₀ 3 h5 h4
        exact lt_of_mul_lt_mul_left h6 (sq_nonneg m0))
      (by
        rintro ⟨e2, e3, e4, e5⟩
        have hj2 : j2 = 0 := (mul_eq_zero.mp e2).resolve_left hq.ne'
        have hj3 : j3 = 0 := (mul_eq_zero.mp e3).resolve_left hq.ne'
        apply hN
        refine ⟨⟨by rw [cP01], by rw [cP02]; exact hj2, by rw [cP03]; exact hj3, by rw [cP12, hj2]; exact neg_zero, by rw [cP13, hj3]; exact neg_zero, by rw [cP23]⟩,
          ((-(wi / zi) : ℝ) : ℂ), ?_⟩
        have hwr : wr = -(wi / zi) * zr := by
          apply mul_left_cancel₀ hMp.ne'
          rw [← hMw0, e4, e5]
          have h7 : (2 + m + n) * (-(wi / zi) * zr) = -(wi / zi) * ((2 + m + n) * zr) := by ring
          rw [h7, ← hMz0]; field_simp; ring
        have hz2' : w2 = -(wi / zi) * z2 := by
          rw [hW2, hx2, e4, hwr]; field_simp; ring
        have hz3' : w3 = -(wi / zi) * z3 := by
          rw [hW3, hx3, e5, hwr]; field_simp; ring
        have hwi2 : -(wi / zi) * (-zi) = wi := by field_simp
        intro i
        have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
        rcases hi with rfl | rfl | rfl | rfl
        · rw [cW0, cZ0]
          apply Complex.ext
          · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, zero_mul, sub_zero]; exact hwr
          · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_im, zero_mul, add_zero]; exact hwi2.symm
        · rw [cW1, cZ1]
          apply Complex.ext
          · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, zero_mul, sub_zero]; exact hwr
          · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_im, zero_mul, add_zero]; linarith
        · rw [cW2, cZ2]
          apply Complex.ext
          · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, zero_mul, sub_zero]; exact hz2'
          · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_im, zero_mul, add_zero]; ring
        · rw [cW3, cZ3]
          apply Complex.ext
          · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, zero_mul, sub_zero]; exact hz3'
          · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_im, zero_mul, add_zero]; ring)
  have kM : k.M = 2 + m + n := by unfold KD.M; rw [km, kn]
  have kK : k.K = 4 * (q * p) ^ 2 := by unfold KD.K; rw [kpi]
  have kz0 : k.z0 = -(m * x2 + n * x3) := by unfold KD.z0; rw [km, kn, kx2, kx3]
  have kz2 : k.z2 = 2 * x2 + n * (x2 - x3) := by unfold KD.z2; rw [kn, kx2, kx3]
  have kz3 : k.z3 = 2 * x3 - m * (x2 - x3) := by unfold KD.z3; rw [km, kx2, kx3]
  have kw0 : k.w0 = -(m * W2 + n * W3) := by unfold KD.w0; rw [km, kn, kW2, kW3]
  have kw2 : k.w2 = 2 * W2 + n * (W2 - W3) := by unfold KD.w2; rw [kn, kW2, kW3]
  have kw3 : k.w3 = 2 * W3 - m * (W2 - W3) := by unfold KD.w3; rw [km, kW2, kW3]
  have scale : ∀ (t y z : ℝ), t * y = (2 + m + n) * z → t / (2 + m + n) * y = z := by
    intro t y z h
    rw [div_mul_eq_mul_div, h]; field_simp
  have cz0 := scale _ _ _ hMz0
  have cz2 := scale _ _ _ hMz2
  have cz3 := scale _ _ _ hMz3
  have cw0 := scale _ _ _ hMw0
  have cw2 := scale _ _ _ hMw2
  have cw3 := scale _ _ _ hMw3
  have czM : zi / (2 + m + n) * (2 + m + n) = zi := by field_simp
  have cwM : wi / (2 + m + n) * (2 + m + n) = wi := by field_simp
  have mkr : ∀ (c y r : ℝ), c * y = r → (⟨r, 0⟩ : ℂ) = (c : ℂ) * (y : ℂ) := by
    intro c y r h
    rw [← h]; apply Complex.ext <;> simp
  have mkp : ∀ (c y M r i : ℝ), c * y = r → c * M = i → (⟨r, i⟩ : ℂ) = (c : ℂ) * ((y : ℂ) + (M : ℂ) * Complex.I) := by
    intro c y M r i h h'
    rw [← h, ← h']; apply Complex.ext <;> simp
  have mkm : ∀ (c y M r i : ℝ), c * y = r → c * M = i → (⟨r, -i⟩ : ℂ) = (c : ℂ) * ((y : ℂ) - (M : ℂ) * Complex.I) := by
    intro c y M r i h h'
    rw [← h, ← h']; apply Complex.ext <;> simp
  refine ⟨k, zi / (2 + m + n), wi / (2 + m + n), q, by rw [km]; field_simp, by rw [kn]; field_simp, ?_⟩
  exact {
    hm0 := hm0
    hq := hq
    hq3 := by rw [kM]; exact hq3
    hc := div_pos h0 hMp
    hc' := div_neg_of_neg_of_pos hwi hMp
    hcc := by
      rw [kM, kK]
      have e1 : zi / (2 + m + n) * (wi / (2 + m + n)) * (4 * (q * p) ^ 2 * (2 + m + n) ^ 2) = q ^ 2 * (4 * p ^ 2 * (zi * wi)) := by field_simp
      rw [e1]; linear_combination (-q ^ 2) * d1
    hZ0 := by rw [cZ0, kz0, kM]; exact mkp _ _ _ _ _ cz0 czM
    hZ1 := by rw [cZ1, kz0, kM]; exact mkm _ _ _ _ _ cz0 czM
    hZ2 := by rw [cZ2, kz2]; exact mkr _ _ _ cz2
    hZ3 := by rw [cZ3, kz3]; exact mkr _ _ _ cz3
    hW0 := by rw [cW0, kw0, kM]; exact mkp _ _ _ _ _ cw0 cwM
    hW1 := by rw [cW1, kw0, kM]; exact mkm _ _ _ _ _ cw0 cwM
    hW2 := by rw [cW2, kw2]; exact mkr _ _ _ cw2
    hW3 := by rw [cW3, kw3]; exact mkr _ _ _ cw3
    hP01 := by rw [cP01, kpi]; apply Complex.ext <;> simp
    hP23 := by rw [cP23, kg]; apply Complex.ext <;> simp
    hP02 := by rw [cP02, ka2, kb2]; apply Complex.ext <;> simp
    hP12 := by rw [cP12, ka2, kb2]; apply Complex.ext <;> simp
    hP03 := by rw [cP03, ka3, kb3]; apply Complex.ext <;> simp
    hP13 := by rw [cP13, ka3, kb3]; apply Complex.ext <;> simp
    hsym := hsym }

end KSB

#print axioms KSB.kd_of_core

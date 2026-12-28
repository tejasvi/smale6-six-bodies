import PartA4
import PartA5
import PartA6

set_option autoImplicit false

/-! # PartA7 (INPUT 32, part A): the theorem `partA` in the variables of the full proof

`partA`: chain data of the row `pmmppp`, Dziobek's relation with `sig < 0`, areas of signs `(+,-,+,+)` and `T1Poly`
force `Q12/Q01 ≥ .617^2`, `Q13/Q01 ≤ .7^2`, `lam < P01^3 ≤ 1.002 lam`, `m0 = m1` up to `.003`, `m2, m3 ≤ m0/1000`.
`Hyp.main`: the same with the numbers of the proof.  `Hyp.al_between`, `Hyp.order`, `Hyp.mass_div`: the inner facts. -/

namespace P32A

section
variable {A B m : Fin 4 → ℝ} {P : Fin 4 → Fin 4 → ℝ} {lam c0 sig : ℝ}

/-- the centred coordinates `A k - mean`, in units of `m 0 / (m0+m1+m2+m3)` -/
theorem centred (hm : ∀ k, 0 < m k) :
    A 0 - mBarA m A = -(m 0/(m 0+m 1+m 2+m 3)*(m 1/m 0*(A 1-A 0) + m 2/m 0*((A 1-A 0)+(A 2-A 1)) +
        m 3/m 0*((A 1-A 0)+(A 3-A 1)))) ∧
      A 1 - mBarA m A = m 0/(m 0+m 1+m 2+m 3)*((A 1-A 0) - m 2/m 0*(A 2-A 1) - m 3/m 0*(A 3-A 1)) ∧
      A 2 - mBarA m A = m 0/(m 0+m 1+m 2+m 3)*((A 1-A 0) - m 2/m 0*(A 2-A 1) - m 3/m 0*(A 3-A 1) +
        (1+m 1/m 0+m 2/m 0+m 3/m 0)*(A 2-A 1)) ∧
      A 3 - mBarA m A = m 0/(m 0+m 1+m 2+m 3)*((A 1-A 0) - m 2/m 0*(A 2-A 1) - m 3/m 0*(A 3-A 1) +
        (1+m 1/m 0+m 2/m 0+m 3/m 0)*(A 3-A 1)) := by
  have m0 := hm 0
  have m1 := hm 1
  have m2 := hm 2
  have m3 := hm 3
  have hM : m 0 + m 1 + m 2 + m 3 ≠ 0 := by positivity
  have m0' := m0.ne'
  unfold mBarA
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- the reduced system of the hypotheses: `r = d12/d01`, `s = d13/d01`, `t = d01^3`, distances `d_kl = l/|P k l|` -/
theorem Hyp.red (h : Hyp A B m P lam c0 sig) {l : ℝ} (hl : 0 < l) (hl3 : l^3 = lam) :
    ∃ p1 p2 p3 q : ℝ, Red (l/P 1 2/(l/P 0 1)) (l/P 1 3/(l/P 0 1)) ((l/P 0 1)^3) (al A B 0*(m 2/m 0)/al A B 2)
      (al A B 0*(m 3/m 0)/al A B 3) (m 1/m 0) (m 2/m 0) (m 3/m 0) p1 p2 p3 q := by
  have C := h.core hl hl3
  have m0 := h.mpos 0
  have m1 := h.mpos 1
  have m2 := h.mpos 2
  have m3 := h.mpos 3
  obtain ⟨c0', c1', c2', c3'⟩ := centred (A := A) h.mpos
  obtain ⟨F, hF⟩ : ∃ F, F = m 0/(m 0+m 1+m 2+m 3) := ⟨_, rfl⟩
  have F0 : 0 < F := by rw [hF]; positivity
  rw [← hF] at c0' c1' c2' c3'
  have hN1 := C.N1_pos
  have ha := C.a0
  have hb := C.b0
  have hc := C.c0
  have u1 := C.m1
  have u2 := C.m2
  have u3 := C.m3
  have hN0 : 0 < m 1/m 0*(A 1-A 0) + m 2/m 0*((A 1-A 0)+(A 2-A 1)) + m 3/m 0*((A 1-A 0)+(A 3-A 1)) := by positivity
  have hb' : 0 < (1+m 1/m 0+m 2/m 0+m 3/m 0)*(A 2-A 1) := by positivity
  have hc' : 0 < (1+m 1/m 0+m 2/m 0+m 3/m 0)*(A 3-A 1) := by positivity
  have hN2 := add_pos hN1 hb'
  have hN3 := add_pos hN1 hc'
  obtain ⟨hTa, hTb, -, -⟩ := h.hT1
  rw [c0', c1', c2', c3', abs_neg, abs_of_pos (mul_pos F0 hN0), abs_of_pos (mul_pos F0 hN1),
    abs_of_pos (mul_pos F0 hN2), abs_of_pos (mul_pos F0 hN3)] at hTa hTb
  obtain ⟨p1, p2, p3, p1n, p2n, p3n, hT, hp1, hp2, hp3⟩ :=
    T1_first m0 m1 m2 m3 (mul_pos F0 hN0) (mul_pos F0 hN1) (mul_pos F0 hN2) (mul_pos F0 hN3) hTa
  obtain ⟨q, qn, hT2, hq⟩ := T1_second m0 m2 m3 (mul_pos F0 hN0) (mul_pos F0 hN1)
    (mul_le_mul_of_nonneg_left (by linarith) F0.le) (mul_le_mul_of_nonneg_left (by linarith) F0.le) hTb
  exact ⟨p1, p2, p3, q, C.red p1n p2n p3n hT
    (mul_left_cancel₀ F0.ne' (by linear_combination hp1)) (mul_left_cancel₀ F0.ne' (by linear_combination hp2))
    (mul_left_cancel₀ F0.ne' (by linear_combination hp3)) qn hT2 (mul_left_cancel₀ F0.ne' (by linear_combination hq))⟩

/-- **Part A in the inner form**, with the numbers of the proof. -/
theorem Hyp.main (h : Hyp A B m P lam c0 sig) :
    ((247/400)^2 * Q A B 0 1 ≤ Q A B 1 2 ∧ Q A B 1 3 ≤ (7/10)^2 * Q A B 0 1 ∧
      Q A B 1 3 ≤ (11241/10000)^2 * Q A B 1 2) ∧
    (lam < P 0 1 ^ 3 ∧ P 0 1 ^ 3 ≤ (1 + 1/624) * lam) ∧
    (399/400 * m 0 ≤ m 1 ∧ m 1 ≤ 10011/10000 * m 0 ∧ m 2 ≤ 3/4000 * m 0 ∧ m 3 ≤ 41/50000 * m 0) ∧
    (mBarA m A < A 1 ∧ A 0 < mBarA m A) := by
  obtain ⟨l, hl, hl3⟩ := exists_cbrt h.lam0
  have C := h.core hl hl3
  obtain ⟨p1, p2, p3, q, R⟩ := h.red hl hl3
  have m0 := h.mpos 0
  have m1 := h.mpos 1
  have m2 := h.mpos 2
  have m3 := h.mpos 3
  have hκ : 0 < c0/l^2 := div_pos h.c0pos (by positivity)
  obtain ⟨c0', c1', -, -⟩ := centred (A := A) h.mpos
  have F0 : 0 < m 0/(m 0+m 1+m 2+m 3) := by positivity
  have hN1 := C.N1_pos
  have ha := C.a0
  have hb := C.b0
  have hc := C.c0
  have hN0 : 0 < m 1/m 0*(A 1-A 0) + m 2/m 0*((A 1-A 0)+(A 2-A 1)) + m 3/m 0*((A 1-A 0)+(A 3-A 1)) := by positivity
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, -⟩ := R.final
  have he := C.e0
  have hx := C.x0
  have hy := C.y0
  have hc0 := h.c0pos
  have q01 : Q A B 0 1 = c0/l^2*(l/P 0 1)^2 := by rw [← C.g01]; unfold Q; field_simp
  have q12 : Q A B 1 2 = c0/l^2*(l/P 1 2)^2 := by rw [← C.g12]; unfold Q; field_simp
  have q13 : Q A B 1 3 = c0/l^2*(l/P 1 3)^2 := by rw [← C.g13]; unfold Q; field_simp
  have hE1 := C.E1
  have hE := C.hE
  rw [le_div_iff₀ he] at f1
  rw [div_le_iff₀ he] at f2
  have f3' : l/P 1 3 ≤ 11241/10000*(l/P 1 2) := by
    have := mul_le_mul_of_nonneg_right f3 he.le
    rwa [div_mul_cancel₀ _ he.ne', mul_assoc, div_mul_cancel₀ _ he.ne'] at this
  rw [le_div_iff₀ m0] at f5
  rw [div_le_iff₀ m0] at f6 f7 f8
  have hlam := h.lam0
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨f5, f6, f7, f8⟩, ?_, ?_⟩
  · rw [q01, q12]
    calc (247/400)^2*(c0/l^2*(l/P 0 1)^2) = c0/l^2*(247/400*(l/P 0 1))^2 := by ring
      _ ≤ c0/l^2*(l/P 1 2)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) f1 2) hκ.le
  · rw [q01, q13]
    calc c0/l^2*(l/P 1 3)^2 ≤ c0/l^2*(7/10*(l/P 0 1))^2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.le f2 2) hκ.le
      _ = _ := by ring
  · rw [q12, q13]
    calc c0/l^2*(l/P 1 3)^2 ≤ c0/l^2*(11241/10000*(l/P 1 2))^2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.le f3' 2) hκ.le
      _ = _ := by ring
  · rwa [lt_div_iff₀ hlam, one_mul] at hE1
  · have h1 : P 0 1^3/lam*(624/625) ≤ 1 := by
      rw [← hE]
      exact mul_le_mul_of_nonneg_left f4 (by linarith)
    have h2 : P 0 1^3/lam ≤ 1 + 1/624 := by linarith
    rwa [div_le_iff₀ hlam] at h2
  · have := mul_pos F0 hN1
    linarith
  · have := mul_pos F0 hN0
    linarith

/-- step 7 and step 10 in the variables of the full proof: `alpha0/(1-alpha0)` lies between `d12/d01` and `d13/d01`
(squares of distances: `Q k l`). -/
theorem Hyp.al_between (h : Hyp A B m P lam c0 sig) :
    0 < Q A B 0 1 ∧ 0 < Q A B 1 2 ∧ 0 < Q A B 1 3 ∧ 0 < 1 - al A B 0 ∧
      √(Q A B 1 2/Q A B 0 1) ≤ al A B 0/(1 - al A B 0) ∧ al A B 0/(1 - al A B 0) ≤ √(Q A B 1 3/Q A B 0 1) := by
  obtain ⟨l, hl, hl3⟩ := exists_cbrt h.lam0
  have C := h.core hl hl3
  have hκ : 0 < c0/l^2 := div_pos h.c0pos (by positivity)
  have he := C.e0
  have hx := C.x0
  have hy := C.y0
  have hc0 := h.c0pos
  have q01 : Q A B 0 1 = c0/l^2*(l/P 0 1)^2 := by rw [← C.g01]; unfold Q; field_simp
  have q12 : Q A B 1 2 = c0/l^2*(l/P 1 2)^2 := by rw [← C.g12]; unfold Q; field_simp
  have q13 : Q A B 1 3 = c0/l^2*(l/P 1 3)^2 := by rw [← C.g13]; unfold Q; field_simp
  have h0 : 0 < 1 - al A B 0 := by have := C.als; have := C.al2; have := C.al3; linarith
  have r12 : Q A B 1 2/Q A B 0 1 = (l/P 1 2/(l/P 0 1))^2 := by
    rw [q01, q12, mul_div_mul_left _ _ hκ.ne', ← div_pow]
  have r13 : Q A B 1 3/Q A B 0 1 = (l/P 1 3/(l/P 0 1))^2 := by
    rw [q01, q13, mul_div_mul_left _ _ hκ.ne', ← div_pow]
  refine ⟨by rw [q01]; positivity, by rw [q12]; positivity, by rw [q13]; positivity, h0, ?_, ?_⟩
  · rw [r12, Real.sqrt_sq (div_pos hx he).le, div_le_div_iff₀ he h0]
    have := C.al_lower; linarith
  · rw [r13, Real.sqrt_sq (div_pos hy he).le, div_le_div_iff₀ h0 he]
    have := C.al_upper; linarith

/-- step 1 in the variables of the full proof: `d12 < d13 < d01`, that is `lam < P01^3 < P13^3 < P12^3`. -/
theorem Hyp.order (h : Hyp A B m P lam c0 sig) :
    lam < P 0 1 ^ 3 ∧ P 0 1 ^ 3 < P 1 3 ^ 3 ∧ P 1 3 ^ 3 < P 1 2 ^ 3 := by
  obtain ⟨l, hl, hl3⟩ := exists_cbrt h.lam0
  have C := h.core hl hl3
  have hlam := h.lam0
  have h1 := C.E1
  have h2 := C.EY
  have h3 := C.YX
  rw [lt_div_iff₀ hlam, one_mul] at h1
  exact ⟨h1, (div_lt_div_iff_of_pos_right hlam).mp h2, (div_lt_div_iff_of_pos_right hlam).mp h3⟩

/-- step 0, the three mass ratios as quotients: `m1/m0 = (1+V)/(al0 (X-1))`, `m2/m0 = (al2/al0) zeta`,
`m3/m0 = (al3/al0) eta`, `zeta = (E-1)/(X-1)`, `eta = (E-1)/(Y-1)`. -/
theorem Hyp.mass_div (h : Hyp A B m P lam c0 sig) :
    m 1/m 0 = (lam - P 0 2 ^ 3)/(al A B 0*(P 1 2 ^ 3 - lam)) ∧
      m 2/m 0 = al A B 2/al A B 0*((P 0 1 ^ 3 - lam)/(P 1 2 ^ 3 - lam)) ∧
      m 3/m 0 = al A B 3/al A B 0*((P 0 1 ^ 3 - lam)/(P 1 3 ^ 3 - lam)) := by
  obtain ⟨r1, -, r3, r4, -, -⟩ := mass_ratio h.mpos h.hty h.hDz
  obtain ⟨o1, o2, o3⟩ := h.order
  obtain ⟨a0, a2, a3⟩ := al_pos h.hty
  have m0 := (h.mpos 0).ne'
  have hX : P 1 2 ^ 3 - lam ≠ 0 := (sub_pos.mpr (o1.trans (o2.trans o3))).ne'
  have hY : P 1 3 ^ 3 - lam ≠ 0 := (sub_pos.mpr (o1.trans o2)).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [div_eq_div_iff m0 (mul_ne_zero a0.ne' hX)]
    linear_combination r1
  · rw [div_mul_div_comm, div_eq_div_iff m0 (mul_ne_zero a0.ne' hX)]
    linear_combination r3
  · rw [div_mul_div_comm, div_eq_div_iff m0 (mul_ne_zero a0.ne' hY)]
    linear_combination r4

/-- the hypotheses as they stand in the full proof give the inner form -/
theorem hyp_of (hD : MinkChainData epsMT_pmmppp A B m P lam c0) (hlam : lam = 1 / (m 0 + m 1 + m 2 + m 3))
    (hT : T1Poly m A) (hDz : ∀ k l, k ≠ l → m k * m l * (P k l ^ 3 - lam) = sig * Del A B k * Del A B l)
    (hsig : sig < 0) (hty : AreaType A B) : Hyp A B m P lam c0 sig := by
  obtain ⟨h01, h12, h23, hm, hc0, -, hQ, heps, -, -, -⟩ := hD
  obtain ⟨s01, s02, s03, s12, s13, s23⟩ := eps_signs heps
  exact ⟨h01, h12, h23, hm, hc0, hQ, s01, s02, s03, s12, s13, s23, hlam, hT, hDz, hsig, hty⟩

end

/-- **INPUT 32, part A, inner form**: the six signs of `P` as facts, no `eps`, no rows, no `∃ k, Del k ≠ 0`. -/
theorem partA_inner {A B m : Fin 4 → ℝ} {P : Fin 4 → Fin 4 → ℝ} {lam c0 sig : ℝ} (H : Hyp A B m P lam c0 sig) :
    ((617/1000)^2 * Q A B 0 1 ≤ Q A B 1 2 ∧ Q A B 1 3 ≤ (7/10)^2 * Q A B 0 1) ∧
      (lam < P 0 1 ^ 3 ∧ P 0 1 ^ 3 ≤ (1 + 2/1000) * lam) ∧
      ((998/1000) * m 1 ≤ m 0 ∧ m 0 ≤ (1003/1000) * m 1 ∧ m 2 ≤ m 0/1000 ∧ m 3 ≤ m 0/1000) ∧
      (mBarA m A < A 1 ∧ A 0 < mBarA m A) := by
  obtain ⟨⟨h1, h2, -⟩, ⟨h3, h4⟩, ⟨h5, h6, h7, h8⟩, h9, h10⟩ := H.main
  have hQ := H.al_between.1
  have hl := H.lam0
  have m0 := H.mpos 0
  have m1 := H.mpos 1
  exact ⟨⟨by linarith, h2⟩, ⟨h3, by linarith⟩, ⟨by linarith, by linarith, by linarith, by linarith⟩, h9, h10⟩

/-- **INPUT 32, part A.** Chain data of the row `pmmppp`, `lam = 1/M`, T1, Dziobek's relation with `sig < 0`, areas of
signs `(+,-,+,+)`: only a thin strip is left. -/
theorem partA (A B m : Fin 4 → ℝ) (P : Fin 4 → Fin 4 → ℝ) (lam c0 sig : ℝ)
    (hD : MinkChainData epsMT_pmmppp A B m P lam c0) (hlam : lam = 1 / (m 0 + m 1 + m 2 + m 3)) (hT : T1Poly m A)
    (hDz : ∀ k l, k ≠ l → m k * m l * (P k l ^ 3 - lam) = sig * Del A B k * Del A B l) (hsig : sig < 0)
    (hty : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ 0 < e * Del A B 0 ∧ 0 < -(e * Del A B 1) ∧ 0 < e * Del A B 2 ∧
      0 < e * Del A B 3) :
    ((617/1000)^2 * Q A B 0 1 ≤ Q A B 1 2 ∧ Q A B 1 3 ≤ (7/10)^2 * Q A B 0 1) ∧
      (lam < P 0 1 ^ 3 ∧ P 0 1 ^ 3 ≤ (1 + 2/1000) * lam) ∧
      ((998/1000) * m 1 ≤ m 0 ∧ m 0 ≤ (1003/1000) * m 1 ∧ m 2 ≤ m 0/1000 ∧ m 3 ≤ m 0/1000) ∧
      (mBarA m A < A 1 ∧ A 0 < mBarA m A) :=
  partA_inner (hyp_of hD hlam hT hDz hsig hty)

/-- The same with the area type and the sign of `sig` in the text of `CaseOnF epsMT_pmmppp 1 (-1) 1 1 (-1)`. -/
theorem partA_caseOnF (A B m : Fin 4 → ℝ) (P : Fin 4 → Fin 4 → ℝ) (lam c0 sig : ℝ)
    (hD : MinkChainData epsMT_pmmppp A B m P lam c0) (hlam : lam = 1 / (m 0 + m 1 + m 2 + m 3)) (hT : T1Poly m A)
    (hDz : ∀ k l, k ≠ l → m k * m l * (P k l ^ 3 - lam) = sig * Del A B k * Del A B l)
    (hty : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < ε * 1 * Del A B 0 ∧ 0 < ε * (-1) * Del A B 1 ∧ 0 < ε * 1 * Del A B 2 ∧
      0 < ε * 1 * Del A B 3) (hsK : 0 < (-1) * sig) :
    ((617/1000)^2 * Q A B 0 1 ≤ Q A B 1 2 ∧ Q A B 1 3 ≤ (7/10)^2 * Q A B 0 1) ∧
      (lam < P 0 1 ^ 3 ∧ P 0 1 ^ 3 ≤ (1 + 2/1000) * lam) ∧
      ((998/1000) * m 1 ≤ m 0 ∧ m 0 ≤ (1003/1000) * m 1 ∧ m 2 ≤ m 0/1000 ∧ m 3 ≤ m 0/1000) ∧
      (mBarA m A < A 1 ∧ A 0 < mBarA m A) := by
  obtain ⟨e, he, h0, h1, h2, h3⟩ := hty
  exact partA A B m P lam c0 sig hD hlam hT hDz (by linarith)
    ⟨e, he, by linarith, by linarith, by linarith, by linarith⟩

end P32A

#print axioms P32A.bary
#print axioms P32A.mass_ratio
#print axioms P32A.Hyp.al_between
#print axioms P32A.Hyp.order
#print axioms P32A.Hyp.mass_div
#print axioms P32A.Hyp.main
#print axioms P32A.partA_inner
#print axioms P32A.partA
#print axioms P32A.partA_caseOnF

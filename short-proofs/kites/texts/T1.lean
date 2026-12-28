import BSw
import KR

set_option autoImplicit false

/-!
# T1.lean: every T1 datum belongs to one of the relations of the boxes

`T1Rel K`: the kite has a relation EE, Mx, OO (either body) or antiphase. `t1_rel`: the full proof's `KiteT1Core` with any `mu > 0` gives `T1Rel`. `relP_of`: `T1Rel` gives `RelP rel` for one of the seven trees.
`t1rel_swap`: the exchange of the bodies 2 and 3. `norel9`: the inequality of `RestLink9` excludes all relations.
-/

namespace KSB

open KS KSM

/-- the kite has a T1 relation -/
def T1Rel (K : KT) : Prop :=
  (∃ s2 s3 : ℝ, (s2 = 1 ∨ s2 = -1) ∧ (s3 = 1 ∨ s3 = -1) ∧ K.EE s2 s3) ∨ K.Mx ∨ K.OO ∨ (K.n * K.y3) ^ 2 - (K.m * K.y2) ^ 2 + 4 * K.q ^ 2 = 0 ∨
    (∃ s2 s3 : ℝ, (s2 = 1 ∨ s2 = -1) ∧ (s3 = 1 ∨ s3 = -1) ∧ K.Anti s2 s3)

theorem pm_eq {x y : ℝ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) : y = x ∨ y = -x := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

theorem mx_of {u v X Y : ℝ} (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) (hX : 0 < X) (hY : 0 < Y) (h : u * X + v * Y = 0) : X = Y := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> linarith

/-- the class OO: the product of the two real equations -/
theorem oo_split {u2 u3 v2 v3 w X Y q : ℝ} (h2 : u2 = 1 ∨ u2 = -1) (h3 : u3 = 1 ∨ u3 = -1) (k2 : v2 = 1 ∨ v2 = -1) (k3 : v3 = 1 ∨ v3 = -1) (hw : w = 1 ∨ w = -1)
    (hX : 0 < X) (hY : 0 < Y) (hq : q < 0) (g : (u2 * X + u3 * Y) * (v2 * X + v3 * Y) = -(4 * w * q ^ 2)) :
    X ^ 2 - Y ^ 2 + 4 * q ^ 2 = 0 ∨ Y ^ 2 - X ^ 2 + 4 * q ^ 2 = 0 ∨ ∃ s2 s3 : ℝ, (s2 = 1 ∨ s2 = -1) ∧ (s3 = 1 ∨ s3 = -1) ∧ -2 * q + s2 * X + s3 * Y = 0 := by
  have U2 := sgn_sq h2
  have V2 := sgn_sq k2
  have W := sgn_sq hw
  have g' : w * u2 * v2 * ((X + u2 * u3 * Y) * (X + v2 * v3 * Y)) = -(4 * q ^ 2) := by
    linear_combination w * g - (4 * q ^ 2) * W + (w * v2 * (u3 * Y) * (X + v2 * v3 * Y)) * U2 + (w * (u2 * X + u3 * Y) * v3 * Y) * V2
  have hq2 : 0 < q ^ 2 := by have := hq.ne; positivity
  have he := sgn_mul' (sgn_mul' hw h2) k2
  have ha := sgn_mul' h2 h3
  have hb := sgn_mul' k2 k3
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases he with he | he <;> rw [ha, hb, he] at g'
  · exfalso; linarith [sq_nonneg (X + Y)]
  · right; right
    have h1 : X + Y = -(2 * q) := (pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).mp (by linear_combination -g')
    exact ⟨-1, -1, Or.inr rfl, Or.inr rfl, by linarith⟩
  · left; linear_combination g'
  · right; left; linear_combination g'
  · left; linear_combination g'
  · right; left; linear_combination g'
  · exfalso; linarith [sq_nonneg (X - Y)]
  · right; right
    have h1 : (X - Y) ^ 2 = (2 * q) ^ 2 := by linear_combination -g'
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h4 | h4
    · exact ⟨1, -1, Or.inl rfl, Or.inr rfl, by linarith⟩
    · exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, by linarith⟩

/-- **the full proof's T1 data give a relation of the list** -/
theorem t1_rel {K : KT} {m0 r σ0 σ2 σ3 mu : ℝ} {y : Fin 4 → ℂ} (hm0 : 0 < m0) (hr : 0 < r) (hR : Roots K r σ0 σ2 σ3 y) (hmu : 0 < mu) {a b : Fin 4 → ℝ}
    (ha : ∀ i, a i = 1 ∨ a i = -1) (hb : ∀ i, b i = 1 ∨ b i = -1)
    (hT : PsumK ![m0, m0, m0 * K.m, m0 * K.n] a y * (mu : ℂ) + Complex.I * PsumK ![m0, m0, m0 * K.m, m0 * K.n] b y = 0) : T1Rel K := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have h1 : ((m0 * r * (mu * (σ0 * (a 0 + a 1) * K.p + a 2 * σ2 * (K.m * K.y2) + a 3 * σ3 * (K.n * K.y3)) - σ0 * (b 0 - b 1) * K.q) : ℝ) : ℂ) +
      ((m0 * r * (mu * (σ0 * (a 0 - a 1) * K.q) + (σ0 * (b 0 + b 1) * K.p + b 2 * σ2 * (K.m * K.y2) + b 3 * σ3 * (K.n * K.y3))) : ℝ) : ℂ) * Complex.I = 0 := by
    rw [psum_val hR, psum_val hR] at hT
    push_cast at hT ⊢
    linear_combination hT - ((m0 : ℂ) * r * (σ0 * (b 0 - b 1) * K.q)) * hI2
  obtain ⟨e1, e2⟩ := re_im_zero h1
  have f1 := (mul_eq_zero.mp e1).resolve_left (mul_pos hm0 hr).ne'
  have f2 := (mul_eq_zero.mp e2).resolve_left (mul_pos hm0 hr).ne'
  have hX : 0 < K.m * K.y2 := mul_pos K.hm K.hy2
  have hY : 0 < K.n * K.y3 := mul_pos K.hn K.hy3
  have S0 := sgn_sq hR.h0s
  have A0 := sgn_sq (ha 0)
  have q2 := sgn_mul' (ha 2) hR.h2s
  have q3 := sgn_mul' (ha 3) hR.h3s
  have p2 := sgn_mul' (hb 2) hR.h2s
  have p3 := sgn_mul' (hb 3) hR.h3s
  rcases pm_eq (ha 0) (ha 1) with a1 | a1 <;> rcases pm_eq (hb 0) (hb 1) with b1 | b1 <;> rw [a1, b1] at f1 f2
  · left
    refine ⟨a 0 * σ0 * (a 2 * σ2), a 0 * σ0 * (a 3 * σ3), sgn_mul' (sgn_mul' (ha 0) hR.h0s) q2, sgn_mul' (sgn_mul' (ha 0) hR.h0s) q3, ?_⟩
    have g1 : σ0 * (a 0 + a 0) * K.p + a 2 * σ2 * (K.m * K.y2) + a 3 * σ3 * (K.n * K.y3) = 0 := by
      apply mul_left_cancel₀ hmu.ne'
      linear_combination f1
    unfold KT.EE
    linear_combination (a 0 * σ0) * g1 - 2 * K.p * (σ0 * σ0) * A0 - 2 * K.p * S0
  · right; left
    exact mx_of p2 p3 hX hY (by linear_combination f2)
  · right; left
    refine mx_of q2 q3 hX hY ?_
    apply mul_left_cancel₀ hmu.ne'
    linear_combination f1
  · right; right
    have g : (a 2 * σ2 * (K.m * K.y2) + a 3 * σ3 * (K.n * K.y3)) * (b 2 * σ2 * (K.m * K.y2) + b 3 * σ3 * (K.n * K.y3)) = -(4 * (a 0 * b 0) * K.q ^ 2) := by
      apply mul_left_cancel₀ hmu.ne'
      linear_combination (b 2 * σ2 * (K.m * K.y2) + b 3 * σ3 * (K.n * K.y3)) * f1 + (2 * σ0 * b 0 * K.q) * f2 - (4 * mu * (a 0 * b 0) * K.q ^ 2) * S0
    rcases oo_split q2 q3 p2 p3 (sgn_mul' (ha 0) (hb 0)) hX hY K.hq g with h | h | ⟨s2, s3, h2, h3, h⟩
    · left; exact h
    · right; left; exact h
    · right; right; exact ⟨s2, s3, h2, h3, h⟩

theorem t1rel_swap {K : KT} (h : T1Rel K) : T1Rel K.swap := by
  rcases h with ⟨s2, s3, h2, h3, h⟩ | h | h | h | ⟨s2, s3, h2, h3, h⟩
  · exact Or.inl ⟨s3, s2, h3, h2, (K.swap_EE s2 s3).mpr h⟩
  · exact Or.inr (Or.inl (K.swap_Mx.mpr h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨s3, s2, h3, h2, (K.swap_Anti s2 s3).mpr h⟩)))

/-- one of the seven trees -/
theorem relP_of {K : KT} (h : T1Rel K) : ∃ rel : ℕ, rel ∈ ({1, 2, 3, 4, 5, 7, 8} : Set ℕ) ∧ RelP rel K := by
  have hX : 0 < K.m * K.y2 := mul_pos K.hm K.hy2
  have hY : 0 < K.n * K.y3 := mul_pos K.hn K.hy3
  rcases h with ⟨s2, s3, h2, h3, h⟩ | h | h | h | ⟨s2, s3, h2, h3, h⟩
  · rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl
    · exfalso; unfold KT.EE at h; linarith [K.hp]
    · exact ⟨1, by simp, Or.inl ⟨rfl, h⟩⟩
    · exact ⟨2, by simp, Or.inr (Or.inl ⟨rfl, Or.inr h⟩)⟩
    · exact ⟨2, by simp, Or.inr (Or.inl ⟨rfl, Or.inl h⟩)⟩
  · exact ⟨3, by simp, Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))⟩
  · exact ⟨4, by simp, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))⟩
  · exact ⟨5, by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))))⟩
  · rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl
    · exfalso; unfold KT.Anti at h; linarith [K.hq]
    · exact ⟨7, by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))))⟩
    · exact ⟨8, by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr h⟩)))))⟩
    · exact ⟨8, by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl h⟩)))))⟩

/-- the inequality of `RestLink9` (`pi < 0`) excludes all relations -/
theorem norel9 {K : KT} (h9 : K.m * K.y2 + 2 * K.p - 2 * K.q < K.n * K.y3) : ¬ T1Rel K := by
  have hX : 0 < K.m * K.y2 := mul_pos K.hm K.hy2
  have hp := K.hp
  have hq := K.hq
  have hsq : (K.m * K.y2 - 2 * K.q) ^ 2 < (K.n * K.y3) ^ 2 := pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
  have hXq : 0 < K.m * K.y2 * -K.q := mul_pos hX (by linarith)
  rintro (⟨s2, s3, h2, h3, h⟩ | h | h | h | ⟨s2, s3, h2, h3, h⟩)
  · unfold KT.EE at h
    rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> linarith
  · unfold KT.Mx at h; linarith
  · unfold KT.OO at h; nlinarith only [h, hsq, hXq]
  · nlinarith only [h, hsq, hXq, sq_nonneg K.q]
  · unfold KT.Anti at h
    rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> linarith

end KSB

#print axioms KSB.t1_rel
#print axioms KSB.relP_of
#print axioms KSB.norel9

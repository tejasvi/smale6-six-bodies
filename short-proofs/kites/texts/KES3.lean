import KES2

set_option autoImplicit false

/-!
# KES3.lean: soundness of the scaled models `x^k y^l h`

`TbOk z W β`: the list `W` holds the powers of `β`. `SRl z bx by A x`: the scaled model `A = (k, l, h)` holds `x = bx^k by^l h`. `numSM_rl`: the operations `numSM t` follow `numR`.
-/

namespace KS

open PTM PT Finset

variable {z : Fin 3 → ℝ}

/-! ## The powers of a base -/

/-- `W = [β^40, .., β, 1]` -/
def TbOk (z : Fin 3 → ℝ) (W : List RM) (β : ℝ) : Prop := ∀ i ≤ 40, Rl z (W.getD (40 - i) RM.one) (β ^ i)

theorem TbOk.one : TbOk z [RM.one] 1 := by
  intro i _
  rw [one_pow]
  rcases Nat.eq_zero_or_pos (40 - i) with h | h
  · rw [h]; exact Rl.one
  · obtain ⟨j, hj⟩ : ∃ j, 40 - i = j + 1 := ⟨40 - i - 1, by omega⟩
    rw [hj]; exact Rl.one

theorem powL_succ (b b2 : RM) (n : ℕ) : powL b b2 (n + 1) = powN b b2 n (powL b b2 n) :: powL b b2 n := rfl

theorem powL_sound (hz : ∀ i, |z i| ≤ 1) {b b2 : RM} {β : ℝ} (hb : Rl z b β) (hb2 : Rl z b2 (β * β)) :
    ∀ n i : ℕ, i ≤ n → Rl z ((powL b b2 n).getD (n - i) RM.one) (β ^ i) := by
  intro n
  induction n with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    show Rl z RM.one (β ^ 0)
    rw [pow_zero]; exact Rl.one
  | succ n ih =>
    intro i hi
    rw [powL_succ]
    rcases Nat.lt_or_ge i (n + 1) with h | h
    · have e : n + 1 - i = (n - i) + 1 := by omega
      rw [e, List.getD_cons_succ]
      exact ih i (by omega)
    · obtain rfl : i = n + 1 := by omega
      rw [Nat.sub_self, List.getD_cons_zero]
      unfold powN
      rw [beq_iff, beq_iff]
      by_cases h0 : n = 0
      · subst h0; simpa using hb
      · by_cases h1 : n = 1
        · subst h1; simpa [pow_two] using hb2
        · simp only [h0, h1, decide_false, cond_false]
          have e1 : Nat.land n 1 = n % 2 := Nat.and_one_is_mod n
          rw [e1, beq_iff]
          by_cases h2 : n % 2 = 0
          · simp only [h2, decide_true, cond_true]
            have := (ih n (le_refl _)).mul hz hb
            rw [Nat.sub_self] at this
            rwa [pow_succ]
          · simp only [h2, decide_false, cond_false]
            obtain ⟨j, hj⟩ : ∃ j, j = (n + 1) / 2 := ⟨_, rfl⟩
            obtain ⟨i2, hi2⟩ : ∃ i2, i2 = j / 2 := ⟨_, rfl⟩
            have e2 : Nat.sub n (Nat.mul 2 (Nat.sub (Nat.div (Nat.succ n) 2) (Nat.div (Nat.div (Nat.succ n) 2) 2))) = n - 2 * (j - i2) := by
              rw [hi2, hj]; rfl
            have e3 : Nat.sub n (Nat.mul 2 (Nat.div (Nat.div (Nat.succ n) 2) 2)) = n - 2 * i2 := by rw [hi2, hj]; rfl
            rw [e2, e3]
            have h3 := ih (2 * (j - i2)) (by omega)
            have h4 := ih (2 * i2) (by omega)
            have e4 : β ^ (n + 1) = β ^ (2 * (j - i2)) * β ^ (2 * i2) := by rw [← pow_add]; congr 1; omega
            rw [e4]
            exact h3.mul hz h4

theorem TbOk.pow (hz : ∀ i, |z i| ≤ 1) {b b2 : RM} {β : ℝ} (hb : Rl z b β) (hb2 : Rl z b2 (β * β)) : TbOk z (powL b b2 40) β :=
  fun i hi => powL_sound hz hb hb2 40 i hi

/-! ## Scaled models -/

/-- the scaled model `A` holds `x` for the bases `bx`, `by'` -/
def SRl (z : Fin 3 → ℝ) (bx by' : ℝ) (A : SM) (x : ℝ) : Prop := A.h.ok = true → ∃ h, Hd z A.h h ∧ x = bx ^ A.k * by' ^ A.l * h

theorem SRl.lift {bx by' : ℝ} {A : RM} {x : ℝ} (h : Rl z A x) : SRl z bx by' (SM.lift A) x := fun ho => ⟨x, h ho, by simp [SM.lift]⟩

theorem up_sound (hz : ∀ i, |z i| ≤ 1) {W : List RM} {β : ℝ} (hW : TbOk z W β) {a : RM} {d : ℤ} (hd : 0 ≤ d) (h : (SM.up W a d).ok = true) :
    a.ok = true ∧ ∀ x, Hd z a x → Hd z (SM.up W a d) (x * β ^ d) := by
  unfold SM.up at h ⊢
  rw [ile_eq] at h ⊢
  by_cases h0 : d ≤ 0
  · obtain rfl : d = 0 := le_antisymm h0 hd
    simp only [le_refl, decide_true, cond_true, zpow_zero, mul_one] at h ⊢
    exact ⟨h, fun x hx => hx⟩
  · simp only [h0, decide_false, cond_false] at h ⊢
    have h1 : (and (Nat.ble (toN d) 40) (RM.mul a (W.getD (Nat.sub 40 (toN d)) RM.one)).ok) = true := h
    have h2 : d.toNat ≤ 40 := by have := Nat.le_of_ble_eq_true (and_t h1).1; rwa [toN_eq] at this
    have h3 := (and_t h1).2
    have h4 : (and (and a.ok (W.getD (Nat.sub 40 (toN d)) RM.one).ok) (Nat.blt _ LY.HALF)) = true := h3
    refine ⟨(and_t (and_t h4).1).1, fun x hx => ?_⟩
    have h5 := hW d.toNat h2
    have e : Nat.sub 40 (toN d) = 40 - d.toNat := by rw [toN_eq]; rfl
    have h6 := hx.mul hz (h5 (e ▸ (and_t (and_t h4).1).2)) (e ▸ h3)
    have h7 : (β : ℝ) ^ d = β ^ d.toNat := by
      conv_lhs => rw [← Int.toNat_of_nonneg hd]
      rw [zpow_natCast]
    rw [h7]
    rw [e]
    exact h6

theorem mn_le (a b : ℤ) : SM.mn a b ≤ a ∧ SM.mn a b ≤ b := by
  unfold SM.mn
  rw [ile_eq]
  by_cases h : a ≤ b
  · simp [h]
  · simp only [h, decide_false, cond_false]; omega

theorem al_sound (hz : ∀ i, |z i| ≤ 1) {t : Tab} {bx by' : ℝ} (h0x : 0 < bx) (h0y : 0 < by') (hX : TbOk z t.X bx) (hY : TbOk z t.Y by') {A : SM} {x : ℝ}
    (hA : SRl z bx by' A x) {k l : ℤ} (hk : k ≤ A.k) (hl : l ≤ A.l) (h : (SM.al t A k l).ok = true) :
    ∃ h, Hd z (SM.al t A k l) h ∧ x = bx ^ k * by' ^ l * h := by
  unfold SM.al at h ⊢
  rw [isub_eq, isub_eq] at h ⊢
  obtain ⟨h1, h2⟩ := up_sound hz hY (by omega : 0 ≤ A.l - l) h
  obtain ⟨h3, h4⟩ := up_sound hz hX (by omega : 0 ≤ A.k - k) h1
  obtain ⟨u, hu, hx⟩ := hA h3
  refine ⟨_, h2 _ (h4 _ hu), ?_⟩
  rw [hx]
  have e1 : bx ^ A.k = bx ^ k * bx ^ (A.k - k) := by rw [← zpow_add₀ h0x.ne']; congr 1; ring
  have e2 : by' ^ A.l = by' ^ l * by' ^ (A.l - l) := by rw [← zpow_add₀ h0y.ne']; congr 1; ring
  rw [e1, e2]
  ring

theorem dv_spec {k : ℕ} (hk : 0 < k) {a : ℤ} (h : SM.dvOk k a = true) : (k : ℤ) * SM.dv k a = -a := by
  unfold SM.dvOk at h
  have h1 : a.natAbs % k = 0 := by
    have := Nat.eq_of_beq_eq_true h
    rwa [natAbsI_eq] at this
  have h2 : k * (a.natAbs / k) = a.natAbs := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h1)
  have h3 : (k : ℤ) * ((a.natAbs / k : ℕ) : ℤ) = |a| := by
    rw [← Int.natCast_natAbs]; exact_mod_cast h2
  unfold SM.dv
  rw [ile_eq, natAbsI_eq, ineg_eq]
  by_cases h4 : 0 ≤ a
  · simp only [h4, decide_true, cond_true]
    show (k : ℤ) * -((a.natAbs / k : ℕ) : ℤ) = -a
    rw [abs_of_nonneg h4] at h3
    linarith
  · simp only [h4, decide_false, cond_false]
    show (k : ℤ) * ((a.natAbs / k : ℕ) : ℤ) = -a
    rw [abs_of_neg (by omega)] at h3
    exact h3

theorem kk_eq (k : ℕ) : SM.kk k = ord k := by
  unfold SM.kk ord
  rw [beq_iff, beq_iff]
  by_cases h1 : k = 1 <;> by_cases h2 : k = 2 <;> simp [h1, h2]

theorem ord_pos (k : ℕ) : 0 < ord k := by unfold ord; split_ifs <;> norm_num

/-- the root of a product with a power -/
theorem rroot_scale (k : ℕ) {u h : ℝ} (hu : 0 < u) (hh : k ≠ 1 → 0 < h) : rroot k (u⁻¹ ^ ord k * h) = u * rroot k h := by
  unfold rroot ord
  by_cases h1 : k = 1
  · simp [h1, mul_comm]
  · have h0 := hh h1
    by_cases h2 : k = 2
    · simp only [h2, OfNat.ofNat_ne_one, if_true, if_false]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_inv, inv_inv]
    · simp only [h1, h2, if_false]
      rw [Real.mul_rpow (by positivity) h0.le, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_inv]
      norm_num

theorem root_srl (hz : ∀ i, |z i| ≤ 1) {bx by' : ℝ} (h0x : 0 < bx) (h0y : 0 < by') (k : ℕ) {A : SM} {x : ℝ} (hA : SRl z bx by' A x) :
    SRl z bx by' (SM.root k A) (rroot k x) := by
  intro h
  have h1 : (and (and (SM.dvOk (SM.kk k) A.k) (SM.dvOk (SM.kk k) A.l)) (RM.root k A.h).ok) = true := h
  rw [kk_eq] at h1
  have h2 := and_t h1
  have h3 := and_t h2.1
  have hAok : A.h.ok = true := by
    have h4 : (and (and (RM.nrm (RM.sub RM.one (RM.pk k (RM.app k A.h (dig0 LY A.h.P)) A.h))).ok _) _) = true := h2.2
    have h5 := (and_t (and_t h4).1).1
    have h6 : (and (RM.sub RM.one (RM.pk k (RM.app k A.h (dig0 LY A.h.P)) A.h)).ok _) = true := h5
    have h7 : (and true (RM.pk k (RM.app k A.h (dig0 LY A.h.P)) A.h).ok) = true := (and_t h6).1
    have h8 := (and_t h7).2
    unfold RM.pk at h8
    cases h5 : Nat.beq k 1 <;> rw [h5] at h8
    · cases h6 : Nat.beq k 2 <;> rw [h6] at h8
      · exact (and_t (and_t h8).1).2
      · exact (and_t (and_t h8).1).2
    · exact (and_t (and_t h8).1).2
  obtain ⟨u, hu, hx⟩ := hA hAok
  have h4 := root_sound hz k (fun _ => hu) h2.2
  refine ⟨rroot k u, h4.1, ?_⟩
  show rroot k x = bx ^ (SM.dv (SM.kk k) A.k) * by' ^ (SM.dv (SM.kk k) A.l) * rroot k u
  rw [kk_eq]
  have e1 := dv_spec (ord_pos k) h3.1
  have e2 := dv_spec (ord_pos k) h3.2
  have hw : 0 < bx ^ (SM.dv (ord k) A.k) * by' ^ (SM.dv (ord k) A.l) := by positivity
  rw [← rroot_scale k hw h4.2, hx]
  congr 2
  rw [mul_inv, mul_pow, ← zpow_neg, ← zpow_neg, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
  congr 2
  · linarith
  · linarith

theorem sqrt_srl (hz : ∀ i, |z i| ≤ 1) {bx by' : ℝ} (h0x : 0 < bx) (h0y : 0 < by') {A : SM} {x : ℝ} (hA : SRl z bx by' A x) :
    SRl z bx by' (SM.sqrt A) (Real.sqrt x) := by
  intro h
  have h1 : (and (and (SM.dvOk 2 A.k) (SM.dvOk 2 A.l)) (RM.sqrt A.h).ok) = true := h
  have h2 := and_t h1
  have h3 := and_t h2.1
  have hAok : A.h.ok = true := by
    have h4 : (cond (and (RM.pos A.h) (and (RM.mul A.h (RM.root 2 A.h)).ok (Nat.blt (RM.mul A.h (RM.root 2 A.h)).e (RM.sqi A.h).e)))
      (RM.mul A.h (RM.root 2 A.h)) (RM.sqi A.h)).ok = true := h2.2
    cases hc : (and (RM.pos A.h) (and (RM.mul A.h (RM.root 2 A.h)).ok (Nat.blt (RM.mul A.h (RM.root 2 A.h)).e (RM.sqi A.h).e)))
    · rw [hc] at h4
      have h5 : (and A.h.ok (Nat.blt A.h.L LY.HALF)) = true := h4
      exact (and_t h5).1
    · have h6 : (and A.h.ok (and (Nat.blt A.h.L LY.HALF) _)) = true := (and_t hc).1
      exact (and_t h6).1
  obtain ⟨u, hu, hx⟩ := hA hAok
  refine ⟨Real.sqrt u, sqrt_sound hz (fun _ => hu) h2.2, ?_⟩
  show Real.sqrt x = bx ^ (ineg (SM.dv 2 A.k)) * by' ^ (ineg (SM.dv 2 A.l)) * Real.sqrt u
  have e1 := dv_spec (k := 2) (by norm_num) h3.1
  have e2 := dv_spec (k := 2) (by norm_num) h3.2
  rw [ineg_eq, ineg_eq]
  have hw : 0 < bx ^ (-SM.dv 2 A.k) * by' ^ (-SM.dv 2 A.l) := by positivity
  have e3 : x = (bx ^ (-SM.dv 2 A.k) * by' ^ (-SM.dv 2 A.l)) ^ 2 * u := by
    rw [hx, mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
    congr 3
    · push_cast at e1 ⊢; linarith
    · push_cast at e2 ⊢; linarith
  rw [e3, Real.sqrt_mul (by positivity), Real.sqrt_sq hw.le]

/-- the operations on scaled models follow the operations on real numbers -/
theorem numSM_rl (hz : ∀ i, |z i| ≤ 1) {t : Tab} {bx by' : ℝ} (h0x : 0 < bx) (h0y : 0 < by') (hX : TbOk z t.X bx) (hY : TbOk z t.Y by') :
    Num.Rl (numSM t) numR (SRl z bx by') Tr where
  num n k := fun ho => ⟨_, Rl.num n k ho, by simp [numSM, numR]⟩
  add {a a' b b'} ha hb := by
    intro ho
    have h1 := and_t (show (and (SM.al t a (SM.mn a.k b.k) (SM.mn a.l b.l)).ok (SM.al t b (SM.mn a.k b.k) (SM.mn a.l b.l)).ok) = true from ho)
    obtain ⟨u, hu, eu⟩ := al_sound hz h0x h0y hX hY ha (mn_le _ _).1 (mn_le _ _).1 h1.1
    obtain ⟨v, hv, ev⟩ := al_sound hz h0x h0y hX hY hb (mn_le _ _).2 (mn_le _ _).2 h1.2
    refine ⟨u + v, hu.add hv, ?_⟩
    show a' + b' = bx ^ SM.mn a.k b.k * by' ^ SM.mn a.l b.l * (u + v)
    rw [eu, ev]; ring
  sub {a a' b b'} ha hb := by
    intro ho
    have h1 := and_t (show (and (SM.al t a (SM.mn a.k b.k) (SM.mn a.l b.l)).ok (SM.al t b (SM.mn a.k b.k) (SM.mn a.l b.l)).ok) = true from ho)
    obtain ⟨u, hu, eu⟩ := al_sound hz h0x h0y hX hY ha (mn_le _ _).1 (mn_le _ _).1 h1.1
    obtain ⟨v, hv, ev⟩ := al_sound hz h0x h0y hX hY hb (mn_le _ _).2 (mn_le _ _).2 h1.2
    refine ⟨u - v, hu.sub hv, ?_⟩
    show a' - b' = bx ^ SM.mn a.k b.k * by' ^ SM.mn a.l b.l * (u - v)
    rw [eu, ev]; ring
  neg {a a'} ha := by
    intro ho
    obtain ⟨u, hu, eu⟩ := ha ho
    refine ⟨-u, hu.neg, ?_⟩
    show -a' = bx ^ a.k * by' ^ a.l * -u
    rw [eu]; ring
  smul n a a' ha := by
    intro ho
    obtain ⟨u, hu, eu⟩ := ha ho
    refine ⟨n * u, hu.smul n, ?_⟩
    show (n : ℝ) * a' = bx ^ a.k * by' ^ a.l * (n * u)
    rw [eu]; ring
  mul {a a' b b'} ha hb := by
    intro ho
    have h1 : (and (and a.h.ok b.h.ok) (Nat.blt (Nat.mul (Nat.succ a.h.L) (Nat.succ b.h.L)) LY.HALF)) = true := ho
    obtain ⟨u, hu, eu⟩ := ha (and_t (and_t h1).1).1
    obtain ⟨v, hv, ev⟩ := hb (and_t (and_t h1).1).2
    refine ⟨u * v, hu.mul hz hv ho, ?_⟩
    show a' * b' = bx ^ (iadd a.k b.k) * by' ^ (iadd a.l b.l) * (u * v)
    rw [iadd_eq, iadd_eq, zpow_add₀ h0x.ne', zpow_add₀ h0y.ne', eu, ev]; ring
  nrm {a a'} ha := by
    intro ho
    have h1 : (and a.h.ok (Nat.blt a.h.L LY.HALF)) = true := ho
    obtain ⟨u, hu, eu⟩ := ha (and_t h1).1
    exact ⟨u, hu.nrm ho, eu⟩
  root k a a' ha := root_srl hz h0x h0y k ha
  sqrt ha := sqrt_srl hz h0x h0y ha
  pos {a a'} ha := by
    intro hb
    have h1 : (and a.h.ok (and (Nat.blt a.h.L LY.HALF) _)) = true := hb
    obtain ⟨u, hu, eu⟩ := ha (and_t h1).1
    have := pos_sound hz (fun _ => hu) hb
    show 0 < a'
    rw [eu]; positivity
  ng {a a'} ha := by
    intro hb
    have h1 : (and a.h.ok (and (Nat.blt a.h.L LY.HALF) _)) = true := hb
    obtain ⟨u, hu, eu⟩ := ha (and_t h1).1
    have := ng_sound hz (fun _ => hu) hb
    show a' < 0
    rw [eu]
    exact mul_neg_of_pos_of_neg (by positivity) this
  bor h1 h2 := fun hb => (or_t hb).imp h1 h2
  band h1 h2 := fun hb => ⟨h1 (and_t hb).1, h2 (and_t hb).2⟩

end KS

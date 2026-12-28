import PT.T2e
import PT.T2G

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-! # PT.T2es (k40Tm4, 2026-12-23): soundness of the evaluation `ev2` (tests T1 and T2, cubic chart)

* `e2 i`, `e3 i`: signs of the letters at `q`, `j` for the pair `i = 0 .. 3`; `DeadP .. i`: the pair `i` is excluded: the relation is not 0, or there is no datum without the letter of `p`, `q` or `j`;
* **`ev2_sound`**: the outcome `Out` of an evaluation at a point of the region: three valid letters and all pairs with a true bit excluded, or one letter missing and both classes of the two others excluded. -/

namespace PT.T2c

open Finset PT.L35 PT.T1b K40W

def e2 (i : ℕ) : ℂ := if i % 2 = 0 then 1 else -1
def e3 (i : ℕ) : ℂ := if i < 2 then 1 else -1

theorem e2_sg (i : ℕ) : e2 i = 1 ∨ e2 i = -1 := by unfold e2; split_ifs; exacts [Or.inl rfl, Or.inr rfl]
theorem e3_sg (i : ℕ) : e3 i = 1 ∨ e3 i = -1 := by unfold e3; split_ifs; exacts [Or.inl rfl, Or.inr rfl]

/-- **the pair `i` is excluded** for the letters `rho lp`, `rho lq`, `rho lj` -/
def DeadP (C : CC) (S M g : ℝ) (αp αq αj G0 G1 Q1 Q2 Q3 Q4 Q5 Q6 u v lp lq lj : ℂ) (i : ℕ) : Prop :=
  rel (e2 i) (e3 i) G0 G1 Q1 Q2 Q3 Q4 Q5 Q6 u v lp lq lj ≠ 0 ∨ C.NoP S M g u v (αq * (e2 i * rho lq (1 - v ^ 2))) (αj * (e3 i * rho lj (u ^ 2 - 1))) ∨
    C.NoQ S M g u v (αj * (e3 i * rho lj (u ^ 2 - 1))) (αp * rho lp (v ^ 2 - u ^ 2)) ∨ C.NoJ S M g u v (αp * rho lp (v ^ 2 - u ^ 2)) (αq * (e2 i * rho lq (1 - v ^ 2)))

/-- **what an evaluation says at a point** `(u, v)` of the region -/
def Out (C : CC) (S M g : ℝ) (αp αq αj G0 G1 Q1 Q2 Q3 Q4 Q5 Q6 u v : ℂ) (l k : ℕ) : Prop :=
  (‖lamS l 0 ^ 2 * (v ^ 2 - u ^ 2) - 1‖ ≤ 3 / 4 ∧ ‖lamS l 1 ^ 2 * (1 - v ^ 2) - 1‖ ≤ 3 / 4 ∧ ‖lamS l 2 ^ 2 * (u ^ 2 - 1) - 1‖ ≤ 3 / 4 ∧
    ∀ i < 4, k.testBit i = true → DeadP C S M g αp αq αj G0 G1 Q1 Q2 Q3 Q4 Q5 Q6 u v (lamS l 0) (lamS l 1) (lamS l 2) i) ∨
  (∃ lq lj : ℂ, ‖lq ^ 2 * (1 - v ^ 2) - 1‖ ≤ 3 / 4 ∧ ‖lj ^ 2 * (u ^ 2 - 1) - 1‖ ≤ 3 / 4 ∧ ∀ e : ℂ, (e = 1 ∨ e = -1) → C.NoP S M g u v (αq * rho lq (1 - v ^ 2)) (αj * (e * rho lj (u ^ 2 - 1)))) ∨
  (∃ lp lj : ℂ, ‖lp ^ 2 * (v ^ 2 - u ^ 2) - 1‖ ≤ 3 / 4 ∧ ‖lj ^ 2 * (u ^ 2 - 1) - 1‖ ≤ 3 / 4 ∧ ∀ e : ℂ, (e = 1 ∨ e = -1) → C.NoQ S M g u v (αj * (e * rho lj (u ^ 2 - 1))) (αp * rho lp (v ^ 2 - u ^ 2))) ∨
  (∃ lp lq : ℂ, ‖lp ^ 2 * (v ^ 2 - u ^ 2) - 1‖ ≤ 3 / 4 ∧ ‖lq ^ 2 * (1 - v ^ 2) - 1‖ ≤ 3 / 4 ∧ ∀ e : ℂ, (e = 1 ∨ e = -1) → C.NoJ S M g u v (αp * rho lp (v ^ 2 - u ^ 2)) (αq * (e * rho lq (1 - v ^ 2))))

/-! ## bits -/

theorem iteN_tt (a b : ℕ) : iteN true a b = a := rfl
theorem iteN_ff (a b : ℕ) : iteN false a b = b := rfl

theorem dc_bit {b m : ℕ} {v k : Bool} {i : ℕ} (h : (dc b m v k).testBit i = true) : v = true ∧ k = true ∧ m.testBit i = true := by
  unfold dc at h
  cases h1 : Nat.beq (Nat.land b m) m with
  | true => rw [h1, iteN_tt, Nat.zero_testBit] at h; exact absurd h (by simp)
  | false =>
    rw [h1] at h
    cases h2 : an v k with
    | true => rw [h2, iteN_ff, iteN_tt] at h; exact ⟨(an_t h2).1, (an_t h2).2, h⟩
    | false => rw [h2, iteN_ff, iteN_ff, Nat.zero_testBit] at h; exact absurd h (by simp)

theorem st_ok {b m1 m2 : ℕ} {v k1 k2 : Bool} {P : ℕ → Prop} (hb : ∀ i < 4, b.testBit i = true → P i) (h1 : v = true → k1 = true → ∀ i < 4, m1.testBit i = true → P i) (h2 : v = true → k2 = true → ∀ i < 4, m2.testBit i = true → P i) :
    ∀ i < 4, (Nat.lor b (Nat.lor (dc b m1 v k1) (dc b m2 v k2))).testBit i = true → P i := by
  intro i hi h
  have e : (b ||| (dc b m1 v k1 ||| dc b m2 v k2)).testBit i = true := h
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true] at e
  rcases e with e | e | e
  · exact hb i hi e
  · obtain ⟨a, b, c⟩ := dc_bit e; exact h1 a b i hi c
  · obtain ⟨a, b, c⟩ := dc_bit e; exact h2 a b i hi c

theorem s3_eq {A : Type} (a b c : ℕ → ℕ) (d : ℕ) (k : ℕ → A) : s3 a b c d k = k (c (b (a d))) := rfl

theorem d2_ok {A : Type} (x : T2I) (d : ℕ) (k : ℕ → A) {P : ℕ → Prop} (hd : ∀ i < 4, d.testBit i = true → P i) (hp : ∀ b, (∀ i < 4, b.testBit i = true → P i) → ∀ i < 4, (sp x b).testBit i = true → P i)
    (hq : ∀ b, (∀ i < 4, b.testBit i = true → P i) → ∀ i < 4, (sq x b).testBit i = true → P i) (hj : ∀ b, (∀ i < 4, b.testBit i = true → P i) → ∀ i < 4, (sj x b).testBit i = true → P i) :
    ∃ d', d2 x d k = k d' ∧ ∀ i < 4, d'.testBit i = true → P i := by
  unfold d2
  cases an (Nat.ble (T1b.Eq (T2I.t x)) (T1b.Ep (T2I.t x))) (Nat.ble (T1b.Ej (T2I.t x)) (T1b.Ep (T2I.t x))) with
  | true => exact ⟨_, rfl, hj _ (hq _ (hp _ hd))⟩
  | false =>
    cases Nat.ble (T1b.Ej (T2I.t x)) (T1b.Eq (T2I.t x)) with
    | true => exact ⟨_, rfl, hj _ (hp _ (hq _ hd))⟩
    | false => exact ⟨_, rfl, hq _ (hp _ (hj _ hd))⟩

theorem lt4 {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i < 4, P i := by
  intro i hi
  interval_cases i <;> assumption

/-! ## the evaluation -/

set_option maxHeartbeats 8000000 in
/-- **soundness of the evaluation `ev2`** -/
theorem ev2_sound {x : T2I} {l k : ℕ} (he : ev2 x = some (l, k)) {t1 t2 t3 : ℝ} {ζ : ℂ} (b1 : |t1| ≤ 1) (b2 : |t2| ≤ 1) (b3 : |t3| ≤ 1) (b4 : ‖ζ‖ ≤ 1) {v_G0 v_G1 v_Q1 v_Q2 v_Q3 v_Q4 v_Q5 v_Q6 v_u : ℂ}
    (HB : InB x.t.B (mu t1 t2 t3 ζ) v_G0 v_G1 v_Q1 v_Q2 v_Q3 v_Q4 v_Q5 v_Q6) (h_u : Rg y (mu t1 t2 t3 ζ) 1 30 x.t.ua x.t.ub x.t.um v_u) {C : CC} {αp αq αj : ℂ} {κ' : Scl} {S M g : ℝ} (HB2 : InB2 x.c (mu t1 t2 t3 ζ) C αp αq αj κ' S M g)
    {L κ r : ℂ} (hG0 : v_G0 = L ^ 3) (hG1 : v_G1 = L ^ 3 * κ)
    (hL : ‖L - (((((x.t.B.lc1 : ℤ) - 8192 : ℤ) : ℂ) + (((x.t.B.lc2 : ℤ) - 8192 : ℤ) : ℂ) * Complex.I) / 2 ^ 10)‖ ≤ ‖L‖ / 16)
    (hκ : ‖κ * 2 ^ 10 - ((((x.t.B.kc1 : ℤ) - 65536 : ℤ) : ℂ) + (((x.t.B.kc2 : ℤ) - 65536 : ℤ) : ℂ) * Complex.I)‖ ≤ x.t.B.dk)
    (r1 : ‖v_u‖ ≤ 1) (r2 : ‖L * r‖ ≤ 1) (r3 : 1 / 2 ≤ (1 + κ * v_u ^ 3).re) (r4 : r ^ 3 = 1 + κ * v_u ^ 3) (r5 : 0 < r.re) (hu0 : v_u ≠ 0) :
    Out C S M g αp αq αj v_G0 v_G1 v_Q1 v_Q2 v_Q3 v_Q4 v_Q5 v_Q6 v_u (L * r) l k := by
  have hG : v_G0 + v_G1 * v_u ^ 3 = L ^ 3 * r ^ 3 := by rw [hG0, hG1, r4]; ring
  unfold ev2 at he
  cases hr : rg x.t with
  | true => exact (rg_sound hr b1 b2 b3 b4 HB h_u (vv := L * r) (κ := κ) (by rw [hG]; ring) hκ r1 r2 r3).elim
  | false =>
    rw [hr, iteO_ff] at he
    cases hc : ck0 x.t with
    | false => rw [hc, iteO_ff] at he; exact absurd he (by simp)
    | true =>
      rw [hc, iteO_tt] at he
      have h := L35.mo b1 b2 b3 b4
      have hpr := mu_im t1 t2 t3 ζ
      have hη := eta0_le hc h HB h_u
      have hbr : brc (lv1 x.t) (lv2 x.t) x.t.B.lc1 x.t.B.lc2 = true := (an_t (an_t (an_t hc).2).2).2
      have h58 := brc_ok hbr (lam := lamv x.t) (Lc := (((((x.t.B.lc1 : ℤ) - 8192 : ℤ) : ℂ) + (((x.t.B.lc2 : ℤ) - 8192 : ℤ) : ℂ) * Complex.I) / 2 ^ 10)) (s := 2 ^ 8) (t := 2 ^ 10) (by norm_num) (by norm_num) (by unfold lamv; push_cast; ring) (by push_cast; ring)
      have hlv : lamv x.t * (L * r) = cb (lamv x.t ^ 3 * (v_G0 + v_G1 * v_u ^ 3) - 1) := branch_v (g := r ^ 3) rfl r5 (by rw [r4]; linarith) (by rw [hG]; ring) hη hL h58
      have hv0 : L * r ≠ 0 := by
        intro h0
        have h1 : cb (lamv x.t ^ 3 * (v_G0 + v_G1 * v_u ^ 3) - 1) ^ 3 = 0 := by rw [← hlv, h0, mul_zero]; norm_num
        rw [cb_cb] at h1
        exact one_add_ne (by linarith) h1
      have HP : Pre x.t (mu t1 t2 t3 ζ) v_u ((L * r) ^ 3) (L * r) := by
        have := pre_sound hc h HB h_u hlv
        rwa [hG, ← mul_pow] at this
      -- the variants for given letters
      have NP := fun (c1 : ckq x.t = true) (c2 : ckj x.t = true) (hv : vkp x = true) {eq ej : ℂ} (h1 : eq = 1 ∨ eq = -1) (h2 : ej = 1 ∨ ej = -1) =>
        NoP_ok (an_t hv).1 (an_t hv).2 h hpr HP HB2 hu0 hv0 (let_j c2 h HP).2 (let_q c1 h HP).2 h1 h2
      have NQ := fun (c1 : ckp x.t = true) (c2 : ckj x.t = true) (hv : vkq x = true) {ej ep : ℂ} (h1 : ej = 1 ∨ ej = -1) (h2 : ep = 1 ∨ ep = -1) =>
        NoQ_ok (an_t hv).1 (an_t hv).2 h hpr HP HB2 hu0 hv0 (let_p c1 h HP).2 (let_j c2 h HP).2 h1 h2
      have NJ := fun (c1 : ckp x.t = true) (c2 : ckq x.t = true) (hv : vkj x = true) {ep eq : ℂ} (h1 : ep = 1 ∨ ep = -1) (h2 : eq = 1 ∨ eq = -1) =>
        NoJ_ok (an_t hv).1 (an_t hv).2 h hpr HP HB2 hu0 hv0 (let_q c2 h HP).2 (let_p c1 h HP).2 h1 h2
      have ms : ∀ {v kP kM : Bool}, miss x v kP kM = some (l, k) → v = true ∧ kP = true ∧ kM = true := fun {v kP kM} hm => by
        unfold miss at hm
        cases h1 : an v (an kP kM) with
        | true => exact ⟨(an_t h1).1, (an_t (an_t h1).2).1, (an_t (an_t h1).2).2⟩
        | false => rw [h1, iteO_ff] at hm; exact absurd hm (by simp)
      have ne1 : (1 : ℂ) ≠ -1 := by intro h; have := congrArg Complex.re h; norm_num at this
      cases cp : ckp x.t with
      | false =>
        -- the letter `p` is missing
        rw [cp, iteO_ff] at he
        cases c2 : an (ckq x.t) (ckj x.t) with
        | false => rw [c2, iteO_ff] at he; exact absurd he (by simp)
        | true =>
          rw [c2, iteO_tt] at he
          obtain ⟨cq, cj⟩ := an_t c2
          obtain ⟨hv, hP, hM⟩ := ms he
          refine Or.inr (Or.inl ⟨lamq x.t, lamj x.t, (let_q cq h HP).1, (let_j cj h HP).1, fun e hee => ?_⟩)
          have N := NP cq cj hv (eq := 1) (ej := e) (Or.inl rfl) hee
          rw [one_mul] at N
          rcases hee with rfl | rfl
          · exact N.1 hP rfl
          · exact N.2 hM (Ne.symm ne1)
      | true =>
        rw [cp, iteO_tt] at he
        cases cq : ckq x.t with
        | false =>
          rw [cq, iteO_ff] at he
          cases cj : ckj x.t with
          | false => rw [cj, iteO_ff] at he; exact absurd he (by simp)
          | true =>
            rw [cj, iteO_tt] at he
            obtain ⟨hv, hP, hM⟩ := ms he
            refine Or.inr (Or.inr (Or.inl ⟨lamp x.t, lamj x.t, (let_p cp h HP).1, (let_j cj h HP).1, fun e hee => ?_⟩))
            have N := NQ cp cj hv (ej := e) (ep := 1) hee (Or.inl rfl)
            rw [one_mul] at N
            rcases hee with rfl | rfl
            · exact N.1 hP rfl
            · exact N.2 hM ne1
        | true =>
          rw [cq, iteO_tt] at he
          cases cj : ckj x.t with
          | false =>
            rw [cj, iteO_ff] at he
            obtain ⟨hv, hP, hM⟩ := ms he
            refine Or.inr (Or.inr (Or.inr ⟨lamp x.t, lamq x.t, (let_p cp h HP).1, (let_q cq h HP).1, fun e hee => ?_⟩))
            have N := NJ cp cq hv (ep := 1) (eq := e) (Or.inl rfl) hee
            rw [one_mul] at N
            rcases hee with rfl | rfl
            · exact N.1 hP rfl
            · exact N.2 hM (Ne.symm ne1)
          | true =>
            -- all letters
            rw [cj, iteO_tt] at he
            unfold full at he
            rw [fr_eq] at he
            obtain ⟨s0, s1, s2⟩ := lamS_st x.t
            have E : e2 0 = 1 ∧ e2 1 = -1 ∧ e2 2 = 1 ∧ e2 3 = -1 ∧ e3 0 = 1 ∧ e3 1 = 1 ∧ e3 2 = -1 ∧ e3 3 = -1 := by unfold e2 e3; norm_num
            obtain ⟨a0, a1, a2, a3, c0, c1, c2, c3⟩ := E
            have G0 : ∀ i < 4, (iteN (T1b.ck (T2I.t x)) (T1b.dd (T2I.t x)) (nat_lit 0)).testBit i = true → DeadP C S M g αp αq αj v_G0 v_G1 v_Q1 v_Q2 v_Q3 v_Q4 v_Q5 v_Q6 v_u (L * r) (lamp x.t) (lamq x.t) (lamj x.t) i := by
              -- T1
              have hdd : T1b.dd (T2I.t x) = bits (T0 x.t) (T1 x.t) (T2 x.t) (T3 x.t) := rfl
              cases c1' : ck x.t with
              | false => intro i _ hi; rw [iteN_ff, Nat.zero_testBit] at hi; exact absurd hi (by simp)
              | true =>
                obtain ⟨-, -, -, w0, w1, w2, w3⟩ := sound c1' b1 b2 b3 b4 HB h_u hlv
                obtain ⟨d0, d1, d2, d3⟩ := bits_ok (T0 x.t) (T1 x.t) (T2 x.t) (T3 x.t)
                rw [iteN_tt, hdd]
                refine lt4 ?_ ?_ ?_ ?_
                · intro hi; rw [d0] at hi; refine Or.inl ?_; rw [a0, c0]; exact w0 hi
                · intro hi; rw [d1] at hi; refine Or.inl ?_; rw [a1, c1]; exact w1 hi
                · intro hi; rw [d2] at hi; refine Or.inl ?_; rw [a2, c2]; exact w2 hi
                · intro hi; rw [d3] at hi; refine Or.inl ?_; rw [a3, c3]; exact w3 hi
            have G1 : ∀ b, (∀ i < 4, b.testBit i = true → DeadP C S M g αp αq αj v_G0 v_G1 v_Q1 v_Q2 v_Q3 v_Q4 v_Q5 v_Q6 v_u (L * r) (lamp x.t) (lamq x.t) (lamj x.t) i) → ∀ i < 4, (sp x b).testBit i = true → DeadP C S M g αp αq αj v_G0 v_G1 v_Q1 v_Q2 v_Q3 v_Q4 v_Q5 v_Q6 v_u (L * r) (lamp x.t) (lamq x.t) (lamj x.t) i := by
              intro b hb
              refine st_ok hb (fun hv hk => lt4 ?_ ?_ ?_ ?_) (fun hv hk => lt4 ?_ ?_ ?_ ?_)
              · intro _; exact Or.inr (Or.inl ((NP cq cj hv (e2_sg 0) (e3_sg 0)).1 hk (by rw [a0, c0])))
              · intro hi; exact absurd hi (by decide)
              · intro hi; exact absurd hi (by decide)
              · intro _; exact Or.inr (Or.inl ((NP cq cj hv (e2_sg 3) (e3_sg 3)).1 hk (by rw [a3, c3])))
              · intro hi; exact absurd hi (by decide)
              · intro _; exact Or.inr (Or.inl ((NP cq cj hv (e2_sg 1) (e3_sg 1)).2 hk (by rw [a1, c1]; exact ne1)))
              · intro _; exact Or.inr (Or.inl ((NP cq cj hv (e2_sg 2) (e3_sg 2)).2 hk (by rw [a2, c2]; exact Ne.symm ne1)))
              · intro hi; exact absurd hi (by decide)
            have G2 : ∀ b, (∀ i < 4, b.testBit i = true → DeadP C S M g αp αq αj v_G0 v_G1 v_Q1 v_Q2 v_Q3 v_Q4 v_Q5 v_Q6 v_u (L * r) (lamp x.t) (lamq x.t) (lamj x.t) i) → ∀ i < 4, (sq x b).testBit i = true → DeadP C S M g αp αq αj v_G0 v_G1 v_Q1 v_Q2 v_Q3 v_Q4 v_Q5 v_Q6 v_u (L * r) (lamp x.t) (lamq x.t) (lamj x.t) i := by
              intro b hb
              have N := fun (hv : vkq x = true) (i : ℕ) => NQ cp cj hv (e3_sg i) (Or.inl rfl : (1 : ℂ) = 1 ∨ (1 : ℂ) = -1)
              simp only [one_mul] at N
              refine st_ok hb (fun hv hk => lt4 ?_ ?_ ?_ ?_) (fun hv hk => lt4 ?_ ?_ ?_ ?_)
              · intro _; exact Or.inr (Or.inr (Or.inl ((N hv 0).1 hk (by rw [c0]))))
              · intro _; exact Or.inr (Or.inr (Or.inl ((N hv 1).1 hk (by rw [c1]))))
              · intro hi; exact absurd hi (by decide)
              · intro hi; exact absurd hi (by decide)
              · intro hi; exact absurd hi (by decide)
              · intro hi; exact absurd hi (by decide)
              · intro _; exact Or.inr (Or.inr (Or.inl ((N hv 2).2 hk (by rw [c2]; exact ne1))))
              · intro _; exact Or.inr (Or.inr (Or.inl ((N hv 3).2 hk (by rw [c3]; exact ne1))))
            have G3 : ∀ b, (∀ i < 4, b.testBit i = true → DeadP C S M g αp αq αj v_G0 v_G1 v_Q1 v_Q2 v_Q3 v_Q4 v_Q5 v_Q6 v_u (L * r) (lamp x.t) (lamq x.t) (lamj x.t) i) → ∀ i < 4, (sj x b).testBit i = true → DeadP C S M g αp αq αj v_G0 v_G1 v_Q1 v_Q2 v_Q3 v_Q4 v_Q5 v_Q6 v_u (L * r) (lamp x.t) (lamq x.t) (lamj x.t) i := by
              intro b hb
              have N := fun (hv : vkj x = true) (i : ℕ) => NJ cp cq hv (Or.inl rfl : (1 : ℂ) = 1 ∨ (1 : ℂ) = -1) (e2_sg i)
              simp only [one_mul] at N
              refine st_ok hb (fun hv hk => lt4 ?_ ?_ ?_ ?_) (fun hv hk => lt4 ?_ ?_ ?_ ?_)
              · intro _; exact Or.inr (Or.inr (Or.inr ((N hv 0).1 hk (by rw [a0]))))
              · intro hi; exact absurd hi (by decide)
              · intro _; exact Or.inr (Or.inr (Or.inr ((N hv 2).1 hk (by rw [a2]))))
              · intro hi; exact absurd hi (by decide)
              · intro hi; exact absurd hi (by decide)
              · intro _; exact Or.inr (Or.inr (Or.inr ((N hv 1).2 hk (by rw [a1]; exact Ne.symm ne1))))
              · intro hi; exact absurd hi (by decide)
              · intro _; exact Or.inr (Or.inr (Or.inr ((N hv 3).2 hk (by rw [a3]; exact Ne.symm ne1))))
            obtain ⟨d', hd', hP⟩ := d2_ok x (iteN (T1b.ck (T2I.t x)) (T1b.dd (T2I.t x)) (nat_lit 0)) (fun d => some (st x.t, d)) (P := DeadP C S M g αp αq αj v_G0 v_G1 v_Q1 v_Q2 v_Q3 v_Q4 v_Q5 v_Q6 v_u (L * r) (lamp x.t) (lamq x.t) (lamj x.t)) G0 G1 G2 G3
            rw [hd', Option.some.injEq, Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            refine Or.inl ?_
            rw [s0, s1, s2]
            exact ⟨(let_p cp h HP).1, (let_q cq h HP).1, (let_j cj h HP).1, hP⟩

end PT.T2c
#print axioms PT.T2c.ev2_sound

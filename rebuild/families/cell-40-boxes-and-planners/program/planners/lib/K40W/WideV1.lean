import K40W.PartV12

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
set_option linter.unusedVariables false

/-!
# `K40W.WideV1` (k40Leaf1, 2026-12-23): the evaluation without the region test, for a chart in which `|v|` may be larger than 1

Next to a double point `X_q ^ 2 = X_j ^ 2` of two bodies that are both not the largest, a square of the chart `(p, q, j)` needs mass boxes of the size of the small distance. In the chart `(q, j, p)` the double point is `u = ± 1` for all masses, but `|v| >= 1` there.
* **`CubPt.scale`**: a datum at `X` is a datum at `σ X`;
* **`branch_w`**: `lam v` is the branch near 1 if `v` is within `|Lc| / 2` of the rough value `Lc` (no condition on the region);
* `Miss.ev2n`, `Miss.evN`: `PT.T2c.ev2`, `K40W.Miss.ev3` without the region test; **`Miss.ev2n_sound`**, **`Miss.evN_sound`**.
-/

namespace K40W

open K40F K40COV PT PT.L35 K40W.Flt

/-! ## 1. scaling -/

/-- **a datum at `X1 : X2 : X3` in every scale** -/
theorem CubPt.scale {x y : ℝ} {A2 A3 w2 w3 X1 X2 X3 : ℂ} {φ V : ℝ} (P : CubPt x y A2 A3 w2 w3 X1 X2 X3 φ V) {σ : ℂ} (hσ : σ ≠ 0) : CubPt x y A2 A3 w2 w3 (σ * X1) (σ * X2) (σ * X3) φ V := by
  obtain ⟨c1, c2, c3, G1, G2, G3, t1, t2, t3, th, C, A2', A3', w2', w3', X1', X2', X3', c1', c2', c3', G1', G2', G3', t1', t2', t3', th', V', E⟩ := P.fold
  have S := C.scale (ρ := σ⁻¹) (σ := σ) (inv_mul_cancel₀ hσ)
  have m1 := mul_ne_zero hσ P.n1; have m2 := mul_ne_zero hσ P.n2; have m3 := mul_ne_zero hσ P.n3
  refine ⟨m1, m2, m3, by linear_combination S.cub, d_ne S.g1' m2 m3, d_ne S.g2' m3 m1, d_ne S.g3' m1 m2, ?_, ?_⟩
  · intro α1 α2 α3 ρ1 ρ2 ρ3 a1 a2 a3 r1 r2 r3
    exact S.tests a1 a2 a3 r1 r2 r3
  · obtain ⟨X1'', X2'', X3'', c1'', c2'', c3'', G1'', G2'', G3'', t1'', t2'', t3'', th'', F⟩ := E.scale hσ
    exact ⟨_, _, _, _, _, _, _, _, _, _, S, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, F⟩

/-! ## 2. the branch of the cube root from a rough value of `v` -/

/-- a third root of unity other than 1 turns a number of the sector of 30 degrees into the left half plane -/
theorem turn_neg {w b : ℂ} (hw : w ^ 3 = 1) (hne : w ≠ 1) (h1 : 0 < b.re) (h2 : 3 * b.im ^ 2 < b.re ^ 2) : (w * b).re < 0 := by
  have h0 : w ^ 2 + w + 1 = 0 := by
    have : (w - 1) * (w ^ 2 + w + 1) = 0 := by linear_combination hw
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · exact h
  have re1 := congrArg Complex.re h0
  have im1 := congrArg Complex.im h0
  simp [pow_two] at re1 im1
  have hi : w.im ≠ 0 := fun h => by rw [h] at re1; nlinarith [sq_nonneg (w.re + 1 / 2)]
  have hre : w.re = -1 / 2 := by
    have : w.im * (2 * w.re + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hi
    · linarith
  have him : w.im ^ 2 = 3 / 4 := by rw [hre] at re1; nlinarith
  rw [Complex.mul_re, hre]
  by_contra hno
  rw [not_lt] at hno
  have hx : b.re / 2 ≤ -(w.im * b.im) := by linarith
  have hx2 : (w.im * b.im) ^ 2 = 3 / 4 * b.im ^ 2 := by rw [mul_pow, him]
  have k := pow_le_pow_left₀ (by linarith) hx 2
  have k2 : (-(w.im * b.im)) ^ 2 = 3 / 4 * b.im ^ 2 := by rw [← hx2]; ring
  rw [k2] at k
  nlinarith

/-- **the branch from a rough value**: `v` within `|Lc| / 2` of `Lc` -/
theorem branch_w {lam Lc v η : ℂ} (hη : (lam * v) ^ 3 = 1 + η) (he : ‖η‖ ≤ 3 / 4) (hL : ‖v - Lc‖ ≤ ‖Lc‖ / 2) (h58 : 5 * ‖lam * Lc‖ ≤ 8 * (lam * Lc).re) : lam * v = cb η := by
  obtain ⟨w, hw, h1⟩ := letcbs (lam := lam) (r := v) (g := v ^ 3) (η := η) (by rw [← mul_pow]; exact hη) rfl (he.trans_lt (by norm_num))
  rcases eq_or_ne w 1 with h | hne
  · rw [h1, h, one_mul]
  exfalso
  have a1 := cb_re_pos he
  have s1 := sector a1 (by rw [cb_cb]; exact (re_one_add he).1)
  have t := turn_neg hw hne a1 s1
  rw [← h1] at t
  have k : lam * v = lam * Lc + lam * (v - Lc) := by ring
  have k1 : -(lam * (v - Lc)).re ≤ ‖lam * Lc‖ / 2 := by
    refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ?_)
    rw [norm_mul, norm_mul]; have := mul_le_mul_of_nonneg_left hL (norm_nonneg lam); linarith
  have k2 := norm_nonneg (lam * Lc)
  rw [k, Complex.add_re] at t
  linarith

/-! ## 3. the evaluation without the region test -/

namespace Miss

open PT.T1b PT.T2c

/-- `PT.T2c.ev2` without its region test -/
def ev2n (x : T2c.T2I) : Option (ℕ × ℕ) :=
  iteO (T1b.ck0 (T2I.t x))
    (iteO (T1b.ckp (T2I.t x))
      (iteO (T1b.ckq (T2I.t x)) (iteO (T1b.ckj (T2I.t x)) (full x) (miss x (vkj x) (T2v.kP (inpj x)) (T2v.kM (inpj x))))
        (iteO (T1b.ckj (T2I.t x)) (miss x (vkq x) (T2v.kP (inpq x)) (T2v.kM (inpq x))) none))
      (iteO (an (T1b.ckq (T2I.t x)) (T1b.ckj (T2I.t x))) (miss x (vkp x) (T2v.kP (inpp x)) (T2v.kM (inpp x))) none))
    none

/-- **the evaluation with the size test, without the region test** -/
def evN (x : T2c.T2I) : Option (ℕ × ℕ) := iteO (sz (T2c.T2I.t x)) (some (T1I.old (T2c.T2I.t x), (nat_lit 15))) (ev2n x)

/-- **the branch of `v` in the evaluation** -/
theorem hlv_of {x : T1I} (hc : ck0 x = true) {μ : ℕ → ℂ} (h : Mo y μ) {G0 G1 Q1 Q2 Q3 Q4 Q5 Q6 u vv : ℂ} (HB : InB x.B μ G0 G1 Q1 Q2 Q3 Q4 Q5 Q6) (h_u : Rg y μ 1 30 x.ua x.ub x.um u) (hG : G0 + G1 * u ^ 3 = vv ^ 3)
    (hb : ‖vv - (((((x.B.lc1 : ℤ) - 8192 : ℤ) : ℂ) + (((x.B.lc2 : ℤ) - 8192 : ℤ) : ℂ) * Complex.I) / 2 ^ 10)‖ ≤ ‖(((((x.B.lc1 : ℤ) - 8192 : ℤ) : ℂ) + (((x.B.lc2 : ℤ) - 8192 : ℤ) : ℂ) * Complex.I) / 2 ^ 10)‖ / 2) :
    lamv x * vv = cb (lamv x ^ 3 * (G0 + G1 * u ^ 3) - 1) := by
  have hη := eta0_le hc h HB h_u
  have hbr : brc (lv1 x) (lv2 x) x.B.lc1 x.B.lc2 = true := (an_t (an_t (an_t hc).2).2).2
  have h58 := brc_ok hbr (lam := lamv x) (Lc := (((((x.B.lc1 : ℤ) - 8192 : ℤ) : ℂ) + (((x.B.lc2 : ℤ) - 8192 : ℤ) : ℂ) * Complex.I) / 2 ^ 10)) (s := 2 ^ 8) (t := 2 ^ 10) (by norm_num) (by norm_num) (by unfold lamv; push_cast; ring) (by push_cast; ring)
  exact branch_w (by rw [hG]; ring) hη hb h58

/-- the registers of the first part -/
theorem pre_w {x : T1I} (hc : ck0 x = true) {μ : ℕ → ℂ} (h : Mo y μ) {G0 G1 Q1 Q2 Q3 Q4 Q5 Q6 u vv : ℂ} (HB : InB x.B μ G0 G1 Q1 Q2 Q3 Q4 Q5 Q6) (h_u : Rg y μ 1 30 x.ua x.ub x.um u) (hG : G0 + G1 * u ^ 3 = vv ^ 3)
    (hlv : lamv x * vv = cb (lamv x ^ 3 * (G0 + G1 * u ^ 3) - 1)) : Pre x μ u (vv ^ 3) vv := by
  have := pre_sound hc h HB h_u hlv
  rwa [hG] at this

set_option maxHeartbeats 8000000 in
/-- **soundness of `ev2n`**: as `PT.T2c.ev2_sound`, for every `v` of the right branch -/
theorem ev2n_sound {x : T2I} {l k : ℕ} (he : ev2n x = some (l, k)) {t1 t2 t3 : ℝ} {ζ : ℂ} (b1 : |t1| ≤ 1) (b2 : |t2| ≤ 1) (b3 : |t3| ≤ 1) (b4 : ‖ζ‖ ≤ 1) {v_G0 v_G1 v_Q1 v_Q2 v_Q3 v_Q4 v_Q5 v_Q6 v_u vv : ℂ}
    (HB : InB x.t.B (mu t1 t2 t3 ζ) v_G0 v_G1 v_Q1 v_Q2 v_Q3 v_Q4 v_Q5 v_Q6) (h_u : Rg y (mu t1 t2 t3 ζ) 1 30 x.t.ua x.t.ub x.t.um v_u) {C : CC} {αp αq αj : ℂ} {κ' : Scl} {S M g : ℝ} (HB2 : InB2 x.c (mu t1 t2 t3 ζ) C αp αq αj κ' S M g)
    (hG : v_G0 + v_G1 * v_u ^ 3 = vv ^ 3) (hb : ck0 x.t = true → lamv x.t * vv = cb (lamv x.t ^ 3 * (v_G0 + v_G1 * v_u ^ 3) - 1)) (hu0 : v_u ≠ 0) :
    Out C S M g αp αq αj v_G0 v_G1 v_Q1 v_Q2 v_Q3 v_Q4 v_Q5 v_Q6 v_u vv l k := by
  unfold ev2n at he
  cases hc : ck0 x.t with
  | false => rw [hc, iteO_ff] at he; exact absurd he (by simp)
  | true =>
    rw [hc, iteO_tt] at he
    have h := L35.mo b1 b2 b3 b4
    have hpr := mu_im t1 t2 t3 ζ
    have hη := eta0_le hc h HB h_u
    have hlv := hb hc
    have hv0 : vv ≠ 0 := by
      intro h0
      have h1 : cb (lamv x.t ^ 3 * (v_G0 + v_G1 * v_u ^ 3) - 1) ^ 3 = 0 := by rw [← hlv, h0, mul_zero]; norm_num
      rw [cb_cb] at h1
      exact one_add_ne (by linarith) h1
    have HP : Pre x.t (mu t1 t2 t3 ζ) v_u (vv ^ 3) vv := pre_w hc h HB h_u hG hlv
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
          have G0 : ∀ i < 4, (iteN (T1b.ck (T2I.t x)) (T1b.dd (T2I.t x)) (nat_lit 0)).testBit i = true → DeadP C S M g αp αq αj v_G0 v_G1 v_Q1 v_Q2 v_Q3 v_Q4 v_Q5 v_Q6 v_u vv (lamp x.t) (lamq x.t) (lamj x.t) i := by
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
          have G1 : ∀ b, (∀ i < 4, b.testBit i = true → DeadP C S M g αp αq αj v_G0 v_G1 v_Q1 v_Q2 v_Q3 v_Q4 v_Q5 v_Q6 v_u vv (lamp x.t) (lamq x.t) (lamj x.t) i) → ∀ i < 4, (T2c.sp x b).testBit i = true → DeadP C S M g αp αq αj v_G0 v_G1 v_Q1 v_Q2 v_Q3 v_Q4 v_Q5 v_Q6 v_u vv (lamp x.t) (lamq x.t) (lamj x.t) i := by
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
          have G2 : ∀ b, (∀ i < 4, b.testBit i = true → DeadP C S M g αp αq αj v_G0 v_G1 v_Q1 v_Q2 v_Q3 v_Q4 v_Q5 v_Q6 v_u vv (lamp x.t) (lamq x.t) (lamj x.t) i) → ∀ i < 4, (T2c.sq x b).testBit i = true → DeadP C S M g αp αq αj v_G0 v_G1 v_Q1 v_Q2 v_Q3 v_Q4 v_Q5 v_Q6 v_u vv (lamp x.t) (lamq x.t) (lamj x.t) i := by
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
          have G3 : ∀ b, (∀ i < 4, b.testBit i = true → DeadP C S M g αp αq αj v_G0 v_G1 v_Q1 v_Q2 v_Q3 v_Q4 v_Q5 v_Q6 v_u vv (lamp x.t) (lamq x.t) (lamj x.t) i) → ∀ i < 4, (T2c.sj x b).testBit i = true → DeadP C S M g αp αq αj v_G0 v_G1 v_Q1 v_Q2 v_Q3 v_Q4 v_Q5 v_Q6 v_u vv (lamp x.t) (lamq x.t) (lamj x.t) i := by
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
          obtain ⟨d', hd', hP⟩ := d2_ok x (iteN (T1b.ck (T2I.t x)) (T1b.dd (T2I.t x)) (nat_lit 0)) (fun d => some (st x.t, d)) (P := DeadP C S M g αp αq αj v_G0 v_G1 v_Q1 v_Q2 v_Q3 v_Q4 v_Q5 v_Q6 v_u vv (lamp x.t) (lamq x.t) (lamj x.t)) G0 G1 G2 G3
          rw [hd', Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          refine Or.inl ?_
          rw [s0, s1, s2]
          exact ⟨(let_p cp h HP).1, (let_q cq h HP).1, (let_j cj h HP).1, hP⟩

/-- **soundness of `evN`** -/
theorem evN_sound {x : T2I} {l k : ℕ} (he : evN x = some (l, k)) {t1 t2 t3 : ℝ} {ζ : ℂ} (b1 : |t1| ≤ 1) (b2 : |t2| ≤ 1) (b3 : |t3| ≤ 1) (b4 : ‖ζ‖ ≤ 1) {v_G0 v_G1 v_Q1 v_Q2 v_Q3 v_Q4 v_Q5 v_Q6 v_u vv : ℂ}
    (HB : InB x.t.B (mu t1 t2 t3 ζ) v_G0 v_G1 v_Q1 v_Q2 v_Q3 v_Q4 v_Q5 v_Q6) (h_u : Rg y (mu t1 t2 t3 ζ) 1 30 x.t.ua x.t.ub x.t.um v_u) {C : CC} {αp αq αj : ℂ} {κ' : Scl} {S M g : ℝ} (HB2 : InB2 x.c (mu t1 t2 t3 ζ) C αp αq αj κ' S M g)
    (hG : v_G0 + v_G1 * v_u ^ 3 = vv ^ 3) (hb : ck0 x.t = true → lamv x.t * vv = cb (lamv x.t ^ 3 * (v_G0 + v_G1 * v_u ^ 3) - 1)) (hu0 : v_u ≠ 0) :
    Out C S M g αp αq αj v_G0 v_G1 v_Q1 v_Q2 v_Q3 v_Q4 v_Q5 v_Q6 v_u vv l k ∨ SzOut v_G0 v_G1 v_Q1 v_Q2 v_Q3 v_Q4 v_Q5 v_Q6 v_u vv := by
  unfold evN at he
  cases hs : sz x.t with
  | false =>
    rw [hs, iteO_ff] at he
    exact Or.inl (ev2n_sound he b1 b2 b3 b4 HB h_u HB2 hG hb hu0)
  | true =>
    right
    obtain ⟨hc, hs⟩ := an_t hs
    have h := L35.mo b1 b2 b3 b4
    have HP := pre_w hc h HB h_u hG (hb hc)
    have eG : vv ^ 3 = v_G0 + v_G1 * v_u ^ 3 := hG.symm
    rcases orB_t hs with hs | hs
    · obtain ⟨-, hs⟩ := an_t hs
      obtain ⟨cq, hs⟩ := an_t hs
      obtain ⟨cj, hm⟩ := an_t hs
      refine Or.inl ⟨lamq x.t, lamj x.t, (let_q cq h HP).1, (let_j cj h HP).1, fun ρ a b hρ ha hb => ?_⟩
      rw [← eG]; exact mp_ok hm h HB HP cq cj hρ ha hb
    · rcases orB_t hs with hs | hs
      · obtain ⟨-, hs⟩ := an_t hs
        obtain ⟨cp, hs⟩ := an_t hs
        obtain ⟨cj, hm⟩ := an_t hs
        refine Or.inr (Or.inl ⟨lamp x.t, lamj x.t, (let_p cp h HP).1, (let_j cj h HP).1, fun ρ a b hρ ha hb => ?_⟩)
        rw [← eG]; exact mq_ok hm h HB HP cp cj hρ ha hb
      · obtain ⟨-, hs⟩ := an_t hs
        obtain ⟨cp, hs⟩ := an_t hs
        obtain ⟨cq, hm⟩ := an_t hs
        refine Or.inr (Or.inr ⟨lamp x.t, lamq x.t, (let_p cp h HP).1, (let_q cq h HP).1, fun ρ a b hρ ha hb => ?_⟩)
        rw [← eG]; exact mj_ok hm h HB HP cp cq hρ ha hb

end Miss

end K40W

#print axioms K40W.CubPt.scale
#print axioms K40W.branch_w
#print axioms K40W.Miss.evN_sound

import K40W.MissV1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40W.MissV2` (k40Leaf1, 2026-12-23): the evaluation `ev3` = `PT.T2c.ev2` (k40Tm4) with the size test in front

* `sz x`: exactly one letter can not be made and the size test of `K40W.MissV1` excludes it;
* `ev3`: region, size test, then `ev2` (same input, same output);
* **`ev3_sound`**: the statement `Out` of `ev2_sound`, or `SzOut`: no letters at all satisfy the relation.
-/

namespace K40W.Miss

open PT PT.L35 PT.T1b K40W.Flt

def nt (b : Bool) : Bool := @Bool.rec (fun _ => Bool) true false b
theorem nt_t {b : Bool} (h : nt b = true) : b = false := by cases b <;> simp_all [nt]

/-- exactly one letter is missing and is excluded by size -/
def sz (x : T1I) : Bool :=
  an (ck0 x) (orB (an (nt (ckp x)) (an (ckq x) (an (ckj x) (mp x)))) (orB (an (nt (ckq x)) (an (ckp x) (an (ckj x) (mq x)))) (an (nt (ckj x)) (an (ckp x) (an (ckq x) (mj x))))))

/-- **the evaluation with the size test** -/
def ev3 (x : T2c.T2I) : Option (ℕ × ℕ) :=
  iteO (rg (T2c.T2I.t x)) (some (T1I.old (T2c.T2I.t x), (nat_lit 15))) (iteO (sz (T2c.T2I.t x)) (some (T1I.old (T2c.T2I.t x), (nat_lit 15))) (T2c.ev2 x))

/-- no letters satisfy the relation: one letter is too large -/
def SzOut (G0 G1 Q1 Q2 Q3 Q4 Q5 Q6 u v : ℂ) : Prop :=
  (∃ lq lj : ℂ, ‖lq ^ 2 * (1 - v ^ 2) - 1‖ ≤ 3 / 4 ∧ ‖lj ^ 2 * (u ^ 2 - 1) - 1‖ ≤ 3 / 4 ∧ ∀ ρ a b : ℂ, ρ ^ 2 * (v ^ 2 - u ^ 2) ^ 3 = 1 → ‖a‖ = 1 → ‖b‖ = 1 →
    (Q1 * v ^ 2 - Q2 * u ^ 2) * (u * v) * ρ + a * ((Q3 * v - Q4 * (G0 + G1 * u ^ 3)) * rho lq (1 - v ^ 2)) + b * ((Q5 * u ^ 3 - Q6 * u) * rho lj (u ^ 2 - 1)) ≠ 0) ∨
  (∃ lp lj : ℂ, ‖lp ^ 2 * (v ^ 2 - u ^ 2) - 1‖ ≤ 3 / 4 ∧ ‖lj ^ 2 * (u ^ 2 - 1) - 1‖ ≤ 3 / 4 ∧ ∀ ρ a b : ℂ, ρ ^ 2 * (1 - v ^ 2) ^ 3 = 1 → ‖a‖ = 1 → ‖b‖ = 1 →
    (Q3 * v - Q4 * (G0 + G1 * u ^ 3)) * ρ + a * ((Q1 * v ^ 2 - Q2 * u ^ 2) * (u * v) * rho lp (v ^ 2 - u ^ 2)) + b * ((Q5 * u ^ 3 - Q6 * u) * rho lj (u ^ 2 - 1)) ≠ 0) ∨
  (∃ lp lq : ℂ, ‖lp ^ 2 * (v ^ 2 - u ^ 2) - 1‖ ≤ 3 / 4 ∧ ‖lq ^ 2 * (1 - v ^ 2) - 1‖ ≤ 3 / 4 ∧ ∀ ρ a b : ℂ, ρ ^ 2 * (u ^ 2 - 1) ^ 3 = 1 → ‖a‖ = 1 → ‖b‖ = 1 →
    (Q5 * u ^ 3 - Q6 * u) * ρ + a * ((Q1 * v ^ 2 - Q2 * u ^ 2) * (u * v) * rho lp (v ^ 2 - u ^ 2)) + b * ((Q3 * v - Q4 * (G0 + G1 * u ^ 3)) * rho lq (1 - v ^ 2)) ≠ 0)

/-- the registers of the first part at a point of the region -/
theorem pre_of {x : T1I} (hc : ck0 x = true) {μ : ℕ → ℂ} (h : Mo y μ) {G0 G1 Q1 Q2 Q3 Q4 Q5 Q6 u : ℂ} (HB : InB x.B μ G0 G1 Q1 Q2 Q3 Q4 Q5 Q6) (h_u : Rg y μ 1 30 x.ua x.ub x.um u) {L κ r : ℂ} (hG0 : G0 = L ^ 3) (hG1 : G1 = L ^ 3 * κ)
    (hL : ‖L - (((((x.B.lc1 : ℤ) - 8192 : ℤ) : ℂ) + (((x.B.lc2 : ℤ) - 8192 : ℤ) : ℂ) * Complex.I) / 2 ^ 10)‖ ≤ ‖L‖ / 16) (r3 : 1 / 2 ≤ (1 + κ * u ^ 3).re) (r4 : r ^ 3 = 1 + κ * u ^ 3) (r5 : 0 < r.re) : Pre x μ u ((L * r) ^ 3) (L * r) := by
  have hG : G0 + G1 * u ^ 3 = L ^ 3 * r ^ 3 := by rw [hG0, hG1, r4]; ring
  have hη := eta0_le hc h HB h_u
  have hbr : brc (lv1 x) (lv2 x) x.B.lc1 x.B.lc2 = true := (an_t (an_t (an_t hc).2).2).2
  have h58 := brc_ok hbr (lam := lamv x) (Lc := (((((x.B.lc1 : ℤ) - 8192 : ℤ) : ℂ) + (((x.B.lc2 : ℤ) - 8192 : ℤ) : ℂ) * Complex.I) / 2 ^ 10)) (s := 2 ^ 8) (t := 2 ^ 10) (by norm_num) (by norm_num) (by unfold lamv; push_cast; ring) (by push_cast; ring)
  have hlv : lamv x * (L * r) = cb (lamv x ^ 3 * (G0 + G1 * u ^ 3) - 1) := branch_v (g := r ^ 3) rfl r5 (by rw [r4]; linarith) (by rw [hG]; ring) hη hL h58
  have := pre_sound hc h HB h_u hlv
  rwa [hG, ← mul_pow] at this

/-- **soundness of `ev3`**: hypotheses as in `PT.T2c.ev2_sound` -/
theorem ev3_sound {x : T2c.T2I} {l k : ℕ} (he : ev3 x = some (l, k)) {t1 t2 t3 : ℝ} {ζ : ℂ} (b1 : |t1| ≤ 1) (b2 : |t2| ≤ 1) (b3 : |t3| ≤ 1) (b4 : ‖ζ‖ ≤ 1) {v_G0 v_G1 v_Q1 v_Q2 v_Q3 v_Q4 v_Q5 v_Q6 v_u : ℂ}
    (HB : InB x.t.B (mu t1 t2 t3 ζ) v_G0 v_G1 v_Q1 v_Q2 v_Q3 v_Q4 v_Q5 v_Q6) (h_u : Rg y (mu t1 t2 t3 ζ) 1 30 x.t.ua x.t.ub x.t.um v_u) {C : CC} {αp αq αj : ℂ} {κ' : T2c.Scl} {S M g : ℝ} (HB2 : T2c.InB2 x.c (mu t1 t2 t3 ζ) C αp αq αj κ' S M g)
    {L κ r : ℂ} (hG0 : v_G0 = L ^ 3) (hG1 : v_G1 = L ^ 3 * κ)
    (hL : ‖L - (((((x.t.B.lc1 : ℤ) - 8192 : ℤ) : ℂ) + (((x.t.B.lc2 : ℤ) - 8192 : ℤ) : ℂ) * Complex.I) / 2 ^ 10)‖ ≤ ‖L‖ / 16)
    (hκ : ‖κ * 2 ^ 10 - ((((x.t.B.kc1 : ℤ) - 65536 : ℤ) : ℂ) + (((x.t.B.kc2 : ℤ) - 65536 : ℤ) : ℂ) * Complex.I)‖ ≤ x.t.B.dk)
    (r1 : ‖v_u‖ ≤ 1) (r2 : ‖L * r‖ ≤ 1) (r3 : 1 / 2 ≤ (1 + κ * v_u ^ 3).re) (r4 : r ^ 3 = 1 + κ * v_u ^ 3) (r5 : 0 < r.re) (hu0 : v_u ≠ 0) :
    T2c.Out C S M g αp αq αj v_G0 v_G1 v_Q1 v_Q2 v_Q3 v_Q4 v_Q5 v_Q6 v_u (L * r) l k ∨ SzOut v_G0 v_G1 v_Q1 v_Q2 v_Q3 v_Q4 v_Q5 v_Q6 v_u (L * r) := by
  unfold ev3 at he
  cases hr : rg x.t with
  | true =>
    have h2 : T2c.ev2 x = some (l, k) := by
      rw [hr, iteO_tt] at he
      unfold T2c.ev2
      rw [hr, iteO_tt]; exact he
    exact Or.inl (T2c.ev2_sound h2 b1 b2 b3 b4 HB h_u HB2 hG0 hG1 hL hκ r1 r2 r3 r4 r5 hu0)
  | false =>
    rw [hr, iteO_ff] at he
    cases hs : sz x.t with
    | false =>
      rw [hs, iteO_ff] at he
      exact Or.inl (T2c.ev2_sound he b1 b2 b3 b4 HB h_u HB2 hG0 hG1 hL hκ r1 r2 r3 r4 r5 hu0)
    | true =>
      right
      obtain ⟨hc, hs⟩ := an_t hs
      have h := L35.mo b1 b2 b3 b4
      have HP := pre_of hc h HB h_u hG0 hG1 hL r3 r4 r5
      have eG : (L * r) ^ 3 = v_G0 + v_G1 * v_u ^ 3 := by rw [hG0, hG1, mul_pow, r4]; ring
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

end K40W.Miss

#print axioms K40W.Miss.ev3_sound

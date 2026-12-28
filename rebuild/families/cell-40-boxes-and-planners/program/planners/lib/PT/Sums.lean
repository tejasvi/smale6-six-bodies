import PT.Read

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option linter.deprecated false
set_option maxHeartbeats 1000000

/-! # PT.Sums (k40Tm4, 2026-12-23): packed Taylor evaluator, part 7: the bounds of a register read from its digits (`Rg.read`), totals (`Rg.tot`, `Rw.tot`) -/

namespace PT

open Finset

/-- all digits from place `d` on, added up at place `d` -/
theorem nd_fold {X n d : ℕ} {w : ℕ → ℕ} (hX : 1 ≤ X) (hd : ∀ s < n, w s ≠ 0 → d ≤ s) (hs : ∑ s ∈ range n, w s < X - 1) : nd X n w % (X ^ (d + 1) - X ^ d) = (∑ s ∈ range n, w s) * X ^ d := by
  have h1 : nd X n w ≡ (∑ s ∈ range n, w s) * X ^ d [MOD X ^ (d + 1) - X ^ d] := by
    rw [sum_mul]
    refine nmodEq_sum _ _ _ fun s hs' => ?_
    by_cases h : w s = 0
    · rw [h, zero_mul, zero_mul]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hd s (mem_range.mp hs') h)
      rw [hk]; exact (pow_fold hX k).mul_left _
  rw [h1, Nat.mod_eq_of_lt]
  have h2 : X ^ (d + 1) - X ^ d = (X - 1) * X ^ d := by rw [pow_succ, Nat.sub_mul, one_mul, mul_comm]
  rw [h2]
  exact Nat.mul_lt_mul_of_pos_right hs (by positivity)

/-- one class sum -/
def cs (w CM Z : ℕ) : ℕ := Nat.mod (Nat.land w CM) Z
/-- several class sums -/
def rdl (w : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: l => Nat.add (cs w p.1 p.2) (rdl w l)

/-- the mask of the places with property `p` -/
def mask (X n : ℕ) (p : ℕ → Bool) : ℕ := nd X n (fun s => if p s then X - 1 else 0)

theorem land_mask {W n : ℕ} {w : ℕ → ℕ} (hw : ∀ s < n, w s < 2 ^ W) (p : ℕ → Bool) : Nat.land (nd (2 ^ W) n w) (mask (2 ^ W) n p) = nd (2 ^ W) n (fun s => if p s then w s else 0) := by
  have hp : 0 < 2 ^ W := by positivity
  unfold mask
  rw [nd_land hw (fun s _ => by split_ifs <;> omega)]
  refine nd_congr fun s hs => ?_
  by_cases h : p s = true
  · rw [if_pos h, if_pos h]
    exact (Nat.and_two_pow_sub_one_eq_mod _ _).trans (Nat.mod_eq_of_lt (hw s hs))
  · rw [if_neg h, if_neg h]; exact Nat.and_zero _

/-- the mask of a class -/
def Ly.CM (y : Ly) (d : ℕ) : ℕ := mask (2 ^ y.W) y.L (fun s => y.K s && Nat.beq (y.cl s) d)
/-- the modulus that adds up at place `d` -/
def Ly.Z (y : Ly) (d : ℕ) : ℕ := (2 ^ y.W) ^ (d + 1) - (2 ^ y.W) ^ d
/-- the class sums of a digit word -/
def Sd (y : Ly) (w : ℕ → ℕ) (d : ℕ) : ℕ := ∑ s ∈ range y.L, if (y.K s && Nat.beq (y.cl s) d) = true then w s else 0

theorem rdl_eq {y : Ly} (hc : ∀ s < y.L, y.K s = true → y.cl s ≤ s) {w : ℕ → ℕ} (hw : ∀ s < y.L, w s < 2 ^ y.W) (hS : ∀ d, Sd y w d < 2 ^ y.W - 1) {n : ℕ} : ∀ ds : List ℕ, ds.Nodup → (∀ d ∈ ds, d < n) →
    rdl (nd (2 ^ y.W) y.L w) (ds.map fun d => (y.CM d, y.Z d)) = nd (2 ^ y.W) n (fun d => if d ∈ ds then Sd y w d else 0)
  | [], _, _ => by simp [rdl, nd]
  | d :: l, hn, hd => by
      obtain ⟨h1, h2⟩ := List.nodup_cons.mp hn
      have ih := rdl_eq hc hw hS l h2 (fun e he => hd e (List.mem_cons_of_mem _ he))
      have hdn := hd d List.mem_cons_self
      show cs _ (y.CM d) (y.Z d) + rdl _ (l.map _) = _
      rw [ih]
      have e1 : cs (nd (2 ^ y.W) y.L w) (y.CM d) (y.Z d) = Sd y w d * (2 ^ y.W) ^ d := by
        show Nat.land _ _ % _ = _
        unfold Ly.CM Ly.Z
        rw [land_mask hw]
        refine nd_fold (Nat.one_le_two_pow) (fun s hs h => ?_) (hS d)
        by_cases h3 : (y.K s && Nat.beq (y.cl s) d) = true
        · rw [Bool.and_eq_true] at h3
          have := hc s hs h3.1
          rw [Nat.eq_of_beq_eq_true h3.2] at this
          exact this
        · rw [if_neg h3] at h; exact absurd rfl h
      rw [e1]
      have e2 : nd (2 ^ y.W) n (fun e => if e ∈ d :: l then Sd y w e else 0) = nd (2 ^ y.W) n (fun e => if e = d then Sd y w d else 0) + nd (2 ^ y.W) n (fun e => if e ∈ l then Sd y w e else 0) := by
        rw [nd_add]
        refine nd_congr fun e _ => ?_
        by_cases he : e = d
        · subst he; simp [h1]
        · simp [he]
      have e3 : nd (2 ^ y.W) n (fun e => if e = d then Sd y w d else 0) = Sd y w d * (2 ^ y.W) ^ d := by
        unfold nd; rw [sum_eq_single_of_mem d (mem_range.mpr hdn) (fun e _ he => by simp [he])]; simp
      rw [e2, e3]

/-- the constants of reading -/
structure Rdc (W n : ℕ) (BB N1 PP J P : ℕ) : Prop where
  hW : 1 ≤ W
  hB : BB = nd (2 ^ W) n (fun _ => 2 ^ (W - 1))
  hN : N1 = 2 ^ (W * n) - 1
  hP : PP = nd (2 ^ W) n (fun _ => 2 ^ (W - 1) - 1)
  hJ : J = nd (2 ^ W) n (fun _ => 1)
  hQ : P = 2 ^ (W - 1) - 1

/-- the digit word of a clean register: `16 max + 7 min` of all coefficients -/
def dw (BB N1 PP J P w1 a b : ℕ) : ℕ := mo J P w1 BB (abw PP J w1 (Nat.land (Nat.add a BB) N1)) (abw PP J w1 (Nat.land (Nat.add b BB) N1))
/-- the digit word of a raw register (`BC` = bias plus a multiple of the modulus above `A2`, `B2`) -/
def dwr (BC BB N1 PP J P w1 A1 A2 B1 B2 : ℕ) : ℕ := mo J P w1 BB (abw PP J w1 (Nat.land (Nat.sub (Nat.add A1 BC) A2) N1)) (abw PP J w1 (Nat.land (Nat.sub (Nat.add B1 BC) B2) N1))

theorem dwr_eq {W n BB N1 PP J P : ℕ} (hc : Rdc W n BB N1 PP J P) {BC C A1 A2 B1 B2 : ℕ} (hBC : BC = BB + C) (hC : 2 ^ (W * n) ∣ C) (hA : A2 ≤ C) (hB : B2 ≤ C) {f g : ℕ → ℤ}
    (h1 : (A1 : ℤ) - A2 ≡ ev (2 ^ W) n f [ZMOD (2 ^ W) ^ n]) (h2 : (B1 : ℤ) - B2 ≡ ev (2 ^ W) n g [ZMOD (2 ^ W) ^ n]) (hf : ∀ s < n, |f s| < 2 ^ (W - 1)) (hg : ∀ s < n, |g s| < 2 ^ (W - 1)) :
    dwr BC BB N1 PP J P (W - 1) A1 A2 B1 B2 = nd (2 ^ W) n (fun s => m16 (f s) (g s)) := by
  have hp : (2 : ℤ) ^ W = 2 * 2 ^ (W - 1) := by rw [← pow_succ']; congr 1; have := hc.hW; omega
  have rg : ∀ {f : ℕ → ℤ}, (∀ s < n, |f s| < 2 ^ (W - 1)) → ∀ s < n, 0 ≤ f s + ((2 ^ (W - 1) : ℕ) : ℤ) ∧ f s + ((2 ^ (W - 1) : ℕ) : ℤ) < 2 ^ W := fun hf s hs => by
    have := abs_lt.mp (hf s hs); push_cast; rw [hp]; constructor <;> linarith
  have ab : ∀ {f : ℕ → ℤ}, (∀ s < n, |f s| < 2 ^ (W - 1)) → ∀ s < n, ab1 (f s) < 2 ^ (W - 1) := fun {f} hf s hs => by
    have h3 := hf s hs
    have h4 := ab1_le (f s)
    rw [Int.abs_eq_natAbs] at h3
    have : (f s).natAbs < 2 ^ (W - 1) := by exact_mod_cast h3
    omega
  have hBC' : BC = nd (2 ^ W) n (fun _ => 2 ^ (W - 1)) + C := by rw [hBC, hc.hB]
  unfold dwr
  rw [hc.hN, dig_rep hBC' hC hA h1 (rg hf), dig_rep hBC' hC hB h2 (rg hg), abw_eq hc.hW hc.hP hc.hJ hf, abw_eq hc.hW hc.hP hc.hJ hg, mo_eq hc.hW hc.hB hc.hJ hc.hQ (ab hf) (ab hg)]
  rfl

theorem dw_eq {W n BB N1 PP J P : ℕ} (hc : Rdc W n BB N1 PP J P) {a b : ℕ} {f g : ℕ → ℤ}
    (h1 : (a : ℤ) ≡ ev (2 ^ W) n f [ZMOD (2 ^ W) ^ n]) (h2 : (b : ℤ) ≡ ev (2 ^ W) n g [ZMOD (2 ^ W) ^ n]) (hf : ∀ s < n, |f s| < 2 ^ (W - 1)) (hg : ∀ s < n, |g s| < 2 ^ (W - 1)) :
    dw BB N1 PP J P (W - 1) a b = nd (2 ^ W) n (fun s => m16 (f s) (g s)) := by
  have := dwr_eq hc (BC := BB) (C := 0) (A1 := a) (A2 := 0) (B1 := b) (B2 := 0) (by simp) (Dvd.intro 0 rfl) le_rfl le_rfl (by simpa using h1) (by simpa using h2) hf hg
  exact this

/-! ## bounds of a clean register from its digits -/

theorem cond_iff (y : Ly) (s d : ℕ) : (y.K s && Nat.beq (y.cl s) d) = true ↔ (y.K s = true ∧ y.cl s = d) := by
  rw [Bool.and_eq_true]
  exact and_congr_right fun _ => ⟨Nat.eq_of_beq_eq_true, fun e => by rw [e]; exact Nat.beq_refl d⟩

theorem Sd_le {y : Ly} (f g : ℕ → ℤ) (d : ℕ) : (Sd y (fun s => m16 (f s) (g s)) d : ℝ) ≤ 23 * cn y (cx f g) d := by
  unfold Sd cn; push_cast; rw [mul_sum]
  refine sum_le_sum fun s _ => ?_
  by_cases h : y.K s = true ∧ y.cl s = d
  · rw [if_pos (by rw [Bool.and_eq_true]; exact ⟨h.1, by rw [h.2]; exact Nat.beq_refl d⟩), if_pos h]; exact m16_le f g s
  · rw [if_neg (fun e => h (by rw [Bool.and_eq_true] at e; exact ⟨e.1, Nat.eq_of_beq_eq_true e.2⟩)), if_neg h, mul_zero]

theorem cn_le_Sd {y : Ly} (f g : ℕ → ℤ) (d : ℕ) : 16 * cn y (cx f g) d ≤ Sd y (fun s => m16 (f s) (g s)) d + 23 * y.np := by
  rw [np_cast]
  unfold Sd cn; push_cast; rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  simp only [cond_iff]
  by_cases h : y.K s = true ∧ y.cl s = d
  · rw [if_pos h, if_pos h, if_pos h.1]; have := m16_ge f g s; linarith
  · rw [if_neg h, if_neg h]; split_ifs <;> norm_num

/-- the new bound word: class sums of the digit word `w` (sixteenths, rounded up), rest of the old word -/
def rfr (RD MM RM M S : ℕ) : ℕ := Nat.add (rnm RD (nat_lit 4) MM S) (Nat.land M RM)

/-- **the bounds of a clean register read from its digits** (`ds` = the classes that occur) -/
theorem Rg.read {y : Ly} {μ : ℕ → ℂ} (h : Mo y μ) {j q a b M : ℕ} {z : ℂ} (r : Rg y μ j q a b M z) {BB N1 PP J P RD MM RM r0 : ℕ} (hc : Rdc y.W y.L BB N1 PP J P) (hm : Rmc y.W (y.D + 2) 4 r0 RD MM)
    (hRM : RM = (2 ^ y.W - 1) * (2 ^ y.W) ^ (y.D + 1)) (h23 : 23 * y.np ≤ 16 * r0) {ds : List ℕ} (hn : ds.Nodup) (hd : ∀ d ∈ ds, d ≤ y.D) (hds : ∀ s < y.L, y.K s = true → y.cl s ∈ ds)
    (hcs : ∀ s < y.L, y.K s = true → y.cl s ≤ s) (hR : 23 * (j * 2 ^ y.u) + (r0 + 1) * 16 < 2 ^ y.W) (hj : 1 ≤ j) (hr0 : 2 * (r0 + 1) ≤ 2 ^ y.u) :
    Rg y μ (2 * j) q a b (rfr RD MM RM M (rdl (dw BB N1 PP J P (y.W - 1) a b) (ds.map fun d => (y.CM d, y.Z d)))) z := by
  obtain ⟨⟨f, g, m, s0, s1, s2, s3, s4, s5, s6⟩, ha, hb⟩ := r
  have hW2 : 2 ^ y.W = 2 * 2 ^ (y.W - 1) := by rw [← pow_succ']; congr 1; have := hc.hW; omega
  -- the digits
  have dg : ∀ s < y.L, ‖cx f g s‖ ≤ ((j * 2 ^ y.u : ℕ) : ℝ) := fun s hs => by
    by_cases hK : y.K s = true
    · have h1 := h.cD s hs hK
      exact ((le_cn (cx f g) hs hK).trans (s5 _ h1)).trans (by exact_mod_cast (s4 _ (by omega)).le)
    · rw [s0 s hs (by simpa using hK), norm_zero]; positivity
  have sm : ∀ x : ℤ, |(x : ℝ)| ≤ ((j * 2 ^ y.u : ℕ) : ℝ) → |x| < 2 ^ (y.W - 1) := fun x hx => by
    have h1 : |x| ≤ ((j * 2 ^ y.u : ℕ) : ℤ) := by exact_mod_cast hx
    have h2 : j * 2 ^ y.u < 2 ^ (y.W - 1) := by omega
    exact h1.trans_lt (by exact_mod_cast h2)
  have e1 := dw_eq hc s1 s2 (fun s hs => sm _ ((abs_re_cx f g s).trans (dg s hs))) (fun s hs => sm _ ((abs_im_cx f g s).trans (dg s hs)))
  have hw : ∀ s < y.L, m16 (f s) (g s) < 2 ^ y.W := fun s hs => by
    have h1 := (m16_le f g s).trans (mul_le_mul_of_nonneg_left (dg s hs) (by norm_num))
    have h2 : m16 (f s) (g s) ≤ 23 * (j * 2 ^ y.u) := by exact_mod_cast h1
    omega
  -- the class sums
  have hSm : ∀ d ≤ y.D, Sd y (fun s => m16 (f s) (g s)) d < 23 * (j * 2 ^ y.u) := fun d hd => by
    have h1 := (Sd_le f g d).trans (mul_le_mul_of_nonneg_left (s5 d hd) (by norm_num))
    have h2 : Sd y (fun s => m16 (f s) (g s)) d ≤ 23 * m d := by exact_mod_cast h1
    have := s4 d (by omega)
    omega
  have hS0 : ∀ d, d ∉ ds → cn y (cx f g) d = 0 ∧ Sd y (fun s => m16 (f s) (g s)) d = 0 := fun d hd' => by
    have h1 : ∀ s < y.L, ¬(y.K s = true ∧ y.cl s = d) := fun s hs e => hd' (by rw [← e.2]; exact hds s hs e.1)
    refine ⟨sum_eq_zero fun s hs => if_neg (h1 s (mem_range.mp hs)), sum_eq_zero fun s hs => if_neg fun e => ?_⟩
    rw [Bool.and_eq_true] at e
    exact h1 s (mem_range.mp hs) ⟨e.1, Nat.eq_of_beq_eq_true e.2⟩
  have hS : ∀ d, Sd y (fun s => m16 (f s) (g s)) d < 2 ^ y.W - 1 := fun d => by
    by_cases hd' : d ∈ ds
    · have := hSm d (hd d hd'); omega
    · rw [(hS0 d hd').2]; omega
  rw [e1, rdl_eq hcs hw hS (n := y.D + 2) ds hn (fun d hd' => by have := hd d hd'; omega)]
  set S : ℕ → ℕ := fun d => if d ∈ ds then Sd y (fun s => m16 (f s) (g s)) d else 0 with hSdef
  have hSl : ∀ d, S d < 23 * (j * 2 ^ y.u) := fun d => by
    rw [hSdef]; beta_reduce; split_ifs with h1
    · exact hSm d (hd d h1)
    · have : 0 < j * 2 ^ y.u := Nat.mul_pos hj (by positivity)
      omega
  obtain ⟨k1, -⟩ := rnm_eq hm (m := S) (fun d _ => by have := hSl d; norm_num; omega)
  -- the rest of the old word
  have mW : ∀ d < y.D + 2, m d < 2 ^ y.W := fun d hd' => by have := s4 d hd'; omega
  have k2 : Nat.land M RM = nd (2 ^ y.W) (y.D + 2) (fun d => if d = y.D + 1 then m (y.D + 1) else 0) := by
    have e2 : RM = mask (2 ^ y.W) (y.D + 2) (fun d => Nat.beq d (y.D + 1)) := by
      unfold mask nd
      rw [sum_eq_single_of_mem (y.D + 1) (mem_range.mpr (by omega)) (fun d _ hd' => by
        have e : Nat.beq d (y.D + 1) = false := by
          cases h : Nat.beq d (y.D + 1) with
          | false => rfl
          | true => exact absurd (Nat.eq_of_beq_eq_true h) hd'
        simp [e])]
      beta_reduce
      rw [if_pos (Nat.beq_refl _), hRM]
    rw [s3, e2, land_mask mW]
    refine nd_congr fun d _ => ?_
    by_cases hd' : d = y.D + 1
    · rw [if_pos (by rw [hd']; exact Nat.beq_refl _), if_pos hd', hd']
    · rw [if_neg (fun e => hd' (Nat.eq_of_beq_eq_true e)), if_neg hd']
  have k3 : rfr RD MM RM M (nd (2 ^ y.W) (y.D + 2) S) = nd (2 ^ y.W) (y.D + 2) (fun d => (S d + ((r0 + 1) * 2 ^ 4 - 1)) / 2 ^ 4 + if d = y.D + 1 then m (y.D + 1) else 0) := by
    show rnm RD 4 MM (nd (2 ^ y.W) (y.D + 2) S) + Nat.land M RM = _
    rw [k1, k2, nd_add]
  refine ⟨⟨f, g, _, s0, s1, s2, k3, ?_, ?_, ?_⟩, ha.trans_le (Nat.mul_le_mul_right _ (by omega)), hb.trans_le (Nat.mul_le_mul_right _ (by omega))⟩
  · intro d hd'
    have h1 := hSl d
    have h2 := s4 (y.D + 1) (by omega)
    have h3 : 2 ^ y.u ≤ j * 2 ^ y.u := Nat.le_mul_of_pos_left _ hj
    have h4 : 2 * j * 2 ^ y.u = 2 * (j * 2 ^ y.u) := by ring
    rw [h4]
    by_cases hd2 : d = y.D + 1
    · have : S d = 0 := by rw [hSdef]; beta_reduce; rw [if_neg (fun e => by have := hd d e; omega)]
      rw [if_pos hd2, this]; norm_num; omega
    · rw [if_neg hd2]; norm_num; omega
  · intro d hd'
    rw [if_neg (by omega), add_zero]
    refine le_trans ?_ (ceil_div (S d) r0 4)
    by_cases h1 : d ∈ ds
    · have h2 := cn_le_Sd (y := y) f g d
      have h3 : (23 : ℝ) * y.np ≤ 16 * r0 := by exact_mod_cast h23
      rw [hSdef]; beta_reduce; rw [if_pos h1]
      norm_num; linarith
    · rw [(hS0 d h1).1]; positivity
  · rw [if_pos rfl]; push_cast
    exact s6.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))

/-! ## totals -/

theorem kept_sum {y : Ly} {μ : ℕ → ℂ} (h : Mo y μ) (F : ℕ → ℂ) : ∑ i ∈ range (y.D + 1), cn y F i = ∑ s ∈ range y.L, if y.K s = true then ‖F s‖ else 0 := by
  unfold cn
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  by_cases hK : y.K s = true
  · rw [if_pos hK, sum_eq_single_of_mem (y.cl s) (mem_range.mpr (Nat.lt_succ_of_le (h.cD s (mem_range.mp hs) hK))) (fun i _ hi => by rw [if_neg (fun e => hi e.2.symm)]), if_pos ⟨hK, rfl⟩]
  · rw [if_neg hK]; exact sum_eq_zero fun i _ => by rw [if_neg (fun e => hK e.1)]

/-- the total of a digit word on the kept places, plus the rest of the bound word, in sixteenths -/
def tt (KM X1 hs c w M : ℕ) : ℕ := Nat.add (Nat.add (Nat.mod (Nat.land w KM) X1) (Nat.mul (nat_lit 16) (Nat.shiftRight M hs))) c

theorem top_digit {W n : ℕ} {m : ℕ → ℕ} (hm : ∀ d < n, m d < 2 ^ W) : Nat.shiftRight (nd (2 ^ W) (n + 1) m) (W * n) = m n := by
  refine (Nat.shiftRight_eq_div_pow _ _).trans ?_
  have : nd (2 ^ W) (n + 1) m = nd (2 ^ W) n m + 2 ^ (W * n) * m n := by unfold nd; rw [sum_range_succ, pow_mul]; ring
  rw [this, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (nd_lt n m hm), Nat.zero_add]

/-- **an upper bound of a raw register**: `16 |z| 2^q <= E` -/
theorem Rw.tot {y : Ly} {μ : ℕ → ℂ} (h : Mo y μ) {j q A1 A2 B1 B2 M : ℕ} {z : ℂ} (r : Rw y μ j q A1 A2 B1 B2 M z) {BB N1 PP J P BC C KM X1 c : ℕ} (hc : Rdc y.W y.L BB N1 PP J P)
    (hBC : BC = BB + C) (hC : 2 ^ (y.W * y.L) ∣ C) (hC' : j * (8192 * y.N ^ 2) ≤ C) (hKM : KM = mask (2 ^ y.W) y.L y.K) (hX : X1 = 2 ^ y.W - 1) (h23 : 23 * y.np ≤ c)
    (hR : 23 * ((y.D + 1) * (j * y.T)) < 2 ^ y.W - 1) :
    16 * (‖z‖ * 2 ^ q) ≤ (tt KM X1 (y.W * (y.D + 1)) c (dwr BC BB N1 PP J P (y.W - 1) A1 A2 B1 B2) M : ℝ) := by
  obtain ⟨⟨f, g, m, s1, s2, s3, s4, s5, s6, s7⟩, ⟨-, hA⟩, ⟨-, hB⟩⟩ := r
  have hW2 : 2 ^ y.W = 2 * 2 ^ (y.W - 1) := by rw [← pow_succ']; congr 1; have := hc.hW; omega
  have hjT : j * y.T ≤ (y.D + 1) * (j * y.T) := Nat.le_mul_of_pos_left _ (by omega)
  have dg : ∀ s < y.L, ‖cx f g s‖ ≤ ((j * y.T : ℕ) : ℝ) := fun s hs => by
    by_cases hK : y.K s = true
    · have h1 := h.cD s hs hK
      exact ((le_cn (cx f g) hs hK).trans (s5 _ h1)).trans (by exact_mod_cast s4 _ (by omega))
    · exact (s6 s hs (by simpa using hK)).trans (by exact_mod_cast s4 _ (by omega))
  have sm : ∀ x : ℤ, |(x : ℝ)| ≤ ((j * y.T : ℕ) : ℝ) → |x| < 2 ^ (y.W - 1) := fun x hx => by
    have h1 : |x| ≤ ((j * y.T : ℕ) : ℤ) := by exact_mod_cast hx
    have h2 : j * y.T < 2 ^ (y.W - 1) := by omega
    exact h1.trans_lt (by exact_mod_cast h2)
  have e1 := dwr_eq hc hBC hC (hA.trans hC') (hB.trans hC') s1 s2 (fun s hs => sm _ ((abs_re_cx f g s).trans (dg s hs))) (fun s hs => sm _ ((abs_im_cx f g s).trans (dg s hs)))
  have hw : ∀ s < y.L, m16 (f s) (g s) < 2 ^ y.W := fun s hs => by
    have h1 := (m16_le f g s).trans (mul_le_mul_of_nonneg_left (dg s hs) (by norm_num))
    have h2 : m16 (f s) (g s) ≤ 23 * (j * y.T) := by exact_mod_cast h1
    omega
  -- the sum of the kept digits
  have hs1 : ((∑ s ∈ range y.L, if y.K s then m16 (f s) (g s) else 0 : ℕ) : ℝ) ≤ 23 * ∑ i ∈ range (y.D + 1), cn y (cx f g) i := by
    rw [kept_sum h]; push_cast; rw [mul_sum]
    exact sum_le_sum fun s _ => by split_ifs; exacts [m16_le f g s, by norm_num]
  have hs2 : 16 * ∑ i ∈ range (y.D + 1), cn y (cx f g) i ≤ ((∑ s ∈ range y.L, if y.K s then m16 (f s) (g s) else 0 : ℕ) : ℝ) + 23 * y.np := by
    rw [kept_sum h, np_cast]; push_cast; rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun s _ => by split_ifs; exacts [by have := m16_ge f g s; linarith, by norm_num]
  have hs3 : ∑ s ∈ range y.L, (if y.K s then m16 (f s) (g s) else 0) < 2 ^ y.W - 1 := by
    refine lt_of_le_of_lt ?_ hR
    have h1 : ∑ i ∈ range (y.D + 1), cn y (cx f g) i ≤ ∑ i ∈ range (y.D + 1), ((j * y.T : ℕ) : ℝ) := sum_le_sum fun i hi => (s5 i (Nat.lt_succ_iff.mp (mem_range.mp hi))).trans (by exact_mod_cast s4 i (by have := mem_range.mp hi; omega))
    rw [sum_const, card_range, nsmul_eq_mul] at h1
    have h2 := hs1.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
    exact_mod_cast h2
  have e2 : Nat.mod (Nat.land (nd (2 ^ y.W) y.L (fun s => m16 (f s) (g s))) KM) X1 = ∑ s ∈ range y.L, if y.K s then m16 (f s) (g s) else 0 := by
    rw [hKM, land_mask hw, hX]
    have := nd_fold (X := 2 ^ y.W) (n := y.L) (d := 0) (w := fun s => if y.K s then m16 (f s) (g s) else 0) Nat.one_le_two_pow (fun _ _ _ => Nat.zero_le _) hs3
    rw [zero_add, pow_one, pow_zero, mul_one] at this
    exact this
  have e3 : Nat.shiftRight M (y.W * (y.D + 1)) = m (y.D + 1) := by
    rw [s3]; exact top_digit fun d hd => by have := s4 d (by omega); omega
  have e4 : tt KM X1 (y.W * (y.D + 1)) c (dwr BC BB N1 PP J P (y.W - 1) A1 A2 B1 B2) M = (∑ s ∈ range y.L, if y.K s then m16 (f s) (g s) else 0) + 16 * m (y.D + 1) + c := by
    unfold tt; rw [e1, e2, e3]; rfl
  rw [e4, Nat.cast_add, Nat.cast_add, Nat.cast_mul]
  have v := val_le h (cx f g)
  have n2 : ‖z * 2 ^ q‖ = ‖z‖ * 2 ^ q := by rw [norm_mul, norm_pow]; norm_num
  have e5 : ‖z * 2 ^ q‖ ≤ ‖val y μ (cx f g)‖ + m (y.D + 1) := by
    have : z * 2 ^ q = val y μ (cx f g) + (z * 2 ^ q - val y μ (cx f g)) := by ring
    rw [this]; exact (norm_add_le _ _).trans (add_le_add le_rfl s7)
  have h3 : (23 : ℝ) * y.np ≤ c := by exact_mod_cast h23
  rw [← n2]
  push_cast at hs2 ⊢
  linarith

end PT
#print axioms PT.rdl_eq
#print axioms PT.Rg.read
#print axioms PT.Rw.tot

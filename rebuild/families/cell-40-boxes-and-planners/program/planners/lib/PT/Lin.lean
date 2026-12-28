import PT.Reg

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.deprecated false
set_option maxHeartbeats 1000000

/-! # PT.Lin (k40Tm4, 2026-12-23): packed Taylor evaluator, part 5: sums, differences, small multiples, constants, change of scale -/

namespace PT

open Finset

theorem cn_add (y : Ly) (F G : ℕ → ℂ) (d : ℕ) : cn y (fun s => F s + G s) d ≤ cn y F d + cn y G d := by
  unfold cn; rw [← sum_add_distrib]
  exact sum_le_sum fun s _ => by split_ifs; exacts [norm_add_le _ _, by norm_num]
theorem val_add (y : Ly) (μ F G : ℕ → ℂ) : val y μ (fun s => F s + G s) = val y μ F + val y μ G := by
  unfold val; rw [← sum_add_distrib]; exact sum_congr rfl fun s _ => by ring
theorem val_smul (y : Ly) (μ F : ℕ → ℂ) (c : ℂ) : val y μ (fun s => c * F s) = c * val y μ F := by
  unfold val; rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
theorem cn_smul (y : Ly) (F : ℕ → ℂ) (c : ℂ) (d : ℕ) : cn y (fun s => c * F s) d = ‖c‖ * cn y F d := by
  unfold cn; rw [mul_sum]; exact sum_congr rfl fun s _ => by split_ifs <;> simp
theorem cx_add (f g f' g' : ℕ → ℤ) : cx (fun s => f s + f' s) (fun s => g s + g' s) = fun s => cx f g s + cx f' g' s := by funext s; unfold cx; push_cast; ring
theorem cx_neg (f g : ℕ → ℤ) : cx (fun s => -f s) (fun s => -g s) = fun s => (-1 : ℂ) * cx f g s := by funext s; unfold cx; push_cast; ring
theorem cx_I (f g : ℕ → ℤ) : cx (fun s => -g s) f = fun s => Complex.I * cx f g s := by funext s; unfold cx; push_cast; linear_combination (-(g s : ℂ)) * Complex.I_sq
theorem cx_nat (f g : ℕ → ℤ) (n : ℕ) : cx (fun s => (n : ℤ) * f s) (fun s => (n : ℤ) * g s) = fun s => (n : ℂ) * cx f g s := by funext s; unfold cx; push_cast; ring

/-! ## raw registers -/

/-- the value at another scale -/
theorem Rw.cast {y : Ly} {μ : ℕ → ℂ} {j q A1 A2 B1 B2 M : ℕ} {z : ℂ} (r : Rw y μ j q A1 A2 B1 B2 M z) {q' : ℕ} {z' : ℂ} (h : z' * 2 ^ q' = z * 2 ^ q) : Rw y μ j q' A1 A2 B1 B2 M z' := by
  obtain ⟨⟨f, g, m, s1, s2, s3, s4, s5, s6, s7⟩, hA, hB⟩ := r
  exact ⟨⟨f, g, m, s1, s2, s3, s4, s5, s6, by rw [h]; exact s7⟩, hA, hB⟩

/-- sum -/
theorem Rw.add {y : Ly} {μ : ℕ → ℂ} {j q A1 A2 B1 B2 M : ℕ} {z : ℂ} (r : Rw y μ j q A1 A2 B1 B2 M z) {j' A1' A2' B1' B2' M' : ℕ} {z' : ℂ} (r' : Rw y μ j' q A1' A2' B1' B2' M' z') :
    Rw y μ (j + j') q (Nat.add A1 A1') (Nat.add A2 A2') (Nat.add B1 B1') (Nat.add B2 B2') (Nat.add M M') (z + z') := by
  obtain ⟨⟨f, g, m, s1, s2, s3, s4, s5, s6, s7⟩, ⟨a1, a2⟩, ⟨b1, b2⟩⟩ := r
  obtain ⟨⟨f', g', m', t1, t2, t3, t4, t5, t6, t7⟩, ⟨a1', a2'⟩, ⟨b1', b2'⟩⟩ := r'
  have sz : ∀ {x x' : ℕ}, x ≤ j * (8192 * y.N ^ 2) → x' ≤ j' * (8192 * y.N ^ 2) → x + x' ≤ (j + j') * (8192 * y.N ^ 2) := fun h h' => by rw [add_mul]; exact Nat.add_le_add h h'
  refine ⟨⟨fun s => f s + f' s, fun s => g s + g' s, fun d => m d + m' d, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨sz a1 a1', sz a2 a2'⟩, ⟨sz b1 b1', sz b2 b2'⟩⟩
  · rw [ev_add]; show ((A1 + A1' : ℕ) : ℤ) - ((A2 + A2' : ℕ) : ℤ) ≡ _ [ZMOD _]
    push_cast
    rw [show (A1 : ℤ) + A1' - (A2 + A2') = (A1 - A2) + (A1' - A2') by ring]; exact s1.add t1
  · rw [ev_add]; show ((B1 + B1' : ℕ) : ℤ) - ((B2 + B2' : ℕ) : ℤ) ≡ _ [ZMOD _]
    push_cast
    rw [show (B1 : ℤ) + B1' - (B2 + B2') = (B1 - B2) + (B1' - B2') by ring]; exact s2.add t2
  · show M + M' = _; rw [s3, t3, nd_add]
  · intro d hd; rw [add_mul]; exact Nat.add_le_add (s4 d hd) (t4 d hd)
  · intro d hd; rw [cx_add]; push_cast; exact (cn_add y _ _ d).trans (add_le_add (s5 d hd) (t5 d hd))
  · intro s hs hK; rw [cx_add]; push_cast; exact (norm_add_le _ _).trans (add_le_add (s6 s hs hK) (t6 s hs hK))
  · rw [cx_add, val_add]; push_cast
    rw [show (z + z') * 2 ^ q - (val y μ (cx f g) + val y μ (cx f' g')) = (z * 2 ^ q - val y μ (cx f g)) + (z' * 2 ^ q - val y μ (cx f' g')) by ring]
    exact (norm_add_le _ _).trans (add_le_add s7 t7)

/-- negative: exchange the parts -/
theorem Rw.neg {y : Ly} {μ : ℕ → ℂ} {j q A1 A2 B1 B2 M : ℕ} {z : ℂ} (r : Rw y μ j q A1 A2 B1 B2 M z) : Rw y μ j q A2 A1 B2 B1 M (-z) := by
  obtain ⟨⟨f, g, m, s1, s2, s3, s4, s5, s6, s7⟩, ⟨a1, a2⟩, ⟨b1, b2⟩⟩ := r
  refine ⟨⟨fun s => -f s, fun s => -g s, m, ?_, ?_, s3, s4, ?_, ?_, ?_⟩, ⟨a2, a1⟩, ⟨b2, b1⟩⟩
  · rw [ev_neg, show (A2 : ℤ) - A1 = -(A1 - A2) by ring]; exact s1.neg
  · rw [ev_neg, show (B2 : ℤ) - B1 = -(B1 - B2) by ring]; exact s2.neg
  · intro d hd; rw [cx_neg, cn_smul]; simpa using s5 d hd
  · intro s hs hK; rw [cx_neg]; simpa using s6 s hs hK
  · rw [cx_neg, val_smul, show -z * 2 ^ q - -1 * val y μ (cx f g) = -(z * 2 ^ q - val y μ (cx f g)) by ring, norm_neg]; exact s7

/-- times `i`: exchange the parts -/
theorem Rw.mulI {y : Ly} {μ : ℕ → ℂ} {j q A1 A2 B1 B2 M : ℕ} {z : ℂ} (r : Rw y μ j q A1 A2 B1 B2 M z) : Rw y μ j q B2 B1 A1 A2 M (Complex.I * z) := by
  obtain ⟨⟨f, g, m, s1, s2, s3, s4, s5, s6, s7⟩, ⟨a1, a2⟩, ⟨b1, b2⟩⟩ := r
  refine ⟨⟨fun s => -g s, f, m, ?_, s1, s3, s4, ?_, ?_, ?_⟩, ⟨b2, b1⟩, ⟨a1, a2⟩⟩
  · rw [ev_neg, show (B2 : ℤ) - B1 = -(B1 - B2) by ring]; exact s2.neg
  · intro d hd; rw [cx_I, cn_smul, Complex.norm_I, one_mul]; exact s5 d hd
  · intro s hs hK; rw [cx_I, norm_mul, Complex.norm_I, one_mul]; exact s6 s hs hK
  · rw [cx_I, val_smul, show Complex.I * z * 2 ^ q - Complex.I * val y μ (cx f g) = Complex.I * (z * 2 ^ q - val y μ (cx f g)) by ring, norm_mul, Complex.norm_I, one_mul]; exact s7

/-- difference -/
theorem Rw.sub {y : Ly} {μ : ℕ → ℂ} {j q A1 A2 B1 B2 M : ℕ} {z : ℂ} (r : Rw y μ j q A1 A2 B1 B2 M z) {j' A1' A2' B1' B2' M' : ℕ} {z' : ℂ} (r' : Rw y μ j' q A1' A2' B1' B2' M' z') :
    Rw y μ (j + j') q (Nat.add A1 A2') (Nat.add A2 A1') (Nat.add B1 B2') (Nat.add B2 B1') (Nat.add M M') (z - z') := by
  rw [sub_eq_add_neg]; exact r.add r'.neg

/-- a natural multiple of a clean register as a raw register (`n ≤ 2^k`) -/
theorem Rg.sm {y : Ly} {μ : ℕ → ℂ} {j q a b M : ℕ} {z : ℂ} (r : Rg y μ j q a b M z) (n : ℕ) (hn : n * (j * 2 ^ y.u) ≤ y.T) (hN : n * (2 * j) ≤ 8192 * y.N) :
    Rw y μ 1 q (Nat.mul n a) 0 (Nat.mul n b) 0 (Nat.mul n M) (n * z) := by
  obtain ⟨⟨f, g, m, s0, s1, s2, s3, s4, s5, s6⟩, ha, hb⟩ := r
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have sz : ∀ {x : ℕ}, x < j * (2 * y.N) → n * x ≤ 1 * (8192 * y.N ^ 2) := fun hx => by
    rw [one_mul]
    calc n * _ ≤ n * (j * (2 * y.N)) := Nat.mul_le_mul_left n hx.le
      _ = n * (2 * j) * y.N := by ring
      _ ≤ 8192 * y.N * y.N := Nat.mul_le_mul_right _ hN
      _ = 8192 * y.N ^ 2 := by ring
  refine ⟨⟨fun s => (n : ℤ) * f s, fun s => (n : ℤ) * g s, fun d => n * m d, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨sz ha, Nat.zero_le _⟩, ⟨sz hb, Nat.zero_le _⟩⟩
  · rw [ev_smul]; show ((n * a : ℕ) : ℤ) - ((0 : ℕ) : ℤ) ≡ _ [ZMOD _]; push_cast; rw [sub_zero]; exact s1.mul_left _
  · rw [ev_smul]; show ((n * b : ℕ) : ℤ) - ((0 : ℕ) : ℤ) ≡ _ [ZMOD _]; push_cast; rw [sub_zero]; exact s2.mul_left _
  · show n * M = _; rw [s3, nd_smul]
  · intro d hd; rw [one_mul]; exact (Nat.mul_le_mul_left n (s4 d hd).le).trans hn
  · intro d hd; rw [cx_nat, cn_smul, Complex.norm_natCast]; push_cast; exact mul_le_mul_of_nonneg_left (s5 d hd) hn0
  · intro s hs hK; rw [cx_nat]; show ‖(n : ℂ) * cx f g s‖ ≤ _; rw [s0 s hs hK, mul_zero, norm_zero]; positivity
  · rw [cx_nat, val_smul, show (n : ℂ) * z * 2 ^ q - n * val y μ (cx f g) = n * (z * 2 ^ q - val y μ (cx f g)) by ring, norm_mul, Complex.norm_natCast]; push_cast; exact mul_le_mul_of_nonneg_left s6 hn0

/-! ## clean registers -/

theorem Rg.cast {y : Ly} {μ : ℕ → ℂ} {j q a b M : ℕ} {z : ℂ} (r : Rg y μ j q a b M z) {q' : ℕ} {z' : ℂ} (h : z' * 2 ^ q' = z * 2 ^ q) : Rg y μ j q' a b M z' := by
  obtain ⟨⟨f, g, m, s0, s1, s2, s3, s4, s5, s6⟩, ha, hb⟩ := r
  exact ⟨⟨f, g, m, s0, s1, s2, s3, s4, s5, by rw [h]; exact s6⟩, ha, hb⟩

theorem Rg.mono {y : Ly} {μ : ℕ → ℂ} {j q a b M : ℕ} {z : ℂ} (r : Rg y μ j q a b M z) {j' : ℕ} (h : j ≤ j') : Rg y μ j' q a b M z := by
  obtain ⟨⟨f, g, m, s0, s1, s2, s3, s4, s5, s6⟩, ha, hb⟩ := r
  exact ⟨⟨f, g, m, s0, s1, s2, s3, fun d hd => (s4 d hd).trans_le (Nat.mul_le_mul_right _ h), s5, s6⟩, ha.trans_le (Nat.mul_le_mul_right _ h), hb.trans_le (Nat.mul_le_mul_right _ h)⟩

theorem sup_add {y : Ly} {F G : ℕ → ℂ} (hF : Sup y F) (hG : Sup y G) : Sup y (fun s => F s + G s) := fun s hs hK => by show F s + G s = 0; rw [hF s hs hK, hG s hs hK, add_zero]
theorem sup_smul {y : Ly} {F : ℕ → ℂ} (hF : Sup y F) (c : ℂ) : Sup y (fun s => c * F s) := fun s hs hK => by show c * F s = 0; rw [hF s hs hK, mul_zero]

/-- sum -/
theorem Rg.add {y : Ly} {μ : ℕ → ℂ} {j q a b M : ℕ} {z : ℂ} (r : Rg y μ j q a b M z) {j' a' b' M' : ℕ} {z' : ℂ} (r' : Rg y μ j' q a' b' M' z') :
    Rg y μ (j + j') q (Nat.add a a') (Nat.add b b') (Nat.add M M') (z + z') := by
  obtain ⟨⟨f, g, m, s0, s1, s2, s3, s4, s5, s6⟩, ha, hb⟩ := r
  obtain ⟨⟨f', g', m', t0, t1, t2, t3, t4, t5, t6⟩, ha', hb'⟩ := r'
  refine ⟨⟨fun s => f s + f' s, fun s => g s + g' s, fun d => m d + m' d, by rw [cx_add]; exact sup_add s0 t0, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [ev_add]; show ((a + a' : ℕ) : ℤ) ≡ _ [ZMOD _]; push_cast; exact s1.add t1
  · rw [ev_add]; show ((b + b' : ℕ) : ℤ) ≡ _ [ZMOD _]; push_cast; exact s2.add t2
  · show M + M' = _; rw [s3, t3, nd_add]
  · intro d hd; rw [add_mul]; exact Nat.add_lt_add (s4 d hd) (t4 d hd)
  · intro d hd; rw [cx_add]; push_cast; exact (cn_add y _ _ d).trans (add_le_add (s5 d hd) (t5 d hd))
  · rw [cx_add, val_add]; push_cast
    rw [show (z + z') * 2 ^ q - (val y μ (cx f g) + val y μ (cx f' g')) = (z * 2 ^ q - val y μ (cx f g)) + (z' * 2 ^ q - val y μ (cx f' g')) by ring]
    exact (norm_add_le _ _).trans (add_le_add s6 t6)
  · show a + a' < _; rw [add_mul]; exact Nat.add_lt_add ha ha'
  · show b + b' < _; rw [add_mul]; exact Nat.add_lt_add hb hb'

/-- difference (`J` = `2 i` times the modulus) -/
theorem Rg.sub {y : Ly} {μ : ℕ → ℂ} {j q a b M : ℕ} {z : ℂ} (r : Rg y μ j q a b M z) {j' a' b' M' : ℕ} {z' : ℂ} (r' : Rg y μ j' q a' b' M' z') {J i : ℕ} (hJ : J = i * (2 * y.N)) (hj : j' ≤ i) :
    Rg y μ (j + i) q (Nat.sub (Nat.add a J) a') (Nat.sub (Nat.add b J) b') (Nat.add M M') (z - z') := by
  obtain ⟨⟨f, g, m, s0, s1, s2, s3, s4, s5, s6⟩, ha, hb⟩ := r
  obtain ⟨⟨f', g', m', t0, t1, t2, t3, t4, t5, t6⟩, ha', hb'⟩ := r'
  have hJN : ((J : ℕ) : ℤ) ≡ 0 [ZMOD (2 ^ y.W) ^ y.L] := by
    rw [hJ]; refine Int.modEq_zero_iff_dvd.mpr ⟨(i * 2 : ℕ), ?_⟩; unfold Ly.N; push_cast; rw [pow_mul]; ring
  have hle : ∀ {x x' : ℕ}, x' < j' * (2 * y.N) → x' ≤ x + J := fun h => by
    have : j' * (2 * y.N) ≤ i * (2 * y.N) := Nat.mul_le_mul_right _ hj
    omega
  have cg : ∀ {x x' : ℕ} {e e' : ℤ}, x' < j' * (2 * y.N) → (x : ℤ) ≡ e [ZMOD (2 ^ y.W) ^ y.L] → (x' : ℤ) ≡ e' [ZMOD (2 ^ y.W) ^ y.L] → ((x + J - x' : ℕ) : ℤ) ≡ e - e' [ZMOD (2 ^ y.W) ^ y.L] := fun h1 h2 h3 => by
    rw [Nat.cast_sub (hle h1), Nat.cast_add]
    have := (h2.add hJN).sub h3
    rwa [add_zero] at this
  have en : (fun s => cx f g s - cx f' g' s) = cx (fun s => f s - f' s) (fun s => g s - g' s) := by funext s; unfold cx; push_cast; ring
  have en' : (fun s => cx f g s - cx f' g' s) = fun s => cx f g s + (-1 : ℂ) * cx f' g' s := by funext s; ring
  refine ⟨⟨fun s => f s - f' s, fun s => g s - g' s, fun d => m d + m' d, by rw [← en, en']; exact sup_add s0 (sup_smul t0 _), ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [ev_sub]; exact cg ha' s1 t1
  · rw [ev_sub]; exact cg hb' s2 t2
  · show M + M' = _; rw [s3, t3, nd_add]
  · intro d hd; rw [add_mul]; exact Nat.add_lt_add_of_lt_of_le (s4 d hd) ((t4 d hd).le.trans (Nat.mul_le_mul_right _ hj))
  · intro d hd; rw [← en, en']; push_cast
    refine (cn_add y _ _ d).trans (add_le_add (s5 d hd) ?_)
    rw [cn_smul]; simpa using t5 d hd
  · rw [← en, en', val_add, val_smul]; push_cast
    rw [show (z - z') * 2 ^ q - (val y μ (cx f g) + -1 * val y μ (cx f' g')) = (z * 2 ^ q - val y μ (cx f g)) - (z' * 2 ^ q - val y μ (cx f' g')) by ring]
    exact (norm_sub_le _ _).trans (add_le_add s6 t6)
  · show a + J - a' < _; rw [add_mul, hJ]; omega
  · show b + J - b' < _; rw [add_mul, hJ]; omega

/-- a constant `(c + i c') / 2^q` as a register: `a`, `b` are `c`, `c'` modulo the modulus, `n` bounds the modulus of the numerator -/
theorem Rg.cst {y : Ly} {μ : ℕ → ℂ} (h : Mo y μ) {q : ℕ} (c c' : ℤ) {a b n : ℕ} (ha : a < 2 * y.N) (hb : b < 2 * y.N) (ha' : (a : ℤ) ≡ c [ZMOD (y.N : ℤ)]) (hb' : (b : ℤ) ≡ c' [ZMOD (y.N : ℤ)])
    (hn : c ^ 2 + c' ^ 2 ≤ (n : ℤ) ^ 2) (hu : n < 2 ^ y.u) : Rg y μ 1 q a b n (((c : ℂ) + (c' : ℂ) * Complex.I) / 2 ^ q) := by
  have hN : ((y.N : ℕ) : ℤ) = (2 ^ y.W) ^ y.L := by unfold Ly.N; push_cast; rw [pow_mul]
  rw [hN] at ha' hb'
  obtain ⟨h1, h2, h3, h4⟩ := h.h0
  have e1 : ∀ c : ℤ, ev (2 ^ y.W) y.L (fun s => if s = 0 then c else 0) = c := fun c => by
    unfold ev; rw [sum_eq_single_of_mem 0 (mem_range.mpr h1) (fun s _ hs => by simp [hs])]; simp
  have e2 : cx (fun s => if s = 0 then c else 0) (fun s => if s = 0 then c' else 0) = fun s => if s = 0 then (c : ℂ) + c' * Complex.I else 0 := by
    funext s; by_cases hs : s = 0 <;> simp [cx, hs]
  have e3 : ‖(c : ℂ) + c' * Complex.I‖ ≤ n := by
    rw [Complex.norm_def, Complex.normSq_apply]
    refine Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, ?_⟩
    have : ((c : ℝ) ^ 2 + (c' : ℝ) ^ 2) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hn
    simp; nlinarith
  refine ⟨⟨fun s => if s = 0 then c else 0, fun s => if s = 0 then c' else 0, fun d => if d = 0 then n else 0, ?_, by rw [e1]; exact ha', by rw [e1]; exact hb', ?_, ?_, ?_, ?_⟩, by rw [one_mul]; exact ha, by rw [one_mul]; exact hb⟩
  · rw [e2]; intro s _ hK
    show (if s = 0 then _ else _) = (0 : ℂ)
    rw [if_neg (fun e => by rw [e, h2] at hK; exact Bool.noConfusion hK)]
  · unfold nd; rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega)) (fun s _ hs => by simp [hs])]; simp
  · intro d _; rw [one_mul]; beta_reduce; split_ifs
    · exact hu
    · positivity
  · intro d _
    rw [e2]; unfold cn; beta_reduce
    by_cases hd : d = 0
    · rw [if_pos hd, sum_eq_single_of_mem 0 (mem_range.mpr h1) (fun s _ hs => by split_ifs with k1 <;> simp)]
      rw [if_pos ⟨h2, by rw [h3, hd]⟩, if_pos rfl]; exact e3
    · rw [if_neg hd]
      refine le_of_eq_of_le (sum_eq_zero fun s _ => ?_) (by simp)
      by_cases hs : s = 0
      · rw [if_neg (fun e => hd (by rw [← e.2, hs, h3]))]
      · split_ifs <;> simp
  · rw [e2]; beta_reduce; rw [if_neg (by omega)]
    have : val y μ (fun s => if s = 0 then (c : ℂ) + c' * Complex.I else 0) = (c : ℂ) + c' * Complex.I := by
      unfold val; rw [sum_eq_single_of_mem 0 (mem_range.mpr h1) (fun s _ hs => by simp [hs])]; beta_reduce; rw [if_pos rfl, if_pos h2, h4, mul_one]
    rw [this, div_mul_cancel₀ _ (pow_ne_zero _ two_ne_zero)]; simp

end PT
#print axioms PT.Rw.sub
#print axioms PT.Rg.sub
#print axioms PT.Rg.cst
#print axioms PT.Rg.sm
#print axioms PT.Rw.mulI

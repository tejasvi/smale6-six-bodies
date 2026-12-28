import KL1

set_option autoImplicit false

/-!
# KL3.lean: the check of a tree of cells in `(t, P)` over `ℚ` and its soundness; `P >= 4` by one estimate
A leaf: numbers in thousandths. Case `nu <= 1`: `q <= qs` by the centre of mass and HoldC, then pieces of `q` up to `3/2`. Case `nu > 1` (only `t0 < 1`): pieces of
`eta = y (1 + t^2)` down from `3/2` by the upper bound of `J2`, the rest by the centre of mass and HoldC.
-/

namespace KS

structure JP where
  (q z s c r s1 g1 th S : ℕ)

structure UPc where
  (e th S : ℕ)

inductive KTr where
  | leaf (f hh qs z s c r : ℕ) (J : List JP) (U : List UPc) (zz ss : ℕ)
  | tt (x : ℚ) (l r : KTr)
  | pp (x : ℚ) (l r : KTr)

def th3 (n : ℕ) : ℚ := (n : ℚ) / 1000

theorem th3_nn (n : ℕ) : 0 ≤ th3 n := by unfold th3; positivity

def dl (x y : ℚ) : ℚ := max 0 (max x y)

theorem cast17 {x : ℚ} (h : x ≤ 17 / 10) : (x : ℝ) ≤ 17 / 10 := by
  have := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at this; exact this

theorem dl_nn (x y : ℚ) : 0 ≤ dl x y := le_max_left _ _
theorem dl_or (x y : ℚ) : dl x y = 0 ∨ dl x y ≤ x ∨ dl x y ≤ y := by
  unfold dl
  rcases max_choice (0 : ℚ) (max x y) with h | h
  · exact Or.inl h
  · rw [h]
    rcases max_choice x y with h1 | h1
    · exact Or.inr (Or.inl h1.le)
    · exact Or.inr (Or.inr h1.le)

def upOK (t0 t1 ea eb th S j : ℚ) : Bool :=
  decide (th ≤ 17 / 10) && (decide ((1 + t0 ^ 2) * (3 * th - th ^ 3) ≤ ea * (t0 * (1 - 3 * th ^ 2) + (3 * th - th ^ 3))) &&
  (decide ((1 + t1 ^ 2) * (3 * th - th ^ 3) ≤ ea * (t1 * (1 - 3 * th ^ 2) + (3 * th - th ^ 3))) &&
  (decide (S ^ 3 * (1 + t1 ^ 2) ≤ t0 ^ 2 + dl (1 - eb) (ea - 1) ^ 2) && decide (1 - th ^ 2 - 2 * th * t0 ≤ j * (1 + th ^ 2) * S))))

def wOK (t1 P0 P1 f hh q z0 s0 c0 r0 : ℚ) : Bool :=
  decide (q ≤ 1) && (decide (1 ≤ z0) && (decide ((z0 ^ 2 - 1) * (1 + t1 ^ 2) ≤ 4 * P0 ^ 2 * s0 ^ 2) && (decide (z0 ^ 2 - 1 ≤ c0 ^ 2 * z0 ^ 2) &&
  (decide (s0 ^ 3 * (1 + t1 ^ 2 - q) * f + q * hh * c0 ^ 3 * (1 + t1 ^ 2) ≤ r0 ^ 3 * f * (1 + t1 ^ 2)) &&
  (decide (4 * (P0 ^ 2 - P0 + 1) * (1 + r0) * z0 ^ 2 ≤ z0 ^ 2 + 2 * P0 * z0 + 4 * P0 ^ 2) &&
  decide (4 * (P1 ^ 2 - P1 + 1) * (1 + r0) * z0 ^ 2 ≤ z0 ^ 2 + 2 * P1 * z0 + 4 * P1 ^ 2))))))

def kzOK (t1 q z0 : ℚ) : Bool := decide (q < 1) && decide (t1 ^ 2 * (1 - (1 - q) ^ 2) ≤ (z0 ^ 2 - 1) * (1 - q) ^ 2 * (1 + t1 ^ 2))

def jOK (t0 t1 P0 P1 f hh qa : ℚ) (p : JP) : Bool :=
  decide (0 < qa) && (wOK t1 P0 P1 f hh (th3 p.q) (th3 p.z) (th3 p.s) (th3 p.c) (th3 p.r) && (decide (0 < th3 p.g1) &&
  (decide (4 * P1 ^ 2 * th3 p.s1 ^ 2 ≤ (th3 p.z ^ 2 - 1) * (1 + t0 ^ 2)) &&
  (decide (th3 p.z ^ 3 * f * (1 + t0 ^ 2) + th3 p.q * (8 * P1 ^ 3 - th3 p.z ^ 3 * f) ≤ th3 p.g1 ^ 3 * (th3 p.z ^ 3 * f * (1 + t0 ^ 2))) &&
  upOK t0 t1 (qa * (1 + P0 ^ 3)) (th3 p.q * (1 + P1 ^ 3)) (th3 p.th) (th3 p.S) ((1 + t0 ^ 2) / (4 * P1 ^ 2) + (1 / th3 p.g1 + th3 p.s1) ^ 2)))))

def mainOK (t0 t1 P0 P1 f hh : ℚ) : ℚ → List JP → Bool
  | qa, [] => decide (3 / 2 ≤ qa * (1 + P0 ^ 3))
  | qa, p :: l => jOK t0 t1 P0 P1 f hh qa p && mainOK t0 t1 P0 P1 f hh (th3 p.q) l

def endOK (t1 P0 P1 eb z0 s0 : ℚ) : Bool :=
  kzOK t1 (eb / (1 + P0 ^ 3)) z0 && (decide (1 ≤ z0) && (decide (z0 ^ 2 ≤ 4) && (decide (s0 ≤ 1) && (decide ((z0 ^ 2 - 1) * (1 + t1 ^ 2) ≤ 4 * P0 ^ 2 * s0 ^ 2) &&
  (decide (3 * (1 + t1 ^ 2) * z0 ^ 2 ≤ (1 - s0) * (z0 ^ 2 + 2 * P0 * z0 + 4 * P0 ^ 2)) &&
  (decide (12 * (P0 ^ 2 - P0 + 1) * (1 + s0) * z0 ^ 2 ≤ (4 - z0 ^ 2) * (z0 ^ 2 + 2 * P0 * z0 + 4 * P0 ^ 2)) &&
  decide (12 * (P1 ^ 2 - P1 + 1) * (1 + s0) * z0 ^ 2 ≤ (4 - z0 ^ 2) * (z0 ^ 2 + 2 * P1 * z0 + 4 * P1 ^ 2))))))))

def sideOK (t0 t1 P0 P1 z0 s0 : ℚ) : ℚ → List UPc → Bool
  | eb, [] => endOK t1 P0 P1 eb z0 s0
  | eb, u :: l => decide (0 < th3 u.e) && (upOK t0 t1 (th3 u.e) eb (th3 u.th) (th3 u.S) (1 + (1 + t0 ^ 2) / (4 * P1 ^ 2)) && sideOK t0 t1 P0 P1 z0 s0 (th3 u.e) l)

def KTr.ok : KTr → ℚ → ℚ → ℚ → ℚ → Bool
  | .leaf f hh qs z s c r J U zz ss, t0, t1, P0, P1 =>
    decide (0 < th3 f) && (decide (th3 f ^ 4 ≤ 1 + t0 ^ 2) && (decide (0 < th3 hh) && (decide (1 + t1 ^ 2 ≤ th3 hh ^ 2) &&
    (decide (0 < th3 qs) && (kzOK t1 (th3 qs) (th3 z) && (wOK t1 P0 P1 (th3 f) (th3 hh) (th3 qs) (th3 z) (th3 s) (th3 c) (th3 r) &&
    (mainOK t0 t1 P0 P1 (th3 f) (th3 hh) (th3 qs) J && (decide (1 ≤ t0) || sideOK t0 t1 P0 P1 (th3 zz) (th3 ss) (3 / 2) U))))))))
  | .tt x l r, t0, t1, P0, P1 => decide (0 ≤ x) && (l.ok t0 x P0 P1 && r.ok x t1 P0 P1)
  | .pp x l r, t0, t1, P0, P1 => decide (1 ≤ x) && (l.ok t0 t1 P0 x && r.ok t0 t1 x P1)

namespace Rd

variable {t P y a B v g s z : ℝ} (h : Rd t P y a B v g s z)
include h

set_option maxHeartbeats 1000000 in
theorem main_sound {t0 t1 P0 P1 f hh : ℚ} (hc : Cl t P t0 t1 P0 P1 f hh) (hν : 1 + g * s ≤ g) (l : List JP) :
    ∀ qa : ℚ, mainOK t0 t1 P0 P1 f hh qa l = true → (qa : ℝ) * (1 + P ^ 3) < y * (1 + t ^ 2) → False := by
  induction l with
  | nil =>
    intro qa hk hq
    simp only [mainOK, decide_eq_true_eq] at hk
    have k1 := (Rat.cast_le (K := ℝ)).mpr hk
    push_cast at k1
    have p1 : (P0 : ℝ) ^ 3 ≤ P ^ 3 := pow_le_pow_left₀ (by linarith [hc.h3]) hc.h4 3
    have p0 : (0 : ℝ) < 1 + (P0 : ℝ) ^ 3 := by have : (0 : ℝ) < P0 := by linarith [hc.h3]
                                               positivity
    have hqa' : (0 : ℝ) < qa := pos_r (by linarith) p0
    have := mul_le_mul_of_nonneg_left p1 hqa'.le
    linarith [h.hy32]
  | cons p l ih =>
    intro qa hk hq
    simp only [mainOK, jOK, wOK, upOK, Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨⟨hqa, ⟨w0, w1, w2, w3, w4, w5, w6⟩, g0, j1, j2, o1, o2, o3, o4, o5⟩, hl⟩ := hk
    have q0 := th3_nn p.q
    rcases le_or_gt (y * (1 + t ^ 2)) (((th3 p.q : ℚ) : ℝ) * (1 + P ^ 3)) with hq2 | hq2
    · refine h.pieceJ (qa := qa) (q := (th3 p.q : ℚ)) (z0 := (th3 p.z : ℚ)) (s0 := (th3 p.s : ℚ)) (c0 := (th3 p.c : ℚ)) (r0 := (th3 p.r : ℚ)) (s1 := (th3 p.s1 : ℚ)) (g1 := (th3 p.g1 : ℚ))
        (de := (dl (1 - th3 p.q * (1 + P1 ^ 3)) (qa * (1 + P0 ^ 3) - 1) : ℚ)) (th := (th3 p.th : ℚ)) (S := (th3 p.S : ℚ)) hc hν
        (by exact_mod_cast hqa) (by exact_mod_cast q0) (by exact_mod_cast w0) hq hq2 (by exact_mod_cast w1) (by exact_mod_cast th3_nn _) (by exact_mod_cast th3_nn _) (by exact_mod_cast th3_nn _)
        (by exact_mod_cast w2) (by exact_mod_cast w3) (by exact_mod_cast w4) (by exact_mod_cast w5) (by exact_mod_cast w6) (by exact_mod_cast th3_nn _) (by exact_mod_cast g0)
        (by exact_mod_cast j1) (by exact_mod_cast j2) (by exact_mod_cast th3_nn _) (cast17 o1) (by exact_mod_cast o2) (by exact_mod_cast o3)
        (by exact_mod_cast dl_nn _ _) (by exact_mod_cast dl_or _ _) (by exact_mod_cast th3_nn _) (by exact_mod_cast o4) (by exact_mod_cast o5)
    · exact ih _ hl hq2

set_option maxHeartbeats 1000000 in
theorem side_sound {t0 t1 P0 P1 f hh z0 s0 : ℚ} (hc : Cl t P t0 t1 P0 P1 f hh) (hν : g < 1 + g * s) (hs0 : 0 ≤ s0) (l : List UPc) :
    ∀ eb : ℚ, 0 ≤ eb → sideOK t0 t1 P0 P1 z0 s0 eb l = true → y * (1 + t ^ 2) ≤ (eb : ℝ) → False := by
  have hP := h.hP0
  have p1 : (P0 : ℝ) ^ 3 ≤ P ^ 3 := pow_le_pow_left₀ (by linarith [hc.h3]) hc.h4 3
  have p0 : (0 : ℝ) < 1 + (P0 : ℝ) ^ 3 := by have : (0 : ℝ) < P0 := by linarith [hc.h3]
                                             positivity
  induction l with
  | nil =>
    intro eb heb hk hq
    simp only [sideOK, endOK, kzOK, Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨⟨a1, a2⟩, a3, a4, a5, a6, a7, a8, a9⟩ := hk
    have p0' : (0 : ℚ) < 1 + P0 ^ 3 := by exact_mod_cast p0
    refine h.K1 (q := ((eb / (1 + P0 ^ 3) : ℚ) : ℝ)) (z0 := z0) (s0 := s0) hc hν (by exact_mod_cast div_nonneg heb p0'.le) (by exact_mod_cast a1) ?_
      (by exact_mod_cast a3) (by exact_mod_cast a4) (by exact_mod_cast hs0) (by exact_mod_cast a5) (by exact_mod_cast a2) (by exact_mod_cast a6)
      (by exact_mod_cast a7) (by exact_mod_cast a8) (by exact_mod_cast a9)
    push_cast
    have heb' : (0 : ℝ) ≤ eb := by exact_mod_cast heb
    calc y * (1 + t ^ 2) ≤ eb := hq
      _ = eb / (1 + (P0 : ℝ) ^ 3) * (1 + (P0 : ℝ) ^ 3) := by rw [div_mul_cancel₀ _ p0.ne']
      _ ≤ eb / (1 + (P0 : ℝ) ^ 3) * (1 + P ^ 3) := mul_le_mul_of_nonneg_left (by linarith) (div_nonneg heb' p0.le)
  | cons u l ih =>
    intro eb heb hk hq
    simp only [sideOK, upOK, Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨e0, ⟨o1, o2, o3, o4, o5⟩, hl⟩ := hk
    rcases le_or_gt (((th3 u.e : ℚ) : ℝ)) (y * (1 + t ^ 2)) with hq2 | hq2
    · exact h.pieceU (ea := (th3 u.e : ℚ)) (eb := eb) (de := (dl (1 - eb) (th3 u.e - 1) : ℚ)) (th := (th3 u.th : ℚ)) (S := (th3 u.S : ℚ)) hc hν (by exact_mod_cast e0) hq2 hq
        (by exact_mod_cast th3_nn _) (cast17 o1) (by exact_mod_cast o2) (by exact_mod_cast o3)
        (by exact_mod_cast dl_nn _ _) (by exact_mod_cast dl_or _ _) (by exact_mod_cast th3_nn _) (by exact_mod_cast o4) (by exact_mod_cast o5)
    · exact ih _ (th3_nn _) hl hq2.le

set_option maxHeartbeats 1000000 in
theorem tree_sound (T : KTr) : ∀ t0 t1 P0 P1 : ℚ, 0 ≤ t0 → 1 ≤ P0 → T.ok t0 t1 P0 P1 = true → (t0 : ℝ) ≤ t → t ≤ t1 → (P0 : ℝ) ≤ P → P ≤ P1 → False := by
  induction T with
  | leaf f hh qs z0 s0 c r J U zz ss =>
    intro t0 t1 P0 P1 ht0 hP0 hk h1 h2 h3 h4
    simp only [KTr.ok, wOK, kzOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hk
    obtain ⟨b1, b2, b3, b4, b5, ⟨b6, b7⟩, ⟨w0, w1, w2, w3, w4, w5, w6⟩, b8, b9⟩ := hk
    have hc : Cl t P t0 t1 P0 P1 (th3 f : ℚ) (th3 hh : ℚ) := ⟨by exact_mod_cast ht0, h1, h2, by exact_mod_cast hP0, h3, h4, by exact_mod_cast b1, by exact_mod_cast b2, by exact_mod_cast b3, by exact_mod_cast b4⟩
    rcases le_or_gt (1 + g * s) g with hν | hν
    · rcases le_or_gt (y * (1 + t ^ 2)) (((th3 qs : ℚ) : ℝ) * (1 + P ^ 3)) with hq | hq
      · have k1 := h.W (q := (th3 qs : ℚ)) (z0 := (th3 z0 : ℚ)) (s0 := (th3 s0 : ℚ)) (c0 := (th3 c : ℚ)) (r0 := (th3 r : ℚ)) hc hν (by exact_mod_cast th3_nn _) (by exact_mod_cast w0) hq (by exact_mod_cast w1)
          (by exact_mod_cast th3_nn _) (by exact_mod_cast th3_nn _) (by exact_mod_cast th3_nn _) (by exact_mod_cast w2) (by exact_mod_cast w3) (by exact_mod_cast w4) (by exact_mod_cast w5) (by exact_mod_cast w6)
        have k2 := h.kz (t1 := t1) (q := (th3 qs : ℚ)) (z0 := (th3 z0 : ℚ)) h2 (by exact_mod_cast th3_nn _) (by exact_mod_cast b6) (by exact_mod_cast w1) hq (by exact_mod_cast b7)
        linarith
      · exact h.main_sound hc hν J _ b8 hq
    · rcases b9 with b9 | b9
      · have : (1 : ℝ) ≤ t := le_trans (by exact_mod_cast b9) h1
        linarith [h.hT this]
      · refine h.side_sound hc hν (th3_nn ss) U (3 / 2) (by norm_num) b9 ?_
        push_cast; exact h.hy32.le
  | tt x l r ihl ihr =>
    intro t0 t1 P0 P1 ht0 hP0 hk h1 h2 h3 h4
    simp only [KTr.ok, Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨b0, b1, b2⟩ := hk
    rcases le_total t (x : ℝ) with h5 | h5
    · exact ihl t0 x P0 P1 ht0 hP0 b1 h1 h5 h3 h4
    · exact ihr x t1 P0 P1 b0 hP0 b2 h5 h2 h3 h4
  | pp x l r ihl ihr =>
    intro t0 t1 P0 P1 ht0 hP0 hk h1 h2 h3 h4
    simp only [KTr.ok, Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨b0, b1, b2⟩ := hk
    rcases le_total P (x : ℝ) with h5 | h5
    · exact ihl t0 t1 P0 x ht0 hP0 b1 h1 h2 h3 h5
    · exact ihr t0 t1 x P1 ht0 b0 b2 h1 h2 h5 h4

set_option maxHeartbeats 4000000 in
/-- `P >= 4` -/
theorem big (h4 : 4 ≤ P) : False := by
  obtain ⟨X, x0, x1, x2⟩ := h.hX
  have ht := h.ht
  have hP := h.hP0
  have hE := h.hE0
  have hs := h.hs
  have hz := h.hz
  have hz1 := h.z1
  have hv := h.hv
  have hg : 0 < g := lt_trans one_pos h.hg
  have hη := h.hy32
  have hη0 : 0 < y * (1 + t ^ 2) := mul_pos h.hy hE
  have P2 : 16 ≤ P ^ 2 := by nlinarith
  have P3 : 64 ≤ P ^ 3 := by nlinarith
  have P34 : 4 * P ^ 2 ≤ P ^ 3 := by nlinarith [sq_nonneg P]
  -- `X P^3 <= 1.52 t`
  have e2 : X * P ^ 3 ≤ 38 / 25 * t := by
    have i1 : X * (P ^ 3 * (127 / 128)) ≤ X * (1 + P ^ 3 - y * (1 + t ^ 2)) := mul_le_mul_of_nonneg_left (by linarith) x0.le
    have i2 : t * (y * (1 + t ^ 2)) ≤ t * (3 / 2) := mul_le_mul_of_nonneg_left hη.le ht.le
    linarith
  have e2' : X ≤ 1 / 40 * t := by linarith [mul_le_mul_of_nonneg_left P3 x0.le]
  have e3 : 4 * P ^ 2 * s ^ 2 * P ^ 3 ≤ 77 / 25 * t ^ 2 := by
    have i1 := mul_le_mul_of_nonneg_right x2 (by linarith : 0 ≤ P ^ 3)
    have i2 : X * P ^ 3 * (X + 2 * t) ≤ 38 / 25 * t * (1 / 40 * t + 2 * t) := mul_le_mul e2 (by linarith) (by positivity) (by positivity)
    linarith [sq_nonneg t]
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = z ^ 2 - 1 := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; have := one_lt_pow₀ hz1 (n := 2) (by norm_num); linarith
  have hzs := h.zs
  rw [← hx] at hzs
  have e4 : x * P ^ 3 ≤ 77 / 25 := by
    have i0 : x * P ^ 3 * (1 + t ^ 2) = 4 * P ^ 2 * s ^ 2 * P ^ 3 := by rw [← hzs]; ring
    have i1 : x * P ^ 3 * (1 + t ^ 2) ≤ 77 / 25 * (1 + t ^ 2) := by linarith
    exact le_of_mul_le_mul_right i1 hE
  have e5 : s ^ 2 ≤ x := by
    have i1 : 4 * P ^ 2 * s ^ 2 ≤ 4 * P ^ 2 * x := by rw [← hzs]; linarith [mul_le_mul_of_nonneg_left h.hE hx0.le]
    exact le_of_mul_le_mul_left i1 (by positivity)
  -- `rho^2 <= 9/8 x`
  have e6 : (g * s) ^ 3 ≤ 19 / 16 * (s * x) := by
    have i1 := h.vz (t0 := 0) (f := 1) le_rfl ht.le one_pos (by norm_num)
    have i2 : (1 + t ^ 2) * v ≤ 8 * P ^ 3 := by
      have : (1 + t ^ 2) * v * 1 ≤ ((1 + t ^ 2) * v + 1) * z ^ 3 := mul_le_mul (by linarith) (one_le_pow₀ hz1.le) zero_le_one (by positivity)
      linarith
    have i3 : (1 + t ^ 2) * (v * s ^ 3) ≤ (1 + t ^ 2) * (2 * P * s * x) := by
      have := mul_le_mul_of_nonneg_right i2 (pow_pos hs 3).le
      have e : 8 * P ^ 3 * s ^ 3 = (1 + t ^ 2) * (2 * P * s * x) := by linear_combination (-2 * P * s) * hzs
      linarith
    have i4 := le_of_mul_le_mul_left i3 hE
    have i5 : P ^ 3 * ((g ^ 3 - 1) * s ^ 3) ≤ 3 * P * s * x := by
      have j0 : 0 ≤ (g ^ 3 - 1) * s ^ 3 := mul_nonneg (by linarith [one_le_pow₀ h.hg.le (n := 3)]) (pow_pos hs 3).le
      have j1 : (1 + P ^ 3) * ((g ^ 3 - 1) * s ^ 3) = (y * (1 + t ^ 2)) * (v * s ^ 3) := by linear_combination (s ^ 3) * h.hgv
      have j2 : (y * (1 + t ^ 2)) * (v * s ^ 3) ≤ 3 / 2 * (v * s ^ 3) := mul_le_mul_of_nonneg_right hη.le (by positivity)
      linarith
    have i6 : 16 * P * ((g ^ 3 - 1) * s ^ 3) ≤ 3 * P * s * x := by
      have j0 : 0 ≤ (g ^ 3 - 1) * s ^ 3 := mul_nonneg (by linarith [one_le_pow₀ h.hg.le (n := 3)]) (pow_pos hs 3).le
      have : 16 * P ≤ P ^ 3 := by nlinarith
      linarith [mul_le_mul_of_nonneg_right this j0]
    have i7 : P * (16 * ((g ^ 3 - 1) * s ^ 3)) ≤ P * (3 * (s * x)) := by linarith
    have i8 := le_of_mul_le_mul_left i7 hP
    have i9 : s ^ 3 ≤ s * x := by linarith [mul_le_mul_of_nonneg_left e5 hs.le]
    rw [mul_pow]; linarith
  have e7 : (g * s) ^ 2 ≤ 9 / 8 * x := by
    have i1 : ((g * s) ^ 2) ^ 3 ≤ (9 / 8 * x) ^ 3 := by
      calc ((g * s) ^ 2) ^ 3 = ((g * s) ^ 3) ^ 2 := by ring
        _ ≤ (19 / 16 * (s * x)) ^ 2 := pow_le_pow_left₀ (by positivity) e6 2
        _ = 361 / 256 * (s ^ 2 * x ^ 2) := by ring
        _ ≤ 361 / 256 * (x * x ^ 2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e5 (sq_nonneg x)) (by norm_num)
        _ ≤ (9 / 8 * x) ^ 3 := by nlinarith [pow_pos hx0 3]
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) i1
  have e9 : x * P ^ 2 ≤ 77 / 100 := by linarith [mul_le_mul_of_nonneg_left P34 hx0.le]
  have e8 : g * s * P ≤ 94 / 100 := by
    have i1 : (g * s * P) ^ 2 ≤ (94 / 100) ^ 2 := by
      rw [mul_pow]; linarith [mul_le_mul_of_nonneg_right e7 (sq_nonneg P)]
    exact le_of_sq_le_sq i1 (by norm_num)
  have hρ : 0 < g * s := mul_pos hg hs
  have hD : 0 < P ^ 2 - P + 1 := by nlinarith [sq_nonneg (P - 1)]
  -- `4 D (1 + rho) z^2` is small
  have f1 : 4 * (P ^ 2 - P + 1) * (1 + g * s) * z ^ 2 ≤ 4 * P ^ 2 - 24 / 100 * P + 8 := by
    have ez : z ^ 2 = 1 + x := by rw [hx]; ring
    have i1 : (P ^ 2 - P + 1) * (g * s) ≤ P ^ 2 * (g * s) := mul_le_mul_of_nonneg_right (by linarith) hρ.le
    have i2 : P ^ 2 * (g * s) ≤ 94 / 100 * P := by linarith [mul_le_mul_of_nonneg_left e8 hP.le]
    have i3 : g * s ≤ 1 / 4 := by linarith [mul_le_mul_of_nonneg_left h4 hρ.le]
    have i4 : (P ^ 2 - P + 1) * ((1 + g * s) * x) ≤ P ^ 2 * (5 / 4 * x) := mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right (by linarith) hx0.le) (by positivity) (by positivity)
    rw [ez]; linarith
  have f2 : 4 * P ^ 2 + 2 * P + 1 ≤ z ^ 2 + 2 * P * z + 4 * P ^ 2 := by
    have := one_le_pow₀ hz1.le (n := 2)
    linarith [mul_le_mul_of_nonneg_left hz1.le hP.le]
  have x4 : x ≤ 1 / 20 := by linarith [mul_le_mul_of_nonneg_left P3 hx0.le]
  have x5 : x * P ≤ 1 / 5 := by linarith [mul_le_mul_of_nonneg_left h4 (mul_nonneg hx0.le hP.le)]
  rcases le_or_gt (1 + g * s) g with hν | hν
  · have := h.hH1 hν
    linarith
  · have hW : 0 < z ^ 2 + 2 * P * z + 4 * P ^ 2 := by positivity
    have hH := h.hH2 hν
    have s1 : s ≤ 1 := by
      have : s ^ 2 ≤ 1 ^ 2 := by linarith
      exact le_of_sq_le_sq this one_pos.le
    have hgs : 0 ≤ g * s - s := by nlinarith [h.hg]
    have b2 : (z ^ 2 + 2 * P * z + 4 * P ^ 2) * (s ^ 2 - (g * s - s) * (1 - s)) ≤ (z ^ 2 + 2 * P * z + 4 * P ^ 2) * s ^ 2 :=
      mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hgs (by linarith : 0 ≤ 1 - s)]) hW.le
    have b3 : 4 * (P ^ 2 - P + 1) * ((z ^ 2 + 2 * P * z + 4 * P ^ 2) * s ^ 2) ≤ (z ^ 2 + 2 * P * z + 4 * P ^ 2) * (x * (1 + t ^ 2)) := by
      rw [hzs]
      have : (P ^ 2 - P + 1) * (4 * s ^ 2) ≤ P ^ 2 * (4 * s ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have := mul_le_mul_of_nonneg_left this hW.le
      linarith
    have b4 := mul_le_mul_of_nonneg_left b2 (by linarith : 0 ≤ 4 * (P ^ 2 - P + 1))
    have b5 : (1 + t ^ 2) * ((z ^ 2 + 2 * P * z + 4 * P ^ 2) * (3 - x)) < (1 + t ^ 2) * (3 * (4 * (P ^ 2 - P + 1) * (1 + g * s) * z ^ 2)) := by linarith
    have b6 := lt_of_mul_lt_mul_left b5 hE.le
    have b7 : (4 * P ^ 2 + 2 * P + 1) * (3 - x) ≤ (z ^ 2 + 2 * P * z + 4 * P ^ 2) * (3 - x) := mul_le_mul_of_nonneg_right f2 (by linarith)
    linarith

end Rd

end KS

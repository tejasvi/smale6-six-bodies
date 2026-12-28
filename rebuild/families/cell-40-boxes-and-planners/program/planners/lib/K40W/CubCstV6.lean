import K40W.CubCstV5

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# `K40W.CubCstV6` (k40Leaf1, 2026-12-23): the numbers of the Hoelder test from a box of masses

* `hnum B G`: lower and upper bounds of `x + y + x y`, `1 + x + y`, `1 + g ^ 3`, `g ^ 4 + g ^ 3` for `g = G / 2 ^ 10`, exact integers; **`hnum_ok`**;
* `gLow B ff`: `G` with `G / 2 ^ 10 <= t + 1 / t` for every `t` that belongs to an `s` of the box (cube root by some steps, checked; at least 2); `ff` = pattern `(-, -)`; **`gLow_ok`**.
-/

namespace K40W.Flt

open K40W

/-- the numbers of the Hoelder test -/
def hnum (B : MBox) (G : ℕ) : HNum :=
  let e1 := Nat.pow 2 (Nat.mul 2 B.k1)
  let e2 := Nat.pow 2 (Nat.mul 2 B.k2)
  let D := Nat.mul e1 e2
  let a := Nat.mul B.i1 B.i1
  let b := Nat.mul B.i2 B.i2
  let a' := Nat.mul (Nat.add B.i1 1) (Nat.add B.i1 1)
  let b' := Nat.mul (Nat.add B.i2 1) (Nat.add B.i2 1)
  let G3 := Nat.mul (Nat.mul G G) G
  ⟨Nat.div (Nat.mul (Nat.add (Nat.add (Nat.mul a e2) (Nat.mul b e1)) (Nat.mul a b)) 1048576) D, Nat.add 1048576 (Nat.div G3 1024), Nat.add (Nat.add 1048576 (Nat.div G3 1024)) 1,
    Nat.div (Nat.mul (Nat.add D (Nat.add (Nat.mul a e2) (Nat.mul b e1))) 1048576) D, Nat.add (Nat.div (Nat.mul (Nat.add D (Nat.add (Nat.mul a' e2) (Nat.mul b' e1))) 1048576) D) 1,
    Nat.div (Nat.add (Nat.mul G3 G) (Nat.mul G3 1024)) 1048576⟩

theorem fdiv_le {n d : ℕ} (hd : 0 < d) {x : ℝ} (h : (n : ℝ) ≤ x * d) : ((n / d : ℕ) : ℝ) ≤ x := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine Nat.cast_div_le.trans ?_
  rw [div_le_iff₀ hd']; exact h
theorem le_fdiv {n d : ℕ} (hd : 0 < d) {x : ℝ} (h : x * d ≤ n) : x ≤ ((n / d + 1 : ℕ) : ℝ) := by
  have := PT.div_ge hd h
  push_cast; exact this

/-- **the numbers are right for every point of the box** -/
theorem hnum_ok {B : MBox} {G : ℕ} {ξ η s : ℝ} (h : B.Mem ξ η s) : (hnum B G).Ok (ξ ^ 2 + η ^ 2 + ξ ^ 2 * η ^ 2) (1 + ξ ^ 2 + η ^ 2) ((G : ℝ) / 2 ^ 10) := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, -⟩ := h
  obtain ⟨e1, he1⟩ : ∃ e : ℕ, e = 2 ^ (2 * B.k1) := ⟨_, rfl⟩
  obtain ⟨e2, he2⟩ : ∃ e : ℕ, e = 2 ^ (2 * B.k2) := ⟨_, rfl⟩
  have p1 : 0 < e1 := by rw [he1]; positivity
  have p2 : 0 < e2 := by rw [he2]; positivity
  have r1 : (e1 : ℝ) = (2 ^ B.k1) ^ 2 := by rw [he1]; push_cast; rw [← pow_mul, mul_comm]
  have r2 : (e2 : ℝ) = (2 ^ B.k2) ^ 2 := by rw [he2]; push_cast; rw [← pow_mul, mul_comm]
  have i1 : (0 : ℝ) ≤ B.i1 := Nat.cast_nonneg _
  have i2 : (0 : ℝ) ≤ B.i2 := Nat.cast_nonneg _
  -- the squares
  have x1 : (B.i1 : ℝ) * B.i1 ≤ ξ ^ 2 * e1 := by rw [r1, ← mul_pow, ← pow_two]; exact pow_le_pow_left₀ i1 a1 2
  have x2 : ξ ^ 2 * e1 ≤ ((B.i1 : ℝ) + 1) * (B.i1 + 1) := by rw [r1, ← mul_pow, ← pow_two]; exact pow_le_pow_left₀ (i1.trans a1) a2 2
  have y1 : (B.i2 : ℝ) * B.i2 ≤ η ^ 2 * e2 := by rw [r2, ← mul_pow, ← pow_two]; exact pow_le_pow_left₀ i2 b1 2
  have y2 : η ^ 2 * e2 ≤ ((B.i2 : ℝ) + 1) * (B.i2 + 1) := by rw [r2, ← mul_pow, ← pow_two]; exact pow_le_pow_left₀ (i2.trans b1) b2 2
  have q1 : (0 : ℝ) < e1 := by exact_mod_cast p1
  have q2 : (0 : ℝ) < e2 := by exact_mod_cast p2
  have pD : 0 < e1 * e2 := Nat.mul_pos p1 p2
  have k1 := mul_le_mul_of_nonneg_right x1 q2.le
  have k2 := mul_le_mul_of_nonneg_right y1 q1.le
  have k3 : (B.i1 : ℝ) * B.i1 * (B.i2 * B.i2) ≤ ξ ^ 2 * e1 * (η ^ 2 * e2) := mul_le_mul x1 y1 (by positivity) (by positivity)
  have k4 := mul_le_mul_of_nonneg_right x2 q2.le
  have k5 := mul_le_mul_of_nonneg_right y2 q1.le
  have e20 : (2 : ℝ) ^ 20 = 1048576 := by norm_num
  have e10 : (2 : ℝ) ^ 10 = 1024 := by norm_num
  have cK : ((G * G * G / 1024 : ℕ) : ℝ) ≤ ((G : ℝ) / 2 ^ 10) ^ 3 * 2 ^ 20 := fdiv_le (by norm_num) (by push_cast; rw [e20, e10]; apply le_of_eq; ring)
  have cK' : ((G : ℝ) / 2 ^ 10) ^ 3 * 2 ^ 20 ≤ ((G * G * G / 1024 + 1 : ℕ) : ℝ) := le_fdiv (by norm_num) (by push_cast; rw [e20, e10]; apply le_of_eq; ring)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (((B.i1 * B.i1 * 2 ^ (2 * B.k2) + B.i2 * B.i2 * 2 ^ (2 * B.k1) + B.i1 * B.i1 * (B.i2 * B.i2)) * 1048576 / (2 ^ (2 * B.k1) * 2 ^ (2 * B.k2)) : ℕ) : ℝ) ≤ _
    rw [← he1, ← he2]
    refine fdiv_le pD ?_
    push_cast; rw [e20]; nlinarith
  · show ((1048576 + G * G * G / 1024 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add]; push_cast at cK ⊢; rw [e20] at cK ⊢; linarith
  · show _ ≤ ((1048576 + G * G * G / 1024 + 1 : ℕ) : ℝ)
    rw [Nat.cast_add] at cK'
    rw [Nat.cast_add, Nat.cast_add]; push_cast at cK' ⊢; rw [e20] at cK' ⊢; linarith
  · show (((2 ^ (2 * B.k1) * 2 ^ (2 * B.k2) + (B.i1 * B.i1 * 2 ^ (2 * B.k2) + B.i2 * B.i2 * 2 ^ (2 * B.k1))) * 1048576 / (2 ^ (2 * B.k1) * 2 ^ (2 * B.k2)) : ℕ) : ℝ) ≤ _
    rw [← he1, ← he2]
    refine fdiv_le pD ?_
    push_cast; rw [e20]; nlinarith
  · show _ ≤ (((2 ^ (2 * B.k1) * 2 ^ (2 * B.k2) + ((B.i1 + 1) * (B.i1 + 1) * 2 ^ (2 * B.k2) + (B.i2 + 1) * (B.i2 + 1) * 2 ^ (2 * B.k1))) * 1048576 / (2 ^ (2 * B.k1) * 2 ^ (2 * B.k2)) + 1 : ℕ) : ℝ)
    rw [← he1, ← he2]
    refine le_fdiv pD ?_
    push_cast; rw [e20]; nlinarith
  · show (((G * G * G * G + G * G * G * 1024) / 1048576 : ℕ) : ℝ) ≤ _
    refine fdiv_le (by norm_num) ?_
    push_cast; rw [e20, e10]; apply le_of_eq; ring

/-! ## a lower bound of `t + 1 / t` -/

/-- cube root by Newton steps (rough, no proof; checked afterwards) -/
def crt (n : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | i + 1, x => frc (Nat.div (Nat.add (Nat.mul 2 x) (Nat.div n (Nat.mul x x))) 3) fun x' => crt n i x'

/-- the check of `t0 = T / 2^10` for `s <= s1 = (i + 1) / 2^k` -/
def okT (k i T : ℕ) : Bool :=
  Nat.ble 1024 T && Nat.ble (Nat.add (Nat.mul (Nat.mul (Nat.mul T T) T) (Nat.mul 2 (Nat.mul (Nat.add i 1) (Nat.pow 2 k)))) (Nat.mul (Nat.mul (Nat.add i 1) (Nat.add i 1)) (Nat.pow 2 30))) (Nat.mul (Nat.mul (Nat.pow 2 k) (Nat.pow 2 k)) (Nat.pow 2 30))

/-- **a lower bound of `t + 1 / t` in units `2 ^ -10`** -/
def gLow (B : MBox) (ff : Bool) : ℕ :=
  bsel (ff && Nat.beq B.i3 0) 2048 (frc (crt (Nat.div (Nat.mul (Nat.sub (Nat.mul (Nat.pow 2 B.k3) (Nat.pow 2 B.k3)) (Nat.mul (Nat.add B.i3 1) (Nat.add B.i3 1))) (Nat.pow 2 30)) (Nat.mul 2 (Nat.mul (Nat.add B.i3 1) (Nat.pow 2 B.k3)))) 24 65536) fun T =>
    bsel (okT B.k3 B.i3 (Nat.sub T 1)) (frc (Nat.div (Nat.add (Nat.mul (Nat.sub T 1) (Nat.sub T 1)) 1048576) (Nat.sub T 1)) fun G => bsel (Nat.ble 2048 G) G 2048) 2048)

theorem gTwo {b2 b3 : Bool} {s : ℝ} : GLow b2 b3 s (((2048 : ℕ) : ℝ) / 2 ^ 10) := by
  refine ⟨by positivity, fun t ht _ => ?_⟩
  have := g_ge_two ht
  norm_num; norm_num at this; exact this

/-- **the lower bound is right for every point of the box** -/
theorem gLow_ok {B : MBox} {b2 b3 : Bool} {ff : Bool} (hff : ff = (!b2 && !b3)) {ξ η s : ℝ} (h : B.Mem ξ η s) : GLow b2 b3 s ((gLow B ff : ℝ) / 2 ^ 10) := by
  obtain ⟨-, -, c1, c2⟩ := h
  have pk : (0 : ℝ) < 2 ^ B.k3 := by positivity
  have i3 : (0 : ℝ) ≤ B.i3 := Nat.cast_nonneg _
  have s0 : 0 ≤ s := by
    have := i3.trans c1
    exact nonneg_of_mul_nonneg_left this pk
  unfold gLow
  cases h1 : (ff && Nat.beq B.i3 0) with
  | true => rw [bsel_t]; exact gTwo
  | false =>
    rw [bsel_f, frc_eq]
    generalize crt _ 24 65536 = T0
    obtain ⟨T, hT⟩ : ∃ T, T = Nat.sub T0 1 := ⟨_, rfl⟩
    rw [← hT]
    cases h2 : okT B.k3 B.i3 T with
    | false => rw [bsel_f]; exact gTwo
    | true =>
      rw [bsel_t, frc_eq]
      obtain ⟨G, hG⟩ : ∃ G, G = Nat.div (Nat.add (Nat.mul T T) 1048576) T := ⟨_, rfl⟩
      rw [← hG]
      cases h3 : Nat.ble 2048 G with
      | false => rw [bsel_f]; exact gTwo
      | true =>
        rw [bsel_t]
        refine ⟨by positivity, fun t ht hl => ?_⟩
        simp only [okT, Bool.and_eq_true] at h2
        have k1 : 1024 ≤ T := Nat.le_of_ble_eq_true h2.1
        have k2 : T * T * T * (2 * ((B.i3 + 1) * 2 ^ B.k3)) + (B.i3 + 1) * (B.i3 + 1) * 2 ^ 30 ≤ 2 ^ B.k3 * 2 ^ B.k3 * 2 ^ 30 := Nat.le_of_ble_eq_true h2.2
        have k3 : G * T ≤ T * T + 1048576 := by rw [hG]; exact Nat.div_mul_le_self _ _
        have r1 : (1024 : ℝ) ≤ T := by exact_mod_cast k1
        have r2 : (T : ℝ) * T * T * (2 * ((B.i3 + 1) * 2 ^ B.k3)) + (B.i3 + 1) * (B.i3 + 1) * 2 ^ 30 ≤ 2 ^ B.k3 * 2 ^ B.k3 * 2 ^ 30 := by exact_mod_cast k2
        have r3 : (G : ℝ) * T ≤ T * T + 1048576 := by exact_mod_cast k3
        obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 2 ^ B.k3 := ⟨_, rfl⟩
        rw [← hE] at r2 pk c1 c2
        obtain ⟨n, hn⟩ : ∃ n : ℝ, n = B.i3 + 1 := ⟨_, rfl⟩
        rw [← hn] at r2 c2
        have hpos : b2 = true ∨ b3 = true ∨ 0 < s := by
          cases b2 with
          | true => exact Or.inl rfl
          | false =>
            cases b3 with
            | true => exact Or.inr (Or.inl rfl)
            | false =>
              refine Or.inr (Or.inr ?_)
              rw [hff] at h1
              have h4 : Nat.beq B.i3 0 = false := by simpa using h1
              have h5 : B.i3 ≠ 0 := fun h0 => by rw [h0] at h4; exact absurd h4 (by decide)
              have h6 : (1 : ℝ) ≤ B.i3 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h5
              rcases s0.lt_or_eq with h7 | h7
              · exact h7
              · exfalso; rw [← h7, zero_mul] at c1; linarith
        have e30 : (2 : ℝ) ^ 30 = 1024 ^ 3 := by norm_num
        have e10 : (2 : ℝ) ^ 10 = 1024 := by norm_num
        rw [e30] at r2
        refine g_ge (s1 := n / E) (t0 := T / 2 ^ 10) hl ht s0 (by rw [le_div_iff₀ pk]; exact c2) (by rw [e10, le_div_iff₀ (by norm_num)]; linarith) ?_ ?_ hpos
        · rw [e10]
          have e1 : ((T : ℝ) / 1024) ^ 3 * (2 * (n / E)) = (T * T * T * (2 * (n * E))) / (E * E * 1024 ^ 3) := by field_simp
          have e2 : 1 - (n / E) ^ 2 = (E * E * 1024 ^ 3 - n * n * 1024 ^ 3) / (E * E * 1024 ^ 3) := by field_simp
          rw [e1, e2]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        · rw [e10]
          have e1 : (G : ℝ) / 1024 * (T / 1024) = G * T / 1024 ^ 2 := by ring
          have e2 : ((T : ℝ) / 1024) ^ 2 + 1 = (T * T + 1048576) / 1024 ^ 2 := by ring
          rw [e1, e2]
          exact div_le_div_of_nonneg_right r3 (by positivity)

end K40W.Flt

import K40W.WideV1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
set_option linter.unusedVariables false

/-!
# `K40W.WideV2` (k40Leaf1, 2026-12-23): squares in `[-2, 2] ^ 2` and the evaluation without the region test on them

* `regW`: the square `(k, X, Y)`, `X, Y < 2 * 2 ^ k`, centre `(2 X + 1) / 2 ^ k - 2`, half side `1 / 2 ^ k`; `regW_cut` (`cutK` as before); **`nkW_point1`**: the register of a point;
* `evT`: the evaluation `Miss.evN` with a filter on such a square; `KilW`, **`kilW6`**: what the filters prove, for every point of the cubic; **`evT_ok`**; `killT`: all four pairs dead; **`killT_ok`**: no datum;
* `allT`: a tree over a square, all leaves dead; **`allT_ok`**; `hulQ`, `InHul`, `hul_cut`: the square round `u = ± 1` with the half side `1 / 2 ^ m`.
-/

namespace K40W

open K40F K40COV PT PT.L35 K40W.Flt Finset

/-! ## 1. squares -/

/-- `u` lies in the square, grid of `[-2, 2] ^ 2` -/
def regW (n : Nk) (u : ℂ) : Prop :=
  n.X < 2 * 2 ^ n.k ∧ n.Y < 2 * 2 ^ n.k ∧ |u.re * 2 ^ n.k - (2 * (n.X : ℝ) + 1 - 2 * 2 ^ n.k)| ≤ 1 ∧ |u.im * 2 ^ n.k - (2 * (n.Y : ℝ) + 1 - 2 * 2 ^ n.k)| ≤ 1

/-- **the four quarters hold the square** -/
theorem regW_cut (n : Nk) (u : ℂ) (h : regW n u) : ∃ i, regW (cutK n i) u := by
  obtain ⟨hX, hY, h1, h2⟩ := h
  have one (R : ℝ) (Z : ℕ) (hR : |R * 2 ^ n.k - (2 * (Z : ℝ) + 1 - 2 * 2 ^ n.k)| ≤ 1) :
      |R * 2 ^ (n.k + 1) - (2 * ((2 * Z : ℕ) : ℝ) + 1 - 2 * 2 ^ (n.k + 1))| ≤ 1 ∨ |R * 2 ^ (n.k + 1) - (2 * ((2 * Z + 1 : ℕ) : ℝ) + 1 - 2 * 2 ^ (n.k + 1))| ≤ 1 := by
    rw [abs_le] at hR
    rw [pow_succ]
    push_cast
    rcases le_total (R * 2 ^ n.k) (2 * (Z : ℝ) + 1 - 2 * 2 ^ n.k) with c | c
    · left; rw [abs_le]; constructor <;> linarith [hR.1, hR.2]
    · right; rw [abs_le]; constructor <;> linarith [hR.1, hR.2]
  have p : 2 ^ (n.k + 1) = 2 * 2 ^ n.k := by rw [pow_succ]; ring
  rcases one _ _ h1 with a | a <;> rcases one _ _ h2 with b | b
  · exact ⟨0, by show 2 * n.X < 2 * 2 ^ (n.k + 1); omega, by show 2 * n.Y < 2 * 2 ^ (n.k + 1); omega, a, b⟩
  · exact ⟨2, by show 2 * n.X < 2 * 2 ^ (n.k + 1); omega, by show 2 * n.Y + 1 < 2 * 2 ^ (n.k + 1); omega, a, b⟩
  · exact ⟨1, by show 2 * n.X + 1 < 2 * 2 ^ (n.k + 1); omega, by show 2 * n.Y < 2 * 2 ^ (n.k + 1); omega, a, b⟩
  · exact ⟨3, by show 2 * n.X + 1 < 2 * 2 ^ (n.k + 1); omega, by show 2 * n.Y + 1 < 2 * 2 ^ (n.k + 1); omega, a, b⟩

/-- distance of the centre coordinate from 0, units `2 ^ -30` -/
def kdW (k X : ℕ) : ℕ := (kc k X - 2 ^ 31) + (2 ^ 31 - kc k X)
/-- real digits -/
def kAw (n : Nk) : ℕ := kc n.k n.X + (NN0 - 2 ^ 31) + kr n.k * 2 ^ 3440
/-- imaginary digits -/
def kBw (n : Nk) : ℕ := kc n.k n.Y + (NN0 - 2 ^ 31)
/-- bounds -/
def kMw (n : Nk) : ℕ := (16 * max (kdW n.k n.X) (kdW n.k n.Y) + 7 * min (kdW n.k n.X) (kdW n.k n.Y)) / 16 + 1 + kr n.k * 2 ^ 80

theorem kcW_lt {k X : ℕ} (hk : k ≤ 30) (hX : X < 2 * 2 ^ k) : kc k X < 2 ^ 32 := by
  unfold kc
  calc (2 * X + 1) * 2 ^ (30 - k) < 4 * 2 ^ k * 2 ^ (30 - k) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = 4 * 2 ^ (k + (30 - k)) := by rw [pow_add]; ring
    _ = 2 ^ 32 := by rw [Nat.add_sub_cancel' hk]; norm_num

theorem kdW_lt {k X : ℕ} (h : kc k X < 2 ^ 32) : kdW k X < 2147483648 := by
  have h0 : 0 < kc k X := by unfold kc; positivity
  have h' : kc k X < 4294967296 := h.trans_le (by norm_num)
  have e : (2 : ℕ) ^ 31 = 2147483648 := by norm_num
  unfold kdW
  rw [e]; omega

/-- **a point of a square**: the register of `u` -/
theorem nkW_point {t1 t2 t3 : ℝ} (h1 : |t1| ≤ 1) (h2 : |t2| ≤ 1) (h3 : |t3| ≤ 1) {n : Nk} {u : ℂ} (hu : regW n u) (hk : n.k ≤ 30) :
    ∃ ζ : ℂ, ‖ζ‖ ≤ 1 ∧ Rg L35.y (L35.mu t1 t2 t3 ζ) 2 30 (kAw n) (kBw n) (kMw n) u := by
  obtain ⟨hX, hY, a1, a2⟩ := hu
  have c1 := kcW_lt hk hX
  have c2 := kcW_lt hk hY
  have hr : kr n.k < 2 ^ 64 := by
    unfold kr rOf
    obtain ⟨q, hq⟩ : ∃ q, q = 2 ^ (30 - n.k) := ⟨_, rfl⟩
    have h0 : q ≤ 1073741824 := by
      have h00 : 2 ^ (30 - n.k) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le 30 n.k)
      rw [hq]; exact h00.trans (by norm_num)
    rw [← hq]
    have : q * 92682 / 65536 + 1 < 2147483648 := by omega
    exact this.trans (by norm_num)
  have r0 : (0 : ℝ) < kr n.k := by unfold kr rOf; positivity
  -- the centre
  obtain ⟨cx, hcx⟩ : ∃ cx : ℤ, cx = (kc n.k n.X : ℤ) - 2 ^ 31 := ⟨_, rfl⟩
  obtain ⟨cy, hcy⟩ : ∃ cy : ℤ, cy = (kc n.k n.Y : ℤ) - 2 ^ 31 := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, κ = ((cx : ℂ) + (cy : ℂ) * Complex.I) / 2 ^ 30 := ⟨_, rfl⟩
  have e30 : (2 : ℂ) ^ 30 = ((2 ^ 30 : ℝ) : ℂ) := by push_cast; rfl
  have kre : κ.re = (cx : ℝ) / 2 ^ 30 := by
    rw [hκ, e30, Complex.div_ofReal_re, Complex.add_re, Complex.mul_I_re, Complex.intCast_re, Complex.intCast_im]; ring
  have kim : κ.im = (cy : ℝ) / 2 ^ 30 := by
    rw [hκ, e30, Complex.div_ofReal_im, Complex.add_im, Complex.mul_I_im, Complex.intCast_im, Complex.intCast_re]; ring
  have p30 : (2 : ℝ) ^ 30 = 2 ^ n.k * 2 ^ (30 - n.k) := by rw [← pow_add, Nat.add_sub_cancel' hk]
  have one (R : ℝ) (Z : ℕ) (hR : |R * 2 ^ n.k - (2 * (Z : ℝ) + 1 - 2 * 2 ^ n.k)| ≤ 1) : |R - (((kc n.k Z : ℤ) - 2 ^ 31 : ℤ) : ℝ) / 2 ^ 30| * 2 ^ 30 ≤ 2 ^ (30 - n.k) := by
    have e : (R - (((kc n.k Z : ℤ) - 2 ^ 31 : ℤ) : ℝ) / 2 ^ 30) * 2 ^ 30 = (R * 2 ^ n.k - (2 * (Z : ℝ) + 1 - 2 * 2 ^ n.k)) * 2 ^ (30 - n.k) := by
      unfold kc
      push_cast
      rw [sub_mul, div_mul_cancel₀ _ (by positivity : (2 : ℝ) ^ 30 ≠ 0)]
      have e31 : (2147483648 : ℝ) = 2 * 2 ^ 30 := by norm_num
      linear_combination (R + 2) * p30 + e31
    have p : (0 : ℝ) < 2 ^ 30 := by positivity
    have p' : (0 : ℝ) < 2 ^ (30 - n.k) := by positivity
    calc |R - (((kc n.k Z : ℤ) - 2 ^ 31 : ℤ) : ℝ) / 2 ^ 30| * 2 ^ 30 = |(R - (((kc n.k Z : ℤ) - 2 ^ 31 : ℤ) : ℝ) / 2 ^ 30) * 2 ^ 30| := by rw [abs_mul, abs_of_pos p]
      _ = |R * 2 ^ n.k - (2 * (Z : ℝ) + 1 - 2 * 2 ^ n.k)| * 2 ^ (30 - n.k) := by rw [e, abs_mul, abs_of_pos p']
      _ ≤ 1 * 2 ^ (30 - n.k) := mul_le_mul_of_nonneg_right hR p'.le
      _ = 2 ^ (30 - n.k) := one_mul _
  have b1 : |(u - κ).re| * 2 ^ 30 ≤ 2 ^ (30 - n.k) := by rw [Complex.sub_re, kre, hcx]; exact one _ _ a1
  have b2 : |(u - κ).im| * 2 ^ 30 ≤ 2 ^ (30 - n.k) := by rw [Complex.sub_im, kim, hcy]; exact one _ _ a2
  -- the point `ζ`
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, ζ = (u - κ) * 2 ^ 30 / kr n.k := ⟨_, rfl⟩
  have r0' : ((kr n.k : ℕ) : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
  have hz : ‖ζ‖ ≤ 1 := by
    have e : ‖ζ‖ ^ 2 * (kr n.k : ℝ) ^ 2 = (|(u - κ).re| * 2 ^ 30) ^ 2 + (|(u - κ).im| * 2 ^ 30) ^ 2 := by
      rw [hζ, norm_div, norm_mul, norm_pow, Complex.norm_natCast, div_pow, div_mul_cancel₀ _ (by positivity), mul_pow, Complex.sq_norm, Complex.normSq_apply]
      have : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [this, mul_pow, mul_pow, sq_abs, sq_abs]; ring
    have d1 := pow_le_pow_left₀ (by positivity) b1 2
    have d2 := pow_le_pow_left₀ (by positivity) b2 2
    have d3 : 2 * ((2 : ℝ) ^ (30 - n.k)) ^ 2 ≤ (kr n.k : ℝ) ^ 2 := by have := rOf_sq (2 ^ (30 - n.k)); push_cast at this; exact this
    have d4 : ‖ζ‖ ^ 2 * (kr n.k : ℝ) ^ 2 ≤ 1 * (kr n.k : ℝ) ^ 2 := by rw [e]; linarith
    have d5 : ‖ζ‖ ^ 2 ≤ 1 := le_of_mul_le_mul_right d4 (by positivity)
    exact (sq_le_one_iff₀ (norm_nonneg ζ)).mp d5
  refine ⟨ζ, hz, ?_⟩
  have hN : 2 ^ 32 ≤ NN0 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have cong (Z : ℕ) : ((kc n.k Z + (NN0 - 2 ^ 31) : ℕ) : ℤ) ≡ (kc n.k Z : ℤ) - 2 ^ 31 [ZMOD (L35.y.N : ℤ)] := by
    rw [yN, Nat.cast_add, Nat.cast_sub (by omega)]
    have : (kc n.k Z : ℤ) + ((NN0 : ℤ) - ((2 ^ 31 : ℕ) : ℤ)) = ((kc n.k Z : ℤ) - 2 ^ 31) + NN0 := by push_cast; ring
    rw [this]; simp [Int.ModEq]
  have d1 : cx.natAbs = kdW n.k n.X := by rw [hcx]; unfold kdW; omega
  have d2 : cy.natAbs = kdW n.k n.Y := by rw [hcy]; unfold kdW; omega
  have K := Rg.cst (L35.mo h1 h2 h3 hz) (q := 30) cx cy (a := kc n.k n.X + (NN0 - 2 ^ 31)) (b := kc n.k n.Y + (NN0 - 2 ^ 31))
    (n := (16 * max (kdW n.k n.X) (kdW n.k n.Y) + 7 * min (kdW n.k n.X) (kdW n.k n.Y)) / 16 + 1) (by rw [yN]; omega) (by rw [yN]; omega) (by rw [hcx]; exact cong _) (by rw [hcy]; exact cong _)
    (maxmin d1 d2) (mm_lt (kdW_lt c1) (kdW_lt c2))
  rw [← hκ] at K
  have Z := rg_mono (t1 := t1) (t2 := t2) (t3 := t3) (ζ := ζ) (s := 43) (r := kr n.k) (by norm_num) (by decide +kernel) (by decide +kernel) hr
  have c43 : L35.y.cl 43 = 1 := by decide +kernel
  have m43 : L35.mu t1 t2 t3 ζ 43 = ζ := by
    have e : tE ET 0 43 = 0 ∧ tE ET 1 43 = 0 ∧ tE ET 2 43 = 0 ∧ tE ET 3 43 = 1 := by decide +kernel
    unfold L35.mu mon; rw [e.1, e.2.1, e.2.2.1, e.2.2.2]; simp
  rw [c43, m43] at Z
  have S := K.add Z
  have e : κ + (kr n.k : ℂ) * ζ / 2 ^ 30 = u := by rw [hζ]; field_simp; ring
  rw [e] at S
  exact S

/-- **a point of a square**, count 1 -/
theorem nkW_point1 {t1 t2 t3 : ℝ} (h1 : |t1| ≤ 1) (h2 : |t2| ≤ 1) (h3 : |t3| ≤ 1) {n : Nk} {u : ℂ} (hu : regW n u) (hk : n.k ≤ 30) (w : Nat.land (kMw n) WM = 0) :
    ∃ ζ : ℂ, ‖ζ‖ ≤ 1 ∧ Rg L35.y (L35.mu t1 t2 t3 ζ) 1 30 (kAw n) (kBw n) (kMw n) u := by
  obtain ⟨ζ, hζ, r⟩ := nkW_point h1 h2 h3 hu hk
  have c1 := kcW_lt hk hu.1
  have c2 := kcW_lt hk hu.2.1
  have hr : kr n.k * 2 ^ 3440 < 2 ^ 3504 := by
    have h0 : kr n.k < 2 ^ 64 := by
      unfold kr rOf
      obtain ⟨q, hq⟩ : ∃ q, q = 2 ^ (30 - n.k) := ⟨_, rfl⟩
      have h0 : q ≤ 1073741824 := by
        have h00 : 2 ^ (30 - n.k) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le 30 n.k)
        rw [hq]; exact h00.trans (by norm_num)
      rw [← hq]
      have : q * 92682 / 65536 + 1 < 2147483648 := by omega
      exact this.trans (by norm_num)
    calc kr n.k * 2 ^ 3440 < 2 ^ 64 * 2 ^ 3440 := Nat.mul_lt_mul_of_pos_right h0 (Nat.two_pow_pos _)
      _ = 2 ^ 3504 := by rw [← pow_add]
  have hN : 2 ^ 3504 + 2 ^ 32 < NN0 := by decide +kernel
  have e32 : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
  refine ⟨ζ, hζ, cnt1 r (by norm_num) w ?_ ?_⟩
  · unfold kAw
    generalize kr n.k * 2 ^ 3440 = a at hr ⊢
    generalize kc n.k n.X = b at c1 ⊢
    generalize (2 : ℕ) ^ 3504 = e at hr hN
    omega
  · unfold kBw
    generalize kc n.k n.Y = b at c2 ⊢
    generalize (2 : ℕ) ^ 3504 = e at hN
    omega

/-! ## 2. the evaluation -/

/-- **the evaluation without the region test, with a filter**, on a square of `[-2, 2] ^ 2` -/
def evT (c : Fin 6) (R : MR2) (fl : ℕ → NR → Option ℕ) (M : T1b.MB1) (N : T2c.MB2) (n : Nk) : Option (ℕ × ℕ) :=
  onlyIf (Nat.ble n.k (nat_lit 30)) (fnat (kMw n) fun um => onlyIf (Nat.beq (Nat.land um WM) (nat_lit 0)) (fnat (kAw n) fun ua => fnat (kBw n) fun ub =>
    addG true c R fl (T2c.T2I.t ⟨⟨M, ua, ub, um, (nat_lit 0)⟩, N⟩) (Miss.evN ⟨⟨M, ua, ub, um, (nat_lit 0)⟩, N⟩)))

section Cx

variable {c : Fin 6} {x y s g : ℝ} {b2 b3 : Bool} {A2 A3 w2 w3 z2 z3 L α1 α2 α3 : ℂ}

/-- **what a filter has to prove**, for every point `(u, v)` of the cubic -/
def KilW (c : Fin 6) (x y s : ℝ) (b2 b3 : Bool) (A2 A3 w2 w3 α1 α2 α3 : ℂ) (T : ℂ → ℂ → ℂ → ℂ → ℂ → Prop) : Prop :=
  ∀ {u v ρp ρq ρj : ℂ} {σ : Sig} {l : Lam} {i : Fin 4}, wP c w2 w3 + wQ c w2 w3 * u ^ 3 + wJ c w2 w3 * v ^ 3 = 0 → v ≠ 0 → DatO c x y s b2 b3 A2 A3 w2 w3 α1 α2 α3 u v σ →
    RootOf l.l1 (v ^ 2 - u ^ 2) ρp → RootOf l.l2 (1 - v ^ 2) ρq → RootOf l.l3 (u ^ 2 - 1) ρj →
    T u v (oI c * oP c α1 α2 α3 * ρp) (sgn (e2of i) * (oI c * oQ c α1 α2 α3 * ρq)) (sgn (e3of i) * (oI c * oJ c α1 α2 α3 * ρj)) → pairOf l σ ≠ i

/-- **a pair with the statement `T6` is dead** -/
theorem kilW6 (hx : 0 < x) (hy : 0 < y) (hz2 : (x : ℂ) * z2 = w2) (hz3 : (y : ℂ) * z3 = w3) (hg : GLow b2 b3 s g) (k2 : A2 * w2 ^ 2 = (x : ℂ) ^ 2) (k3 : A3 * w3 ^ 2 = (y : ℂ) ^ 2)
    (a1 : α1 ^ 2 * (A2 - A3) ^ 3 = 1) (a2 : α2 ^ 2 * (A3 - 1) ^ 3 = 1) (a3 : α3 ^ 2 * (1 - A2) ^ 3 = 1) : KilW c x y s b2 b3 A2 A3 w2 w3 α1 α2 α3 (T6 c x y g A2 A3 w2 w3 z2 z3) := by
  intro u v ρp ρq ρj σ l i hc hv h r1 r2 r3 H
  rcases H with (H | ⟨δ2, δ3, la1, la2, la3, F, H⟩) | H
  · exact dead_NoA h hx hy hz2 hz3 hg r1 r2 r3 H
  · exact dead_NoF h hx hy k2 k3 hc hv a1 a2 a3 F r1 r2 r3 H
  · exact dead_rel h hx hy hz2 hz3 r1 r2 r3 H

/-- **the result of an evaluation at a point of the cubic** on the branch of the rough value: the pair of a datum is not in the dead set -/
theorem evT_ok {R : MR2} {fl : ℕ → NR → Option ℕ} {T : ℂ → ℂ → ℂ → ℂ → ℂ → Prop} {M : T1b.MB1} {N : T2c.MB2} {q : ℂ} {κ' : T2c.Scl} (hx : 0 < x) (hy : 0 < y) (hz2 : (x : ℂ) * z2 = w2) (hz3 : (y : ℂ) * z3 = w3) (hg : GLow b2 b3 s g)
    {t1 t2 t3 : ℝ} (h1 : |t1| ≤ 1) (h2 : |t2| ≤ 1) (h3 : |t3| ≤ 1) (hM : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → CubOk c M q (L35.mu t1 t2 t3 ζ) A2 A3 w2 w3 α1 α2 α3)
    (hN : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → T2c.InB2 N (L35.mu t1 t2 t3 ζ) (ccOf c x y w2 w3 z2 z3 A2 A3) (oI c * oP c α1 α2 α3) (oI c * oQ c α1 α2 α3) (oI c * oJ c α1 α2 α3) κ' (x + y + x * y) (1 + x + y) g)
    (hR : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → R.Vl (fun _ : Unit => L35.mu t1 t2 t3 ζ) (x : ℂ) (y : ℂ) w2 w3 z2 z3 A2 A3 α1 α2 α3) (hK : KilW c x y s b2 b3 A2 A3 w2 w3 α1 α2 α3 T) (hF : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → FlOk (L35.mu t1 t2 t3 ζ) fl T)
    {n : Nk} {l k : ℕ} (he : evT c R fl M N n = some (l, k)) {u v : ℂ} (hu : regW n u) (hc : wP c w2 w3 + wQ c w2 w3 * u ^ 3 + wJ c w2 w3 * v ^ 3 = 0) (hv0 : v ≠ 0)
    (hb : ‖v - lcV M.lc1 M.lc2‖ ≤ ‖lcV M.lc1 M.lc2‖ / 2) {σ : Sig} (hσ : DatO c x y s b2 b3 A2 A3 w2 w3 α1 α2 α3 u v σ) : k.testBit (pairOf (lamW l) σ).val = false := by
  unfold evT at he
  obtain ⟨c1, he⟩ := onlyIf_ok he
  rw [fnat_eq] at he
  obtain ⟨c2, he⟩ := onlyIf_ok he
  rw [fnat_eq, fnat_eq] at he
  obtain ⟨k0, he3, hk⟩ := addG_ok he
  obtain ⟨ζ, hζ, ru⟩ := nkW_point1 h1 h2 h3 hu (Nat.le_of_ble_eq_true c1) (Nat.eq_of_beq_eq_true c2)
  obtain ⟨iB, nJ, nP, -⟩ := hM ζ hζ
  have hu0 : u ≠ 0 := hσ.2.2.2.1
  have eG : -wP c w2 w3 * (wJ c w2 w3)⁻¹ + -wQ c w2 w3 * (wJ c w2 w3)⁻¹ * u ^ 3 = v ^ 3 := by
    have : (wJ c w2 w3) * (wJ c w2 w3)⁻¹ = 1 := mul_inv_cancel₀ nJ
    linear_combination v ^ 3 * this - (wJ c w2 w3)⁻¹ * hc
  have hμ := L35.mo h1 h2 h3 hζ
  have hlv : T1b.ck0 (T2c.T2I.t ⟨⟨M, kAw n, kBw n, kMw n, 0⟩, N⟩) = true → T1b.lamv (T2c.T2I.t ⟨⟨M, kAw n, kBw n, kMw n, 0⟩, N⟩) * v =
      cb (T1b.lamv (T2c.T2I.t ⟨⟨M, kAw n, kBw n, kMw n, 0⟩, N⟩) ^ 3 * (-wP c w2 w3 * (wJ c w2 w3)⁻¹ + -wQ c w2 w3 * (wJ c w2 w3)⁻¹ * u ^ 3) - 1) := fun hc0 => Miss.hlv_of hc0 hμ iB ru eG hb
  have cube {a d : ℂ} (h : a ^ 2 * d = 1) : (a ^ 3) ^ 2 * d ^ 3 = 1 := by
    calc (a ^ 3) ^ 2 * d ^ 3 = (a ^ 2 * d) ^ 3 := by ring
      _ = 1 := by rw [h, one_pow]
  have G := hσ.1
  -- the evaluation without the filter
  have B0 : (near (lamW l).l1 (v ^ 2 - u ^ 2) ∧ near (lamW l).l2 (1 - v ^ 2) ∧ near (lamW l).l3 (u ^ 2 - 1)) ∧ k0.testBit (pairOf (lamW l) σ).val = false := by
    rcases Miss.evN_sound he3 h1 h2 h3 hζ iB ru (hN ζ hζ) eG hlv hu0 with
      (⟨n1, n2, n3, hd⟩ | ⟨lq, lj, n2, n3, hd⟩ | ⟨lp, lj, n1, n3, hd⟩ | ⟨lp, lq, n1, n2, hd⟩) | (⟨lq, lj, n2, n3, hd⟩ | ⟨lp, lj, n1, n3, hd⟩ | ⟨lp, lq, n1, n2, hd⟩)
    · refine ⟨⟨n1, n2, n3⟩, ?_⟩
      cases hb : k0.testBit (pairOf (lamW l) σ).val with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨i, hi⟩ : ∃ i, i = pairOf (lamW l) σ := ⟨_, rfl⟩
        rw [← hi] at hb
        have r1 := root_rho n1
        have r2 := root_rho n2
        have r3 := root_rho n3
        have D := hd i.val i.isLt hb
        unfold T2c.DeadP at D
        rw [e2_sgn, e3_sgn] at D
        rcases D with D | D | D | D
        · refine dead_of_relO (l := lamW l) (ρp := T1b.rho (PT.lamS l 0) (v ^ 2 - u ^ 2)) (ρq := T1b.rho (PT.lamS l 1) (1 - v ^ 2)) (ρj := T1b.rho (PT.lamS l 2) (u ^ 2 - 1)) hσ.1 r1 r2 r3 (i := i) (fun h0 => D ?_) hi.symm
          unfold T1b.rel
          rw [eG]
          linear_combination q * h0
        · exact dead_NoP (l := lamW l) hσ hx hy hz2 hz3 hg r2 r3 D hi.symm
        · exact dead_NoQ (l := lamW l) hσ hx hy hz2 hz3 hg r1 r3 D hi.symm
        · exact dead_NoJ (l := lamW l) hσ hx hy hz2 hz3 hg r1 r2 D hi.symm
    · exact (none_NoP (l := ⟨0, lq, lj⟩) hσ hx hy hz2 hz3 hg (root_rho n2) (root_rho n3) fun e => hd _ (sgn_one e)).elim
    · exact (none_NoQ (l := ⟨lp, 0, lj⟩) hσ hx hy hz2 hz3 hg (root_rho n1) (root_rho n3) fun e => hd _ (sgn_one e)).elim
    · exact (none_NoJ (l := ⟨lp, lq, 0⟩) hσ hx hy hz2 hz3 hg (root_rho n1) (root_rho n2) fun e => hd _ (sgn_one e)).elim
    · refine (hd (σ.σ1 ^ 3) (sgn (sb lq σ.σ2)) (sgn (sb lj σ.σ3)) (cube G.dp) (sgn_norm _) (sgn_norm _) ?_).elim
      have k := G.row
      rw [root_rho n2 _ G.dq, root_rho n3 _ G.dj] at k
      rw [eG]
      linear_combination q * k
    · refine (hd (σ.σ2 ^ 3) (sgn (sb lp σ.σ1)) (sgn (sb lj σ.σ3)) (cube G.dq) (sgn_norm _) (sgn_norm _) ?_).elim
      have k := G.row
      rw [root_rho n1 _ G.dp, root_rho n3 _ G.dj] at k
      rw [eG]
      linear_combination q * k
    · refine (hd (σ.σ3 ^ 3) (sgn (sb lp σ.σ1)) (sgn (sb lq σ.σ2)) (cube G.dj) (sgn_norm _) (sgn_norm _) ?_).elim
      have k := G.row
      rw [root_rho n1 _ G.dp, root_rho n2 _ G.dq] at k
      rw [eG]
      linear_combination q * k
  obtain ⟨nr, hd⟩ := B0
  rcases hk with rfl | ⟨m, hl, hm, rfl⟩
  · exact hd
  -- the filter
  have e : (k0 ||| m).testBit (pairOf (lamW l) σ).val = false := by
    rw [Nat.testBit_or, hd, Bool.false_or]
    cases hb : m.testBit (pairOf (lamW l) σ).val with
    | false => rfl
    | true =>
      exfalso
      unfold filG nodF at hm
      obtain ⟨c0, hm⟩ := onlyIf_ok hm
      have hm' := hm
      have hN' : nodF (T2c.T2I.t ⟨⟨M, kAw n, kBw n, kMw n, 0⟩, N⟩) (slp c R) (slq c R) (slj c R) (fun N => fl k0 N) = some m := by
        unfold nodF; rw [c0, oi_t]; exact hm'
      obtain ⟨NN, hx4, HNR⟩ := nodF_ok hN'
      have HP := Miss.pre_w c0 hμ iB ru eG (hlv c0)
      have VL := hR ζ hζ
      have hU : ∀ _ : Unit, Mo L35.y ((fun _ : Unit => L35.mu t1 t2 t3 ζ) ()) := fun _ => hμ
      have OK := HNR _ hU _ _ _ _ _ (fun _ => HP) (slp_ok hU VL c) (slq_ok hU VL c) (slj_ok hU VL c)
      have NA := hF ζ hζ hx4 OK hu0 hv0 (pairOf (lamW l) σ).val (pairOf (lamW l) σ).isLt hb
      rw [e2_sgn, e3_sgn] at NA
      obtain ⟨s0, s1, s2⟩ := T1b.lamS_st (T2c.T2I.t ⟨⟨M, kAw n, kBw n, kMw n, 0⟩, N⟩)
      rw [← hl] at s0 s1 s2
      rw [← s0, ← s1, ← s2] at NA
      exact hK (l := lamW l) hc hv0 hσ (root_rho nr.1) (root_rho nr.2.1) (root_rho nr.2.2) NA rfl
  exact e

end Cx

/-- all four pairs are dead -/
def killT (c : Fin 6) (R : MR2) (fl : ℕ → NR → Option ℕ) (M : T1b.MB1) (N : T2c.MB2) (n : Nk) : Bool := match evT c R fl M N n with
  | some p => Nat.beq p.2 (nat_lit 15)
  | none => false

theorem killT_out {c : Fin 6} {R : MR2} {fl : ℕ → NR → Option ℕ} {M : T1b.MB1} {N : T2c.MB2} {n : Nk} (h : killT c R fl M N n = true) : ∃ l, evT c R fl M N n = some (l, 15) := by
  unfold killT at h
  split at h
  · rename_i p hp
    have e : p.2 = 15 := Nat.eq_of_beq_eq_true h
    exact ⟨p.1, by rw [hp, ← e]⟩
  · exact absurd h (by simp)

theorem bit15 (i : Fin 4) : Nat.testBit 15 i.val = true := by fin_cases i <;> decide

/-! ## 3. trees and hulls -/

/-- **every leaf of a tree over a square ends its part** -/
def allT (ek : ℕ → Nk → Bool) : Tr → Nk → Bool
  | .s a b c d, n => fcK (cutK n 0) fun n0 => bsel (allT ek a n0) (fcK (cutK n 1) fun n1 => bsel (allT ek b n1) (fcK (cutK n 2) fun n2 => bsel (allT ek c n2) (fcK (cutK n 3) fun n3 => allT ek d n3) false) false) false
  | .k, _ => false
  | .l z, n => ek z n

theorem allT_ok {ek : ℕ → Nk → Bool} {P : ℂ → Prop} (H : ∀ z n, ek z n = true → ∀ u, regW n u → P u) : ∀ (t : Tr) (n : Nk), allT ek t n = true → ∀ u, regW n u → P u := by
  have bt {a b : Bool} (h : bsel a b false = true) : a = true ∧ b = true := by cases a with
    | true => exact ⟨rfl, h⟩
    | false => exact absurd h (by simp [bsel])
  intro t
  induction t with
  | k => intro n h; exact absurd h (by simp [allT])
  | l z => intro n h; exact H z n h
  | s a b c d ha hb hc hd =>
    intro n h u hu
    have h0 : bsel (allT ek a (cutK n 0)) (bsel (allT ek b (cutK n 1)) (bsel (allT ek c (cutK n 2)) (allT ek d (cutK n 3)) false) false) false = true := h
    obtain ⟨k0, h0⟩ := bt h0
    obtain ⟨k1, h0⟩ := bt h0
    obtain ⟨k2, k3⟩ := bt h0
    obtain ⟨i, hi⟩ := regW_cut n u hu
    fin_cases i
    · exact ha _ k0 u hi
    · exact hb _ k1 u hi
    · exact hc _ k2 u hi
    · exact hd _ k3 u hi

/-- the square round `1` (`g = false`) or `-1` (`g = true`) with the half side `1 / 2 ^ m` -/
def InHul (g : Bool) (m : ℕ) (u : ℂ) : Prop := |u.re - (bif g then (-1 : ℝ) else 1)| * 2 ^ m ≤ 1 ∧ |u.im| * 2 ^ m ≤ 1

/-- its four quarters as squares of the grid -/
def hulQ (g : Bool) (m : ℕ) : Fin 4 → Nk
  | 0 => ⟨m + 1, (bif g then 2 ^ m else 3 * 2 ^ m) - 1, 2 * 2 ^ m - 1⟩
  | 1 => ⟨m + 1, (bif g then 2 ^ m else 3 * 2 ^ m), 2 * 2 ^ m - 1⟩
  | 2 => ⟨m + 1, (bif g then 2 ^ m else 3 * 2 ^ m) - 1, 2 * 2 ^ m⟩
  | 3 => ⟨m + 1, (bif g then 2 ^ m else 3 * 2 ^ m), 2 * 2 ^ m⟩

theorem hul_cut {g : Bool} {m : ℕ} {u : ℂ} (h : InHul g m u) : ∃ i, regW (hulQ g m i) u := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = 2 ^ m := ⟨_, rfl⟩
  have E0 : 0 < E := by rw [hE]; positivity
  have hEr : (2 : ℝ) ^ m = E := by rw [hE]; push_cast; rfl
  have hEr1 : (2 : ℝ) ^ (m + 1) = 2 * E := by rw [pow_succ, hEr]; ring
  have hE1 : 2 ^ (m + 1) = 2 * E := by rw [pow_succ, hE]; ring
  have p : (0 : ℝ) < E := by exact_mod_cast E0
  -- one coordinate: centre `a`, `a + 2 = Z / E`
  have one (R a : ℝ) (Z : ℕ) (hZ : 1 ≤ Z) (hz : (Z : ℝ) = (a + 2) * E) (hR : |R - a| * (E : ℝ) ≤ 1) :
      |R * (2 * E) - (2 * ((Z - 1 : ℕ) : ℝ) + 1 - 2 * (2 * E))| ≤ 1 ∨ |R * (2 * E) - (2 * (Z : ℝ) + 1 - 2 * (2 * E))| ≤ 1 := by
    have k : |(R - a) * E| ≤ 1 := by rw [abs_mul, abs_of_pos p]; exact hR
    rw [abs_le] at k
    have c1 : ((Z - 1 : ℕ) : ℝ) = Z - 1 := by push_cast [Nat.cast_sub hZ]; ring
    rcases le_total ((R - a) * E) 0 with c | c
    · left; rw [c1, hz, abs_le]; constructor <;> nlinarith [k.1, k.2]
    · right; rw [hz, abs_le]; constructor <;> nlinarith [k.1, k.2]
  have h1' : |u.re - (bif g then (-1 : ℝ) else 1)| * (E : ℝ) ≤ 1 := by rw [← hEr]; exact h1
  have h2' : |u.im - 0| * (E : ℝ) ≤ 1 := by rw [← hEr, sub_zero]; exact h2
  have z1 : 1 ≤ (bif g then E else 3 * E) := by
    cases g
    · show 1 ≤ 3 * E; omega
    · exact E0
  have z2 : (((bif g then E else 3 * E) : ℕ) : ℝ) = ((bif g then (-1 : ℝ) else 1) + 2) * E := by
    cases g
    · show ((3 * E : ℕ) : ℝ) = (1 + 2) * E; push_cast; ring
    · show ((E : ℕ) : ℝ) = (-1 + 2) * E; ring
  have X := one u.re (bif g then (-1 : ℝ) else 1) (bif g then E else 3 * E) z1 z2 h1'
  have Y := one u.im 0 (2 * E) (by omega) (by push_cast; ring) h2'
  have bX : (bif g then E else 3 * E) < 2 * (2 * E) := by
    cases g
    · show 3 * E < 2 * (2 * E); omega
    · show E < 2 * (2 * E); omega
  have q (i : Fin 4) (hi : (hulQ g m i).k = m + 1) (a : (hulQ g m i).X < 2 * (2 * E)) (b : (hulQ g m i).Y < 2 * (2 * E)) (c : |u.re * (2 * E) - (2 * ((hulQ g m i).X : ℝ) + 1 - 2 * (2 * E))| ≤ 1)
      (d : |u.im * (2 * E) - (2 * ((hulQ g m i).Y : ℝ) + 1 - 2 * (2 * E))| ≤ 1) : regW (hulQ g m i) u := by
    unfold regW; rw [hi, hE1, hEr1]; exact ⟨a, b, c, d⟩
  rcases X with X | X <;> rcases Y with Y | Y
  · refine ⟨0, q 0 rfl ?_ ?_ ?_ ?_⟩
    · show (bif g then 2 ^ m else 3 * 2 ^ m) - 1 < _; rw [← hE]; omega
    · show 2 * 2 ^ m - 1 < _; rw [← hE]; omega
    · show |u.re * (2 * E) - (2 * (((bif g then 2 ^ m else 3 * 2 ^ m) - 1 : ℕ) : ℝ) + 1 - 2 * (2 * E))| ≤ 1; rw [← hE]; exact X
    · show |u.im * (2 * E) - (2 * ((2 * 2 ^ m - 1 : ℕ) : ℝ) + 1 - 2 * (2 * E))| ≤ 1; rw [← hE]; exact Y
  · refine ⟨2, q 2 rfl ?_ ?_ ?_ ?_⟩
    · show (bif g then 2 ^ m else 3 * 2 ^ m) - 1 < _; rw [← hE]; omega
    · show 2 * 2 ^ m < _; rw [← hE]; omega
    · show |u.re * (2 * E) - (2 * (((bif g then 2 ^ m else 3 * 2 ^ m) - 1 : ℕ) : ℝ) + 1 - 2 * (2 * E))| ≤ 1; rw [← hE]; exact X
    · show |u.im * (2 * E) - (2 * ((2 * 2 ^ m : ℕ) : ℝ) + 1 - 2 * (2 * E))| ≤ 1; rw [← hE]; exact Y
  · refine ⟨1, q 1 rfl ?_ ?_ ?_ ?_⟩
    · show (bif g then 2 ^ m else 3 * 2 ^ m) < _; rw [← hE]; exact bX
    · show 2 * 2 ^ m - 1 < _; rw [← hE]; omega
    · show |u.re * (2 * E) - (2 * (((bif g then 2 ^ m else 3 * 2 ^ m) : ℕ) : ℝ) + 1 - 2 * (2 * E))| ≤ 1; rw [← hE]; exact X
    · show |u.im * (2 * E) - (2 * ((2 * 2 ^ m - 1 : ℕ) : ℝ) + 1 - 2 * (2 * E))| ≤ 1; rw [← hE]; exact Y
  · refine ⟨3, q 3 rfl ?_ ?_ ?_ ?_⟩
    · show (bif g then 2 ^ m else 3 * 2 ^ m) < _; rw [← hE]; exact bX
    · show 2 * 2 ^ m < _; rw [← hE]; omega
    · show |u.re * (2 * E) - (2 * (((bif g then 2 ^ m else 3 * 2 ^ m) : ℕ) : ℝ) + 1 - 2 * (2 * E))| ≤ 1; rw [← hE]; exact X
    · show |u.im * (2 * E) - (2 * ((2 * 2 ^ m : ℕ) : ℝ) + 1 - 2 * (2 * E))| ≤ 1; rw [← hE]; exact Y

/-- all four quarters of a hull -/
def allH (ek : ℕ → Nk → Bool) (g : Bool) (m : ℕ) (t : Tr × Tr × Tr × Tr) : Bool :=
  fcK (hulQ g m 0) fun n0 => bsel (allT ek t.1 n0) (fcK (hulQ g m 1) fun n1 => bsel (allT ek t.2.1 n1) (fcK (hulQ g m 2) fun n2 => bsel (allT ek t.2.2.1 n2) (fcK (hulQ g m 3) fun n3 => allT ek t.2.2.2 n3) false) false) false

theorem allH_ok {ek : ℕ → Nk → Bool} {P : ℂ → Prop} (H : ∀ z n, ek z n = true → ∀ u, regW n u → P u) {g : Bool} {m : ℕ} {t : Tr × Tr × Tr × Tr} (h : allH ek g m t = true) {u : ℂ} (hu : InHul g m u) : P u := by
  have bt {a b : Bool} (h : bsel a b false = true) : a = true ∧ b = true := by cases a with
    | true => exact ⟨rfl, h⟩
    | false => exact absurd h (by simp [bsel])
  have h0 : bsel (allT ek t.1 (hulQ g m 0)) (bsel (allT ek t.2.1 (hulQ g m 1)) (bsel (allT ek t.2.2.1 (hulQ g m 2)) (allT ek t.2.2.2 (hulQ g m 3)) false) false) false = true := h
  obtain ⟨k0, h0⟩ := bt h0
  obtain ⟨k1, h0⟩ := bt h0
  obtain ⟨k2, k3⟩ := bt h0
  obtain ⟨i, hi⟩ := hul_cut hu
  fin_cases i
  · exact allT_ok H _ _ k0 u hi
  · exact allT_ok H _ _ k1 u hi
  · exact allT_ok H _ _ k2 u hi
  · exact allT_ok H _ _ k3 u hi

end K40W

#print axioms K40W.evT_ok
#print axioms K40W.kilW6
#print axioms K40W.allH_ok

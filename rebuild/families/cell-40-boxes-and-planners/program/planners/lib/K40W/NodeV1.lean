import PT.L35
import K40W.DriveV2

set_option autoImplicit false
set_option exponentiation.threshold 100000

/-!
# `K40W.NodeV1` (k40Leaf1, 2026-12-23): the nodes of the driver in the registers of k40Tm4 (`PT.L35`, 35 terms)

* `Ex kr ki B κ`: the packed integers `kr, ki` are, modulo `2 ^ 10400`, an EXACT polynomial in `t1, t2, t3` (no `ζ`) in units `2 ^ -30`, value `κ` at the point `t`, sum of the moduli of the coefficients `<= B`;
* `Nd`: a node: centre `kr, ki`, half side `a` (units `2 ^ -30`), bound `B`; `regN t n u`: `u` lies in the square of half side `a` round the centre at the point `t`;
* `cutN`, `regN_cut`: the four quarters (quarter `i`: bit 0 = real part `+`, bit 1 = imaginary part `+`);
* `mvN`, `regN_mv`: the move: 5 bits `e`, then 19 times real and imaginary part, 12 bits each with offset 2048, for the monomials with the places `PL` (degree 1 to 3 in `t`);
* `nd0`, `regN_nd0`: the first node holds the unit disc;
* **`node_point`**: what the evaluation gets: for a point `u` of the node there is `ζ`, `‖ζ‖ <= 1`, such that `uA n, uB n, uM n` is a register of `u` itself (centre with bounds read from the digits, plus
  `r ζ`, `r = rOf a`, `r ^ 2 >= 2 a ^ 2`); checks: `B < 2 ^ 64`, `r < 2 ^ 64`.
-/

namespace K40W

open PT PT.L35 Finset

/-- the modulus `2 ^ (80 * 130)` -/
def NN0 : ℕ := 2 ^ 10400

theorem yN : L35.y.N = NN0 := by unfold Ly.N NN0; rfl

/-! ## 1. exact polynomials in `t` -/

/-- **an exact polynomial in `t`** with packed coefficients `kr, ki` (units `2 ^ -30`), value `κ` at `t`, sum of the moduli at most `B` -/
def Ex (t1 t2 t3 : ℝ) (kr ki B : ℕ) (κ : ℂ) : Prop :=
  ∃ f g : ℕ → ℤ, Sup L35.y (cx f g) ∧ (kr : ℤ) ≡ PT.ev (2 ^ L35.y.W) L35.y.L f [ZMOD (2 ^ L35.y.W) ^ L35.y.L] ∧ (ki : ℤ) ≡ PT.ev (2 ^ L35.y.W) L35.y.L g [ZMOD (2 ^ L35.y.W) ^ L35.y.L] ∧
    (∑ s ∈ range L35.y.L, ‖cx f g s‖ ≤ B) ∧ ∀ ζ : ℂ, κ * 2 ^ 30 = PT.val L35.y (L35.mu t1 t2 t3 ζ) (cx f g)

theorem ev_add (S : ℤ) (n : ℕ) (f g : ℕ → ℤ) : PT.ev S n (fun s => f s + g s) = PT.ev S n f + PT.ev S n g := by
  unfold PT.ev; rw [← sum_add_distrib]; exact sum_congr rfl fun s _ => by ring

/-- **sum of two exact polynomials**: packed numbers and bounds are added -/
theorem Ex.add {t1 t2 t3 : ℝ} {kr ki B kr' ki' B' : ℕ} {κ κ' : ℂ} (h : Ex t1 t2 t3 kr ki B κ) (h' : Ex t1 t2 t3 kr' ki' B' κ') : Ex t1 t2 t3 (kr + kr') (ki + ki') (B + B') (κ + κ') := by
  obtain ⟨f, g, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨f', g', h1', h2', h3', h4', h5'⟩ := h'
  refine ⟨fun s => f s + f' s, fun s => g s + g' s, ?_, ?_, ?_, ?_, fun ζ => ?_⟩
  · rw [cx_add]; exact sup_add h1 h1'
  · rw [ev_add]; push_cast; exact h2.add h2'
  · rw [ev_add]; push_cast; exact h3.add h3'
  · rw [cx_add]; push_cast
    calc ∑ s ∈ range L35.y.L, ‖cx f g s + cx f' g' s‖ ≤ ∑ s ∈ range L35.y.L, (‖cx f g s‖ + ‖cx f' g' s‖) := sum_le_sum fun s _ => norm_add_le _ _
      _ = (∑ s ∈ range L35.y.L, ‖cx f g s‖) + ∑ s ∈ range L35.y.L, ‖cx f' g' s‖ := sum_add_distrib
      _ ≤ B + B' := add_le_add h4 h4'
  · rw [cx_add, val_add, ← h5 ζ, ← h5' ζ]; ring

/-- zero -/
theorem Ex.zero (t1 t2 t3 : ℝ) : Ex t1 t2 t3 0 0 0 0 := by
  refine ⟨fun _ => 0, fun _ => 0, fun s _ _ => by simp [cx], ?_, ?_, ?_, fun ζ => ?_⟩
  · simp [PT.ev]
  · simp [PT.ev]
  · simp [cx]
  · simp [PT.val, cx]

/-- one monomial `(c + i d) t^s` -/
theorem Ex.mono {t1 t2 t3 : ℝ} {s : ℕ} (hs : s < L35.y.L) (hK : L35.y.K s = true) (hz : ∀ ζ ζ' : ℂ, L35.mu t1 t2 t3 ζ s = L35.mu t1 t2 t3 ζ' s) (c d : ℤ) {kr ki B : ℕ}
    (hr : (kr : ℤ) ≡ c * (2 ^ L35.y.W) ^ s [ZMOD (2 ^ L35.y.W) ^ L35.y.L]) (hi : (ki : ℤ) ≡ d * (2 ^ L35.y.W) ^ s [ZMOD (2 ^ L35.y.W) ^ L35.y.L]) (hB : c.natAbs + d.natAbs ≤ B) :
    Ex t1 t2 t3 kr ki B (((c : ℂ) + (d : ℂ) * Complex.I) * L35.mu t1 t2 t3 0 s / 2 ^ 30) := by
  have ev1 (e : ℤ) : PT.ev (2 ^ L35.y.W) L35.y.L (fun r => if r = s then e else 0) = e * (2 ^ L35.y.W) ^ s := by
    unfold PT.ev
    rw [sum_eq_single s]
    · simp
    · intro r _ h; simp [h]
    · intro h; exact absurd (mem_range.mpr hs) h
  have cx1 (r : ℕ) : cx (fun r => if r = s then c else 0) (fun r => if r = s then d else 0) r = if r = s then (c : ℂ) + (d : ℂ) * Complex.I else 0 := by
    by_cases h : r = s
    · simp [cx, h]
    · simp [cx, h]
  refine ⟨fun r => if r = s then c else 0, fun r => if r = s then d else 0, fun r _ h => ?_, ?_, ?_, ?_, fun ζ => ?_⟩
  · have hne : r ≠ s := by rintro rfl; rw [hK] at h; exact Bool.noConfusion h
    rw [cx1]; simp [hne]
  · rw [ev1]; exact hr
  · rw [ev1]; exact hi
  · rw [sum_congr rfl fun r _ => by rw [cx1], sum_eq_single s (fun r _ h => by simp [h]) (fun h => absurd (mem_range.mpr hs) h)]
    simp only [ite_true]
    calc ‖(c : ℂ) + (d : ℂ) * Complex.I‖ ≤ ‖(c : ℂ)‖ + ‖(d : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = (c.natAbs : ℝ) + d.natAbs := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_intCast, Nat.cast_natAbs, Nat.cast_natAbs]; push_cast; rfl
      _ ≤ B := by exact_mod_cast hB
  · unfold PT.val
    rw [sum_congr rfl fun r _ => by rw [cx1], sum_eq_single s (fun r _ h => by simp [h]) (fun h => absurd (mem_range.mpr hs) h)]
    simp only [ite_true, hK]
    rw [hz 0 ζ]
    field_simp

/-! ## 2. nodes -/

/-- **a node**: centre `kr, ki` (packed, modulo `2 ^ 10400`), half side `a`, bound `B` of the coefficients; units `2 ^ -30` -/
structure Nd where
  kr : ℕ
  ki : ℕ
  a : ℕ
  B : ℕ

/-- `u` lies in the node at the point `t` -/
def regN (t1 t2 t3 : ℝ) (n : Nd) (u : ℂ) : Prop := ∃ κ : ℂ, Ex t1 t2 t3 n.kr n.ki n.B κ ∧ |(u - κ).re| * 2 ^ 30 ≤ n.a ∧ |(u - κ).im| * 2 ^ 30 ≤ n.a

/-- `+ h` or `- h` modulo `2 ^ 10400` -/
def pm (b : Bool) (h : ℕ) : ℕ := bif b then h else NN0 - h

/-- **a quarter**: bit 0 of `i`: real part `+`, bit 1: imaginary part `+` -/
def cutN (n : Nd) : Fin 4 → Nd
  | 0 => ⟨n.kr + (NN0 - n.a / 2), n.ki + (NN0 - n.a / 2), n.a - n.a / 2, n.B + 2 * (n.a / 2)⟩
  | 1 => ⟨n.kr + n.a / 2, n.ki + (NN0 - n.a / 2), n.a - n.a / 2, n.B + 2 * (n.a / 2)⟩
  | 2 => ⟨n.kr + (NN0 - n.a / 2), n.ki + n.a / 2, n.a - n.a / 2, n.B + 2 * (n.a / 2)⟩
  | 3 => ⟨n.kr + n.a / 2, n.ki + n.a / 2, n.a - n.a / 2, n.B + 2 * (n.a / 2)⟩

/-- the first node -/
def nd0 : Nd := ⟨0, 0, 2 ^ 30, 0⟩

theorem regN_nd0 {t1 t2 t3 : ℝ} {u : ℂ} (h : ‖u‖ ≤ 1) : regN t1 t2 t3 nd0 u := by
  refine ⟨0, Ex.zero t1 t2 t3, ?_, ?_⟩
  · rw [sub_zero]; have := (Complex.abs_re_le_norm u).trans h; simp only [nd0]; push_cast; nlinarith
  · rw [sub_zero]; have := (Complex.abs_im_le_norm u).trans h; simp only [nd0]; push_cast; nlinarith

theorem W35 : L35.y.W = 80 := rfl
theorem Le35 : L35.y.L = 130 := rfl
theorem NZ35 : ((2 : ℤ) ^ L35.y.W) ^ L35.y.L = (NN0 : ℤ) := by rw [W35, Le35, NN0, ← pow_mul]; norm_num

theorem K0 : L35.y.K 0 = true := by decide +kernel

/-- the constant monomial is 1 -/
theorem mu0 (t1 t2 t3 : ℝ) (ζ : ℂ) (h1 : |t1| ≤ 1) (h2 : |t2| ≤ 1) (h3 : |t3| ≤ 1) (hz : ‖ζ‖ ≤ 1) : L35.mu t1 t2 t3 ζ 0 = 1 := (L35.mo h1 h2 h3 hz).h0.2.2.2

theorem mu0' (t1 t2 t3 : ℝ) (ζ : ℂ) : L35.mu t1 t2 t3 ζ 0 = 1 := by
  have e : ∀ i < 4, tE ET i 0 = 0 := by decide +kernel
  unfold L35.mu mon
  rw [e 0 (by norm_num), e 1 (by norm_num), e 2 (by norm_num), e 3 (by norm_num)]; simp

theorem pm_congr {b : Bool} {h : ℕ} (hh : h ≤ NN0) : ((bif b then h else NN0 - h : ℕ) : ℤ) ≡ (bif b then (h : ℤ) else -(h : ℤ)) [ZMOD (NN0 : ℤ)] := by
  cases b
  · simp only [Bool.cond_false]
    rw [Nat.cast_sub hh]
    have : (NN0 : ℤ) - h ≡ 0 - h [ZMOD (NN0 : ℤ)] := Int.ModEq.sub_right _ (by simp [Int.ModEq])
    simpa using this
  · simp only [Bool.cond_true]; exact Int.ModEq.refl _

/-- a constant `± h ± i h` -/
theorem Ex.cst (t1 t2 t3 : ℝ) (b b' : Bool) {h : ℕ} (hh : h ≤ NN0) : Ex t1 t2 t3 (bif b then h else NN0 - h) (bif b' then h else NN0 - h) (2 * h)
    ((((bif b then (h : ℤ) else -(h : ℤ) : ℤ) : ℂ) + ((bif b' then (h : ℤ) else -(h : ℤ) : ℤ) : ℂ) * Complex.I) / 2 ^ 30) := by
  have m := Ex.mono (t1 := t1) (t2 := t2) (t3 := t3) (s := 0) (by rw [Le35]; norm_num) K0 (fun ζ ζ' => by rw [mu0', mu0']) (bif b then (h : ℤ) else -(h : ℤ)) (bif b' then (h : ℤ) else -(h : ℤ))
    (kr := bif b then h else NN0 - h) (ki := bif b' then h else NN0 - h) (B := 2 * h) (by rw [NZ35, pow_zero, mul_one]; exact pm_congr hh) (by rw [NZ35, pow_zero, mul_one]; exact pm_congr hh)
    (by cases b <;> cases b' <;> simp <;> omega)
  rw [mu0', mul_one] at m
  exact m

/-- **the four quarters hold the node** (half side below `2 ^ 10400`) -/
theorem regN_cut {t1 t2 t3 : ℝ} {n : Nd} (ha : n.a ≤ NN0) {u : ℂ} (hu : regN t1 t2 t3 n u) : ∃ i, regN t1 t2 t3 (cutN n i) u := by
  obtain ⟨κ, h, hr, hi⟩ := hu
  obtain ⟨m, hm⟩ : ∃ m, m = n.a / 2 := ⟨_, rfl⟩
  have hm2 : 2 * m ≤ n.a := by omega
  have hmN : m ≤ NN0 := by omega
  have hc : ((n.a - m : ℕ) : ℝ) = (n.a : ℝ) - m := by rw [Nat.cast_sub (by omega)]
  have hm2' : 2 * (m : ℝ) ≤ n.a := by exact_mod_cast hm2
  have p30 : (0 : ℝ) < 2 ^ 30 := by positivity
  -- one coordinate: a shift by `± m` leaves `a - m`
  have one (X : ℝ) (hX : |X| * 2 ^ 30 ≤ n.a) : ∃ b : Bool, |X - ((bif b then (m : ℤ) else -(m : ℤ) : ℤ) : ℝ) / 2 ^ 30| * 2 ^ 30 ≤ (n.a : ℝ) - m := by
    have k (c : ℝ) : |X - c / 2 ^ 30| * 2 ^ 30 = |X * 2 ^ 30 - c| := by
      rw [← abs_of_pos p30, ← abs_mul, abs_of_pos p30]; congr 1; field_simp
    have hX' : |X * 2 ^ 30| ≤ (n.a : ℝ) := by rw [abs_mul, abs_of_pos p30]; exact hX
    rw [abs_le] at hX'
    rcases le_total 0 (X * 2 ^ 30) with h0 | h0
    · refine ⟨true, ?_⟩
      rw [k, Bool.cond_true, abs_le]; push_cast; constructor <;> linarith [hX'.1, hX'.2]
    · refine ⟨false, ?_⟩
      rw [k, Bool.cond_false, abs_le]; push_cast; constructor <;> linarith [hX'.1, hX'.2]
  obtain ⟨b, hb⟩ := one _ hr
  obtain ⟨b', hb'⟩ := one _ hi
  have E := h.add (Ex.cst t1 t2 t3 b b' hmN)
  obtain ⟨c, hcd⟩ : ∃ c : ℂ, c = (((bif b then (m : ℤ) else -(m : ℤ) : ℤ) : ℂ) + ((bif b' then (m : ℤ) else -(m : ℤ) : ℤ) : ℂ) * Complex.I) / 2 ^ 30 := ⟨_, rfl⟩
  have cr : c.re = ((bif b then (m : ℤ) else -(m : ℤ) : ℤ) : ℝ) / 2 ^ 30 := by
    rw [hcd]
    have : (2 : ℂ) ^ 30 = ((2 ^ 30 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.div_ofReal_re, Complex.add_re, Complex.mul_I_re, Complex.intCast_re, Complex.intCast_im]; ring
  have ci : c.im = ((bif b' then (m : ℤ) else -(m : ℤ) : ℤ) : ℝ) / 2 ^ 30 := by
    rw [hcd]
    have : (2 : ℂ) ^ 30 = ((2 ^ 30 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.div_ofReal_im, Complex.add_im, Complex.mul_I_im, Complex.intCast_im, Complex.intCast_re]; ring
  rw [← hcd] at E
  have g1 : |(u - (κ + c)).re| * 2 ^ 30 ≤ ((n.a - m : ℕ) : ℝ) := by
    rw [hc, ← sub_sub, Complex.sub_re _ c, cr]; exact hb
  have g2 : |(u - (κ + c)).im| * 2 ^ 30 ≤ ((n.a - m : ℕ) : ℝ) := by
    rw [hc, ← sub_sub, Complex.sub_im _ c, ci]; exact hb'
  rw [hm] at E g1 g2
  cases b <;> cases b'
  · exact ⟨0, κ + c, E, g1, g2⟩
  · exact ⟨2, κ + c, E, g1, g2⟩
  · exact ⟨1, κ + c, E, g1, g2⟩
  · exact ⟨3, κ + c, E, g1, g2⟩

/-! ## 3. the move -/

/-- the places of the 19 monomials of degree 1 to 3 in `t` (weights 30, 35, 37), in lexicographic order of (degree, e1, e2, e3) -/
def PL : List ℕ := [37, 35, 30, 74, 72, 70, 67, 65, 60, 111, 109, 107, 105, 104, 102, 100, 97, 95, 90]

theorem PL_ok : ∀ s ∈ PL, s < 130 ∧ L35.y.K s = true ∧ tE ET 3 s = 0 := by decide +kernel

/-- the monomials at these places do not contain `ζ`, are real and at most 1 -/
theorem mu_PL {t1 t2 t3 : ℝ} (h1 : |t1| ≤ 1) (h2 : |t2| ≤ 1) (h3 : |t3| ≤ 1) {s : ℕ} (hs : s ∈ PL) : ∃ m : ℝ, |m| ≤ 1 ∧ ∀ ζ : ℂ, L35.mu t1 t2 t3 ζ s = (m : ℂ) := by
  obtain ⟨-, -, h0⟩ := PL_ok s hs
  refine ⟨t1 ^ tE ET 0 s * t2 ^ tE ET 1 s * t3 ^ tE ET 2 s, ?_, fun ζ => ?_⟩
  · rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
    have a1 := pow_le_one₀ (n := tE ET 0 s) (abs_nonneg t1) h1
    have a2 := pow_le_one₀ (n := tE ET 1 s) (abs_nonneg t2) h2
    have a3 := pow_le_one₀ (n := tE ET 2 s) (abs_nonneg t3) h3
    calc |t1| ^ tE ET 0 s * |t2| ^ tE ET 1 s * |t3| ^ tE ET 2 s ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul a1 a2 (by positivity) (by norm_num)) a3 (by positivity) (by norm_num)
      _ = 1 := by norm_num
  · unfold L35.mu mon; rw [h0, pow_zero, mul_one]; push_cast; ring

/-- the coefficient `(v - 2048) 2 ^ e` -/
def cf (v e : ℕ) : ℤ := ((v : ℤ) - 2048) * 2 ^ e

/-- its modulus over `2 ^ e` -/
def acf (v : ℕ) : ℕ := (v - 2048) + (2048 - v)

theorem cf_abs (v e : ℕ) : (cf v e).natAbs = acf v * 2 ^ e := by
  unfold cf acf
  rw [Int.natAbs_mul, Int.natAbs_pow]
  congr 1
  omega

/-- the packed coefficient at the place `s`, modulo `2 ^ 10400` -/
def pk (v e s : ℕ) : ℕ := v * 2 ^ (e + 80 * s) + (NN0 - 2 ^ (11 + e + 80 * s))

theorem pk_congr {v e s : ℕ} (hs : s < 130) (he : e ≤ 60) : (pk v e s : ℤ) ≡ cf v e * (2 ^ L35.y.W) ^ s [ZMOD (2 ^ L35.y.W) ^ L35.y.L] := by
  have hle : 2 ^ (11 + e + 80 * s) ≤ NN0 := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [NZ35, W35]
  unfold pk cf
  rw [Nat.cast_add, Nat.cast_sub hle]
  have e1 : ((2 : ℤ) ^ 80) ^ s = 2 ^ (80 * s) := by rw [← pow_mul]
  have e2 : ((v * 2 ^ (e + 80 * s) : ℕ) : ℤ) + ((NN0 : ℤ) - ((2 ^ (11 + e + 80 * s) : ℕ) : ℤ)) = ((v : ℤ) - 2048) * 2 ^ e * 2 ^ (80 * s) + NN0 := by
    push_cast; rw [pow_add, pow_add, pow_add]; ring
  rw [e2, e1]
  simp [Int.ModEq]

/-- the state of a move: packed numbers, sums of the moduli of the real and of the imaginary parts -/
def mvl (e a B : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Nd
  | [], _, kr, ki, dr, di => ⟨kr, ki, a + max (dr * 2 ^ e) (di * 2 ^ e), B + dr * 2 ^ e + di * 2 ^ e⟩
  | s :: l, m, kr, ki, dr, di => mvl e a B l (m / 16777216) (kr + pk (m % 4096) e s) (ki + pk (m / 4096 % 4096) e s) (dr + acf (m % 4096)) (di + acf (m / 4096 % 4096))

/-- **the move** with the data `m`: 5 bits `e`, then 19 times 12 bits real and 12 bits imaginary part -/
def mvN (n : Nd) (m : ℕ) : Nd := mvl (m % 32) n.a n.B PL (m / 32) n.kr n.ki 0 0

theorem mvl_ok {t1 t2 t3 : ℝ} (h1 : |t1| ≤ 1) (h2 : |t2| ≤ 1) (h3 : |t3| ≤ 1) {e a B : ℕ} (he : e ≤ 60) {u : ℂ} : ∀ (l : List ℕ), (∀ s ∈ l, s ∈ PL) → ∀ (m kr ki dr di : ℕ) (κ κ0 : ℂ),
    Ex t1 t2 t3 kr ki (B + dr * 2 ^ e + di * 2 ^ e) κ → |(u - κ0).re| * 2 ^ 30 ≤ a → |(u - κ0).im| * 2 ^ 30 ≤ a → |(κ - κ0).re| * 2 ^ 30 ≤ (dr * 2 ^ e : ℕ) →
    |(κ - κ0).im| * 2 ^ 30 ≤ (di * 2 ^ e : ℕ) → regN t1 t2 t3 (mvl e a B l m kr ki dr di) u := by
  intro l
  induction l with
  | nil =>
    intro _ m kr ki dr di κ κ0 E a1 a2 b1 b2
    have tri (X Y : ℝ) (A C : ℕ) (hX : |X| * 2 ^ 30 ≤ A) (hY : |Y| * 2 ^ 30 ≤ C) : |X - Y| * 2 ^ 30 ≤ (A : ℝ) + C := by
      have := abs_sub X Y
      nlinarith [mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 ^ 30)]
    refine ⟨κ, E, ?_, ?_⟩
    · show |(u - κ).re| * 2 ^ 30 ≤ ((a + max (dr * 2 ^ e) (di * 2 ^ e) : ℕ) : ℝ)
      have k := tri _ _ _ _ a1 b1
      have e1 : (u - κ0).re - (κ - κ0).re = (u - κ).re := by simp only [Complex.sub_re]; ring
      rw [e1] at k
      refine k.trans ?_
      push_cast
      have := le_max_left ((dr : ℝ) * 2 ^ e) (di * 2 ^ e)
      linarith
    · show |(u - κ).im| * 2 ^ 30 ≤ ((a + max (dr * 2 ^ e) (di * 2 ^ e) : ℕ) : ℝ)
      have k := tri _ _ _ _ a2 b2
      have e1 : (u - κ0).im - (κ - κ0).im = (u - κ).im := by simp only [Complex.sub_im]; ring
      rw [e1] at k
      refine k.trans ?_
      push_cast
      have := le_max_right ((dr : ℝ) * 2 ^ e) (di * 2 ^ e)
      linarith
  | cons s l ih =>
    intro hl m kr ki dr di κ κ0 E a1 a2 b1 b2
    have hs := hl s List.mem_cons_self
    obtain ⟨s1, s2, -⟩ := PL_ok s hs
    obtain ⟨μ, m1, m2⟩ := mu_PL h1 h2 h3 hs
    obtain ⟨v, hv⟩ : ∃ v, v = m % 4096 := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, w = m / 4096 % 4096 := ⟨_, rfl⟩
    have T := Ex.mono (t1 := t1) (t2 := t2) (t3 := t3) (s := s) (by rw [Le35]; exact s1) s2 (fun ζ ζ' => by rw [m2, m2]) (cf v e) (cf w e) (kr := pk v e s) (ki := pk w e s)
      (B := acf v * 2 ^ e + acf w * 2 ^ e) (pk_congr s1 he) (pk_congr s1 he) (by rw [cf_abs, cf_abs])
    rw [m2] at T
    obtain ⟨δ, hδ⟩ : ∃ δ : ℂ, δ = ((cf v e : ℂ) + (cf w e : ℂ) * Complex.I) * (μ : ℂ) / 2 ^ 30 := ⟨_, rfl⟩
    rw [← hδ] at T
    have dre : δ.re = (cf v e : ℝ) * μ / 2 ^ 30 := by
      rw [hδ]
      have : (2 : ℂ) ^ 30 = ((2 ^ 30 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.div_ofReal_re, Complex.re_mul_ofReal, Complex.add_re, Complex.mul_I_re, Complex.intCast_re, Complex.intCast_im]; ring
    have dim : δ.im = (cf w e : ℝ) * μ / 2 ^ 30 := by
      rw [hδ]
      have : (2 : ℂ) ^ 30 = ((2 ^ 30 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.div_ofReal_im, Complex.im_mul_ofReal, Complex.add_im, Complex.mul_I_im, Complex.intCast_im, Complex.intCast_re]; ring
    have one (z : ℕ) : |(cf z e : ℝ) * μ / 2 ^ 30| * 2 ^ 30 ≤ ((acf z * 2 ^ e : ℕ) : ℝ) := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 30), div_mul_cancel₀ _ (by positivity), abs_mul, ← cf_abs]
      calc |(cf z e : ℝ)| * |μ| ≤ |(cf z e : ℝ)| * 1 := mul_le_mul_of_nonneg_left m1 (abs_nonneg _)
        _ = (((cf z e).natAbs : ℕ) : ℝ) := by rw [mul_one, Nat.cast_natAbs]; push_cast; rfl
    have add (X Y : ℝ) (A C : ℕ) (hX : |X| * 2 ^ 30 ≤ (A * 2 ^ e : ℕ)) (hY : |Y| * 2 ^ 30 ≤ (C * 2 ^ e : ℕ)) : |X + Y| * 2 ^ 30 ≤ (((A + C) * 2 ^ e : ℕ) : ℝ) := by
      have := abs_add_le X Y
      have q := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 ^ 30)
      push_cast at hX hY ⊢
      nlinarith
    show regN t1 t2 t3 (mvl e a B l (m / 16777216) (kr + pk (m % 4096) e s) (ki + pk (m / 4096 % 4096) e s) (dr + acf (m % 4096)) (di + acf (m / 4096 % 4096))) u
    rw [← hv, ← hw]
    refine ih (fun r hr => hl r (List.mem_cons_of_mem _ hr)) _ _ _ _ _ (κ + δ) κ0 ?_ a1 a2 ?_ ?_
    · have := E.add T
      have e1 : B + dr * 2 ^ e + di * 2 ^ e + (acf v * 2 ^ e + acf w * 2 ^ e) = B + (dr + acf v) * 2 ^ e + (di + acf w) * 2 ^ e := by ring
      rw [e1] at this; exact this
    · have e1 : (κ + δ - κ0).re = (κ - κ0).re + δ.re := by simp only [Complex.sub_re, Complex.add_re]; ring
      rw [e1, dre]; exact add _ _ _ _ b1 (one v)
    · have e1 : (κ + δ - κ0).im = (κ - κ0).im + δ.im := by simp only [Complex.sub_im, Complex.add_im]; ring
      rw [e1, dim]; exact add _ _ _ _ b2 (one w)

/-- **a move holds the node** -/
theorem regN_mv {t1 t2 t3 : ℝ} (h1 : |t1| ≤ 1) (h2 : |t2| ≤ 1) (h3 : |t3| ≤ 1) {n : Nd} (m : ℕ) {u : ℂ} (hu : regN t1 t2 t3 n u) : regN t1 t2 t3 (mvN n m) u := by
  obtain ⟨κ, E, hr, hi⟩ := hu
  refine mvl_ok h1 h2 h3 (by omega) PL (fun s hs => hs) (m / 32) n.kr n.ki 0 0 κ κ ?_ hr hi ?_ ?_
  · rw [zero_mul, add_zero, add_zero]; exact E
  · rw [sub_self]; simp
  · rw [sub_self]; simp

/-! ## 4. the register of `u` -/

/-- one monomial with a real factor as a register -/
theorem rg_mono {t1 t2 t3 : ℝ} {ζ : ℂ} {s r : ℕ} (hs : s < 130) (hK : L35.y.K s = true) (hd : L35.y.cl s ≤ 3) (hr : r < 2 ^ 64) :
    Rg L35.y (L35.mu t1 t2 t3 ζ) 1 30 (r * 2 ^ (80 * s)) 0 (r * 2 ^ (80 * L35.y.cl s)) ((r : ℂ) * L35.mu t1 t2 t3 ζ s / 2 ^ 30) := by
  have cx1 (q : ℕ) : cx (fun q => if q = s then (r : ℤ) else 0) (fun _ => 0) q = if q = s then (r : ℂ) else 0 := by by_cases h : q = s <;> simp [cx, h]
  have hsL : s ∈ range L35.y.L := mem_range.mpr hs
  refine ⟨⟨fun q => if q = s then (r : ℤ) else 0, fun _ => 0, fun d => if d = L35.y.cl s then r else 0, fun q _ h => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have hne : q ≠ s := by rintro rfl; rw [hK] at h; exact Bool.noConfusion h
    rw [cx1]; simp [hne]
  · unfold PT.ev
    rw [sum_eq_single s (fun q _ h => by simp [h]) (fun h => absurd hsL h)]
    have e : ((2 : ℤ) ^ L35.y.W) ^ s = 2 ^ (80 * s) := by rw [W35, ← pow_mul]
    simp only [ite_true]
    rw [e, Nat.cast_mul, Nat.cast_pow]; exact Int.ModEq.refl _
  · unfold PT.ev; simp
  · unfold nd
    have hc : L35.y.cl s ∈ range (L35.y.D + 2) := mem_range.mpr (by have : L35.y.D = 3 := rfl; omega)
    rw [sum_eq_single (L35.y.cl s) (fun q _ h => by simp [h]) (fun h => absurd hc h)]
    simp only [ite_true]; rw [W35, ← pow_mul]
  · intro d _
    show (if d = L35.y.cl s then r else 0) < 1 * 2 ^ 64
    split <;> omega
  · intro d _
    show cn L35.y _ d ≤ ((if d = L35.y.cl s then r else 0 : ℕ) : ℝ)
    unfold cn
    rw [sum_eq_single s (fun q _ h => by rw [cx1]; simp [h]) (fun h => absurd hsL h), cx1]
    by_cases h : d = L35.y.cl s
    · subst h; simp [hK]
    · have h' : ¬(L35.y.K s = true ∧ L35.y.cl s = d) := fun k => h k.2.symm
      simp [h', h]
  · show ‖_ - PT.val _ _ _‖ ≤ ((if 3 + 1 = L35.y.cl s then r else 0 : ℕ) : ℝ)
    have e : PT.val L35.y (L35.mu t1 t2 t3 ζ) (cx (fun q => if q = s then (r : ℤ) else 0) (fun _ => 0)) = r * L35.mu t1 t2 t3 ζ s := by
      unfold PT.val
      rw [sum_eq_single s (fun q _ h => by rw [cx1]; simp [h]) (fun h => absurd hsL h), cx1]
      simp [hK]
    rw [e, div_mul_cancel₀ _ (pow_ne_zero 30 two_ne_zero), sub_self, norm_zero]; positivity
  · show r * 2 ^ (80 * s) < 1 * (2 * L35.y.N)
    rw [yN, NN0]
    calc r * 2 ^ (80 * s) < 2 ^ 64 * 2 ^ (80 * s) := Nat.mul_lt_mul_of_pos_right hr (by positivity)
      _ = 2 ^ (64 + 80 * s) := (pow_add _ _ _).symm
      _ ≤ 2 ^ 10400 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 1 * (2 * 2 ^ 10400) := by omega
  · show 0 < 1 * (2 * L35.y.N); rw [yN, NN0]; positivity

/-- a radius with `r ^ 2 >= 2 a ^ 2` -/
def rOf (a : ℕ) : ℕ := a * 92682 / 65536 + 1

theorem rOf_sq (a : ℕ) : 2 * (a : ℝ) ^ 2 ≤ (rOf a : ℝ) ^ 2 := by
  have h : a * 92682 ≤ rOf a * 65536 := by unfold rOf; omega
  have h' : (a : ℝ) * 92682 ≤ (rOf a : ℝ) * 65536 := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  nlinarith

/-- the centre modulo `2 ^ 10400` -/
def cA (n : Nd) : ℕ := n.kr % NN0
def cB (n : Nd) : ℕ := n.ki % NN0

/-- the register of `u`: real digits, imaginary digits, bounds -/
def uA (n : Nd) : ℕ := cA n + rOf n.a * 2 ^ 3440
def uB (n : Nd) : ℕ := cB n
def uM (n : Nd) : ℕ := L35.rs (L35.wd (cA n) (cB n)) 0 + rOf n.a * 2 ^ 80

theorem land_low {M : ℕ} (h : M < 2 ^ 320) : Nat.land M L35.RM = 0 := by
  have e : L35.RM = (2 ^ 80 - 1) * 2 ^ 320 := by decide +kernel
  rw [e]
  show M &&& ((2 ^ 80 - 1) * 2 ^ 320) = 0
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hi : i < 320
  · rw [Nat.testBit_mul_two_pow]
    have : decide (320 ≤ i) = false := by simp; omega
    rw [this]; simp
  · have : M.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [this]; simp

/-- **the centre as a clean register**, bounds read from the digits -/
theorem centre_reg {t1 t2 t3 : ℝ} (h1 : |t1| ≤ 1) (h2 : |t2| ≤ 1) (h3 : |t3| ≤ 1) {n : Nd} {κ : ℂ} (hE : Ex t1 t2 t3 n.kr n.ki n.B κ) (hB : n.B < 2 ^ 64) {ζ : ℂ} (hz : ‖ζ‖ ≤ 1) :
    Rg L35.y (L35.mu t1 t2 t3 ζ) 2 30 (cA n) (cB n) (L35.rs (L35.wd (cA n) (cB n)) 0) κ := by
  obtain ⟨f, g, p1, p2, p3, p4, p5⟩ := hE
  have hN : 0 < NN0 := by unfold NN0; positivity
  have red (k : ℕ) : ((k % NN0 : ℕ) : ℤ) ≡ (k : ℤ) [ZMOD (NN0 : ℤ)] := by rw [Int.natCast_mod]; exact Int.mod_modEq _ _
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℕ, m = fun d => if d < 4 then n.B else 0 := ⟨_, rfl⟩
  have R : Rg L35.y (L35.mu t1 t2 t3 ζ) 1 30 (cA n) (cB n) (nd (2 ^ L35.y.W) (L35.y.D + 2) m) κ := by
    refine ⟨⟨f, g, m, p1, ?_, ?_, rfl, ?_, ?_, ?_⟩, ?_, ?_⟩
    · have := red n.kr; rw [NZ35] at p2 ⊢; exact this.trans p2
    · have := red n.ki; rw [NZ35] at p3 ⊢; exact this.trans p3
    · intro d _; show m d < 1 * 2 ^ 64; rw [hm]; show (if d < 4 then n.B else 0) < _; split <;> omega
    · intro d hd
      have hd' : d < 4 := by have : d ≤ 3 := hd; omega
      have e : m d = n.B := by rw [hm]; simp [hd']
      rw [e]
      refine le_trans ?_ p4
      unfold cn
      refine sum_le_sum fun s _ => ?_
      split
      · exact le_refl _
      · exact norm_nonneg _
    · rw [p5 ζ, sub_self, norm_zero]; positivity
    · show n.kr % NN0 < 1 * (2 * L35.y.N); rw [yN]; have := Nat.mod_lt n.kr hN; omega
    · show n.ki % NN0 < 1 * (2 * L35.y.N); rw [yN]; have := Nat.mod_lt n.ki hN; omega
  have Q := R.read (L35.mo h1 h2 h3 hz) L35.rdc L35.rm4 (RM := L35.RM) (by decide +kernel) (by rw [L35.np]; norm_num) (ds := [0, 1, 2, 3]) (by decide) (by decide +kernel) (by decide +kernel) L35.cls
    (by show 23 * (1 * 2 ^ 64) + (51 + 1) * 16 < 2 ^ 80; norm_num) (le_refl 1) (by show 2 * (51 + 1) ≤ 2 ^ 64; norm_num)
  rw [L35.masks] at Q
  have low : nd (2 ^ L35.y.W) (L35.y.D + 2) m < 2 ^ 320 := by
    have e : nd (2 ^ L35.y.W) (L35.y.D + 2) m = n.B + n.B * 2 ^ 80 + n.B * 2 ^ 160 + n.B * 2 ^ 240 := by
      show nd (2 ^ 80) 5 m = _
      unfold nd
      rw [hm]
      simp only [sum_range_succ, sum_range_zero]
      norm_num
    rw [e]
    calc n.B + n.B * 2 ^ 80 + n.B * 2 ^ 160 + n.B * 2 ^ 240 ≤ 2 ^ 64 + 2 ^ 64 * 2 ^ 80 + 2 ^ 64 * 2 ^ 160 + 2 ^ 64 * 2 ^ 240 := by gcongr
      _ < 2 ^ 320 := by norm_num
  have e2 : rfr L35.RD4 L35.MM4 L35.RM (nd (2 ^ L35.y.W) (L35.y.D + 2) m) (rdl (dw L35.BB L35.N1 L35.PP L35.J L35.P (L35.y.W - 1) (cA n) (cB n)) [(L35.CM0, L35.Z0), (L35.CM1, L35.Z1), (L35.CM2, L35.Z2), (L35.CM3, L35.Z3)]) =
      L35.rs (L35.wd (cA n) (cB n)) 0 := by
    rw [L35.rs_eq, L35.wd_eq]
    unfold rfr
    rw [land_low low, land_low (by positivity)]
  rw [e2] at Q
  exact Q

/-- **a point of a node**: the register of `u` itself, at a point `ζ` of the unit disc -/
theorem node_point {t1 t2 t3 : ℝ} (h1 : |t1| ≤ 1) (h2 : |t2| ≤ 1) (h3 : |t3| ≤ 1) {n : Nd} {u : ℂ} (hu : regN t1 t2 t3 n u) (hB : n.B < 2 ^ 64) (hr : rOf n.a < 2 ^ 64) :
    ∃ ζ : ℂ, ‖ζ‖ ≤ 1 ∧ Rg L35.y (L35.mu t1 t2 t3 ζ) 3 30 (uA n) (uB n) (uM n) u := by
  obtain ⟨κ, E, a1, a2⟩ := hu
  have r0 : (0 : ℝ) < rOf n.a := by unfold rOf; positivity
  have r0' : ((rOf n.a : ℕ) : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, ζ = (u - κ) * 2 ^ 30 / rOf n.a := ⟨_, rfl⟩
  have hz : ‖ζ‖ ≤ 1 := by
    have e : ‖ζ‖ ^ 2 * (rOf n.a : ℝ) ^ 2 = (|(u - κ).re| * 2 ^ 30) ^ 2 + (|(u - κ).im| * 2 ^ 30) ^ 2 := by
      rw [hζ, norm_div, norm_mul, norm_pow, Complex.norm_natCast, div_pow, div_mul_cancel₀ _ (by positivity), mul_pow, Complex.sq_norm, Complex.normSq_apply]
      have : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [this, mul_pow, mul_pow, sq_abs, sq_abs]; ring
    have b1 := pow_le_pow_left₀ (by positivity) a1 2
    have b2 := pow_le_pow_left₀ (by positivity) a2 2
    have b3 := rOf_sq n.a
    have b4 : ‖ζ‖ ^ 2 * (rOf n.a : ℝ) ^ 2 ≤ 1 * (rOf n.a : ℝ) ^ 2 := by rw [e]; linarith
    have b5 : ‖ζ‖ ^ 2 ≤ 1 := le_of_mul_le_mul_right b4 (by positivity)
    exact (sq_le_one_iff₀ (norm_nonneg ζ)).mp b5
  refine ⟨ζ, hz, ?_⟩
  have K := centre_reg h1 h2 h3 E hB hz
  have Z := rg_mono (t1 := t1) (t2 := t2) (t3 := t3) (ζ := ζ) (s := 43) (r := rOf n.a) (by norm_num) (by decide +kernel) (by decide +kernel) hr
  have c43 : L35.y.cl 43 = 1 := by decide +kernel
  have m43 : L35.mu t1 t2 t3 ζ 43 = ζ := by
    have e : tE ET 0 43 = 0 ∧ tE ET 1 43 = 0 ∧ tE ET 2 43 = 0 ∧ tE ET 3 43 = 1 := by decide +kernel
    unfold L35.mu mon; rw [e.1, e.2.1, e.2.2.1, e.2.2.2]; simp
  rw [c43, m43] at Z
  have S := K.add Z
  have e : κ + (rOf n.a : ℂ) * ζ / 2 ^ 30 = u := by rw [hζ]; field_simp; ring
  rw [e] at S
  exact S

end K40W

import PT.T1L
import PT.Cst0
import PT.Sgn

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option linter.deprecated false
set_option maxHeartbeats 1000000

/-! # PT.Rec (k40Tm4, 2026-12-23): packed Taylor evaluator, part 18: scalars and numbers of the test T2, independent of the layout

* `iv_slack`: the reciprocal letter `1 / (1 + η)` near `(1 - η) (1 + η^2)`; `rc1`, `rc2`: a dyadic number near `1 / z` (no proof needed); `mdl`: modulus of a scalar;
* `kap_sh`, `kap_err`: a scalar cut to fewer bits; `Rg.win_norm`: size of a number from the window; `hoB`: the crude Hoelder test in the form with `m5`. -/

namespace PT

open Finset

/-! ## the reciprocal letter -/

/-- `e^4 / (1 - e)` for `e = E / 2^28`, units `2^-28`, rounded up -/
def ts (E : ℕ) : ℕ := Nat.add (Nat.div (Nat.mul (sqr1 (nat_lit 28) (sqr1 (nat_lit 28) E)) (nat_lit 268435456)) (Nat.sub (nat_lit 268435456) E)) (nat_lit 1)

theorem ts_ge {E : ℕ} (hE : E ≤ 201326592) : ((E : ℝ) / 2 ^ 28) ^ 4 / (1 - (E : ℝ) / 2 ^ 28) * 2 ^ 28 ≤ (ts E : ℝ) := by
  have h1 := sqr2_ge 28 E
  have hE' : (E : ℝ) ≤ 201326592 := by exact_mod_cast hE
  have hd : 0 < 268435456 - E := by omega
  have ed : ((268435456 - E : ℕ) : ℝ) = 268435456 - E := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hq : (0 : ℝ) < 1 - (E : ℝ) / 2 ^ 28 := by norm_num; linarith
  have key := div_ge (n := sqr1 28 (sqr1 28 E) * 268435456) (d := 268435456 - E) (x := ((E : ℝ) / 2 ^ 28) ^ 4 / (1 - (E : ℝ) / 2 ^ 28) * 2 ^ 28) hd (by
    rw [ed]
    have e : ((E : ℝ) / 2 ^ 28) ^ 4 / (1 - (E : ℝ) / 2 ^ 28) * 2 ^ 28 * (268435456 - E) = ((E : ℝ) / 2 ^ 28) ^ 4 * 2 ^ 28 * 268435456 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hq.ne']; ring
    rw [e]; push_cast
    exact mul_le_mul_of_nonneg_right h1 (by norm_num))
  refine key.trans (le_of_eq ?_)
  show _ = ((sqr1 28 (sqr1 28 E) * 268435456 / (268435456 - E) + 1 : ℕ) : ℝ)
  push_cast; ring

theorem ts_lt {E : ℕ} (hE : E ≤ 201326592) : ts E < 2 ^ 40 := by
  have h1 : sqr1 28 E ≤ 2 ^ 28 := by
    show (E * E) >>> 28 + 1 ≤ _
    rw [Nat.shiftRight_eq_div_pow]
    have : E * E ≤ 201326592 * 201326592 := Nat.mul_le_mul hE hE
    omega
  have h2 : sqr1 28 (sqr1 28 E) ≤ 2 ^ 28 + 1 := by
    show (sqr1 28 E * sqr1 28 E) >>> 28 + 1 ≤ _
    rw [Nat.shiftRight_eq_div_pow]
    have : sqr1 28 E * sqr1 28 E ≤ 2 ^ 28 * 2 ^ 28 := Nat.mul_le_mul h1 h1
    omega
  show sqr1 28 (sqr1 28 E) * 268435456 / (268435456 - E) + 1 < _
  have hd : 67108864 ≤ 268435456 - E := by omega
  have h3 : sqr1 28 (sqr1 28 E) * 268435456 / (268435456 - E) ≤ (2 ^ 28 + 1) * 268435456 / 67108864 := Nat.div_le_div (Nat.mul_le_mul_right _ h2) hd (by norm_num)
  have h4 : (2 ^ 28 + 1) * 268435456 / 67108864 < 2 ^ 39 := by norm_num
  omega

theorem iv_slack {η : ℂ} {E : ℕ} (hE : E ≤ 201326592) (hη : ‖η‖ * 2 ^ 28 ≤ E) : ‖(1 + η)⁻¹ - (1 - η) * (1 + η * η)‖ * 2 ^ 28 ≤ ts E := by
  have hE' : (E : ℝ) ≤ 201326592 := by exact_mod_cast hE
  have he : ‖η‖ ≤ (E : ℝ) / 2 ^ 28 := by rw [le_div_iff₀ (by positivity)]; exact hη
  have he4 : (E : ℝ) / 2 ^ 28 ≤ 3 / 4 := by rw [div_le_iff₀ (by positivity)]; norm_num; linarith
  have h1 : 1 + η ≠ 0 := one_add_ne (by linarith)
  have e : (1 + η)⁻¹ - (1 - η) * (1 + η * η) = η ^ 4 / (1 + η) := by field_simp; ring
  have n1 : 1 - (E : ℝ) / 2 ^ 28 ≤ ‖1 + η‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-η); rw [sub_neg_eq_add, norm_neg, norm_one] at this; linarith
  have h2 : ‖(1 + η)⁻¹ - (1 - η) * (1 + η * η)‖ ≤ ((E : ℝ) / 2 ^ 28) ^ 4 / (1 - (E : ℝ) / 2 ^ 28) := by
    rw [e, norm_div, norm_pow]
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) he 4) (by linarith) n1
  exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (ts_ge hE)

/-! ## scalars -/

/-- an upper bound of `|x + i y|` from `|x|`, `|y|`: `(16 max + 7 min) / 16`, rounded up -/
def mdl (u v : ℕ) : ℕ := Nat.succ (Nat.shiftRight (Nat.add (Nat.add (Nat.mul (nat_lit 16) v) (Nat.mul (nat_lit 7) u)) (Nat.mul (nat_lit 9) (Nat.sub u v))) (nat_lit 4))

theorem mdl_ge (x y : ℤ) : x ^ 2 + y ^ 2 ≤ ((mdl x.natAbs y.natAbs : ℕ) : ℤ) ^ 2 := by
  have h := mx_ge x y
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = 16 * y.natAbs + 7 * x.natAbs + 9 * (x.natAbs - y.natAbs) := ⟨_, rfl⟩
  rw [← ht] at h
  have h1 : t ≤ 16 * mdl x.natAbs y.natAbs := by
    have : mdl x.natAbs y.natAbs = t / 16 + 1 := by
      show Nat.shiftRight (16 * y.natAbs + 7 * x.natAbs + 9 * (x.natAbs - y.natAbs)) 4 + 1 = _
      rw [← ht]; congr 1; exact Nat.shiftRight_eq_div_pow _ _
    rw [this]; omega
  have h2 : (t : ℝ) ≤ 16 * (mdl x.natAbs y.natAbs : ℝ) := by exact_mod_cast h1
  have h3 : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ (mdl x.natAbs y.natAbs : ℝ) := by linarith
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  have h5 : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  rw [h5] at h4
  exact_mod_cast h4

theorem mdl_sc {c1 c2 H n : ℕ} {x y : ℤ} (h1 : (c1 : ℤ) = H + x) (h2 : (c2 : ℤ) = H + y) (hn : Nat.add (adf c1 H) (adf c2 H) ≤ n) :
    mdl (adf c1 H) (adf c2 H) ≤ n + 1 ∧ x ^ 2 + y ^ 2 ≤ ((mdl (adf c1 H) (adf c2 H) : ℕ) : ℤ) ^ 2 := by
  constructor
  · have hn' : adf c1 H + adf c2 H ≤ n := hn
    have : mdl (adf c1 H) (adf c2 H) = (16 * adf c2 H + 7 * adf c1 H + 9 * (adf c1 H - adf c2 H)) / 16 + 1 := by
      show Nat.shiftRight (16 * adf c2 H + 7 * adf c1 H + 9 * (adf c1 H - adf c2 H)) 4 + 1 = _
      congr 1; exact Nat.shiftRight_eq_div_pow _ _
    rw [this]; omega
  · rw [adf_eq h1, adf_eq h2]; exact mdl_ge x y

/-- a number near `2^s / z` for `z = (za - 2^39) + i (zb - 2^39)`, offset `2^37`: `dd = |z|^2` -/
def rcd (za zb : ℕ) : ℕ := Nat.add (Nat.mul (adf za (nat_lit 549755813888)) (adf za (nat_lit 549755813888))) (Nat.mul (adf zb (nat_lit 549755813888)) (adf zb (nat_lit 549755813888)))
def rch (dd : ℕ) : ℕ := Nat.div (nat_lit 0x2000000000000000000000) dd
def rc1 (za dd : ℕ) : ℕ := Nat.sub (Nat.add (nat_lit 137438953472) (Nat.div (Nat.shiftLeft za (nat_lit 46)) dd)) (rch dd)
def rc2 (zb dd : ℕ) : ℕ := Nat.sub (Nat.add (nat_lit 137438953472) (rch dd)) (Nat.div (Nat.shiftLeft zb (nat_lit 46)) dd)
/-- modulus of the scalar `(l1 - 2^37) + i (l2 - 2^37)` -/
def rcn (l1 l2 : ℕ) : ℕ := mdl (adf l1 (nat_lit 137438953472)) (adf l2 (nat_lit 137438953472))

theorem rc_sc {l1 l2 : ℕ} (h : rcn l1 l2 ≤ 137438953472) :
    ∃ x y : ℤ, (l1 : ℤ) = ((137438953472 : ℕ) : ℤ) + x ∧ (l2 : ℤ) = ((137438953472 : ℕ) : ℤ) + y ∧ l1 ≤ 2 ^ 64 ∧ l2 ≤ 2 ^ 64 ∧ x ^ 2 + y ^ 2 ≤ ((rcn l1 l2 : ℕ) : ℤ) ^ 2 := by
  obtain ⟨x, hx⟩ : ∃ x : ℤ, x = (l1 : ℤ) - ((137438953472 : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℤ, y = (l2 : ℤ) - ((137438953472 : ℕ) : ℤ) := ⟨_, rfl⟩
  have e1 : (l1 : ℤ) = ((137438953472 : ℕ) : ℤ) + x := by rw [hx]; ring
  have e2 : (l2 : ℤ) = ((137438953472 : ℕ) : ℤ) + y := by rw [hy]; ring
  have hs : x ^ 2 + y ^ 2 ≤ ((rcn l1 l2 : ℕ) : ℤ) ^ 2 := by
    unfold rcn; rw [adf_eq e1, adf_eq e2]; exact mdl_ge x y
  have hn : ((rcn l1 l2 : ℕ) : ℤ) ≤ 137438953472 := by exact_mod_cast h
  have hn0 : (0 : ℤ) ≤ ((rcn l1 l2 : ℕ) : ℤ) := Nat.cast_nonneg _
  have sx : |x| ≤ 137438953472 := (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg y]) hn0).trans hn
  have sy : |y| ≤ 137438953472 := (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x]) hn0).trans hn
  refine ⟨x, y, e1, e2, ?_, ?_, hs⟩
  · have := (abs_le.mp sx).2; push_cast at e1; have : (l1 : ℤ) ≤ ((2 ^ 64 : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  · have := (abs_le.mp sy).2; push_cast at e2; have : (l2 : ℤ) ≤ ((2 ^ 64 : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this

/-- a scalar cut to fewer bits -/
theorem kap_sh {c H3 E : ℕ} {x : ℤ} (h : (c : ℤ) = H3 + x) (hH : 2 ^ E ∣ H3 * 16) :
    ∃ x' : ℤ, ((Nat.shiftRight (Nat.mul c (nat_lit 16)) E : ℕ) : ℤ) = ((Nat.shiftRight (Nat.mul H3 (nat_lit 16)) E : ℕ) : ℤ) + x' ∧ 0 ≤ 16 * x - x' * 2 ^ E ∧ 16 * x - x' * 2 ^ E < 2 ^ E := by
  obtain ⟨H', hH'⟩ := hH
  have hp : (0 : ℕ) < 2 ^ E := by positivity
  have e1 : Nat.shiftRight (Nat.mul H3 (nat_lit 16)) E = H' := by
    show (H3 * 16) >>> E = _
    rw [Nat.shiftRight_eq_div_pow, hH', Nat.mul_div_cancel_left _ hp]
  have e2 : Nat.shiftRight (Nat.mul c (nat_lit 16)) E = c * 16 / 2 ^ E := Nat.shiftRight_eq_div_pow _ _
  have d1 := Nat.div_add_mod (c * 16) (2 ^ E)
  have d2 := Nat.mod_lt (c * 16) hp
  rw [e2]
  generalize c * 16 / 2 ^ E = k at d1 e2 ⊢
  generalize c * 16 % 2 ^ E = r at d1 d2
  have h1 : (2 : ℤ) ^ E * k + r = c * 16 := by exact_mod_cast d1
  have h2 : (r : ℤ) < 2 ^ E := by exact_mod_cast d2
  have h3 : (0 : ℤ) ≤ r := Nat.cast_nonneg _
  have h4 : (H3 : ℤ) * 16 = 2 ^ E * H' := by exact_mod_cast hH'
  have h5 : 16 * x - ((k : ℤ) - H') * 2 ^ E = r := by linear_combination (-16) * h - h1 - h4
  refine ⟨(k : ℤ) - H', by rw [e1]; ring, ?_, ?_⟩
  · rw [h5]; exact h3
  · rw [h5]; exact h2

/-- the error of a cut scalar -/
theorem kap_err {x y x' y' : ℤ} {E : ℕ} (h1 : 0 ≤ 16 * x - x' * 2 ^ E) (h2 : 16 * x - x' * 2 ^ E < 2 ^ E) (h3 : 0 ≤ 16 * y - y' * 2 ^ E) (h4 : 16 * y - y' * 2 ^ E < 2 ^ E) {Y : ℂ} (hY : ‖Y‖ ≤ 640) :
    ‖((x : ℂ) + (y : ℂ) * Complex.I) / 2 ^ 24 / 2 ^ E * Y - ((x' : ℂ) + (y' : ℂ) * Complex.I) * (Y / 2 ^ 28)‖ * 2 ^ 28 ≤ ((2048 : ℕ) : ℝ) := by
  have hp : (0 : ℝ) < 2 ^ E := by positivity
  have hpc : ((2 : ℂ) ^ E) ≠ 0 := pow_ne_zero _ two_ne_zero
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = 16 * x - x' * 2 ^ E := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, b = 16 * y - y' * 2 ^ E := ⟨_, rfl⟩
  rw [← ha] at h1 h2
  rw [← hb] at h3 h4
  have e : ((x : ℂ) + (y : ℂ) * Complex.I) / 2 ^ 24 / 2 ^ E * Y - ((x' : ℂ) + (y' : ℂ) * Complex.I) * (Y / 2 ^ 28) = ((a : ℂ) + (b : ℂ) * Complex.I) / 2 ^ E * Y / 2 ^ 28 := by
    rw [ha, hb]; push_cast; field_simp; ring
  have n1 : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ≤ 2 * 2 ^ E := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_intCast]
    have a1 : |(a : ℝ)| ≤ 2 ^ E := by rw [abs_of_nonneg (by exact_mod_cast h1)]; exact_mod_cast h2.le
    have b1 : |(b : ℝ)| ≤ 2 ^ E := by rw [abs_of_nonneg (by exact_mod_cast h3)]; exact_mod_cast h4.le
    linarith
  have t2 : ∀ n : ℕ, ‖(2 : ℂ) ^ n‖ = 2 ^ n := fun n => by rw [norm_pow]; norm_num
  rw [e, norm_div, norm_mul, norm_div, t2, t2, div_mul_cancel₀ _ (by positivity : (2 : ℝ) ^ 28 ≠ 0)]
  have h5 : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ / 2 ^ E ≤ 2 := by rw [div_le_iff₀ hp]; exact n1
  calc _ ≤ 2 * (640 : ℝ) := mul_le_mul h5 hY (norm_nonneg _) (by norm_num)
    _ ≤ _ := by norm_num

/-- **the size of a number from the window** -/
theorem Rg.win_norm {y : Ly} {μ : ℕ → ℂ} (h : Mo y μ) {j q a b M : ℕ} {z : ℂ} (r : Rg y μ j q a b M z) {WM : ℕ} (hWM : WM = nd (2 ^ y.W) (y.D + 2) (fun _ => 2 ^ y.W - 2 ^ y.k)) (hk : y.k ≤ y.W)
    (hu : j * 2 ^ y.u ≤ 2 ^ y.W) (w : Nat.land M WM = 0) : ‖z‖ * 2 ^ q ≤ (((y.D + 2) * 2 ^ y.k : ℕ) : ℝ) := by
  obtain ⟨⟨f, g, m, s0, s1, s2, s3, s4, s5, s6⟩, ha, hb⟩ := r
  have w1 := win_eq (W := y.W) (n := y.D + 2) hk hWM (m := m) (fun d hd => (s4 d hd).trans_le hu) (by rw [← s3]; exact w)
  have v := (val_le h (cx f g)).trans (sum_le_sum fun i hi => (s5 i (Nat.lt_succ_iff.mp (mem_range.mp hi))).trans (show (m i : ℝ) ≤ ((2 ^ y.k : ℕ) : ℝ) by exact_mod_cast (w1 i (by have := mem_range.mp hi; omega)).le))
  rw [sum_const, card_range, nsmul_eq_mul] at v
  have n2 : ‖z * 2 ^ q‖ = ‖z‖ * 2 ^ q := by rw [norm_mul, norm_pow]; norm_num
  have m1 : (m (y.D + 1) : ℝ) ≤ ((2 ^ y.k : ℕ) : ℝ) := by exact_mod_cast (w1 (y.D + 1) (by omega)).le
  have e1 : z * 2 ^ q = val y μ (cx f g) + (z * 2 ^ q - val y μ (cx f g)) := by ring
  rw [← n2, e1]
  refine (norm_add_le _ _).trans ((add_le_add v (s6.trans m1)).trans (le_of_eq ?_))
  push_cast; ring

/-! ## the crude Hoelder test with `m5` -/

def cub (x : ℕ) : ℕ := Nat.mul (Nat.mul x x) x
/-- left side in units `2^-184`; `S0, K0, M0, P0` lower bounds in units `2^-20`, `a` lower bound of `m5` in units `2^-72` -/
def hoL (S0 K0 M0 P0 a : ℕ) : ℕ := Nat.add (Nat.add (Nat.shiftLeft S0 (nat_lit 164)) (Nat.shiftLeft (Nat.mul (Nat.mul K0 M0) a) (nat_lit 72))) (Nat.shiftLeft (Nat.mul P0 (Nat.mul a a)) (nat_lit 20))
/-- right side in units `2^-224`; `b` upper bound of `m5`, `v` upper bound of `V` in units `2^-132` -/
def hoR (K1 M1 b v : ℕ) : ℕ := Nat.mul (Nat.add (Nat.shiftLeft M1 (nat_lit 72)) (Nat.mul K1 b)) v
def hoB (S0 K0 K1 M0 M1 P0 a b v : ℕ) : Bool := Nat.ble (Nat.succ (Nat.shiftLeft (hoR K1 M1 b v) (nat_lit 328))) (cub (hoL S0 K0 M0 P0 a))

/-- the Hoelder inequality of a datum, multiplied with `m5^6` -/
def HoelB (S K M P m V : ℝ) : Prop := (S + K * M * m + P * m ^ 2) ^ 3 ≤ (M + K * m) * V

/-- the test with letters for the powers of 2 -/
theorem hoB_core {S0 K0 K1 M0 M1 P0 a b v S K M P m V u w z T : ℝ} (hu : 0 < u) (hw : 0 < w) (hz : 0 < z) (hT0 : 0 < T) (hT : T * (u * w * z) = (u ^ 2 * w ^ 2) ^ 3) (s0 : 0 ≤ S0) (k0 : 0 ≤ K0) (m0 : 0 ≤ M0) (p0 : 0 ≤ P0) (a0 : 0 ≤ a)
    (hS : S0 ≤ S * u) (hK0 : K0 ≤ K * u) (hK1 : K * u ≤ K1) (hM0 : M0 ≤ M * u) (hM1 : M * u ≤ M1) (hP : P0 ≤ P * u) (ha : a ≤ m * w) (hb : m * w ≤ b) (hV : 0 ≤ V) (hv : V * z ≤ v) (hH : HoelB S K M P m V) :
    (S0 * (u * w ^ 2) + K0 * M0 * a * w + P0 * (a * a) * u) ^ 3 ≤ (M1 * w + K1 * b) * v * T := by
  unfold HoelB at hH
  have hm : 0 ≤ m := nonneg_of_mul_nonneg_left (a0.trans ha) hw
  have hKn : 0 ≤ K := nonneg_of_mul_nonneg_left (k0.trans hK0) hu
  have hMn : 0 ≤ M := nonneg_of_mul_nonneg_left (m0.trans hM0) hu
  have hPn : 0 ≤ P := nonneg_of_mul_nonneg_left (p0.trans hP) hu
  have b0 : 0 ≤ b := (mul_nonneg hm hw.le).trans hb
  have hl : S0 * (u * w ^ 2) + K0 * M0 * a * w + P0 * (a * a) * u ≤ (S + K * M * m + P * m ^ 2) * (u ^ 2 * w ^ 2) := by
    have t1 : S0 * (u * w ^ 2) ≤ S * u * (u * w ^ 2) := mul_le_mul_of_nonneg_right hS (by positivity)
    have t2 : K0 * M0 * a ≤ (K * u) * (M * u) * (m * w) := mul_le_mul (mul_le_mul hK0 hM0 m0 (by positivity)) ha a0 (by positivity)
    have t3 : P0 * (a * a) ≤ (P * u) * ((m * w) * (m * w)) := mul_le_mul hP (mul_le_mul ha ha a0 (by positivity)) (by positivity) (by positivity)
    calc _ ≤ S * u * (u * w ^ 2) + (K * u) * (M * u) * (m * w) * w + (P * u) * ((m * w) * (m * w)) * u := add_le_add (add_le_add t1 (mul_le_mul_of_nonneg_right t2 hw.le)) (mul_le_mul_of_nonneg_right t3 hu.le)
      _ = _ := by ring
  have hr : (M + K * m) * V * (u * w * z) ≤ (M1 * w + K1 * b) * v := by
    have t1 : M * u * w + (K * u) * (m * w) ≤ M1 * w + K1 * b := add_le_add (mul_le_mul_of_nonneg_right hM1 hw.le) (mul_le_mul hK1 hb (by positivity) ((mul_nonneg hKn hu.le).trans hK1))
    calc _ = (M * u * w + (K * u) * (m * w)) * (V * z) := by ring
      _ ≤ _ := mul_le_mul t1 hv (by positivity) ((by positivity : 0 ≤ M * u * w + (K * u) * (m * w)).trans t1)
  calc _ ≤ ((S + K * M * m + P * m ^ 2) * (u ^ 2 * w ^ 2)) ^ 3 := pow_le_pow_left₀ (by positivity) hl 3
    _ = (S + K * M * m + P * m ^ 2) ^ 3 * (u ^ 2 * w ^ 2) ^ 3 := by ring
    _ ≤ (M + K * m) * V * (u ^ 2 * w ^ 2) ^ 3 := mul_le_mul_of_nonneg_right hH (by positivity)
    _ = (M + K * m) * V * (u * w * z) * T := by rw [← hT]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hr hT0.le

theorem hoL_eq (S0 K0 M0 P0 a : ℕ) : hoL S0 K0 M0 P0 a = S0 * 2 ^ 164 + K0 * M0 * a * 2 ^ 72 + P0 * (a * a) * 2 ^ 20 := by
  show Nat.shiftLeft S0 164 + Nat.shiftLeft (K0 * M0 * a) 72 + Nat.shiftLeft (P0 * (a * a)) 20 = _
  have e : ∀ x n : ℕ, Nat.shiftLeft x n = x * 2 ^ n := fun x n => Nat.shiftLeft_eq _ _
  rw [e, e, e]
theorem hoR_eq (K1 M1 b v : ℕ) : hoR K1 M1 b v = (M1 * 2 ^ 72 + K1 * b) * v := by
  show (Nat.shiftLeft M1 72 + K1 * b) * v = _
  have e : ∀ x n : ℕ, Nat.shiftLeft x n = x * 2 ^ n := fun x n => Nat.shiftLeft_eq _ _
  rw [e]
theorem hoB_lt {S0 K0 K1 M0 M1 P0 a b v : ℕ} (h : hoB S0 K0 K1 M0 M1 P0 a b v = true) : hoR K1 M1 b v * 2 ^ 328 < hoL S0 K0 M0 P0 a ^ 3 := by
  have h1 := Nat.le_of_ble_eq_true h
  have e : ∀ x n : ℕ, Nat.shiftLeft x n = x * 2 ^ n := fun x n => Nat.shiftLeft_eq _ _
  rw [e] at h1
  have e2 : cub (hoL S0 K0 M0 P0 a) = hoL S0 K0 M0 P0 a ^ 3 := by show hoL S0 K0 M0 P0 a * hoL S0 K0 M0 P0 a * hoL S0 K0 M0 P0 a = _; ring
  rw [e2] at h1
  exact h1

theorem hoB_ok {S0 K0 K1 M0 M1 P0 a b v : ℕ} (h : hoB S0 K0 K1 M0 M1 P0 a b v = true) {S K M P m V : ℝ} (hS : (S0 : ℝ) ≤ S * 2 ^ 20) (hK0 : (K0 : ℝ) ≤ K * 2 ^ 20) (hK1 : K * 2 ^ 20 ≤ K1)
    (hM0 : (M0 : ℝ) ≤ M * 2 ^ 20) (hM1 : M * 2 ^ 20 ≤ M1) (hP : (P0 : ℝ) ≤ P * 2 ^ 20) (ha : (a : ℝ) ≤ m * 2 ^ 72) (hb : m * 2 ^ 72 ≤ b) (hV : 0 ≤ V) (hv : V * 2 ^ 132 ≤ v) : ¬ HoelB S K M P m V := by
  intro hH
  have h1 := hoB_lt h
  rw [hoL_eq, hoR_eq] at h1
  have p : ∀ n : ℕ, (0 : ℝ) < 2 ^ n := fun n => by positivity
  have key := hoB_core (T := 2 ^ 328) (p 20) (p 72) (p 132) (p 328) (by rw [← pow_add, ← pow_add, ← pow_add, ← pow_mul, ← pow_mul, ← pow_add, ← pow_mul]) (Nat.cast_nonneg S0) (Nat.cast_nonneg K0) (Nat.cast_nonneg M0) (Nat.cast_nonneg P0) (Nat.cast_nonneg a) hS hK0 hK1 hM0 hM1 hP ha hb hV hv hH
  have e1 : (2 : ℝ) ^ 20 * (2 ^ 72) ^ 2 = 2 ^ 164 := by rw [← pow_mul, ← pow_add]
  rw [e1] at key
  have h2 : (((M1 * 2 ^ 72 + K1 * b) * v * 2 ^ 328 : ℕ) : ℝ) < (((S0 * 2 ^ 164 + K0 * M0 * a * 2 ^ 72 + P0 * (a * a) * 2 ^ 20) ^ 3 : ℕ) : ℝ) := Nat.cast_lt.mpr h1
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at h2
  exact absurd key (not_le.mpr h2)

end PT
#print axioms PT.iv_slack
#print axioms PT.rc_sc
#print axioms PT.kap_err
#print axioms PT.Rg.win_norm
#print axioms PT.hoB_ok

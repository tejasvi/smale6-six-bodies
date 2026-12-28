import K40W.WsV1
import K40W.FilV1
import K40W.CovV3

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# `K40W.RootV1` (k40Leaf1, 2026-12-23): four conditions that hold EVERY solution, without a check or data of a cell

With `a = x^3 / w2^2`, `b = y^3 / w3^2` (`x = ξ^2`, `y = η^2`) the row `C` is `1 + a + b = 0`, so `Re a >= -1/2` or `Re b >= -1/2`.
* type A, `Re (1 + a) >= 1/2`: `w3 = e i η^3 sg` with `sg^2 (1 + a) = 1`, so `|sg^2 - 1| <= 1`, and `Re sg >= 0` for one sign `e`; then `sg` lies in the disc with centre and radius `91 / 128`;
* type B the same with `w2 = e i ξ^3 sg`.
* `cndA e`, `cndB e`: the conditions on `w2`; **`root_cover`**: every solution of the rows satisfies one of `rtP 0 .. rtP 3`;
* `rtF`: the program for the register: start with the disc, `n` steps in the small weight, the sign of the root from `Re sg >= 0`; **`rtF_rg`** : `RgOk` (for boxes where the start allows the first inverse; it may be coarse, `invA`, `isqA`);
* **`cellN_of_root`**: the four conditions closed on the box `(n, i, n, j, n, k)` give `CellN`.
-/

namespace K40W

open K40F K40COV PT PT.L35 K40W.Flt RGC.K40B.Curve

/-- type A: `w3 = e i η^3 sg` -/
def cndA (b2 b3 e : Bool) : Cnd := fun _ η s w2 => ∃ sg : ℂ, ‖sg ^ 2 - 1‖ ≤ 1 ∧ 0 ≤ sg.re ∧ kapP s ^ 2 + Kc b2 s * w2 + Kc b3 s * (sgn e * (Complex.I * (η : ℂ) ^ 3) * sg) = 0
/-- type B: `w2 = e i ξ^3 sg` -/
def cndB (e : Bool) : Cnd := fun ξ _ _ w2 => ∃ sg : ℂ, ‖sg ^ 2 - 1‖ ≤ 1 ∧ 0 ≤ sg.re ∧ w2 = sgn e * (Complex.I * (ξ : ℂ) ^ 3) * sg
/-- the four conditions -/
def rtP (b2 b3 : Bool) : Fin 4 → Cnd := ![cndA b2 b3 true, cndA b2 b3 false, cndB true, cndB false]

/-- the root of a number with real part at least 1/2 -/
theorem sg_exists {z S : ℂ} (h : S ^ 2 * z = 1) (hz : 1 / 2 ≤ z.re) : ∃ (e : Bool) (sg : ℂ), ‖sg ^ 2 - 1‖ ≤ 1 ∧ 0 ≤ sg.re ∧ S = sgn e * sg := by
  have nz : z ≠ 0 := fun h0 => by rw [h0] at hz; norm_num at hz
  have key : ‖S ^ 2 - 1‖ ≤ 1 := by
    have e : S ^ 2 - 1 = (1 - z) / z := by rw [eq_div_iff nz]; linear_combination h
    rw [e, norm_div, div_le_one (norm_pos_iff.mpr nz)]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    nlinarith
  rcases le_total 0 S.re with c | c
  · exact ⟨true, S, key, c, by simp [sgn]⟩
  · exact ⟨false, -S, by rw [neg_sq]; exact key, by rw [Complex.neg_re]; linarith, by simp [sgn]⟩

/-- **every solution satisfies one of the four conditions** -/
theorem root_cover {b2 b3 : Bool} {ξ η s : ℝ} {w2 w3 : ℂ} (hξ : 0 < ξ) (hη : 0 < η) (n2 : w2 ≠ 0) (n3 : w3 ≠ 0) (hL : RowL (kapP s ^ 2) (Kc b2 s) (Kc b3 s) w2 w3)
    (hC : RowC ((ξ ^ 2 : ℝ) : ℂ) ((η ^ 2 : ℝ) : ℂ) w2 w3) : ∃ q : Fin 4, rtP b2 b3 q ξ η s w2 := by
  unfold RowL at hL
  unfold RowC at hC
  have x0 : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ.ne'
  have y0 : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
  have I2 := Complex.I_sq
  have I0 := Complex.I_ne_zero
  push_cast at hC
  obtain ⟨a, ha⟩ : ∃ a, a = ((ξ : ℂ) ^ 2) ^ 3 / w2 ^ 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ((η : ℂ) ^ 2) ^ 3 / w3 ^ 2 := ⟨_, rfl⟩
  have ha' : a * w2 ^ 2 = ((ξ : ℂ) ^ 2) ^ 3 := by rw [ha]; field_simp
  have hb' : b * w3 ^ 2 = ((η : ℂ) ^ 2) ^ 3 := by rw [hb]; field_simp
  have hs : 1 + a + b = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero (pow_ne_zero 2 n2) (pow_ne_zero 2 n3))
    linear_combination hC + w3 ^ 2 * ha' + w2 ^ 2 * hb'
  have hr := congrArg Complex.re hs
  rw [Complex.add_re, Complex.add_re, Complex.one_re, Complex.zero_re] at hr
  rcases le_total (-(1 / 2)) a.re with c | c
  · -- type A
    obtain ⟨S, hS⟩ : ∃ S, S = w3 / (Complex.I * (η : ℂ) ^ 3) := ⟨_, rfl⟩
    have hS' : Complex.I * (η : ℂ) ^ 3 * S = w3 := by rw [hS]; field_simp
    have h1 : S ^ 2 * (1 + a) = 1 := by
      refine mul_left_cancel₀ (pow_ne_zero 6 y0) ?_
      have e : (1 + a) = -b := by linear_combination hs
      rw [e]
      have : w3 ^ 2 = -((η : ℂ) ^ 6 * S ^ 2) := by rw [← hS']; linear_combination ((η : ℂ) ^ 6 * S ^ 2) * I2
      rw [this] at hb'
      linear_combination hb'
    obtain ⟨e, sg, k1, k2, k3⟩ := sg_exists h1 (by rw [Complex.add_re, Complex.one_re]; linarith)
    have w : kapP s ^ 2 + Kc b2 s * w2 + Kc b3 s * (sgn e * (Complex.I * (η : ℂ) ^ 3) * sg) = 0 := by
      have : sgn e * (Complex.I * (η : ℂ) ^ 3) * sg = w3 := by rw [← hS', k3]; ring
      rw [this]; linear_combination hL
    cases e
    · exact ⟨1, sg, k1, k2, w⟩
    · exact ⟨0, sg, k1, k2, w⟩
  · -- type B
    obtain ⟨S, hS⟩ : ∃ S, S = w2 / (Complex.I * (ξ : ℂ) ^ 3) := ⟨_, rfl⟩
    have hS' : Complex.I * (ξ : ℂ) ^ 3 * S = w2 := by rw [hS]; field_simp
    have h1 : S ^ 2 * (1 + b) = 1 := by
      refine mul_left_cancel₀ (pow_ne_zero 6 x0) ?_
      have e : (1 + b) = -a := by linear_combination hs
      rw [e]
      have : w2 ^ 2 = -((ξ : ℂ) ^ 6 * S ^ 2) := by rw [← hS']; linear_combination ((ξ : ℂ) ^ 6 * S ^ 2) * I2
      rw [this] at ha'
      linear_combination ha'
    obtain ⟨e, sg, k1, k2, k3⟩ := sg_exists h1 (by rw [Complex.add_re, Complex.one_re]; linarith)
    have w : w2 = sgn e * (Complex.I * (ξ : ℂ) ^ 3) * sg := by rw [← hS', k3]; ring
    cases e
    · exact ⟨3, sg, k1, k2, w⟩
    · exact ⟨2, sg, k1, k2, w⟩

/-- the disc that holds `sg` -/
theorem sg_disc {sg : ℂ} (h : ‖sg ^ 2 - 1‖ ≤ 1) (h0 : 0 ≤ sg.re) : ‖sg - 91 / 128‖ ≤ 91 / 128 := by
  obtain ⟨p, q⟩ := sg
  have h1 : ‖(⟨p, q⟩ : ℂ) ^ 2 - 1‖ ^ 2 ≤ 1 := by have := pow_le_pow_left₀ (norm_nonneg _) h 2; rwa [one_pow] at this
  rw [Complex.sq_norm, Complex.normSq_apply] at h1
  simp only [pow_two, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im] at h1
  have hp : 0 ≤ p := h0
  have h2 : (p ^ 2 + q ^ 2) ^ 2 ≤ (91 / 64 * p) ^ 2 := by nlinarith [sq_nonneg p, sq_nonneg q]
  have h3 : p ^ 2 + q ^ 2 ≤ 91 / 64 * p := le_of_sq_le_sq h2 (by positivity)
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [Complex.sq_norm, Complex.normSq_apply]
  have e1 : ((⟨p, q⟩ : ℂ) - 91 / 128).re = p - 91 / 128 := by
    rw [Complex.sub_re]; norm_num [Complex.div_re, Complex.normSq_apply]
  have e2 : ((⟨p, q⟩ : ℂ) - 91 / 128).im = q := by
    rw [Complex.sub_im]; norm_num [Complex.div_im, Complex.normSq_apply]
  rw [e1, e2]
  nlinarith

/-! ## the program -/

namespace Flt

variable {A : Type}

/-- the real part is positive, is negative, on the whole node -/
def poT (x : FR) : Bool := Nat.blt (Nat.add (nat_lit 0x800000000000000000000) (rSR x)) (Nat.mul (nat_lit 16) (L35.lo (br x.a (nat_lit 0))))
def nsT (x : FR) : Bool := Nat.blt (uVr x) (nat_lit 0x800000000000000000000)

theorem poT_ok {μ : ℕ → ℂ} (h : Mo L35.y μ) (hpr : ∀ s, pr s = true → (μ s).im = 0) {x : FR} {z : ℂ} (hx : Rg L35.y μ 1 x.q x.a x.b x.m z) (ht : poT x = true) : 0 < z.re := by
  obtain ⟨f0, g0, e1, -, -, -, e5⟩ := L35.sgn h hpr hx (by norm_num)
  have h1 : (nat_lit 0x800000000000000000000) + rSR x < 16 * L35.lo (br x.a (nat_lit 0)) := by
    have : Nat.blt ((nat_lit 0x800000000000000000000) + rSR x) (16 * L35.lo (br x.a (nat_lit 0))) = true := ht
    rwa [Nat.blt_eq] at this
  have h2 : ((nat_lit 0x800000000000000000000 : ℕ) : ℤ) + (rSR x : ℤ) < 16 * (f0 + 2 ^ 79) := by rw [← e1]; exact_mod_cast h1
  have h3 : ((rSR x : ℕ) : ℝ) < 16 * (f0 : ℝ) := by
    have : ((rSR x : ℕ) : ℤ) < 16 * f0 := by norm_num at h2; omega
    exact_mod_cast this
  have h4 := abs_le.mp (le_refl |z.re * 2 ^ x.q - f0|)
  have p : (0 : ℝ) < 2 ^ x.q := by positivity
  have e5' : 16 * |z.re * 2 ^ x.q - f0| ≤ ((rSR x : ℕ) : ℝ) := e5
  have : 0 < z.re * 2 ^ x.q := by linarith [h4.1]
  exact (mul_pos_iff_of_pos_right p).mp this

theorem nsT_ok {μ : ℕ → ℂ} (h : Mo L35.y μ) (hpr : ∀ s, pr s = true → (μ s).im = 0) {x : FR} {z : ℂ} (hx : Rg L35.y μ 1 x.q x.a x.b x.m z) (ht : nsT x = true) : z.re < 0 := by
  obtain ⟨f0, g0, e1, -, -, -, e5⟩ := L35.sgn h hpr hx (by norm_num)
  have up := re_up (B := 2 ^ 79) e5 (by rw [e1]; push_cast; ring)
  have h1 : uVr x < (nat_lit 0x800000000000000000000) := by
    have : Nat.blt (uVr x) (nat_lit 0x800000000000000000000) = true := ht
    rwa [Nat.blt_eq] at this
  have h2 : ((uVr x : ℕ) : ℝ) < 16 * ((2 ^ 79 : ℕ) : ℝ) := by
    have : ((uVr x : ℕ) : ℝ) < ((nat_lit 0x800000000000000000000 : ℕ) : ℝ) := by exact_mod_cast h1
    norm_num at this ⊢; linarith
  have p : (0 : ℝ) < 2 ^ x.q := by positivity
  have up' : 16 * (z.re * 2 ^ x.q) ≤ ((uVr x : ℕ) : ℝ) - 16 * ((2 ^ 79 : ℕ) : ℝ) := up
  have : z.re * 2 ^ x.q < 0 := by linarith
  exact neg_of_mul_neg_left this p.le

/-- slack of a constant `l` for a number `l u`, `|u - 1| <= E / (1 - E)`, `E = T / 2^q` -/
def slD (l e : FR) : ℕ := Nat.add (Nat.div (Nat.mul (tm l.m) (tm e.m)) (Nat.sub (Nat.shiftLeft 1 e.q) (tm e.m))) 1

/-- inverse, sharp if the variation is at most 1/4, coarse (a constant with a rest) up to 3/4 -/
def invA (x : FR) (k : FR → Option A) : Option A :=
  lamI x fun l => mulF l x fun g => subF g oneF fun e => bsel (Nat.ble (Nat.mul 4 (tm e.m)) (Nat.shiftLeft 1 e.q)) (pinvF e fun u => mulF l u k) (onlyIf (Nat.ble (Nat.mul 4 (tm e.m)) (Nat.mul 3 (Nat.shiftLeft 1 e.q))) (slkF l (slD l e) k))
/-- inverse square root, the same -/
def isqA (x : FR) (k : FR → Option A) : Option A :=
  lamS x fun l => mulF l l fun l2 => mulF l2 x fun g => subF g oneF fun e => bsel (Nat.ble (Nat.mul 4 (tm e.m)) (Nat.shiftLeft 1 e.q)) (pisqF e fun u => mulF l u k) (onlyIf (Nat.ble (Nat.mul 4 (tm e.m)) (Nat.mul 3 (Nat.shiftLeft 1 e.q))) (slkF l (slD l e) k))

/-- the coarse bound -/
theorem slD_ok {μ : ℕ → ℂ} (hμ : Mo L35.y μ) {l e : FR} {lam η u : ℂ} (hl : Rg L35.y μ 1 l.q l.a l.b l.m lam) (he : Rg L35.y μ 1 e.q e.a e.b e.m η) (hc : Nat.ble (Nat.mul 4 (tm e.m)) (Nat.mul 3 (Nat.shiftLeft 1 e.q)) = true)
    (hu : ‖u - 1‖ * ‖1 + η‖ ≤ ‖η‖) : 1 + η ≠ 0 ∧ ‖lam * u - lam‖ * 2 ^ l.q ≤ ((slD l e : ℕ) : ℝ) := by
  have t1 := L35.tot hμ hl (by norm_num)
  have t2 := L35.tot hμ he (by norm_num)
  obtain ⟨T, hT⟩ : ∃ T, T = tm e.m := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = tm l.m := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = 2 ^ e.q := ⟨_, rfl⟩
  have hc' : 4 * T ≤ 3 * Q := by
    have := Nat.le_of_ble_eq_true hc
    rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, one_mul, ← hT, ← hQ] at this
    exact this
  have Q0 : 0 < Q := by rw [hQ]; positivity
  have qr : ((Q : ℕ) : ℝ) = 2 ^ e.q := by rw [hQ]; push_cast; rfl
  rw [← hT, ← qr] at t2
  rw [← hS] at t1
  have hQr : (0 : ℝ) < Q := by exact_mod_cast Q0
  have h34 : ‖η‖ ≤ 3 / 4 := by
    have h2 : (4 : ℝ) * T ≤ 3 * Q := by exact_mod_cast hc'
    have : ‖η‖ * Q ≤ 3 / 4 * Q := by linarith
    exact le_of_mul_le_mul_right this hQr
  have hTQ : T < Q := by omega
  have h1 : (1 - ‖η‖) ≤ ‖1 + η‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-η)
    rw [norm_one, norm_neg, sub_neg_eq_add] at this; exact this
  have h1p : 0 < ‖1 + η‖ := by linarith
  refine ⟨norm_pos_iff.mp h1p, ?_⟩
  have hd : ((Q : ℝ) - T) ≤ ‖1 + η‖ * Q := by
    have : ((Q : ℝ) - T) ≤ (1 - ‖η‖) * Q := by linarith
    exact this.trans (mul_le_mul_of_nonneg_right h1 hQr.le)
  have hdp : (0 : ℝ) < (Q : ℝ) - T := by have : (T : ℝ) < Q := by exact_mod_cast hTQ
                                         linarith
  have h5 : ‖u - 1‖ * ((Q : ℝ) - T) ≤ T := by
    calc ‖u - 1‖ * ((Q : ℝ) - T) ≤ ‖u - 1‖ * (‖1 + η‖ * Q) := mul_le_mul_of_nonneg_left hd (norm_nonneg _)
      _ = ‖u - 1‖ * ‖1 + η‖ * Q := by ring
      _ ≤ ‖η‖ * Q := mul_le_mul_of_nonneg_right hu hQr.le
      _ ≤ T := t2
  have e1 : ‖lam * u - lam‖ * 2 ^ l.q = ‖lam‖ * 2 ^ l.q * ‖u - 1‖ := by
    rw [show lam * u - lam = lam * (u - 1) by ring, norm_mul]; ring
  have h6 : ‖lam * u - lam‖ * 2 ^ l.q * ((Q : ℝ) - T) ≤ S * T := by
    rw [e1]
    calc ‖lam‖ * 2 ^ l.q * ‖u - 1‖ * ((Q : ℝ) - T) = ‖lam‖ * 2 ^ l.q * (‖u - 1‖ * ((Q : ℝ) - T)) := by ring
      _ ≤ S * T := mul_le_mul t1 h5 (by positivity) (Nat.cast_nonneg _)
  have e2 : slD l e = S * T / (Q - T) + 1 := by
    unfold slD; rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, one_mul, ← hT, ← hS, ← hQ]; rfl
  have h7 : S * T < (S * T / (Q - T) + 1) * (Q - T) := by
    have := Nat.lt_div_mul_add (a := S * T) (b := Q - T) (by omega)
    rw [add_mul, one_mul]; exact this
  have h8 : ((S : ℝ) * T) < ((S * T / (Q - T) + 1 : ℕ) : ℝ) * ((Q : ℝ) - T) := by
    have : ((S * T : ℕ) : ℝ) < (((S * T / (Q - T) + 1) * (Q - T) : ℕ) : ℝ) := by exact_mod_cast h7
    rw [Nat.cast_mul, Nat.cast_mul (S * T / (Q - T) + 1), Nat.cast_sub hTQ.le] at this
    exact this
  rw [e2]
  exact le_of_mul_le_mul_right (h6.trans h8.le) hdp

theorem invA_ok {x : FR} {k : FR → Option A} {r : A} (h : invA x k = some r) : ∃ z : FR, k z = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo L35.y (μ p)) → ∀ f : P → ℂ, HolF μ x f → (∀ p, f p ≠ 0) ∧ HolF μ z (fun p => (f p)⁻¹) := by
  unfold invA at h
  obtain ⟨l, lam, h, H0⟩ := lamI_ok h
  obtain ⟨g, h, H1⟩ := mulF_ok h
  obtain ⟨e, h, H2⟩ := subF_ok h
  cases hb : Nat.ble (Nat.mul 4 (tm e.m)) (Nat.shiftLeft 1 e.q) with
  | true =>
    rw [hb, bsel_t] at h
    obtain ⟨u, h, H3⟩ := pinvF_ok h
    obtain ⟨z, hz, H4⟩ := mulF_ok h
    refine ⟨z, hz, fun μ hμ f hf => ?_⟩
    have g0 := H0 μ hμ
    have g2 := H2 μ hμ _ _ (H1 μ hμ _ _ g0 hf) (oneF_ok hμ)
    obtain ⟨ne, g3⟩ := H3 μ hμ _ g2
    have g4 := H4 μ hμ _ _ g0 g3
    have e1 (p) : 1 + (lam * f p - 1) = lam * f p := by ring
    have n1 (p) : lam * f p ≠ 0 := by rw [← e1 p]; exact ne p
    refine ⟨fun p h0 => n1 p (by rw [h0, mul_zero]), g4.congr fun p => ?_⟩
    have hl : lam ≠ 0 := fun h0 => n1 p (by rw [h0, zero_mul])
    have hf0 : f p ≠ 0 := fun h0 => n1 p (by rw [h0, mul_zero])
    show lam * (1 + (lam * f p - 1))⁻¹ = (f p)⁻¹
    rw [e1]; field_simp
  | false =>
    rw [hb, bsel_f] at h
    obtain ⟨hc, h⟩ := onlyIf_ok h
    obtain ⟨z, hz, H3⟩ := slkF_ok h
    refine ⟨z, hz, fun μ hμ f hf => ?_⟩
    have g0 := H0 μ hμ
    have g2 := H2 μ hμ _ _ (H1 μ hμ _ _ g0 hf) (oneF_ok hμ)
    have key (p) : f p ≠ 0 ∧ ‖(f p)⁻¹ - lam‖ * 2 ^ l.q ≤ ((slD l e : ℕ) : ℝ) := by
      obtain ⟨n1, b1⟩ := slD_ok (hμ p) (g0 p).1 (g2 p).1 hc (u := (1 + (lam * f p - 1))⁻¹) (by
        by_cases h0 : 1 + (lam * f p - 1) = 0
        · rw [h0, inv_zero, norm_zero, mul_zero]; exact norm_nonneg _
        · rw [← norm_mul]; refine le_of_eq ?_
          rw [← norm_neg]; congr 1; field_simp; ring)
      have e1 : 1 + (lam * f p - 1) = lam * f p := by ring
      rw [e1] at n1 b1
      have hl : lam ≠ 0 := fun h0 => n1 (by rw [h0, zero_mul])
      have hf0 : f p ≠ 0 := fun h0 => n1 (by rw [h0, mul_zero])
      have e2 : lam * (lam * f p)⁻¹ = (f p)⁻¹ := by field_simp
      rw [e2] at b1
      exact ⟨hf0, b1⟩
    exact ⟨fun p => (key p).1, H3 μ hμ _ _ g0 fun p => (key p).2⟩

theorem ih_near {η : ℂ} (h : ‖η‖ ≤ 3 / 4) : ‖ih η - 1‖ * ‖1 + η‖ ≤ ‖η‖ := by
  have n1 := one_add_ne (h.trans_lt (by norm_num))
  have q := ih_sq n1
  have r := ih_re_pos h
  have a1 : 1 ≤ ‖ih η + 1‖ := by
    have := Complex.re_le_norm (ih η + 1)
    rw [Complex.add_re, Complex.one_re] at this
    linarith
  have e : (ih η - 1) * (ih η + 1) * (1 + η) = -η := by linear_combination q
  have e2 : ‖ih η - 1‖ * ‖ih η + 1‖ * ‖1 + η‖ = ‖η‖ := by rw [← norm_mul, ← norm_mul, e, norm_neg]
  calc ‖ih η - 1‖ * ‖1 + η‖ ≤ ‖ih η - 1‖ * ‖1 + η‖ * ‖ih η + 1‖ := le_mul_of_one_le_right (by positivity) a1
    _ = ‖η‖ := by rw [← e2]; ring

theorem isqA_ok {x : FR} {k : FR → Option A} {r : A} (h : isqA x k = some r) : ∃ (z : FR) (g : ℂ → ℂ), k z = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo L35.y (μ p)) → ∀ f : P → ℂ, HolF μ x f → (∀ p, g (f p) ^ 2 * f p = 1) ∧ HolF μ z (fun p => g (f p)) := by
  unfold isqA at h
  obtain ⟨l, lam, h, H0⟩ := lamS_ok h
  obtain ⟨l2, h, H1⟩ := mulF_ok h
  obtain ⟨g, h, H2⟩ := mulF_ok h
  obtain ⟨e, h, H3⟩ := subF_ok h
  have sq (v : ℂ) (n1 : 1 + (lam * lam * v - 1) ≠ 0) : (lam * ih (lam * lam * v - 1)) ^ 2 * v = 1 := by
    have k1 := ih_sq n1
    calc (lam * ih (lam * lam * v - 1)) ^ 2 * v = ih (lam * lam * v - 1) ^ 2 * (1 + (lam * lam * v - 1)) := by ring
      _ = 1 := k1
  cases hb : Nat.ble (Nat.mul 4 (tm e.m)) (Nat.shiftLeft 1 e.q) with
  | true =>
    rw [hb, bsel_t] at h
    obtain ⟨u, h, H4⟩ := pisqF_ok h
    obtain ⟨z, hz, H5⟩ := mulF_ok h
    refine ⟨z, fun v => lam * ih (lam * lam * v - 1), hz, fun μ hμ f hf => ?_⟩
    have g0 := H0 μ hμ
    have g3 := H3 μ hμ _ _ (H2 μ hμ _ _ (H1 μ hμ _ _ g0 g0) hf) (oneF_ok hμ)
    obtain ⟨ne, g4⟩ := H4 μ hμ _ g3
    exact ⟨fun p => sq _ (ne p), H5 μ hμ _ _ g0 g4⟩
  | false =>
    rw [hb, bsel_f] at h
    obtain ⟨hc, h⟩ := onlyIf_ok h
    obtain ⟨z, hz, H4⟩ := slkF_ok h
    refine ⟨z, fun v => lam * ih (lam * lam * v - 1), hz, fun μ hμ f hf => ?_⟩
    have g0 := H0 μ hμ
    have g3 := H3 μ hμ _ _ (H2 μ hμ _ _ (H1 μ hμ _ _ g0 g0) hf) (oneF_ok hμ)
    have key (p) : 1 + (lam * lam * f p - 1) ≠ 0 ∧ ‖lam * ih (lam * lam * f p - 1) - lam‖ * 2 ^ l.q ≤ ((slD l e : ℕ) : ℝ) := by
      refine slD_ok (hμ p) (g0 p).1 (g3 p).1 hc (ih_near ?_)
      have t2 := L35.tot (hμ p) (g3 p).1 (by norm_num)
      have hc' := Nat.le_of_ble_eq_true hc
      rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, one_mul] at hc'
      obtain ⟨T, hT⟩ : ∃ T, T = tm e.m := ⟨_, rfl⟩
      rw [← hT] at t2 hc'
      have h2 : (4 : ℝ) * T ≤ 3 * 2 ^ e.q := by exact_mod_cast (show 4 * T ≤ 3 * 2 ^ e.q from hc')
      have pq : (0 : ℝ) < 2 ^ e.q := by positivity
      refine le_of_mul_le_mul_right (a := 2 ^ e.q) ?_ pq
      linarith
    exact ⟨fun p => sq _ (key p).1, H4 μ hμ _ _ g0 fun p => (key p).2⟩

/-- `z` or `-z` -/
def eF (e : Bool) (z : FR) : FR := @Bool.rec (fun _ => FR) (ngF z) z e
theorem eF_ok {P : Type} {μ : P → ℕ → ℂ} (hμ : ∀ p, Mo L35.y (μ p)) {z : FR} {f : P → ℂ} (h : HolF μ z f) (e : Bool) : HolF μ (eF e z) (fun p => sgn e * f p) := by
  cases e with
  | true => exact h.congr fun p => by simp [sgn]
  | false => exact (ngF_ok hμ h).congr fun p => by simp [sgn]

/-- the end of a step: from `sg` the small weight, then the other one -/
def fiR (e : Bool) (ib kk Kb ia S : FR) (K : FR → FR → Option A) : Option A := mulF ib S fun z => linF kk Kb ia (eF e z) fun V => K V (eF e z)

/-- one step with the sign from `Re sg >= 0` -/
def stR (e : Bool) (a3 ib kk Kb ia W : FR) (K : FR → FR → Option A) : Option A :=
  invA W fun j => mulF j j fun iw => mulF a3 iw fun a => addF a oneF fun b => isqA b fun g => bsel (poT g) (fiR e ib kk Kb ia g K) (onlyIf (nsT g) (fiR e ib kk Kb ia (ngF g) K))

/-- what the true numbers satisfy: rows, and the small weight `w' = e i be sg` -/
structure RtS (e : Bool) (a3 be kk Ka Kb w w' sg : ℂ) : Prop where
  L : kk + Ka * w + Kb * w' = 0
  C : w' ^ 2 * (a3 + w ^ 2) = -(be ^ 2 * w ^ 2)
  s : w' = sgn e * (Complex.I * be * sg)
  r : 0 ≤ sg.re

section Snd

variable {P : Type} {μ : P → ℕ → ℂ} {e : Bool} {a3 ib kk Kb ia : FR} {fa fb fk fA fB w w' sg : P → ℂ}

theorem fiR_ok {S : FR} {K : FR → FR → Option A} {r : A} (h : fiR e ib kk Kb ia S K = some r) : ∃ V V' : FR, K V V' = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo L35.y (μ p)) → ∀ fa fb fk fA fB w w' sg : P → ℂ, HolF μ ib (fun p => Complex.I * fb p) → HolF μ kk fk → HolF μ Kb fB → HolF μ ia (fun p => (fA p)⁻¹) → (∀ p, fA p ≠ 0) →
      (∀ p, RtS e (fa p) (fb p) (fk p) (fA p) (fB p) (w p) (w' p) (sg p)) → HolF μ S sg → HolF μ V w ∧ HolF μ V' w' := by
  unfold fiR at h
  obtain ⟨z, h, H1⟩ := mulF_ok h
  obtain ⟨V, h, H2⟩ := linF_ok h
  refine ⟨V, _, h, fun μ hμ fa fb fk fA fB w w' sg hb hk hB hi nA R hS => ?_⟩
  have k1 : HolF μ (eF e z) w' := (eF_ok hμ (H1 μ hμ _ _ hb hS) e).congr fun p => by rw [(R p).s]
  refine ⟨(H2 μ hμ _ _ _ _ hk hB hi k1).congr fun p => ?_, k1⟩
  have l := (R p).L
  have n := nA p
  have : fk p + fB p * w' p = -(fA p * w p) := by linear_combination l
  rw [this]; field_simp

theorem stR_ok {W : FR} {K : FR → FR → Option A} {r : A} (h : stR e a3 ib kk Kb ia W K = some r) : ∃ V V' : FR, K V V' = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo L35.y (μ p)) → (∀ p s, pr s = true → (μ p s).im = 0) → ∀ fa fb fk fA fB w w' sg : P → ℂ, HolF μ a3 fa → HolF μ ib (fun p => Complex.I * fb p) → HolF μ kk fk → HolF μ Kb fB → HolF μ ia (fun p => (fA p)⁻¹) →
      (∀ p, fA p ≠ 0) → (∀ p, fb p ≠ 0) → (∀ p, RtS e (fa p) (fb p) (fk p) (fA p) (fB p) (w p) (w' p) (sg p)) → HolF μ W w → HolF μ V w ∧ HolF μ V' w' := by
  unfold stR at h
  obtain ⟨j, h, H2⟩ := invA_ok h
  obtain ⟨iw, h, H1⟩ := mulF_ok h
  obtain ⟨a, h, H3⟩ := mulF_ok h
  obtain ⟨b, h, H4⟩ := addF_ok h
  obtain ⟨G, g, h, H6⟩ := isqA_ok h
  -- the root in the register is `sg` or `-sg`
  have key : ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo L35.y (μ p)) → ∀ fa fb fk fA fB w w' sg : P → ℂ, HolF μ a3 fa → (∀ p, fb p ≠ 0) → (∀ p, RtS e (fa p) (fb p) (fk p) (fA p) (fB p) (w p) (w' p) (sg p)) → HolF μ W w →
      ∃ G' : P → ℂ, HolF μ G G' ∧ ∀ p, sg p = G' p ∨ sg p = -G' p := by
    intro P μ hμ fa fb fk fA fB w w' sg ha nb R hW
    obtain ⟨nw, k1⟩ := H2 μ hμ _ hW
    obtain ⟨k6, k7⟩ := H6 μ hμ _ (H4 μ hμ _ _ (H3 μ hμ _ _ ha (H1 μ hμ _ _ k1 k1)) (oneF_ok hμ))
    refine ⟨_, k7, fun p => ?_⟩
    have q := k6 p
    have n0 := nw p
    have n1 := nb p
    have c := (R p).C
    rw [(R p).s] at c
    obtain ⟨T, hT⟩ : ∃ T, T = fa p * ((w p)⁻¹ * (w p)⁻¹) + 1 := ⟨_, rfl⟩
    have e3 : g (fa p * ((w p)⁻¹ * (w p)⁻¹) + 1) = g T := by rw [hT]
    have e2 : g T ^ 2 * T = 1 := by rw [hT]; exact q
    have nT : T ≠ 0 := fun h0 => by rw [h0, mul_zero] at e2; exact zero_ne_one e2
    have e1 : sg p ^ 2 * T = 1 := by
      have s2 := sgn_sq e
      have i2 := Complex.I_sq
      have c' : sg p ^ 2 * (fa p + w p ^ 2) = w p ^ 2 := by
        refine mul_left_cancel₀ (pow_ne_zero 2 n1) ?_
        linear_combination -c + (Complex.I ^ 2 * fb p ^ 2 * sg p ^ 2 * (fa p + w p ^ 2)) * s2 + (fb p ^ 2 * sg p ^ 2 * (fa p + w p ^ 2)) * i2
      rw [hT]; field_simp; linear_combination c'
    have h0 : (sg p - g T) * (sg p + g T) = 0 := by
      refine (mul_eq_zero.mp ?_).resolve_right nT
      linear_combination e1 - e2
    show sg p = g (fa p * ((w p)⁻¹ * (w p)⁻¹) + 1) ∨ sg p = -g (fa p * ((w p)⁻¹ * (w p)⁻¹) + 1)
    rw [e3]
    rcases mul_eq_zero.mp h0 with h0 | h0
    · exact Or.inl (sub_eq_zero.mp h0)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h0)
  cases hp : poT G with
  | true =>
    rw [hp, bsel_t] at h
    obtain ⟨V, V', h, H⟩ := fiR_ok h
    refine ⟨V, V', h, fun μ hμ hpr fa fb fk fA fB w w' sg ha hb hk hB hi nA nb R hW => ?_⟩
    obtain ⟨G', kG, hG⟩ := key μ hμ fa fb fk fA fB w w' sg ha nb R hW
    refine H μ hμ fa fb fk fA fB w w' sg hb hk hB hi nA R (kG.congr fun p => ?_)
    have p1 := poT_ok (hμ p) (hpr p) (kG p).1 hp
    rcases hG p with q | q
    · exact q.symm
    · exfalso
      have := (R p).r
      rw [q, Complex.neg_re] at this
      linarith
  | false =>
    rw [hp, bsel_f] at h
    obtain ⟨hn, h⟩ := onlyIf_ok h
    obtain ⟨V, V', h, H⟩ := fiR_ok h
    refine ⟨V, V', h, fun μ hμ hpr fa fb fk fA fB w w' sg ha hb hk hB hi nA nb R hW => ?_⟩
    obtain ⟨G', kG, hG⟩ := key μ hμ fa fb fk fA fB w w' sg ha nb R hW
    refine H μ hμ fa fb fk fA fB w w' sg hb hk hB hi nA R ((ngF_ok hμ kG).congr fun p => ?_)
    have p1 := nsT_ok (hμ p) (hpr p) (kG p).1 hn
    rcases hG p with q | q
    · exfalso
      have := (R p).r
      rw [q] at this
      linarith
    · exact q.symm

/-- `n` more steps -/
def itR (e : Bool) (a3 ib kk Kb ia : FR) : ℕ → FR → FR → (FR → FR → Option A) → Option A
  | 0, W, W', K => K W W'
  | n + 1, W, _, K => stR e a3 ib kk Kb ia W fun V V' => itR e a3 ib kk Kb ia n V V' K

theorem itR_ok : ∀ (n : ℕ) {W W' : FR} {K : FR → FR → Option A} {r : A}, itR e a3 ib kk Kb ia n W W' K = some r → ∃ V V' : FR, K V V' = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo L35.y (μ p)) → (∀ p s, pr s = true → (μ p s).im = 0) → ∀ fa fb fk fA fB w w' sg : P → ℂ, HolF μ a3 fa → HolF μ ib (fun p => Complex.I * fb p) → HolF μ kk fk → HolF μ Kb fB → HolF μ ia (fun p => (fA p)⁻¹) →
      (∀ p, fA p ≠ 0) → (∀ p, fb p ≠ 0) → (∀ p, RtS e (fa p) (fb p) (fk p) (fA p) (fB p) (w p) (w' p) (sg p)) → HolF μ W w → HolF μ W' w' → HolF μ V w ∧ HolF μ V' w'
  | 0, W, W', K, r, h => ⟨W, W', h, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 => ⟨h1, h2⟩⟩
  | n + 1, W, W', K, r, h => by
      obtain ⟨V, V', h, H1⟩ := stR_ok h
      obtain ⟨U, U', h, H2⟩ := itR_ok n h
      refine ⟨U, U', h, fun μ hμ hpr fa fb fk fA fB w w' sg ha hb hk hB hi nA nb R hW _ => ?_⟩
      obtain ⟨k1, k2⟩ := H1 μ hμ hpr _ _ _ _ _ _ _ _ ha hb hk hB hi nA nb R hW
      exact H2 μ hμ hpr _ _ _ _ _ _ _ _ ha hb hk hB hi nA nb R k1 k2

/-- the start disc for `sg` -/
def sgF (K : FR → Option A) : Option A := cstF 91 0 0 0 7 fun c => slkF c (Nat.add (Nat.shiftRight (Nat.shiftLeft 91 c.q) 7) 1) K

theorem sgF_ok {K : FR → Option A} {r : A} (h : sgF K = some r) : ∃ S : FR, K S = some r ∧ ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo L35.y (μ p)) → ∀ sg : P → ℂ, (∀ p, ‖sg p - 91 / 128‖ ≤ 91 / 128) → HolF μ S sg := by
  unfold sgF at h
  obtain ⟨c, h, H1⟩ := cstF_ok h
  obtain ⟨S, h, H2⟩ := slkF_ok h
  refine ⟨S, h, fun μ hμ sg hs => H2 μ hμ _ sg (H1 μ hμ) fun p => ?_⟩
  have e : ((Nat.add (Nat.shiftRight (Nat.shiftLeft 91 c.q) 7) 1 : ℕ) : ℝ) = ((91 * 2 ^ c.q / 2 ^ 7 + 1 : ℕ) : ℝ) := by
    rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow]
  have ec : cstV 91 0 0 0 7 = 91 / 128 := by unfold cstV; push_cast; norm_num
  rw [e, ec]
  have d : (91 / 128 : ℝ) * 2 ^ c.q ≤ ((91 * 2 ^ c.q / 2 ^ 7 + 1 : ℕ) : ℝ) := by
    have : 91 * 2 ^ c.q < (91 * 2 ^ c.q / 2 ^ 7 + 1) * 2 ^ 7 := by
      have := Nat.lt_div_mul_add (a := 91 * 2 ^ c.q) (b := 2 ^ 7) (by norm_num)
      rw [add_mul, one_mul]; exact this
    have h2 : ((91 : ℝ) * 2 ^ c.q) < ((91 * 2 ^ c.q / 2 ^ 7 + 1 : ℕ) : ℝ) * 2 ^ 7 := by exact_mod_cast this
    norm_num at h2 ⊢; linarith
  exact (mul_le_mul_of_nonneg_right (hs p) (by positivity)).trans d

/-- start and `n` steps -/
def rtG (e : Bool) (a3 ib kk Kb ia : FR) (n : ℕ) (K : FR → FR → Option A) : Option A := sgF fun S => fiR e ib kk Kb ia S fun V V' => itR e a3 ib kk Kb ia n V V' K

theorem rtG_ok {n : ℕ} {K : FR → FR → Option A} {r : A} (h : rtG e a3 ib kk Kb ia n K = some r) : ∃ V V' : FR, K V V' = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo L35.y (μ p)) → (∀ p s, pr s = true → (μ p s).im = 0) → ∀ fa fb fk fA fB w w' sg : P → ℂ, HolF μ a3 fa → HolF μ ib (fun p => Complex.I * fb p) → HolF μ kk fk → HolF μ Kb fB → HolF μ ia (fun p => (fA p)⁻¹) →
      (∀ p, fA p ≠ 0) → (∀ p, fb p ≠ 0) → (∀ p, RtS e (fa p) (fb p) (fk p) (fA p) (fB p) (w p) (w' p) (sg p)) → (∀ p, ‖sg p - 91 / 128‖ ≤ 91 / 128) → HolF μ V w ∧ HolF μ V' w' := by
  unfold rtG at h
  obtain ⟨S, h, H1⟩ := sgF_ok h
  obtain ⟨V, V', h, H2⟩ := fiR_ok h
  obtain ⟨U, U', h, H3⟩ := itR_ok n h
  refine ⟨U, U', h, fun μ hμ hpr fa fb fk fA fB w w' sg ha hb hk hB hi nA nb R hs => ?_⟩
  obtain ⟨k1, k2⟩ := H2 μ hμ fa fb fk fA fB w w' sg hb hk hB hi nA R (H1 μ hμ sg hs)
  exact H3 μ hμ hpr _ _ _ _ _ _ _ _ ha hb hk hB hi nA nb R k1 k2

end Snd

/-- **the register of `w2` under the condition `q`** on the box `B`, `n` steps -/
def rtF (b2 b3 : Bool) (q : Fin 4) (n : ℕ) (B : MBox) (K : FR → Option A) : Option A :=
  onlyIf (Nat.ble 1 B.i1 && Nat.ble 1 B.i2) (coF B.k1 B.i1 tF1 fun X => coF B.k2 B.i2 tF2 fun Y => coF B.k3 B.i3 tF3 fun s => mulF X X fun x => mulF Y Y fun y => mulF x x fun xx => mulF xx x fun x3 => mulF y y fun yy => mulF yy y fun y3 =>
    cstF 0 0 1 0 0 fun I => mulF x X fun bx => mulF I bx fun ix => mulF y Y fun by' => mulF I by' fun iy => mulF I s fun iS => addF oneF iS fun kp => subF oneF iS fun km => mulF kp kp fun kk => mulF km km fun kb =>
      bsel (Nat.ble q.val 1) (invF (selF b2 kk kb) fun i2 => rtG (Nat.beq q.val 0) x3 iy kk (selF b3 kk kb) i2 n fun W2 _ => K W2)
        (invF (selF b3 kk kb) fun i3 => rtG (Nat.beq q.val 2) y3 ix kk (selF b2 kk kb) i3 n fun _ W2 => K W2))

theorem co_pos {k i : ℕ} {t : ℝ} (hi : 1 ≤ i) (ht : |t| ≤ 1) : 0 < co k i t := by
  unfold co
  have := abs_le.mp ht
  have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  exact div_pos (by linarith [this.1]) (by positivity)

end Flt

theorem q01 : ∀ q : Fin 4, Nat.ble q.val 1 = true → q = 0 ∨ q = 1 := by decide
theorem q23 : ∀ q : Fin 4, Nat.ble q.val 1 = false → q = 2 ∨ q = 3 := by decide

theorem rtP_A {b2 b3 : Bool} {q : Fin 4} {ξ η s : ℝ} {w2 : ℂ} (h : rtP b2 b3 q ξ η s w2) (hq : Nat.ble q.val 1 = true) :
    ∃ sg : ℂ, ‖sg ^ 2 - 1‖ ≤ 1 ∧ 0 ≤ sg.re ∧ kapP s ^ 2 + Kc b2 s * w2 + Kc b3 s * (sgn (Nat.beq q.val 0) * (Complex.I * (η : ℂ) ^ 3) * sg) = 0 := by
  rcases q01 q hq with rfl | rfl <;> exact h
theorem rtP_B {b2 b3 : Bool} {q : Fin 4} {ξ η s : ℝ} {w2 : ℂ} (h : rtP b2 b3 q ξ η s w2) (hq : Nat.ble q.val 1 = false) :
    ∃ sg : ℂ, ‖sg ^ 2 - 1‖ ≤ 1 ∧ 0 ≤ sg.re ∧ w2 = sgn (Nat.beq q.val 2) * (Complex.I * (ξ : ℂ) ^ 3) * sg := by
  rcases q23 q hq with rfl | rfl <;> exact h

theorem Kc_ne (b : Bool) (s : ℝ) : Kc b s ≠ 0 := by
  have hk : kapP s ≠ 0 ∧ kapM s ≠ 0 := by
    constructor
    · intro h0; have := congrArg Complex.re h0; unfold kapP at this; simp at this
    · intro h0; have := congrArg Complex.re h0; unfold kapM at this; simp at this
  cases b
  · exact pow_ne_zero 2 hk.2
  · exact pow_ne_zero 2 hk.1

set_option maxHeartbeats 1000000 in
/-- **the program is right under its condition** -/
theorem rtF_rg {A : Type} {b2 b3 : Bool} {q : Fin 4} {n : ℕ} {B : MBox} : RgOk b2 b3 (rtP b2 b3 q) B (rtF (A := A) b2 b3 q n B) := by
  intro K r h
  unfold rtF at h
  obtain ⟨hi, h⟩ := onlyIf_ok h
  rw [Bool.and_eq_true] at hi
  have i1 := Nat.le_of_ble_eq_true hi.1
  have i2' := Nat.le_of_ble_eq_true hi.2
  obtain ⟨X, h, HX⟩ := coF_ok h
  obtain ⟨Y, h, HY⟩ := coF_ok h
  obtain ⟨s, h, HS⟩ := coF_ok h
  obtain ⟨x, h, H1⟩ := mulF_ok h
  obtain ⟨y1, h, H2⟩ := mulF_ok h
  obtain ⟨xx, h, H3⟩ := mulF_ok h
  obtain ⟨x3, h, H4⟩ := mulF_ok h
  obtain ⟨yy, h, H5⟩ := mulF_ok h
  obtain ⟨y3, h, H6⟩ := mulF_ok h
  obtain ⟨I, h, H7⟩ := cstF_ok h
  obtain ⟨bx, h, H7a⟩ := mulF_ok h
  obtain ⟨ix, h, H7b⟩ := mulF_ok h
  obtain ⟨by', h, H7c⟩ := mulF_ok h
  obtain ⟨iy, h, H7d⟩ := mulF_ok h
  obtain ⟨iS, h, H8⟩ := mulF_ok h
  obtain ⟨kp, h, H9⟩ := addF_ok h
  obtain ⟨km, h, H10⟩ := subF_ok h
  obtain ⟨kk, h, H11⟩ := mulF_ok h
  obtain ⟨kb, h, H12⟩ := mulF_ok h
  have main : ∀ p : Pnt, let μ : Unit → ℕ → ℂ := fun _ => p.mu
      (HolF μ ix (fun _ => Complex.I * ((B.X p : ℝ) : ℂ) ^ 3) ∧ HolF μ iy (fun _ => Complex.I * ((B.Y p : ℝ) : ℂ) ^ 3)) ∧ (HolF μ x3 (fun _ => ((B.X p ^ 2 : ℝ) : ℂ) ^ 3) ∧ HolF μ y3 (fun _ => ((B.Y p ^ 2 : ℝ) : ℂ) ^ 3)) ∧
        HolF μ kk (fun _ => kapP (B.S p) ^ 2) ∧ (∀ b, HolF μ (selF b kk kb) (fun _ => Kc b (B.S p))) := by
    intro p μ
    have hμ : ∀ u, Mo L35.y (μ u) := fun _ => p.mo
    have kX := HX μ hμ (fun _ => p.t1) (tF1_ok fun _ : Unit => p)
    have kY := HY μ hμ (fun _ => p.t2) (tF2_ok fun _ : Unit => p)
    have kS := HS μ hμ (fun _ => p.t3) (tF3_ok fun _ : Unit => p)
    have k1 := H1 μ hμ _ _ kX kX
    have k2 := H2 μ hμ _ _ kY kY
    have k4 := H4 μ hμ _ _ (H3 μ hμ _ _ k1 k1) k1
    have k6 := H6 μ hμ _ _ (H5 μ hμ _ _ k2 k2) k2
    have eI : cstV 0 0 1 0 0 = Complex.I := by unfold cstV; push_cast; ring
    have k8 := H8 μ hμ _ _ (H7 μ hμ) kS
    have k9 := H9 μ hμ _ _ (oneF_ok hμ) k8
    have k10 := H10 μ hμ _ _ (oneF_ok hμ) k8
    have k11 : HolF μ kk (fun _ => kapP (B.S p) ^ 2) := (H11 μ hμ _ _ k9 k9).congr fun _ => by rw [eI]; unfold kapP MBox.S; ring
    have k12 : HolF μ kb (fun _ => kapM (B.S p) ^ 2) := (H12 μ hμ _ _ k10 k10).congr fun _ => by rw [eI]; unfold kapM MBox.S; ring
    refine ⟨⟨(H7b μ hμ _ _ (H7 μ hμ) (H7a μ hμ _ _ k1 kX)).congr fun _ => by rw [eI]; unfold MBox.X; ring, (H7d μ hμ _ _ (H7 μ hμ) (H7c μ hμ _ _ k2 kY)).congr fun _ => by rw [eI]; unfold MBox.Y; ring⟩,
      ⟨k4.congr fun _ => by unfold MBox.X; push_cast; ring, k6.congr fun _ => by unfold MBox.Y; push_cast; ring⟩, k11, fun b => ?_⟩
    cases b; exacts [k12, k11]
  have nX (p : Pnt) : ((B.X p : ℝ) : ℂ) ^ 3 ≠ 0 := pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr (co_pos i1 p.h1).ne')
  have nY (p : Pnt) : ((B.Y p : ℝ) : ℂ) ^ 3 ≠ 0 := pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr (co_pos i2' p.h2).ne')
  have hpr (p : Pnt) : ∀ (_ : Unit) (s : ℕ), pr s = true → (p.mu s).im = 0 := fun _ s hs => L35.mu_im p.t1 p.t2 p.t3 p.z s hs
  cases hq : Nat.ble q.val 1 with
  | true =>
    rw [hq, bsel_t] at h
    obtain ⟨j2, h, H13⟩ := invF_ok h
    obtain ⟨V, V', h, H14⟩ := rtG_ok h
    refine ⟨V, h, fun p w2 w3 hL hC hP => ?_⟩
    obtain ⟨⟨gx, gy⟩, ⟨g3, g4⟩, g5, g6⟩ := main p
    obtain ⟨n2, g7⟩ := H13 _ (fun _ => p.mo) _ (g6 b2)
    -- the condition
    have hq' := rtP_A hP hq
    obtain ⟨sg, k1, k2, k3⟩ := hq'
    have l := hL
    unfold RowL at l
    have c := hC
    unfold RowC at c
    have n3 := Kc_ne b3 (B.S p)
    have e3 : w3 = sgn (Nat.beq q.val 0) * (Complex.I * ((B.Y p : ℝ) : ℂ) ^ 3 * sg) := by
      refine mul_left_cancel₀ n3 ?_
      linear_combination l - k3
    refine (H14 (P := Unit) (fun _ => p.mu) (fun _ => p.mo) (hpr p) _ _ _ _ _ (fun _ => w2) (fun _ => w3) (fun _ => sg) g3 gy g5 (g6 b3) g7 n2 (fun _ => nY p) (fun _ => ⟨?_, ?_, e3, k2⟩) fun _ => sg_disc k1 k2).1 ()
    · linear_combination l
    · push_cast at c ⊢; linear_combination c
  | false =>
    rw [hq, bsel_f] at h
    obtain ⟨j3, h, H13⟩ := invF_ok h
    obtain ⟨V, V', h, H14⟩ := rtG_ok h
    refine ⟨V', h, fun p w2 w3 hL hC hP => ?_⟩
    obtain ⟨⟨gx, gy⟩, ⟨g3, g4⟩, g5, g6⟩ := main p
    obtain ⟨n2, g7⟩ := H13 _ (fun _ => p.mo) _ (g6 b3)
    have hq' := rtP_B hP hq
    obtain ⟨sg, k1, k2, k3⟩ := hq'
    have l := hL
    unfold RowL at l
    have c := hC
    unfold RowC at c
    refine (H14 (P := Unit) (fun _ => p.mu) (fun _ => p.mo) (hpr p) _ _ _ _ _ (fun _ => w3) (fun _ => w2) (fun _ => sg) g4 gx g5 (g6 b2) g7 n2 (fun _ => nX p) (fun _ => ⟨?_, ?_, ?_, k2⟩) fun _ => sg_disc k1 k2).2 ()
    · linear_combination l
    · push_cast at c ⊢; linear_combination c
    · rw [k3]; ring

/-- **a part of a cell from the four conditions** -/
theorem cellN_of_root {b2 b3 : Bool} {n i j k : ℕ} (hj : 1 ≤ j) (hC : ∀ q, ClosedB b2 b3 (rtP b2 b3 q) ⟨n, i, n, j, n, k⟩) : K40J.CellN n b2 b3 i j k := K40J.CellN.of_in fun ξ η s hp => by
  have p2 : (0 : ℝ) < 2 ^ n := by positivity
  have hB : (⟨n, i, n, j, n, k⟩ : MBox).Mem ξ η s :=
    ⟨⟨(div_le_iff₀ p2).mp hp.a0, (le_div_iff₀ p2).mp hp.a1⟩, ⟨(div_le_iff₀ p2).mp hp.b0, (le_div_iff₀ p2).mp hp.b1⟩, ⟨(div_le_iff₀ p2).mp hp.c0, (le_div_iff₀ p2).mp hp.c1⟩⟩
  have h2 : 0 < η := lt_of_lt_of_le (div_pos (by exact_mod_cast hj) p2) hp.b0
  have h1 : 0 < ξ := lt_of_lt_of_le h2 hp.le
  exact noW_of_closedC (rtP b2 b3) (fun w2 w3 r => root_cover h1 h2 r.w2_ne r.w3_ne r.L r.C) fun q => hC q ξ η s hB hp.le h1 h2

end K40W

#print axioms K40W.root_cover
#print axioms K40W.sg_disc
#print axioms K40W.rtF_rg
#print axioms K40W.cellN_of_root

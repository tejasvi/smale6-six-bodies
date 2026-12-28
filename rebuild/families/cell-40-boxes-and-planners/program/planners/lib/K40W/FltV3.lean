import K40W.FltV2

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40W.FltV3` (k40Leaf1, 2026-12-23): floating registers, third part: inverse and inverse square root

* `shF x e`: the value divided by `2 ^ e` (same digits); `slkF x t`: the rest larger by `t`; `rem4`: `4/3 e ^ 4` in the units of a register;
* `pinvF e`: `(1 + η)^(-1)`, `pisqF e`: `(1 + η)^(-1/2)` for a register `e` of `η`, `|η| <= 1/4` (checked), polynomials of degree 3 with rest;
* `lamI`, `lamS`: approximations of `1 / v` and `v^(-1/2)` from the constant digits (no proof about them: any number would do);
* **`invF`**: `1 / v` (the check gives `v ≠ 0`); **`isqF`**: some `w` with `w ^ 2 v = 1`.
-/

namespace K40W.Flt

open PT PT.L35 Finset

/-! ## 1. shift and slack -/

/-- same digits, the value divided by `2 ^ e` -/
def shF (x : FR) (e : ℕ) : FR := ⟨x.a, x.b, x.m, Nat.add x.q e⟩

theorem shF_ok {P : Type} {μ : P → ℕ → ℂ} {x : FR} {f : P → ℂ} (h : HolF μ x f) (e : ℕ) : HolF μ (shF x e) (fun p => f p / 2 ^ e) := fun p => by
  refine ⟨?_, (h p).2⟩
  refine (h p).1.cast (q' := x.q + e) ?_
  have h2 : (2 : ℂ) ^ e ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [pow_add]; field_simp

/-- the rest larger by `t` -/
def slkF {A : Type} (x : FR) (t : ℕ) (k : FR → Option A) : Option A :=
  onlyIf (Nat.ble t (nat_lit 0x7fffffffffffffff)) (finF x.a x.b (Nat.add x.m (Nat.shiftLeft t 320)) x.q k)

theorem slkF_ok {A : Type} {x : FR} {t : ℕ} {k : FR → Option A} {r : A} (h : slkF x t k = some r) : ∃ z : FR, k z = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ f g : P → ℂ, HolF μ x f → (∀ p, ‖g p - f p‖ * 2 ^ x.q ≤ t) → HolF μ z g := by
  unfold slkF at h
  obtain ⟨c1, h⟩ := onlyIf_ok h
  obtain ⟨z, hz, H⟩ := finF_ok h
  refine ⟨z, hz, fun μ hμ f g hf hg => H μ hμ 2 _ (by norm_num) (by norm_num) fun p => ?_⟩
  exact (hf p).1.slk (hs := 320) rfl (hg p) (lt_of_le_of_lt (Nat.le_of_ble_eq_true c1) (by rw [yu]; norm_num))

/-- `4/3 (E / 2^qe)^4` in units `2^-qp`, rounded up -/
def rem4 (E qe qp : ℕ) : ℕ := Nat.add (Nat.div (Nat.mul (nat_lit 4) (Nat.mul (Nat.pow E 4) (Nat.shiftLeft 1 qp))) (Nat.mul (nat_lit 3) (Nat.shiftLeft 1 (Nat.mul 4 qe)))) 1

theorem rem4_ge (E qe qp : ℕ) : 4 / 3 * ((E : ℝ) / 2 ^ qe) ^ 4 * 2 ^ qp ≤ (rem4 E qe qp : ℝ) := by
  have e1 : rem4 E qe qp = 4 * (E ^ 4 * 2 ^ qp) / (3 * 2 ^ (4 * qe)) + 1 := by
    have a1 : Nat.shiftLeft 1 qp = 2 ^ qp := by rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, one_mul]
    have a2 : Nat.shiftLeft 1 (Nat.mul 4 qe) = 2 ^ (4 * qe) := by rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, one_mul]; rfl
    unfold rem4; rw [a1, a2]; rfl
  rw [e1]
  have hd : (0 : ℕ) < 3 * 2 ^ (4 * qe) := by positivity
  have := div_ge (n := 4 * (E ^ 4 * 2 ^ qp)) (d := 3 * 2 ^ (4 * qe)) (x := 4 / 3 * ((E : ℝ) / 2 ^ qe) ^ 4 * 2 ^ qp) hd (by
    push_cast
    have h2 : (2 : ℝ) ^ (4 * qe) = (2 ^ qe) ^ 4 := by rw [← pow_mul, mul_comm]
    rw [h2]
    have h3 : (2 : ℝ) ^ qe ≠ 0 := by positivity
    apply le_of_eq; field_simp)
  rw [Nat.cast_add, Nat.cast_one]; exact this

/-! ## 2. the two series -/

/-- one -/
def oneF : FR := natF 1 31
theorem oneF_ok {P : Type} {μ : P → ℕ → ℂ} (hμ : ∀ p, Mo y (μ p)) : HolF μ oneF (fun _ => 1) := by
  have := natF_ok hμ (n := 1) (e := 31) (by decide +kernel) (by decide +kernel)
  exact this.congr fun _ => Nat.cast_one

theorem tot_le {μ : ℕ → ℂ} (h : Mo y μ) {x : FR} {z : ℂ} (r : Rg y μ 1 x.q x.a x.b x.m z) {E : ℕ} (hE : E = tm x.m) (hc : 4 * E ≤ 2 ^ x.q) : ‖z‖ ≤ (E : ℝ) / 2 ^ x.q ∧ (E : ℝ) / 2 ^ x.q ≤ 1 / 4 := by
  have t := tot h r (by norm_num)
  rw [← hE] at t
  have h2 : (0 : ℝ) < 2 ^ x.q := by positivity
  refine ⟨by rw [le_div_iff₀ h2]; exact t, ?_⟩
  rw [div_le_iff₀ h2]
  have : ((4 * E : ℕ) : ℝ) ≤ ((2 ^ x.q : ℕ) : ℝ) := by exact_mod_cast hc
  push_cast at this; linarith

/-- `(1 + η)^(-1)` -/
def pinvF {A : Type} (e : FR) (k : FR → Option A) : Option A :=
  frc (tm e.m) fun E => onlyIf (Nat.ble (Nat.mul (nat_lit 4) E) (Nat.shiftLeft 1 e.q))
    (subF oneF e fun p1 => mulF e p1 fun p2 => subF oneF p2 fun p3 => mulF e p3 fun p4 => subF oneF p4 fun p5 => slkF p5 (rem4 E e.q p5.q) k)

theorem pinvF_ok {A : Type} {e : FR} {k : FR → Option A} {r : A} (h : pinvF e k = some r) : ∃ z : FR, k z = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ η : P → ℂ, HolF μ e η → (∀ p, 1 + η p ≠ 0) ∧ HolF μ z (fun p => (1 + η p)⁻¹) := by
  unfold pinvF at h
  rw [frc_eq] at h
  obtain ⟨E, hE⟩ : ∃ E, E = tm e.m := ⟨_, rfl⟩
  rw [← hE] at h
  obtain ⟨c1, h⟩ := onlyIf_ok h
  have hc : 4 * E ≤ 2 ^ e.q := by
    have := Nat.le_of_ble_eq_true c1
    rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, one_mul] at this; exact this
  obtain ⟨p1, h, H1⟩ := subF_ok h
  obtain ⟨p2, h, H2⟩ := mulF_ok h
  obtain ⟨p3, h, H3⟩ := subF_ok h
  obtain ⟨p4, h, H4⟩ := mulF_ok h
  obtain ⟨p5, h, H5⟩ := subF_ok h
  obtain ⟨z, hz, H6⟩ := slkF_ok h
  refine ⟨z, hz, fun μ hμ η hη => ?_⟩
  have b (p) := tot_le (hμ p) (hη p).1 hE hc
  have ne (p) : 1 + η p ≠ 0 := one_add_ne (by linarith [(b p).1, (b p).2])
  have o := oneF_ok hμ
  have g1 := H1 μ hμ _ _ o hη
  have g2 := H2 μ hμ _ _ hη g1
  have g3 := H3 μ hμ _ _ o g2
  have g4 := H4 μ hμ _ _ hη g3
  have g5 := H5 μ hμ _ _ o g4
  refine ⟨ne, H6 μ hμ _ _ g5 fun p => ?_⟩
  obtain ⟨r', hr1, hr2⟩ := letinv (η := η p) (g := 1 + η p) (r := (1 + η p)⁻¹) (lam := 1) (one_mul _) (inv_mul_cancel₀ (ne p)) (b p).1 (b p).2
  rw [one_mul] at hr1
  rw [hr1]
  exact (mul_le_mul_of_nonneg_right hr2 (by positivity)).trans (rem4_ge _ _ _)

/-- `(1 + η)^(-1/2)` -/
def pisqF {A : Type} (e : FR) (k : FR → Option A) : Option A :=
  frc (tm e.m) fun E => onlyIf (Nat.ble (Nat.mul (nat_lit 4) E) (Nat.shiftLeft 1 e.q))
    (mulF (natF 5 29) e fun a1 => subF (natF 6 29) a1 fun a2 => mulF e a2 fun a3 => subF (natF 8 28) a3 fun a4 => mulF e a4 fun a5 => subF oneF (shF a5 4) fun p => slkF p (rem4 E e.q p.q) k)

theorem isq_ser {η : ℂ} {e : ℝ} (hη : ‖η‖ ≤ e) (he : e ≤ 1 / 4) : ‖ih η - (1 - η * (8 - η * (6 - 5 * η)) / 2 ^ 4)‖ ≤ 4 / 3 * e ^ 4 := by
  have he0 : 0 ≤ e := (norm_nonneg _).trans hη
  have h := ser4 (a := (-(1 / 2) : ℂ)) (η := η) (e := e) (Q := 1) (C := 35 / 128) hη (by linarith) zero_le_one (fun n hn => ?_) ?_ (by linarith)
  · have e1 : (1 : ℂ) + -(1 / 2) * η + -(1 / 2) * (-(1 / 2) - 1) / 2 * η ^ 2 + -(1 / 2) * (-(1 / 2) - 1) * (-(1 / 2) - 2) / 6 * η ^ 3 = 1 - η * (8 - η * (6 - 5 * η)) / 2 ^ 4 := by ring
    rw [e1] at h
    refine h.trans ?_
    rw [one_mul, div_le_iff₀ (by linarith)]
    have : 0 ≤ e ^ 4 := by positivity
    nlinarith
  · have e1 : (-(1 / 2) : ℂ) - n = ((-(1 / 2) - n : ℝ) : ℂ) := by push_cast; ring
    rw [e1, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
    constructor <;> linarith
  · have e1 : (-(1 / 2) : ℂ) * (-(1 / 2) - 1) * (-(1 / 2) - 2) * (-(1 / 2) - 3) / 24 = ((35 / 128 : ℝ) : ℂ) := by push_cast; ring
    rw [e1, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]

theorem pisqF_ok {A : Type} {e : FR} {k : FR → Option A} {r : A} (h : pisqF e k = some r) : ∃ z : FR, k z = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ η : P → ℂ, HolF μ e η → (∀ p, 1 + η p ≠ 0) ∧ HolF μ z (fun p => ih (η p)) := by
  unfold pisqF at h
  rw [frc_eq] at h
  obtain ⟨E, hE⟩ : ∃ E, E = tm e.m := ⟨_, rfl⟩
  rw [← hE] at h
  obtain ⟨c1, h⟩ := onlyIf_ok h
  have hc : 4 * E ≤ 2 ^ e.q := by
    have := Nat.le_of_ble_eq_true c1
    rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, one_mul] at this; exact this
  obtain ⟨a1, h, H1⟩ := mulF_ok h
  obtain ⟨a2, h, H2⟩ := subF_ok h
  obtain ⟨a3, h, H3⟩ := mulF_ok h
  obtain ⟨a4, h, H4⟩ := subF_ok h
  obtain ⟨a5, h, H5⟩ := mulF_ok h
  obtain ⟨p6, h, H6⟩ := subF_ok h
  obtain ⟨z, hz, H7⟩ := slkF_ok h
  refine ⟨z, hz, fun μ hμ η hη => ?_⟩
  have b (p) := tot_le (hμ p) (hη p).1 hE hc
  have ne (p) : 1 + η p ≠ 0 := one_add_ne (by linarith [(b p).1, (b p).2])
  have c5 : HolF μ (natF 5 29) (fun _ => (5 : ℂ)) := (natF_ok hμ (n := 5) (e := 29) (by decide +kernel) (by decide +kernel)).congr fun _ => by norm_num
  have c6 : HolF μ (natF 6 29) (fun _ => (6 : ℂ)) := (natF_ok hμ (n := 6) (e := 29) (by decide +kernel) (by decide +kernel)).congr fun _ => by norm_num
  have c8 : HolF μ (natF 8 28) (fun _ => (8 : ℂ)) := (natF_ok hμ (n := 8) (e := 28) (by decide +kernel) (by decide +kernel)).congr fun _ => by norm_num
  have g1 := H1 μ hμ _ _ c5 hη
  have g2 := H2 μ hμ _ _ c6 g1
  have g3 := H3 μ hμ _ _ hη g2
  have g4 := H4 μ hμ _ _ c8 g3
  have g5 := H5 μ hμ _ _ hη g4
  have g6 := H6 μ hμ _ _ (oneF_ok hμ) (shF_ok g5 4)
  exact ⟨ne, H7 μ hμ _ _ g6 fun p => (mul_le_mul_of_nonneg_right (isq_ser (b p).1 (b p).2) (by positivity)).trans (rem4_ge _ _ _)⟩

/-! ## 3. approximations made by the kernel (no proofs needed) -/

/-- the offset of the constant digits, `2 ^ 39` -/
def OF : ℕ := nat_lit 549755813888

/-- a register for an approximation of `1 / v`: the constant `2^q / (X + i Y)` -/
def lamI {A : Type} (x : FR) (k : FR → Option A) : Option A :=
  frc (cz x.a) fun ca => frc (cz x.b) fun cb => frc (Nat.add (Nat.mul (adf ca OF) (adf ca OF)) (Nat.mul (adf cb OF) (adf cb OF))) fun D =>
    onlyIf (Nat.ble x.q (nat_lit 58)) (cstF (Nat.div (Nat.shiftLeft (Nat.sub ca OF) 58) D) (Nat.div (Nat.shiftLeft (Nat.sub OF ca) 58) D) (Nat.div (Nat.shiftLeft (Nat.sub OF cb) 58) D) (Nat.div (Nat.shiftLeft (Nat.sub cb OF) 58) D)
      (Nat.sub (nat_lit 58) x.q) k)

theorem lamI_ok {A : Type} {x : FR} {k : FR → Option A} {r : A} (h : lamI x k = some r) : ∃ (z : FR) (lam : ℂ), k z = some r ∧ ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → HolF μ z (fun _ => lam) := by
  unfold lamI at h
  rw [frc_eq, frc_eq, frc_eq] at h
  obtain ⟨-, h⟩ := onlyIf_ok h
  obtain ⟨z, hz, H⟩ := cstF_ok h
  exact ⟨z, _, hz, H⟩

/-- integer square root by Newton steps (rough, no proof) -/
def nwt (n : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | i + 1, x => frc (Nat.shiftRight (Nat.add x (Nat.div n x)) 1) fun x' => nwt n i x'
/-- `2 ^ (about half the length of n)`, for `n < 2 ^ 128` -/
def hlf (n : ℕ) : ℕ :=
  frc (bsel (Nat.ble (nat_lit 0x10000000000000000) n) (nat_lit 64) (nat_lit 0)) fun e1 => frc (Nat.shiftRight n e1) fun n => frc (bsel (Nat.ble (nat_lit 0x100000000) n) (nat_lit 32) (nat_lit 0)) fun e2 =>
    frc (Nat.shiftRight n e2) fun n => frc (bsel (Nat.ble (nat_lit 0x10000) n) (nat_lit 16) (nat_lit 0)) fun e3 => frc (Nat.shiftRight n e3) fun n =>
      frc (bsel (Nat.ble (nat_lit 0x100) n) (nat_lit 8) (nat_lit 0)) fun e4 => frc (Nat.shiftRight n e4) fun n => frc (bsel (Nat.ble (nat_lit 0x10) n) (nat_lit 4) (nat_lit 0)) fun e5 =>
        Nat.shiftLeft 1 (Nat.add (Nat.shiftRight (Nat.add (Nat.add (Nat.add e1 e2) (Nat.add e3 e4)) e5) 1) 2)
/-- integer square root (rough, no proof) -/
def sqt (n : ℕ) : ℕ := frc (hlf n) fun x => nwt n 6 x

/-- a register for an approximation of `v^(-1/2)` -/
def lamS {A : Type} (x : FR) (k : FR → Option A) : Option A :=
  frc (Nat.add 32 (Nat.mod x.q 2)) fun s => frc (cz x.a) fun ca => frc (cz x.b) fun cb =>
    frc (sqt (Nat.shiftLeft (Nat.add (Nat.mul (adf ca OF) (adf ca OF)) (Nat.mul (adf cb OF) (adf cb OF))) (Nat.mul 2 s))) fun R =>
      frc (sqt (Nat.shiftRight (Nat.sub (Nat.add R (Nat.shiftLeft (Nat.sub ca OF) s)) (Nat.shiftLeft (Nat.sub OF ca) s)) 1)) fun U =>
        frc (sqt (Nat.shiftRight (Nat.sub (Nat.add R (Nat.shiftLeft (Nat.sub OF ca) s)) (Nat.shiftLeft (Nat.sub ca OF) s)) 1)) fun V =>
          frc (Nat.div (Nat.shiftLeft U 59) R) fun L1 => frc (Nat.div (Nat.shiftLeft V 59) R) fun L2 => frc (Nat.shiftRight (Nat.add x.q 1) 1) fun h =>
            onlyIf (Nat.ble h (nat_lit 43)) (bsel (Nat.ble OF cb) (cstF L1 0 0 L2 (Nat.sub (nat_lit 43) h) k) (cstF L1 0 L2 0 (Nat.sub (nat_lit 43) h) k))

theorem lamS_ok {A : Type} {x : FR} {k : FR → Option A} {r : A} (h : lamS x k = some r) : ∃ (z : FR) (lam : ℂ), k z = some r ∧ ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → HolF μ z (fun _ => lam) := by
  unfold lamS at h
  rw [frc_eq, frc_eq, frc_eq, frc_eq, frc_eq, frc_eq, frc_eq, frc_eq, frc_eq] at h
  obtain ⟨-, h⟩ := onlyIf_ok h
  revert h
  cases Nat.ble OF (cz x.b) with
  | true => intro h; rw [bsel_t] at h; obtain ⟨z, hz, H⟩ := cstF_ok h; exact ⟨z, _, hz, H⟩
  | false => intro h; rw [bsel_f] at h; obtain ⟨z, hz, H⟩ := cstF_ok h; exact ⟨z, _, hz, H⟩

/-! ## 4. inverse and inverse square root -/

/-- `1 / v` -/
def invF {A : Type} (x : FR) (k : FR → Option A) : Option A :=
  lamI x fun l => mulF l x fun g => subF g oneF fun e => pinvF e fun u => mulF l u k

/-- **inverse of a register** -/
theorem invF_ok {A : Type} {x : FR} {k : FR → Option A} {r : A} (h : invF x k = some r) : ∃ z : FR, k z = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ f : P → ℂ, HolF μ x f → (∀ p, f p ≠ 0) ∧ HolF μ z (fun p => (f p)⁻¹) := by
  unfold invF at h
  obtain ⟨l, lam, h, H0⟩ := lamI_ok h
  obtain ⟨g, h, H1⟩ := mulF_ok h
  obtain ⟨e, h, H2⟩ := subF_ok h
  obtain ⟨u, h, H3⟩ := pinvF_ok h
  obtain ⟨z, hz, H4⟩ := mulF_ok h
  refine ⟨z, hz, fun μ hμ f hf => ?_⟩
  have g0 := H0 μ hμ
  have g1 := H1 μ hμ _ _ g0 hf
  have g2 := H2 μ hμ _ _ g1 (oneF_ok hμ)
  obtain ⟨ne, g3⟩ := H3 μ hμ _ g2
  have g4 := H4 μ hμ _ _ g0 g3
  have e1 (p) : 1 + (lam * f p - 1) = lam * f p := by ring
  have n1 (p) : lam * f p ≠ 0 := by rw [← e1 p]; exact ne p
  refine ⟨fun p h0 => n1 p (by rw [h0, mul_zero]), g4.congr fun p => ?_⟩
  have hl : lam ≠ 0 := fun h0 => n1 p (by rw [h0, zero_mul])
  have hf0 : f p ≠ 0 := fun h0 => n1 p (by rw [h0, mul_zero])
  show lam * (1 + (lam * f p - 1))⁻¹ = (f p)⁻¹
  rw [e1]; field_simp

/-- some `w` with `w ^ 2 v = 1` -/
def isqF {A : Type} (x : FR) (k : FR → Option A) : Option A :=
  lamS x fun l => mulF l l fun l2 => mulF l2 x fun g => subF g oneF fun e => pisqF e fun u => mulF l u k

/-- **inverse square root of a register**: the root is a function `g` of the VALUE only (so it does not depend on `ζ`) -/
theorem isqF_ok {A : Type} {x : FR} {k : FR → Option A} {r : A} (h : isqF x k = some r) : ∃ (z : FR) (g : ℂ → ℂ), k z = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ f : P → ℂ, HolF μ x f → (∀ p, g (f p) ^ 2 * f p = 1) ∧ HolF μ z (fun p => g (f p)) := by
  unfold isqF at h
  obtain ⟨l, lam, h, H0⟩ := lamS_ok h
  obtain ⟨l2, h, H1⟩ := mulF_ok h
  obtain ⟨g, h, H2⟩ := mulF_ok h
  obtain ⟨e, h, H3⟩ := subF_ok h
  obtain ⟨u, h, H4⟩ := pisqF_ok h
  obtain ⟨z, hz, H5⟩ := mulF_ok h
  refine ⟨z, fun v => lam * ih (lam * lam * v - 1), hz, fun μ hμ f hf => ?_⟩
  have g0 := H0 μ hμ
  have g1 := H1 μ hμ _ _ g0 g0
  have g2 := H2 μ hμ _ _ g1 hf
  have g3 := H3 μ hμ _ _ g2 (oneF_ok hμ)
  obtain ⟨ne, g4⟩ := H4 μ hμ _ g3
  refine ⟨fun p => ?_, H5 μ hμ _ _ g0 g4⟩
  have k1 := ih_sq (ne p)
  show (lam * ih (lam * lam * f p - 1)) ^ 2 * f p = 1
  calc (lam * ih (lam * lam * f p - 1)) ^ 2 * f p = ih (lam * lam * f p - 1) ^ 2 * (1 + (lam * lam * f p - 1)) := by ring
    _ = 1 := k1

end K40W.Flt

import K40W.RootV1

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# `K40W.RootV2` (k40Leaf1, 2026-12-23): a second family of four conditions that hold every solution without data, for small `η` and EVERY `ξ`

As `K40W.RootV1`, with the threshold `|b| = 1/4`, `b = y^3 / w3^2` (row `C`: `1 + a + b = 0`):
* type A2, `|b| >= 1/4`: `w3 = e i η^3 sg` with `sg^2 = -1 / b`, so `|sg| <= 2` (the weight `w3` is small if `η` is);
* type B2, `|b| <= 1/4`: `w2 = e i ξ^3 sg` with `sg^2 (1 + b) = 1`, so `|sg^2 - 1| <= 1/3` and `|sg - 1| <= 47/256` (a narrow start disc even for `ξ` near 1).
* `rtQ`: the conditions; **`root_cover2`**; `rtF2`, **`rtF2_rg`**; **`cellN_of_root2`**.
-/

namespace K40W

open K40F K40COV PT PT.L35 K40W.Flt RGC.K40B.Curve

/-- type A2: `w3 = e i η^3 sg`, `|sg| <= 2` -/
def cndA2 (b2 b3 e : Bool) : Cnd := fun _ η s w2 => ∃ sg : ℂ, ‖sg‖ ≤ 2 ∧ 0 ≤ sg.re ∧ kapP s ^ 2 + Kc b2 s * w2 + Kc b3 s * (sgn e * (Complex.I * (η : ℂ) ^ 3) * sg) = 0
/-- type B2: `w2 = e i ξ^3 sg`, `sg^2` near 1 -/
def cndB2 (e : Bool) : Cnd := fun ξ _ _ w2 => ∃ sg : ℂ, ‖sg ^ 2 - 1‖ ≤ 1 / 3 ∧ 0 ≤ sg.re ∧ w2 = sgn e * (Complex.I * (ξ : ℂ) ^ 3) * sg
/-- the four conditions -/
def rtQ (b2 b3 : Bool) : Fin 4 → Cnd := ![cndA2 b2 b3 true, cndA2 b2 b3 false, cndB2 true, cndB2 false]

/-- one of the two signs has a real part that is not negative -/
theorem sg_sign (S : ℂ) : ∃ (e : Bool) (sg : ℂ), sg ^ 2 = S ^ 2 ∧ ‖sg‖ = ‖S‖ ∧ 0 ≤ sg.re ∧ S = sgn e * sg := by
  rcases le_total 0 S.re with c | c
  · exact ⟨true, S, rfl, rfl, c, by simp [sgn]⟩
  · exact ⟨false, -S, neg_sq S, norm_neg S, by rw [Complex.neg_re]; linarith, by simp [sgn]⟩

/-- **every solution satisfies one of the four conditions** -/
theorem root_cover2 {b2 b3 : Bool} {ξ η s : ℝ} {w2 w3 : ℂ} (hξ : 0 < ξ) (hη : 0 < η) (n2 : w2 ≠ 0) (n3 : w3 ≠ 0) (hL : RowL (kapP s ^ 2) (Kc b2 s) (Kc b3 s) w2 w3)
    (hC : RowC ((ξ ^ 2 : ℝ) : ℂ) ((η ^ 2 : ℝ) : ℂ) w2 w3) : ∃ q : Fin 4, rtQ b2 b3 q ξ η s w2 := by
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
  rcases le_total (1 / 4) ‖b‖ with c | c
  · -- type A2
    obtain ⟨S, hS⟩ : ∃ S, S = w3 / (Complex.I * (η : ℂ) ^ 3) := ⟨_, rfl⟩
    have hS' : Complex.I * (η : ℂ) ^ 3 * S = w3 := by rw [hS]; field_simp
    have h1 : S ^ 2 * b = -1 := by
      refine mul_left_cancel₀ (pow_ne_zero 6 y0) ?_
      have : w3 ^ 2 = -((η : ℂ) ^ 6 * S ^ 2) := by rw [← hS']; linear_combination ((η : ℂ) ^ 6 * S ^ 2) * I2
      rw [this] at hb'
      linear_combination -hb'
    have hn : ‖S‖ ≤ 2 := by
      have e : ‖S‖ ^ 2 * ‖b‖ = 1 := by rw [← norm_pow, ← norm_mul, h1, norm_neg, norm_one]
      have : ‖S‖ ^ 2 ≤ 2 ^ 2 := by nlinarith [sq_nonneg ‖S‖]
      exact le_of_sq_le_sq this (by norm_num)
    obtain ⟨e, sg, -, k1, k2, k3⟩ := sg_sign S
    have w : kapP s ^ 2 + Kc b2 s * w2 + Kc b3 s * (sgn e * (Complex.I * (η : ℂ) ^ 3) * sg) = 0 := by
      have : sgn e * (Complex.I * (η : ℂ) ^ 3) * sg = w3 := by rw [← hS', k3]; ring
      rw [this]; linear_combination hL
    cases e
    · exact ⟨1, sg, by rw [k1]; exact hn, k2, w⟩
    · exact ⟨0, sg, by rw [k1]; exact hn, k2, w⟩
  · -- type B2
    obtain ⟨S, hS⟩ : ∃ S, S = w2 / (Complex.I * (ξ : ℂ) ^ 3) := ⟨_, rfl⟩
    have hS' : Complex.I * (ξ : ℂ) ^ 3 * S = w2 := by rw [hS]; field_simp
    have h1 : S ^ 2 * (1 + b) = 1 := by
      refine mul_left_cancel₀ (pow_ne_zero 6 x0) ?_
      have e : (1 + b) = -a := by linear_combination hs
      rw [e]
      have : w2 ^ 2 = -((ξ : ℂ) ^ 6 * S ^ 2) := by rw [← hS']; linear_combination ((ξ : ℂ) ^ 6 * S ^ 2) * I2
      rw [this] at ha'
      linear_combination ha'
    have hn : ‖S ^ 2 - 1‖ ≤ 1 / 3 := by
      have e : (S ^ 2 - 1) * (1 + b) = -b := by linear_combination h1
      have e2 : ‖S ^ 2 - 1‖ * ‖1 + b‖ = ‖b‖ := by rw [← norm_mul, e, norm_neg]
      have e3 : 3 / 4 ≤ ‖1 + b‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-b)
        rw [norm_one, norm_neg, sub_neg_eq_add] at this
        linarith
      nlinarith [norm_nonneg (S ^ 2 - 1)]
    obtain ⟨e, sg, k0, -, k2, k3⟩ := sg_sign S
    have w : w2 = sgn e * (Complex.I * (ξ : ℂ) ^ 3) * sg := by rw [← hS', k3]; ring
    cases e
    · exact ⟨3, sg, by rw [k0]; exact hn, k2, w⟩
    · exact ⟨2, sg, by rw [k0]; exact hn, k2, w⟩

/-- the narrow start disc -/
theorem sg_disc2 {sg : ℂ} (h : ‖sg ^ 2 - 1‖ ≤ 1 / 3) (h0 : 0 ≤ sg.re) : ‖sg - 1‖ ≤ 47 / 256 := by
  have e : ‖sg - 1‖ * ‖sg + 1‖ = ‖sg ^ 2 - 1‖ := by rw [← norm_mul]; congr 1; ring
  have a1 : 1 ≤ ‖sg + 1‖ := by
    have := Complex.re_le_norm (sg + 1)
    rw [Complex.add_re, Complex.one_re] at this
    linarith
  have a2 : 2 - ‖sg - 1‖ ≤ ‖sg + 1‖ := by
    have := norm_sub_norm_le (2 : ℂ) (1 - sg)
    have e2 : (2 : ℂ) - (1 - sg) = sg + 1 := by ring
    have e3 : ‖(1 : ℂ) - sg‖ = ‖sg - 1‖ := norm_sub_rev _ _
    rw [e2, e3, Complex.norm_ofNat] at this
    exact this
  have r1 : ‖sg - 1‖ ≤ 1 / 3 := by nlinarith [norm_nonneg (sg - 1)]
  by_contra hc
  rw [not_le] at hc
  nlinarith [norm_nonneg (sg - 1)]

namespace Flt

variable {A : Type}

/-- a start disc: centre `c / 256`, radius `d / 256` -/
def stF (c d : ℕ) (K : FR → Option A) : Option A := cstF c 0 0 0 8 fun x => slkF x (Nat.add (Nat.shiftRight (Nat.shiftLeft d x.q) 8) 1) K

theorem stF_ok {c d : ℕ} {K : FR → Option A} {r : A} (h : stF c d K = some r) : ∃ S : FR, K S = some r ∧ ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo L35.y (μ p)) → ∀ sg : P → ℂ, (∀ p, ‖sg p - (c : ℂ) / 256‖ ≤ (d : ℝ) / 256) → HolF μ S sg := by
  unfold stF at h
  obtain ⟨x, h, H1⟩ := cstF_ok h
  obtain ⟨S, h, H2⟩ := slkF_ok h
  refine ⟨S, h, fun μ hμ sg hs => H2 μ hμ _ sg (H1 μ hμ) fun p => ?_⟩
  have e : ((Nat.add (Nat.shiftRight (Nat.shiftLeft d x.q) 8) 1 : ℕ) : ℝ) = ((d * 2 ^ x.q / 2 ^ 8 + 1 : ℕ) : ℝ) := by
    rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow]
  have ec : cstV c 0 0 0 8 = (c : ℂ) / 256 := by unfold cstV; push_cast; norm_num
  rw [e, ec]
  have e2 : (d : ℝ) / 256 * 2 ^ x.q ≤ ((d * 2 ^ x.q / 2 ^ 8 + 1 : ℕ) : ℝ) := by
    have : d * 2 ^ x.q < (d * 2 ^ x.q / 2 ^ 8 + 1) * 2 ^ 8 := by
      have := Nat.lt_div_mul_add (a := d * 2 ^ x.q) (b := 2 ^ 8) (by norm_num)
      rw [add_mul, one_mul]; exact this
    have h2 : ((d : ℝ) * 2 ^ x.q) < ((d * 2 ^ x.q / 2 ^ 8 + 1 : ℕ) : ℝ) * 2 ^ 8 := by exact_mod_cast this
    norm_num at h2 ⊢; linarith
  exact (mul_le_mul_of_nonneg_right (hs p) (by positivity)).trans e2

/-- the start disc of type A2: centre 0, radius 2 -/
def st0 (K : FR → Option A) : Option A := slkF (natF 0 28) (nat_lit 0x20000000) K

theorem st0_ok {K : FR → Option A} {r : A} (h : st0 K = some r) : ∃ S : FR, K S = some r ∧ ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo L35.y (μ p)) → ∀ sg : P → ℂ, (∀ p, ‖sg p‖ ≤ 2) → HolF μ S sg := by
  unfold st0 at h
  obtain ⟨S, h, H2⟩ := slkF_ok h
  refine ⟨S, h, fun μ hμ sg hs => H2 μ hμ _ sg (natF_ok hμ (by decide +kernel) (by decide +kernel)) fun p => ?_⟩
  have e : ‖sg p - ((0 : ℕ) : ℂ)‖ ≤ 2 := by rw [Nat.cast_zero, sub_zero]; exact hs p
  calc ‖sg p - ((0 : ℕ) : ℂ)‖ * 2 ^ (natF 0 28).q ≤ 2 * 2 ^ (natF 0 28).q := mul_le_mul_of_nonneg_right e (by positivity)
    _ = ((0x20000000 : ℕ) : ℝ) := by show (2 : ℝ) * 2 ^ 28 = _; norm_num

section Snd

variable {P : Type} {μ : P → ℕ → ℂ} {e : Bool} {a3 ib kk Kb ia : FR} {fa fb fk fA fB w w' sg : P → ℂ}

/-- start and `n` steps -/
def rtH (S : FR) (e : Bool) (a3 ib kk Kb ia : FR) (n : ℕ) (K : FR → FR → Option A) : Option A := fiR e ib kk Kb ia S fun V V' => itR e a3 ib kk Kb ia n V V' K

theorem rtH_ok {S : FR} {n : ℕ} {K : FR → FR → Option A} {r : A} (h : rtH S e a3 ib kk Kb ia n K = some r) : ∃ V V' : FR, K V V' = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo L35.y (μ p)) → (∀ p s, pr s = true → (μ p s).im = 0) → ∀ fa fb fk fA fB w w' sg : P → ℂ, HolF μ a3 fa → HolF μ ib (fun p => Complex.I * fb p) → HolF μ kk fk → HolF μ Kb fB → HolF μ ia (fun p => (fA p)⁻¹) →
      (∀ p, fA p ≠ 0) → (∀ p, fb p ≠ 0) → (∀ p, RtS e (fa p) (fb p) (fk p) (fA p) (fB p) (w p) (w' p) (sg p)) → HolF μ S sg → HolF μ V w ∧ HolF μ V' w' := by
  unfold rtH at h
  obtain ⟨V, V', h, H2⟩ := fiR_ok h
  obtain ⟨U, U', h, H3⟩ := itR_ok n h
  refine ⟨U, U', h, fun μ hμ hpr fa fb fk fA fB w w' sg ha hb hk hB hi nA nb R hs => ?_⟩
  obtain ⟨k1, k2⟩ := H2 μ hμ fa fb fk fA fB w w' sg hb hk hB hi nA R hs
  exact H3 μ hμ hpr _ _ _ _ _ _ _ _ ha hb hk hB hi nA nb R k1 k2

end Snd

/-- **the register of `w2` under the condition `q`** on the box `B`, `n` steps -/
def rtF2 (b2 b3 : Bool) (q : Fin 4) (n : ℕ) (B : MBox) (K : FR → Option A) : Option A :=
  onlyIf (Nat.ble 1 B.i1 && Nat.ble 1 B.i2) (coF B.k1 B.i1 tF1 fun X => coF B.k2 B.i2 tF2 fun Y => coF B.k3 B.i3 tF3 fun s => mulF X X fun x => mulF Y Y fun y => mulF x x fun xx => mulF xx x fun x3 => mulF y y fun yy => mulF yy y fun y3 =>
    cstF 0 0 1 0 0 fun I => mulF x X fun bx => mulF I bx fun ix => mulF y Y fun by' => mulF I by' fun iy => mulF I s fun iS => addF oneF iS fun kp => subF oneF iS fun km => mulF kp kp fun kk => mulF km km fun kb =>
      bsel (Nat.ble q.val 1) (invF (selF b2 kk kb) fun i2 => st0 fun S => rtH S (Nat.beq q.val 0) x3 iy kk (selF b3 kk kb) i2 n fun W2 _ => K W2)
        (invF (selF b3 kk kb) fun i3 => stF 256 47 fun S => rtH S (Nat.beq q.val 2) y3 ix kk (selF b2 kk kb) i3 n fun _ W2 => K W2))

end Flt

theorem rtQ_A {b2 b3 : Bool} {q : Fin 4} {ξ η s : ℝ} {w2 : ℂ} (h : rtQ b2 b3 q ξ η s w2) (hq : Nat.ble q.val 1 = true) :
    ∃ sg : ℂ, ‖sg‖ ≤ 2 ∧ 0 ≤ sg.re ∧ kapP s ^ 2 + Kc b2 s * w2 + Kc b3 s * (sgn (Nat.beq q.val 0) * (Complex.I * (η : ℂ) ^ 3) * sg) = 0 := by
  rcases q01 q hq with rfl | rfl <;> exact h
theorem rtQ_B {b2 b3 : Bool} {q : Fin 4} {ξ η s : ℝ} {w2 : ℂ} (h : rtQ b2 b3 q ξ η s w2) (hq : Nat.ble q.val 1 = false) :
    ∃ sg : ℂ, ‖sg ^ 2 - 1‖ ≤ 1 / 3 ∧ 0 ≤ sg.re ∧ w2 = sgn (Nat.beq q.val 2) * (Complex.I * (ξ : ℂ) ^ 3) * sg := by
  rcases q23 q hq with rfl | rfl <;> exact h

set_option maxHeartbeats 1000000 in
/-- **the program is right under its condition** -/
theorem rtF2_rg {A : Type} {b2 b3 : Bool} {q : Fin 4} {n : ℕ} {B : MBox} : RgOk b2 b3 (rtQ b2 b3 q) B (rtF2 (A := A) b2 b3 q n B) := by
  intro K r h
  unfold rtF2 at h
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
    obtain ⟨S, h, HSt⟩ := st0_ok h
    obtain ⟨V, V', h, H14⟩ := rtH_ok h
    refine ⟨V, h, fun p w2 w3 hL hC hP => ?_⟩
    obtain ⟨⟨gx, gy⟩, ⟨g3, g4⟩, g5, g6⟩ := main p
    obtain ⟨n2, g7⟩ := H13 _ (fun _ => p.mo) _ (g6 b2)
    -- the condition
    have hq' := rtQ_A hP hq
    obtain ⟨sg, k1, k2, k3⟩ := hq'
    have l := hL
    unfold RowL at l
    have c := hC
    unfold RowC at c
    have n3 := Kc_ne b3 (B.S p)
    have e3 : w3 = sgn (Nat.beq q.val 0) * (Complex.I * ((B.Y p : ℝ) : ℂ) ^ 3 * sg) := by
      refine mul_left_cancel₀ n3 ?_
      linear_combination l - k3
    refine (H14 (P := Unit) (fun _ => p.mu) (fun _ => p.mo) (hpr p) _ _ _ _ _ (fun _ => w2) (fun _ => w3) (fun _ => sg) g3 gy g5 (g6 b3) g7 n2 (fun _ => nY p) (fun _ => ⟨?_, ?_, e3, k2⟩) (HSt (P := Unit) (fun _ => p.mu) (fun _ => p.mo) (fun _ => sg) fun _ => k1)).1 ()
    · linear_combination l
    · push_cast at c ⊢; linear_combination c
  | false =>
    rw [hq, bsel_f] at h
    obtain ⟨j3, h, H13⟩ := invF_ok h
    obtain ⟨S, h, HSt⟩ := stF_ok h
    obtain ⟨V, V', h, H14⟩ := rtH_ok h
    refine ⟨V', h, fun p w2 w3 hL hC hP => ?_⟩
    obtain ⟨⟨gx, gy⟩, ⟨g3, g4⟩, g5, g6⟩ := main p
    obtain ⟨n2, g7⟩ := H13 _ (fun _ => p.mo) _ (g6 b3)
    have hq' := rtQ_B hP hq
    obtain ⟨sg, k1, k2, k3⟩ := hq'
    have l := hL
    unfold RowL at l
    have c := hC
    unfold RowC at c
    refine (H14 (P := Unit) (fun _ => p.mu) (fun _ => p.mo) (hpr p) _ _ _ _ _ (fun _ => w3) (fun _ => w2) (fun _ => sg) g4 gx g5 (g6 b2) g7 n2 (fun _ => nX p) (fun _ => ⟨?_, ?_, ?_, k2⟩) (HSt (P := Unit) (fun _ => p.mu) (fun _ => p.mo) (fun _ => sg) fun _ => by have := sg_disc2 k1 k2; norm_num; norm_num at this; exact this)).2 ()
    · linear_combination l
    · push_cast at c ⊢; linear_combination c
    · rw [k3]; ring

/-- **a part of a cell from the four conditions** -/
theorem cellN_of_root2 {b2 b3 : Bool} {n i j k : ℕ} (hj : 1 ≤ j) (hC : ∀ q, ClosedB b2 b3 (rtQ b2 b3 q) ⟨n, i, n, j, n, k⟩) : K40J.CellN n b2 b3 i j k := K40J.CellN.of_in fun ξ η s hp => by
  have p2 : (0 : ℝ) < 2 ^ n := by positivity
  have hB : (⟨n, i, n, j, n, k⟩ : MBox).Mem ξ η s :=
    ⟨⟨(div_le_iff₀ p2).mp hp.a0, (le_div_iff₀ p2).mp hp.a1⟩, ⟨(div_le_iff₀ p2).mp hp.b0, (le_div_iff₀ p2).mp hp.b1⟩, ⟨(div_le_iff₀ p2).mp hp.c0, (le_div_iff₀ p2).mp hp.c1⟩⟩
  have h2 : 0 < η := lt_of_lt_of_le (div_pos (by exact_mod_cast hj) p2) hp.b0
  have h1 : 0 < ξ := lt_of_lt_of_le h2 hp.le
  exact noW_of_closedC (rtQ b2 b3) (fun w2 w3 r => root_cover2 h1 h2 r.w2_ne r.w3_ne r.L r.C) fun q => hC q ξ η s hB hp.le h1 h2

end K40W

#print axioms K40W.root_cover2
#print axioms K40W.sg_disc2
#print axioms K40W.rtF2_rg
#print axioms K40W.cellN_of_root2

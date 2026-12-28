import K40J.ShRegV1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40G.SumV1` (hDiagLead1, 2026-12-23): sums of floating registers of very different size

`K40W.Flt.addF`, `subF` stop if the scales differ by more than 32 digits. In the scaled charts of the edge (powers of `eta`) such sums are the rule.
* `zeQ q`: 0 at the scale `q`; `negF`: the negative, no digits lost;
* `absF x x'`: the number of `x'`, smaller by more than 32 digits, goes into the rest of `x`;
* **`addG`, `subG`**: sum and difference for all scales, lemmas with the same words as `addF_ok`, `subF_ok`.
-/

namespace K40G

open K40W K40W.Flt PT PT.L35

/-- 0 at the scale `q` -/
def zeQ (q : ℕ) : FR := ⟨0, 0, 0, q⟩

theorem zeQ_ok {P : Type} {μ : P → ℕ → ℂ} (hμ : ∀ p, Mo y (μ p)) (q : ℕ) : HolF μ (zeQ q) (fun _ => 0) := by
  have e0 : Nat.shiftLeft 0 q = 0 := by rw [Nat.shiftLeft_eq', Nat.zero_shiftLeft]
  have h := natF_ok hμ (n := 0) (e := q) (by rw [e0]; rfl) (by rw [e0]; rfl)
  have e : natF 0 q = zeQ q := by unfold natF zeQ; rw [e0]
  rw [e] at h
  exact h.congr fun _ => Nat.cast_zero

variable {A : Type}

/-- the negative -/
def negF (x : FR) (k : FR → Option A) : Option A := subF (zeQ x.q) x k

theorem negF_ok {x : FR} {k : FR → Option A} {r : A} (h : negF x k = some r) : ∃ z : FR, k z = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ f : P → ℂ, HolF μ x f → HolF μ z (fun p => 0 - f p) := by
  obtain ⟨z, hz, H⟩ := subF_ok (show subF (zeQ x.q) x k = some r from h)
  exact ⟨z, hz, fun μ hμ f hf => H μ hμ _ f (zeQ_ok hμ x.q) hf⟩

/-- a number that is smaller by more than 32 digits goes into the rest -/
def absF (x x' : FR) (k : FR → Option A) : Option A := onlyIf (Nat.ble (tm x'.m) (nat_lit 0x1ffffffff)) (slkF x (nat_lit 1) k)

theorem absF_ok {x x' : FR} {k : FR → Option A} {r : A} (hd : x.q + 33 ≤ x'.q) (h : absF x x' k = some r) : ∃ z : FR, k z = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ f g s : P → ℂ, HolF μ x f → HolF μ x' g → (∀ p, ‖s p - f p‖ = ‖g p‖) → HolF μ z s := by
  unfold absF at h
  obtain ⟨c, h⟩ := onlyIf_ok h
  obtain ⟨z, hz, H⟩ := slkF_ok h
  refine ⟨z, hz, fun μ hμ f g s hf hg hs => H μ hμ f s hf fun p => ?_⟩
  have t := tot (hμ p) (hg p).1 (by norm_num)
  have c' : tm x'.m ≤ 0x1ffffffff := Nat.le_of_ble_eq_true c
  have c2 : (tm x'.m : ℝ) ≤ 2 ^ 33 := by
    have : (tm x'.m : ℝ) ≤ ((0x1ffffffff : ℕ) : ℝ) := by exact_mod_cast c'
    refine this.trans (by norm_num)
  obtain ⟨d, hd'⟩ : ∃ d, x'.q = x.q + 33 + d := ⟨x'.q - (x.q + 33), by omega⟩
  have e : (2 : ℝ) ^ x'.q = 2 ^ x.q * 2 ^ 33 * 2 ^ d := by rw [hd', pow_add, pow_add]
  rw [hs p]
  have n0 : 0 ≤ ‖g p‖ * 2 ^ x.q := by positivity
  have d1 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have k1 : ‖g p‖ * 2 ^ x.q * 2 ^ 33 ≤ 2 ^ 33 := by
    calc ‖g p‖ * 2 ^ x.q * 2 ^ 33 ≤ ‖g p‖ * 2 ^ x.q * 2 ^ 33 * 2 ^ d := le_mul_of_one_le_right (by positivity) d1
      _ = ‖g p‖ * 2 ^ x'.q := by rw [e]; ring
      _ ≤ _ := t.trans c2
  have k2 : ‖g p‖ * 2 ^ x.q ≤ 1 := by
    have h33 : (0 : ℝ) < 2 ^ 33 := by positivity
    by_contra hc
    push_neg at hc
    nlinarith
  exact k2.trans (by norm_num)

/-- **sum, any scales** -/
def addG (x x' : FR) (k : FR → Option A) : Option A :=
  bsel (Nat.ble x.q x'.q) (bsel (Nat.ble (Nat.add x.q (nat_lit 33)) x'.q) (absF x x' k) (addF x x' k)) (bsel (Nat.ble (Nat.add x'.q (nat_lit 33)) x.q) (absF x' x k) (addF x x' k))

theorem addG_ok {x x' : FR} {k : FR → Option A} {r : A} (h : addG x x' k = some r) : ∃ z : FR, k z = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ f g : P → ℂ, HolF μ x f → HolF μ x' g → HolF μ z (fun p => f p + g p) := by
  unfold addG at h
  cases c : Nat.ble x.q x'.q with
  | true =>
    rw [c, bsel_t] at h
    cases c' : Nat.ble (Nat.add x.q (nat_lit 33)) x'.q with
    | true =>
      rw [c', bsel_t] at h
      obtain ⟨z, hz, H⟩ := absF_ok (Nat.le_of_ble_eq_true c') h
      exact ⟨z, hz, fun μ hμ f g hf hg => H μ hμ f g _ hf hg fun p => by rw [add_sub_cancel_left]⟩
    | false => rw [c', bsel_f] at h; exact addF_ok h
  | false =>
    rw [c, bsel_f] at h
    cases c' : Nat.ble (Nat.add x'.q (nat_lit 33)) x.q with
    | true =>
      rw [c', bsel_t] at h
      obtain ⟨z, hz, H⟩ := absF_ok (Nat.le_of_ble_eq_true c') h
      exact ⟨z, hz, fun μ hμ f g hf hg => H μ hμ g f _ hg hf fun p => by rw [add_sub_cancel_right]⟩
    | false => rw [c', bsel_f] at h; exact addF_ok h

/-- **difference, any scales** -/
def subG (x x' : FR) (k : FR → Option A) : Option A :=
  bsel (Nat.ble x.q x'.q) (bsel (Nat.ble (Nat.add x.q (nat_lit 33)) x'.q) (absF x x' k) (subF x x' k)) (bsel (Nat.ble (Nat.add x'.q (nat_lit 33)) x.q) (negF x' fun w => onlyIf (Nat.ble (Nat.add w.q (nat_lit 33)) x.q) (absF w x k)) (subF x x' k))

theorem subG_ok {x x' : FR} {k : FR → Option A} {r : A} (h : subG x x' k = some r) : ∃ z : FR, k z = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ f g : P → ℂ, HolF μ x f → HolF μ x' g → HolF μ z (fun p => f p - g p) := by
  unfold subG at h
  cases c : Nat.ble x.q x'.q with
  | true =>
    rw [c, bsel_t] at h
    cases c' : Nat.ble (Nat.add x.q (nat_lit 33)) x'.q with
    | true =>
      rw [c', bsel_t] at h
      obtain ⟨z, hz, H⟩ := absF_ok (Nat.le_of_ble_eq_true c') h
      exact ⟨z, hz, fun μ hμ f g hf hg => H μ hμ f g _ hf hg fun p => by rw [sub_sub_cancel_left, norm_neg]⟩
    | false => rw [c', bsel_f] at h; exact subF_ok h
  | false =>
    rw [c, bsel_f] at h
    cases c' : Nat.ble (Nat.add x'.q (nat_lit 33)) x.q with
    | true =>
      rw [c', bsel_t] at h
      obtain ⟨w, h, H1⟩ := negF_ok h
      obtain ⟨c2, h⟩ := onlyIf_ok h
      obtain ⟨z, hz, H⟩ := absF_ok (Nat.le_of_ble_eq_true c2) h
      exact ⟨z, hz, fun μ hμ f g hf hg => H μ hμ _ f _ (H1 μ hμ g hg) hf fun p => by congr 1; ring⟩
    | false => rw [c', bsel_f] at h; exact subF_ok h

end K40G

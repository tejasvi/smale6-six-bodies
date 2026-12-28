import K40G.FastV1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
set_option maxHeartbeats 1600000

/-!
# `K40SF.RegV1` (k40Cov1, 2026-12-23): a difference of registers for all scales, and tests of sizes

* `subR`, `subTR`: as `K40G.subG`, `K40G.subT`, without the gap at scales that differ by 33 digits (small number minus large number);
* `leR x p q`: `|z| <= p / q`; `ltO x`: `|z| < 1`; `n12F`: the last condition of the disc near12;
* the end tests of the leaves with their meaning.
-/

namespace K40SF

open K40G K40W K40W.Flt K40J.Sh PT PT.L35 TrivSqZeroExt

variable {A : Type}

/-! ## 1. the difference -/

def subR (x x' : FR) (k : FR → Option A) : Option A := bsel (Nat.ble (Nat.add x'.q (nat_lit 33)) x.q) (negF x' fun w => addG x w k) (subG x x' k)

theorem subR_ok {x x' : FR} {k : FR → Option A} {r : A} (h : subR x x' k = some r) : ∃ z : FR, k z = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ f g : P → ℂ, HolF μ x f → HolF μ x' g → HolF μ z (fun p => f p - g p) := by
  unfold subR at h
  cases c : Nat.ble (Nat.add x'.q (nat_lit 33)) x.q with
  | true =>
    rw [c, bsel_t] at h
    obtain ⟨w, h, H1⟩ := negF_ok h
    obtain ⟨z, h, H2⟩ := addG_ok h
    exact ⟨z, h, fun μ hμ f g hf hg => (H2 μ hμ f _ hf (H1 μ hμ g hg)).congr fun p => by ring⟩
  | false => rw [c, bsel_f] at h; exact subG_ok h

def subOR (o o' : Option FR) (K : Option FR → Option A) : Option A :=
  match o, o' with
  | none, none => K none
  | none, some d => negF d fun z => K (some z)
  | some d, none => K (some d)
  | some d, some d' => subR d d' fun z => K (some z)

theorem subOR_ok {o o' : Option FR} {K : Option FR → Option A} {r : A} (h : subOR o o' K = some r) : ∃ z, K z = some r ∧ ∀ μ : ℕ → ℂ, Mo y μ → ∀ a b : ℂ, HoO μ o a → HoO μ o' b → HoO μ z (a - b) := by
  cases o with
  | none => cases o' with
    | none => exact ⟨none, h, fun μ _ a b ha hb => by have e : a = 0 := ha; have e' : b = 0 := hb; show a - b = 0; rw [e, e', sub_zero]⟩
    | some d =>
      obtain ⟨z, hz, H⟩ := negF_ok (show negF d (fun z => K (some z)) = some r from h)
      exact ⟨some z, hz, fun μ hμ a b ha hb => by have e : a = 0 := ha; rw [e]; exact H (fun _ : Unit => μ) (fun _ => hμ) (fun _ => b) hb⟩
  | some d => cases o' with
    | none => exact ⟨some d, h, fun μ _ a b ha hb => by have e : b = 0 := hb; rw [e, sub_zero]; exact ha⟩
    | some d' =>
      obtain ⟨z, hz, H⟩ := subR_ok (show subR d d' (fun z => K (some z)) = some r from h)
      exact ⟨some z, hz, fun μ hμ a b ha hb => H (fun _ : Unit => μ) (fun _ => hμ) (fun _ => a) (fun _ => b) ha hb⟩

def subTR (x x' : TR) (K : TR → Option A) : Option A := subR x.v x'.v fun v => subOR x.d1 x'.d1 fun d1 => subOR x.d2 x'.d2 fun d2 => K ⟨v, d1, d2⟩

theorem subTR_ok {x x' : TR} {K : TR → Option A} {r : A} (h : subTR x x' K = some r) : ∃ t, K t = some r ∧ ∀ μ : ℕ → ℂ, Mo y μ → ∀ a b : D2, HoT μ x a → HoT μ x' b → HoT μ t (a - b) := by
  unfold subTR at h
  obtain ⟨v, h, H⟩ := subR_ok h
  obtain ⟨d1, h, H1⟩ := subOR_ok h
  obtain ⟨d2, h, H2⟩ := subOR_ok h
  exact ⟨_, h, fun μ hμ a b ha hb => ⟨H (fun _ : Unit => μ) (fun _ => hμ) _ _ ha.v hb.v, H1 μ hμ _ _ ha.d1 hb.d1, H2 μ hμ _ _ ha.d2 hb.d2⟩⟩

/-! ## 2. sizes -/

/-- `|z| <= p / q` -/
def leR (x : FR) (p q : ℕ) : Bool := Nat.ble (Nat.mul q (tm x.m)) (Nat.mul p (Nat.pow 2 x.q))
/-- `|z| < 1` -/
def ltO (x : FR) : Bool := Nat.blt (tm x.m) (Nat.pow 2 x.q)
/-- `B (Y + 1/512) ^ 2 <= 1` for `|y| <= Y`, `|b| <= B` -/
def n12F (y b : FR) : Bool := Nat.ble (Nat.mul (tm b.m) (Nat.pow (Nat.add (Nat.mul 512 (tm y.m)) (Nat.pow 2 y.q)) 2)) (Nat.mul (Nat.pow 2 b.q) (Nat.pow (Nat.mul 512 (Nat.pow 2 y.q)) 2))

variable {μ : ℕ → ℂ} {x : FR} {z : ℂ}

theorem szF (hμ : Mo y μ) (h : Ho μ x z) : ‖z‖ * 2 ^ x.q ≤ (tm x.m : ℝ) := tot hμ (h ()).1 (by norm_num)

theorem leR_ok (hμ : Mo y μ) (h : Ho μ x z) {p q : ℕ} (hq : 0 < q) (c : leR x p q = true) : ‖z‖ ≤ (p : ℝ) / q := by
  have t := szF hμ h
  have k : q * tm x.m ≤ p * 2 ^ x.q := Nat.le_of_ble_eq_true c
  have k' : (q : ℝ) * (tm x.m : ℝ) ≤ p * 2 ^ x.q := by exact_mod_cast k
  have q0 : (0 : ℝ) < q := by exact_mod_cast hq
  have e : (0 : ℝ) < 2 ^ x.q := by positivity
  rw [le_div_iff₀ q0]
  refine le_of_mul_le_mul_right ?_ e
  calc ‖z‖ * q * 2 ^ x.q = q * (‖z‖ * 2 ^ x.q) := by ring
    _ ≤ q * (tm x.m : ℝ) := mul_le_mul_of_nonneg_left t q0.le
    _ ≤ _ := k'

theorem ltO_ok (hμ : Mo y μ) (h : Ho μ x z) (c : ltO x = true) : ‖z‖ < 1 := by
  have t := szF hμ h
  have k : tm x.m < 2 ^ x.q := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true c)
  have k' : (tm x.m : ℝ) < 2 ^ x.q := by exact_mod_cast k
  have e : (0 : ℝ) < 2 ^ x.q := by positivity
  by_contra hc
  rw [not_lt] at hc
  have : (1 : ℝ) * 2 ^ x.q ≤ ‖z‖ * 2 ^ x.q := mul_le_mul_of_nonneg_right hc e.le
  linarith

theorem n12F_ok (hμ : Mo y μ) (h : Ho μ x z) {b : FR} {w : ℂ} (h' : Ho μ b w) (c : n12F x b = true) : ‖w‖ * (‖z‖ + 1 / 512) ^ 2 ≤ 1 := by
  have t := szF hμ h
  have t' := szF hμ h'
  have k : tm b.m * (512 * tm x.m + 2 ^ x.q) ^ 2 ≤ 2 ^ b.q * (512 * 2 ^ x.q) ^ 2 := Nat.le_of_ble_eq_true c
  have k' : (tm b.m : ℝ) * (512 * (tm x.m : ℝ) + 2 ^ x.q) ^ 2 ≤ 2 ^ b.q * (512 * 2 ^ x.q) ^ 2 := by exact_mod_cast k
  have e : (0 : ℝ) < 2 ^ x.q := by positivity
  have e' : (0 : ℝ) < 2 ^ b.q := by positivity
  have p : (0 : ℝ) < 2 ^ b.q * (512 * 2 ^ x.q) ^ 2 := by positivity
  refine le_of_mul_le_mul_right ?_ p
  calc ‖w‖ * (‖z‖ + 1 / 512) ^ 2 * (2 ^ b.q * (512 * 2 ^ x.q) ^ 2) = (‖w‖ * 2 ^ b.q) * (512 * (‖z‖ * 2 ^ x.q) + 2 ^ x.q) ^ 2 := by ring
    _ ≤ (tm b.m : ℝ) * (512 * (tm x.m : ℝ) + 2 ^ x.q) ^ 2 := by
        refine mul_le_mul t' (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity) (by positivity)
        linarith
    _ ≤ _ := k'
    _ = _ := by ring

/-! ## 3. the end tests -/

theorem h1_ok {a : FR} (h : some (ltO a) = some true) (hμ : Mo y μ) (ha : Ho μ a z) : ‖(cC z).fst‖ < 1 := ltO_ok hμ ha (Option.some.inj h)

theorem sp_ok {a b : FR} {x y' : ℂ} (h : onlyIf (leR a 1 40) (some (leR b 1 40)) = some true) (hμ : Mo y μ) (ha : Ho μ a x) (hb : Ho μ b y') : ‖(cC x).fst‖ ≤ 1 / 40 ∧ ‖(cC y').fst‖ ≤ 1 / 40 := by
  obtain ⟨c1, h⟩ := onlyIf_ok h
  have k1 := leR_ok hμ ha (by norm_num) c1
  have k2 := leR_ok hμ hb (by norm_num) (Option.some.inj h)
  push_cast at k1 k2
  exact ⟨k1, k2⟩

/-- the tests of the region of the energy bound -/
def tP (a b c d : FR) : Option Bool := onlyIf (leR a 1 1) (onlyIf (leR b 9 2) (onlyIf (leR c 1 2) (some (leR d 1 8))))
theorem tP_ok {a b c d : FR} {za zb zc zd : ℂ} (h : tP a b c d = some true) (hμ : Mo y μ) (ha : Ho μ a za) (hb : Ho μ b zb) (hc : Ho μ c zc) (hd : Ho μ d zd) :
    ‖(cC za).fst‖ ≤ 1 ∧ ‖(cC zb).fst‖ ≤ 9 / 2 ∧ ‖(cC zc).fst‖ ≤ 1 / 2 ∧ ‖(cC zd).fst‖ ≤ 1 / 8 := by
  unfold tP at h
  obtain ⟨c1, h⟩ := onlyIf_ok h
  obtain ⟨c2, h⟩ := onlyIf_ok h
  obtain ⟨c3, h⟩ := onlyIf_ok h
  have k1 := leR_ok hμ ha (by norm_num) c1
  have k2 := leR_ok hμ hb (by norm_num) c2
  have k3 := leR_ok hμ hc (by norm_num) c3
  have k4 := leR_ok hμ hd (by norm_num) (Option.some.inj h)
  push_cast at k1 k2 k3 k4
  exact ⟨by rw [div_one] at k1; exact k1, k2, k3, k4⟩

/-- the tests of the inner disc near12 -/
def tQ (a b c d e : FR) : Option Bool := onlyIf (leR a 1 4) (onlyIf (leR b 9 8) (onlyIf (leR d 1 1024) (some (n12F c e))))
theorem tQ_ok {a b c d e : FR} {za zb zc zd ze : ℂ} (h : tQ a b c d e = some true) (hμ : Mo y μ) (ha : Ho μ a za) (hb : Ho μ b zb) (hc : Ho μ c zc) (hd : Ho μ d zd) (he : Ho μ e ze) :
    ‖(cC za).fst‖ ≤ 1 / 4 ∧ ‖(cC zb).fst‖ ≤ 9 / 8 ∧ ‖(cC zd).fst‖ ≤ 1 / 1024 ∧ ‖(cC ze).fst‖ * (‖(cC zc).fst‖ + 1 / 512) ^ 2 ≤ 1 := by
  unfold tQ at h
  obtain ⟨c1, h⟩ := onlyIf_ok h
  obtain ⟨c2, h⟩ := onlyIf_ok h
  obtain ⟨c3, h⟩ := onlyIf_ok h
  have k1 := leR_ok hμ ha (by norm_num) c1
  have k2 := leR_ok hμ hb (by norm_num) c2
  have k3 := leR_ok hμ hd (by norm_num) c3
  push_cast at k1 k2 k3
  exact ⟨k1, k2, k3, n12F_ok hμ hc he (Option.some.inj h)⟩

end K40SF

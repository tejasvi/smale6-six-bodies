import K40G.SpCellV1
import K40G.S0RgV1

set_option autoImplicit false
set_option maxRecDepth 100000

/-! # `K40PD.TstV1` (stripLow1, 2026-12-23): the third term of the relation is smaller than `T1 + T2` and `T1 - T2`, by sizes alone (`K40G.frB`: `|B| ^ 2 < |s| ^ 3 |x| ^ 2`): no root, no inverse of `s`;
`gt40`: a number larger than `1/40`, `ouF`: a number outside the disc of radius `16 / 2 ^ sh`, both by the lower bound of the size -/

namespace K40PD

open K40G K40W K40W.Flt K40J.Sh PT PT.L35 TrivSqZeroExt

def frT (p n B s : FR) : Option Bool := onlyIf (frB (tm B.m) B.q (lo s) s.q (lo p) p.q) (onlyIf (frB (tm B.m) B.q (lo s) s.q (lo n) n.q) (some true))

theorem frT_ok {μ : ℕ → ℂ} (hμ : Mo y μ) {p n B s : FR} {zp zn zB zs : ℂ} (h : frT p n B s = some true) (hp : Ho μ p zp) (hn : Ho μ n zn) (hB : Ho μ B zB) (hs : Ho μ s zs) :
    ‖zB‖ ^ 2 < ‖zs‖ ^ 3 * ‖zp‖ ^ 2 ∧ ‖zB‖ ^ 2 < ‖zs‖ ^ 3 * ‖zn‖ ^ 2 := by
  unfold frT at h
  obtain ⟨c1, h⟩ := onlyIf_ok h
  obtain ⟨c2, h⟩ := onlyIf_ok h
  exact ⟨frB_ok hμ c1 hB hs hp, frB_ok hμ c2 hB hs hn⟩

/-- `1/40 < |z|` -/
def gt40 (x : FR) : Bool := Nat.blt (Nat.pow 2 x.q) (Nat.mul 40 (lo x))

theorem gt40_ok {μ : ℕ → ℂ} {a : FR} {z : ℂ} (h : some (gt40 a) = some true) (hμ : Mo y μ) (ha : Ho μ a z) : 1 / 40 < ‖(cC z).fst‖ := by
  have k : 2 ^ a.q < 40 * lo a := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true (Option.some.inj h))
  have k' : (2 : ℝ) ^ a.q < 40 * (lo a : ℝ) := by exact_mod_cast k
  have t := lo_le hμ ha
  show 1 / 40 < ‖z‖
  have e : (0 : ℝ) < 2 ^ a.q := by positivity
  by_contra hc
  have := mul_le_mul_of_nonneg_right (not_lt.mp hc) e.le
  linarith

/-- `16 / 2 ^ sh < |z|` -/
def ouF (sh : ℕ) (x : FR) : Bool := Nat.blt (Nat.mul 16 (Nat.pow 2 x.q)) (Nat.mul (Nat.pow 2 sh) (lo x))

theorem ouF_ok {μ : ℕ → ℂ} {sh : ℕ} {a : FR} {z : ℂ} (h : some (ouF sh a) = some true) (hμ : Mo y μ) (ha : Ho μ a z) : 16 < ‖z‖ * 2 ^ sh := by
  have k : 16 * 2 ^ a.q < 2 ^ sh * lo a := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true (Option.some.inj h))
  have k' : (16 : ℝ) * 2 ^ a.q < 2 ^ sh * (lo a : ℝ) := by exact_mod_cast k
  have t := lo_le hμ ha
  have e : (0 : ℝ) < 2 ^ a.q := by positivity
  have p : (0 : ℝ) < 2 ^ sh := by positivity
  have t' := mul_le_mul_of_nonneg_left t p.le
  by_contra hc
  have := mul_le_mul_of_nonneg_right (not_lt.mp hc) e.le
  nlinarith

end K40PD

import K40PD.TstV1
import K40SF.RegV1

set_option autoImplicit false
set_option maxRecDepth 100000

/-! # `K40PD.TstV2` (stripLow1, 2026-12-23): the third term of the relation is smaller OR larger than `T1 + T2` and `T1 - T2`, by sizes alone

`frU`: `|s| ^ 3 |x| ^ 2 < |B| ^ 2`; `feT`, **`feT_ok`**: `|B| ^ 2` is not `|s| ^ 3 |x| ^ 2` for both sums: no root, no inverse of `s`; `s` may be 0. -/

namespace K40PD

open K40G K40W K40W.Flt K40J.Sh PT PT.L35 TrivSqZeroExt

def frU (us qs ux qx lb qb : ℕ) : Bool := Nat.blt (Nat.shiftLeft (Nat.mul (Nat.pow us 3) (Nat.pow ux 2)) (Nat.mul 2 qb)) (Nat.shiftLeft (Nat.pow lb 2) (Nat.add (Nat.mul 3 qs) (Nat.mul 2 qx)))

theorem frU_ok {μ : ℕ → ℂ} (hμ : Mo y μ) {s x B : FR} {zs zx zB : ℂ} (h : frU (tm s.m) s.q (tm x.m) x.q (lo B) B.q = true) (hs : Ho μ s zs) (hx : Ho μ x zx) (hB : Ho μ B zB) : ‖zs‖ ^ 3 * ‖zx‖ ^ 2 < ‖zB‖ ^ 2 := by
  have h1 : tm s.m ^ 3 * tm x.m ^ 2 * 2 ^ (2 * B.q) < lo B ^ 2 * 2 ^ (3 * s.q + 2 * x.q) := by
    have := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h)
    rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq] at this; exact this
  have h2 : (tm s.m : ℝ) ^ 3 * (tm x.m : ℝ) ^ 2 * 2 ^ (2 * B.q) < (lo B : ℝ) ^ 2 * 2 ^ (3 * s.q + 2 * x.q) := by exact_mod_cast h1
  have us := K40SF.szF hμ hs; have ux := K40SF.szF hμ hx; have lB := lo_le hμ hB
  have ps : (0 : ℝ) < 2 ^ s.q := by positivity
  have px : (0 : ℝ) < 2 ^ x.q := by positivity
  have pB : (0 : ℝ) < 2 ^ B.q := by positivity
  have a1 : (‖zs‖ * 2 ^ s.q) ^ 3 * (‖zx‖ * 2 ^ x.q) ^ 2 ≤ (tm s.m : ℝ) ^ 3 * (tm x.m : ℝ) ^ 2 := by gcongr
  have a2 : (lo B : ℝ) ^ 2 ≤ (‖zB‖ * 2 ^ B.q) ^ 2 := by gcongr
  have p : (0 : ℝ) < 2 ^ (3 * s.q + 2 * x.q) * 2 ^ (2 * B.q) := by positivity
  refine lt_of_mul_lt_mul_right ?_ p.le
  calc ‖zs‖ ^ 3 * ‖zx‖ ^ 2 * (2 ^ (3 * s.q + 2 * x.q) * 2 ^ (2 * B.q)) = (‖zs‖ * 2 ^ s.q) ^ 3 * (‖zx‖ * 2 ^ x.q) ^ 2 * 2 ^ (2 * B.q) := by rw [pow_add, mul_comm 3 s.q, mul_comm 2 x.q, pow_mul, pow_mul]; ring
    _ ≤ (tm s.m : ℝ) ^ 3 * (tm x.m : ℝ) ^ 2 * 2 ^ (2 * B.q) := mul_le_mul_of_nonneg_right a1 (by positivity)
    _ < (lo B : ℝ) ^ 2 * 2 ^ (3 * s.q + 2 * x.q) := h2
    _ ≤ (‖zB‖ * 2 ^ B.q) ^ 2 * 2 ^ (3 * s.q + 2 * x.q) := mul_le_mul_of_nonneg_right a2 (by positivity)
    _ = ‖zB‖ ^ 2 * (2 ^ (3 * s.q + 2 * x.q) * 2 ^ (2 * B.q)) := by rw [mul_pow, mul_comm 2 B.q, pow_mul]; ring

/-- smaller or larger -/
def feB (x B s : FR) : Bool := bsel (frB (tm B.m) B.q (lo s) s.q (lo x) x.q) true (frU (tm s.m) s.q (tm x.m) x.q (lo B) B.q)

theorem feB_ok {μ : ℕ → ℂ} (hμ : Mo y μ) {s x B : FR} {zs zx zB : ℂ} (h : feB x B s = true) (hs : Ho μ s zs) (hx : Ho μ x zx) (hB : Ho μ B zB) : ‖zB‖ ^ 2 ≠ ‖zs‖ ^ 3 * ‖zx‖ ^ 2 := by
  unfold feB at h
  cases e : frB (tm B.m) B.q (lo s) s.q (lo x) x.q with
  | true => exact (frB_ok hμ e hB hs hx).ne
  | false => rw [e, bsel_f] at h; exact (frU_ok hμ h hs hx hB).ne'

def feT (p n B s : FR) : Option Bool := onlyIf (feB p B s) (onlyIf (feB n B s) (some true))

theorem feT_ok {μ : ℕ → ℂ} (hμ : Mo y μ) {p n B s : FR} {zp zn zB zs : ℂ} (h : feT p n B s = some true) (hp : Ho μ p zp) (hn : Ho μ n zn) (hB : Ho μ B zB) (hs : Ho μ s zs) :
    ‖zB‖ ^ 2 ≠ ‖zs‖ ^ 3 * ‖zp‖ ^ 2 ∧ ‖zB‖ ^ 2 ≠ ‖zs‖ ^ 3 * ‖zn‖ ^ 2 := by
  unfold feT at h
  obtain ⟨c1, h⟩ := onlyIf_ok h
  obtain ⟨c2, h⟩ := onlyIf_ok h
  exact ⟨feB_ok hμ c1 hs hp hB, feB_ok hμ c2 hs hn hB⟩

end K40PD

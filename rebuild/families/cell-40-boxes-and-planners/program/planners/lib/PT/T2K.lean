import PT.T2vs
import PT.T1cs

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

/-! # PT.T2K (k40Tm4, 2026-12-23): packed Taylor evaluator, part 20: scaling of the letters for the test T2 and the use of one variant with signed letters -/

namespace PT

open Finset

/-! ## the scalar `lam^3 / 2^E` with 28 fraction bits -/

def kps (c E : ℕ) : ℕ := Nat.shiftRight (Nat.mul c (nat_lit 16)) E
def kph (E : ℕ) : ℕ := Nat.shiftRight (nat_lit 35184372088832) E
def kpn (k1 k2 h : ℕ) : ℕ := mdl (adf k1 h) (adf k2 h)
/-- an exponent, multiple of 3, that brings a number below 1 (units `2^-24`) -/
def esc (n : ℕ) : ℕ :=
  iteN (Nat.ble n (nat_lit 16777216)) (nat_lit 0) (iteN (Nat.ble n (nat_lit 134217728)) (nat_lit 3) (iteN (Nat.ble n (nat_lit 1073741824)) (nat_lit 6) (iteN (Nat.ble n (nat_lit 8589934592)) (nat_lit 9)
    (iteN (Nat.ble n (nat_lit 68719476736)) (nat_lit 12) (iteN (Nat.ble n (nat_lit 549755813888)) (nat_lit 15) (nat_lit 18))))))

theorem esc_le (n : ℕ) : esc n ≤ 45 := by
  unfold esc iteN
  cases Nat.ble n (nat_lit 16777216) <;> cases Nat.ble n (nat_lit 134217728) <;> cases Nat.ble n (nat_lit 1073741824) <;> cases Nat.ble n (nat_lit 8589934592) <;> cases Nat.ble n (nat_lit 68719476736) <;>
    cases Nat.ble n (nat_lit 549755813888) <;> exact (by decide)

theorem kap_ok {c1 c2 E : ℕ} {x y : ℤ} (h1 : (c1 : ℤ) = ((2199023255552 : ℕ) : ℤ) + x) (h2 : (c2 : ℤ) = ((2199023255552 : ℕ) : ℤ) + y) (hn : Nat.add (adf c1 2199023255552) (adf c2 2199023255552) ≤ 2 ^ 43) (hE : E ≤ 45) :
    ∃ x' y' : ℤ, ((kps c1 E : ℕ) : ℤ) = ((kph E : ℕ) : ℤ) + x' ∧ ((kps c2 E : ℕ) : ℤ) = ((kph E : ℕ) : ℤ) + y' ∧ kps c1 E ≤ 2 ^ 64 ∧ kps c2 E ≤ 2 ^ 64 ∧ kph E ≤ 2 ^ 64 ∧
      x' ^ 2 + y' ^ 2 ≤ ((kpn (kps c1 E) (kps c2 E) (kph E) : ℕ) : ℤ) ^ 2 ∧
      ∀ Y : ℂ, ‖Y‖ ≤ 640 → ‖((x : ℂ) + (y : ℂ) * Complex.I) / 2 ^ 24 / 2 ^ E * Y - ((x' : ℂ) + (y' : ℂ) * Complex.I) * (Y / 2 ^ 28)‖ * 2 ^ 28 ≤ ((2048 : ℕ) : ℝ) := by
  have hd : 2 ^ E ∣ 2199023255552 * 16 := by rw [show 2199023255552 * 16 = 2 ^ 45 by norm_num]; exact pow_dvd_pow 2 hE
  have hH : kph E = Nat.shiftRight (Nat.mul 2199023255552 (nat_lit 16)) E := rfl
  obtain ⟨x', a1, a2, a3⟩ := kap_sh h1 hd
  obtain ⟨y', b1, b2, b3⟩ := kap_sh h2 hd
  have hn1 : adf c1 2199023255552 + adf c2 2199023255552 ≤ 2 ^ 43 := hn
  have le : ∀ c, c ≤ 2 ^ 44 → kps c E ≤ 2 ^ 64 := fun c hc => by
    have e : kps c E = c * 16 / 2 ^ E := Nat.shiftRight_eq_div_pow _ _
    rw [e]; exact (Nat.div_le_self _ _).trans ((Nat.mul_le_mul_right _ hc).trans (by norm_num))
  have cl : ∀ c, adf c 2199023255552 ≤ 2 ^ 43 → c ≤ 2 ^ 44 := fun c hc => by
    have : c - 2199023255552 + (2199023255552 - c) ≤ 2 ^ 43 := hc
    omega
  refine ⟨x', y', a1, b1, le _ (cl _ (by omega)), le _ (cl _ (by omega)), ?_, ?_, fun Y hY => kap_err a2 a3 b2 b3 hY⟩
  · have e : kph E = 35184372088832 / 2 ^ E := Nat.shiftRight_eq_div_pow _ _
    rw [e]; exact (Nat.div_le_self _ _).trans (by norm_num)
  · unfold kpn
    rw [adf_eq (l := kps c1 E) (H := kph E) (x := x') a1, adf_eq (l := kps c2 E) (H := kph E) (x := y') b1]; exact mdl_ge x' y'

/-- `lam^3` from the offset coded cube -/
theorem cube_lam {x y a b : ℤ} (h : ((x : ℂ) + (y : ℂ) * Complex.I) = ((a : ℂ) + (b : ℂ) * Complex.I) ^ 3) : ((x : ℂ) + (y : ℂ) * Complex.I) / 2 ^ 24 = ((a : ℂ) / 2 ^ 8 + (b : ℂ) * Complex.I / 2 ^ 8) ^ 3 := by
  rw [h]; ring

namespace T2v

open PT.L35

/-- **one variant with signed letters**: `el`, `ei` the signs of `Tl`, `Ti`, scale `2^-E`: `kP` kills equal signs, `kM` different signs -/
theorem var_use {x : V2I} (hD : ckD x = true) {μ : ℕ → ℂ} (h : Mo y μ) (hpr : ∀ s, pr s = true → (μ s).im = 0) {den g tl ti qh xx cl ci w : ℂ} {E : ℕ} (HI : InV x μ den g (tl / 2 ^ E) (ti / 2 ^ E) qh xx cl ci w) {m V : ℝ}
    {S K M P : ℝ} (HN : NumV x S K M P) {b1 b2 : ℕ} (hy1 : x.y1 = b1 + E) (hy2 : x.y2 = b2 + 2 * E) (hV : 0 < V) (hH : HoelB S K M P (|m| * 2 ^ b1 / 2 ^ 40) (V * 2 ^ b2 / 2 ^ 100)) {el ei : ℂ} (hel : el = 1 ∨ el = -1)
    (hei : ei = 1 ∨ ei = -1) (e1 : (m : ℂ) * den = g * (el * tl - ei * ti)) (e2 : (V : ℂ) * xx ^ 3 = qh ^ 3 * (cl * (el * tl) - ci * (ei * ti) + m * w) ^ 2) : (kP x = true → el ≠ ei) ∧ (kM x = true → el = ei) := by
  have hp : (0 : ℝ) < 2 ^ E := by positivity
  have hc : (2 : ℂ) ^ E ≠ 0 := pow_ne_zero _ two_ne_zero
  have hV' : 0 < V / (2 ^ E) ^ 2 := by positivity
  have hH' : ∀ s : ℝ, |s| = 1 → HoelB S K M P (|s * m / 2 ^ E| * 2 ^ x.y1 / 2 ^ 40) (V / (2 ^ E) ^ 2 * 2 ^ x.y2 / 2 ^ 100) := fun s hs => by
    have a1 : |s * m / 2 ^ E| * 2 ^ x.y1 / 2 ^ 40 = |m| * 2 ^ b1 / 2 ^ 40 := by rw [hy1, abs_div, abs_mul, hs, one_mul, abs_of_pos hp, pow_add]; field_simp
    have a2 : V / (2 ^ E) ^ 2 * 2 ^ x.y2 / 2 ^ 100 = V * 2 ^ b2 / 2 ^ 100 := by rw [hy2, pow_add, mul_comm 2 E, pow_mul]; field_simp
    rw [a1, a2]; exact hH
  have key : ∀ s : ℝ, |s| = 1 → s ^ 2 = 1 → ∀ T : ℂ, (s : ℂ) * (el * tl - ei * ti) = T → ((s * m / 2 ^ E : ℝ) : ℂ) * den = g * (T / 2 ^ E) := fun s _ hs2 T hT => by
    push_cast
    rw [← hT, div_mul_eq_mul_div, mul_div_assoc', mul_assoc (s : ℂ) (m : ℂ) den, e1]; ring
  have key2 : ∀ s : ℝ, s ^ 2 = 1 → ∀ T : ℂ, (s : ℂ) * (cl * (el * tl) - ci * (ei * ti)) = T → ((V / (2 ^ E) ^ 2 : ℝ) : ℂ) * xx ^ 3 = qh ^ 3 * (T / 2 ^ E + ((s * m / 2 ^ E : ℝ) : ℂ) * w) ^ 2 := fun s hs2 T hT => by
    have hs3 : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs2
    have : (T / 2 ^ E + ((s * m / 2 ^ E : ℝ) : ℂ) * w) = (s : ℂ) * (cl * (el * tl) - ci * (ei * ti) + m * w) / 2 ^ E := by rw [← hT]; push_cast; ring
    rw [this, div_pow, mul_pow, hs3, one_mul]
    push_cast
    rw [div_mul_eq_mul_div, e2]; ring
  constructor
  · intro hk hee
    have ⟨s, hs⟩ : ∃ s : ℝ, el = (s : ℂ) ∧ |s| = 1 ∧ s ^ 2 = 1 := by
      rcases hel with a | a
      · exact ⟨1, by rw [a]; simp, by simp, by norm_num⟩
      · exact ⟨-1, by rw [a]; simp, by simp, by norm_num⟩
    obtain ⟨s1, s2, s3⟩ := hs
    have s4 : (s : ℂ) * s = 1 := by have : ((s ^ 2 : ℝ) : ℂ) = 1 := by rw [s3]; simp
                                    push_cast at this; rw [← this]; ring
    refine kP_sound hD hk h hpr HI (m := s * m / 2 ^ E) (V := V / (2 ^ E) ^ 2) ?_ ?_ hV' HN (hH' s s2)
    · rw [key s s2 s3 (tl - ti) (by rw [← hee, s1]; linear_combination (tl - ti) * s4)]; ring
    · rw [key2 s s3 (cl * tl - ci * ti) (by rw [← hee, s1]; linear_combination (cl * tl - ci * ti) * s4)]; ring
  · intro hk
    by_contra hee
    have ⟨s, hs⟩ : ∃ s : ℝ, el = (s : ℂ) ∧ ei = -(s : ℂ) ∧ |s| = 1 ∧ s ^ 2 = 1 := by
      rcases hel with a | a <;> rcases hei with b | b
      · exact absurd (a.trans b.symm) hee
      · exact ⟨1, by rw [a]; simp, by rw [b]; simp, by simp, by norm_num⟩
      · exact ⟨-1, by rw [a]; simp, by rw [b]; simp, by simp, by norm_num⟩
      · exact absurd (a.trans b.symm) hee
    obtain ⟨s1, s1', s2, s3⟩ := hs
    have s4 : (s : ℂ) * s = 1 := by have : ((s ^ 2 : ℝ) : ℂ) = 1 := by rw [s3]; simp
                                    push_cast at this; rw [← this]; ring
    refine kM_sound hD hk h hpr HI (m := s * m / 2 ^ E) (V := V / (2 ^ E) ^ 2) ?_ ?_ hV' HN (hH' s s2)
    · rw [key s s2 s3 (tl + ti) (by rw [s1, s1']; linear_combination (tl + ti) * s4)]; ring
    · rw [key2 s s3 (cl * tl + ci * ti) (by rw [s1, s1']; linear_combination (cl * tl + ci * ti) * s4)]; ring

end T2v
end PT
#print axioms PT.kap_ok
#print axioms PT.esc_le
#print axioms PT.T2v.var_use

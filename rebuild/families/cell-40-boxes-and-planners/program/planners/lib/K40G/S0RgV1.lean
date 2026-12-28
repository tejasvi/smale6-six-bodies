import K40G.S0ListV1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 100000

/-! # `K40G.S0RgV1` (hDiagLead1, 2026-12-23): comparison of two sizes (region test of the charts next to `X1 = X2 = X3`) -/

namespace K40G

open K40W K40W.Flt K40J.Sh PT PT.L35 TrivSqZeroExt

/-- the square lies outside the region `|p| <= |d|` -/
def RgN (p d : D2) : Prop := ¬ ‖p.fst‖ ≤ ‖d.fst‖

/-- `|p| > |d|` for certain -/
def rg2 (p d : FR) : Option Bool := some (Nat.blt (Nat.shiftLeft (tm d.m) p.q) (Nat.shiftLeft (lo p) d.q))

theorem rg2_ok {μ : ℕ → ℂ} (hμ : Mo y μ) {p d : FR} {zp zd : ℂ} (h : rg2 p d = some true) (hp : Ho μ p zp) (hd : Ho μ d zd) : RgN (cC zp) (cC zd) := by
  have h1 : tm d.m * 2 ^ p.q < lo p * 2 ^ d.q := by
    have := Nat.ble_eq.mp (show Nat.ble _ _ = true from Option.some.inj h)
    rw [shl, shl] at this; exact this
  have h2 : (tm d.m : ℝ) * 2 ^ p.q < (lo p : ℝ) * 2 ^ d.q := by exact_mod_cast h1
  have ud := up_div hμ hd; have lp := lo_div hμ hp
  show ¬ ‖zp‖ ≤ ‖zd‖
  refine not_le.mpr (lt_of_le_of_lt ud (lt_of_lt_of_le ?_ lp))
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  exact h2

/-! ## near or far: one root replaced by its size -/

/-- no sum with the root of `d` and signs vanishes -/
def SzS (c d a b : D2) : Prop := ∀ (ρ : ℂ) (s s' : Bool), ρ ^ 2 * d.fst ^ 3 = 1 → c.fst * ρ + sgn s * a.fst + sgn s' * b.fst ≠ 0

theorem norm_sgn (s : Bool) : ‖sgn s‖ = 1 := by cases s <;> simp [sgn]

theorem SzN.toS {c d a b : D2} (h : SzN c d a b) : SzS c d a b := fun ρ s s' hρ => h ρ (sgn s) (sgn s') hρ (norm_sgn s) (norm_sgn s')

/-- `|c|^2 < |d|^3 |x|^2` in whole numbers -/
def frB (uc qc ld qd lx qx : ℕ) : Bool :=
  Nat.blt (Nat.shiftLeft (Nat.pow uc 2) (Nat.add (Nat.mul 3 qd) (Nat.mul 2 qx))) (Nat.shiftLeft (Nat.mul (Nat.pow ld 3) (Nat.pow lx 2)) (Nat.mul 2 qc))

/-- the term with the root of `d` is small against both sums of the others -/
def far4 (c d a b : FR) : Option Bool :=
  frc (tm c.m) fun uc => frc (lo d) fun ld => addG a b fun p => frc (lo p) fun lp => onlyIf (frB uc c.q ld d.q lp p.q) (subG a b fun m => frc (lo m) fun lm => onlyIf (frB uc c.q ld d.q lm m.q) (some true))

/-- near or far -/
def nf4 (c d a b : FR) : Option Bool :=
  bsel (frc (lo c) fun lc => frc (tm d.m) fun ud => frc (tm a.m) fun ua => frc (tm b.m) fun ub => szB lc c.q ud d.q ua a.q ub b.q) (some true) (far4 c d a b)

theorem frB_ok {μ : ℕ → ℂ} (hμ : Mo y μ) {c d x : FR} {zc zd zx : ℂ} (h : frB (tm c.m) c.q (lo d) d.q (lo x) x.q = true) (hc : Ho μ c zc) (hd : Ho μ d zd) (hx : Ho μ x zx) : ‖zc‖ ^ 2 < ‖zd‖ ^ 3 * ‖zx‖ ^ 2 := by
  have h1 : tm c.m ^ 2 * 2 ^ (3 * d.q + 2 * x.q) < lo d ^ 3 * lo x ^ 2 * 2 ^ (2 * c.q) := by
    have := Nat.ble_eq.mp (show Nat.ble _ _ = true from h)
    rw [shl, shl] at this; exact this
  have h2 : (tm c.m : ℝ) ^ 2 * 2 ^ (3 * d.q + 2 * x.q) < (lo d : ℝ) ^ 3 * (lo x : ℝ) ^ 2 * 2 ^ (2 * c.q) := by exact_mod_cast h1
  have uc := up_div hμ hc; have ld := lo_div hμ hd; have lx := lo_div hμ hx
  have k1 : ‖zc‖ ^ 2 ≤ ((tm c.m : ℝ) / 2 ^ c.q) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) uc 2
  have k2 : ((lo d : ℝ) / 2 ^ d.q) ^ 3 * ((lo x : ℝ) / 2 ^ x.q) ^ 2 ≤ ‖zd‖ ^ 3 * ‖zx‖ ^ 2 := by gcongr
  refine lt_of_le_of_lt k1 (lt_of_lt_of_le ?_ k2)
  have e1 : ((lo d : ℝ) / 2 ^ d.q) ^ 3 * ((lo x : ℝ) / 2 ^ x.q) ^ 2 = (lo d : ℝ) ^ 3 * (lo x : ℝ) ^ 2 / 2 ^ (3 * d.q + 2 * x.q) := by
    rw [pow_add, pow_mul' _ 3, pow_mul' _ 2 x.q]; field_simp
  rw [e1, div_pow, div_lt_div_iff₀ (by positivity) (by positivity), ← pow_mul, mul_comm c.q 2]
  exact h2

theorem far_ne {c d a b ρ : ℂ} (hρ : ρ ^ 2 * d ^ 3 = 1) (h1 : ‖c‖ ^ 2 < ‖d‖ ^ 3 * ‖a + b‖ ^ 2) (h2 : ‖c‖ ^ 2 < ‖d‖ ^ 3 * ‖a - b‖ ^ 2) (s s' : Bool) : c * ρ + sgn s * a + sgn s' * b ≠ 0 := by
  have e1 : ‖ρ‖ ^ 2 * ‖d‖ ^ 3 = 1 := by rw [← norm_pow, ← norm_pow, ← norm_mul, hρ, norm_one]
  have key : ∀ x : ℂ, ‖c‖ ^ 2 < ‖d‖ ^ 3 * ‖x‖ ^ 2 → ‖c * ρ‖ ≠ ‖x‖ := by
    intro x hx h0
    have d0 : 0 ≤ ‖d‖ ^ 3 := by positivity
    have : ‖c‖ ^ 2 = ‖d‖ ^ 3 * ‖x‖ ^ 2 := by
      rw [← h0, norm_mul]
      calc ‖c‖ ^ 2 = ‖c‖ ^ 2 * (‖ρ‖ ^ 2 * ‖d‖ ^ 3) := by rw [e1, mul_one]
        _ = _ := by ring
    exact hx.ne this
  intro h0
  cases s <;> cases s' <;> simp only [sgn, cond_true, cond_false] at h0
  · exact key (a + b) h1 (by rw [show c * ρ = a + b by linear_combination h0])
  · exact key (a - b) h2 (by rw [show c * ρ = a - b by linear_combination h0])
  · exact key (a - b) h2 (by rw [show c * ρ = -(a - b) by linear_combination h0, norm_neg])
  · exact key (a + b) h1 (by rw [show c * ρ = -(a + b) by linear_combination h0, norm_neg])

theorem nf4_ok {μ : ℕ → ℂ} (hμ : Mo y μ) {c d a b : FR} {zc zd za zb : ℂ} (h : nf4 c d a b = some true) (hc : Ho μ c zc) (hd : Ho μ d zd) (ha : Ho μ a za) (hb : Ho μ b zb) : SzS (cC zc) (cC zd) (cC za) (cC zb) := by
  unfold nf4 at h
  cases hn : (frc (lo c) fun lc => frc (tm d.m) fun ud => frc (tm a.m) fun ua => frc (tm b.m) fun ub => szB lc c.q ud d.q ua a.q ub b.q) with
  | true =>
    rw [frc_eq, frc_eq, frc_eq, frc_eq] at hn
    refine (sz4_ok hμ (c := c) (d := d) (a := a) (b := b) ?_ hc hd ha hb).toS
    unfold sz4; rw [frc_eq, frc_eq, frc_eq, frc_eq, hn]; rfl
  | false =>
    rw [hn, bsel_f] at h
    unfold far4 at h
    rw [frc_eq, frc_eq] at h
    obtain ⟨p, h, Hp⟩ := addG_ok h
    rw [frc_eq] at h
    obtain ⟨c1, h⟩ := onlyIf_ok h
    obtain ⟨m, h, Hm⟩ := subG_ok h
    rw [frc_eq] at h
    obtain ⟨c2, -⟩ := onlyIf_ok h
    have u : ∀ _ : Unit, Mo y μ := fun _ => hμ
    have gp := Hp (fun _ : Unit => μ) u _ _ ha hb
    have gm := Hm (fun _ : Unit => μ) u _ _ ha hb
    intro ρ s s' hρ
    exact far_ne hρ (frB_ok hμ c1 hc hd gp) (frB_ok hμ c2 hc hd gm) s s'

end K40G

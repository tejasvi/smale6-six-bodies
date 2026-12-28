import K40SY.DblX1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40SY.DblX2` (k40Leaf1, 2026-12-24): the test of `K40SY.DblX` on a square, in every chart

* `gfr`, `wX`: the weights on the box; `nrX`: the two sizes; `ltX`: the differences `X2^2 - X1^2`, `X3^2 - X1^2` and `X1^2` in the registers `u2`, `v2`, `dp`, `dq`, `dj` of `K40SX.nodM`;
* **`dbX`**, **`dbX_ok`**: the test is `true` and the statement holds, so `K40W.NoUQ` holds on the square.
-/

namespace K40SY

open K40F K40COV PT PT.L35 K40W K40W.Flt K40G K40FE K40SX RGC.K40B.Curve

/-- the number in the register is at least `n / d` in absolute value -/
def gfr (n d : ℕ) (x : FR) : Bool := Nat.ble (Nat.shiftLeft n x.q) (Nat.mul d (Miss.lo x.a x.b x.m))

theorem gfr_ok {μ : ℕ → ℂ} (hμ : Mo L35.y μ) {n d : ℕ} (hd : 0 < d) {x : FR} {z : ℂ} (h : Ho μ x z) (hg : gfr n d x = true) : (n : ℝ) / d ≤ ‖z‖ := by
  have t := Miss.lo_le hμ (h ()).1 (by norm_num) (h ()).2
  have c : n * 2 ^ x.q ≤ d * Miss.lo x.a x.b x.m := by
    have := Nat.le_of_ble_eq_true hg
    rwa [Nat.shiftLeft_eq', Nat.shiftLeft_eq] at this
  have c' : (n : ℝ) * (2 : ℝ) ^ x.q ≤ d * ((Miss.lo x.a x.b x.m : ℕ) : ℝ) := by exact_mod_cast c
  have p : (0 : ℝ) < 2 ^ x.q := by positivity
  have p' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ p']
  refine le_of_mul_le_mul_right ?_ p
  have := mul_le_mul_of_nonneg_left t p'.le
  linarith

/-- the weights: for the pair `1, 2`, for the pair `1, 3` -/
def wX2 (g : GX) (R : MR2) : Bool := g.a && gfr 1 4 R.w3
def wX3 (g : GX) (R : MR2) : Bool := (g.b && gfr 1 4 R.w2) || ((g.c && gfr 3 4 R.w2) || (g.d && gfr 19 20 R.w2))

/-- `17 |a| <= |m|` (`none`: `m = 1`) and `5 |a| <= |b|` -/
def nrX (a b : FR) (m : Option FR) : Bool :=
  (match m with
    | none => Nat.ble (Nat.mul 17 (tm a.m)) (Nat.shiftLeft 1 a.q)
    | some m => Nat.ble (Nat.shiftLeft (Nat.mul 17 (tm a.m)) m.q) (Nat.shiftLeft (Miss.lo m.a m.b m.m) a.q)) &&
    Nat.ble (Nat.shiftLeft (Nat.mul 5 (tm a.m)) b.q) (Nat.shiftLeft (Miss.lo b.a b.b b.m) a.q)

theorem cmp_ok {μ : ℕ → ℂ} (hμ : Mo L35.y μ) {k : ℕ} {a b : FR} {za zb : ℂ} (ha : Ho μ a za) (hb : Ho μ b zb) (h : Nat.ble (Nat.shiftLeft (Nat.mul k (tm a.m)) b.q) (Nat.shiftLeft (Miss.lo b.a b.b b.m) a.q) = true) : (k : ℝ) * ‖za‖ ≤ ‖zb‖ := by
  have t1 := L35.tot hμ (ha ()).1 (by norm_num)
  have t2 := Miss.lo_le hμ (hb ()).1 (by norm_num) (hb ()).2
  have c2 : k * tm a.m * 2 ^ b.q ≤ Miss.lo b.a b.b b.m * 2 ^ a.q := by
    have := Nat.le_of_ble_eq_true h
    rwa [Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq] at this
  have c2' : (k : ℝ) * ((tm a.m : ℕ) : ℝ) * 2 ^ b.q ≤ ((Miss.lo b.a b.b b.m : ℕ) : ℝ) * 2 ^ a.q := by exact_mod_cast c2
  have p : (0 : ℝ) < 2 ^ a.q := by positivity
  have q : (0 : ℝ) < 2 ^ b.q := by positivity
  refine le_of_mul_le_mul_right ?_ (mul_pos p q)
  calc (k : ℝ) * ‖za‖ * (2 ^ a.q * 2 ^ b.q) = k * (‖za‖ * 2 ^ a.q) * 2 ^ b.q := by ring
    _ ≤ k * ((tm a.m : ℕ) : ℝ) * 2 ^ b.q := by gcongr
    _ ≤ ((Miss.lo b.a b.b b.m : ℕ) : ℝ) * 2 ^ a.q := c2'
    _ ≤ ‖zb‖ * 2 ^ b.q * 2 ^ a.q := mul_le_mul_of_nonneg_right t2 p.le
    _ = ‖zb‖ * (2 ^ a.q * 2 ^ b.q) := by ring

/-- the number behind `m` -/
def HoM (μ : ℕ → ℂ) (m : Option FR) (z : ℂ) : Prop := match m with
  | none => z = 1
  | some m => Ho μ m z

theorem nrX_ok {μ : ℕ → ℂ} (hμ : Mo L35.y μ) {a b : FR} {m : Option FR} {za zb zm : ℂ} (ha : Ho μ a za) (hb : Ho μ b zb) (hm : HoM μ m zm) (h : nrX a b m = true) : 17 * ‖za‖ ≤ ‖zm‖ ∧ 5 * ‖za‖ ≤ ‖zb‖ := by
  unfold nrX at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, by exact_mod_cast cmp_ok hμ ha hb h2⟩
  cases m with
  | some m => exact_mod_cast cmp_ok hμ ha hm h1
  | none =>
    have e : zm = 1 := hm
    rw [e, norm_one]
    have t1 := L35.tot hμ (ha ()).1 (by norm_num)
    have c1 : 17 * tm a.m ≤ 2 ^ a.q := by
      have := Nat.le_of_ble_eq_true h1
      rwa [Nat.shiftLeft_eq', Nat.shiftLeft_eq, one_mul] at this
    have c1' : (17 : ℝ) * ((tm a.m : ℕ) : ℝ) ≤ 2 ^ a.q := by exact_mod_cast c1
    have p : (0 : ℝ) < 2 ^ a.q := by positivity
    exact le_of_mul_le_mul_right (by linarith) p

/-- `X2^2 - X1^2`, `X3^2 - X1^2` (up to the sign) and `X1^2` in the chart -/
def ltX (c : Fin 6) (u2 v2 dp dq dj : FR) : FR × FR × Option FR := match c with
  | 0 => (dq, dj, none)
  | 1 => (dj, dq, none)
  | 2 => (dj, dp, some u2)
  | 3 => (dq, dp, some v2)
  | 4 => (dp, dq, some v2)
  | 5 => (dp, dj, some u2)

theorem ltX_ok {μ : ℕ → ℂ} {c : Fin 6} {u2 v2 dp dq dj : FR} {u v : ℂ} (h2 : Ho μ u2 (u ^ 2)) (h3 : Ho μ v2 (v ^ 2)) (h4 : Ho μ dp (v ^ 2 - u ^ 2)) (h5 : Ho μ dq (1 - v ^ 2)) (h6 : Ho μ dj (u ^ 2 - 1)) :
    ∃ a b m : ℂ, Ho μ (ltX c u2 v2 dp dq dj).1 a ∧ Ho μ (ltX c u2 v2 dp dq dj).2.1 b ∧ HoM μ (ltX c u2 v2 dp dq dj).2.2 m ∧
      ‖a‖ = ‖cX2 c u v ^ 2 - cX1 c u v ^ 2‖ ∧ ‖b‖ = ‖cX3 c u v ^ 2 - cX1 c u v ^ 2‖ ∧ ‖m‖ = ‖cX1 c u v ^ 2‖ := by
  fin_cases c
  · exact ⟨_, _, 1, h5, h6, rfl, by show _ = ‖v ^ 2 - 1 ^ 2‖; rw [one_pow, norm_sub_rev], by show _ = ‖u ^ 2 - 1 ^ 2‖; rw [one_pow], by show _ = ‖(1 : ℂ) ^ 2‖; rw [one_pow]⟩
  · exact ⟨_, _, 1, h6, h5, rfl, by show _ = ‖u ^ 2 - 1 ^ 2‖; rw [one_pow], by show _ = ‖v ^ 2 - 1 ^ 2‖; rw [one_pow, norm_sub_rev], by show _ = ‖(1 : ℂ) ^ 2‖; rw [one_pow]⟩
  · exact ⟨_, _, _, h6, h4, h2, by show _ = ‖(1 : ℂ) ^ 2 - u ^ 2‖; rw [one_pow, norm_sub_rev], rfl, rfl⟩
  · exact ⟨_, _, _, h5, h4, h3, by show _ = ‖(1 : ℂ) ^ 2 - v ^ 2‖; rw [one_pow], by show _ = ‖u ^ 2 - v ^ 2‖; rw [norm_sub_rev], rfl⟩
  · exact ⟨_, _, _, h4, h5, h3, by show _ = ‖u ^ 2 - v ^ 2‖; rw [norm_sub_rev], by show _ = ‖(1 : ℂ) ^ 2 - v ^ 2‖; rw [one_pow], rfl⟩
  · exact ⟨_, _, _, h4, h6, h2, rfl, by show _ = ‖(1 : ℂ) ^ 2 - u ^ 2‖; rw [one_pow, norm_sub_rev], rfl⟩

/-- **the leaf** -/
def dbX (g : GX) (ko lo : Option FR) (c : Fin 6) (R : MR2) (n : Nk) : Bool := match ko, lo with
  | some ka, some Lr => bsel (wX2 g R || wX3 g R) (isT (unkN n fun U => nodM ka Lr U fun _ u2 v2 dp dq dj =>
      some ((wX2 g R && nrX (ltX c u2 v2 dp dq dj).1 (ltX c u2 v2 dp dq dj).2.1 (ltX c u2 v2 dp dq dj).2.2) || (wX3 g R && nrX (ltX c u2 v2 dp dq dj).2.1 (ltX c u2 v2 dp dq dj).1 (ltX c u2 v2 dp dq dj).2.2)))) false
  | _, _ => false

section Lf

variable {c : Fin 6} {x y s : ℝ} {g : GX} {b2 b3 : Bool} {R : MR2} {p0 : Pnt} {v : MW} {L : ℂ} {Q : ℂ → ℂ → Prop} {A2 A3 : ℂ}

theorem wX2_ok (O : R.Ok (fun z => (fre p0 z).mu) v) (h : wX2 g R = true) : g.a = true ∧ 1 / 4 ≤ ‖v.w3‖ := by
  have z0 : {z : ℂ // ‖z‖ ≤ 1} := ⟨0, by simp⟩
  unfold wX2 at h
  rw [Bool.and_eq_true] at h
  have := gfr_ok (fre p0 z0).mo (n := 1) (d := 4) (by norm_num) (fun _ => O.hw3 z0) h.2
  exact ⟨h.1, by norm_num at this ⊢; exact this⟩

theorem wX3_ok (O : R.Ok (fun z => (fre p0 z).mu) v) (h : wX3 g R = true) : (g.b = true ∧ 1 / 4 ≤ ‖v.w2‖) ∨ (g.c = true ∧ 3 / 4 ≤ ‖v.w2‖) ∨ (g.d = true ∧ 19 / 20 ≤ ‖v.w2‖) := by
  have z0 : {z : ℂ // ‖z‖ ≤ 1} := ⟨0, by simp⟩
  unfold wX3 at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rw [Bool.and_eq_true] at h
    have := gfr_ok (fre p0 z0).mo (n := 1) (d := 4) (by norm_num) (fun _ => O.hw2 z0) h.2
    exact Or.inl ⟨h.1, by norm_num at this ⊢; exact this⟩
  · rcases Bool.or_eq_true_iff.mp h with h | h <;> rw [Bool.and_eq_true] at h
    · have := gfr_ok (fre p0 z0).mo (n := 3) (d := 4) (by norm_num) (fun _ => O.hw2 z0) h.2
      exact Or.inr (Or.inl ⟨h.1, by norm_num at this ⊢; exact this⟩)
    · have := gfr_ok (fre p0 z0).mo (n := 19) (d := 20) (by norm_num) (fun _ => O.hw2 z0) h.2
      exact Or.inr (Or.inr ⟨h.1, by norm_num at this ⊢; exact this⟩)

/-- **the leaf is right** where the statement by sizes holds -/
theorem dbX_ok {l1 l2 : ℕ} (O : R.Ok (fun z => (fre p0 z).mu) v) (hD : DblX g b2 b3 x y s A2 A3 v.w2 v.w3) (hL : L ^ 3 * wJ c v.w2 v.w3 = -wP c v.w2 v.w3) (hLc : ‖L - lcV l1 l2‖ ≤ ‖L‖ / 16) {n : Nk}
    (h : dbX g (kapO c R) (rootO c R l1 l2) c R n = true) : NoUQ c x y s b2 b3 A2 A3 v.w2 v.w3 L Q {u | InL [n] u} := by
  intro u hu κ r hR _ φ V t hN P
  obtain ⟨m, hm, hu⟩ := hu
  rw [List.mem_singleton] at hm
  subst hm
  unfold dbX at h
  split at h
  swap
  · exact absurd h (by simp)
  rename_i ka Lr hk hl
  cases hw : (wX2 g R || wX3 g R) with
  | false => rw [hw, bsel_f] at h; exact absurd h (by simp)
  | true =>
  rw [hw, bsel_t] at h
  obtain ⟨ka', hk, K1⟩ := kapN_ok (show kapN c R (fun ka => some ka) = some ka from hk)
  rw [Option.some.injEq] at hk
  subst hk
  obtain ⟨Lr', hl, K2⟩ := rootN_ok (show rootN c R l1 l2 (fun x => some x) = some Lr from hl)
  rw [Option.some.injEq] at hl
  subst hl
  obtain ⟨U, h, H⟩ := unkN_ok (isT_t h)
  obtain ⟨vr, u2, v2, dp, dq, dj, h, H1⟩ := nodM_ok h
  rw [Option.some.injEq] at h
  obtain ⟨ζ, hζ, ru⟩ := H p0.h1 p0.h2 p0.h3 hu
  have hμ := L35.mo p0.h1 p0.h2 p0.h3 hζ
  have hμ' : ∀ z : {z : ℂ // ‖z‖ ≤ 1}, Mo L35.y (fre p0 z).mu := fun z => (fre p0 z).mo
  obtain ⟨-, g2, g3, g4, g5, g6⟩ := H1 _ hμ (K1 hμ' O hR.hκ ⟨ζ, hζ⟩) (K2 hμ' O hL hLc ⟨ζ, hζ⟩) ru hR.hr hR.r_re hR.g_re
  obtain ⟨a, b, m1, ha, hb, hm1, ea, eb, em⟩ := ltX_ok (c := c) g2 g3 g4 g5 g6
  rcases Bool.or_eq_true_iff.mp h with h | h <;> rw [Bool.and_eq_true] at h
  · obtain ⟨e1, e2⟩ := nrX_ok hμ ha hb hm1 h.2
    rw [ea, em] at e1; rw [ea, eb] at e2
    exact hD _ _ _ φ V t hN P (Or.inl ⟨wX2_ok O h.1, e1, e2⟩)
  · obtain ⟨e1, e2⟩ := nrX_ok hμ hb ha hm1 h.2
    rw [eb, em] at e1; rw [eb, ea] at e2
    exact hD _ _ _ φ V t hN P (Or.inr ⟨wX3_ok O h.1, e1, e2⟩)

end Lf

end K40SY

#print axioms K40SY.dbX_ok

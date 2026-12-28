import K40SX.PartZ4

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40SY.DblV3` (k40Leaf1, 2026-12-24): a leaf from a statement by sizes: the place `u ^ 2 = 1` in the charts 0, 1, 2, 5

The statement (`DblW`, for one solution of the rows; its proof is not here) says that there is no datum with `|u ^ 2 - 1| <= 1 / 17` and `5 |u ^ 2 - 1| <= |v ^ 2 - 1|`, in the charts 1, 2 if `|w3| >= 1 / 4` (switch `g1`), in the charts 0, 5 if `|w2| >= 1 / 4` (switch `g2`).
The test on a square takes the registers of `K40SX.nodM` (no letters, no roots of the differences): upper bound of `|u ^ 2 - 1|`, lower bound of `|1 - v ^ 2|`.
* `g14`, `wtA`: the weights on the box; `dsA`: the two sizes; **`dbA`**, **`dbA_ok`**: the test is `true` and the statement holds ⟹ `K40W.NoUQ` on the square.
-/

namespace K40SY

open K40F K40COV PT PT.L35 K40W K40W.Flt K40G K40FE K40SX RGC.K40B.Curve

/-- **the statement by sizes for one solution** `(w2, w3)` of the rows, in the letters of the charts (`X_p = 1`, `X_q = u`, `X_j = v`) -/
def DblW (g1 g2 b2 b3 : Bool) (x y s : ℝ) (A2 A3 w2 w3 : ℂ) : Prop := ∀ (c : Fin 6) (u v : ℂ) (φ V t : ℝ), RealNum x y s b2 b3 φ V t → CubAt c x y A2 A3 w2 w3 u v φ V →
  ((c.val = 1 ∨ c.val = 2) ∧ g1 = true ∧ 1 / 4 ≤ ‖w3‖) ∨ ((c.val = 0 ∨ c.val = 5) ∧ g2 = true ∧ 1 / 4 ≤ ‖w2‖) → ‖u ^ 2 - 1‖ ≤ 1 / 17 → 5 * ‖u ^ 2 - 1‖ ≤ ‖v ^ 2 - 1‖ → False

/-- the two halves together -/
theorem DblW.join {g1 g2 b2 b3 : Bool} {x y s : ℝ} {A2 A3 w2 w3 : ℂ} (h1 : DblW g1 false b2 b3 x y s A2 A3 w2 w3) (h2 : DblW false g2 b2 b3 x y s A2 A3 w2 w3) : DblW g1 g2 b2 b3 x y s A2 A3 w2 w3 := fun c u v φ V t hN P h n1 n2 =>
  h.elim (fun h => h1 c u v φ V t hN P (Or.inl h) n1 n2) fun h => h2 c u v φ V t hN P (Or.inr h) n1 n2
/-- nothing is claimed with both switches off -/
theorem DblW.off {b2 b3 : Bool} {x y s : ℝ} {A2 A3 w2 w3 : ℂ} : DblW false false b2 b3 x y s A2 A3 w2 w3 := fun _ _ _ _ _ _ _ _ h _ _ =>
  h.elim (fun h => absurd h.2.1 (by simp)) fun h => absurd h.2.1 (by simp)

/-- the number in the register is at least 1/4 in absolute value -/
def g14 (x : FR) : Bool := Nat.ble (Nat.shiftLeft 1 x.q) (Nat.mul 4 (Miss.lo x.a x.b x.m))

theorem g14_ok {μ : ℕ → ℂ} (hμ : Mo L35.y μ) {x : FR} {z : ℂ} (h : Ho μ x z) (hg : g14 x = true) : 1 / 4 ≤ ‖z‖ := by
  have t := Miss.lo_le hμ (h ()).1 (by norm_num) (h ()).2
  have c : 2 ^ x.q ≤ 4 * Miss.lo x.a x.b x.m := by
    have := Nat.le_of_ble_eq_true hg
    rwa [Nat.shiftLeft_eq', Nat.shiftLeft_eq, one_mul] at this
  have c' : (2 : ℝ) ^ x.q ≤ 4 * ((Miss.lo x.a x.b x.m : ℕ) : ℝ) := by exact_mod_cast c
  have p : (0 : ℝ) < 2 ^ x.q := by positivity
  refine le_of_mul_le_mul_right ?_ p
  linarith

/-- the weights in the chart -/
def wtA (g1 g2 : Bool) (c : Fin 6) (R : MR2) : Bool := bsel (Nat.beq c.val 1 || Nat.beq c.val 2) (g1 && g14 R.w3) (bsel (Nat.beq c.val 0 || Nat.beq c.val 5) (g2 && g14 R.w2) false)

/-- `|a| <= 1 / 17` and `5 |a| <= |b|`, `a` in the register `dj`, `b` in the register `dq` -/
def dsA (dq dj : FR) : Bool :=
  Nat.ble (Nat.mul 17 (tm dj.m)) (Nat.shiftLeft 1 dj.q) && Nat.ble (Nat.shiftLeft (Nat.mul 5 (tm dj.m)) dq.q) (Nat.shiftLeft (Miss.lo dq.a dq.b dq.m) dj.q)

theorem dsA_ok {μ : ℕ → ℂ} (hμ : Mo L35.y μ) {dq dj : FR} {a b : ℂ} (hj : Ho μ dj a) (hq : Ho μ dq b) (h : dsA dq dj = true) : ‖a‖ ≤ 1 / 17 ∧ 5 * ‖a‖ ≤ ‖b‖ := by
  unfold dsA at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have t1 := L35.tot hμ (hj ()).1 (by norm_num)
  have t2 := Miss.lo_le hμ (hq ()).1 (by norm_num) (hq ()).2
  have c1 : 17 * tm dj.m ≤ 2 ^ dj.q := by
    have := Nat.le_of_ble_eq_true h1
    rwa [Nat.shiftLeft_eq', Nat.shiftLeft_eq, one_mul] at this
  have c2 : 5 * tm dj.m * 2 ^ dq.q ≤ Miss.lo dq.a dq.b dq.m * 2 ^ dj.q := by
    have := Nat.le_of_ble_eq_true h2
    rwa [Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq] at this
  have c1' : (17 : ℝ) * ((tm dj.m : ℕ) : ℝ) ≤ 2 ^ dj.q := by exact_mod_cast c1
  have c2' : (5 : ℝ) * ((tm dj.m : ℕ) : ℝ) * 2 ^ dq.q ≤ ((Miss.lo dq.a dq.b dq.m : ℕ) : ℝ) * 2 ^ dj.q := by exact_mod_cast c2
  have p : (0 : ℝ) < 2 ^ dj.q := by positivity
  have q : (0 : ℝ) < 2 ^ dq.q := by positivity
  refine ⟨le_of_mul_le_mul_right (by linarith) p, ?_⟩
  refine le_of_mul_le_mul_right ?_ (mul_pos p q)
  calc 5 * ‖a‖ * (2 ^ dj.q * 2 ^ dq.q) = 5 * (‖a‖ * 2 ^ dj.q) * 2 ^ dq.q := by ring
    _ ≤ 5 * ((tm dj.m : ℕ) : ℝ) * 2 ^ dq.q := by gcongr
    _ ≤ ((Miss.lo dq.a dq.b dq.m : ℕ) : ℝ) * 2 ^ dj.q := c2'
    _ ≤ ‖b‖ * 2 ^ dq.q * 2 ^ dj.q := mul_le_mul_of_nonneg_right t2 p.le
    _ = ‖b‖ * (2 ^ dj.q * 2 ^ dq.q) := by ring

/-- **the leaf** -/
def dbA (g1 g2 : Bool) (ko lo : Option FR) (c : Fin 6) (R : MR2) (n : Nk) : Bool := match ko, lo with
  | some ka, some Lr => wtA g1 g2 c R && isT (unkN n fun U => nodM ka Lr U fun _ _ _ _ dq dj => some (dsA dq dj))
  | _, _ => false

section Lf

variable {c : Fin 6} {x y s : ℝ} {g1 g2 b2 b3 : Bool} {R : MR2} {p0 : Pnt} {v : MW} {L : ℂ} {Q : ℂ → ℂ → Prop} {A2 A3 : ℂ}

theorem wtA_ok (O : R.Ok (fun z => (fre p0 z).mu) v) (h : wtA g1 g2 c R = true) : ((c.val = 1 ∨ c.val = 2) ∧ g1 = true ∧ 1 / 4 ≤ ‖v.w3‖) ∨ ((c.val = 0 ∨ c.val = 5) ∧ g2 = true ∧ 1 / 4 ≤ ‖v.w2‖) := by
  have z0 : {z : ℂ // ‖z‖ ≤ 1} := ⟨0, by simp⟩
  unfold wtA at h
  cases h1 : (Nat.beq c.val 1 || Nat.beq c.val 2) with
  | true =>
    rw [h1, bsel_t, Bool.and_eq_true] at h
    refine Or.inl ⟨?_, h.1, g14_ok (fre p0 z0).mo (fun _ => O.hw3 z0) h.2⟩
    rcases Bool.or_eq_true_iff.mp h1 with k | k
    · exact Or.inl (Nat.eq_of_beq_eq_true k)
    · exact Or.inr (Nat.eq_of_beq_eq_true k)
  | false =>
    rw [h1, bsel_f] at h
    cases h2 : (Nat.beq c.val 0 || Nat.beq c.val 5) with
    | true =>
      rw [h2, bsel_t, Bool.and_eq_true] at h
      refine Or.inr ⟨?_, h.1, g14_ok (fre p0 z0).mo (fun _ => O.hw2 z0) h.2⟩
      rcases Bool.or_eq_true_iff.mp h2 with k | k
      · exact Or.inl (Nat.eq_of_beq_eq_true k)
      · exact Or.inr (Nat.eq_of_beq_eq_true k)
    | false => rw [h2, bsel_f] at h; exact absurd h (by simp)

/-- **the leaf is right** where the statement by sizes holds -/
theorem dbA_ok {l1 l2 : ℕ} (O : R.Ok (fun z => (fre p0 z).mu) v) (hD : DblW g1 g2 b2 b3 x y s A2 A3 v.w2 v.w3) (hL : L ^ 3 * wJ c v.w2 v.w3 = -wP c v.w2 v.w3) (hLc : ‖L - lcV l1 l2‖ ≤ ‖L‖ / 16) {n : Nk}
    (h : dbA g1 g2 (kapO c R) (rootO c R l1 l2) c R n = true) : NoUQ c x y s b2 b3 A2 A3 v.w2 v.w3 L Q {u | InL [n] u} := by
  intro u hu κ r hR _ φ V t hN P
  obtain ⟨m, hm, hu⟩ := hu
  rw [List.mem_singleton] at hm
  subst hm
  unfold dbA at h
  split at h
  swap
  · exact absurd h (by simp)
  rename_i ka Lr hk hl
  rw [Bool.and_eq_true] at h
  obtain ⟨hw, h⟩ := h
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
  obtain ⟨-, -, -, -, g5, g6⟩ := H1 _ hμ (K1 hμ' O hR.hκ ⟨ζ, hζ⟩) (K2 hμ' O hL hLc ⟨ζ, hζ⟩) ru hR.hr hR.r_re hR.g_re
  obtain ⟨e1, e2⟩ := dsA_ok hμ g6 g5 h
  exact hD c u (L * r) φ V t hN P (wtA_ok O hw) e1 (by rw [norm_sub_rev ((L * r) ^ 2) 1]; exact e2)

end Lf

end K40SY

#print axioms K40SY.dbA_ok

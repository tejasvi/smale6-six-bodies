import K40W.PartV1

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# `K40W.CovV1` (k40Leaf1, 2026-12-23): the cube roots are covered, empty charts, and the join of all runs of a cell

* `cov3`: a cube root `L` of `f` lies near one of three numbers if each of their cubes is near `f` and they are far from each other;
* `emp_reg`: no point of the region of a chart if `|wP / wJ| > 2`;
* `CovL cs`: for every chart and every cube root: a case of the list `cs` is near it, or the region is empty; `covP`: a check for a part of a cell; **`covP_ok`**;
* **`noW_of_runs`**: every solution lies in one of the discs, the cube roots are covered, and the lists `[(a, whole square)]` of all cases are closed: `NoW`.
-/

namespace K40W

open K40F K40COV PT PT.L35 K40W.Flt RGC.K40B.Curve

/-! ## 1. three cube roots -/

theorem cube_one {w : ℂ} (h : w ^ 3 = 1) : w = 1 ∨ w = om3 ∨ w = om3 ^ 2 := by
  have h1 : (w - 1) * ((w - om3) * (w - om3 ^ 2)) = 0 := by
    have e : (w - om3) * (w - om3 ^ 2) = w ^ 2 + w + 1 := by linear_combination (-w) * om3_sq + om3_cb
    rw [e]; linear_combination h
  rcases mul_eq_zero.mp h1 with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · rcases mul_eq_zero.mp h with h | h
    · exact Or.inr (Or.inl (sub_eq_zero.mp h))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h))

/-- one candidate: up to a cube root of unity it is near `L` -/
theorem cov1 {L f μ : ℂ} (hL : L ^ 3 = f) (hμ : μ ≠ 0) (h : ‖f - μ ^ 3‖ ≤ ‖μ‖ ^ 3 / 9) : ∃ w : ℂ, w ^ 3 = 1 ∧ ‖w‖ = 1 ∧ ‖L * w - μ‖ ≤ ‖μ‖ / 18 := by
  have n0 : 0 < ‖μ‖ := norm_pos_iff.mpr hμ
  have h3 : μ ^ 3 ≠ 0 := pow_ne_zero _ hμ
  have hs : (L / μ) ^ 3 = 1 + (f - μ ^ 3) / μ ^ 3 := by rw [div_pow, hL]; field_simp; ring
  have hθ : ‖(f - μ ^ 3) / μ ^ 3‖ ≤ 1 / 9 := by
    rw [norm_div, norm_pow, div_le_iff₀ (by positivity)]; linarith
  obtain ⟨w, w1, w2, w3⟩ := cb_near hs hθ (by norm_num)
  refine ⟨w, w1, w2, ?_⟩
  have e : L * w - μ = μ * (L / μ * w - 1) := by field_simp
  rw [e, norm_mul]
  calc ‖μ‖ * ‖L / μ * w - 1‖ ≤ ‖μ‖ * (1 / 9 / 2) := mul_le_mul_of_nonneg_left w3 n0.le
    _ = ‖μ‖ / 18 := by ring

/-- **a cube root is near one of three candidates** -/
theorem cov3 {L f : ℂ} (hL : L ^ 3 = f) {μ : Fin 3 → ℂ} (hμ : ∀ m, μ m ≠ 0) (h : ∀ m, ‖f - μ m ^ 3‖ ≤ ‖μ m‖ ^ 3 / 9) (hs : ∀ m m', m ≠ m' → ‖μ m‖ ≤ ‖μ m - μ m'‖) : ∃ m, ‖L - μ m‖ ≤ ‖L‖ / 16 := by
  choose w w1 w2 w3 using fun m => cov1 hL (hμ m) (h m)
  have nL (m) : ‖μ m‖ ≤ 18 / 17 * ‖L‖ := by
    have : ‖μ m‖ ≤ ‖L * w m‖ + ‖L * w m - μ m‖ := by
      calc ‖μ m‖ = ‖L * w m - (L * w m - μ m)‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    rw [norm_mul, w2, mul_one] at this
    linarith [w3 m]
  have nL' (m) : ‖L‖ ≤ 19 / 18 * ‖μ m‖ := by
    have : ‖L * w m‖ ≤ ‖μ m‖ + ‖L * w m - μ m‖ := by
      calc ‖L * w m‖ = ‖μ m + (L * w m - μ m)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    rw [norm_mul, w2, mul_one] at this
    linarith [w3 m]
  have one {m} (e : w m = 1) : ‖L - μ m‖ ≤ ‖L‖ / 16 := by
    have := w3 m; rw [e, mul_one] at this
    linarith [nL m, norm_nonneg L]
  have two {m m'} (hne : m ≠ m') (e : w m = w m') : False := by
    have h1 : ‖μ m - μ m'‖ ≤ ‖μ m‖ / 18 + ‖μ m'‖ / 18 := by
      calc ‖μ m - μ m'‖ = ‖(L * w m' - μ m') - (L * w m - μ m)‖ := by rw [e]; ring_nf
        _ ≤ ‖L * w m' - μ m'‖ + ‖L * w m - μ m‖ := norm_sub_le _ _
        _ ≤ _ := by linarith [w3 m, w3 m']
    have h2 := hs m m' hne
    have n0 : 0 < ‖μ m‖ := norm_pos_iff.mpr (hμ m)
    linarith [nL m', nL' m]
  rcases cube_one (w1 0) with e0 | e0 | e0
  · exact ⟨0, one e0⟩
  · rcases cube_one (w1 1) with e1 | e1 | e1
    · exact ⟨1, one e1⟩
    · exact (two (m := 0) (m' := 1) (by decide) (by rw [e0, e1])).elim
    · rcases cube_one (w1 2) with e2 | e2 | e2
      · exact ⟨2, one e2⟩
      · exact (two (m := 0) (m' := 2) (by decide) (by rw [e0, e2])).elim
      · exact (two (m := 1) (m' := 2) (by decide) (by rw [e1, e2])).elim
  · rcases cube_one (w1 1) with e1 | e1 | e1
    · exact ⟨1, one e1⟩
    · rcases cube_one (w1 2) with e2 | e2 | e2
      · exact ⟨2, one e2⟩
      · exact (two (m := 1) (m' := 2) (by decide) (by rw [e1, e2])).elim
      · exact (two (m := 0) (m' := 2) (by decide) (by rw [e0, e2])).elim
    · exact (two (m := 0) (m' := 1) (by decide) (by rw [e0, e1])).elim

/-! ## 2. empty charts -/

/-- **no point in the region of the chart if `|L| ^ 3 > 2`** -/
theorem emp_reg {c : Fin 6} {w2 w3 L u κ r : ℂ} (h : 2 < ‖L ^ 3‖) : ¬ Reg c w2 w3 L u κ r := by
  intro R
  have h1 : 1 / 2 ≤ ‖r ^ 3‖ := by rw [R.hr]; exact R.g_re.trans (Complex.re_le_norm _)
  have h2 : ‖L ^ 3‖ * ‖r ^ 3‖ ≤ 1 := by
    rw [← norm_mul, ← mul_pow, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) R.v_le
  nlinarith

/-! ## 3. the check for a part of a cell -/

section Chk

variable {A : Type}

/-- the number `f` is larger than 2 in modulus -/
def big2 (g : FR) : Bool := ge1 (Nat.shiftLeft 1 (Nat.add g.q 1)) (cz g.a) (cz g.b) (oth 80 X1 g.m)

theorem big2_ok {P : Type} {μ : P → ℕ → ℂ} (hμ : ∀ p, Mo L35.y (μ p)) {g : FR} {f : P → ℂ} (hg : HolF μ g f) (h : big2 g = true) : ∀ p, 2 < ‖f p‖ := by
  intro p
  obtain ⟨x, y', e1, e2, e3⟩ := Rg.con0 (hμ p) lc.hWM lc.hk (by decide) (by decide) (hg p).1 (juW (by norm_num)) (hg p).2 (by decide +kernel) hz0 rfl
  have e4 : f p / 2 * 2 ^ (g.q + 1) = f p * 2 ^ g.q := by rw [pow_succ]; ring
  have e5 : Nat.shiftLeft 1 (Nat.add g.q 1) = 2 ^ (g.q + 1) := by rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, one_mul]
  unfold big2 at h
  rw [e5] at h
  have h1 := out_ge (z := f p / 2) (q := g.q + 1) e1 e2 (by rw [e4]; exact e3) h
  rw [norm_div, Complex.norm_ofNat] at h1
  linarith

/-- the candidate `μ = lcV l1 l2`: `81 |f - μ^3|^2 <= |μ|^6` -/
def nearC (g : FR) (l1 l2 : ℕ) : Bool :=
  match (cstF (Nat.sub l1 8192) (Nat.sub 8192 l1) (Nat.sub l2 8192) (Nat.sub 8192 l2) 10 fun m => mulF m m fun m2 => mulF m2 m fun m3 => subF g m3 fun d => some (Nat.ble (Nat.mul 81 (Nat.mul (Nat.mul (tm d.m) (tm d.m)) (Nat.shiftLeft 1 60)))
      (Nat.mul (Nat.pow (Nat.add (Nat.mul (adf l1 8192) (adf l1 8192)) (Nat.mul (adf l2 8192) (adf l2 8192))) 3) (Nat.shiftLeft 1 (Nat.mul 2 d.q))))) with
  | none => false
  | some b => b

/-- `|lcV l1 l2| ^ 2` in units `2 ^ -20` -/
def nq (l1 l2 : ℕ) : ℕ := Nat.add (Nat.mul (adf l1 8192) (adf l1 8192)) (Nat.mul (adf l2 8192) (adf l2 8192))

theorem lcV_sq (l1 l2 : ℕ) : ‖lcV l1 l2‖ ^ 2 = (nq l1 l2 : ℝ) / 2 ^ 20 := by
  have ad (l : ℕ) : ((adf l 8192 : ℕ) : ℝ) ^ 2 = (((l : ℤ) - 8192 : ℤ) : ℝ) ^ 2 := by
    have e := adf_eq (l := l) (H := 8192) (x := (l : ℤ) - 8192) (by ring)
    rw [e, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have e1 : (nq l1 l2 : ℝ) = (((l1 : ℤ) - 8192 : ℤ) : ℝ) ^ 2 + (((l2 : ℤ) - 8192 : ℤ) : ℝ) ^ 2 := by
    rw [← ad, ← ad]
    show ((adf l1 8192 * adf l1 8192 + adf l2 8192 * adf l2 8192 : ℕ) : ℝ) = _
    push_cast; ring
  unfold lcV
  rw [norm_div, div_pow, norm_pow, Complex.norm_ofNat, e1, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im]
  rw [← pow_mul]; ring

theorem cstV_lcV (l1 l2 : ℕ) : cstV l1 8192 l2 8192 10 = lcV l1 l2 := by unfold cstV lcV; push_cast; ring

theorem cstV_lcV' (l1 l2 : ℕ) : cstV (Nat.sub l1 8192) (Nat.sub 8192 l1) (Nat.sub l2 8192) (Nat.sub 8192 l2) 10 = lcV l1 l2 := by
  have h (l : ℕ) : (((Nat.sub l 8192 : ℕ) : ℤ) - ((Nat.sub 8192 l : ℕ) : ℤ)) = (l : ℤ) - 8192 := by
    show ((l - 8192 : ℕ) : ℤ) - ((8192 - l : ℕ) : ℤ) = _
    omega
  unfold cstV lcV
  rw [h, h]

theorem nearC_ok {P : Type} {μ : P → ℕ → ℂ} (hμ : ∀ p, Mo L35.y (μ p)) {g : FR} {f : P → ℂ} (hg : HolF μ g f) {l1 l2 : ℕ} (h : nearC g l1 l2 = true) : ∀ p, ‖f p - lcV l1 l2 ^ 3‖ ≤ ‖lcV l1 l2‖ ^ 3 / 9 := by
  intro p
  unfold nearC at h
  split at h
  · exact absurd h Bool.false_ne_true
  · rename_i b hb
    obtain ⟨m, hb, H0⟩ := cstF_ok hb
    obtain ⟨m2, hb, H1⟩ := mulF_ok hb
    obtain ⟨m3, hb, H2⟩ := mulF_ok hb
    obtain ⟨d, hb, H3⟩ := subF_ok hb
    rw [Option.some.injEq] at hb
    rw [← hb] at h
    have k0 := H0 μ hμ
    rw [cstV_lcV'] at k0
    have k3 := H3 μ hμ _ _ hg (H2 μ hμ _ _ (H1 μ hμ _ _ k0 k0) k0) p
    have t := tot (hμ p) k3.1 (by norm_num)
    have e1 : lcV l1 l2 * lcV l1 l2 * lcV l1 l2 = lcV l1 l2 ^ 3 := by ring
    rw [e1] at t
    obtain ⟨T, hT⟩ : ∃ T, T = tm d.m := ⟨_, rfl⟩
    rw [← hT] at t h
    have h1 : 81 * (T * T * 2 ^ 60) ≤ nq l1 l2 ^ 3 * 2 ^ (2 * d.q) := by
      have := Nat.le_of_ble_eq_true h
      rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq, one_mul, one_mul] at this
      exact this
    have h2 : (81 : ℝ) * (T ^ 2 * 2 ^ 60) ≤ (nq l1 l2 : ℝ) ^ 3 * (2 ^ d.q) ^ 2 := by
      have : ((81 * (T * T * 2 ^ 60) : ℕ) : ℝ) ≤ ((nq l1 l2 ^ 3 * 2 ^ (2 * d.q) : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at this
      rw [mul_comm 2 d.q, pow_mul] at this
      have e60 : (2 : ℝ) ^ 60 = 1152921504606846976 := by norm_num
      calc (81 : ℝ) * (T ^ 2 * 2 ^ 60) = 81 * (T * T * 1152921504606846976) := by rw [e60]; ring
        _ ≤ _ := this
    have q0 : (0 : ℝ) < 2 ^ d.q := by positivity
    have h3 : ‖f p - lcV l1 l2 ^ 3‖ ^ 2 ≤ (‖lcV l1 l2‖ ^ 3 / 9) ^ 2 := by
      have e2 : (‖lcV l1 l2‖ ^ 3 / 9) ^ 2 = (‖lcV l1 l2‖ ^ 2) ^ 3 / 81 := by ring
      rw [e2, lcV_sq]
      have h4 : (‖f p - lcV l1 l2 ^ 3‖ * 2 ^ d.q) ^ 2 ≤ (T : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) t 2
      rw [mul_pow] at h4
      have h5 : 81 * (‖f p - lcV l1 l2 ^ 3‖ ^ 2 * (2 ^ d.q) ^ 2 * 2 ^ 60) ≤ (nq l1 l2 : ℝ) ^ 3 * (2 ^ d.q) ^ 2 := le_trans (by gcongr) h2
      have h6 : 81 * (‖f p - lcV l1 l2 ^ 3‖ ^ 2 * 2 ^ 60) * (2 ^ d.q) ^ 2 ≤ (nq l1 l2 : ℝ) ^ 3 * (2 ^ d.q) ^ 2 := by linarith
      have h7 := le_of_mul_le_mul_right h6 (by positivity)
      rw [div_pow, div_div, le_div_iff₀ (by positivity)]
      calc ‖f p - lcV l1 l2 ^ 3‖ ^ 2 * ((2 ^ 20) ^ 3 * 81) = 81 * (‖f p - lcV l1 l2 ^ 3‖ ^ 2 * 2 ^ 60) := by ring
        _ ≤ _ := h7
    exact le_of_sq_le_sq h3 (by positivity)

/-- two candidates are far from each other -/
def farC (l1 l2 k1 k2 : ℕ) : Bool := Nat.ble (nq l1 l2) (Nat.add (Nat.mul (adf l1 k1) (adf l1 k1)) (Nat.mul (adf l2 k2) (adf l2 k2)))

theorem farC_ok {l1 l2 k1 k2 : ℕ} (h : farC l1 l2 k1 k2 = true) : ‖lcV l1 l2‖ ≤ ‖lcV l1 l2 - lcV k1 k2‖ := by
  have h1 : nq l1 l2 ≤ adf l1 k1 * adf l1 k1 + adf l2 k2 * adf l2 k2 := Nat.le_of_ble_eq_true h
  have ad (l k : ℕ) : ((adf l k : ℕ) : ℝ) ^ 2 = (((l : ℤ) - k : ℤ) : ℝ) ^ 2 := by
    have e := adf_eq (l := l) (H := k) (x := (l : ℤ) - k) (by ring)
    rw [e, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have e1 : lcV l1 l2 - lcV k1 k2 = ((((l1 : ℤ) - k1 : ℤ) : ℂ) + (((l2 : ℤ) - k2 : ℤ) : ℂ) * Complex.I) / 2 ^ 10 := by unfold lcV; push_cast; ring
  have e2 : ‖lcV l1 l2 - lcV k1 k2‖ ^ 2 = ((((l1 : ℤ) - k1 : ℤ) : ℝ) ^ 2 + (((l2 : ℤ) - k2 : ℤ) : ℝ) ^ 2) / 2 ^ 20 := by
    rw [e1, norm_div, div_pow, norm_pow, Complex.norm_ofNat, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im]
    rw [← pow_mul]; ring
  rw [lcV_sq, e2, ← ad, ← ad]
  have h2 : (nq l1 l2 : ℝ) ≤ (adf l1 k1 : ℝ) ^ 2 + (adf l2 k2 : ℝ) ^ 2 := by
    have : ((nq l1 l2 : ℕ) : ℝ) ≤ ((adf l1 k1 * adf l1 k1 + adf l2 k2 * adf l2 k2 : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at this; linarith
  gcongr

/-- three candidates cover the cube roots of the number in the register -/
def covC (g : FR) (a b d : Cas) : Bool :=
  Nat.ble 1 (nq a.l1 a.l2) && Nat.ble 1 (nq b.l1 b.l2) && Nat.ble 1 (nq d.l1 d.l2) && nearC g a.l1 a.l2 && nearC g b.l1 b.l2 && nearC g d.l1 d.l2 &&
    farC a.l1 a.l2 b.l1 b.l2 && farC a.l1 a.l2 d.l1 d.l2 && farC b.l1 b.l2 a.l1 a.l2 && farC b.l1 b.l2 d.l1 d.l2 && farC d.l1 d.l2 a.l1 a.l2 && farC d.l1 d.l2 b.l1 b.l2

theorem nq_ne {l1 l2 : ℕ} (h : Nat.ble 1 (nq l1 l2) = true) : lcV l1 l2 ≠ 0 := by
  intro h0
  have h1 := lcV_sq l1 l2
  rw [h0, norm_zero] at h1
  have h2 : (1 : ℝ) ≤ nq l1 l2 := by exact_mod_cast Nat.le_of_ble_eq_true h
  have : (0 : ℝ) < (nq l1 l2 : ℝ) / 2 ^ 20 := by positivity
  rw [← h1] at this; norm_num at this

theorem covC_ok {P : Type} {μ : P → ℕ → ℂ} (hμ : ∀ p, Mo L35.y (μ p)) {g : FR} {f : P → ℂ} (hg : HolF μ g f) {a b d : Cas} (h : covC g a b d = true) (p : P) {L : ℂ} (hL : L ^ 3 = f p) :
    ‖L - lcV a.l1 a.l2‖ ≤ ‖L‖ / 16 ∨ ‖L - lcV b.l1 b.l2‖ ≤ ‖L‖ / 16 ∨ ‖L - lcV d.l1 d.l2‖ ≤ ‖L‖ / 16 := by
  simp only [covC, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨n1, n2⟩, n3⟩, c1⟩, c2⟩, c3⟩, f12⟩, f13⟩, f21⟩, f23⟩, f31⟩, f32⟩ := h
  obtain ⟨m, hm⟩ := cov3 hL (μ := ![lcV a.l1 a.l2, lcV b.l1 b.l2, lcV d.l1 d.l2]) (fun m => by fin_cases m; exacts [nq_ne n1, nq_ne n2, nq_ne n3])
    (fun m => by fin_cases m; exacts [nearC_ok hμ hg c1 p, nearC_ok hμ hg c2 p, nearC_ok hμ hg c3 p])
    (fun m m' hne => by
      fin_cases m <;> fin_cases m'
      · exact absurd rfl hne
      · exact farC_ok f12
      · exact farC_ok f13
      · exact farC_ok f21
      · exact absurd rfl hne
      · exact farC_ok f23
      · exact farC_ok f31
      · exact farC_ok f32
      · exact absurd rfl hne)
  fin_cases m
  · exact Or.inl hm
  · exact Or.inr (Or.inl hm)
  · exact Or.inr (Or.inr hm)

end Chk

end K40W

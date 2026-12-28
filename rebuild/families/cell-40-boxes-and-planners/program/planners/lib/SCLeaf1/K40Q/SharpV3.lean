import SCLeaf1.K40Q.SharpV2

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `SCLeaf1.K40Q.SharpV3` (scLeaf1, 2026-12-23): sharpening with a PURE restart after every Newton step

In `wF` / `wFn` the rest of the register grows about tenfold per step (the rest of `a` runs through `P(a) / P'(a)` and `a - ..` again).
Here every step restarts from the polynomial part of its result (`purF`: the rest word cleared): that register holds its own polynomial value
exactly (`rg_pur`, `purF_ok`), and the error bound of the solution takes the old rest along (`restE`). So each step adds only its own rounding.
* `purF`, `rg_pur`, `purF_ok`; `nwP` (`n` steps, each followed by the pure restart); **`wP`**, **`wP_ok`** (same statement as `wF_ok`).
-/

namespace SCLeaf1.K40Q.Sh

open K40W K40W.Flt PT PT.L35 RGC.K40B.Curve

variable {A : Type}

/-- the polynomial part of a register (rest word cleared) -/
def purF (x : FR) : FR := ⟨x.a, x.b, Nat.land x.m (2 ^ 320 - 1), x.q⟩

theorem rg_pur {μ : ℕ → ℂ} {q a b M : ℕ} {z : ℂ} (r : Rg y μ 1 q a b M z) :
    ∃ z' : ℂ, Rg y μ 1 q a b (Nat.land M (2 ^ 320 - 1)) z' ∧ ‖z - z'‖ * 2 ^ q ≤ ((Nat.shiftRight M 320 : ℕ) : ℝ) := by
  obtain ⟨⟨f, g, m, s0, s1, s2, s3, s4, s5, s6⟩, ha, hb⟩ := r
  have hD : y.D = 3 := rfl
  have hu : y.u = 64 := rfl
  have s3' : M = nd (2 ^ 80) 5 m := s3
  have dig : ∀ d < 5, m d < 2 ^ 80 := fun d hd => by
    have h1 := s4 d (by rw [hD]; omega)
    rw [hu] at h1
    calc m d < 1 * 2 ^ 64 := h1
      _ ≤ 2 ^ 80 := by norm_num
  have hsplit : nd (2 ^ 80) 5 m = nd (2 ^ 80) 4 m + m 4 * (2 ^ 80) ^ 4 := by unfold nd; rw [Finset.sum_range_succ]
  have h4 : nd (2 ^ 80) 4 m < 2 ^ 320 := by
    have h := nd_lt (W := 80) 4 m (fun s hs => dig s (by omega))
    have e : (2 : ℕ) ^ (80 * 4) = 2 ^ 320 := by norm_num
    rw [e] at h; exact h
  have e4 : ((2 : ℕ) ^ 80) ^ 4 = 2 ^ 320 := by rw [← pow_mul]
  have hland : Nat.land M (2 ^ 320 - 1) = nd (2 ^ 80) 4 m := by
    have h := Nat.and_two_pow_sub_one_eq_mod M 320
    have e : Nat.land M (2 ^ 320 - 1) = M &&& 2 ^ 320 - 1 := rfl
    rw [e, h, s3', hsplit, e4, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h4]
  have hshr : Nat.shiftRight M 320 = m 4 := by
    have e : Nat.shiftRight M 320 = M >>> 320 := rfl
    rw [e, Nat.shiftRight_eq_div_pow, s3', hsplit, e4, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt h4, zero_add]
  let m' : ℕ → ℕ := fun d => if d = 4 then 0 else m d
  have hM' : Nat.land M (2 ^ 320 - 1) = nd (2 ^ y.W) (y.D + 2) m' := by
    rw [hland]
    show nd (2 ^ 80) 4 m = nd (2 ^ 80) 5 m'
    have e : nd (2 ^ 80) 5 m' = nd (2 ^ 80) 4 m' + m' 4 * (2 ^ 80) ^ 4 := by unfold nd; rw [Finset.sum_range_succ]
    rw [e]
    have z4 : m' 4 = 0 := if_pos rfl
    rw [z4, zero_mul, add_zero]
    exact nd_congr fun s hs => (if_neg (show s ≠ 4 by omega)).symm
  refine ⟨val y μ (cx f g) / 2 ^ q, ⟨⟨f, g, m', s0, s1, s2, hM', ?_, ?_, ?_⟩, ha, hb⟩, ?_⟩
  · intro d hd
    by_cases h : d = 4
    · have : m' d = 0 := if_pos h
      rw [this]; positivity
    · have : m' d = m d := if_neg h
      rw [this]; exact s4 d hd
  · intro d hd
    have h : d ≠ 4 := by rw [hD] at hd; omega
    have : m' d = m d := if_neg h
    rw [this]; exact s5 d hd
  · have : m' (y.D + 1) = 0 := if_pos (by rw [hD])
    rw [this, div_mul_cancel₀ _ (pow_ne_zero _ two_ne_zero), sub_self, norm_zero, Nat.cast_zero]
  · rw [hshr]
    have e : (z - val y μ (cx f g) / 2 ^ q) * (2 : ℂ) ^ q = z * 2 ^ q - val y μ (cx f g) := by
      have : (2 : ℂ) ^ q ≠ 0 := pow_ne_zero _ two_ne_zero
      field_simp
    calc ‖z - val y μ (cx f g) / 2 ^ q‖ * 2 ^ q = ‖(z - val y μ (cx f g) / 2 ^ q) * (2 : ℂ) ^ q‖ := by
          rw [norm_mul, norm_pow, Complex.norm_ofNat]
      _ = ‖z * 2 ^ q - val y μ (cx f g)‖ := by rw [e]
      _ ≤ (m (y.D + 1) : ℝ) := s6
      _ = (m 4 : ℝ) := rfl

theorem purF_ok {P : Type} {μ : P → ℕ → ℂ} {x : FR} {f : P → ℂ} (h : HolF μ x f) :
    ∃ g : P → ℂ, HolF μ (purF x) g ∧ ∀ p, ‖f p - g p‖ * 2 ^ x.q ≤ ((Nat.shiftRight x.m 320 : ℕ) : ℝ) := by
  choose g hg using fun p => rg_pur (h p).1
  refine ⟨g, fun p => ⟨(hg p).1, ?_⟩, fun p => (hg p).2⟩
  have w := (h p).2
  show Nat.land (Nat.land x.m (2 ^ 320 - 1)) WM = 0
  have e1 : Nat.land (Nat.land x.m (2 ^ 320 - 1)) WM = (x.m &&& (2 ^ 320 - 1)) &&& WM := rfl
  have e2 : Nat.land x.m WM = x.m &&& WM := rfl
  rw [e1, Nat.and_assoc, Nat.and_comm (2 ^ 320 - 1) WM, ← Nat.and_assoc, ← e2, w, Nat.zero_and]

/-- the rest of a register in units `2 ^ -QE`, rounded up -/
def restE (x : FR) (QE : ℕ) : ℕ := Nat.shiftRight x.m 320 * 2 ^ QE / 2 ^ x.q + 1

/-- `n` Newton steps, each followed by the pure restart -/
def nwP (c4 c3 c2 c1 c0 : FR) (QE : ℕ) : ℕ → FR → ℕ → (FR → ℕ → Option A) → Option A
  | 0, w, en, K => K w en
  | n + 1, w, en, K => stepF c4 c3 c2 c1 c0 w fun W ig p2 p3 =>
      frc (errB ig p2 p3 c4 en QE + restE W QE) fun en' => nwP c4 c3 c2 c1 c0 QE n (purF W) en' K

theorem nwP_ok {c4 c3 c2 c1 c0 : FR} {QE : ℕ} : ∀ (n : ℕ) {w : FR} {en : ℕ} {K : FR → ℕ → Option A} {r : A},
    nwP c4 c3 c2 c1 c0 QE n w en K = some r → ∃ (W : FR) (en' : ℕ), K W en' = some r ∧
      ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo y (μ p)) → ∀ C4 C3 C2 C1 C0 a w2 : P → ℂ,
        HolF μ c4 C4 → HolF μ c3 C3 → HolF μ c2 C2 → HolF μ c1 C1 → HolF μ c0 C0 → HolF μ w a →
        (∀ p, qv (C4 p) (C3 p) (C2 p) (C1 p) (C0 p) (w2 p) = 0) → (∀ p, ‖w2 p - a p‖ * 2 ^ QE ≤ en) →
        ∃ N : P → ℂ, HolF μ W N ∧ ∀ p, ‖w2 p - N p‖ * 2 ^ QE ≤ en'
  | 0, w, en, K, r, h => ⟨w, en, h, fun _ _ _ _ _ _ _ a _ _ _ _ _ _ Ga _ hb => ⟨a, Ga, hb⟩⟩
  | n + 1, w, en, K, r, h => by
      unfold nwP at h
      obtain ⟨W, ig, p2, p3, h, H⟩ := stepF_ok h
      have h' : nwP c4 c3 c2 c1 c0 QE n (purF W) (errB ig p2 p3 c4 en QE + restE W QE) K = some r := h
      obtain ⟨W', en', hK, H'⟩ := nwP_ok n h'
      refine ⟨W', en', hK, fun μ hμ C4 C3 C2 C1 C0 a w2 G4 G3 G2 G1 G0 Ga hw hb => ?_⟩
      obtain ⟨n0, gi, gW, g2, g3⟩ := H μ hμ C4 C3 C2 C1 C0 a G4 G3 G2 G1 G0 Ga
      obtain ⟨g, Gg, hg⟩ := purF_ok gW
      refine H' μ hμ C4 C3 C2 C1 C0 g w2 G4 G3 G2 G1 G0 Gg hw fun p => ?_
      have ne := newton_err (hw p) (n0 p)
      have tg := tot (hμ p) (gi p).1 (by norm_num)
      have t2 := tot (hμ p) (g2 p).1 (by norm_num)
      have t3 := tot (hμ p) (g3 p).1 (by norm_num)
      have t4 := tot (hμ p) (G4 p).1 (by norm_num)
      have eb := errB_ge (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) tg t2 t3 t4 (hb p)
      set N1 := a p - qv (C4 p) (C3 p) (C2 p) (C1 p) (C0 p) (a p) * (qd (C4 p) (C3 p) (C2 p) (C1 p) (a p))⁻¹ with hN1
      have s1 : ‖w2 p - N1‖ * 2 ^ QE ≤ (errB ig p2 p3 c4 en QE : ℝ) :=
        (mul_le_mul_of_nonneg_right ne (by positivity)).trans eb
      have s2 : ‖N1 - g p‖ * 2 ^ W.q ≤ ((Nat.shiftRight W.m 320 : ℕ) : ℝ) := hg p
      have s3 : ‖N1 - g p‖ * 2 ^ QE ≤ (restE W QE : ℝ) := by
        have d := div_le_succ (Nat.shiftRight W.m 320 * 2 ^ QE) (2 ^ W.q) (by positivity)
        have e : ‖N1 - g p‖ * 2 ^ QE ≤ ((Nat.shiftRight W.m 320 : ℕ) : ℝ) * 2 ^ QE / 2 ^ W.q := by
          rw [le_div_iff₀ (by positivity)]
          have := mul_le_mul_of_nonneg_right s2 (by positivity : (0 : ℝ) ≤ 2 ^ QE)
          linarith
        unfold restE
        push_cast at d ⊢
        linarith
      have tri : ‖w2 p - g p‖ ≤ ‖w2 p - N1‖ + ‖N1 - g p‖ := by
        have := norm_add_le (w2 p - N1) (N1 - g p)
        rwa [sub_add_sub_cancel] at this
      have := mul_le_mul_of_nonneg_right tri (by positivity : (0 : ℝ) ≤ 2 ^ QE)
      push_cast
      linarith

/-- **sharpening with pure restarts**: from the disc `‖w2 - cstV a1 a2 c1 c2 20‖ ≤ r / 2 ^ 20`, `n` steps on the box `B` -/
def wP (B : MBox) (b2 b3 : Bool) (a1 a2 c1 c2 r n : ℕ) (K : FR → Option A) : Option A :=
  coefF B b2 b3 fun k4 k3 k2 k1 k0 => cstF a1 a2 c1 c2 20 fun w0 =>
    nwP k4 k3 k2 k1 k0 64 n w0 (r * 2 ^ 44) fun W en => slkF W (en * 2 ^ W.q / 2 ^ 64 + 1) K

/-- **the register of `w2`**, pure restarts -/
theorem wP_ok {B : MBox} {b2 b3 : Bool} {a1 a2 c1 c2 r n : ℕ} {K : FR → Option A} {z : A} (h : wP B b2 b3 a1 a2 c1 c2 r n K = some z) :
    ∃ W : FR, K W = some z ∧ ∀ (p : Pnt) (w2 w3 : ℂ), RowL (kapP (B.S p) ^ 2) (Kc b2 (B.S p)) (Kc b3 (B.S p)) w2 w3 →
      RowC ((B.X p ^ 2 : ℝ) : ℂ) ((B.Y p ^ 2 : ℝ) : ℂ) w2 w3 → ‖w2 - cstV a1 a2 c1 c2 20‖ ≤ (r : ℝ) / 2 ^ 20 →
      Rg y p.mu 1 W.q W.a W.b W.m w2 ∧ Nat.land W.m WM = 0 := by
  unfold wP at h
  obtain ⟨k4, k3, k2, k1, k0, h, HC⟩ := coefF_ok h
  obtain ⟨w0, h, H0⟩ := cstF_ok h
  obtain ⟨W, en, h, HN⟩ := nwP_ok _ h
  obtain ⟨Wf, hK, HS⟩ := slkF_ok h
  refine ⟨Wf, hK, fun p w2 w3 hL hC hd => ?_⟩
  -- the points of the statement
  let P := {q : Pnt × ℂ × ℂ // RowL (kapP (B.S q.1) ^ 2) (Kc b2 (B.S q.1)) (Kc b3 (B.S q.1)) q.2.1 q.2.2 ∧
    RowC ((B.X q.1 ^ 2 : ℝ) : ℂ) ((B.Y q.1 ^ 2 : ℝ) : ℂ) q.2.1 q.2.2 ∧ ‖q.2.1 - cstV a1 a2 c1 c2 20‖ ≤ (r : ℝ) / 2 ^ 20}
  let π : P → Pnt := fun q => q.1.1
  have hμ : ∀ q : P, Mo y ((π q).mu) := fun q => (π q).mo
  obtain ⟨G4, G3, G2, G1, G0⟩ := HC π
  have Gw := H0 (fun q : P => (π q).mu) hμ
  have hroot : ∀ q : P, qv (C4f B b2 (π q)) (C3f B b2 (π q)) (C2f B b2 b3 (π q)) (C1f B b2 (π q)) (C0f B (π q)) q.1.2.1 = 0 :=
    fun q => rows_qv q.2.1 q.2.2.1
  have hb : ∀ q : P, ‖q.1.2.1 - cstV a1 a2 c1 c2 20‖ * 2 ^ 64 ≤ ((r * 2 ^ 44 : ℕ) : ℝ) := fun q => by
    have d := q.2.2.2
    have e : ((r * 2 ^ 44 : ℕ) : ℝ) = (r : ℝ) / 2 ^ 20 * 2 ^ 64 := by push_cast; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right d (by positivity)
  obtain ⟨N, GN, hN⟩ := HN (fun q : P => (π q).mu) hμ _ _ _ _ _ _ (fun q => q.1.2.1) G4 G3 G2 G1 G0 Gw hroot hb
  have Gf := HS (fun q : P => (π q).mu) hμ N (fun q => q.1.2.1) GN fun q => by
    have t := hN q
    have e : (en : ℝ) * 2 ^ W.q / 2 ^ 64 ≤ ((en * 2 ^ W.q / 2 ^ 64 + 1 : ℕ) : ℝ) := by
      have := div_le_succ (en * 2 ^ W.q) (2 ^ 64) (by positivity)
      push_cast at this ⊢
      linarith
    have t' : ‖q.1.2.1 - N q‖ * 2 ^ W.q ≤ (en : ℝ) * 2 ^ W.q / 2 ^ 64 := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right t (by positivity : (0 : ℝ) ≤ 2 ^ W.q)
      linarith
    linarith
  exact Gf ⟨(p, w2, w3), hL, hC, hd⟩

end SCLeaf1.K40Q.Sh

#print axioms SCLeaf1.K40Q.Sh.purF_ok
#print axioms SCLeaf1.K40Q.Sh.nwP_ok
#print axioms SCLeaf1.K40Q.Sh.wP_ok

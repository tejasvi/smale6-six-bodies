import HD2

set_option autoImplicit false

/-!
# HD3.lean: input 39, the antiphase class at the kites with `H = 0`

* `alt4_real`: the two inequalities of the fourth case of the full proof's `OO50K` from the tests `E1`, `E2` of the stage `a4`.
* `G39`: the disjunction at the end of `OO50K`. `anti_num`: `G39` at a kite `x3 < x2` for a solution with `H = 0`. Relation 8: first case; relation 7: fourth case, or the order four condition fails.
* `T4Core`, `T4Sw`: the two statements about the order four condition (files PT, T4A to T4K).
* `pk4a3npcx_of`: the full proof's `PK4A3NPCX` (input 39).
-/

namespace KSB

open KS KSM KSL

/-! ### the number `cr` -/

/-- the full proof's `cr = E4 M4^(1/3) / s4` in the frame -/
noncomputable def crK (K : KT) : ℝ := (K.pi + 2 * K.m * K.a2 + 2 * K.n * K.a3 + K.m * K.n * K.g) / (1 + 2 * (K.m + K.n) + K.m * K.n)

theorem crK_swap (K : KT) : crK K.swap = crK K := by
  show (K.pi + 2 * K.n * K.a3 + 2 * K.m * K.a2 + K.n * K.m * K.g) / (1 + 2 * (K.n + K.m) + K.n * K.m) = _
  unfold crK
  congr 1 <;> ring

theorem mv_sum {K : KT} {m0 cc cc' s : ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} (h : Frame K.toKD m0 cc cc' s Z W P) :
    mvF K m0 0 + mvF K m0 1 + mvF K m0 2 + mvF K m0 3 = s ^ 3 := by
  show m0 + m0 + m0 * K.m + m0 * K.n = s ^ 3
  rw [h.hq3]; unfold KD.M; ring

theorem cr_val {K : KT} {m0 cc cc' s : ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} (h : Frame K.toKD m0 cc cc' s Z W P) :
    (k4CoreEnergy (mvF K m0) P).re * (s ^ 3) ^ (Inv.inv ((3 : ℕ) : ℝ)) / e2 (mvF K m0) = crK K := by
  have hE : (s : ℂ) * k4CoreEnergy (mvF K m0) P = ((m0 ^ 2 * (K.pi + 2 * K.m * K.a2 + 2 * K.n * K.a3 + K.m * K.n * K.g) : ℝ) : ℂ) := by
    show (s : ℂ) * (((m0 * m0 : ℝ) : ℂ) * P 0 1 + ((m0 * (m0 * K.m) : ℝ) : ℂ) * P 0 2 + ((m0 * (m0 * K.n) : ℝ) : ℂ) * P 0 3 + ((m0 * (m0 * K.m) : ℝ) : ℂ) * P 1 2 +
      ((m0 * (m0 * K.n) : ℝ) : ℂ) * P 1 3 + ((m0 * K.m * (m0 * K.n) : ℝ) : ℂ) * P 2 3) = _
    push_cast
    linear_combination (m0 : ℂ) ^ 2 * h.hP01 + ((m0 : ℂ) ^ 2 * K.m) * h.hP02 + ((m0 : ℂ) ^ 2 * K.n) * h.hP03 + ((m0 : ℂ) ^ 2 * K.m) * h.hP12 + ((m0 : ℂ) ^ 2 * K.n) * h.hP13 +
      ((m0 : ℂ) ^ 2 * K.m * K.n) * h.hP23
  have hE' : s * (k4CoreEnergy (mvF K m0) P).re = m0 ^ 2 * (K.pi + 2 * K.m * K.a2 + 2 * K.n * K.a3 + K.m * K.n * K.g) := by
    have h1 := congrArg Complex.re hE
    rwa [Complex.re_ofReal_mul, Complex.ofReal_re] at h1
  have hr : (s ^ 3) ^ (Inv.inv ((3 : ℕ) : ℝ)) = s := Real.pow_rpow_inv_natCast h.hq.le (by norm_num)
  have he : e2 (mvF K m0) = m0 ^ 2 * (1 + 2 * (K.m + K.n) + K.m * K.n) := by
    show m0 * m0 + m0 * (m0 * K.m) + m0 * (m0 * K.n) + m0 * (m0 * K.m) + m0 * (m0 * K.n) + m0 * K.m * (m0 * K.n) = _
    ring
  rw [hr, he, mul_comm _ s, hE', mul_div_mul_left _ _ (pow_ne_zero 2 h.hm0.ne')]
  rfl

/-! ### the fourth case over the reals -/

theorem alt4_real {m0 G ρ A1 C1 κ0 Kk M s θ L T il kt P Q Ab Cb : ℝ} (hK : 0 < Kk) (hM : 0 < M) (hs : 0 < s) (hρ : 0 < ρ) (hL : 0 < L)
    (h1 : ρ ^ 3 = G * θ * M * L) (h2 : G * Kk * M ^ 2 = s ^ 2 * ρ ^ 2) (h3 : s ^ 3 = m0 * M) (h4 : 36 * Kk * M ^ 2 * κ0 = θ ^ 3 * s ^ 5 * T) (h5 : il * L = -Kk)
    (h6 : kt = -(il ^ 3 * M ^ 2 * T)) (hE1 : 0 < 64 * (P ^ 2 * A1 ^ 3) - Q ^ 2 * (C1 * (Kk * M ^ 2)) ^ 3)
    (hE2 : 0 < (108 * A1 * P ^ 2 - Q ^ 2 * M ^ 2 * kt) ^ 3 - 19683 * (Q ^ 2 * (C1 * (Kk * M ^ 2)) ^ 3 * (P ^ 2) ^ 2)) (hA : Ab = m0 * G * ρ * A1) (hC : Cb = m0 * ρ ^ 3 * C1) :
    Q ^ 2 * (s ^ 3) ^ 2 * Cb ^ 3 ≤ 64 * Ab ^ 3 * P ^ 2 ∧ 27 * Q ^ 2 * (s ^ 3) ^ 2 * Cb ^ 3 * P ^ 4 ≤ 64 * (3 * Ab * P ^ 2 - Q ^ 2 * (s ^ 3) ^ 2 * κ0) ^ 3 := by
  have hl : ρ ^ 2 * M * L ≠ 0 := by positivity
  have k1 : s ^ 2 * θ = -(ρ * M * il) := by
    have k0 : ρ ^ 2 * M * L * (s ^ 2 * θ + ρ * M * il) = 0 := by
      linear_combination -(Kk * M ^ 2) * h1 - (θ * M * L) * h2 + (ρ ^ 3 * M ^ 2) * h5
    have k := (mul_eq_zero.mp k0).resolve_left hl
    linarith
  have k3 : (s ^ 2 * θ) ^ 3 = -(ρ * M * il) ^ 3 := by rw [k1]; ring
  have f1 : Kk * M ^ 3 * Ab = s ^ 5 * ρ ^ 3 * A1 := by rw [hA]; linear_combination (m0 * M * ρ * A1) * h2 - (s ^ 2 * ρ ^ 3 * A1) * h3
  have f2 : 36 * Kk * M ^ 3 * (3 * Ab * P ^ 2 - Q ^ 2 * (s ^ 3) ^ 2 * κ0) = s ^ 5 * ρ ^ 3 * (108 * A1 * P ^ 2 - Q ^ 2 * M ^ 2 * kt) := by
    rw [h6]; linear_combination (108 * P ^ 2) * f1 - (M * Q ^ 2 * s ^ 6) * h4 - (M * Q ^ 2 * s ^ 5 * T) * k3
  have f3 : Kk ^ 3 * M ^ 9 * Cb ^ 3 = s ^ 9 * ρ ^ 9 * (C1 * (Kk * M ^ 2)) ^ 3 := by
    have k9 : s ^ 9 = (m0 * M) ^ 3 := by rw [← h3]; ring
    rw [k9, hC]; ring
  have f1c : (Kk * M ^ 3 * Ab) ^ 3 = (s ^ 5 * ρ ^ 3 * A1) ^ 3 := by rw [f1]
  have f2c : (36 * Kk * M ^ 3 * (3 * Ab * P ^ 2 - Q ^ 2 * (s ^ 3) ^ 2 * κ0)) ^ 3 = (s ^ 5 * ρ ^ 3 * (108 * A1 * P ^ 2 - Q ^ 2 * M ^ 2 * kt)) ^ 3 := by rw [f2]
  have p1 : 0 < Kk ^ 3 * M ^ 9 := by positivity
  have p2 : 0 < s ^ 15 * ρ ^ 9 := by positivity
  constructor
  · have g1 : Kk ^ 3 * M ^ 9 * (64 * Ab ^ 3 * P ^ 2 - Q ^ 2 * (s ^ 3) ^ 2 * Cb ^ 3) = s ^ 15 * ρ ^ 9 * (64 * (P ^ 2 * A1 ^ 3) - Q ^ 2 * (C1 * (Kk * M ^ 2)) ^ 3) := by
      linear_combination (64 * P ^ 2) * f1c - (Q ^ 2 * s ^ 6) * f3
    have g2 := mul_pos p2 hE1
    rw [← g1] at g2
    have g3 := (mul_pos_iff_of_pos_left p1).mp g2
    linarith
  · obtain ⟨X, hX⟩ : ∃ X, X = 108 * A1 * P ^ 2 - Q ^ 2 * M ^ 2 * kt := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y, Y = 3 * Ab * P ^ 2 - Q ^ 2 * (s ^ 3) ^ 2 * κ0 := ⟨_, rfl⟩
    rw [← hX] at hE2 f2c
    rw [← hY] at f2c ⊢
    have g1 : 46656 * (Kk ^ 3 * M ^ 9) * (64 * Y ^ 3 - 27 * Q ^ 2 * (s ^ 3) ^ 2 * Cb ^ 3 * P ^ 4) =
        64 * (s ^ 15 * ρ ^ 9) * (X ^ 3 - 19683 * (Q ^ 2 * (C1 * (Kk * M ^ 2)) ^ 3 * (P ^ 2) ^ 2)) := by
      linear_combination 64 * f2c - (1259712 * Q ^ 2 * s ^ 6 * P ^ 4) * f3
    have g2 := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 64) p2) hE2
    rw [← g1] at g2
    have g3 := (mul_pos_iff_of_pos_left (mul_pos (by norm_num : (0 : ℝ) < 46656) p1)).mp g2
    linarith

/-! ### the full proof's disjunction -/

/-- the disjunction at the end of the full proof's `OO50K` -/
def G39 (A C K M4 E4 cr : ℝ) : Prop :=
  ((0 ≤ A ∧ 0 ≤ C ∧ K ≤ 0 ∧ (0 < A ∨ 0 < C ∨ K < 0)) ∨ (A ≤ 0 ∧ C ≤ 0 ∧ 0 ≤ K ∧ (A < 0 ∨ C < 0 ∨ 0 < K))) ∨
  ((A ≤ 0 ∧ C ≤ 0 ∧ (A < 0 ∨ C < 0) ∧ (M4 ^ 2 * (-K) - 10800 * (-A)) ^ 3 < 5467500 * M4 ^ 2 * (-C) ^ 3 ∧
      64 * E4 ^ 3 * (-K) ≤ 3 * (-A) * M4 ^ 3 + 3 * (-C) * E4 * M4 ^ 2) ∨
    (0 ≤ A ∧ 0 ≤ C ∧ (0 < A ∨ 0 < C) ∧ (M4 ^ 2 * K - 10800 * A) ^ 3 < 5467500 * M4 ^ 2 * C ^ 3 ∧ 64 * E4 ^ 3 * K ≤ 3 * A * M4 ^ 3 + 3 * C * E4 * M4 ^ 2)) ∨
  (cr ≤ 31 / 12 ∧
    ((A ≤ 0 ∧ C ≤ 0 ∧ (A < 0 ∨ C < 0) ∧
        64 * ((9 * (cr - 1)) ^ 2 * M4 ^ 2 * (-K) - 3 * (-A) * (22 - 3 * cr) ^ 2) ^ 3 ≤ 27 * (9 * (cr - 1)) ^ 2 * M4 ^ 2 * (-C) ^ 3 * (22 - 3 * cr) ^ 4) ∨
      (0 ≤ A ∧ 0 ≤ C ∧ (0 < A ∨ 0 < C) ∧
        64 * ((9 * (cr - 1)) ^ 2 * M4 ^ 2 * K - 3 * A * (22 - 3 * cr) ^ 2) ^ 3 ≤ 27 * (9 * (cr - 1)) ^ 2 * M4 ^ 2 * C ^ 3 * (22 - 3 * cr) ^ 4))) ∨
  (cr ≤ 31 / 12 ∧ 0 < |A| ∧ (9 * (cr - 1)) ^ 2 * M4 ^ 2 * |C| ^ 3 ≤ 64 * |A| ^ 3 * (22 - 3 * cr) ^ 2 ∧
    27 * (9 * (cr - 1)) ^ 2 * M4 ^ 2 * |C| ^ 3 * (22 - 3 * cr) ^ 4 ≤ 64 * (3 * |A| * (22 - 3 * cr) ^ 2 - (9 * (cr - 1)) ^ 2 * M4 ^ 2 * |K|) ^ 3)

/-- the full proof's `A`, `C` of the antiphase class -/
noncomputable def AO (mv : Fin 4 → ℝ) (W y : Fin 4 → ℂ) (al be : Fin 4 → ℝ) : ℝ :=
  2 * mv 0 * al 0 * (W 0 * y 0).im + al 0 * be 0 * (mv 2 * al 2 * (W 2).re * (y 2).re + mv 3 * al 3 * (W 3).re * (y 3).re)
noncomputable def CO (mv : Fin 4 → ℝ) (Z y : Fin 4 → ℂ) (al be : Fin 4 → ℝ) : ℝ :=
  2 * mv 0 * al 0 * (y 0 / Z 0).im + al 0 * be 0 * (mv 2 * al 2 * ((y 2).re / (Z 2).re) + mv 3 * al 3 * ((y 3).re / (Z 3).re))

theorem oo50_iff (mv : Fin 4 → ℝ) (M4 s4 E4 : ℝ) (Z W : Fin 4 → ℂ) (P : Fin 4 → Fin 4 → ℂ) (y : Fin 4 → ℂ) (al be : Fin 4 → ℝ) :
    OO50K mv M4 s4 E4 Z W P y al be ↔ ∀ dz dw : Fin 4 → ℂ, dz 2 = 0 → (∀ i, K4LinRowZ ![mv 0, mv 0, mv 2, mv 3] Z W P dz dw i = 0) →
      (∀ i, K4LinRowW ![mv 0, mv 0, mv 2, mv 3] Z W P dz dw i = b0K mv Z y al be i) →
      G39 (AO mv W y al be) (CO mv Z y al be) (-(k4CoreT3K ![mv 0, mv 0, mv 2, mv 3] Z W dz dw (b0K mv Z y al be) P).re) M4 E4 (E4 * M4 ^ (Inv.inv ((3 : ℕ) : ℝ)) / s4) := Iff.rfl

/-! ### the order four condition (files PT, T4A to T4K) -/

/-- the four signs of the stage `t4` contradict the order four condition -/
def T4Core : Prop :=
  ∀ {K : KT} {sc : ℝ} {q : SKit ℝ} {l : SKitE ℝ} {m0 cc cc' s κ u0 u0' u2 u3 : ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} {b : Fin 4 → ℂ},
    Fk 7 K u0 u0' u2 u3 → Tyr K.toKD → 0 < K.pi → K.toKD.D3 ≠ 0 → IsKit K.toKD q → IsKitE K.toKD l → (sE 7 sc q l K.toKD.ta K.toKD.tb).la < 0 →
    KS.four numR (f0r 7 (sW 7 q)) (f0i numR 7 (sW 7 q)) (f2 numR 7 (sW 7 q)) (f3 numR 7 (sW 7 q)) q l (sF q) (sJ q) (sA q) (sG q l) (sN q K.toKD.ta K.toKD.tb)
      (sE 7 sc q l K.toKD.ta K.toKD.tb) (sD 7 sc q l K.toKD.ta K.toKD.tb) (sZ 7 sc q l K.toKD.ta K.toKD.tb) →
    Frame K.toKD m0 cc cc' s Z W P → κ ≠ 0 → SV K.toKD m0 (κ * u0) (κ * u0') (κ * u2) (κ * u3) b → ¬ KST.T4S ![m0, m0, m0 * K.m, m0 * K.n] Z W P b

/-- the order four condition does not depend on the names of the bodies 2 and 3 -/
def T4Sw : Prop :=
  ∀ {m0 m2 m3 : ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} {b : Fin 4 → ℂ}, (∀ i j, P i j = P j i) → KST.T4S ![m0, m0, m2, m3] Z W P b →
    KST.T4S ![m0, m0, m3, m2] (fun i => Z (sw23 i)) (fun i => W (sw23 i)) (fun i j => P (sw23 i) (sw23 j)) (fun i => b (sw23 i))

/-! ### relation 7 -/

/-- **relation 7**: the fourth case of the full proof's `OO50K` -/
theorem spot_7 (t4c : T4Core) {K : KT} {m0 cc cc' s ρ u0 u0' u2 u3 : ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} (hF : Fk 7 K u0 u0' u2 u3) (hT : Tyr K.toKD) (hp : 0 < K.pi)
    (hD : K.toKD.D3 ≠ 0) (hS : SpotK 7 K) (h : Frame K.toKD m0 cc cc' s Z W P) (hr0 : 0 < ρ) (hrc : ρ ^ 2 * cc = 1) {dz dw b : Fin 4 → ℂ}
    (hb : SV K.toKD m0 (ρ ^ 3 * u0) (ρ ^ 3 * u0') (ρ ^ 3 * u2) (ρ ^ 3 * u3) b) (h2 : dz 2 = 0) (hZ : ∀ i, K4LinRowZ ![m0, m0, m0 * K.m, m0 * K.n] Z W P dz dw i = 0)
    (hW : ∀ i, K4LinRowW ![m0, m0, m0 * K.m, m0 * K.n] Z W P dz dw i = b i) (hT4 : KST.T4S ![m0, m0, m0 * K.m, m0 * K.n] Z W P b) {A C : ℝ}
    (hA : A = m0 * cc' * ρ * Aan K 1 (-1)) (hC : C = m0 * ρ ^ 3 * Can K 1 (-1)) (E4 : ℝ) :
    G39 A C (-(k4CoreT3K ![m0, m0, m0 * K.m, m0 * K.n] Z W dz dw b P).re) (s ^ 3) E4 (crK K) := by
  obtain ⟨sc, q, l, hq, hl, H⟩ := hS
  obtain ⟨hla, H1⟩ := spot_st H
  obtain ⟨xi, S⟩ := sSt (l := l) hT hp hq hl
  have H2 : (ac7 numR q (sJ q) (sA q) (sR q) (sN q K.toKD.ta K.toKD.tb) (sW 7 q) (sT 7 q)).At < 0 ∧
      ((ac7 numR q (sJ q) (sA q) (sR q) (sN q K.toKD.ta K.toKD.tb) (sW 7 q) (sT 7 q)).Ct < 0 ∧
        (alt4 numR q (sF q) (sA q) (sN q K.toKD.ta K.toKD.tb) (sE 7 sc q l K.toKD.ta K.toKD.tb) (sZ 7 sc q l K.toKD.ta K.toKD.tb)
            (ac7 numR q (sJ q) (sA q) (sR q) (sN q K.toKD.ta K.toKD.tb) (sW 7 q) (sT 7 q)) ∨
          KS.four numR (f0r 7 (sW 7 q)) (f0i numR 7 (sW 7 q)) (f2 numR 7 (sW 7 q)) (f3 numR 7 (sW 7 q)) q l (sF q) (sJ q) (sA q) (sG q l) (sN q K.toKD.ta K.toKD.tb)
            (sE 7 sc q l K.toKD.ta K.toKD.tb) (sD 7 sc q l K.toKD.ta K.toKD.tb) (sZ 7 sc q l K.toKD.ta K.toKD.tb))) := H1
  obtain ⟨tA, tC, H3⟩ := H2
  have hκ0 : ρ ^ 3 ≠ 0 := pow_ne_zero 3 hr0.ne'
  rcases H3 with H3 | H3
  swap
  · exact absurd hT4 (t4c hF hT hp hD hq hl hla H3 h hκ0 hb)
  obtain ⟨θ, hκ, hκθ, hK0⟩ := spot_K0 hF hT hp hD hq hl hla h hκ0 hb h2 hZ hW
  obtain ⟨a1, a2⟩ := ac7_val S (hF.t3 S) (pw_E _ _ _) (ac7_E q (sJ q) (sA q) (sR q) (sN q K.toKD.ta K.toKD.tb) (sW 7 q) (sT 7 q))
  obtain ⟨v, hv⟩ : ∃ v, v = ac7 numR q (sJ q) (sA q) (sR q) (sN q K.toKD.ta K.toKD.tb) (sW 7 q) (sT 7 q) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = sE 7 sc q l K.toKD.ta K.toKD.tb := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = sZ 7 sc q l K.toKD.ta K.toKD.tb := ⟨_, rfl⟩
  rw [← hv] at a1 a2 tA tC H3
  rw [← he] at H3 hla hκ
  rw [← hz] at H3 hK0
  have E := a4_E q (sF q) (sA q) (sN q K.toKD.ta K.toKD.tb) e z v
  obtain ⟨o, ho⟩ : ∃ o, o = a4 numR q (sF q) (sA q) (sN q K.toKD.ta K.toKD.tb) e z v := ⟨_, rfl⟩
  have H4 : z.Th < 0 ∧ (0 < o.cm ∧ (0 < o.E1 ∧ (0 < o.F ∧ 0 < o.E2))) := by rw [ho]; exact H3
  rw [← ho] at E
  obtain ⟨hTh, hcm, hE1, -, hE2⟩ := H4
  rw [a1] at tA
  rw [a2] at tC
  have hn3 : 0 < K.n ^ 3 := pow_pos K.hn 3
  have tC' : Can K 1 (-1) < 0 := neg_l hn3 tC
  have hM : 0 < K.toKD.M := M_pos K.toKD
  have hK : 0 < K.toKD.K := K.toKD.K_pos
  -- the numbers of the stage
  have n3 : o.n3 = K.n ^ 3 := by rw [E.n3, S.pA.n]; ring
  have cr : o.cr = crK K := by
    have s4 : o.s4 = 1 + 2 * (K.m + K.n) + K.m * K.n := by rw [E.s4, S.pA.m, S.pA.n]
    have hH : o.H = K.pi + 2 * K.m * K.a2 + 2 * K.n * K.a3 + K.m * K.n * K.g := by
      rw [E.H, S.pF.iq, abs_of_pos hp, S.hq.a2, S.hq.a3, S.pA.m, S.pA.n, S.pN.ga, inv_inv]; ring
    rw [E.cr, E.is4, hH, s4]; unfold crK; rw [div_eq_mul_inv]
  have P2 : o.P2 = (22 - 3 * crK K) ^ 2 := by rw [E.P2, E.Pc, cr]; ring
  have Q2 : o.Q2 = (9 * (crK K - 1)) ^ 2 := by rw [E.Q2, E.Qc, cr]; ring
  have MM : o.MM = K.toKD.M ^ 2 := by rw [E.MM, S.pA.M]; ring
  have KM : o.KM = K.toKD.K * K.toKD.M ^ 2 := by rw [E.KM, MM, S.pF.K]
  have C1 : o.C1 = -Can K 1 (-1) := by rw [E.C1, a2, n3, mul_comm (K.n ^ 3), mul_assoc, mul_inv_cancel₀ hn3.ne', mul_one]
  have C3 : o.C3 = (-Can K 1 (-1) * (K.toKD.K * K.toKD.M ^ 2)) ^ 3 := by rw [E.C3, C1, KM]; ring
  have e1 : o.E1 = 64 * ((22 - 3 * crK K) ^ 2 * (-Aan K 1 (-1)) ^ 3) - (9 * (crK K - 1)) ^ 2 * (-Can K 1 (-1) * (K.toKD.K * K.toKD.M ^ 2)) ^ 3 := by
    rw [E.E1, E.A2, a1, C3, P2, Q2]; ring
  have kt : o.kt = -(o.il ^ 3 * K.toKD.M ^ 2 * -z.Th) := by rw [E.kt, MM]; ring
  have hsm : 0 < o.sm := by rw [E.sm]; norm_num
  have e2 : o.E2 = o.sm ^ 3 * ((108 * -Aan K 1 (-1) * (22 - 3 * crK K) ^ 2 - (9 * (crK K - 1)) ^ 2 * K.toKD.M ^ 2 * o.kt) ^ 3 -
      19683 * ((9 * (crK K - 1)) ^ 2 * (-Can K 1 (-1) * (K.toKD.K * K.toKD.M ^ 2)) ^ 3 * ((22 - 3 * crK K) ^ 2) ^ 2)) := by
    rw [E.E2, E.G, E.F, a1, C3, P2, Q2, MM]; ring
  have hLn : e.la * K.n ^ 3 < 0 := mul_neg_of_neg_of_pos hla hn3
  have il : o.il * -(e.la * K.n ^ 3) = -K.toKD.K := by
    rw [E.il, S.pF.K, n3]; linear_combination (-K.toKD.K) * inv_mul_cancel₀ hLn.ne
  rw [e1] at hE1
  rw [e2] at hE2
  have hE2' := (mul_pos_iff_of_pos_left (pow_pos hsm 3)).mp hE2
  obtain ⟨K0, eK0⟩ : ∃ K0, K0 = (k4CoreT3K ![m0, m0, m0 * K.m, m0 * K.n] Z W dz dw b P).re := ⟨_, rfl⟩
  rw [← eK0] at hK0 ⊢
  have hK0n : K0 < 0 := by
    have k1 := (sign_K0 (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 36) hK) (pow_pos hM 2)) (pow_pos h.hq 5) hκθ hK0).2 hTh
    exact neg_l (pow_pos hr0 3) k1
  have Apos : 0 < A := by
    rw [hA]; exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h.hm0 h.hc') hr0) tA
  have Cneg : C < 0 := by rw [hC]; exact mul_neg_of_pos_of_neg (mul_pos h.hm0 (pow_pos hr0 3)) tC'
  obtain ⟨i1, i2⟩ := alt4_real (m0 := m0) (G := -cc') (ρ := ρ) (A1 := -Aan K 1 (-1)) (C1 := -Can K 1 (-1)) (κ0 := -K0) (Kk := K.toKD.K) (M := K.toKD.M) (s := s) (θ := θ)
    (L := -(e.la * K.n ^ 3)) (T := -z.Th) (il := o.il) (kt := o.kt) (P := 22 - 3 * crK K) (Q := 9 * (crK K - 1)) (Ab := A) (Cb := -C) hK hM h.hq hr0 (by linarith)
    (by linear_combination hκ) (by linear_combination (-ρ ^ 2) * h.hcc + (cc' * K.toKD.K * K.toKD.M ^ 2) * hrc) h.hq3 (by linear_combination -hK0) il kt hE1 hE2' (by rw [hA]; ring) (by rw [hC]; ring)
  refine Or.inr (Or.inr (Or.inr ⟨?_, ?_, ?_, ?_⟩))
  · have k1 := E.cm; rw [cr] at k1; linarith
  · exact abs_pos.mpr Apos.ne'
  · rw [abs_of_pos Apos, abs_of_neg Cneg]; exact i1
  · rw [abs_of_pos Apos, abs_of_neg Cneg, abs_of_pos (by linarith : 0 < -K0)]; exact i2

/-! ### the antiphase class at a kite with `H = 0` -/

/-- **input 39 at a kite `x3 < x2`** -/
theorem anti_num (hA : AllEnds) (t4c : T4Core) {K : KT} (hx : K.x3 < K.x2) {m0 cc cc' s ρ : ℝ} {Z W y : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} {a b : Fin 4 → ℝ}
    (h : Frame K.toKD m0 cc cc' s Z W P) (hG : GV (mvF K m0) Z W P) (hr0 : 0 < ρ) (hrc : ρ ^ 2 * cc = 1) (hR : Roots K ρ 1 1 1 y)
    (ha : ∀ i, a i = 1 ∨ a i = -1) (a0 : a 0 = 1) (b0 : b 0 = 1) (h01 : a 0 = -a 1) (hAn : K.Anti (a 2) (a 3)) {dz dw : Fin 4 → ℂ}
    (hS : SolH (mvF K m0) Z W P (b0K (mvF K m0) Z y a b) dz dw) (hT4 : KST.T4S (mvF K m0) Z W P (b0K (mvF K m0) Z y a b)) (E4 : ℝ) :
    G39 (AO (mvF K m0) W y a b) (CO (mvF K m0) Z y a b) (-(k4CoreT3K (mvF K m0) Z W dz dw (b0K (mvF K m0) Z y a b) P).re) (s ^ 3) E4 (crK K) := by
  have g2 : b 0 * 1 * (a 2 * 1) = a 2 := by rw [b0]; ring
  have g3 : b 0 * 1 * (a 3 * 1) = a 3 := by rw [b0]; ring
  have hAO : AO (mvF K m0) W y a b = m0 * cc' * ρ * Aan K (a 2) (a 3) := by
    show 2 * m0 * a 0 * (W 0 * y 0).im + a 0 * b 0 * (m0 * K.m * a 2 * (W 2).re * (y 2).re + m0 * K.n * a 3 * (W 3).re * (y 3).re) = _
    rw [A_anti h hR, g2, g3, a0]; ring
  have hCO : CO (mvF K m0) Z y a b = m0 * ρ ^ 3 * Can K (a 2) (a 3) := by
    show 2 * m0 * a 0 * (y 0 / Z 0).im + a 0 * b 0 * (m0 * K.m * a 2 * ((y 2).re / (Z 2).re) + m0 * K.n * a 3 * ((y 3).re / (Z 3).re)) = _
    rw [C_anti h hrc hR, g2, g3, a0]; ring
  have hb := sv_of_sgn h hrc hR (sgn_A (K := K) (m0 := m0) (Z := Z) (y := y) (b := b) h01)
  have tor := tor_of_sgn h hR (sgn_A (K := K) (m0 := m0) (Z := Z) (y := y) (b := b) h01) (by
    rw [a0, b0]; unfold KT.Anti at hAn; linear_combination -hAn)
  have e0 : 1 * ρ ^ 3 * (0 * K.cr - -a 0 * K.ci) = ρ ^ 3 * K.ci := by rw [a0]; ring
  have e0' : 1 * ρ ^ 3 * (0 * K.ci + -a 0 * K.cr) = ρ ^ 3 * -K.cr := by rw [a0]; ring
  have f2 : -(a 0 * b 0) * a 2 * 1 * ρ ^ 3 * K.y2 ^ 3 = ρ ^ 3 * (-a 2 * K.y2 ^ 3) := by rw [a0, b0]; ring
  have f3 : -(a 0 * b 0) * a 3 * 1 * ρ ^ 3 * K.y3 ^ 3 = ρ ^ 3 * (-a 3 * K.y3 ^ 3) := by rw [a0, b0]; ring
  rw [e0, e0', f2, f3] at hb
  have hH0 := fun hD => anti_frame h hD hr0 hrc hR (ha 0) h01 (by rw [g2, g3]; exact hAn) hS.z hS.w hS.H
  rw [g2, g3] at hH0
  obtain ⟨dz', dw', z2, gZ, gW, gK⟩ := gauge2 h.hsym hG (Z_ne h) hS tor
  have gK' : (k4CoreT3K (mvF K m0) Z W dz dw (b0K (mvF K m0) Z y a b) P).re = (k4CoreT3K ![m0, m0, m0 * K.m, m0 * K.n] Z W dz' dw' (b0K (mvF K m0) Z y a b) P).re := by rw [gK]
  have hκ : ρ ^ 3 ≠ 0 := pow_ne_zero 3 hr0.ne'
  -- the sign pattern
  have hp : a 3 = -1 ∧ ((a 2 = 1 ∧ RelP 7 K) ∨ (a 2 = -1 ∧ RelP 8 K)) := by
    rcases ha 2 with h2 | h2 <;> rcases ha 3 with h3 | h3 <;> rw [h2, h3] at hAn
    · exfalso; unfold KT.Anti at hAn; linarith [K.hq, ny3_pos K, my2_pos K]
    · exact ⟨h3, Or.inl ⟨h2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hAn⟩)))))⟩⟩
    · exfalso
      have h4 := (box6_of hA K 8 hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr hAn⟩))))))).2.2.2.1 rfl
      unfold KT.Anti at hAn h4; linarith [ny3_pos K]
    · exact ⟨h3, Or.inr ⟨h2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl hAn⟩)))))⟩⟩
  obtain ⟨h3, hp⟩ := hp
  rw [gK']
  rcases hp with ⟨h2, hr⟩ | ⟨h2, hr⟩
  · obtain ⟨hpi, hT, hEnd⟩ := end_of hA hx hr
    have hD := (r6_of_end hEnd).1
    have h1 := hH0 hD
    rw [h2, h3] at h1 hAn hAO hCO hb
    have hSp : SpotK 7 K := spotK_of hT hEnd fun hR' => hR'.2.2.2.1 rfl h1
    have hF : Fk 7 K K.ci (-K.cr) (-1 * K.y2 ^ 3) (- -1 * K.y3 ^ 3) := ⟨Or.inr (Or.inr (Or.inl ⟨rfl, hAn, rfl, rfl, by ring, by ring⟩))⟩
    exact spot_7 t4c hF hT hpi hD hSp h hr0 hrc hb z2 gZ gW hT4 hAO hCO E4
  · obtain ⟨hpi, hT, hEnd⟩ := end_of hA hx hr
    have hD := (r6_of_end hEnd).1
    have h1 := hH0 hD
    rw [h2, h3] at h1 hAn hAO hCO hb
    have hSp : SpotK 8 K := spotK_of hT hEnd fun hR' => hR'.2.2.2.2.1 rfl h1
    have hF : Fk 8 K K.ci (-K.cr) (- -1 * K.y2 ^ 3) (- -1 * K.y3 ^ 3) := ⟨Or.inr (Or.inr (Or.inr ⟨rfl, hAn, rfl, rfl, by ring, by ring⟩))⟩
    obtain ⟨k1, k2, k3⟩ := spot_8 hF hT hpi hD hSp h hκ hb z2 gZ gW
    have k4 := neg_l (pow_pos hr0 3) k1
    have k5 : AO (mvF K m0) W y a b < 0 := by
      rw [hAO]; exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h.hm0 h.hc') hr0) k2
    have k6 : CO (mvF K m0) Z y a b < 0 := by rw [hCO]; exact mul_neg_of_pos_of_neg (mul_pos h.hm0 (pow_pos hr0 3)) k3
    exact Or.inl (Or.inr ⟨k5.le, k6.le, by linarith, Or.inl k5⟩)

/-! ### exchange of the bodies 2 and 3 -/

theorem b0K_sw (K : KT) (m0 : ℝ) (Z y : Fin 4 → ℂ) (a b : Fin 4 → ℝ) :
    b0K (mvF K.swap m0) (fun i => Z (sw23 i)) (fun i => y (sw23 i)) (fun i => a (sw23 i)) (fun i => b (sw23 i)) = fun i => b0K (mvF K m0) Z y a b (sw23 i) := by
  funext i
  revert i
  apply four
  · show ((m0 * a (sw23 0) : ℝ) : ℂ) * (-Complex.I) * (y (sw23 0) / Z (sw23 0)) = b0K (mvF K m0) Z y a b (sw23 0)
    rw [s23_0]; rfl
  · show ((m0 * a (sw23 1) : ℝ) : ℂ) * (-Complex.I) * (y (sw23 1) / Z (sw23 1)) = b0K (mvF K m0) Z y a b (sw23 1)
    rw [s23_1]; rfl
  · show ((m0 * K.n * (-(a (sw23 0) * b (sw23 0)) * a (sw23 2)) : ℝ) : ℂ) * (y (sw23 2) / Z (sw23 2)) = b0K (mvF K m0) Z y a b (sw23 2)
    rw [s23_0, s23_2]; rfl
  · show ((m0 * K.m * (-(a (sw23 0) * b (sw23 0)) * a (sw23 3)) : ℝ) : ℂ) * (y (sw23 3) / Z (sw23 3)) = b0K (mvF K m0) Z y a b (sw23 3)
    rw [s23_0, s23_3]; rfl

theorem AO_sw (K : KT) (m0 : ℝ) (W y : Fin 4 → ℂ) (a b : Fin 4 → ℝ) :
    AO (mvF K.swap m0) (fun i => W (sw23 i)) (fun i => y (sw23 i)) (fun i => a (sw23 i)) (fun i => b (sw23 i)) = AO (mvF K m0) W y a b := by
  show 2 * m0 * a (sw23 0) * (W (sw23 0) * y (sw23 0)).im + a (sw23 0) * b (sw23 0) * (m0 * K.n * a (sw23 2) * (W (sw23 2)).re * (y (sw23 2)).re + m0 * K.m * a (sw23 3) * (W (sw23 3)).re * (y (sw23 3)).re) =
    2 * m0 * a 0 * (W 0 * y 0).im + a 0 * b 0 * (m0 * K.m * a 2 * (W 2).re * (y 2).re + m0 * K.n * a 3 * (W 3).re * (y 3).re)
  rw [s23_0, s23_2, s23_3]; ring

theorem CO_sw (K : KT) (m0 : ℝ) (Z y : Fin 4 → ℂ) (a b : Fin 4 → ℝ) :
    CO (mvF K.swap m0) (fun i => Z (sw23 i)) (fun i => y (sw23 i)) (fun i => a (sw23 i)) (fun i => b (sw23 i)) = CO (mvF K m0) Z y a b := by
  show 2 * m0 * a (sw23 0) * (y (sw23 0) / Z (sw23 0)).im +
      a (sw23 0) * b (sw23 0) * (m0 * K.n * a (sw23 2) * ((y (sw23 2)).re / (Z (sw23 2)).re) + m0 * K.m * a (sw23 3) * ((y (sw23 3)).re / (Z (sw23 3)).re)) =
    2 * m0 * a 0 * (y 0 / Z 0).im + a 0 * b 0 * (m0 * K.m * a 2 * ((y 2).re / (Z 2).re) + m0 * K.n * a 3 * ((y 3).re / (Z 3).re))
  rw [s23_0, s23_2, s23_3]; ring

/-- **input 39 at any kite with `H = 0`** -/
theorem anti_num2 (hA : AllEnds) (t4c : T4Core) (t4s : T4Sw) {K : KT} {m0 cc cc' s ρ : ℝ} {Z W y : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} {a b : Fin 4 → ℝ}
    (h : Frame K.toKD m0 cc cc' s Z W P) (hG : GV (mvF K m0) Z W P) (hr0 : 0 < ρ) (hrc : ρ ^ 2 * cc = 1) (hR : Roots K ρ 1 1 1 y)
    (ha : ∀ i, a i = 1 ∨ a i = -1) (a0 : a 0 = 1) (b0 : b 0 = 1) (h01 : a 0 = -a 1) (hAn : K.Anti (a 2) (a 3)) {dz dw : Fin 4 → ℂ}
    (hS : SolH (mvF K m0) Z W P (b0K (mvF K m0) Z y a b) dz dw) (hT4 : KST.T4S (mvF K m0) Z W P (b0K (mvF K m0) Z y a b)) (E4 : ℝ) :
    G39 (AO (mvF K m0) W y a b) (CO (mvF K m0) Z y a b) (-(k4CoreT3K (mvF K m0) Z W dz dw (b0K (mvF K m0) Z y a b) P).re) (s ^ 3) E4 (crK K) := by
  rcases x_lt_or K.toKD with hx | hx
  · exact anti_num hA t4c hx h hG hr0 hrc hR ha a0 b0 h01 hAn hS hT4 E4
  · have k := anti_num hA t4c (K := K.swap) hx h.sw (hG.perm sw23 (mv_sw m0 (m0 * K.m) (m0 * K.n))) hr0 hrc hR.sw (a := fun i => a (sw23 i)) (b := fun i => b (sw23 i)) (fun i => ha _)
      (by simp only [s23_0]; exact a0) (by simp only [s23_0]; exact b0) (by simp only [s23_0, s23_1]; exact h01) (by simp only [s23_2, s23_3]; exact (K.swap_Anti _ _).mpr hAn)
      (dz := fun i => dz (sw23 i)) (dw := fun i => dw (sw23 i)) (by rw [b0K_sw]; exact hS.sw) (by rw [b0K_sw]; exact t4s h.hsym hT4) E4
    rw [AO_sw, CO_sw, b0K_sw, crK_swap] at k
    have e : k4CoreT3K (mvF K.swap m0) (fun i => Z (sw23 i)) (fun i => W (sw23 i)) (fun i => dz (sw23 i)) (fun i => dw (sw23 i)) (fun i => b0K (mvF K m0) Z y a b (sw23 i))
        (fun i j => P (sw23 i) (sw23 j)) = k4CoreT3K (mvF K m0) Z W dz dw (b0K (mvF K m0) Z y a b) P := t3k_swap h.hsym m0 (m0 * K.m) (m0 * K.n) dz dw _
    rw [e] at k
    exact k

/-- two solutions with `dz_2 = 0` are equal -/
theorem uniq2 {k : KD} {m0 c c' s : ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} (h : Frame k m0 c c' s Z W P) (hD : k.D3 ≠ 0) {dz dw dz' dw' b : Fin 4 → ℂ} (h2 : dz 2 = 0) (h2' : dz' 2 = 0)
    (hZ : ∀ i, K4LinRowZ ![m0, m0, m0 * k.m, m0 * k.n] Z W P dz dw i = 0) (hW : ∀ i, K4LinRowW ![m0, m0, m0 * k.m, m0 * k.n] Z W P dz dw i = b i)
    (hZ' : ∀ i, K4LinRowZ ![m0, m0, m0 * k.m, m0 * k.n] Z W P dz' dw' i = 0) (hW' : ∀ i, K4LinRowW ![m0, m0, m0 * k.m, m0 * k.n] Z W P dz' dw' i = b i) : dz = dz' ∧ dw = dw' := by
  have h1 := inj_frame h hD (dz := fun i => 1 * dz i + (-1) * dz' i) (dw := fun i => 1 * dw i + (-1) * dw' i) (j0 := 2) (by show 1 * dz 2 + (-1) * dz' 2 = 0; rw [h2, h2']; ring)
    (fun i => by rw [rowZ_lin, hZ, hZ']; ring) (fun i => by rw [rowW_lin, hW, hW']; ring)
  constructor <;> funext i
  · have h3 : 1 * dz i + (-1) * dz' i = 0 := (h1 i).1
    linear_combination h3
  · have h3 : 1 * dw i + (-1) * dw' i = 0 := (h1 i).2
    linear_combination h3

/-- **input 39**: the full proof's `PK4A3NPCX` -/
theorem pk4a3npcx_of (hA : AllEnds) (t4c : T4Core) (t4s : T4Sw) : KST.PK4A3NPCX := by
  intro mv Z W P y al be _ _ him y2 hy3p hy0p al0 be0 hK hH hN hk hT hB _ _ hS hT4
  rw [oo50_iff]
  intro dz dw hd2 hZ hW
  obtain ⟨K, c, c', s, -, -, hmv, hF⟩ := link hK hH hN hk him
  have hG : GV (mvF K (mv 0)) Z W P := by rw [← hmv, mv_eq hK.1]; exact gv_of hk.hcore
  obtain ⟨m0, hm0⟩ : ∃ m0, m0 = mv 0 := ⟨_, rfl⟩
  rw [← hm0] at hmv hF hG
  subst hmv
  obtain ⟨hy, hy1, hy2, hy3, hal, hbe, hPs⟩ := hT
  obtain ⟨r, σ0, σ2, σ3, hr0, hrc, hR⟩ := roots hF hy hy1
  obtain ⟨h01, g01, -, -⟩ := hB
  obtain ⟨y0r, -, y2r, y3r⟩ := re_im_y hR
  have pos : ∀ {σ x : ℝ}, (σ = 1 ∨ σ = -1) → 0 < x → 0 < σ * r * x → σ = 1 := by
    intro σ x hσ hx h1
    rcases hσ with h2 | h2
    · exact h2
    · rw [h2] at h1; have := mul_pos hr0 hx; linarith
  have t0 : σ0 = 1 := pos hR.h0s K.hp (by rw [← y0r]; exact hy0p)
  have t2 : σ2 = 1 := pos hR.h2s K.hy2 (by rw [← y2r, y2]; norm_num)
  have t3 : σ3 = 1 := pos hR.h3s K.hy3 (by rw [← y3r]; exact hy3p)
  subst t0 t2 t3
  have hAn := anti_rel hF.hm0 hr0 hR (hbe 0) h01 g01 hPs
  have e2 : be 0 * 1 * (al 2 * 1) = al 2 := by rw [be0]; ring
  have e3 : be 0 * 1 * (al 3 * 1) = al 3 := by rw [be0]; ring
  rw [e2, e3] at hAn
  have hD : K.toKD.D3 ≠ 0 := D3_of (box6_of hA) (Or.inr (Or.inr (Or.inr (Or.inr ⟨al 2, al 3, hal 2, hal 3, hAn⟩))))
  obtain ⟨dz0, dw0, hd0, hZ0, hW0, hs⟩ := hS
  obtain ⟨u1, u2⟩ := uniq2 hF hD hd2 hd0 hZ hW hZ0 hW0
  have hS' : SolH (mvF K m0) Z W P (b0K (mvF K m0) Z y al be) dz dw := by rw [u1, u2]; exact ⟨hZ0, hW0, hs⟩
  have k := anti_num2 hA t4c t4s hF hG hr0 hrc hR hal al0 be0 h01 hAn hS' hT4 (k4CoreEnergy (mvF K m0) P).re
  have hc := cr_val hF
  rw [mv_sum hF, hc]
  exact k

end KSB

#print axioms KSB.alt4_real
#print axioms KSB.cr_val
#print axioms KSB.anti_num
#print axioms KSB.pk4a3npcx_of

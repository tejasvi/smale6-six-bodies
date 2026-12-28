import HD
import KFin

set_option autoImplicit false

/-!
# HD2.lean: the class EE at the kites with `H = 0`

* `spotK_of`: at a kite with `H = 0` the last test `spot` holds.
* `gauge2`: the gauge `dz_2 = 0`; `SolH.sw`, `GV.sw`: exchange of the bodies 2 and 3.
* `ee_num`: with `e = al0 s0` the signs `e K0 > 0`, `e A0 < 0`, `e C0 < 0`. So the last equation of the full proof's `ExtraEq` has no solution (`extraEq_false`).
-/

namespace KSB

open KS KSM KSL

/-! ### from the boxes to one kite -/

theorem r6_of_end {K : KT} {rel : ℕ} (h : End rel K) : EndR6 rel K := by
  rcases h with h | ⟨-, -, h, -⟩
  · exact h.1
  · exact h

/-- the last test at a kite where `EndR` fails (that is `H = 0`) -/
theorem spotK_of {K : KT} {rel : ℕ} (hT : Tyr K.toKD) (h : End rel K) (h0 : ¬ EndR rel K) : SpotK rel K := by
  rcases h with h | ⟨-, hp, -, sc, -, H⟩
  · exact absurd h h0
  · obtain ⟨-, l2⟩ := chart1_link K.toKD hT hp
    obtain ⟨hc, H1⟩ := H _ _ _ rfl rfl rfl
    obtain ⟨hq, hl⟩ := l2 _ _ _ rfl rfl rfl hc
    exact ⟨sc, _, _, hq, hl, H1⟩

/-! ### solutions with `H = 0`, gauge, exchange of bodies -/

/-- a solution of the rows with the forcing `b` in the rows W and `H = sum b dz = 0` -/
structure SolH (m : Fin 4 → ℝ) (Z W : Fin 4 → ℂ) (P : Fin 4 → Fin 4 → ℂ) (b dz dw : Fin 4 → ℂ) : Prop where
  z : ∀ i, K4LinRowZ m Z W P dz dw i = 0
  w : ∀ i, K4LinRowW m Z W P dz dw i = b i
  H : b 0 * dz 0 + b 1 * dz 1 + b 2 * dz 2 + b 3 * dz 3 = 0

/-- the gauge vector `(Z, -W)` solves the rows -/
structure GV (m : Fin 4 → ℝ) (Z W : Fin 4 → ℂ) (P : Fin 4 → Fin 4 → ℂ) : Prop where
  z : ∀ i, K4LinRowZ m Z W P Z (fun k => -W k) i = 0
  w : ∀ i, K4LinRowW m Z W P Z (fun k => -W k) i = 0

theorem gv_of {m : Fin 4 → ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} (h : Complex4BodyCore m Z W P) : GV m Z W P := ⟨(cc_rows h).1, (cc_rows h).2⟩

theorem GV.perm {m m' : Fin 4 → ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} (h : GV m Z W P) (s : Equiv.Perm (Fin 4)) (hm : ∀ i, m (s i) = m' i) :
    GV m' (fun i => Z (s i)) (fun i => W (s i)) (fun i j => P (s i) (s j)) :=
  ⟨fun i => (linZ_sw Z W P Z (fun k => -W k) s hm i).trans (h.z _), fun i => (linW_sw Z W P Z (fun k => -W k) s hm i).trans (h.w _)⟩

theorem SolH.sw {m0 m2 m3 : ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} {b dz dw : Fin 4 → ℂ} (h : SolH ![m0, m0, m2, m3] Z W P b dz dw) :
    SolH ![m0, m0, m3, m2] (fun i => Z (sw23 i)) (fun i => W (sw23 i)) (fun i j => P (sw23 i) (sw23 j)) (fun i => b (sw23 i)) (fun i => dz (sw23 i)) (fun i => dw (sw23 i)) := by
  refine ⟨fun i => (linZ_sw Z W P dz dw sw23 (mv_sw m0 m2 m3) i).trans (h.z _), fun i => (linW_sw Z W P dz dw sw23 (mv_sw m0 m2 m3) i).trans (h.w _), ?_⟩
  simp only [s23_0, s23_1, s23_2, s23_3]
  linear_combination h.H

/-- the exchange of the bodies 0 and 1 -/
theorem SolH.s01 {m0 m2 m3 : ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} {b dz dw : Fin 4 → ℂ} (h : SolH ![m0, m0, m2, m3] Z W P b dz dw) :
    SolH ![m0, m0, m2, m3] (fun i => Z (Equiv.swap 0 1 i)) (fun i => W (Equiv.swap 0 1 i)) (fun i j => P (Equiv.swap 0 1 i) (Equiv.swap 0 1 j)) (fun i => b (Equiv.swap 0 1 i))
      (fun i => dz (Equiv.swap 0 1 i)) (fun i => dw (Equiv.swap 0 1 i)) := by
  refine ⟨fun i => (linZ_sw Z W P dz dw _ (mass_s01 m0 m2 m3) i).trans (h.z _), fun i => (linW_sw Z W P dz dw _ (mass_s01 m0 m2 m3) i).trans (h.w _), ?_⟩
  simp only [s01_0, s01_1, s01_2, s01_3]
  linear_combination h.H

theorem t3k_s01 {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} (hs : ∀ i j, P i j = P j i) (m0 m2 m3 : ℝ) (dz dw b : Fin 4 → ℂ) :
    k4CoreT3K ![m0, m0, m2, m3] (fun i => Z (Equiv.swap 0 1 i)) (fun i => W (Equiv.swap 0 1 i)) (fun i => dz (Equiv.swap 0 1 i)) (fun i => dw (Equiv.swap 0 1 i))
      (fun i => b (Equiv.swap 0 1 i)) (fun i j => P (Equiv.swap 0 1 i) (Equiv.swap 0 1 j)) = k4CoreT3K ![m0, m0, m2, m3] Z W dz dw b P := by
  have h := d3u_neg (Z 0 - Z 1) (W 0 - W 1) (P 0 1) (dz 0 - dz 1) (dw 0 - dw 1)
  rw [neg_sub, neg_sub, neg_sub, neg_sub] at h
  have m0' : (![m0, m0, m2, m3] : Fin 4 → ℝ) 0 = m0 := rfl
  have m1' : (![m0, m0, m2, m3] : Fin 4 → ℝ) 1 = m0 := rfl
  have m2' : (![m0, m0, m2, m3] : Fin 4 → ℝ) 2 = m2 := rfl
  have m3' : (![m0, m0, m2, m3] : Fin 4 → ℝ) 3 = m3 := rfl
  unfold k4CoreT3K
  simp only [s01_0, s01_1, s01_2, s01_3, m0', m1', m2', m3']
  rw [hs 1 0, h]
  push_cast
  ring

/-- **the gauge `dz_2 = 0`**: for a solution with `H = 0` the cubic number does not change -/
theorem gauge2 {m0 m2 m3 : ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} (hs : ∀ i j, P i j = P j i) (hG : GV ![m0, m0, m2, m3] Z W P) (hZ0 : ∀ i, Z i ≠ 0)
    {dz dw b : Fin 4 → ℂ} (h : SolH ![m0, m0, m2, m3] Z W P b dz dw) (tor : b 0 * Z 0 + b 1 * Z 1 + b 2 * Z 2 + b 3 * Z 3 = 0) :
    ∃ dz' dw' : Fin 4 → ℂ, dz' 2 = 0 ∧ (∀ i, K4LinRowZ ![m0, m0, m2, m3] Z W P dz' dw' i = 0) ∧ (∀ i, K4LinRowW ![m0, m0, m2, m3] Z W P dz' dw' i = b i) ∧
      k4CoreT3K ![m0, m0, m2, m3] Z W dz' dw' b P = k4CoreT3K ![m0, m0, m2, m3] Z W dz dw b P := by
  obtain ⟨t, ht⟩ : ∃ t, t = -(dz 2 / Z 2) := ⟨_, rfl⟩
  have e1 : (fun i => dz i + t * Z i) = fun i => (1 : ℂ) * dz i + t * Z i := by funext i; ring
  have e2 : (fun i => dw i - t * W i) = fun i => (1 : ℂ) * dw i + t * -W i := by funext i; ring
  refine ⟨fun i => dz i + t * Z i, fun i => dw i - t * W i, ?_, fun i => ?_, fun i => ?_, t3k_gauge hs hZ0 h.z h.w hG.z hG.w tor h.H t⟩
  · show dz 2 + t * Z 2 = 0
    rw [ht, neg_mul, div_mul_cancel₀ _ (hZ0 2)]; ring
  · rw [e1, e2]
    refine (rowZ_lin ![m0, m0, m2, m3] Z W P 1 t dz dw Z (fun k => -W k) i).trans ?_
    rw [h.z, hG.z]; ring
  · rw [e1, e2]
    refine (rowW_lin ![m0, m0, m2, m3] Z W P 1 t dz dw Z (fun k => -W k) i).trans ?_
    rw [h.w, hG.w]; ring

/-! ### the class EE -/

/-- the signs of the full proof's numbers `K0`, `A0`, `C0` of the class EE at `H = 0`, up to one common sign -/
def EESgn (mv : Fin 4 → ℝ) (Z W : Fin 4 → ℂ) (P : Fin 4 → Fin 4 → ℂ) (y : Fin 4 → ℂ) (al : Fin 4 → ℝ) (dz dw : Fin 4 → ℂ) : Prop :=
  ∃ e : ℝ, 0 < e * (k4CoreT3K ![mv 0, mv 0, mv 2, mv 3] Z W dz dw (b0E mv Z y al) P).re ∧
    e * (2 * mv 0 * al 0 * (W 0 * y 0).re + mv 2 * al 2 * (W 2).re * (y 2).re + mv 3 * al 3 * (W 3).re * (y 3).re) < 0 ∧
    e * (2 * mv 0 * al 0 * (y 0 / Z 0).re + mv 2 * al 2 * ((y 2).re / (Z 2).re) + mv 3 * al 3 * ((y 3).re / (Z 3).re)) < 0

theorem pm_sq2 {x y : ℝ} (hx : x * x = 1) (hy : y * y = 1) (u : ℝ) : x * y * (x * y * u) = u := by linear_combination (u * (y * y)) * hx + u * hy

/-- **the class EE at a kite `x3 < x2` with `H = 0`** -/
theorem ee_num (hA : AllEnds) {K : KT} (hx : K.x3 < K.x2) {m0 cc cc' s ρ σ0 σ2 σ3 : ℝ} {Z W y : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} {a : Fin 4 → ℝ}
    (h : Frame K.toKD m0 cc cc' s Z W P) (hG : GV (mvF K m0) Z W P) (hr0 : 0 < ρ) (hrc : ρ ^ 2 * cc = 1) (hR : Roots K ρ σ0 σ2 σ3 y)
    (ha : ∀ i, a i = 1 ∨ a i = -1) (h01 : a 0 = a 1) (hE : K.EE (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3))) {dz dw : Fin 4 → ℂ}
    (hS : SolH (mvF K m0) Z W P (b0E (mvF K m0) Z y a) dz dw) : EESgn (mvF K m0) Z W P y a dz dw := by
  have s0 := sgn_sq hR.h0s
  have A0 := sgn_sq (ha 0)
  have hA0 := A0_val h hR (ha 0) (a := a)
  have hC0 := C0_val h hrc hR (ha 0) (a := a)
  have h2 : a 0 * σ0 * (a 2 * σ2) = 1 ∨ a 0 * σ0 * (a 2 * σ2) = -1 := sgn_mul' (sgn_mul' (ha 0) hR.h0s) (sgn_mul' (ha 2) hR.h2s)
  have h3 : a 0 * σ0 * (a 3 * σ3) = 1 ∨ a 0 * σ0 * (a 3 * σ3) = -1 := sgn_mul' (sgn_mul' (ha 0) hR.h0s) (sgn_mul' (ha 3) hR.h3s)
  have hb := sv_of_sgn h hrc hR (sgn_E (K := K) (m0 := m0) (Z := Z) (y := y) h01)
  have tor := tor_of_sgn h hR (sgn_E (K := K) (m0 := m0) (Z := Z) (y := y) h01) (by
    unfold KT.EE at hE
    linear_combination (a 0 * σ0) * hE - (a 2 * σ2 * (K.m * K.y2) + a 3 * σ3 * (K.n * K.y3)) * (σ0 * σ0 * A0 + s0))
  have h0 := fun hD => ee_frame h hD hr0 hrc hR (ha 0) h01 hE hS.z hS.w hS.H
  have f2 : a 2 * σ2 * ρ ^ 3 * K.y2 ^ 3 = a 0 * σ0 * ρ ^ 3 * (a 0 * σ0 * (a 2 * σ2) * K.y2 ^ 3) := by
    linear_combination -(a 2 * σ2 * ρ ^ 3 * K.y2 ^ 3) * (σ0 * σ0 * A0 + s0)
  have f3 : a 3 * σ3 * ρ ^ 3 * K.y3 ^ 3 = a 0 * σ0 * ρ ^ 3 * (a 0 * σ0 * (a 3 * σ3) * K.y3 ^ 3) := by
    linear_combination -(a 3 * σ3 * ρ ^ 3 * K.y3 ^ 3) * (σ0 * σ0 * A0 + s0)
  have e0 : σ0 * ρ ^ 3 * (a 0 * K.cr - 0 * K.ci) = a 0 * σ0 * ρ ^ 3 * K.cr := by ring
  have e0' : σ0 * ρ ^ 3 * (a 0 * K.ci + 0 * K.cr) = a 0 * σ0 * ρ ^ 3 * K.ci := by ring
  rw [e0, e0', f2, f3] at hb
  obtain ⟨s2, e2⟩ : ∃ s2, s2 = a 0 * σ0 * (a 2 * σ2) := ⟨_, rfl⟩
  obtain ⟨s3, e3⟩ : ∃ s3, s3 = a 0 * σ0 * (a 3 * σ3) := ⟨_, rfl⟩
  rw [← e2, ← e3] at hE hA0 hC0 h0 hb
  rw [← e2] at h2
  rw [← e3] at h3
  obtain ⟨hp, hAb⟩ := ee_pat (box6_of hA) hx h2 h3 hE
  obtain ⟨t3, rel, hrel, hr⟩ : s3 = -1 ∧ ∃ rel, ((rel = 1 ∧ s2 = 1) ∨ (rel = 2 ∧ s2 = -1)) ∧ RelP rel K := by
    rcases hp with ⟨u, v, w⟩ | ⟨u, v, w⟩
    · exact ⟨v, 1, Or.inl ⟨rfl, u⟩, w⟩
    · exact ⟨v, 2, Or.inr ⟨rfl, u⟩, w⟩
  obtain ⟨hpi, hT, hEnd⟩ := end_of hA hx hr
  have hD := (r6_of_end hEnd).1
  have h1 := h0 hD
  have hSp : SpotK rel K := by
    apply spotK_of hT hEnd
    intro hR'
    rw [t3] at h1
    rcases hrel with ⟨u, v⟩ | ⟨u, v⟩
    · rw [v] at h1; exact hR'.2.1 u h1
    · rw [v] at h1; exact hR'.2.2.1 u h1
  have hκ : a 0 * σ0 * ρ ^ 3 ≠ 0 := mul_ne_zero (mul_ne_zero (pm_ne (ha 0)) (pm_ne hR.h0s)) (pow_ne_zero 3 hr0.ne')
  have hF : Fk rel K K.cr K.ci (s2 * K.y2 ^ 3) (s3 * K.y3 ^ 3) := by
    constructor
    rw [t3] at hE ⊢
    rcases hrel with ⟨u, v⟩ | ⟨u, v⟩
    · rw [v] at hE ⊢; exact Or.inl ⟨u, hE, rfl, rfl, by ring, by ring⟩
    · rw [v] at hE ⊢; exact Or.inr (Or.inl ⟨u, hE, rfl, rfl, by ring, by ring⟩)
  have hPat : Pat K s2 s3 := by
    rcases hrel with ⟨-, v⟩ | ⟨-, v⟩
    · exact Or.inr (Or.inl ⟨v, t3, z_le_of_x hx⟩)
    · exact Or.inl ⟨v, t3⟩
  obtain ⟨dz', dw', g2, gZ, gW, gK⟩ := gauge2 h.hsym hG (Z_ne h) hS tor
  have hK := spot_12 hF (hrel.imp And.left And.left) hT hpi hD hSp h hκ hb g2 gZ gW
  rw [gK] at hK
  refine ⟨a 0 * σ0, ?_, ?_, ?_⟩
  · have h5 : ∀ R : ℝ, a 0 * σ0 * ρ ^ 3 * R = ρ ^ 3 * (a 0 * σ0 * R) := fun R => by ring
    rw [h5] at hK
    exact (mul_pos_iff_of_pos_left (pow_pos hr0 3)).mp hK
  · show a 0 * σ0 * (2 * m0 * a 0 * (W 0 * y 0).re + m0 * K.m * a 2 * (W 2).re * (y 2).re + m0 * K.n * a 3 * (W 3).re * (y 3).re) < 0
    rw [hA0, pm_sq2 A0 s0]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h.hm0 h.hc') hr0) hAb
  · show a 0 * σ0 * (2 * m0 * a 0 * (y 0 / Z 0).re + m0 * K.m * a 2 * ((y 2).re / (Z 2).re) + m0 * K.n * a 3 * ((y 3).re / (Z 3).re)) < 0
    rw [hC0, pm_sq2 A0 s0]
    exact mul_neg_of_pos_of_neg (mul_pos h.hm0 (pow_pos hr0 3)) (Cbr_neg K hE hPat)

theorem b0E_sw (K : KT) (m0 : ℝ) (Z y : Fin 4 → ℂ) (a : Fin 4 → ℝ) :
    b0E (mvF K.swap m0) (fun i => Z (sw23 i)) (fun i => y (sw23 i)) (fun i => a (sw23 i)) = fun i => b0E (mvF K m0) Z y a (sw23 i) := by
  funext i
  show (((![m0, m0, m0 * K.n, m0 * K.m] : Fin 4 → ℝ) i * a (sw23 i) : ℝ) : ℂ) * (y (sw23 i) / Z (sw23 i)) =
    (((![m0, m0, m0 * K.m, m0 * K.n] : Fin 4 → ℝ) (sw23 i) * a (sw23 i) : ℝ) : ℂ) * (y (sw23 i) / Z (sw23 i))
  rw [mv_sw]

/-- the exchange of the bodies 2 and 3 in `EESgn` -/
theorem EESgn.of_sw {K : KT} {m0 : ℝ} {Z W y : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} {a : Fin 4 → ℝ} {dz dw : Fin 4 → ℂ} (hs : ∀ i j, P i j = P j i)
    (h : EESgn (mvF K.swap m0) (fun i => Z (sw23 i)) (fun i => W (sw23 i)) (fun i j => P (sw23 i) (sw23 j)) (fun i => y (sw23 i)) (fun i => a (sw23 i)) (fun i => dz (sw23 i))
      (fun i => dw (sw23 i))) : EESgn (mvF K m0) Z W P y a dz dw := by
  obtain ⟨e, h1, h2, h3⟩ := h
  rw [b0E_sw] at h1
  have h1' : 0 < e * (k4CoreT3K ![m0, m0, m0 * K.n, m0 * K.m] (fun i => Z (sw23 i)) (fun i => W (sw23 i)) (fun i => dz (sw23 i)) (fun i => dw (sw23 i))
      (fun i => b0E (mvF K m0) Z y a (sw23 i)) (fun i j => P (sw23 i) (sw23 j))).re := h1
  rw [t3k_swap hs] at h1'
  simp only [s23_0, s23_2, s23_3] at h2 h3
  refine ⟨e, h1', lt_of_eq_of_lt ?_ h2, lt_of_eq_of_lt ?_ h3⟩
  · show e * (2 * m0 * a 0 * (W 0 * y 0).re + m0 * K.m * a 2 * (W 2).re * (y 2).re + m0 * K.n * a 3 * (W 3).re * (y 3).re) =
      e * (2 * m0 * a 0 * (W 0 * y 0).re + m0 * K.n * a 3 * (W 3).re * (y 3).re + m0 * K.m * a 2 * (W 2).re * (y 2).re)
    ring
  · show e * (2 * m0 * a 0 * (y 0 / Z 0).re + m0 * K.m * a 2 * ((y 2).re / (Z 2).re) + m0 * K.n * a 3 * ((y 3).re / (Z 3).re)) =
      e * (2 * m0 * a 0 * (y 0 / Z 0).re + m0 * K.n * a 3 * ((y 3).re / (Z 3).re) + m0 * K.m * a 2 * ((y 2).re / (Z 2).re))
    ring

/-- the class EE at any kite with `H = 0` -/
theorem ee_num2 (hA : AllEnds) {K : KT} {m0 cc cc' s ρ σ0 σ2 σ3 : ℝ} {Z W y : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} {a : Fin 4 → ℝ}
    (h : Frame K.toKD m0 cc cc' s Z W P) (hG : GV (mvF K m0) Z W P) (hr0 : 0 < ρ) (hrc : ρ ^ 2 * cc = 1) (hR : Roots K ρ σ0 σ2 σ3 y)
    (ha : ∀ i, a i = 1 ∨ a i = -1) (h01 : a 0 = a 1) (hE : K.EE (a 0 * σ0 * (a 2 * σ2)) (a 0 * σ0 * (a 3 * σ3))) {dz dw : Fin 4 → ℂ}
    (hS : SolH (mvF K m0) Z W P (b0E (mvF K m0) Z y a) dz dw) : EESgn (mvF K m0) Z W P y a dz dw := by
  rcases x_lt_or K.toKD with hx | hx
  · exact ee_num hA hx h hG hr0 hrc hR ha h01 hE hS
  · apply EESgn.of_sw h.hsym
    refine ee_num hA (K := K.swap) hx h.sw (hG.perm sw23 (mv_sw m0 (m0 * K.m) (m0 * K.n))) hr0 hrc hR.sw (fun i => ha _) ?_ ?_ ?_
    · simp only [s23_0, s23_1]; exact h01
    · simp only [s23_0, s23_2, s23_3]; exact (K.swap_EE _ _).mpr hE
    · rw [b0E_sw]; exact hS.sw

/-- **the class EE at the full proof's core**: the signs of `K0`, `A0`, `C0` for a solution with `H = 0` -/
theorem ee_sgn (hA : AllEnds) {mv : Fin 4 → ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} {y : Fin 4 → ℂ} {al be : Fin 4 → ℝ} {mu : ℝ}
    (hK : KiteCore mv Z) (hH : HoldC mv P) (hN : NonRealKite Z W P) (hk : ComplexKiteSym (mv 0) (mv 2) (mv 3) Z W P)
    (hT : KiteT1Core mv Z y al be mu) (hB : ResEE mv Z y al be) {dz dw : Fin 4 → ℂ} (hS : SolH ![mv 0, mv 0, mv 2, mv 3] Z W P (b0E mv Z y al) dz dw) :
    EESgn mv Z W P y al dz dw := by
  have hmv := mv_eq hK.1
  have hH' := hH
  rw [hmv] at hH'
  obtain ⟨σ, k, c, c', q, hs, km, kn, hF⟩ := kd_of_core' hk hH' hN hK.2.2.2.1 hK.2.2.2.2.2.1
  obtain ⟨K, rfl⟩ := kt_of_kd k
  have hme : mv = mvF K (mv 0) := hmv.trans (mass_eq hk.hm0.ne' km kn)
  have hG : GV (mvF K (mv 0)) Z W P := by rw [← hme, hmv]; exact gv_of hk.hcore
  obtain ⟨m0, hm0⟩ : ∃ m0, m0 = mv 0 := ⟨_, rfl⟩
  rw [← hm0] at hme hF hG
  subst hme
  obtain ⟨hy, hy1, hy2, hy3, hal, hbe, -⟩ := hT
  obtain ⟨h01, -, hP, -, -, -⟩ := hB
  have hS' : SolH (mvF K m0) Z W P (b0E (mvF K m0) Z y al) dz dw := hS
  rcases hs with ⟨-, h1⟩ | ⟨-, h1⟩
  · rw [h1] at hF
    obtain ⟨r, σ0, σ2, σ3, hr0, hrc, hR⟩ := roots hF (fun i => hy i) hy1
    exact ee_num2 hA hF hG hr0 hrc hR hal h01 (ee_rel hF.hm0 hr0 hR (hal 0) h01 hP) hS'
  · rw [h1] at hF
    have hy1' : y (Equiv.swap 0 1 1) = starRingEnd ℂ (y (Equiv.swap 0 1 0)) := by rw [s01_0, s01_1, hy1, Complex.conj_conj]
    obtain ⟨r, σ0, σ2, σ3, hr0, hrc, hR⟩ := roots hF (y := fun i => y (Equiv.swap 0 1 i)) (fun i => hy (Equiv.swap 0 1 i)) hy1'
    have hP' : PsumK (mvF K m0) (fun i => al (Equiv.swap 0 1 i)) (fun i => y (Equiv.swap 0 1 i)) = 0 := by
      have h2 : ((m0 * al 0 : ℝ) : ℂ) * y 0 + ((m0 * al 1 : ℝ) : ℂ) * y 1 + ((m0 * K.m * al 2 : ℝ) : ℂ) * y 2 + ((m0 * K.n * al 3 : ℝ) : ℂ) * y 3 = 0 := hP
      show ((m0 * al (Equiv.swap 0 1 0) : ℝ) : ℂ) * y (Equiv.swap 0 1 0) + ((m0 * al (Equiv.swap 0 1 1) : ℝ) : ℂ) * y (Equiv.swap 0 1 1) +
        ((m0 * K.m * al (Equiv.swap 0 1 2) : ℝ) : ℂ) * y (Equiv.swap 0 1 2) + ((m0 * K.n * al (Equiv.swap 0 1 3) : ℝ) : ℂ) * y (Equiv.swap 0 1 3) = 0
      rw [s01_0, s01_1, s01_2, s01_3]; linear_combination h2
    have h01' : al (Equiv.swap 0 1 0) = al (Equiv.swap 0 1 1) := by rw [s01_0, s01_1]; exact h01.symm
    have eb : b0E (mvF K m0) (fun i => Z (Equiv.swap 0 1 i)) (fun i => y (Equiv.swap 0 1 i)) (fun i => al (Equiv.swap 0 1 i)) = fun i => b0E (mvF K m0) Z y al (Equiv.swap 0 1 i) := by
      funext i
      show (((![m0, m0, m0 * K.m, m0 * K.n] : Fin 4 → ℝ) i * al (Equiv.swap 0 1 i) : ℝ) : ℂ) * (y (Equiv.swap 0 1 i) / Z (Equiv.swap 0 1 i)) =
        (((![m0, m0, m0 * K.m, m0 * K.n] : Fin 4 → ℝ) (Equiv.swap 0 1 i) * al (Equiv.swap 0 1 i) : ℝ) : ℂ) * (y (Equiv.swap 0 1 i) / Z (Equiv.swap 0 1 i))
      rw [mass_s01]
    have key := ee_num2 hA (a := fun i => al (Equiv.swap 0 1 i)) (dz := fun i => dz (Equiv.swap 0 1 i)) (dw := fun i => dw (Equiv.swap 0 1 i)) hF
      (hG.perm _ (mass_s01 m0 (m0 * K.m) (m0 * K.n))) hr0 hrc hR (fun i => hal _) h01' (ee_rel hF.hm0 hr0 hR (a := fun i => al (Equiv.swap 0 1 i)) (hal _) h01' hP') (by rw [eb]; exact hS'.s01)
    obtain ⟨e, g1, g2, g3⟩ := key
    rw [eb] at g1
    have g1' : 0 < e * (k4CoreT3K ![m0, m0, m0 * K.m, m0 * K.n] (fun i => Z (Equiv.swap 0 1 i)) (fun i => W (Equiv.swap 0 1 i)) (fun i => dz (Equiv.swap 0 1 i))
        (fun i => dw (Equiv.swap 0 1 i)) (fun i => b0E (mvF K m0) Z y al (Equiv.swap 0 1 i)) (fun i j => P (Equiv.swap 0 1 i) (Equiv.swap 0 1 j))).re := g1
    rw [t3k_s01 hk.hcore.hp_sym] at g1'
    simp only [s01_0, s01_2, s01_3] at g2 g3
    have e1 : (W 1 * y 1).re = (W 0 * y 0).re := by rw [hk.hW1, hy1, ← map_mul, Complex.conj_re]
    have e2 : (y 1 / Z 1).re = (y 0 / Z 0).re := by rw [hk.hZ1, hy1, ← map_div₀, Complex.conj_re]
    rw [e1, ← h01] at g2
    rw [e2, ← h01] at g3
    exact ⟨e, g1', g2, g3⟩

/-- **input 36, `m0 = m5`**: the full proof's `ExtraEq` has no solution -/
theorem extraEq_false (hA : AllEnds) {mv : Fin 4 → ℝ} {Z W : Fin 4 → ℂ} {P : Fin 4 → Fin 4 → ℂ} {y : Fin 4 → ℂ} {al be : Fin 4 → ℝ} {mu M4 E4 : ℝ}
    (hK : KiteCore mv Z) (hH : HoldC mv P) (hN : NonRealKite Z W P) (hk : ComplexKiteSym (mv 0) (mv 2) (mv 3) Z W P)
    (hT : KiteT1Core mv Z y al be mu) (hB : ResEE mv Z y al be) (hX : ExtraEq mv M4 E4 Z W P y al) : False := by
  obtain ⟨u, hu, -, dz, dw, -, -, hZ, hW, hH0, -, hE⟩ := hX
  obtain ⟨e, h1, h2, h3⟩ := ee_sgn hA hK hH hN hk hT hB (dz := dz) (dw := dw) ⟨hZ, hW, hH0⟩
  obtain ⟨K0, eK⟩ : ∃ K0, K0 = (k4CoreT3K ![mv 0, mv 0, mv 2, mv 3] Z W dz dw (b0E mv Z y al) P).re := ⟨_, rfl⟩
  obtain ⟨A0, eA⟩ : ∃ A0, A0 = 2 * mv 0 * al 0 * (W 0 * y 0).re + mv 2 * al 2 * (W 2).re * (y 2).re + mv 3 * al 3 * (W 3).re * (y 3).re := ⟨_, rfl⟩
  obtain ⟨C0, eC⟩ : ∃ C0, C0 = 2 * mv 0 * al 0 * (y 0 / Z 0).re + mv 2 * al 2 * ((y 2).re / (Z 2).re) + mv 3 * al 3 * ((y 3).re / (Z 3).re) := ⟨_, rfl⟩
  rw [← eK] at h1
  rw [← eA] at h2
  rw [← eC] at h3
  have hE' : (3 * A0) * u ^ 6 + ((3 / 4 : ℝ) * C0) * u ^ 4 - K0 = 0 := by rw [eA, eC, eK]; exact hE
  have a1 := mul_neg_of_pos_of_neg (pow_pos hu 6) h2
  have a2 := mul_neg_of_pos_of_neg (pow_pos hu 4) h3
  have h4 : 3 * (u ^ 6 * (e * A0)) + 3 / 4 * (u ^ 4 * (e * C0)) - e * K0 = 0 := by linear_combination e * hE'
  linarith

end KSB

#print axioms KSB.spotK_of
#print axioms KSB.ee_num2
#print axioms KSB.extraEq_false

import GSound
import TAux
import TileDefs
noncomputable section

set_option autoImplicit false

/-!
# TileSound: pins with balls and the small tests around a tile, with their soundness (two parameters)

* `pinsB bl`: the pins are the two parameters and numbers that lie in the balls `bl` (centre, radius in units `2^-40`).
* `realOk`: the conjugate of a zero within the inner radii lies in the tube.   * `compOk`: some components lie in given balls.
* `nearOk k A B`: the first `k` components of a zero of tile `A` lie in the tube of `B`.
* `outOk`: the outputs of a program over the tube lie in balls.   * `exOk`: one output has no zero, and one or two others keep a direction.
-/

namespace P32T
open GK F7W PTM PT PTM.Kill Complex WT

/-- the values of the pins -/
def pvB (wv : List ℂ) (p : Fin 2 → ℝ) : List ℂ := ((p 0 : ℝ) : ℂ) :: ((p 1 : ℝ) : ℂ) :: wv

/-- the numbers `wv` lie in the balls `bl` -/
def InB (bl : Bl) (wv : List ℂ) : Prop :=
  wv.length = bl.length ∧ ∀ k < bl.length, ‖wv.getD k 0 - ((bl.getD k (0, 0)).1 : ℂ) / 2 ^ 40‖ ≤ ((bl.getD k (0, 0)).2 : ℝ) / 2 ^ 40

theorem pinsB_ok {bl : Bl} {wv : List ℂ} (h : InB bl wv) : Pins 2 (pinsB bl) (pvB wv) := by
  obtain ⟨hl, hb⟩ := h
  refine ⟨fun k => ?_, ?_⟩
  · rcases k with _ | _ | k
    · show Continuous fun p : Fin 2 → ℝ => ((p 0 : ℝ) : ℂ)
      exact Complex.continuous_ofReal.comp (continuous_apply 0)
    · show Continuous fun p : Fin 2 → ℝ => ((p 1 : ℝ) : ℂ)
      exact Complex.continuous_ofReal.comp (continuous_apply 1)
    · show Continuous fun _ : Fin 2 → ℝ => wv.getD k 0
      exact continuous_const
  · intro ly R D xc hw hg k
    simp only [pinsB, Bool.and_eq_true, Nat.beq_eq] at hg ⊢
    obtain ⟨h40, h2⟩ := hg
    have hpl : (parM ly xc hw).length = 2 := by
      unfold parM
      rw [List.length_map, List.length_range, h2]
    have hS : (layLn ly 2).SC = 40 := h40
    by_cases hk : k < 2
    · rw [List.getD_append _ _ _ _ (by omega)]
      refine holds_congr (parM_hold D h2 k) (fun b _ => ?_)
      rw [getD_ofFn_lt _ hk]
      interval_cases k <;> rfl
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      rw [List.getD_append_right _ _ _ _ (by omega), hpl, Nat.add_sub_cancel]
      show Holds _ _ _ (fun _ => wv.getD j 0)
      by_cases hj : j < bl.length
      · have e : (bl.map (fun x => adde (cst x.1 0) x.2)).getD j zero =
            adde (cst (bl.getD j (0, 0)).1 0) (bl.getD j (0, 0)).2 := by
          rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map, List.getD_eq_getElem _ _ hj]
        rw [e]
        refine holds_congr (holds_adde (holds_cst D (PRn 2) (bl.getD j (0, 0)).1 0) _
          (wv.getD j 0 - ((bl.getD j (0, 0)).1 : ℂ) / 2 ^ 40) ?_) (fun b _ => ?_)
        · rw [hS]
          exact hb j hj
        · rw [hS]
          push_cast
          ring
      · rw [List.getD_eq_default _ _ (by rw [List.length_map]; omega), List.getD_eq_default _ _ (by omega)]
        exact holds_zero _ _

/-! ## Soundness -/

section sound

variable {ly : Lay} {R : Finset (Fin 2 → ℕ)}

theorem ball_test (D : DigitFacts ly (layLn ly 2) R) {c : CM} {f : (ℕ → ℂ) → ℂ} (hc : Holds (layLn ly 2) (PRn 2) c f) (a : ℤ)
    (h : (norm ly (sub c (cst a 0))).2 = true) {b : ℕ → ℂ} (hb : b ∈ PRn 2) :
    ‖f b - (a : ℂ) / 2 ^ ly.SC‖ ≤ (hi (norm ly (sub c (cst a 0))).1 : ℝ) / 2 ^ ly.SC := by
  have h1 := holds_norm D (holds_sub hc (holds_cst D (PRn 2) a 0)) h
  have h2 := hi_spec h1 PRn_sub b hb
  have e : ((a : ℂ) + ((0 : ℤ) : ℂ) * I) / 2 ^ (layLn ly 2).SC = (a : ℂ) / 2 ^ ly.SC := by
    rw [Int.cast_zero, zero_mul, add_zero]
    rfl
  rw [e] at h2
  exact h2

theorem compOk_sound (D : DigitFacts ly (layLn ly 2) R) {T : GTile} (hcen : (mkAll ly T.cen).2 = true) {cs : List (ℕ × ℤ × ℕ)}
    (h : compOk ly T cs = true) {b : ℕ → ℂ} (hb : b ∈ PRn 2) {x : ℕ × ℤ × ℕ} (hx : x ∈ cs) {z : ℂ}
    (hz : ‖z - cenL ly (layLn ly 2) T.cen x.1 b‖ ≤ (T.inr.getD x.1 0 : ℝ) / 2 ^ ly.SC) :
    ‖z - (x.2.1 : ℂ) / 2 ^ ly.SC‖ ≤ (x.2.2 : ℝ) / 2 ^ ly.SC := by
  have h1 := List.all_eq_true.mp h x hx
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h1
  have h2 := ball_test D (cenL_holds D (PRn 2) T.cen hcen x.1) x.2.1 h1.1 hb
  have h3 : ((hi (norm ly (sub ((mkAll ly T.cen).1.getD x.1 zero) (cst x.2.1 0))).1 + T.inr.getD x.1 0 : ℕ) : ℝ) ≤ (x.2.2 : ℝ) := by
    exact_mod_cast h1.2
  push_cast at h3
  calc ‖z - (x.2.1 : ℂ) / 2 ^ ly.SC‖
      ≤ ‖z - cenL ly (layLn ly 2) T.cen x.1 b‖ + ‖cenL ly (layLn ly 2) T.cen x.1 b - (x.2.1 : ℂ) / 2 ^ ly.SC‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (T.inr.getD x.1 0 : ℝ) / 2 ^ ly.SC + _ := add_le_add hz h2
    _ = ((hi (norm ly (sub ((mkAll ly T.cen).1.getD x.1 zero) (cst x.2.1 0))).1 : ℝ) + (T.inr.getD x.1 0 : ℝ)) / 2 ^ ly.SC := by ring
    _ ≤ (x.2.2 : ℝ) / 2 ^ ly.SC := div_le_div_of_nonneg_right h3 (by positivity)

theorem realOk_sound (D : DigitFacts ly (layLn ly 2) R) {T : GTile} (hcen : (mkAll ly T.cen).2 = true) (h : realOk ly T = true)
    {b : ℕ → ℂ} (hb : b ∈ PRn 2) {j : ℕ} (hj : j < T.cen.length) {z : ℂ}
    (hz : ‖z - cenL ly (layLn ly 2) T.cen j b‖ ≤ (T.inr.getD j 0 : ℝ) / 2 ^ ly.SC) :
    ‖(starRingEnd ℂ) z - cenL ly (layLn ly 2) T.cen j b‖ ≤ (T.rad.getD j 0 : ℝ) / 2 ^ ly.SC := by
  have h1 := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h1
  have hc := cenL_holds D (PRn 2) T.cen hcen j
  have h2 := hi_spec (holds_norm D (holds_sub (holds_conjR PRn_real hc) hc) h1.1) PRn_sub b hb
  have h3 : ((hi (norm ly (sub (conjR ((mkAll ly T.cen).1.getD j zero)) ((mkAll ly T.cen).1.getD j zero))).1 + T.inr.getD j 0 : ℕ) : ℝ) ≤
      (T.rad.getD j 0 : ℝ) := by exact_mod_cast h1.2
  push_cast at h3
  have h5 : ‖(starRingEnd ℂ) z - (starRingEnd ℂ) (cenL ly (layLn ly 2) T.cen j b)‖ ≤ (T.inr.getD j 0 : ℝ) / 2 ^ ly.SC := by
    rw [← map_sub, Complex.norm_conj]
    exact hz
  calc ‖(starRingEnd ℂ) z - cenL ly (layLn ly 2) T.cen j b‖
      ≤ ‖(starRingEnd ℂ) z - (starRingEnd ℂ) (cenL ly (layLn ly 2) T.cen j b)‖ +
        ‖(starRingEnd ℂ) (cenL ly (layLn ly 2) T.cen j b) - cenL ly (layLn ly 2) T.cen j b‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (T.inr.getD j 0 : ℝ) / 2 ^ ly.SC + _ := add_le_add h5 h2
    _ = ((hi (norm ly (sub (conjR ((mkAll ly T.cen).1.getD j zero)) ((mkAll ly T.cen).1.getD j zero))).1 : ℝ) +
          (T.inr.getD j 0 : ℝ)) / 2 ^ ly.SC := by
        rw [show (layLn ly 2).SC = ly.SC from rfl]
        ring
    _ ≤ (T.rad.getD j 0 : ℝ) / 2 ^ ly.SC := div_le_div_of_nonneg_right h3 (by positivity)

theorem nearOk_sound (D : DigitFacts ly (layLn ly 2) R) {A B : GTile} (hA : (mkAll ly A.cen).2 = true) (hB : (mkAll ly B.cen).2 = true)
    {k : ℕ} (h : nearOk ly k A B = true) {b : ℕ → ℂ} (hb : b ∈ PRn 2) {j : ℕ} (hj : j < k) {z : ℂ}
    (hz : ‖z - cenL ly (layLn ly 2) A.cen j b‖ ≤ (A.inr.getD j 0 : ℝ) / 2 ^ ly.SC) :
    ‖z - cenL ly (layLn ly 2) B.cen j b‖ ≤ (B.rad.getD j 0 : ℝ) / 2 ^ ly.SC := by
  have h1 := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h1
  have h2 := hi_spec (holds_norm D (holds_sub (cenL_holds D (PRn 2) A.cen hA j) (cenL_holds D (PRn 2) B.cen hB j)) h1.1) PRn_sub b hb
  have h3 : ((hi (norm ly (sub ((mkAll ly A.cen).1.getD j zero) ((mkAll ly B.cen).1.getD j zero))).1 + A.inr.getD j 0 : ℕ) : ℝ) ≤
      (B.rad.getD j 0 : ℝ) := by exact_mod_cast h1.2
  push_cast at h3
  calc ‖z - cenL ly (layLn ly 2) B.cen j b‖
      ≤ ‖z - cenL ly (layLn ly 2) A.cen j b‖ + ‖cenL ly (layLn ly 2) A.cen j b - cenL ly (layLn ly 2) B.cen j b‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (A.inr.getD j 0 : ℝ) / 2 ^ ly.SC + _ := add_le_add hz h2
    _ = ((hi (norm ly (sub ((mkAll ly A.cen).1.getD j zero) ((mkAll ly B.cen).1.getD j zero))).1 : ℝ) + (A.inr.getD j 0 : ℝ)) / 2 ^ ly.SC := by
        rw [show (layLn ly 2).SC = ly.SC from rfl]
        ring
    _ ≤ (B.rad.getD j 0 : ℝ) / 2 ^ ly.SC := div_le_div_of_nonneg_right h3 (by positivity)

variable {m : ℕ} {pins : Lay → List ℤ → List ℤ → List CM × Bool} {pv : (Fin 2 → ℝ) → List ℂ}

theorem outOk_sound (D : DigitFacts ly (layLn ly 2) R) (hpv : Pins 2 pins pv) {T : GT} (hbox : boxOk 2 T = true)
    (hg : (pins ly T.xc T.hw).2 = true) (hcen : (mkAll ly T.g.cen).2 = true) (hlen : T.g.cen.length = m)
    (hrad : T.g.rad.length = m) {K : List Node} (hK : ProgWF 2 K) {KO : List ℕ} {bl : Bl}
    (h : outOk ly K KO T.g (pins ly T.xc T.hw).1 bl = true) {x : Fin 2 → ℝ} (hx : x ∈ (tG ly 2 m T).box) {z : Fin m → ℂ}
    (hz : (tG ly 2 m T).InTube x z) : ∀ j < KO.length,
      ‖semAt ly.SC (toBn ly T.xc T.hw x) (List.ofFn z) (pv x) K (KO.getD j 0) - ((bl.getD j (0, 0)).1 : ℂ) / 2 ^ ly.SC‖ ≤
        ((bl.getD j (0, 0)).2 : ℝ) / 2 ^ ly.SC := by
  simp only [outOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨h1, h2⟩ := h
  have hb := toBn_mem hbox hx
  obtain ⟨g, hg1, hgv⟩ := prog_tubeG D PRn_sub hcen hlen hrad (hpv.hold D T.xc T.hw hg) hK h1 hb hz
  intro j hj
  obtain ⟨h3, h4⟩ := h2 j hj
  have h5 := ball_test D (hg1 (KO.getD j 0)) (bl.getD j (0, 0)).1 h3 hb
  rw [hgv, parOf_toBn hbox] at h5
  refine h5.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  exact_mod_cast Nat.le_of_ble_eq_true h4

theorem exOk_sound (D : DigitFacts ly (layLn ly 2) R) (hpv : Pins 2 pins pv) {T : GT} (hbox : boxOk 2 T = true)
    (hg : (pins ly T.xc T.hw).2 = true) (hcen : (mkAll ly T.g.cen).2 = true) (hlen : T.g.cen.length = m)
    (hrad : T.g.rad.length = m) {K : List Node} (hK : ProgWF 2 K) {KO : List ℕ} {kind p : ℕ} {q : ℤ} {neg : Bool}
    (h : exOk ly K KO T.g (pins ly T.xc T.hw).1 kind p q neg = true) {x : Fin 2 → ℝ} (hx : x ∈ (tG ly 2 m T).box) {z : Fin m → ℂ}
    (hz : (tG ly 2 m T).InTube x z) {v : ℕ → ℂ}
    (hv : ∀ j, semAt ly.SC (toBn ly T.xc T.hw x) (List.ofFn z) (pv x) K (KO.getD j 0) = v j) :
    v 3 ≠ 0 ∧ ∃ d : ℂ, d = ((p : ℂ) + (q : ℂ) * I) * (starRingEnd ℂ) (v (cond neg 5 4)) ∧
      (((d * v 0).re < 0 ∧ (d * v 1).re < 0) ∨ (d * v 2).re < 0) := by
  simp only [exOk, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hb := toBn_mem hbox hx
  obtain ⟨g, hg1, hgv⟩ := prog_tubeG D PRn_sub hcen hlen hrad (hpv.hold D T.xc T.hw hg) hK h1 hb hz
  have hv' : ∀ j, g (KO.getD j 0) (toBn ly T.xc T.hw x) = v j := by
    intro j
    rw [hgv, parOf_toBn hbox]
    exact hv j
  refine ⟨?_, _, rfl, ?_⟩
  · have l1 := loOk_sound D PRn_sub (hg1 (KO.getD 3 0)) h2 _ hb
    rw [hv'] at l1
    intro h0
    rw [h0, norm_zero] at l1
    have hQ : (0 : ℝ) < ((1 : ℕ) : ℝ) / 2 ^ (layLn ly 2).SC := by positivity
    linarith
  · have key : ∀ j, (mul ly (nodeAt (evalP ly K (List.zipWith adde (mkAll ly T.g.cen).1 T.g.rad) (pins ly T.xc T.hw).1 []).1 (KO.getD j 0))
        (conjR (nodeAt (evalP ly K (List.zipWith adde (mkAll ly T.g.cen).1 T.g.rad) (pins ly T.xc T.hw).1 []).1 (KO.getD (cond neg 5 4) 0)))).2 = true →
        reNegR ly (rot p q (mul ly (nodeAt (evalP ly K (List.zipWith adde (mkAll ly T.g.cen).1 T.g.rad) (pins ly T.xc T.hw).1 []).1 (KO.getD j 0))
        (conjR (nodeAt (evalP ly K (List.zipWith adde (mkAll ly T.g.cen).1 T.g.rad) (pins ly T.xc T.hw).1 []).1 (KO.getD (cond neg 5 4) 0)))).1) = true →
        (((p : ℂ) + (q : ℂ) * I) * (starRingEnd ℂ) (v (cond neg 5 4)) * v j).re < 0 := by
      intro j k1 k2
      have hm := holds_mul D PRn_sub (hg1 (KO.getD j 0)) (holds_conjR PRn_real (hg1 (KO.getD (cond neg 5 4) 0))) k1
      have h4 := reNegR_sound D PRn_sub PRn_real (holds_rot p q hm) k2 _ hb
      rw [hv', hv'] at h4
      have e : ((p : ℂ) + (q : ℂ) * I) * (starRingEnd ℂ) (v (cond neg 5 4)) * v j =
          ((p : ℂ) + (q : ℂ) * I) * (v j * (starRingEnd ℂ) (v (cond neg 5 4))) := by ring
      rw [e]
      exact h4
    cases hk : Nat.beq kind 0 with
    | true =>
      rw [hk] at h3
      simp only [Bool.cond_true, Bool.and_eq_true] at h3
      exact Or.inl ⟨key 0 h3.1.1 h3.1.2, key 1 h3.2.1 h3.2.2⟩
    | false =>
      rw [hk] at h3
      simp only [Bool.cond_false, Bool.and_eq_true] at h3
      exact Or.inr (key 2 h3.1 h3.2)

end sound

end P32T

#print axioms P32T.pinsB_ok
#print axioms P32T.exOk_sound

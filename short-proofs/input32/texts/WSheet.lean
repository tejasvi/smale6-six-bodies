import WSeam
noncomputable section

set_option autoImplicit false

/-!
# WSheet.lean: a checked tree of tiles gives one sheet, its mirror sheet, and what both say about solutions

* `WPart.isSheet`: all tiles of a checked part follow ONE zero over the whole box, within the inner radii of every tile.
* `WPart.sheetOK`: the four facts about the union of the tubes that the count of zeros over a cell needs.
* `SheetOK.mirror`: the same four facts for the mirror image, if `d0, d1 ≠ 0` on the tubes (flag `ns = true`).
* `sgSol`: the mirror image of a solution is a solution with the same masses and the same real parameters.
-/

namespace F7W

open PTM PT PTM.Kill Finset Complex WT HpureVirialExterior

section tree

variable {ly : Lay} {R : Finset (Fin 2 → ℕ)}

/-- the point `(x, y)` in units `2^-SC` -/
noncomputable def cor (ly : Lay) (x y : ℤ) : Fin 2 → ℝ := ![(x : ℝ) / 2 ^ ly.SC, (y : ℝ) / 2 ^ ly.SC]

theorem cor_upd0 (ly : Lay) (x y m : ℤ) : Function.update (cor ly x y) 0 ((m : ℝ) / 2 ^ ly.SC) = cor ly m y := by
  funext i
  fin_cases i <;> simp [cor]

theorem cor_upd1 (ly : Lay) (x y m : ℤ) : Function.update (cor ly x y) 1 ((m : ℝ) / 2 ^ ly.SC) = cor ly x m := by
  funext i
  fin_cases i <;> simp [cor]

/-- the tree as an abstract tree -/
noncomputable def toBT (ly : Lay) : WTree → BTree 2 7
  | .leaf T => .leaf (tA ly (layL ly) T)
  | .cutX m A B => .cut 0 ((m : ℝ) / 2 ^ ly.SC) (toBT ly A) (toBT ly B)
  | .cutY m A B => .cut 1 ((m : ℝ) / 2 ^ ly.SC) (toBT ly A) (toBT ly B)

theorem toBT_leaves (tr : WTree) : (toBT ly tr).leaves = tr.leaves.map (tA ly (layL ly)) := by
  induction tr with
  | leaf T => rfl
  | cutX m A B ihA ihB => simp only [toBT, BTree.leaves, WTree.leaves, ihA, ihB, List.map_append]
  | cutY m A B ihA ihB => simp only [toBT, BTree.leaves, WTree.leaves, ihA, ihB, List.map_append]

theorem toBT_low (tr : WTree) : (toBT ly tr).low = tA ly (layL ly) tr.low := by
  induction tr with
  | leaf T => rfl
  | cutX m A B ihA ihB => exact ihA
  | cutY m A B ihA ihB => exact ihA

theorem toBT_faceX (tr : WTree) : (toBT ly tr).face 0 = tA ly (layL ly) tr.faceX := by
  induction tr with
  | leaf T => rfl
  | cutX m A B ihA ihB => simpa [toBT, BTree.face, WTree.faceX] using ihB
  | cutY m A B ihA ihB => simpa [toBT, BTree.face, WTree.faceX] using ihA

theorem toBT_faceY (tr : WTree) : (toBT ly tr).face 1 = tA ly (layL ly) tr.faceY := by
  induction tr with
  | leaf T => rfl
  | cutX m A B ihA ihB => simpa [toBT, BTree.face, WTree.faceY] using ihA
  | cutY m A B ihA ihB => simpa [toBT, BTree.face, WTree.faceY] using ihB

theorem boxIs_iff {T : WTile} {x0 x1 y0 y1 : ℤ} : WTree.boxIs T x0 x1 y0 y1 = true ↔
    T.x2c - T.hw2 = x0 ∧ T.x2c + T.hw2 = x1 ∧ T.x3c - T.hw3 = y0 ∧ T.x3c + T.hw3 = y1 := by
  simp only [WTree.boxIs, WTree.eqI, Bool.and_eq_true, ile_eq, decide_eq_true_eq, isub_eq, iadd_eq]
  omega

theorem low_mem (tr : WTree) : tr.low ∈ tr.leaves := by
  induction tr with
  | leaf T => simp [WTree.low, WTree.leaves]
  | cutX m A B ihA ihB => exact List.mem_append_left _ ihA
  | cutY m A B ihA ihB => exact List.mem_append_left _ ihA

theorem faceX_mem (tr : WTree) : tr.faceX ∈ tr.leaves := by
  induction tr with
  | leaf T => simp [WTree.faceX, WTree.leaves]
  | cutX m A B ihA ihB => exact List.mem_append_right _ ihB
  | cutY m A B ihA ihB => exact List.mem_append_left _ ihA

theorem faceY_mem (tr : WTree) : tr.faceY ∈ tr.leaves := by
  induction tr with
  | leaf T => simp [WTree.faceY, WTree.leaves]
  | cutX m A B ihA ihB => exact List.mem_append_left _ ihA
  | cutY m A B ihA ihB => exact List.mem_append_right _ ihB

theorem covers_low {tr : WTree} {x0 x1 y0 y1 : ℤ} (h : tr.covers x0 x1 y0 y1 = true) :
    tr.low.x2c - tr.low.hw2 = x0 ∧ tr.low.x3c - tr.low.hw3 = y0 := by
  induction tr generalizing x0 x1 y0 y1 with
  | leaf T => exact ⟨(boxIs_iff.mp h).1, (boxIs_iff.mp h).2.2.1⟩
  | cutX m A B ihA ihB =>
    simp only [WTree.covers, Bool.and_eq_true] at h
    exact ihA h.1
  | cutY m A B ihA ihB =>
    simp only [WTree.covers, Bool.and_eq_true] at h
    exact ihA h.1

theorem covers_faceX {tr : WTree} {x0 x1 y0 y1 : ℤ} (h : tr.covers x0 x1 y0 y1 = true) :
    tr.faceX.x2c + tr.faceX.hw2 = x1 ∧ tr.faceX.x3c - tr.faceX.hw3 = y0 := by
  induction tr generalizing x0 x1 y0 y1 with
  | leaf T => exact ⟨(boxIs_iff.mp h).2.1, (boxIs_iff.mp h).2.2.1⟩
  | cutX m A B ihA ihB =>
    simp only [WTree.covers, Bool.and_eq_true] at h
    exact ihB h.2
  | cutY m A B ihA ihB =>
    simp only [WTree.covers, Bool.and_eq_true] at h
    exact ihA h.1

theorem covers_faceY {tr : WTree} {x0 x1 y0 y1 : ℤ} (h : tr.covers x0 x1 y0 y1 = true) :
    tr.faceY.x2c - tr.faceY.hw2 = x0 ∧ tr.faceY.x3c + tr.faceY.hw3 = y1 := by
  induction tr generalizing x0 x1 y0 y1 with
  | leaf T => exact ⟨(boxIs_iff.mp h).1, (boxIs_iff.mp h).2.2.2⟩
  | cutX m A B ihA ihB =>
    simp only [WTree.covers, Bool.and_eq_true] at h
    exact ihA h.1
  | cutY m A B ihA ihB =>
    simp only [WTree.covers, Bool.and_eq_true] at h
    exact ihB h.2

/-- a corner of a tile as a base point of its polynomials -/
theorem toB_cor {T : WTile} (h2 : 1 ≤ T.hw2) (h3 : 1 ≤ T.hw3) {a b : Bool} {x y : ℤ} (hx : T.x2c + sgn a * T.hw2 = x)
    (hy : T.x3c + sgn b * T.hw3 = y) : toB (layL ly) T (cor ly x y) = cbp a b := by
  have hh2 : (T.hw2 : ℝ) ≠ 0 := by
    have : (0 : ℝ) < T.hw2 := by exact_mod_cast h2
    exact this.ne'
  have hh3 : (T.hw3 : ℝ) ≠ 0 := by
    have : (0 : ℝ) < T.hw3 := by exact_mod_cast h3
    exact this.ne'
  have hQ : (2 : ℝ) ^ ly.SC ≠ 0 := by positivity
  have ex : (x : ℝ) = T.x2c + sgn a * T.hw2 := by exact_mod_cast hx.symm
  have ey : (y : ℝ) = T.x3c + sgn b * T.hw3 := by exact_mod_cast hy.symm
  unfold toB cbp
  congr 1
  · show ((x : ℝ) / 2 ^ ly.SC * 2 ^ ly.SC - T.x2c) / T.hw2 = _
    rw [div_mul_cancel₀ _ hQ, div_eq_iff hh2, ex]
    ring
  · show ((y : ℝ) / 2 ^ ly.SC * 2 ^ ly.SC - T.x3c) / T.hw3 = _
    rw [div_mul_cancel₀ _ hQ, div_eq_iff hh3, ey]
    ring

/-- what the seams need from the test of a tile: a box with an interior, checked data, seven centres -/
def Reg (ly : Lay) (ok : WTile → Bool) : Prop :=
  ∀ T, ok T = true → 1 ≤ T.hw2 ∧ 1 ≤ T.hw3 ∧ (mkAll ly T.cen).2 = true ∧ T.cen.length = 7

theorem tileOk_reg (ns : Bool) : Reg ly (tileOk ly ns) := by
  intro T h
  obtain ⟨h2, h3, h4, -, -⟩ := tileOk_facts h
  obtain ⟨c1, c2, -⟩ := tubeOk_len h4
  exact ⟨h2, h3, c1, c2⟩

theorem btree_ok (D : DigitFacts ly (layL ly) R) {ok : WTile → Bool} (hreg : Reg ly ok) {tr : WTree} {x0 x1 y0 y1 : ℤ}
    (hc : tr.covers x0 x1 y0 y1 = true) (hl : tr.links ly = true) (ht : ∀ T ∈ tr.leaves, ok T = true) :
    (toBT ly tr).Covers (cor ly x0 y0) (cor ly x1 y1) ∧ (toBT ly tr).Links (cor ly x0 y0) (cor ly x1 y1) := by
  induction tr generalizing x0 x1 y0 y1 with
  | leaf T =>
    obtain ⟨e1, e2, e3, e4⟩ := boxIs_iff.mp hc
    obtain ⟨h2, h3, -⟩ := hreg T (ht T (by simp [WTree.leaves]))
    refine ⟨⟨?_, ?_⟩, trivial⟩
    · show Set.Icc (tLo (layL ly) T) (tHi (layL ly) T) = Set.Icc _ _
      unfold tLo tHi cor
      rw [e1, e2, e3, e4]
      rfl
    · have hx : (x0 : ℝ) ≤ x1 := by exact_mod_cast (by omega : x0 ≤ x1)
      have hy : (y0 : ℝ) ≤ y1 := by exact_mod_cast (by omega : y0 ≤ y1)
      intro i
      fin_cases i
      · exact div_le_div_of_nonneg_right hx (by positivity)
      · exact div_le_div_of_nonneg_right hy (by positivity)
  | cutX m A B ihA ihB =>
    simp only [WTree.covers, Bool.and_eq_true] at hc
    simp only [WTree.links, Bool.and_eq_true] at hl
    have tA' : ∀ T ∈ A.leaves, ok T = true := fun T hT => ht T (List.mem_append_left _ hT)
    have tB' : ∀ T ∈ B.leaves, ok T = true := fun T hT => ht T (List.mem_append_right _ hT)
    obtain ⟨a1, a2⟩ := ihA hc.1 hl.2.1 tA'
    obtain ⟨b1, b2⟩ := ihB hc.2 hl.2.2 tB'
    obtain ⟨p1, p2, p3, p4⟩ := hreg _ (tA' _ (faceX_mem A))
    obtain ⟨q1, q2, q3, q4⟩ := hreg _ (tB' _ (low_mem B))
    have fA := covers_faceX hc.1
    have fB := covers_low hc.2
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [cor_upd0]; exact a1
    · rw [cor_upd0]; exact b1
    · rw [cor_upd0]; exact a2
    · rw [cor_upd0]; exact b2
    · rw [cor_upd0, toBT_faceX, toBT_low]
      refine link_of_linkOk D p3 q3 p4 q4 hl.1 (toB_cor p1 p2 ?_ ?_) (toB_cor q1 q2 ?_ ?_)
      · show _ + 1 * _ = _
        linarith [fA.1]
      · show _ + (-1) * _ = _
        linarith [fA.2]
      · show _ + (-1) * _ = _
        linarith [fB.1]
      · show _ + (-1) * _ = _
        linarith [fB.2]
  | cutY m A B ihA ihB =>
    simp only [WTree.covers, Bool.and_eq_true] at hc
    simp only [WTree.links, Bool.and_eq_true] at hl
    have tA' : ∀ T ∈ A.leaves, ok T = true := fun T hT => ht T (List.mem_append_left _ hT)
    have tB' : ∀ T ∈ B.leaves, ok T = true := fun T hT => ht T (List.mem_append_right _ hT)
    obtain ⟨a1, a2⟩ := ihA hc.1 hl.2.1 tA'
    obtain ⟨b1, b2⟩ := ihB hc.2 hl.2.2 tB'
    obtain ⟨p1, p2, p3, p4⟩ := hreg _ (tA' _ (faceY_mem A))
    obtain ⟨q1, q2, q3, q4⟩ := hreg _ (tB' _ (low_mem B))
    have fA := covers_faceY hc.1
    have fB := covers_low hc.2
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [cor_upd1]; exact a1
    · rw [cor_upd1]; exact b1
    · rw [cor_upd1]; exact a2
    · rw [cor_upd1]; exact b2
    · rw [cor_upd1, toBT_faceY, toBT_low]
      refine link_of_linkOk D p3 q3 p4 q4 hl.1 (toB_cor p1 p2 ?_ ?_) (toB_cor q1 q2 ?_ ?_)
      · show _ + (-1) * _ = _
        linarith [fA.1]
      · show _ + 1 * _ = _
        linarith [fA.2]
      · show _ + (-1) * _ = _
        linarith [fB.1]
      · show _ + (-1) * _ = _
        linarith [fB.2]

/-- the box `[x0, x1] × [y0, y1]` in units `2^-SC` -/
def wbox (ly : Lay) (x0 x1 y0 y1 : ℤ) : Set (Fin 2 → ℝ) := Set.Icc (cor ly x0 y0) (cor ly x1 y1)

/-- the union of the tubes of a tree -/
def wtubes (ly : Lay) (tr : WTree) : Set (Pt (Fin 2 → ℝ) 7) := tubes (tr.leaves.map (tA ly (layL ly)))

theorem good_leaves {ok : WTile → Bool} {Z : Set (Pt (Fin 2 → ℝ) 7)} (hgood : ∀ T, ok T = true → (tA ly (layL ly) T).Good Z)
    {tr : WTree} (ht : ∀ T ∈ tr.leaves, ok T = true) : ∀ T ∈ (toBT ly tr).leaves, T.Good Z := by
  rw [toBT_leaves]
  intro T hT
  obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hT
  exact hgood S (ht S hS)

/-- **One zero for the whole tree**, for any test `ok` of a tile that is good for the closed set `Z` of zeros. -/
theorem WPartG.isSheet (D : DigitFacts ly (layL ly) R) {ok : WTile → Bool} (hreg : Reg ly ok) {Z : Set (Pt (Fin 2 → ℝ) 7)}
    (hZ : IsClosed Z) (hgood : ∀ T, ok T = true → (tA ly (layL ly) T).Good Z) {tr : WTree} {x0 x1 y0 y1 : ℤ}
    (h : WPartG ly ok tr x0 x1 y0 y1) :
    ∃ f, IsSheet Z (tr.leaves.map (tA ly (layL ly))) (wbox ly x0 x1 y0 y1) f := by
  obtain ⟨h1, h2⟩ := btree_ok D hreg h.covers h.links h.tiles
  have := BTree.sheet hZ h1 (good_leaves hgood h.tiles) h2
  rwa [toBT_leaves] at this

/-- **The four facts of a checked tree**, for any test `ok` of a tile. -/
theorem WPartG.sheetOK (D : DigitFacts ly (layL ly) R) {ok : WTile → Bool} (hreg : Reg ly ok) {Z : Set (Pt (Fin 2 → ℝ) 7)}
    (hZ : IsClosed Z) (hgood : ∀ T, ok T = true → (tA ly (layL ly) T).Good Z) {Q : (Fin 2 → ℝ) → (Fin 7 → ℂ) → Prop}
    (hQ : ∀ T, ok T = true → ∀ p ∈ (tA ly (layL ly) T).box, ∀ z, (p, z) ∈ Z → (tA ly (layL ly) T).InTube p z → Q p z)
    {tr : WTree} {x0 x1 y0 y1 : ℤ} (h : WPartG ly ok tr x0 x1 y0 y1) :
    SheetOK Z (wbox ly x0 x1 y0 y1) (wtubes ly tr) Q := by
  obtain ⟨h1, h2⟩ := btree_ok D hreg h.covers h.links h.tiles
  have := sheetOK_of_tree (Kill := Q) hZ h1 (good_leaves hgood h.tiles) h2 ?_
  · rwa [toBT_leaves] at this
  · rw [toBT_leaves]
    intro T hT p hp z hz hin
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hT
    exact hQ S (h.tiles S hS) p hp z hz hin

/-- **One zero for the whole tree**, for the seven equations of input 35. -/
theorem WPart.isSheet (D : DigitFacts ly (layL ly) R) {ns : Bool} {tr : WTree} {x0 x1 y0 y1 : ℤ}
    (h : WPart ly ns tr x0 x1 y0 y1) :
    ∃ f, IsSheet ZE (tr.leaves.map (tA ly (layL ly))) (wbox ly x0 x1 y0 y1) f :=
  WPartG.isSheet D (tileOk_reg ns) isClosed_ZE (fun _ hT => tileOk_good D hT) h

/-- **The four facts of a checked tree**, for the seven equations of input 35. -/
theorem WPart.sheetOK (D : DigitFacts ly (layL ly) R) {ns : Bool} {tr : WTree} {x0 x1 y0 y1 : ℤ}
    (h : WPart ly ns tr x0 x1 y0 y1) :
    SheetOK ZE (wbox ly x0 x1 y0 y1) (wtubes ly tr) (fun p z => Kill (p 0) (p 1) z) :=
  WPartG.sheetOK D (tileOk_reg ns) isClosed_ZE (fun _ hT => tileOk_good D hT)
    (fun _ hT _ hp _ hz hin => tileOk_kill D hT hp hz hin) h

/-- with the flag `ns` the differences `d0`, `d1` are not zero on the tubes -/
theorem WPart.nz (D : DigitFacts ly (layL ly) R) {tr : WTree} {x0 x1 y0 y1 : ℤ} (h : WPart ly true tr x0 x1 y0 y1) :
    ∀ w ∈ wtubes ly tr, d0v ((w.1 0 : ℝ) : ℂ) ((w.1 1 : ℝ) : ℂ) w.2 ≠ 0 ∧ d1v ((w.1 0 : ℝ) : ℂ) ((w.1 1 : ℝ) : ℂ) w.2 ≠ 0 := by
  rintro w ⟨T, hT, hb, hin⟩
  obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hT
  exact tileOk_nz D (h.tiles S hS) hb hin

end tree

/-! ## The mirror image -/

theorem sg_sg (z : Fin 7 → ℂ) : sg (sg z) = z := by
  funext i
  fin_cases i <;> simp [sg]

theorem continuous_sg : Continuous sg := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact Complex.continuous_conj.comp (continuous_apply 0)
  · exact Complex.continuous_conj.comp (continuous_apply 1)
  · exact Complex.continuous_conj.comp (continuous_apply 3)
  · exact Complex.continuous_conj.comp (continuous_apply 2)
  · exact Complex.continuous_conj.comp (continuous_apply 5)
  · exact Complex.continuous_conj.comp (continuous_apply 4)
  · exact Complex.continuous_conj.comp (continuous_apply 6)

/-- the mirror image of a solution: the bodies 0 and 1 change places, all numbers are conjugated -/
noncomputable def sgSol (s : KiteSol) : KiteSol where
  x2 := s.x2
  x3 := s.x3
  M2 := s.M2
  M3 := s.M3
  W2 := (starRingEnd ℂ) s.W2
  W3 := (starRingEnd ℂ) s.W3
  v02 := (starRingEnd ℂ) s.v12
  v12 := (starRingEnd ℂ) s.v02
  v03 := (starRingEnd ℂ) s.v13
  v13 := (starRingEnd ℂ) s.v03
  v23 := (starRingEnd ℂ) s.v23
  y := (starRingEnd ℂ) s.y
  hdist02 := by
    have h := congrArg (starRingEnd ℂ) s.hdist12
    simp only [map_mul, map_pow, map_sub, map_neg, Complex.conj_I, Complex.conj_ofReal, map_ofNat, neg_neg] at h
    linear_combination h
  hdist12 := by
    have h := congrArg (starRingEnd ℂ) s.hdist02
    simp only [map_mul, map_pow, map_sub, map_neg, Complex.conj_I, Complex.conj_ofReal, map_ofNat, neg_neg] at h
    linear_combination h
  hdist03 := by
    have h := congrArg (starRingEnd ℂ) s.hdist13
    simp only [map_mul, map_pow, map_sub, map_neg, Complex.conj_I, Complex.conj_ofReal, map_ofNat, neg_neg] at h
    linear_combination h
  hdist13 := by
    have h := congrArg (starRingEnd ℂ) s.hdist03
    simp only [map_mul, map_pow, map_sub, map_neg, Complex.conj_I, Complex.conj_ofReal, map_ofNat, neg_neg] at h
    linear_combination h
  hdist23 := by
    have h := congrArg (starRingEnd ℂ) s.hdist23
    simp only [map_mul, map_pow, map_sub, map_neg, Complex.conj_ofReal, map_ofNat] at h
    linear_combination h
  hR1 := by
    have h := congrArg (starRingEnd ℂ) s.hR1
    simp only [map_mul, map_pow, map_sub, map_add, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat] at h
    linear_combination -h
  hR2 := by
    have h := congrArg (starRingEnd ℂ) s.hR2
    simp only [map_mul, map_pow, map_sub, map_add, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat] at h
    linear_combination -h
  hR3 := by
    have h0 : (s.v12 ^ 3 - s.y) * (s.v03 ^ 3 - s.y) = (s.v02 ^ 3 - s.y) * (s.v13 ^ 3 - s.y) := by
      have h1 := s.hR1
      have h2 := s.hR2
      refine mul_right_cancel₀ (mul_ne_zero s.hd0_ne s.hd1_ne) ?_
      linear_combination (s.v12 ^ 3 - s.y) * (((s.W2 - s.W3 - (s.x2 : ℂ) + (s.x3 : ℂ)) -
        I * ((s.x3 : ℂ) * s.W2 - (s.x2 : ℂ) * s.W3)) / 2) * h2 - (s.v13 ^ 3 - s.y) * (((s.W2 - s.W3 - (s.x2 : ℂ) +
        (s.x3 : ℂ)) - I * ((s.x3 : ℂ) * s.W2 - (s.x2 : ℂ) * s.W3)) / 2) * h1
    have h := congrArg (starRingEnd ℂ) (h0.trans s.hR3)
    simp only [map_mul, map_pow, map_sub, map_one] at h
    linear_combination h
  hM2 := by
    have h1 := s.hR1
    have h2 := s.hM2
    have h3 : (s.M2 : ℂ) * (((s.W2 - s.W3 - (s.x2 : ℂ) + (s.x3 : ℂ)) - I * ((s.x3 : ℂ) * s.W2 - (s.x2 : ℂ) * s.W3)) / 2) *
        (s.v12 ^ 3 - s.y) = (s.W3 - (s.x3 : ℂ)) * (1 - s.y) := by linear_combination h2 - (s.M2 : ℂ) * h1
    have h := congrArg (starRingEnd ℂ) h3
    simp only [map_mul, map_pow, map_sub, map_add, map_div₀, map_one, Complex.conj_I, Complex.conj_ofReal, map_ofNat] at h
    linear_combination h
  hM3 := by
    have h1 := s.hR2
    have h2 := s.hM3
    have h3 : (s.M3 : ℂ) * (((s.W2 - s.W3 - (s.x2 : ℂ) + (s.x3 : ℂ)) - I * ((s.x3 : ℂ) * s.W2 - (s.x2 : ℂ) * s.W3)) / 2) *
        (s.v13 ^ 3 - s.y) = ((s.x2 : ℂ) - s.W2) * (1 - s.y) := by linear_combination h2 - (s.M3 : ℂ) * h1
    have h := congrArg (starRingEnd ℂ) h3
    simp only [map_mul, map_pow, map_sub, map_add, map_div₀, map_one, Complex.conj_I, Complex.conj_ofReal, map_ofNat] at h
    linear_combination h
  hd0_ne := by
    intro h
    have h' := congrArg (starRingEnd ℂ) h
    simp only [map_mul, map_sub, map_add, map_div₀, map_zero, Complex.conj_I, Complex.conj_ofReal, map_ofNat,
      Complex.conj_conj] at h'
    exact s.hd1_ne (by linear_combination h')
  hd1_ne := by
    intro h
    have h' := congrArg (starRingEnd ℂ) h
    simp only [map_mul, map_sub, map_add, map_div₀, map_zero, Complex.conj_I, Complex.conj_ofReal, map_ofNat,
      Complex.conj_conj] at h'
    exact s.hd0_ne (by linear_combination h')
  hM4_ne := s.hM4_ne
  hay_ne := by
    intro h
    have h' := congrArg (starRingEnd ℂ) h
    simp only [map_pow, map_sub, map_zero, Complex.conj_conj] at h'
    have h1 := s.hR1
    rw [h', zero_mul] at h1
    exact (mul_ne_zero s.hay_ne s.hd1_ne) h1
  hcy_ne := by
    intro h
    have h' := congrArg (starRingEnd ℂ) h
    simp only [map_pow, map_sub, map_zero, Complex.conj_conj] at h'
    have h1 := s.hR2
    rw [h', zero_mul] at h1
    exact (mul_ne_zero s.hcy_ne s.hd1_ne) h1

theorem kv_sgSol (s : KiteSol) : kv (sgSol s) = sg (kv s) := by
  funext i
  fin_cases i <;> rfl

theorem sgSol_inScope {s : KiteSol} (h : s.InScope) : (sgSol s).InScope := h

/-- what is known about the mirror image holds for the zero itself -/
theorem Kill_of_sg {x y : ℝ} {z : Fin 7 → ℂ} (h : Kill x y (sg z)) : Kill x y z := by
  have c0 : sg z 0 = (starRingEnd ℂ) (z 0) := rfl
  have c1 : sg z 1 = (starRingEnd ℂ) (z 1) := rfl
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | h
  · refine Or.inl ⟨?_, ?_⟩
    · rw [← Complex.conj_conj (z 0), ← c0, h0, Complex.conj_ofReal]
    · rw [← Complex.conj_conj (z 1), ← c1, h1, Complex.conj_ofReal]
  · refine Or.inr (Or.inl ⟨?_, ?_⟩)
    · rw [← Complex.conj_conj (z 0), ← c0, h0, map_neg, Complex.conj_ofReal]
    · rw [← Complex.conj_conj (z 1), ← c1, h1, map_neg, Complex.conj_ofReal]
  · refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))
    · rw [c0, Complex.conj_im, neg_eq_zero] at h0
      exact h0
    · rw [c1, Complex.conj_im, neg_eq_zero] at h1
      exact h1
  · refine Or.inr (Or.inr (Or.inr fun s hsc hx hy hs => ?_))
    exact h (sgSol s) (sgSol_inScope hsc) hx hy (by rw [kv_sgSol, hs])

/-- the mirror image of a set over the base -/
def mirr (U : Set (Pt (Fin 2 → ℝ) 7)) : Set (Pt (Fin 2 → ℝ) 7) := {w | (w.1, sg w.2) ∈ U}

/-- **The mirror sheet.** If `d0, d1 ≠ 0` on `U`, the four facts hold for the mirror image of `U`. -/
theorem sheetOK_mirr {B : Set (Fin 2 → ℝ)} {U : Set (Pt (Fin 2 → ℝ) 7)}
    (h : SheetOK ZE B U (fun p z => Kill (p 0) (p 1) z))
    (hnz : ∀ w ∈ U, d0v ((w.1 0 : ℝ) : ℂ) ((w.1 1 : ℝ) : ℂ) w.2 ≠ 0 ∧ d1v ((w.1 0 : ℝ) : ℂ) ((w.1 1 : ℝ) : ℂ) w.2 ≠ 0) :
    SheetOK ZE B (mirr U) (fun p z => Kill (p 0) (p 1) z) := by
  have hc : Continuous (fun w : Pt (Fin 2 → ℝ) 7 => ((w.1, sg w.2) : Pt (Fin 2 → ℝ) 7)) :=
    continuous_fst.prodMk (continuous_sg.comp continuous_snd)
  have flip : ∀ p z, (p, z) ∈ ZE → (p, sg z) ∈ U → (p, sg z) ∈ ZE := by
    intro p z hz hU
    obtain ⟨n0, n1⟩ := hnz _ hU
    refine E7_sg (p 0) (p 1) z hz ?_ ?_
    · intro h0
      exact n1 (by show d1v _ _ (sg z) = 0; rw [d1v_sg, h0, map_zero])
    · intro h1
      exact n0 (by show d0v _ _ (sg z) = 0; rw [d0v_sg, h1, map_zero])
  refine ⟨h.closed.preimage hc, fun p => ?_, fun p hp z hz hU => ?_, fun p z hz hU => ?_⟩
  · refine ((h.finite p).image sg).subset ?_
    rintro z ⟨hz, hU⟩
    exact ⟨sg z, ⟨flip p z hz hU, hU⟩, sg_sg z⟩
  · exact (hc.tendsto (p, z)).eventually (h.inter p hp (sg z) (flip p z hz hU) hU)
  · exact Kill_of_sg (h.kill p (sg z) (flip p z hz hU) hU)

end F7W

#print axioms F7W.WPart.isSheet
#print axioms F7W.WPart.sheetOK
#print axioms F7W.sheetOK_mirr

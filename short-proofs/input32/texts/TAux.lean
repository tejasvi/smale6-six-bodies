import PTMSemIface2_v1
import RouteDKrawczyk_v1
noncomputable section

set_option autoImplicit false

namespace PTM

open Finset

/-! ## Lists -/

theorem getD_ofFn_lt {m : ℕ} (z : Fin m → ℂ) {j : ℕ} (hj : j < m) : (List.ofFn z).getD j 0 = z ⟨j, hj⟩ := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hj), List.getElem_ofFn]

theorem getD_ofFn_ge {m : ℕ} (z : Fin m → ℂ) {j : ℕ} (hj : m ≤ j) : (List.ofFn z).getD j 0 = 0 := by
  rw [List.getD_eq_default _ _ (by rw [List.length_ofFn]; exact hj)]

theorem ofFn_getD {m : ℕ} (l : List ℂ) (hl : l.length = m) : List.ofFn (fun i : Fin m => l.getD i 0) = l := by
  apply List.ext_getElem
  · rw [List.length_ofFn, hl]
  · intro i h1 h2
    rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h2]

/-! ## Data models -/

theorem mkAll_cons (ly : Lay) (p : Int × Int) (ds : List (Int × Int)) :
    mkAll ly (p :: ds) = ((mk ly p.1 p.2).1 :: (mkAll ly ds).1, and (mk ly p.1 p.2).2 (mkAll ly ds).2) := rfl

theorem mkAll_length (ly : Lay) (ds : List (Int × Int)) : (mkAll ly ds).1.length = ds.length := by
  induction ds with
  | nil => rfl
  | cons p ds ih => rw [mkAll_cons, List.length_cons, List.length_cons, ih]

theorem mkAll_holds (hMk : HoldsMkSpec) {n : ℕ} {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)}
    (D : DigitFacts ly L R) (P : Set (ℕ → ℂ)) (ds : List (Int × Int)) (h : (mkAll ly ds).2 = true) :
    ∀ j, ∃ f : (ℕ → ℂ) → ℂ, Holds L P ((mkAll ly ds).1.getD j zero) f := by
  induction ds with
  | nil =>
    intro j
    exact ⟨_, holds_zero L P⟩
  | cons p ds ih =>
    rw [mkAll_cons] at h ⊢
    simp only [Bool.and_eq_true] at h
    intro j
    cases j with
    | zero =>
      obtain ⟨cr, ci, hh⟩ := hMk D P h.1
      exact ⟨_, hh⟩
    | succ j => exact ih h.2 j

theorem getD_map_mkAll (ly : Lay) (YD : List (List (Int × Int))) (i : ℕ) :
    ((YD.map (mkAll ly)).getD i ([], false)).1 = (mkAll ly (YD.getD i [])).1 := by
  by_cases hi : i < YD.length
  · rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi), List.getElem_map,
      List.getD_eq_getElem _ _ hi]
  · rw [List.getD_eq_default _ _ (by rw [List.length_map]; omega), List.getD_eq_default _ _ (by omega)]
    rfl

theorem mkAll_ok_getD (ly : Lay) (YD : List (List (Int × Int))) (h : ∀ r ∈ YD, (mkAll ly r).2 = true) (i : ℕ) :
    (mkAll ly (YD.getD i [])).2 = true := by
  by_cases hi : i < YD.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    rfl

/-- a model with the remainder widened by `r` holds every shift of the function by at most `r / 2 ^ SC` -/
theorem holds_adde {n : ℕ} {L : SL n} {P : Set (ℕ → ℂ)} {M : CM} {f : (ℕ → ℂ) → ℂ} (hM : Holds L P M f) (r : ℕ)
    (δ : ℂ) (hδ : ‖δ‖ ≤ (r : ℝ) / 2 ^ L.SC) : Holds L P (adde M r) (fun b => f b + δ) := by
  obtain ⟨cr, ci, hr, hi', hl, he⟩ := hM
  refine ⟨cr, ci, hr, hi', hl, ?_⟩
  intro b hb
  calc ‖f b + δ - pval L.SC L.K cr ci b‖ = ‖(f b - pval L.SC L.K cr ci b) + δ‖ := by congr 1; ring
    _ ≤ ‖f b - pval L.SC L.K cr ci b‖ + ‖δ‖ := norm_add_le _ _
    _ ≤ (M.e : ℝ) / 2 ^ L.SC + (r : ℝ) / 2 ^ L.SC := add_le_add (he b hb) hδ
    _ = ((adde M r).e : ℝ) / 2 ^ L.SC := by simp only [adde, Nat.add_eq, Nat.cast_add]; ring

theorem getD_zipWith_adde (cen : List CM) (rad : List ℕ) {j : ℕ} (hc : j < cen.length) (hr : j < rad.length) :
    (List.zipWith adde cen rad).getD j zero = adde (cen.getD j zero) (rad.getD j 0) := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_zipWith]; omega), List.getElem_zipWith,
    List.getD_eq_getElem _ _ hc, List.getD_eq_getElem _ _ hr]

/-! ## The dot product of the checker -/

/-- one step of `dotM` -/
def dotStep (ly : Lay) (acc : CM × Bool) (p : CM × CM) : CM × Bool :=
  (add acc.1 (mul ly p.1 p.2).1, and acc.2 (mul ly p.1 p.2).2)

theorem dotM_eq (ly : Lay) (row v : List CM) :
    dotM ly row v = (List.zip row v).foldl (dotStep ly) (zero, true) := rfl

theorem dotFold_guard (ly : Lay) :
    ∀ (ps : List (CM × CM)) (acc : CM × Bool), (ps.foldl (dotStep ly) acc).2 = true → acc.2 = true := by
  intro ps
  induction ps with
  | nil => intro acc h; exact h
  | cons p ps ih =>
    intro acc h
    rw [List.foldl_cons] at h
    have h1 := ih _ h
    simp only [dotStep, Bool.and_eq_true] at h1
    exact h1.1

theorem dotFold_holds (hMul : HoldsMulSpec) {n : ℕ} {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)}
    (D : DigitFacts ly L R) {P : Set (ℕ → ℂ)} (hP : P ⊆ PD n) :
    ∀ (row v : List CM) (fr fv : ℕ → (ℕ → ℂ) → ℂ),
      (∀ j, j < row.length → j < v.length → Holds L P (row.getD j zero) (fr j)) →
      (∀ j, j < row.length → j < v.length → Holds L P (v.getD j zero) (fv j)) →
      ∀ (acc : CM × Bool) (f0 : (ℕ → ℂ) → ℂ), Holds L P acc.1 f0 →
      ((List.zip row v).foldl (dotStep ly) acc).2 = true →
      Holds L P ((List.zip row v).foldl (dotStep ly) acc).1
        (fun b => f0 b + ∑ j ∈ range (min row.length v.length), fr j b * fv j b) := by
  intro row
  induction row with
  | nil =>
    intro v fr fv _ _ acc f0 h0 _
    simpa using h0
  | cons a row ih =>
    intro v
    cases v with
    | nil =>
      intro fr fv _ _ acc f0 h0 _
      simpa using h0
    | cons c v =>
      intro fr fv hr hv acc f0 h0 hg
      rw [List.zip_cons_cons, List.foldl_cons] at hg ⊢
      have hacc := dotFold_guard ly _ _ hg
      simp only [dotStep, Bool.and_eq_true] at hacc
      have ha : Holds L P a (fr 0) := by
        simpa using hr 0 (by simp) (by simp)
      have hc : Holds L P c (fv 0) := by
        simpa using hv 0 (by simp) (by simp)
      have hm : Holds L P (mul ly a c).1 (fun b => fr 0 b * fv 0 b) := hMul D hP ha hc hacc.2
      have h1 : Holds L P (dotStep ly acc (a, c)).1 (fun b => f0 b + fr 0 b * fv 0 b) := holds_add h0 hm
      have h2 := ih v (fun j => fr (j + 1)) (fun j => fv (j + 1))
        (fun j h1 h2 => by simpa using hr (j + 1) (by simpa using h1) (by simpa using h2))
        (fun j h1 h2 => by simpa using hv (j + 1) (by simpa using h1) (by simpa using h2)) _ _ h1 hg
      have e : (fun b => f0 b + ∑ j ∈ range (min (a :: row).length (c :: v).length), fr j b * fv j b) =
          fun b => f0 b + fr 0 b * fv 0 b + ∑ j ∈ range (min row.length v.length), fr (j + 1) b * fv (j + 1) b := by
        funext b
        rw [List.length_cons, List.length_cons, Nat.succ_min_succ, Finset.sum_range_succ']
        ring
      rw [e]
      exact h2

/-- `dotM` holds the dot product of the functions of its rows -/
theorem dotM_holds (hMul : HoldsMulSpec) {n : ℕ} {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)}
    (D : DigitFacts ly L R) {P : Set (ℕ → ℂ)} (hP : P ⊆ PD n) (row v : List CM) (m : ℕ)
    (hrow : row.length = m) (hv : v.length = m) (fr fv : ℕ → (ℕ → ℂ) → ℂ)
    (hr : ∀ j < m, Holds L P (row.getD j zero) (fr j)) (hvv : ∀ j < m, Holds L P (v.getD j zero) (fv j))
    (hg : (dotM ly row v).2 = true) :
    Holds L P (dotM ly row v).1 (fun b => ∑ j ∈ range m, fr j b * fv j b) := by
  rw [dotM_eq] at hg ⊢
  have h := dotFold_holds hMul D hP row v fr fv (fun j h1 _ => hr j (hrow ▸ h1)) (fun j h1 _ => hvv j (hrow ▸ h1))
    (zero, true) (fun _ => 0) (holds_zero L P) hg
  have e : (fun b => (fun _ : ℕ → ℂ => (0 : ℂ)) b + ∑ j ∈ range (min row.length v.length), fr j b * fv j b) =
      fun b => ∑ j ∈ range m, fr j b * fv j b := by
    funext b
    rw [hrow, hv, Nat.min_self, zero_add]
  rw [e] at h
  exact h

/-! ## The row check -/

theorem rangeFold_spec (g : ℕ → ℕ) (c : ℕ → Bool) (k : ℕ) :
    ((List.range k).foldl (fun (acc : ℕ × Bool) j => (Nat.add acc.1 (g j), and acc.2 (c j))) (0, true)).1 =
        ∑ j ∈ range k, g j ∧
      (((List.range k).foldl (fun (acc : ℕ × Bool) j => (Nat.add acc.1 (g j), and acc.2 (c j))) (0, true)).2 = true →
        ∀ j < k, c j = true) := by
  induction k with
  | zero => exact ⟨rfl, fun _ j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨?_, ?_⟩
    · show Nat.add _ (g k) = _
      rw [Finset.sum_range_succ, ← ih.1]
      rfl
    · intro h j hj
      simp only [Bool.and_eq_true] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h1 | h1
      · exact ih.2 h.1 j h1
      · rw [h1]; exact h.2

/-- the checker's model of `delta_ij - (Y J)_ij` -/
def bMod (ly : Lay) (Jt : List (List CM)) (Yi : List CM) (i j : ℕ) : CM × Bool :=
  norm ly (sub (cond (Nat.beq i j) (PTM.cst (Int.ofNat ly.ONE) 0) zero) (dotM ly Yi (colOf Jt j)).1)

theorem rowCheck_spec (ly : Lay) (Fc : List CM) (Jt : List (List CM)) (rad : List ℕ) (Yi : List CM) (i : ℕ)
    (h : rowCheck ly Fc Jt rad Yi i = true) :
    (dotM ly Yi Fc).2 = true ∧ (norm ly (dotM ly Yi Fc).1).2 = true ∧
      (∀ j < rad.length, (dotM ly Yi (colOf Jt j)).2 = true ∧ (bMod ly Jt Yi i j).2 = true) ∧
      hi (norm ly (dotM ly Yi Fc).1).1 * ly.ONE + ∑ j ∈ range rad.length, hi (bMod ly Jt Yi i j).1 * rad.getD j 0 <
        rad.getD i 0 * ly.ONE := by
  have key := rangeFold_spec (fun j => Nat.mul (hi (bMod ly Jt Yi i j).1) (rad.getD j 0))
    (fun j => and (dotM ly Yi (colOf Jt j)).2 (bMod ly Jt Yi i j).2) rad.length
  have h' : (and (dotM ly Yi Fc).2 (and (norm ly (dotM ly Yi Fc).1).2
      (and ((List.range rad.length).foldl (fun (acc : ℕ × Bool) j =>
          (Nat.add acc.1 ((fun j => Nat.mul (hi (bMod ly Jt Yi i j).1) (rad.getD j 0)) j),
            and acc.2 ((fun j => and (dotM ly Yi (colOf Jt j)).2 (bMod ly Jt Yi i j).2) j))) (0, true)).2
        (Nat.blt (Nat.add (Nat.mul (hi (norm ly (dotM ly Yi Fc).1).1) ly.ONE)
          ((List.range rad.length).foldl (fun (acc : ℕ × Bool) j =>
            (Nat.add acc.1 ((fun j => Nat.mul (hi (bMod ly Jt Yi i j).1) (rad.getD j 0)) j),
              and acc.2 ((fun j => and (dotM ly Yi (colOf Jt j)).2 (bMod ly Jt Yi i j).2) j))) (0, true)).1)
          (Nat.mul (rad.getD i 0) ly.ONE))))) = true := h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h'
  obtain ⟨h1, h2, h3, h4⟩ := h'
  refine ⟨h1, h2, fun j hj => ?_, ?_⟩
  · have := key.2 h3 j hj
    simp only [Bool.and_eq_true] at this
    exact this
  · rw [key.1] at h4
    exact h4

theorem shapeOK_iff (n : ℕ) (Fo : List ℕ) (Jo : List (List ℕ)) (rad : List ℕ) (YD : List (List (Int × Int))) :
    shapeOK n Fo Jo rad YD = true ↔
      0 < n ∧ Fo.length = n ∧ Jo.length = n ∧ rad.length = n ∧ YD.length = n ∧ (∀ r ∈ Jo, r.length = n) ∧
        (∀ r ∈ YD, r.length = n) ∧ ∀ r ∈ rad, 0 < r := by
  simp only [shapeOK, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, List.all_eq_true]

theorem tubeCheck_iff (ly : Lay) (Fp : List Node) (Fo : List ℕ) (Jp : List Node) (Jo : List (List ℕ))
    (cenD : List (Int × Int)) (rad : List ℕ) (YD : List (List (Int × Int))) (pins : List CM)
    (seedD : List (Int × Int)) :
    tubeCheck ly Fp Fo Jp Jo cenD rad YD pins seedD = true ↔
      shapeOK cenD.length Fo Jo rad YD = true ∧ (mkAll ly cenD).2 = true ∧ (mkAll ly seedD).2 = true ∧
      (∀ r ∈ YD, (mkAll ly r).2 = true) ∧
      (evalP ly Fp (mkAll ly cenD).1 pins (mkAll ly seedD).1).2 = true ∧
      (evalP ly Jp (List.zipWith adde (mkAll ly cenD).1 rad) pins (mkAll ly seedD).1).2 = true ∧
      ∀ i < cenD.length, rowCheck ly (Fo.map (nodeAt (evalP ly Fp (mkAll ly cenD).1 pins (mkAll ly seedD).1).1))
        (Jo.map (fun row => row.map (nodeAt (evalP ly Jp (List.zipWith adde (mkAll ly cenD).1 rad) pins
          (mkAll ly seedD).1).1))) rad (mkAll ly (YD.getD i [])).1 i = true := by
  simp only [tubeCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, getD_map_mkAll]

/-! ## Output lists -/

theorem jacOut_getD (ents : List DEnt) (Fo : List ℕ) (nf : ℕ) {i j : ℕ} (hi : i < Fo.length) (hj : j < nf) :
    ((jacOut ents Fo nf).getD i []).getD j 0 = ((ents.getD (Fo.getD i 0) ⟨1, []⟩).d.getD j none).getD 1 := by
  have e : (jacOut ents Fo nf).getD i [] =
      (List.range nf).map (fun j => ((ents.getD (Fo.getD i 0) ⟨1, []⟩).d.getD j none).getD 1) := by
    unfold jacOut
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi), List.getElem_map,
      List.getD_eq_getElem _ _ hi]
  rw [e, List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hj), List.getElem_map,
    List.getElem_range]

theorem getD_map_nodeAt (res : List CM) (Fo : List ℕ) {j : ℕ} (hj : j < Fo.length) :
    (Fo.map (nodeAt res)).getD j zero = nodeAt res (Fo.getD j 0) := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map, List.getD_eq_getElem _ _ hj]

theorem colOf_length (Jt : List (List CM)) (j : ℕ) : (colOf Jt j).length = Jt.length := by
  unfold colOf
  rw [List.length_map]

theorem colOf_getD (res : List CM) (Jo : List (List ℕ)) {i j : ℕ} (hi : i < Jo.length)
    (hj : j < (Jo.getD i []).length) :
    (colOf (Jo.map (fun row => row.map (nodeAt res))) j).getD i zero = nodeAt res ((Jo.getD i []).getD j 0) := by
  unfold colOf
  rw [List.getD_eq_getElem _ _ hi] at hj ⊢
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_map]; exact hi), List.getElem_map,
    List.getElem_map, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map,
    List.getD_eq_getElem _ _ hj]

/-! ## The Krawczyk inequality in real units -/

theorem kraw_arith (SC m hn ri : ℕ) (hb rad : ℕ → ℕ)
    (h : hn * 2 ^ SC + ∑ j ∈ range m, hb j * rad j < ri * 2 ^ SC) :
    (hn : ℝ) / 2 ^ SC + ∑ j : Fin m, (hb j : ℝ) / 2 ^ SC * ((rad j : ℝ) / 2 ^ SC) < (ri : ℝ) / 2 ^ SC := by
  have h' : ((hn * 2 ^ SC + ∑ j ∈ range m, hb j * rad j : ℕ) : ℝ) < ((ri * 2 ^ SC : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  rw [Fin.sum_univ_eq_sum_range (fun j => (hb j : ℝ) / 2 ^ SC * ((rad j : ℝ) / 2 ^ SC)) m]
  have e1 : (hn : ℝ) / 2 ^ SC + ∑ j ∈ range m, (hb j : ℝ) / 2 ^ SC * ((rad j : ℝ) / 2 ^ SC) =
      ((hn : ℝ) * 2 ^ SC + ∑ j ∈ range m, (hb j : ℝ) * (rad j : ℝ)) / (2 ^ SC * 2 ^ SC) := by
    rw [add_div, Finset.sum_div]
    congr 1
    · field_simp
    · exact Finset.sum_congr rfl (fun j _ => by field_simp)
  have e2 : (ri : ℝ) / 2 ^ SC = ((ri : ℝ) * 2 ^ SC) / (2 ^ SC * 2 ^ SC) := by field_simp
  rw [e1, e2]
  gcongr

end PTM

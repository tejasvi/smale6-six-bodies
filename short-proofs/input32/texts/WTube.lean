import F7Sem
import PTMDotFSound_v1
import PTMKillSound_v1
import PTMSemMono_v2
noncomputable section

set_option autoImplicit false

/-!
# WTube.lean: the Krawczyk part of the tile test is sound, for any degree

* `kraw_listsQ`: the Krawczyk theorem of the engine with inner radii. If `rho_i + ∑_j B_ij r_j ≤ q_i < r_i`, there is a zero
  within `q` of the centre, and no other zero within `r`.
* `tube_innerQ`: the same for a term program, from `rowCheckQ`.
* `cenF`: the centre polynomial of a pair of packed numbers, as a function of the base point.
* `tubeOk_sound`: a passed `tubeOk ly T` gives, over every base point `b` of the polydisc, a zero `z` of the seven
  equations `E7` with `|z_i - c_i| ≤ inr_i / 2^SC`, and every zero with `|w_i - c_i| ≤ rad_i / 2^SC` is `z`.
The degree of the centre, of the matrix and the unit `2^-SC` are data of the layout `ly`.
-/

namespace F7W

open PTM PT Finset

/-! ## Krawczyk with inner radii -/

theorem kraw_listsQ {m : ℕ} {P : Set (ℕ → ℂ)} (G : (ℕ → ℂ) → List ℂ → ℕ → ℂ) (c : (ℕ → ℂ) → Fin m → ℂ)
    (rr qq : ℕ → ℝ) (ρ : Fin m → ℝ) (Y : (ℕ → ℂ) → Matrix (Fin m) (Fin m) ℂ)
    (J : (ℕ → ℂ) → (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin m) (Fin m) ℝ)
    (hr : ∀ i : Fin m, 0 < rr i)
    (hF : ∀ b ∈ P, ∀ z ∈ RouteD.discs (c b) (fun j : Fin m => rr j), ∀ i : Fin m,
      HasFDerivAt (fun z' : Fin m → ℂ => G b (List.ofFn z') i)
        (∑ j : Fin m, J b z i j • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j) z)
    (hB : ∀ b ∈ P, ∀ z ∈ RouteD.discs (c b) (fun j : Fin m => rr j), ∀ i j : Fin m,
      ‖(if (i : ℕ) = (j : ℕ) then (1 : ℂ) else 0) - ∑ k : Fin m, Y b i k * J b z k j‖ ≤ B i j)
    (hρ : ∀ b ∈ P, ∀ i : Fin m, ‖∑ j : Fin m, Y b i j * G b (List.ofFn (c b)) j‖ ≤ ρ i)
    (hK : ∀ i : Fin m, ρ i + ∑ j : Fin m, B i j * rr j ≤ qq i) (hq : ∀ i : Fin m, qq i < rr i) :
    ∀ b ∈ P, ∃ z : Fin m → ℂ, (∀ i : Fin m, G b (List.ofFn z) i = 0) ∧ (∀ i : Fin m, ‖z i - c b i‖ ≤ qq i) ∧
      ∀ w : Fin m → ℂ, (∀ i : Fin m, ‖w i - c b i‖ ≤ rr i) → (∀ i : Fin m, G b (List.ofFn w) i = 0) → w = z := by
  intro b hb
  have hFd : ∀ z ∈ RouteD.discs (c b) (fun j : Fin m => rr j),
      HasFDerivAt (fun (z' : Fin m → ℂ) (i : Fin m) => G b (List.ofFn z') i) (jacL (J b z)) z :=
    fun z hz => hasFDerivAt_jacL _ (J b z) z (fun i => hF b hb z hz i)
  have hJ : ∀ z ∈ RouteD.discs (c b) (fun j : Fin m => rr j), ∀ (v : Fin m → ℂ) (i : Fin m),
      ‖v i - ((Y b).mulVec (jacL (J b z) v)) i‖ ≤ ∑ j, B i j * ‖v j‖ := by
    refine RouteD.hJ_of_matrix (J := J b) (fun z _ v => jacL_apply _ v) (fun z hz i j => ?_)
    rw [Matrix.sub_apply, Matrix.mul_apply, one_apply_val]
    exact hB b hb z hz i j
  have hρ' : ∀ i : Fin m, ‖((Y b).mulVec (fun i : Fin m => G b (List.ofFn (c b)) i)) i‖ ≤ ρ i := by
    intro i
    simp only [Matrix.mulVec, dotProduct]
    exact hρ b hb i
  have hcX : c b ∈ RouteD.discs (c b) (fun j : Fin m => rr j) := RouteD.center_mem_discs fun i => (hr i).le
  have hB0 : ∀ i j, 0 ≤ B i j := fun i j => (norm_nonneg _).trans (hB b hb (c b) hcX i j)
  obtain ⟨z, ⟨hzX, hFz⟩, huniq⟩ := RouteD.krawczyk (𝕜 := ℂ) (F := fun (z : Fin m → ℂ) (i : Fin m) => G b (List.ofFn z) i)
    (F' := fun z => jacL (J b z)) (c := c b) (r := fun j : Fin m => rr j) (Y := Y b) (B := B) hr hFd hJ
    (fun i => by linarith [hρ' i, hK i, hq i])
  refine ⟨z, fun i => congrFun hFz i, fun i => ?_, fun w hw hw0 => huniq w ⟨hw, funext hw0⟩⟩
  have h1 := RouteD.slope_bound (RouteD.convex_discs (c b) _) hFd hJ hzX hcX i
  have hFz' : (Y b).mulVec (fun i : Fin m => G b (List.ofFn z) i) i = 0 := by
    have e : (fun i : Fin m => G b (List.ofFn z) i) = 0 := hFz
    rw [e, Matrix.mulVec_zero, Pi.zero_apply]
  rw [hFz', sub_zero] at h1
  have h2 : ∑ j, B i j * ‖z j - c b j‖ ≤ ∑ j, B i j * rr j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hzX j) (hB0 i j)
  have e : z i - c b i = (z i - (c b i - (Y b).mulVec (fun i : Fin m => G b (List.ofFn (c b)) i) i)) -
      (Y b).mulVec (fun i : Fin m => G b (List.ofFn (c b)) i) i := by ring
  rw [e]
  calc _ ≤ ‖z i - (c b i - (Y b).mulVec (fun i : Fin m => G b (List.ofFn (c b)) i) i)‖ +
        ‖(Y b).mulVec (fun i : Fin m => G b (List.ofFn (c b)) i) i‖ := norm_sub_le _ _
    _ ≤ ∑ j, B i j * rr j + ρ i := add_le_add (h1.trans h2) (hρ' i)
    _ ≤ qq i := by linarith [hK i]

variable {n : ℕ} {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)} {P : Set (ℕ → ℂ)}

theorem rowCheckQ_spec (ly : Lay) (Fc : List CM) (Jt : List (List CM)) (rad : List ℕ) (q : ℕ) (Yi : List CM) (i : ℕ)
    (h : rowCheckQ ly Fc Jt rad q Yi i = true) :
    (xhi ly (dotX xzero Yi Fc)).2 = true ∧ (∀ j < rad.length, (bX ly Jt Yi i j).2 = true) ∧
      (xhi ly (dotX xzero Yi Fc)).1 * ly.ONE + ∑ j ∈ range rad.length, (bX ly Jt Yi i j).1 * rad.getD j 0 ≤ q * ly.ONE ∧
      q < rad.getD i 0 := by
  have key := rangeFold_spec (fun j => Nat.mul (bX ly Jt Yi i j).1 (rad.getD j 0)) (fun j => (bX ly Jt Yi i j).2)
    rad.length
  have h' : (and (xhi ly (dotX xzero Yi Fc)).2
      (and ((List.range rad.length).foldl (fun (acc : ℕ × Bool) j =>
          (Nat.add acc.1 ((fun j => Nat.mul (bX ly Jt Yi i j).1 (rad.getD j 0)) j),
            and acc.2 ((fun j => (bX ly Jt Yi i j).2) j))) (0, true)).2
        (and (Nat.ble (Nat.add (Nat.mul (xhi ly (dotX xzero Yi Fc)).1 ly.ONE)
          ((List.range rad.length).foldl (fun (acc : ℕ × Bool) j =>
            (Nat.add acc.1 ((fun j => Nat.mul (bX ly Jt Yi i j).1 (rad.getD j 0)) j),
              and acc.2 ((fun j => (bX ly Jt Yi i j).2) j))) (0, true)).1)
          (Nat.mul q ly.ONE)) (Nat.blt q (rad.getD i 0))))) = true := h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h'
  obtain ⟨h1, h3, h4, h5⟩ := h'
  refine ⟨h1, fun j hj => key.2 h3 j hj, ?_, h5⟩
  rw [key.1] at h4
  exact h4

theorem kraw_arith_le (SC m hn ri : ℕ) (hb rad : ℕ → ℕ)
    (h : hn * 2 ^ SC + ∑ j ∈ range m, hb j * rad j ≤ ri * 2 ^ SC) :
    (hn : ℝ) / 2 ^ SC + ∑ j : Fin m, (hb j : ℝ) / 2 ^ SC * ((rad j : ℝ) / 2 ^ SC) ≤ (ri : ℝ) / 2 ^ SC := by
  have h' : ((hn * 2 ^ SC + ∑ j ∈ range m, hb j * rad j : ℕ) : ℝ) ≤ ((ri * 2 ^ SC : ℕ) : ℝ) := by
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

/-- the tube theorem of the engine with inner radii -/
theorem tube_innerQ (hEval : EvalPSoundSpec) (D : DigitFacts ly L R)
    (hP : P ⊆ PD n) (Fp : List Node) (Fo : List ℕ) (Jp : List Node) (Jo : List (List ℕ)) (m : ℕ)
    (cen : List CM) (rad inr : List ℕ) (Yr : ℕ → List CM) (pins seeds : List CM) (pinsF : (ℕ → ℂ) → List ℂ)
    (hWF : ProgWF n Fp) (hWFJ : ProgWF n Jp)
    (hpins : ∀ k, Holds L P (pins.getD k zero) (fun b => (pinsF b).getD k 0))
    (hFo : Fo.length = m) (hJo : Jo.length = m) (hrad : rad.length = m) (hcenlen : cen.length = m)
    (hJorow : ∀ r ∈ Jo, r.length = m) (hradpos : ∀ r ∈ rad, 0 < r)
    (cf : ℕ → (ℕ → ℂ) → ℂ) (hcf : ∀ j, Holds L P (cen.getD j zero) (cf j))
    (hseedH : ∀ r, ∃ ρ : (ℕ → ℂ) → ℂ, Holds L P (seeds.getD r zero) ρ)
    (yf : ℕ → ℕ → (ℕ → ℂ) → ℂ) (hYlen : ∀ i < m, (Yr i).length = m)
    (hyf : ∀ i j, Holds L P ((Yr i).getD j zero) (yf i j))
    (hrF : (evalP ly Fp cen pins seeds).2 = true)
    (hrJ : (evalP ly Jp (List.zipWith adde cen rad) pins seeds).2 = true)
    (Fc : List CM) (hFc : Fc = Fo.map (nodeAt (evalP ly Fp cen pins seeds).1)) (Jt : List (List CM))
    (hJt : Jt = Jo.map (fun row => row.map (nodeAt (evalP ly Jp (List.zipWith adde cen rad) pins seeds).1)))
    (hrows : ∀ i < m, rowCheckQ ly Fc Jt rad (inr.getD i 0) (Yr i) i = true)
    (hJac : ∀ b ∈ P, ∀ z : Fin m → ℂ, RcpNZ L.SC b (List.ofFn z) (pinsF b) Jp → ∀ i : Fin m,
      HasFDerivAt (fun z' : Fin m → ℂ => semAt L.SC b (List.ofFn z') (pinsF b) Fp (Fo.getD i 0))
        (∑ j : Fin m, semAt L.SC b (List.ofFn z) (pinsF b) Jp ((Jo.getD i []).getD j 0) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j) z) :
    ∀ b ∈ P, ∃ z : Fin m → ℂ, (∀ i : Fin m, sysF L.SC Fp Fo pinsF b (List.ofFn z) i = 0) ∧
      (∀ i : Fin m, ‖z i - cf i b‖ ≤ (inr.getD i 0 : ℝ) / 2 ^ L.SC) ∧
      ∀ w : Fin m → ℂ, (∀ i : Fin m, ‖w i - cf i b‖ ≤ (rad.getD i 0 : ℝ) / 2 ^ L.SC) →
        (∀ i : Fin m, sysF L.SC Fp Fo pinsF b (List.ofFn w) i = 0) → w = z := by
  refine kraw_listsQ (m := m) (P := P) (sysF L.SC Fp Fo pinsF) (fun b j => cf j b)
    (fun j => (rad.getD j 0 : ℝ) / 2 ^ L.SC) (fun j => (inr.getD j 0 : ℝ) / 2 ^ L.SC)
    (fun i => ((xhi ly (dotX xzero (Yr i) Fc)).1 : ℝ) / 2 ^ L.SC) (fun b i j => yf i j b)
    (fun b z i j => semAt L.SC b (List.ofFn z) (pinsF b) Jp ((Jo.getD i []).getD j 0))
    (fun i j => ((bX ly Jt (Yr i) i j).1 : ℝ) / 2 ^ L.SC)
    (fun i => rad_pos L.SC rad m hrad hradpos i) ?_ ?_ ?_ ?_ ?_
  · intro b hb z hz i
    exact hJac b hb z (evalJ_tube hEval D hP Jp m cen rad pins seeds pinsF hWFJ hpins hrad hcenlen cf hcf hseedH
      hrJ b hb z (fun j => hz j)).1 i
  · intro b hb z hz i j
    obtain ⟨-, h3, -⟩ := rowCheckQ_spec ly Fc Jt rad _ (Yr i) i (hrows i i.isLt)
    exact jac_allF hEval D hP Jp Jo m cen rad pins seeds pinsF hWFJ hpins hJo hrad hcenlen hJorow
      cf hcf hseedH hrJ Jt hJt b hb z (fun j => hz j) (Yr i) (hYlen i i.isLt) (yf i) (hyf i) i j
      (h3 j (by rw [hrad]; exact j.isLt))
  · intro b hb i
    obtain ⟨hg, -, -⟩ := rowCheckQ_spec ly Fc Jt rad _ (Yr i) i (hrows i i.isLt)
    exact rho_allF hEval D hP Fp Fo m cen pins seeds pinsF hWF hpins hFo hcenlen cf hcf hseedH hrF
      Fc hFc (Yr i) (hYlen i i.isLt) (yf i) (hyf i) hg b hb
  · intro i
    obtain ⟨-, -, h4, -⟩ := rowCheckQ_spec ly Fc Jt rad _ (Yr i) i (hrows i i.isLt)
    rw [hrad, D.hONE] at h4
    exact kraw_arith_le L.SC m _ _ (fun j => (bX ly Jt (Yr i) i j).1) (fun j => rad.getD j 0) h4
  · intro i
    obtain ⟨-, -, -, h5⟩ := rowCheckQ_spec ly Fc Jt rad _ (Yr i) i (hrows i i.isLt)
    have h5' : ((inr.getD i 0 : ℕ) : ℝ) < ((rad.getD i 0 : ℕ) : ℝ) := by exact_mod_cast h5
    exact div_lt_div_of_pos_right h5' (by positivity)

/-! ## The centre polynomials -/

open Classical in
/-- the polynomial of a pair of packed numbers: real parts, imaginary parts of the coefficients -/
noncomputable def cenF (ly : Lay) (L : SL n) (p : ℤ × ℤ) (b : ℕ → ℂ) : ℂ :=
  if h : ∃ c : ((Fin n → ℕ) → ℤ) × ((Fin n → ℕ) → ℤ), p.1 = kron L.s L.Dv L.K c.1 ∧ p.2 = kron L.s L.Dv L.K c.2 ∧
      l1G L.K c.1 c.2 ≤ (mk ly p.1 p.2).1.L
  then pval L.SC L.K h.choose.1 h.choose.2 b else 0

/-- the coefficients of a checked pair -/
theorem cenF_spec (D : DigitFacts ly L R) (p : ℤ × ℤ) (h : (mk ly p.1 p.2).2 = true) :
    ∃ cr ci : (Fin n → ℕ) → ℤ, p.1 = kron L.s L.Dv L.K cr ∧ p.2 = kron L.s L.Dv L.K ci ∧
      l1G L.K cr ci ≤ (mk ly p.1 p.2).1.L ∧ ∀ b, cenF ly L p b = pval L.SC L.K cr ci b := by
  have hex : ∃ c : ((Fin n → ℕ) → ℤ) × ((Fin n → ℕ) → ℤ), p.1 = kron L.s L.Dv L.K c.1 ∧
      p.2 = kron L.s L.Dv L.K c.2 ∧ l1G L.K c.1 c.2 ≤ (mk ly p.1 p.2).1.L := by
    obtain ⟨-, -, cr, ci, h1, h2, h3, -⟩ := holds_mk D (∅ : Set (ℕ → ℂ)) h
    exact ⟨(cr, ci), h1, h2, h3⟩
  refine ⟨hex.choose.1, hex.choose.2, hex.choose_spec.1, hex.choose_spec.2.1, hex.choose_spec.2.2, fun b => ?_⟩
  unfold cenF
  rw [dite_eq_left hex]

theorem cenF_holds (D : DigitFacts ly L R) (P : Set (ℕ → ℂ)) (p : ℤ × ℤ) (h : (mk ly p.1 p.2).2 = true) :
    Holds L P (mk ly p.1 p.2).1 (cenF ly L p) := by
  obtain ⟨cr, ci, h1, h2, h3, h4⟩ := cenF_spec D p h
  refine ⟨cr, ci, h1, h2, h3, fun b _ => ?_⟩
  rw [h4 b, sub_self, norm_zero]
  exact div_nonneg (Nat.cast_nonneg _) (by positivity)

theorem continuous_pval {X : Type*} [TopologicalSpace X] (SC : ℕ) (K : Finset (Fin n → ℕ)) (cr ci : (Fin n → ℕ) → ℤ)
    {g : X → ℕ → ℂ} (hg : ∀ i, Continuous fun x => g x i) : Continuous fun x => pval SC K cr ci (g x) := by
  unfold pval monoV
  fun_prop

theorem continuous_cenF {X : Type*} [TopologicalSpace X] (ly : Lay) (L : SL n) (p : ℤ × ℤ) {g : X → ℕ → ℂ}
    (hg : ∀ i, Continuous fun x => g x i) : Continuous fun x => cenF ly L p (g x) := by
  unfold cenF
  split_ifs with h
  · exact continuous_pval _ _ _ _ hg
  · exact continuous_const

theorem mkAll_getD (ly : Lay) (ds : List (ℤ × ℤ)) (h : (mkAll ly ds).2 = true) (j : ℕ) (hj : j < ds.length) :
    (mkAll ly ds).1.getD j zero = (mk ly (ds.getD j (0, 0)).1 (ds.getD j (0, 0)).2).1 ∧
      (mk ly (ds.getD j (0, 0)).1 (ds.getD j (0, 0)).2).2 = true := by
  induction ds generalizing j with
  | nil => exact absurd hj (Nat.not_lt_zero j)
  | cons p ds ih =>
    rw [mkAll_cons] at h ⊢
    simp only [Bool.and_eq_true] at h
    cases j with
    | zero => exact ⟨rfl, h.1⟩
    | succ j =>
      rw [List.getD_cons_succ, List.getD_cons_succ]
      exact ih h.2 j (by simpa using hj)

/-- centre `j` of a tile, `0` beyond the list -/
noncomputable def cenL (ly : Lay) (L : SL n) (ds : List (ℤ × ℤ)) (j : ℕ) (b : ℕ → ℂ) : ℂ :=
  if j < ds.length then cenF ly L (ds.getD j (0, 0)) b else 0

theorem cenL_holds (D : DigitFacts ly L R) (P : Set (ℕ → ℂ)) (ds : List (ℤ × ℤ)) (h : (mkAll ly ds).2 = true) (j : ℕ) :
    Holds L P ((mkAll ly ds).1.getD j zero) (cenL ly L ds j) := by
  unfold cenL
  by_cases hj : j < ds.length
  · obtain ⟨h1, h2⟩ := mkAll_getD ly ds h j hj
    simp only [hj, ite_true]
    rw [h1]
    exact cenF_holds D P _ h2
  · simp only [hj, ite_false]
    rw [List.getD_eq_default _ _ (by rw [mkAll_length]; omega)]
    exact holds_zero L P

theorem continuous_cenL {X : Type*} [TopologicalSpace X] (ly : Lay) (L : SL n) (ds : List (ℤ × ℤ)) (j : ℕ)
    {g : X → ℕ → ℂ} (hg : ∀ i, Continuous fun x => g x i) : Continuous fun x => cenL ly L ds j (g x) := by
  unfold cenL
  split_ifs
  · exact continuous_cenF ly L _ hg
  · exact continuous_const

/-! ## The pins -/

theorem holds_timesI {M : CM} {f : (ℕ → ℂ) → ℂ} (h : Holds L P M f) :
    Holds L P (timesI M) (fun b => Complex.I * f b) := by
  obtain ⟨cr, ci, hr, hi, hl, he⟩ := h
  refine ⟨fun g => -ci g, cr, ?_, hr, ?_, ?_⟩
  · show ineg M.im = _
    rw [ineg_eq, hi, kron_neg]
  · show l1G L.K (fun g => -ci g) cr ≤ M.L
    have e : l1G L.K (fun g => -ci g) cr = l1G L.K cr ci := by
      unfold l1G
      refine Finset.sum_congr rfl (fun g _ => ?_)
      beta_reduce
      rw [Int.natAbs_neg, Nat.add_comm]
    rw [e]
    exact hl
  · intro b hb
    have e : pval L.SC L.K (fun g => -ci g) cr b = Complex.I * pval L.SC L.K cr ci b := by
      unfold pval cz
      rw [mul_div_assoc', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun a _ => ?_)
      push_cast
      linear_combination (-(ci a : ℂ) * monoV a b) * Complex.I_sq
    rw [e, ← mul_sub, norm_mul, Complex.norm_I, one_mul]
    exact he b hb

section two

variable {L : SL 2} {R : Finset (Fin 2 → ℕ)}

/-- the two parameters over the base point `b` -/
noncomputable def X2 (L : SL 2) (T : WTile) (b : ℕ → ℂ) : ℂ := ((T.x2c : ℂ) + T.hw2 * b 0) / 2 ^ L.SC
noncomputable def X3 (L : SL 2) (T : WTile) (b : ℕ → ℂ) : ℂ := ((T.x3c : ℂ) + T.hw3 * b 1) / 2 ^ L.SC

theorem pins_hold (D : DigitFacts ly L R) (P : Set (ℕ → ℂ)) (T : WTile) (k : ℕ) :
    Holds L P ((pinsOf ly T.x2c T.hw2 T.x3c T.hw3).getD k zero) (fun b => (pnv (X2 L T b) (X3 L T b)).getD k 0) := by
  have hQ : (2 : ℂ) ^ L.SC ≠ 0 := pow_ne_zero _ two_ne_zero
  have hone : ((Int.ofNat ly.ONE : ℤ) : ℂ) = 2 ^ L.SC := by
    rw [Int.ofNat_eq_natCast, D.hONE]
    norm_num
  have h0 : Holds L P (x2M ly T.x2c T.hw2) (X2 L T) := by
    refine holds_congr (holds_add (holds_cst D P T.x2c 0) (holds_monoCM D P 0 T.hw2)) (fun b _ => ?_)
    show _ = ((T.x2c : ℂ) + T.hw2 * b 0) / 2 ^ L.SC
    push_cast
    simp only [Fin.val_zero]
    ring
  have h1 : Holds L P (x3M ly T.x3c T.hw3) (X3 L T) := by
    refine holds_congr (holds_add (holds_cst D P T.x3c 0) (holds_monoCM D P 1 T.hw3)) (fun b _ => ?_)
    show _ = ((T.x3c : ℂ) + T.hw3 * b 1) / 2 ^ L.SC
    push_cast
    simp only [Fin.val_one]
    ring
  have hI : Holds L P (cst 0 (Int.ofNat ly.ONE)) (fun _ => Complex.I) :=
    holds_congr (holds_cst D P 0 (Int.ofNat ly.ONE)) (fun b _ => cI hone)
  have hmI : Holds L P (cst 0 (ineg (Int.ofNat ly.ONE))) (fun _ => -Complex.I) :=
    holds_congr (holds_cst D P 0 (ineg (Int.ofNat ly.ONE))) (fun b _ => cmI hone)
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
  · exact h0
  · exact h1
  · exact holds_timesI h0
  · exact holds_timesI h1
  · exact holds_sub hI h0
  · exact holds_sub hmI h0
  · exact holds_sub hI h1
  · exact holds_sub hmI h1
  · exact holds_zero L P

/-! ## The Krawczyk part of the tile test -/

/-- centre `i` of a tile over the base point `b` -/
noncomputable def cenT (ly : Lay) (L : SL 2) (T : WTile) (b : ℕ → ℂ) (i : Fin 7) : ℂ := cenL ly L T.cen i b

theorem tubeOk_facts {T : WTile} {pn : List CM} (h : tubeOk ly T pn = true) :
    shapeOK 7 F7O F7JO T.rad T.Y = true ∧ T.cen.length = 7 ∧ (mkAll ly T.cen).2 = true ∧
      (∀ r ∈ T.Y, (mkAll ly r).2 = true) ∧ (evalP ly (F7P (Int.ofNat ly.ONE)) (mkAll ly T.cen).1 pn []).2 = true ∧
      (evalP ly (F7JP (Int.ofNat ly.ONE)) (List.zipWith adde (mkAll ly T.cen).1 T.rad) pn []).2 = true ∧
      ∀ i < 7, rowCheckQ ly (F7O.map (nodeAt (evalP ly (F7P (Int.ofNat ly.ONE)) (mkAll ly T.cen).1 pn []).1))
        (F7JO.map (fun row => row.map (nodeAt (evalP ly (F7JP (Int.ofNat ly.ONE))
          (List.zipWith adde (mkAll ly T.cen).1 T.rad) pn []).1))) T.rad (T.inr.getD i 0)
        (mkAll ly (T.Y.getD i [])).1 i = true := by
  simp only [tubeOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, getD_map_mkAll] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1, Nat.eq_of_beq_eq_true h2, h3, h4, h5, h6, h7⟩

theorem wf_F7P (one : ℤ) : ProgWF 2 (F7P one) := progWF_of_b rfl

/-- **The Krawczyk part is sound.** -/
theorem tubeOk_sound (D : DigitFacts ly L R) {P : Set (ℕ → ℂ)} (hP : P ⊆ PD 2) (T : WTile)
    (h : tubeOk ly T (pinsOf ly T.x2c T.hw2 T.x3c T.hw3) = true) :
    (∀ i : Fin 7, (T.inr.getD i 0 : ℝ) / 2 ^ L.SC < (T.rad.getD i 0 : ℝ) / 2 ^ L.SC) ∧
    ∀ b ∈ P, ∃ z : Fin 7 → ℂ, (∀ i < 7, E7 (X2 L T b) (X3 L T b) z i = 0) ∧
      (∀ i : Fin 7, ‖z i - cenT ly L T b i‖ ≤ (T.inr.getD i 0 : ℝ) / 2 ^ L.SC) ∧
      ∀ w : Fin 7 → ℂ, (∀ i : Fin 7, ‖w i - cenT ly L T b i‖ ≤ (T.rad.getD i 0 : ℝ) / 2 ^ L.SC) →
        (∀ i < 7, E7 (X2 L T b) (X3 L T b) w i = 0) → w = z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := tubeOk_facts h
  obtain ⟨-, hFo, hJo, hrad, hYD, hJorow, hYDrow, hradpos⟩ := (shapeOK_iff _ F7O F7JO T.rad T.Y).mp h1
  have hone : ((Int.ofNat ly.ONE : ℤ) : ℂ) = 2 ^ L.SC := by
    rw [Int.ofNat_eq_natCast, D.hONE]
    norm_num
  have hWFJ : ProgWF 2 (F7JP (Int.ofNat ly.ONE)) := by
    rw [← F7JP_eq]
    exact diffPWFSpec _ _ _ _ (wf_F7P _)
  have hYlen : ∀ i < 7, (mkAll ly (T.Y.getD i [])).1.length = 7 := by
    intro i hi
    have hi' : i < T.Y.length := by rw [hYD]; exact hi
    rw [mkAll_length, List.getD_eq_getElem _ _ hi']
    exact hYDrow _ (List.getElem_mem hi')
  have hrows := h7
  constructor
  · intro i
    obtain ⟨-, -, -, h9⟩ := rowCheckQ_spec ly _ _ T.rad _ _ i (h7 i i.isLt)
    have h9' : ((T.inr.getD i 0 : ℕ) : ℝ) < ((T.rad.getD i 0 : ℕ) : ℝ) := by exact_mod_cast h9
    exact div_lt_div_of_pos_right h9' (by positivity)
  · have key := tube_innerQ evalPSoundSpec_closed D hP (F7P (Int.ofNat ly.ONE)) F7O (F7JP (Int.ofNat ly.ONE)) F7JO 7
      (mkAll ly T.cen).1 T.rad T.inr (fun i => (mkAll ly (T.Y.getD i [])).1) (pinsOf ly T.x2c T.hw2 T.x3c T.hw3) []
      (fun b => pnv (X2 L T b) (X3 L T b)) (wf_F7P _) hWFJ (pins_hold D P T) hFo hJo hrad
      (by rw [mkAll_length]; exact h2) hJorow hradpos (cenL ly L T.cen) (cenL_holds D P T.cen h3)
      (fun r => ⟨_, by rw [List.getD_nil]; exact holds_zero L P⟩) (fun i => cenL ly L (T.Y.getD i [])) hYlen
      (fun i => cenL_holds D P _ (mkAll_ok_getD ly T.Y h4 i)) h5 h6 _ rfl _ rfl hrows ?_
    · intro b hb
      obtain ⟨z, hz1, hz2, hz3⟩ := key b hb
      have conv : ∀ w : Fin 7 → ℂ, (∀ i : Fin 7, sysF L.SC (F7P (Int.ofNat ly.ONE)) F7O
          (fun b => pnv (X2 L T b) (X3 L T b)) b (List.ofFn w) i = 0) ↔
          ∀ i < 7, E7 (X2 L T b) (X3 L T b) w i = 0 := by
        intro w
        have e : ∀ i < 7, sysF L.SC (F7P (Int.ofNat ly.ONE)) F7O (fun b => pnv (X2 L T b) (X3 L T b)) b (List.ofFn w) i =
            (if i < 5 then 1 else 2) * E7 (X2 L T b) (X3 L T b) w i := fun i hi => sem_F7P hone b _ _ w i hi
        have hk : ∀ i : ℕ, (if i < 5 then (1 : ℂ) else 2) ≠ 0 := by
          intro i
          split_ifs <;> norm_num
        constructor
        · intro h i hi
          have h' := h ⟨i, hi⟩
          rw [e i hi] at h'
          exact (mul_eq_zero.mp h').resolve_left (hk i)
        · intro h i
          rw [e i i.isLt, h i i.isLt, mul_zero]
      exact ⟨z, (conv z).mp hz1, hz2, fun w hw hw0 => hz3 w hw ((conv w).mpr hw0)⟩
    · intro b hb z hnz i
      have hk : F7O.getD i 0 < (F7P (Int.ofNat ly.ONE)).length := outsIn_of_b (Fo := F7O) rfl _ (by
        rw [List.getD_eq_getElem _ _ (by rw [hFo]; exact i.isLt)]
        exact List.getElem_mem _)
      have hnz' : RcpNZ L.SC b (List.ofFn z) (pnv (X2 L T b) (X3 L T b)) (diffP (Int.ofNat ly.ONE) 7 (F7P (Int.ofNat ly.ONE))).1 := by
        rw [F7JP_eq]
        exact hnz
      have h := (diffPSound L.SC (Int.ofNat ly.ONE) hone 7 (F7P (Int.ofNat ly.ONE)) b (pnv (X2 L T b) (X3 L T b)) z
        (diffPRcp _ _ _ _ _ _ _ hnz') _ hk).2
      have e : ∀ j : Fin 7, (F7JO.getD i []).getD j 0 =
          (((diffP (Int.ofNat ly.ONE) 7 (F7P (Int.ofNat ly.ONE))).2.getD (F7O.getD i 0) ⟨1, []⟩).d.getD j none).getD 1 := by
        intro j
        rw [← F7JO_eq (Int.ofNat ly.ONE)]
        exact jacOut_getD _ F7O _ (by rw [hFo]; exact i.isLt) j.isLt
      simp only [e]
      rw [F7JP_eq] at h
      exact h

end two

end F7W

#print axioms F7W.tubeOk_sound

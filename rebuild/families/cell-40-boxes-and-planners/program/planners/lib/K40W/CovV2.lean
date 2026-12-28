import K40W.CovV1

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# `K40W.CovV2` (k40Leaf1, 2026-12-23): the join of all runs at a point of the parameters

* `CovL cs`: for every chart and every cube root: a case of the list `cs` is near it, or the region of the chart is empty; `covP`: a check for a part of a cell; **`covP_ok`**;
* **`ClosedD D`**: no datum whose solution `w2` lies in the disc `D`, at a point of the parameters: the ONE statement per solution (any other proof of it may take the place of the driver);
  **`closed_of_runs`**: from the covered cube roots and the closed lists `[(a, whole square)]` of all cases;
* **`noW_of_closed`**: every solution lies in one of the discs and every disc is closed: `NoW`.
-/

namespace K40W

open K40F K40COV PT PT.L35 K40W.Flt RGC.K40B.Curve

/-- **every cube root of every chart is near a case of the list, or the region is empty** -/
def CovL (b2 b3 : Bool) (D : Dsk) (ξ η s : ℝ) (cs : List Cas) : Prop :=
  ∀ w2 w3 : ℂ, 0 < ξ → 0 < η → Rows (ξ ^ 2) (η ^ 2) b2 b3 s w2 w3 → D.In w2 → ∀ (c : Fin 6) (L : ℂ), L ^ 3 * wJ c w2 w3 = -wP c w2 w3 →
    (∃ a ∈ cs, a.c = c ∧ ‖L - lcV a.l1 a.l2‖ ≤ ‖L‖ / 16) ∨ ∀ u κ r : ℂ, ¬ Reg c w2 w3 L u κ r

/-- the cases of a chart -/
def fil (c : Fin 6) : List Cas → List Cas
  | [] => []
  | a :: l => bif Nat.beq a.c.val c.val then a :: fil c l else fil c l

theorem fil_mem {c : Fin 6} : ∀ {l : List Cas} {a : Cas}, a ∈ fil c l → a ∈ l ∧ a.c = c := by
  intro l
  induction l with
  | nil => intro a h; exact absurd h (by simp [fil])
  | cons b l ih =>
    intro a h
    simp only [fil] at h
    cases hb : Nat.beq b.c.val c.val with
    | true =>
      rw [hb, Bool.cond_true] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨List.mem_cons_self, Fin.ext (Nat.eq_of_beq_eq_true hb)⟩
      · exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩
    | false =>
      rw [hb, Bool.cond_false] at h
      exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩

/-- three cases -/
def cov3L (g : FR) : List Cas → Bool
  | [a, b, d] => covC g a b d
  | _ => false

/-- one chart: empty, or its three cases cover -/
def chkC (w w3 : FR) (cs : List Cas) (c : Fin 6) (K : Option Bool) : Option Bool :=
  fcF (oJ c oneF w w3) fun wj => fcF (oP c oneF w w3) fun wp => invF wj fun iJ => subF zeF wp fun np => mulF np iJ fun g => onlyIf (big2 g || cov3L g (fil c cs)) K

theorem chkC_ok {w w3 : FR} {cs : List Cas} {c : Fin 6} {K : Option Bool} {r : Bool} (h : chkC w w3 cs c K = some r) : K = some r ∧
    ∀ {P : Type} (μ : P → ℕ → ℂ), (∀ p, Mo L35.y (μ p)) → ∀ f2 f3 : P → ℂ, HolF μ w f2 → HolF μ w3 f3 → ∀ p (L : ℂ), L ^ 3 * wJ c (f2 p) (f3 p) = -wP c (f2 p) (f3 p) →
      (∃ a ∈ cs, a.c = c ∧ ‖L - lcV a.l1 a.l2‖ ≤ ‖L‖ / 16) ∨ ∀ u κ r : ℂ, ¬ Reg c (f2 p) (f3 p) L u κ r := by
  unfold chkC at h
  rw [fcF_eq, fcF_eq] at h
  obtain ⟨wj, hwj⟩ : ∃ z, z = oJ c oneF w w3 := ⟨_, rfl⟩
  obtain ⟨wp, hwp⟩ : ∃ z, z = oP c oneF w w3 := ⟨_, rfl⟩
  rw [← hwj, ← hwp] at h
  obtain ⟨iJ, h, H1⟩ := invF_ok h
  obtain ⟨np, h, H2⟩ := subF_ok h
  obtain ⟨g, h, H3⟩ := mulF_ok h
  obtain ⟨c1, h⟩ := onlyIf_ok h
  refine ⟨h, fun μ hμ f2 f3 h2 h3 p L hL => ?_⟩
  have o1 := oneF_ok hμ
  have sj := oJ_hol c o1 h2 h3
  have sp := oP_hol c o1 h2 h3
  rw [← hwj] at sj
  rw [← hwp] at sp
  obtain ⟨n1, t1⟩ := H1 μ hμ _ sj
  have t2 := H3 μ hμ _ _ (H2 μ hμ _ _ (zeF_ok hμ) sp) t1
  have eL : L ^ 3 = (0 - oP c 1 (f2 p) (f3 p)) * (oJ c 1 (f2 p) (f3 p))⁻¹ := by
    rw [oJ_w, oP_w] at hL
    have := n1 p
    field_simp
    rw [hL]; ring
  rcases Bool.or_eq_true_iff.mp c1 with c1 | c1
  · refine Or.inr fun u κ r => emp_reg ?_
    rw [eL]; exact big2_ok hμ t2 c1 p
  · refine Or.inl ?_
    obtain ⟨l, hl⟩ : ∃ l, l = fil c cs := ⟨_, rfl⟩
    rw [← hl] at c1
    have mem : ∀ a ∈ l, a ∈ cs ∧ a.c = c := fun a ha => fil_mem (by rw [← hl]; exact ha)
    match l, c1, mem with
    | [a, b, d], c1, mem =>
      rcases covC_ok hμ t2 c1 p eL with k | k | k
      · exact ⟨a, (mem a (by simp)).1, (mem a (by simp)).2, k⟩
      · exact ⟨b, (mem b (by simp)).1, (mem b (by simp)).2, k⟩
      · exact ⟨d, (mem d (by simp)).1, (mem d (by simp)).2, k⟩

/-- **the check of all charts for a part of a cell** -/
def covP (b2 b3 : Bool) (wf : MBox → (FR → Option Bool) → Option Bool) (cs : List Cas) (n i j k : ℕ) : Bool :=
  match wf ⟨n, i, n, j, n, k⟩ fun w => coF n k tF3 fun s => rowF b2 b3 s w fun w3 => chkC w w3 cs 0 (chkC w w3 cs 1 (chkC w w3 cs 2 (chkC w w3 cs 3 (chkC w w3 cs 4 (chkC w w3 cs 5 (some true)))))) with
  | none => false
  | some b => b

theorem covP_ok {b2 b3 : Bool} {D : Dsk} {wf : MBox → (FR → Option Bool) → Option Bool} (hwf : WfOk b2 b3 D wf) {cs : List Cas} {n i j k : ℕ} (h : covP b2 b3 wf cs n i j k = true)
    {ξ η s : ℝ} (a0 : (i : ℝ) / 2 ^ n ≤ ξ) (a1 : ξ ≤ (i + 1 : ℝ) / 2 ^ n) (b0 : (j : ℝ) / 2 ^ n ≤ η) (b1 : η ≤ (j + 1 : ℝ) / 2 ^ n) (c0 : (k : ℝ) / 2 ^ n ≤ s) (c1 : s ≤ (k + 1 : ℝ) / 2 ^ n) :
    CovL b2 b3 D ξ η s cs := by
  intro w2 w3 hξ hη hw hD c L hL
  have p2 : (0 : ℝ) < 2 ^ n := by positivity
  have hB : (⟨n, i, n, j, n, k⟩ : MBox).Mem ξ η s :=
    ⟨⟨(div_le_iff₀ p2).mp a0, (le_div_iff₀ p2).mp a1⟩, ⟨(div_le_iff₀ p2).mp b0, (le_div_iff₀ p2).mp b1⟩, ⟨(div_le_iff₀ p2).mp c0, (le_div_iff₀ p2).mp c1⟩⟩
  obtain ⟨p0, -, e1, e2, e3⟩ := MBox.pnt hB (z := 0) (by simp)
  unfold covP at h
  split at h
  · exact absurd h Bool.false_ne_true
  rename_i b hb
  obtain ⟨W, hb, HW⟩ := hwf _ _ _ hb
  obtain ⟨S, hb, HS⟩ := coF_ok hb
  obtain ⟨w3', hb, H3⟩ := rowF_ok hb
  obtain ⟨hb, C0⟩ := chkC_ok hb
  obtain ⟨hb, C1⟩ := chkC_ok hb
  obtain ⟨hb, C2⟩ := chkC_ok hb
  obtain ⟨hb, C3⟩ := chkC_ok hb
  obtain ⟨hb, C4⟩ := chkC_ok hb
  obtain ⟨-, C5⟩ := chkC_ok hb
  -- the point alone
  have eX : (⟨n, i, n, j, n, k⟩ : MBox).X p0 = ξ := e1.symm
  have eY : (⟨n, i, n, j, n, k⟩ : MBox).Y p0 = η := e2.symm
  have eS : co n k p0.t3 = s := e3.symm
  obtain ⟨π, hπ⟩ : ∃ π : Unit → Pnt, π = fun _ => p0 := ⟨_, rfl⟩
  have hμ (u : Unit) : Mo L35.y (π u).mu := (π u).mo
  have hold : HolF (fun u => (π u).mu) W (fun _ => w2) := fun u => by rw [hπ]; exact HW p0 w2 w3 (by rw [show (⟨n, i, n, j, n, k⟩ : MBox).S p0 = s from eS]; exact hw.L) (by rw [eX, eY]; exact hw.C) hD
  have hs := HS _ hμ (fun u => (π u).t3) (tF3_ok π)
  have h3 : HolF (fun u => (π u).mu) w3' (fun _ => w3) := H3 _ hμ (fun u => co n k (π u).t3) (fun _ => w2) (fun _ => w3) hs hold (fun u => by rw [hπ]; show RowL (kapP (co n k p0.t3) ^ 2) _ _ _ _; rw [eS]; exact hw.L)
  fin_cases c
  · exact C0 _ hμ _ _ hold h3 () L hL
  · exact C1 _ hμ _ _ hold h3 () L hL
  · exact C2 _ hμ _ _ hold h3 () L hL
  · exact C3 _ hμ _ _ hold h3 () L hL
  · exact C4 _ hμ _ _ hold h3 () L hL
  · exact C5 _ hμ _ _ hold h3 () L hL

/-- a list of cases is closed if every case is -/
theorem FP_of {b2 b3 : Bool} {D : Dsk} {ξ η s : ℝ} {l : CL} (h : ∀ e ∈ l, FP b2 b3 D ξ η s [e]) : FP b2 b3 D ξ η s l :=
  fun w2 w3 r h1 h2 h3 h4 e he L h5 h6 => h e he w2 w3 r h1 h2 h3 h4 e List.mem_cons_self L h5 h6
theorem FP_one {b2 b3 : Bool} {D : Dsk} {ξ η s : ℝ} {l : CL} (h : FP b2 b3 D ξ η s l) {e : Cas × List Nk} (he : e ∈ l) : FP b2 b3 D ξ η s [e] :=
  fun w2 w3 r h1 h2 h3 h4 e' he' L h5 h6 => by
    rcases List.mem_cons.mp he' with rfl | he'
    · exact h w2 w3 r h1 h2 h3 h4 _ he L h5 h6
    · exact absurd he' (by simp)

/-- **one solution at a point of the parameters: no datum whose `w2` lies in the disc** -/
def ClosedD (b2 b3 : Bool) (D : Dsk) (ξ η s : ℝ) : Prop := ∀ (w2 w3 : ℂ) (r : RedN ℂ), D.In w2 → ¬ WDat (ξ ^ 2) (η ^ 2) s b2 b3 w2 w3 r

/-- **all runs of one solution closed** -/
theorem closed_of_runs {b2 b3 : Bool} {ξ η s : ℝ} (hξ : 0 < ξ) (hη : 0 < η) {D : Dsk} {cs : List Cas} (hC : CovL b2 b3 D ξ η s cs) (hU : ∀ a ∈ cs, FP b2 b3 D ξ η s [(a, rootL)]) : ClosedD b2 b3 D ξ η s := by
  intro w2 w3 r hj W
  have hw := W.rows
  refine no_wdat_of_noU (b2 := b2) (b3 := b3) (x := ξ ^ 2) (y := η ^ 2) (s := s) (by positivity) (by positivity) (fun c => ?_) r W
  have nJ : wJ c w2 w3 ≠ 0 := by
    have := hw.w2_ne; have := hw.w3_ne
    fin_cases c <;> first | assumption | exact one_ne_zero
  obtain ⟨L, hL⟩ := IsAlgClosed.exists_pow_nat_eq (-wP c w2 w3 / wJ c w2 w3) (n := 3) (by norm_num)
  have hL' : L ^ 3 * wJ c w2 w3 = -wP c w2 w3 := by rw [hL]; field_simp
  refine ⟨L, hL', fun m => ?_⟩
  have hm : (om ^ (m : ℕ) * L) ^ 3 * wJ c w2 w3 = -wP c w2 w3 := by
    have e : (om ^ (m : ℕ)) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, om_cube, one_pow]
    rw [mul_pow, e, one_mul]; exact hL'
  refine noU_of_noUQ ?_
  rcases hC w2 w3 hξ hη hw hj c _ hm with ⟨a, ha, hac, hn⟩ | hno
  · subst hac
    exact noU_disc (hU a ha w2 w3 r hξ hη W hj (a, rootL) List.mem_cons_self _ hm hn)
  · exact fun u _ κ r hR _ _ _ _ _ _ => hno u κ r hR

/-- **every solution in one of the discs, every disc closed: `NoW`** -/
theorem noW_of_closed {b2 b3 : Bool} {ξ η s : ℝ} {J : Type} (Dk : J → Dsk) (hD : ∀ w2 w3 : ℂ, Rows (ξ ^ 2) (η ^ 2) b2 b3 s w2 w3 → ∃ j, (Dk j).In w2) (hC : ∀ j, ClosedD b2 b3 (Dk j) ξ η s) :
    NoW b2 b3 (ξ ^ 2) (η ^ 2) s := fun w2 w3 r W => by
  obtain ⟨j, hj⟩ := hD w2 w3 W.rows
  exact hC j w2 w3 r hj W

end K40W

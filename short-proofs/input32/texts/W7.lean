import TAux
import PTMDiffWF_v1
noncomputable section

set_option autoImplicit false

namespace PTM

open Finset

/-! ## Bounds from the row check -/

theorem rho_bound (hMul : HoldsMulSpec) (hNorm : HoldsNormSpec) {n : ℕ} {ly : Lay} {L : SL n}
    {R : Finset (Fin n → ℕ)} (D : DigitFacts ly L R) {P : Set (ℕ → ℂ)} (hP : P ⊆ PD n) (m : ℕ)
    (Yi Fc : List CM) (hYi : Yi.length = m) (hFc : Fc.length = m) (fy ff : ℕ → (ℕ → ℂ) → ℂ)
    (hy : ∀ j < m, Holds L P (Yi.getD j zero) (fy j)) (hf : ∀ j < m, Holds L P (Fc.getD j zero) (ff j))
    (hg1 : (dotM ly Yi Fc).2 = true) (hg2 : (norm ly (dotM ly Yi Fc).1).2 = true) (b : ℕ → ℂ) (hb : b ∈ P) :
    ‖∑ j : Fin m, fy j b * ff j b‖ ≤ (hi (norm ly (dotM ly Yi Fc).1).1 : ℝ) / 2 ^ L.SC := by
  have h := hi_spec (hNorm D (dotM_holds hMul D hP Yi Fc m hYi hFc fy ff hy hf hg1) hg2) hP b hb
  have e : ∑ j : Fin m, fy j b * ff j b = ∑ j ∈ range m, fy j b * ff j b :=
    Fin.sum_univ_eq_sum_range (fun j => fy j b * ff j b) m
  rw [e]
  exact h

theorem delta_holds (hCst : HoldsCstSpec) {n : ℕ} {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)}
    (D : DigitFacts ly L R) (P : Set (ℕ → ℂ)) (i j : ℕ) :
    Holds L P (cond (Nat.beq i j) (PTM.cst (Int.ofNat ly.ONE) 0) zero) (fun _ => if i = j then (1 : ℂ) else 0) := by
  cases hb : Nat.beq i j with
  | false =>
    have hij : i ≠ j := Nat.ne_of_beq_eq_false hb
    have e : (fun _ : ℕ → ℂ => if i = j then (1 : ℂ) else 0) = fun _ => 0 := by
      funext _
      exact ite_eq_right hij
    rw [e]
    exact holds_zero L P
  | true =>
    have hij : i = j := Nat.eq_of_beq_eq_true hb
    have e : (fun _ : ℕ → ℂ => if i = j then (1 : ℂ) else 0) = fun _ => 1 := by
      funext _
      exact ite_eq_left hij
    rw [e]
    have h1 := hCst D P (Int.ofNat ly.ONE) 0
    have e1 : (((Int.ofNat ly.ONE : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * Complex.I) / 2 ^ L.SC = 1 := by
      have h : ((Int.ofNat ly.ONE : ℤ) : ℂ) = 2 ^ L.SC := by
        rw [Int.ofNat_eq_natCast, D.hONE]
        norm_num
      rw [h, Int.cast_zero, zero_mul, add_zero]
      exact div_self (pow_ne_zero _ two_ne_zero)
    rw [e1] at h1
    exact h1

theorem B_bound (hMul : HoldsMulSpec) (hNorm : HoldsNormSpec) (hCst : HoldsCstSpec) {n : ℕ} {ly : Lay} {L : SL n}
    {R : Finset (Fin n → ℕ)} (D : DigitFacts ly L R) {P : Set (ℕ → ℂ)} (hP : P ⊆ PD n) (m : ℕ)
    (Yi : List CM) (Jt : List (List CM)) (i j : ℕ) (hYi : Yi.length = m) (hJt : Jt.length = m)
    (fy fj : ℕ → (ℕ → ℂ) → ℂ) (hy : ∀ k < m, Holds L P (Yi.getD k zero) (fy k))
    (hf : ∀ k < m, Holds L P ((colOf Jt j).getD k zero) (fj k))
    (hg1 : (dotM ly Yi (colOf Jt j)).2 = true) (hg2 : (bMod ly Jt Yi i j).2 = true) (b : ℕ → ℂ) (hb : b ∈ P) :
    ‖(if i = j then (1 : ℂ) else 0) - ∑ k : Fin m, fy k b * fj k b‖ ≤
      (hi (bMod ly Jt Yi i j).1 : ℝ) / 2 ^ L.SC := by
  have h := hi_spec (hNorm D (holds_sub (delta_holds hCst D P i j)
    (dotM_holds hMul D hP Yi (colOf Jt j) m hYi (by rw [colOf_length]; exact hJt) fy fj hy hf hg1)) hg2) hP b hb
  have e : ∑ k : Fin m, fy k b * fj k b = ∑ k ∈ range m, fy k b * fj k b :=
    Fin.sum_univ_eq_sum_range (fun k => fy k b * fj k b) m
  rw [e]
  exact h

/-- the Krawczyk inequality of one row, in real units -/
theorem rowCheck_real {n : ℕ} {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)} (D : DigitFacts ly L R)
    (Fc : List CM) (Jt : List (List CM)) (rad : List ℕ) (Yi : List CM) (i m : ℕ) (hrad : rad.length = m)
    (h : rowCheck ly Fc Jt rad Yi i = true) :
    (hi (norm ly (dotM ly Yi Fc).1).1 : ℝ) / 2 ^ L.SC +
        ∑ j : Fin m, (hi (bMod ly Jt Yi i j).1 : ℝ) / 2 ^ L.SC * ((rad.getD j 0 : ℝ) / 2 ^ L.SC) <
      (rad.getD i 0 : ℝ) / 2 ^ L.SC := by
  obtain ⟨-, -, -, h4⟩ := rowCheck_spec ly Fc Jt rad Yi i h
  rw [hrad, D.hONE] at h4
  exact kraw_arith L.SC m (hi (norm ly (dotM ly Yi Fc).1).1) (rad.getD i 0) (fun j => hi (bMod ly Jt Yi i j).1)
    (fun j => rad.getD j 0) h4

theorem rad_pos (SC : ℕ) (rad : List ℕ) (m : ℕ) (hrad : rad.length = m) (hradpos : ∀ r ∈ rad, 0 < r)
    (i : Fin m) : (0 : ℝ) < (rad.getD i 0 : ℝ) / 2 ^ SC := by
  have hi' : (i : ℕ) < rad.length := by rw [hrad]; exact i.isLt
  have h1 : 0 < rad.getD i 0 := by
    rw [List.getD_eq_getElem _ _ hi']
    exact hradpos _ (List.getElem_mem hi')
  exact div_pos (by exact_mod_cast h1) (by positivity)

/-! ## Fibre lists -/

/-- models that hold the coordinates of a fibre point hold the entries of its list -/
theorem holds_getD_ofFn {n : ℕ} {L : SL n} {P : Set (ℕ → ℂ)} (m : ℕ) (Ms : List CM) (hlen : Ms.length = m)
    (g : (ℕ → ℂ) → Fin m → ℂ) (h : ∀ j : Fin m, Holds L P (Ms.getD j zero) (fun b => g b j)) :
    ∀ j, Holds L P (Ms.getD j zero) (fun b => (List.ofFn (g b)).getD j 0) := by
  intro j
  by_cases hj : j < m
  · have e : (fun b => (List.ofFn (g b)).getD j 0) = fun b => g b ⟨j, hj⟩ := by
      funext b
      rw [getD_ofFn_lt _ hj]
    rw [e]
    exact h ⟨j, hj⟩
  · have e : (fun b => (List.ofFn (g b)).getD j 0) = fun _ => 0 := by
      funext b
      rw [getD_ofFn_ge _ (not_lt.mp hj)]
    rw [e, List.getD_eq_default _ _ (by rw [hlen]; exact not_lt.mp hj)]
    exact holds_zero L P

/-! ## The Jacobian as a continuous linear map -/

theorem one_apply_val {m : ℕ} (i j : Fin m) :
    (1 : Matrix (Fin m) (Fin m) ℂ) i j = if (i : ℕ) = (j : ℕ) then (1 : ℂ) else 0 := by
  rw [Matrix.one_apply]
  by_cases h : i = j
  · have h' : (i : ℕ) = (j : ℕ) := congrArg Fin.val h
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : ¬ (i : ℕ) = (j : ℕ) := fun h' => h (Fin.ext h')
    rw [ite_eq_right h, ite_eq_right h']

/-- the action of a matrix, as the derivative produced by `hasFDerivAt_pi` -/
noncomputable def jacL {m : ℕ} (J : Matrix (Fin m) (Fin m) ℂ) : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) :=
  ContinuousLinearMap.pi (fun i => ∑ j : Fin m, J i j • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j)

theorem jacL_apply {m : ℕ} (J : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → ℂ) : jacL J v = J.mulVec v := by
  funext i
  simp [jacL, Matrix.mulVec, dotProduct]

theorem hasFDerivAt_jacL {m : ℕ} (f : (Fin m → ℂ) → Fin m → ℂ) (J : Matrix (Fin m) (Fin m) ℂ) (z : Fin m → ℂ)
    (h : ∀ i : Fin m, HasFDerivAt (fun z' : Fin m → ℂ => f z' i)
      (∑ j : Fin m, J i j • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j) z) :
    HasFDerivAt f (jacL J) z :=
  hasFDerivAt_pi.mpr h

/-! ## Krawczyk for fibre lists -/

/-- `RouteD.krawczyk_tube` with the fibre point as a list, the system and the Jacobian given entry by entry, and
radii `rr j` -/
theorem kraw_lists {m : ℕ} {P : Set (ℕ → ℂ)} (G : (ℕ → ℂ) → List ℂ → ℕ → ℂ) (c : (ℕ → ℂ) → Fin m → ℂ)
    (rr : ℕ → ℝ) (ρ : Fin m → ℝ) (Y : (ℕ → ℂ) → Matrix (Fin m) (Fin m) ℂ)
    (J : (ℕ → ℂ) → (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin m) (Fin m) ℝ)
    (hr : ∀ i : Fin m, 0 < rr i)
    (hF : ∀ b ∈ P, ∀ z ∈ RouteD.discs (c b) (fun j : Fin m => rr j), ∀ i : Fin m,
      HasFDerivAt (fun z' : Fin m → ℂ => G b (List.ofFn z') i)
        (∑ j : Fin m, J b z i j • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j) z)
    (hB : ∀ b ∈ P, ∀ z ∈ RouteD.discs (c b) (fun j : Fin m => rr j), ∀ i j : Fin m,
      ‖(if (i : ℕ) = (j : ℕ) then (1 : ℂ) else 0) - ∑ k : Fin m, Y b i k * J b z k j‖ ≤ B i j)
    (hρ : ∀ b ∈ P, ∀ i : Fin m, ‖∑ j : Fin m, Y b i j * G b (List.ofFn (c b)) j‖ ≤ ρ i)
    (hK : ∀ i : Fin m, ρ i + ∑ j : Fin m, B i j * rr j < rr i) :
    ∀ b ∈ P, ∃! z : List ℂ, z.length = m ∧
      (∀ j < m, ‖z.getD j 0 - (List.ofFn (c b)).getD j 0‖ ≤ rr j) ∧ ∀ i < m, G b z i = 0 := by
  have hFd : ∀ b ∈ P, ∀ z ∈ RouteD.discs (c b) (fun j : Fin m => rr j),
      HasFDerivAt (fun (z' : Fin m → ℂ) (i : Fin m) => G b (List.ofFn z') i) (jacL (J b z)) z :=
    fun b hb z hz => hasFDerivAt_jacL _ (J b z) z (fun i => hF b hb z hz i)
  have hJ : ∀ b ∈ P, ∀ z ∈ RouteD.discs (c b) (fun j : Fin m => rr j), ∀ (v : Fin m → ℂ) (i : Fin m),
      ‖v i - ((Y b).mulVec (jacL (J b z) v)) i‖ ≤ ∑ j, B i j * ‖v j‖ := by
    intro b hb
    refine RouteD.hJ_of_matrix (J := J b) (fun z _ v => jacL_apply _ v) (fun z hz i j => ?_)
    rw [Matrix.sub_apply, Matrix.mul_apply, one_apply_val]
    exact hB b hb z hz i j
  have hρ' : ∀ b ∈ P, ∀ i : Fin m,
      ‖((Y b).mulVec (fun i : Fin m => G b (List.ofFn (c b)) i)) i‖ ≤ ρ i := by
    intro b hb i
    simp only [Matrix.mulVec, dotProduct]
    exact hρ b hb i
  have key := RouteD.krawczyk_tube (𝕜 := ℂ) (Box := P)
    (F := fun b (z : Fin m → ℂ) (i : Fin m) => G b (List.ofFn z) i) (F' := fun b z => jacL (J b z))
    (c := c) (r := fun j : Fin m => rr j) (ρ := ρ) (Y := Y) (B := B) hr hFd hJ hρ' hK
  intro b hb
  obtain ⟨z, ⟨hzX, hFz⟩, huniq⟩ := key b hb
  refine ⟨List.ofFn z, ⟨by rw [List.length_ofFn], ?_, ?_⟩, ?_⟩
  · intro j hj
    rw [getD_ofFn_lt z hj, getD_ofFn_lt _ hj]
    exact hzX ⟨j, hj⟩
  · intro i hi
    exact congrFun hFz ⟨i, hi⟩
  · rintro l ⟨hl, hlX, hlF⟩
    have e := ofFn_getD l hl
    have h1 : (fun i : Fin m => l.getD i 0) = z := by
      apply huniq
      refine ⟨?_, ?_⟩
      · intro j
        have h := hlX j j.isLt
        rw [getD_ofFn_lt _ j.isLt] at h
        exact h
      · funext i
        have h := hlF i i.isLt
        show G b (List.ofFn (fun i : Fin m => l.getD i 0)) i = 0
        rw [e]
        exact h
    rw [← e, h1]

/-! ## S7 at the centre and over the tube -/

/-- the bound `rho` of one row: S7 on the function program at the centre polynomials -/
theorem rho_all (hMul : HoldsMulSpec) (hNorm : HoldsNormSpec) (hEval : EvalPSoundSpec) {n : ℕ} {ly : Lay}
    {L : SL n} {R : Finset (Fin n → ℕ)} (D : DigitFacts ly L R) {P : Set (ℕ → ℂ)} (hP : P ⊆ PD n)
    (Fp : List Node) (Fo : List ℕ) (m : ℕ) (cen pins seeds : List CM) (pinsF : (ℕ → ℂ) → List ℂ)
    (hWF : ProgWF n Fp) (hpins : ∀ k, Holds L P (pins.getD k zero) (fun b => (pinsF b).getD k 0))
    (hFo : Fo.length = m) (hcenlen : cen.length = m) (cf : ℕ → (ℕ → ℂ) → ℂ)
    (hcf : ∀ j, Holds L P (cen.getD j zero) (cf j))
    (hseedH : ∀ r, ∃ ρ : (ℕ → ℂ) → ℂ, Holds L P (seeds.getD r zero) ρ)
    (hrF : (evalP ly Fp cen pins seeds).2 = true) (Fc : List CM)
    (hFc : Fc = Fo.map (nodeAt (evalP ly Fp cen pins seeds).1))
    (Yi : List CM) (hYi : Yi.length = m) (fy : ℕ → (ℕ → ℂ) → ℂ) (hy : ∀ k, Holds L P (Yi.getD k zero) (fy k))
    (hg1 : (dotM ly Yi Fc).2 = true) (hg2 : (norm ly (dotM ly Yi Fc).1).2 = true) (b : ℕ → ℂ) (hb : b ∈ P) :
    ‖∑ j : Fin m, fy j b * sysF L.SC Fp Fo pinsF b (List.ofFn (fun j : Fin m => cf j b)) j‖ ≤
      (hi (norm ly (dotM ly Yi Fc).1).1 : ℝ) / 2 ^ L.SC := by
  subst hFc
  have hcenF := holds_getD_ofFn (L := L) (P := P) m cen hcenlen (fun b (j : Fin m) => cf j b) (fun j => hcf j)
  obtain ⟨hFmod, -⟩ := hEval D hP Fp hWF cen pins seeds (fun b => List.ofFn (fun j : Fin m => cf j b)) pinsF
    hcenF hpins hseedH hrF
  exact rho_bound hMul hNorm D hP m Yi _ hYi (by rw [List.length_map]; exact hFo) fy
    (fun j b => sysF L.SC Fp Fo pinsF b (List.ofFn (fun j : Fin m => cf j b)) j) (fun j _ => hy j)
    (fun j hj => by
      rw [getD_map_nodeAt _ _ (by rw [hFo]; exact hj)]
      exact hFmod _) hg1 hg2 b hb

/-- S7 on the Jacobian program over the tube. At a base point `b0` and a fibre point `z0` of the tube, the shifted
fibre functions `b ↦ cen b + (z0 - cen b0)` hold the widened centre models on all of `P`. So every reciprocal of `Jp`
is defined at `(b0, z0)`, and every node model holds a function whose value at `b0` is the node value at `(b0, z0)`. -/
theorem evalJ_tube (hEval : EvalPSoundSpec) {n : ℕ} {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)}
    (D : DigitFacts ly L R) {P : Set (ℕ → ℂ)} (hP : P ⊆ PD n) (Jp : List Node) (m : ℕ) (cen : List CM)
    (rad : List ℕ) (pins seeds : List CM) (pinsF : (ℕ → ℂ) → List ℂ) (hWFJ : ProgWF n Jp)
    (hpins : ∀ k, Holds L P (pins.getD k zero) (fun b => (pinsF b).getD k 0))
    (hrad : rad.length = m) (hcenlen : cen.length = m)
    (cf : ℕ → (ℕ → ℂ) → ℂ) (hcf : ∀ j, Holds L P (cen.getD j zero) (cf j))
    (hseedH : ∀ r, ∃ ρ : (ℕ → ℂ) → ℂ, Holds L P (seeds.getD r zero) ρ)
    (hrJ : (evalP ly Jp (List.zipWith adde cen rad) pins seeds).2 = true)
    (b0 : ℕ → ℂ) (hb0 : b0 ∈ P) (z0 : Fin m → ℂ)
    (hz0 : ∀ j : Fin m, ‖z0 j - cf j b0‖ ≤ (rad.getD j 0 : ℝ) / 2 ^ L.SC) :
    RcpNZ L.SC b0 (List.ofFn z0) (pinsF b0) Jp ∧
      ∃ g : ℕ → (ℕ → ℂ) → ℂ,
        (∀ k, Holds L P (nodeAt (evalP ly Jp (List.zipWith adde cen rad) pins seeds).1 k) (g k)) ∧
          ∀ k, g k b0 = semAt L.SC b0 (List.ofFn z0) (pinsF b0) Jp k := by
  have hZ := holds_getD_ofFn (L := L) (P := P) m (List.zipWith adde cen rad)
    (by rw [List.length_zipWith, hcenlen, hrad, Nat.min_self])
    (fun b (j : Fin m) => cf j b + (z0 j - cf j b0))
    (fun j => by
      rw [getD_zipWith_adde cen rad (by rw [hcenlen]; exact j.isLt) (by rw [hrad]; exact j.isLt)]
      exact holds_adde (hcf j) _ _ (hz0 j))
  obtain ⟨hJmod, hJnz⟩ := hEval D hP Jp hWFJ (List.zipWith adde cen rad) pins seeds
    (fun b => List.ofFn (fun j : Fin m => cf j b + (z0 j - cf j b0))) pinsF hZ hpins hseedH hrJ
  have hZ0 : List.ofFn (fun j : Fin m => cf j b0 + (z0 j - cf j b0)) = List.ofFn z0 := by
    congr 1
    funext j
    ring
  refine ⟨?_, fun k b => semAt L.SC b (List.ofFn (fun j : Fin m => cf j b + (z0 j - cf j b0))) (pinsF b) Jp k,
    hJmod, fun k => ?_⟩
  · have h := hJnz b0 hb0
    rw [hZ0] at h
    exact h
  · show semAt L.SC b0 (List.ofFn (fun j : Fin m => cf j b0 + (z0 j - cf j b0))) (pinsF b0) Jp k = _
    rw [hZ0]

/-- the entry `B i j` of the Jacobian enclosure, at a base point `b0` and a fibre point `z0` of the tube -/
theorem jac_all (hMul : HoldsMulSpec) (hNorm : HoldsNormSpec) (hCst : HoldsCstSpec) (hEval : EvalPSoundSpec)
    {n : ℕ} {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)} (D : DigitFacts ly L R) {P : Set (ℕ → ℂ)}
    (hP : P ⊆ PD n) (Jp : List Node) (Jo : List (List ℕ)) (m : ℕ) (cen : List CM) (rad : List ℕ)
    (pins seeds : List CM) (pinsF : (ℕ → ℂ) → List ℂ) (hWFJ : ProgWF n Jp)
    (hpins : ∀ k, Holds L P (pins.getD k zero) (fun b => (pinsF b).getD k 0))
    (hJo : Jo.length = m) (hrad : rad.length = m) (hcenlen : cen.length = m) (hJorow : ∀ r ∈ Jo, r.length = m)
    (cf : ℕ → (ℕ → ℂ) → ℂ) (hcf : ∀ j, Holds L P (cen.getD j zero) (cf j))
    (hseedH : ∀ r, ∃ ρ : (ℕ → ℂ) → ℂ, Holds L P (seeds.getD r zero) ρ)
    (hrJ : (evalP ly Jp (List.zipWith adde cen rad) pins seeds).2 = true) (Jt : List (List CM))
    (hJt : Jt = Jo.map (fun row => row.map (nodeAt (evalP ly Jp (List.zipWith adde cen rad) pins seeds).1)))
    (b0 : ℕ → ℂ) (hb0 : b0 ∈ P) (z0 : Fin m → ℂ)
    (hz0 : ∀ j : Fin m, ‖z0 j - cf j b0‖ ≤ (rad.getD j 0 : ℝ) / 2 ^ L.SC)
    (Yi : List CM) (hYi : Yi.length = m) (fy : ℕ → (ℕ → ℂ) → ℂ) (hy : ∀ k, Holds L P (Yi.getD k zero) (fy k))
    (i j : Fin m) (hg1 : (dotM ly Yi (colOf Jt j)).2 = true) (hg2 : (bMod ly Jt Yi i j).2 = true) :
    ‖(if (i : ℕ) = (j : ℕ) then (1 : ℂ) else 0) -
        ∑ k : Fin m, fy k b0 * semAt L.SC b0 (List.ofFn z0) (pinsF b0) Jp ((Jo.getD k []).getD j 0)‖ ≤
      (hi (bMod ly Jt Yi i j).1 : ℝ) / 2 ^ L.SC := by
  obtain ⟨-, g, hg, hgv⟩ := evalJ_tube hEval D hP Jp m cen rad pins seeds pinsF hWFJ hpins hrad hcenlen cf hcf
    hseedH hrJ b0 hb0 z0 hz0
  have hJtlen : Jt.length = m := by rw [hJt, List.length_map]; exact hJo
  have hcol : ∀ k < m, Holds L P ((colOf Jt j).getD k zero) (g ((Jo.getD k []).getD j 0)) := by
    intro k hk
    have hk' : k < Jo.length := by rw [hJo]; exact hk
    have hrowlen : (Jo.getD k []).length = m := by
      rw [List.getD_eq_getElem _ _ hk']
      exact hJorow _ (List.getElem_mem hk')
    rw [hJt, colOf_getD _ Jo hk' (by rw [hrowlen]; exact j.isLt)]
    exact hg _
  have h := B_bound hMul hNorm hCst D hP m Yi Jt i j hYi hJtlen fy (fun k => g ((Jo.getD k []).getD j 0))
    (fun k _ => hy k) hcol hg1 hg2 b0 hb0
  have e : ∑ k : Fin m, fy k b0 * semAt L.SC b0 (List.ofFn z0) (pinsF b0) Jp ((Jo.getD k []).getD j 0) =
      ∑ k : Fin m, fy k b0 * g ((Jo.getD k []).getD j 0) b0 :=
    Finset.sum_congr rfl (fun k _ => by rw [hgv])
  rw [e]
  exact h

/-! ## The tube theorem for abstract data models -/

theorem tube_inner (hMul : HoldsMulSpec) (hNorm : HoldsNormSpec) (hCst : HoldsCstSpec) (hEval : EvalPSoundSpec)
    {n : ℕ} {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)} (D : DigitFacts ly L R) {P : Set (ℕ → ℂ)}
    (hP : P ⊆ PD n) (Fp : List Node) (Fo : List ℕ) (Jp : List Node) (Jo : List (List ℕ)) (m : ℕ) (cen : List CM)
    (rad : List ℕ) (Yr : ℕ → List CM) (pins seeds : List CM) (pinsF : (ℕ → ℂ) → List ℂ)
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
    (hrows : ∀ i < m, rowCheck ly Fc Jt rad (Yr i) i = true)
    (hJac : ∀ b ∈ P, ∀ z : Fin m → ℂ, RcpNZ L.SC b (List.ofFn z) (pinsF b) Jp → ∀ i : Fin m,
      HasFDerivAt (fun z' : Fin m → ℂ => semAt L.SC b (List.ofFn z') (pinsF b) Fp (Fo.getD i 0))
        (∑ j : Fin m, semAt L.SC b (List.ofFn z) (pinsF b) Jp ((Jo.getD i []).getD j 0) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j) z) :
    TubeZero L.SC P (sysF L.SC Fp Fo pinsF) m (fun b => List.ofFn (fun j : Fin m => cf j b)) rad := by
  refine kraw_lists (m := m) (P := P) (sysF L.SC Fp Fo pinsF) (fun b j => cf j b)
    (fun j => (rad.getD j 0 : ℝ) / 2 ^ L.SC)
    (fun i => (hi (norm ly (dotM ly (Yr i) Fc).1).1 : ℝ) / 2 ^ L.SC) (fun b i j => yf i j b)
    (fun b z i j => semAt L.SC b (List.ofFn z) (pinsF b) Jp ((Jo.getD i []).getD j 0))
    (fun i j => (hi (bMod ly Jt (Yr i) i j).1 : ℝ) / 2 ^ L.SC)
    (fun i => rad_pos L.SC rad m hrad hradpos i) ?_ ?_ ?_ ?_
  · intro b hb z hz i
    exact hJac b hb z (evalJ_tube hEval D hP Jp m cen rad pins seeds pinsF hWFJ hpins hrad hcenlen cf hcf hseedH
      hrJ b hb z (fun j => hz j)).1 i
  · intro b hb z hz i j
    obtain ⟨-, -, h3, -⟩ := rowCheck_spec ly Fc Jt rad (Yr i) i (hrows i i.isLt)
    obtain ⟨hg1, hg2⟩ := h3 j (by rw [hrad]; exact j.isLt)
    exact jac_all hMul hNorm hCst hEval D hP Jp Jo m cen rad pins seeds pinsF hWFJ hpins hJo hrad hcenlen hJorow
      cf hcf hseedH hrJ Jt hJt b hb z (fun j => hz j) (Yr i) (hYlen i i.isLt) (yf i) (hyf i) i j hg1 hg2
  · intro b hb i
    obtain ⟨hg1, hg2, -, -⟩ := rowCheck_spec ly Fc Jt rad (Yr i) i (hrows i i.isLt)
    exact rho_all hMul hNorm hEval D hP Fp Fo m cen pins seeds pinsF hWF hpins hFo hcenlen cf hcf hseedH hrF
      Fc hFc (Yr i) (hYlen i i.isLt) (yf i) (hyf i) hg1 hg2 b hb
  · intro i
    exact rowCheck_real D Fc Jt rad (Yr i) i m hrad (hrows i i.isLt)

/-- The tube theorem for any Jacobian program `(Jp, Jo)` whose entries are the fibre partial derivatives of the outputs
of `Fp` wherever the reciprocals of `Jp` are defined. -/
theorem tube_core (hMul : HoldsMulSpec) (hNorm : HoldsNormSpec) (hMk : HoldsMkSpec) (hCst : HoldsCstSpec)
    (hEval : EvalPSoundSpec) {n : ℕ} {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)} (D : DigitFacts ly L R)
    {P : Set (ℕ → ℂ)} (hP : P ⊆ PD n)
    (Fp : List Node) (Fo : List ℕ) (Jp : List Node) (Jo : List (List ℕ)) (cenD : List (Int × Int)) (rad : List ℕ)
    (YD : List (List (Int × Int))) (pins : List CM) (seedD : List (Int × Int)) (pinsF : (ℕ → ℂ) → List ℂ)
    (hWF : ProgWF n Fp) (hWFJ : ProgWF n Jp)
    (hpins : ∀ k, Holds L P (pins.getD k zero) (fun b => (pinsF b).getD k 0))
    (hJac : ∀ b ∈ P, ∀ z : Fin cenD.length → ℂ, RcpNZ L.SC b (List.ofFn z) (pinsF b) Jp →
      ∀ i : Fin cenD.length,
      HasFDerivAt (fun z' : Fin cenD.length → ℂ => semAt L.SC b (List.ofFn z') (pinsF b) Fp (Fo.getD i 0))
        (∑ j : Fin cenD.length, semAt L.SC b (List.ofFn z) (pinsF b) Jp ((Jo.getD i []).getD j 0) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin cenD.length => ℂ) j) z)
    (hchk : tubeCheck ly Fp Fo Jp Jo cenD rad YD pins seedD = true) :
    ∃ cenF : (ℕ → ℂ) → List ℂ,
      (∀ j, Holds L P ((mkAll ly cenD).1.getD j zero) (fun b => (cenF b).getD j 0)) ∧
      TubeZero L.SC P (sysF L.SC Fp Fo pinsF) cenD.length cenF rad := by
  obtain ⟨hshape, hcen, hseeds, hYok, hrF, hrJ, hrows⟩ :=
    (tubeCheck_iff ly Fp Fo Jp Jo cenD rad YD pins seedD).mp hchk
  obtain ⟨-, hFo, hJo, hrad, hYD, hJorow, hYDrow, hradpos⟩ := (shapeOK_iff _ Fo Jo rad YD).mp hshape
  choose cf hcf using mkAll_holds hMk D P cenD hcen
  have hseedH := mkAll_holds hMk D P seedD hseeds
  choose yf hyf using fun i => mkAll_holds hMk D P (YD.getD i []) (mkAll_ok_getD ly YD hYok i)
  have hcenlen := mkAll_length ly cenD
  have hYlen : ∀ i < cenD.length, (mkAll ly (YD.getD i [])).1.length = cenD.length := by
    intro i hi
    have hi' : i < YD.length := by rw [hYD]; exact hi
    rw [mkAll_length, List.getD_eq_getElem _ _ hi']
    exact hYDrow _ (List.getElem_mem hi')
  refine ⟨fun b => List.ofFn (fun j : Fin cenD.length => cf j b), ?_, ?_⟩
  · exact holds_getD_ofFn cenD.length (mkAll ly cenD).1 hcenlen (fun b (j : Fin cenD.length) => cf j b)
      (fun j => hcf j)
  · exact tube_inner hMul hNorm hCst hEval D hP Fp Fo Jp Jo cenD.length (mkAll ly cenD).1 rad
      (fun i => (mkAll ly (YD.getD i [])).1) pins (mkAll ly seedD).1 pinsF hWF hWFJ hpins hFo hJo hrad hcenlen
      hJorow hradpos cf hcf hseedH yf hYlen hyf hrF hrJ _ rfl _ rfl hrows hJac

/-! ## T1 -/

/-- **T1 `tube_sound`.** A passing `tubeCheck` on a function program and its `diffP` Jacobian program gives, at every
base point of `P`, exactly one zero of the fibre system in the closed tube of radii `rad / 2 ^ SC` around the centre
polynomials. -/
theorem tube_sound (hMul : HoldsMulSpec) (hNorm : HoldsNormSpec) (hMk : HoldsMkSpec) (hCst : HoldsCstSpec)
    (hEval : EvalPSoundSpec) (hDiff : DiffPSoundSpec) (hDRcp : DiffPRcpSpec) : TubeSoundOKSpec := by
  intro n ly L R D P hP Fp Fo cenD rad YD pins seedD pinsF hWF hFoR hpins hchk
  have hFo : Fo.length = cenD.length :=
    ((shapeOK_iff _ Fo _ rad YD).mp ((tubeCheck_iff ly Fp Fo _ _ cenD rad YD pins seedD).mp hchk).1).2.1
  have hone : ((Int.ofNat ly.ONE : ℤ) : ℂ) = 2 ^ L.SC := by
    rw [Int.ofNat_eq_natCast, D.hONE]
    norm_num
  refine tube_core hMul hNorm hMk hCst hEval D hP Fp Fo _ _ cenD rad YD pins seedD pinsF hWF
    (diffPWFSpec _ _ _ _ hWF) hpins ?_ hchk
  intro b hb z hnz i
  have hk : Fo.getD i 0 < Fp.length := by
    have hi' : (i : ℕ) < Fo.length := by rw [hFo]; exact i.isLt
    rw [List.getD_eq_getElem _ _ hi']
    exact hFoR _ (List.getElem_mem hi')
  have h := (hDiff L.SC (Int.ofNat ly.ONE) hone cenD.length Fp b (pinsF b) z
    (hDRcp _ _ _ _ _ _ _ hnz) _ hk).2
  have e : ∀ j : Fin cenD.length,
      ((jacOut (diffP (Int.ofNat ly.ONE) cenD.length Fp).2 Fo cenD.length).getD i []).getD j 0 =
        (((diffP (Int.ofNat ly.ONE) cenD.length Fp).2.getD (Fo.getD i 0) ⟨1, []⟩).d.getD j none).getD 1 :=
    fun j => jacOut_getD _ Fo _ (by rw [hFo]; exact i.isLt) j.isLt
  simp only [e]
  exact h

end PTM

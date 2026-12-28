import PZPB.BoxV1
import PZFP.PairRFK0TubePBV1

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # PZPB.CertV1 (pzHCBh1, 2026-12-22): from the kernel theorem `tube` of a 20-unknown cell to TubeFactsPB of a tube that holds exactly the two zeros

* `tube_clean`: the statement of PK2.XGSingleV1.chart_tube1 (as the emitter writes it) + the chart link give `PZPB.Box.Tube`;
* `pair_tube_bdd`: lbHcornerS1L's `pair_tube` with a bound on the unknowns;
* **`pair_region`**: a set `T` of core points `(ρ, u)` over the mass set `MRp (Mc K pcs)` of chart R with `TubeFactsPB T`, whose `Z10` zeros are exactly the points
  `psiX ρ u = c + h w`, `h ^ 2 = D`, `(c, w, D)` = the solution in the box, and at most two zeros over every mass point.  Standard axioms only. -/

namespace PZPB.Cert

open Set Filter Topology PZPB.Double PZPB.Box PairBoxL MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 PK2 C13P1.XGRegionCV1
open NKTube NKTube.DC NKTube.DC10 GBC127A1.TP P5BTM.RTM

noncomputable section

section

variable (K : PK) (wd : ℕ) (tsP tsL : List (ℕ × ℕ × ℕ)) (pcs : List (List ((ℕ × ℕ × ℕ) × ℤ))) (parSt lamSt cenSt : List (List (ℕ × ℕ))) (radN : List ℕ)
  (body : List Ins) (outB : List ℕ)

theorem gdataVal_nil (ts : List (ℕ × ℕ × ℕ)) (q : ℕ → ℝ) : gdataVal K wd ts [] q = 0 := by
  unfold gdataVal
  rfl

theorem parV2_hi (h3 : pcs.length = 3) (hps : ∀ i, parSt.getD i [] = []) (hls : lamSt = []) (q : ℕ → ℝ) (j : ℕ) :
    parV2 K wd tsP tsL pcs parSt lamSt q (3 + j) = 0 := by
  unfold parV2
  rw [if_neg (by omega)]
  unfold PK2.parV
  split_ifs
  · rw [hps, gdataVal_nil]
  · rw [hls]
    show gdataVal K wd tsL (([] : List (List (ℕ × ℕ))).getD _ []) q = 0
    rw [show (([] : List (List (ℕ × ℕ))).getD (3 + j - pcs.length - parSt.length) []) = [] from rfl, gdataVal_nil]

theorem env_par (h3 : pcs.length = 3) (q : ℕ → ℝ) (y : ℕ → ℂ) (b : ℕ) (hb : b < 3) :
    tenv1 K wd tsP tsL pcs parSt lamSt 20 q y b = pT K pcs q b := by
  unfold tenv1 envOf
  rw [if_pos (by omega)]
  unfold parV2 pT
  rw [if_pos (by omega), if_pos hb]

theorem env_unk (h3 : pcs.length = 3) (hps : ∀ i, parSt.getD i [] = []) (hls : lamSt = []) (q : ℕ → ℝ) (y : ℕ → ℂ) (j : ℕ) (hj : j < 20) :
    Xv1 20 (tenv1 K wd tsP tsL pcs parSt lamSt 20 q y) j = y j := by
  unfold Xv1 tenv1 envOf
  rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), parV2_hi K wd tsP tsL pcs parSt lamSt h3 hps hls q j, zero_add]
  congr 1
  omega

variable {K wd tsP tsL pcs parSt lamSt cenSt radN body outB}

/-- the emitter's statement -/
def KitTube (K : PK) (wd : ℕ) (tsP tsL : List (ℕ × ℕ × ℕ)) (pcs : List (List ((ℕ × ℕ × ℕ) × ℤ))) (parSt lamSt cenSt : List (List (ℕ × ℕ))) (radN : List ℕ)
    (body : List Ins) (outB : List ℕ) : Prop := ∀ q : ℕ → ℝ, ∃ y : ℕ → ℂ,
  (∀ j < 20, inX (progSys (20 + 3) 20 (buildProg1 20 body) (buildOut1 20 outB) (parV2 K wd tsP tsL pcs parSt lamSt q)) (radR K radN) (cenV K wd tsP cenSt q) j (y j)) ∧
  (∀ i < 20, chartRow 20 body outB (Xv1 20 (tenv1 K wd tsP tsL pcs parSt lamSt 20 q y)) (tenv1 K wd tsP tsL pcs parSt lamSt 20 q y) i = 0) ∧
  (∀ y' : ℕ → ℂ, (∀ j < 20, inX (progSys (20 + 3) 20 (buildProg1 20 body) (buildOut1 20 outB) (parV2 K wd tsP tsL pcs parSt lamSt q)) (radR K radN) (cenV K wd tsP cenSt q) j (y' j)) →
    (∀ i < 20, chartRow 20 body outB (Xv1 20 (tenv1 K wd tsP tsL pcs parSt lamSt 20 q y')) (tenv1 K wd tsP tsL pcs parSt lamSt 20 q y') i = 0) → ∀ j < 20, y' j = y j) ∧
  (∀ a < 2 * 20, |zr (progSys (20 + 3) 20 (buildProg1 20 body) (buildOut1 20 outB) (parV2 K wd tsP tsL pcs parSt lamSt q)) y a -
    zr (progSys (20 + 3) 20 (buildProg1 20 body) (buildOut1 20 outB) (parV2 K wd tsP tsL pcs parSt lamSt q)) (cenV K wd tsP cenSt q) a| < radR K radN a)

theorem zr_lo (S : MixHoTM.KG.KSys) (hn : S.n = 20) (z : ℕ → ℂ) (j : ℕ) (hj : j < 20) : zr S z j = (z j).re := by
  unfold zr
  rw [hn, if_pos hj]

theorem zr_hi (S : MixHoTM.KG.KSys) (hn : S.n = 20) (z : ℕ → ℂ) (j : ℕ) : zr S z (20 + j) = (z j).im := by
  unfold zr
  rw [hn, if_neg (by omega), Nat.add_sub_cancel_left]

/-- **the kernel theorem in clean form** -/
theorem tube_clean (J : ℕ) (hwf : wfB (20 + 3) body = true) (h3 : pcs.length = 3) (hps : ∀ i, parSt.getD i [] = []) (hls : lamSt = [])
    (hlink : ∀ (x p : ℕ → ℂ) (i : ℕ), i < 10 → chartRow 20 body outB x p i = (R2 (p 2) (p 0) (p 1) (x 19) (zzJ J x) i).1 ∧
      chartRow 20 body outB x p (10 + i) = (R2 (p 2) (p 0) (p 1) (x 19) (zzJ J x) i).2)
    (ht : KitTube K wd tsP tsL pcs parSt lamSt cenSt radN body outB) : Tube K wd tsP pcs cenSt radN J := by
  intro q
  obtain ⟨y, h1, h2, hu, hs⟩ := ht q
  have hrow : ∀ (z : ℕ → ℂ) (i : ℕ), chartRow 20 body outB (Xv1 20 (tenv1 K wd tsP tsL pcs parSt lamSt 20 q z)) (tenv1 K wd tsP tsL pcs parSt lamSt 20 q z) i =
      chartRow 20 body outB z (pT K pcs q) i := fun z i =>
    chartRow_congr 20 body outB hwf _ _ _ _ (fun a ha => env_unk K wd tsP tsL pcs parSt lamSt h3 hps hls q z a ha)
      (fun b hb => env_par K wd tsP tsL pcs parSt lamSt h3 q z b hb) i
  refine ⟨y, fun j hj => ⟨?_, ?_⟩, fun i hi => ?_, fun y' hy' hz' => ?_⟩
  · have := hs j (by omega)
    rw [zr_lo _ rfl _ _ hj, zr_lo _ rfl _ _ hj] at this
    exact this
  · have := hs (20 + j) (by omega)
    rw [zr_hi _ rfl, zr_hi _ rfl] at this
    exact this
  · obtain ⟨e1, e2⟩ := hlink y (pT K pcs q) i hi
    have a1 := h2 i (by omega)
    have a2 := h2 (10 + i) (by omega)
    rw [hrow] at a1 a2
    exact Prod.ext (e1.symm.trans a1) (e2.symm.trans a2)
  · refine hu y' (fun j hj => hy' j hj) (fun i hi => ?_)
    rw [hrow]
    by_cases h : i < 10
    · rw [(hlink y' (pT K pcs q) i h).1, hz' i h]
    · obtain ⟨m, rfl⟩ : ∃ m, i = 10 + m := ⟨i - 10, by omega⟩
      rw [(hlink y' (pT K pcs q) m (by omega)).2, hz' m (by omega)]

end

/-- `pair_tube` with a bound -/
theorem pair_tube_bdd {P V W : Type*} [TopologicalSpace P] [NormedAddCommGroup V] [NormedSpace ℂ V] [ProperSpace V] [TopologicalSpace W] [T1Space W] [AddCommGroup W]
    [Module ℂ W] [NormalSpace (P × V)] {S : Set P} {F : P → V → W} {E O : P → V → V → ℂ → W} {ℓ : V →L[ℂ] ℂ} {T : Set (P × V × V × ℂ)} (B : PairBox S F E O ℓ T)
    (hF : Continuous fun y : P × V => F y.1 y.2) (C : ℝ) (hC : ∀ y ∈ pairSet S E O ℓ T, ‖y.2‖ ≤ C) :
    ∃ A' : Set (P × V), IsClosed A' ∧ (∀ y ∈ A', y.1 ∈ S ∧ ‖y.2‖ ≤ C + 1) ∧ (∀ y, (y ∈ A' ∧ F y.1 y.2 = 0) ↔ y ∈ pairSet S E O ℓ T) ∧
      (∀ y ∈ A', F y.1 y.2 = 0 → ∀ᶠ y' in 𝓝 y, y'.1 ∈ S → y' ∈ A') := by
  obtain ⟨A, h1, h2, h3, h4, _, _⟩ := pair_tube B hF
  have hn : Continuous fun y : P × V => ‖y.2‖ := continuous_norm.comp continuous_snd
  refine ⟨A ∩ {y | ‖y.2‖ ≤ C + 1}, h1.inter (isClosed_le hn continuous_const), fun y hy => ⟨h2 y hy.1, hy.2⟩, fun y => ⟨fun h => (h3 y).mp ⟨h.1.1, h.2⟩, fun h => ?_⟩, ?_⟩
  · have := (h3 y).mpr h
    exact ⟨⟨this.1, (hC y h).trans (by linarith)⟩, this.2⟩
  · intro y hy h0
    have hy' := hC y ((h3 y).mp ⟨hy.1, h0⟩)
    have o : IsOpen {z : P × V | ‖z.2‖ < C + 1} := isOpen_lt hn continuous_const
    filter_upwards [h4 y hy.1 h0, o.mem_nhds (show ‖y.2‖ < C + 1 by linarith)] with z hz hz' hzS
    exact ⟨hz hzS, le_of_lt hz'⟩

/-- restriction of a sequence to ten entries -/
def res (x : ℕ → ℂ) : Fin 10 → ℂ := fun k => x k

theorem cont_res : Continuous res := continuous_pi fun k => continuous_apply k.val

theorem F0_res (p x : ℕ → ℂ) (i : Fin 10) : F0 p (res x) i = rowPR (p 2) (p 0) (p 1) x i := by
  unfold F0
  refine rowPR_congr _ _ _ _ _ (fun k hk => ?_) i
  unfold toN res
  rw [dif_pos hk]

/-- the thin chart region over a closed set `A'` -/
def RG (A' : Set ((ℕ → ℂ) × (Fin 10 → ℂ))) : Set ((ℕ → ℂ) × (ℕ → ℂ)) := {c | (c.1, res c.2) ∈ A' ∧ ∀ j, 10 ≤ j → c.2 j = 0}

theorem isClosed_RG (A' : Set ((ℕ → ℂ) × (Fin 10 → ℂ))) (h : IsClosed A') : IsClosed (RG A') := by
  have h1 : IsClosed {c : (ℕ → ℂ) × (ℕ → ℂ) | (c.1, res c.2) ∈ A'} := h.preimage (continuous_fst.prodMk (cont_res.comp continuous_snd))
  have h2 : IsClosed {c : (ℕ → ℂ) × (ℕ → ℂ) | ∀ j, 10 ≤ j → c.2 j = 0} := by
    have e : {c : (ℕ → ℂ) × (ℕ → ℂ) | ∀ j, 10 ≤ j → c.2 j = 0} = ⋂ j : ℕ, ⋂ _ : 10 ≤ j, {c | c.2 j = 0} := by
      ext c
      simp only [mem_setOf_eq, mem_iInter]
    rw [e]
    exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq ((continuous_apply j).comp continuous_snd) continuous_const
  exact h1.inter h2

theorem bdd_RG (A' : Set ((ℕ → ℂ) × (Fin 10 → ℂ))) (C : ℝ) (h : ∀ y ∈ A', ‖y.2‖ ≤ C) : Bornology.IsBounded (Prod.snd '' RG A') := by
  refine Bornology.forall_isBounded_image_eval_iff.1 (fun k => ?_)
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := max C 0)).subset ?_
  rintro _ ⟨_, ⟨c, ⟨hc, h0⟩, rfl⟩, rfl⟩
  rw [mem_closedBall_zero_iff]
  by_cases hk : k < 10
  · exact ((norm_le_pi_norm (res c.2) ⟨k, hk⟩).trans (h _ hc)).trans (le_max_left _ _)
  · show ‖c.2 k‖ ≤ _
    rw [h0 k (by omega), norm_zero]
    exact le_max_right _ _

section

variable {K : PK} {wd : ℕ} {tsP : List (ℕ × ℕ × ℕ)} {pcs : List (List ((ℕ × ℕ × ℕ) × ℤ))} {cenSt : List (List (ℕ × ℕ))} {radN : List ℕ} {J : ℕ} {Pinv : (ℕ → ℂ) → ℕ → ℝ}

theorem pairSet_bdd (hJ : J < 10) (hcont : Continuous Pinv) :
    ∃ C : ℝ, ∀ y ∈ pairSet (Mc K pcs) E0 O0 (ell J hJ) (TT K wd tsP pcs cenSt radN J hJ Pinv), ‖y.2‖ ≤ C := by
  obtain ⟨C, h0, hC⟩ := triple_bdd (K := K) (wd := wd) (tsP := tsP) (pcs := pcs) (cenSt := cenSt) (radN := radN) (J := J) hJ hcont
  refine ⟨C + (1 + C) * C, ?_⟩
  rintro ⟨p, z⟩ ⟨_, x, h, hx, _, hh, hz⟩
  obtain ⟨b1, b2, b3⟩ := hC _ hx
  have hh1 : ‖h‖ ≤ 1 + C := by
    have e : ‖h‖ ^ 2 ≤ C := by
      rw [← norm_pow, hh]
      exact b3
    nlinarith [norm_nonneg h]
  have e1 : ‖z‖ ≤ ‖x.1‖ + ‖h‖ * ‖x.2.1‖ := by
    have hz' : z = x.1 + h • x.2.1 := hz
    rw [hz', ← norm_smul]
    exact norm_add_le _ _
  have e2 : ‖h‖ * ‖x.2.1‖ ≤ (1 + C) * C := mul_le_mul hh1 b2 (norm_nonneg _) (by linarith)
  show ‖z‖ ≤ _
  have b1' : ‖x.1‖ ≤ C := b1
  linarith

open PZFP.PairRFK0Core PZFP.PairRFK0TubePB in
/-- **the tube of the pair in core coordinates** -/
theorem pair_region (hJ : J < 10) (hT : Tube K wd tsP pcs cenSt radN J) (hcont : Continuous Pinv)
    (hinv : ∀ q : ℕ → ℝ, (∀ i < 3, |q i| ≤ 1) → ∀ i < 3, Pinv (pT K pcs q) i = q i) :
    ∃ T : Set ((Fin 3 → ℝ) × (Fin 10 → ℂ)), TubeFactsPB T (MRp (Mc K pcs)) ∧
      (∀ x, x ∈ T → Z10 x.1 x.2 → (psiP x.1, res (psiX x.1 x.2)) ∈ pairSet (Mc K pcs) E0 O0 (ell J hJ) (TT K wd tsP pcs cenSt radN J hJ Pinv)) ∧
      (∀ x : (Fin 3 → ℝ) × (Fin 10 → ℂ), x.1 ∈ MRp (Mc K pcs) →
        (psiP x.1, res (psiX x.1 x.2)) ∈ pairSet (Mc K pcs) E0 O0 (ell J hJ) (TT K wd tsP pcs cenSt radN J hJ Pinv) → x ∈ T) := by
  have B := pairBox hJ hT hcont hinv
  obtain ⟨C, hC⟩ := pairSet_bdd (K := K) (wd := wd) (tsP := tsP) (pcs := pcs) (cenSt := cenSt) (radN := radN) hJ hcont
  obtain ⟨A', a1, a2, a3, a4⟩ := pair_tube_bdd B contF0 C hC
  have hrow : ∀ (x p : ℕ → ℂ) (i : ℕ), i < 10 → chartRow PZFPP.ChartRFK0V1.NX PZFPP.ChartRFK0V1.body PZFPP.ChartRFK0V1.outB x p i = rowPR (p 2) (p 0) (p 1) x i := by
    intro x p i hi
    rw [PZFP.PairRFK0Link.chartRow_eq x p i hi]
    unfold PZFP.PairRFK0Link.row
    refine rowPR_congr _ _ _ _ _ (fun k hk => ?_) i
    have : PZFP.PairRFK0Link.scR k = 1 := by interval_cases k <;> rfl
    rw [this, one_mul]
  have hz0 : ∀ c : (ℕ → ℂ) × (ℕ → ℂ), (∀ i < 10, chartRow PZFPP.ChartRFK0V1.NX PZFPP.ChartRFK0V1.body PZFPP.ChartRFK0V1.outB c.2 c.1 i = 0) → F0 c.1 (res c.2) = 0 := by
    intro c h
    funext i
    rw [F0_res, ← hrow _ _ _ i.isLt]
    exact h i.val i.isLt
  have hfacts := tubeFactsPB_R (RG A') (Mc K pcs) (isClosed_RG A' a1) (isClosed_Mc K pcs) (bdd_RG A' (C + 1) fun y hy => (a2 y hy).2) (by
    intro c hc hz
    have h1 := a4 _ hc.1 (hz0 c hz)
    have h2 : Continuous fun c : (ℕ → ℂ) × (ℕ → ℂ) => (c.1, res c.2) := continuous_fst.prodMk (cont_res.comp continuous_snd)
    filter_upwards [h2.continuousAt.eventually h1] with c' h hth hm
    exact ⟨h hm, hth.2⟩)
  refine ⟨_, hfacts, ?_, ?_⟩
  · intro x hx hz
    have h1 : psi x ∈ RG A' := by
      have := hx.2
      unfold TcF at this
      rw [mem_preimage, trc_psi] at this
      exact this
    refine (a3 _).mp ⟨h1.1, hz0 (psi x) fun i hi => ?_⟩
    exact zero_corr' x hx.1.1 hz i hi
  · intro x hx hp
    refine ⟨hx, ?_⟩
    unfold TcF
    rw [mem_preimage, trc_psi]
    refine ⟨((a3 _).mpr hp).1, fun j hj => ?_⟩
    show psiX x.1 x.2 j = 0
    have h := congrFun (psiX_trunc x.1 x.2) j
    unfold trn at h
    rw [if_neg (by omega)] at h
    exact h.symm

end

end

end PZPB.Cert

#print axioms PZPB.Cert.tube_clean
#print axioms PZPB.Cert.pair_tube_bdd
#print axioms PZPB.Cert.pair_region

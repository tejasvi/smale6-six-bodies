import F1ESC.Prod.S311.EF
import F1ESC.K18P.S311.F
import C143PZH.F1K18.S311
import F1ESC.EscCellV1
import F1ESC.Fam311H3a.H
import C143ONRA.FourOfEscV1
import C143CHL.FibreTV1
import C143ONRA.EscFibreFinV1

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-!
# F1ESC.Blk2.S311 (fold1hA1, 2026-12-12): BLOCK 2 for the C3L escape slab S311

Slab m2 [160/1024, 167/1024] x m3 [3/64, 13/256] (c143escLow1 role, consumer c143onrDS1). The escape set is the union of
two closed families, with no cross leaf between them:
* chart I + chart-I-inv;
* chart II, kinds 2 / 18 (`F1ESC.K18P.S311.fam_of_hpz` with c143pzH's `C143PZH.F1K18.S311.hpz`).

Contents (approved BLOCK 2 shape, c143onrA 2026-12-11):
* `VI` / `VII` / `V a b c d`: the tubes of the two families over a box `[a, b] x [c, d]`; `W` = `V` over the slab;
* `facts`: `tm2h_EscSetFacts` of `W` on the slab (`tm2h_escSetFacts_union`);
* `V_cell` (W_cell_agree): over a sub-box, `V` is `W` cut to the sub-box; `facts_cell`: the set facts on the sub-box;
* `fin_VI`: finite saturated-zero fibres of the chart I + I-inv tube (c143chartL1 `fibre_finite_tx5_sat`);
* `four_cell_of_finII`: `CollarC.TreeG.Four (boxSet m2c h2 m3c h3) (V ..)` for a grid cell inside the slab, given the
  chart-II per-piece PZ finiteness `hfinP` (supplied by `F1ESC.AnParIIaV1`, kind-18 analytic parametrizations);
* `h3a_cell`: h3a on a box inside the slab for any `U ⊇ V ..` (central pieces of the family's own lists).
Standard axioms only.
-/

namespace F1ESC.Blk2.S311

open Set
open L8B.Persist
open Smale6AllMasses.C143NonReal.T0PersistBridge
open Smale6AllMasses.C143NonReal.T0KrawczykCert
open Smale6AllMasses.C143NonReal.T0TubeCert
open Smale6AllMasses.C143NonReal.T0EscapeUniv
open Smale6AllMasses.C143NonReal.T0GlobalEscape
open Smale6AllMasses.C143NonReal.FastCheckV2
open Smale6AllMasses.C143NonReal.FastArithSound
open Smale6AllMasses.C143NonReal.TM2Sound
open C143ESC.Piece C143ESC.Pack
open C143ONRA.EscTube (chartI chartII rotII)
open C143CHL.EscS (escTube ofG Scaling)
open C143CHL.ChartIinv (chartIinvD)
open C143CHL.CrossI5 (PsIinv)
open C143ESC.SlabAsm5 (slabPsI5 slabA5)
open C143HRLO1.ChII (slabPsII18 slabAII18 toPG18)
open F1ESC.EscCell (boxS escSetFacts_mono_inter)

noncomputable section

/-- the chart I + chart-I-inv tube over a box -/
def VI (a b c d : ℝ) : Set ((ℝ × ℝ) × (Fin 6 → ℂ)) :=
  escTube (ofG chartI) a b c d (Scaling.id a b) (slabPsI5 F1ESC.Prod.S311.nsF) ∪
    escTube chartIinvD a b c d (Scaling.id a b) (PsIinv F1ESC.Prod.S311.ns2)

/-- the chart-II tube over a box -/
def VII (a b c d : ℝ) : Set ((ℝ × ℝ) × (Fin 6 → ℂ)) :=
  C143ONRA.EscTubeG.escTube chartII a b c d (slabPsII18 F1ESC.K18P.S311.nsII)

/-- **the S311 escape set over a box** -/
def V (a b c d : ℝ) : Set ((ℝ × ℝ) × (Fin 6 → ℂ)) := VI a b c d ∪ VII a b c d

/-- the slab escape set -/
def W : Set ((ℝ × ℝ) × (Fin 6 → ℂ)) :=
  V F1ESC.Prod.S311.axR F1ESC.Prod.S311.bxR (F1ESC.Prod.S311.ayQ : ℝ) (F1ESC.Prod.S311.byQ : ℝ)

theorem dom_ax : F1ESC.K18P.S311.axR = F1ESC.Prod.S311.axR := rfl
theorem dom_bx : F1ESC.K18P.S311.bxR = F1ESC.Prod.S311.bxR := rfl
theorem dom_ay : F1ESC.K18P.S311.ayQ = F1ESC.Prod.S311.ayQ := rfl
theorem dom_by : F1ESC.K18P.S311.byQ = F1ESC.Prod.S311.byQ := rfl

/-- the chart-II family bundle from c143pzH's per-piece PZ facts -/
theorem famII : tm2h_EscFamilyOKG2 chartII F1ESC.Prod.S311.axR F1ESC.Prod.S311.bxR (F1ESC.Prod.S311.ayQ : ℝ)
    (F1ESC.Prod.S311.byQ : ℝ) rotII (slabPsII18 F1ESC.K18P.S311.nsII) :=
  F1ESC.K18P.S311.fam_of_hpz C143PZH.F1K18.S311.hpz

theorem hax : (0 : ℝ) < F1ESC.Prod.S311.axR := F1ESC.K18P.S311.hax

/-- **set facts of the slab escape set** -/
theorem facts : tm2h_EscSetFacts F1ESC.Prod.S311.axR F1ESC.Prod.S311.bxR (F1ESC.Prod.S311.ayQ : ℝ)
    (F1ESC.Prod.S311.byQ : ℝ) W :=
  tm2h_escSetFacts_union F1ESC.Prod.S311.escFinal
    (tm2h_escSetFacts_OKG2 chartII _ _ _ _ rotII _ hax famII)

/-- **W_cell_agree**: over a sub-box of the slab, `V` is the slab set cut to the sub-box -/
theorem V_cell {a b c d : ℝ} (ha : F1ESC.Prod.S311.axR ≤ a) (hb : b ≤ F1ESC.Prod.S311.bxR)
    (hc : (F1ESC.Prod.S311.ayQ : ℝ) ≤ c) (hd : d ≤ (F1ESC.Prod.S311.byQ : ℝ)) :
    V a b c d = W ∩ boxS a b c d := by
  unfold W V VI VII
  rw [F1ESC.EscCell.escTubeS_cell (ofG chartI) ha hb hc hd (Scaling.id _ _) (Scaling.id a b)
      (F1ESC.EscCell.psi_id _ _ a b),
    F1ESC.EscCell.escTubeS_cell chartIinvD ha hb hc hd (Scaling.id _ _) (Scaling.id a b)
      (F1ESC.EscCell.psi_id _ _ a b),
    F1ESC.EscCell.escTubeG_cell chartII ha hb hc hd]
  ext p
  simp only [mem_union, mem_inter_iff]
  tauto

/-- **set facts on a sub-box** -/
theorem facts_cell {a b c d : ℝ} (ha : F1ESC.Prod.S311.axR ≤ a) (hb : b ≤ F1ESC.Prod.S311.bxR)
    (hc : (F1ESC.Prod.S311.ayQ : ℝ) ≤ c) (hd : d ≤ (F1ESC.Prod.S311.byQ : ℝ)) :
    tm2h_EscSetFacts a b c d (V a b c d) := by
  rw [V_cell ha hb hc hd]
  exact escSetFacts_mono_inter ha hb hc hd facts

/-- the chart I + I-inv pair as c143chartL1's `PairOK` (same Bools as `escFinal`) -/
theorem pairOK : C143CHL.EscS.PairOK 3 10 3 F1ESC.Prod.S311.nsF F1ESC.Prod.S311.ns2 F1ESC.Prod.S311.tsF
    F1ESC.Prod.S311.ts2 F1ESC.Prod.S311.ayQ F1ESC.Prod.S311.byQ F1ESC.Prod.S311.axR F1ESC.Prod.S311.bxR :=
  C143CHL.EscFinal.pairOK_of_x5 3 10 3 F1ESC.Prod.S311.S0 F1ESC.Prod.S311.HS F1ESC.Prod.S311.nsF
    F1ESC.Prod.S311.ns2 F1ESC.Prod.S311.tsF F1ESC.Prod.S311.ts2 F1ESC.Prod.S311.ayQ F1ESC.Prod.S311.byQ
    F1ESC.Prod.S311.haxE F1ESC.Prod.S311.hayE F1ESC.Prod.S311.allQX F1ESC.Prod.S311.allQR
    F1ESC.X5Chk.S311.hczOK_all F1ESC.X5Chk.S311.coreOK_all

/-- finite saturated-zero fibres of the chart I + I-inv tube -/
theorem fin_VI : ∀ x ∈ Icc F1ESC.Prod.S311.axR F1ESC.Prod.S311.bxR,
    ∀ y ∈ Icc (F1ESC.Prod.S311.ayQ : ℝ) (F1ESC.Prod.S311.byQ : ℝ),
      {z : Fin 6 → ℂ | IsZero2 P_F6 (x : ℂ) (y : ℂ) z ∧ (satV2 S_F6 (x : ℂ) (y : ℂ) z = 0 → False) ∧
        ((x, y), z) ∈ VI F1ESC.Prod.S311.axR F1ESC.Prod.S311.bxR (F1ESC.Prod.S311.ayQ : ℝ)
          (F1ESC.Prod.S311.byQ : ℝ)}.Finite := by
  intro x hx y hy
  refine (C143CHL.EscS.fibre_finite_tx5_sat 3 10 3 _ _ _ _ _ _ _ _ pairOK x hx y hy).subset ?_
  rintro z ⟨hZ, hS, hV⟩
  refine ⟨hZ, hS, ?_⟩
  rcases hV with h1 | h2
  · exact ⟨C143CHL.EscS.famIx5 _ _ F1ESC.Prod.S311.nsF, List.mem_cons_self .., h1⟩
  · exact ⟨C143CHL.EscS.famIinvx5 _ _ F1ESC.Prod.S311.ns2,
      List.mem_cons_of_mem _ (List.mem_cons_self ..), h2⟩

/-- the chart-II pieces: checks and slab ranges from the per-index decides of `F1ESC.K18P.S311` -/
theorem pieceII_ok : ∀ n ∈ F1ESC.K18P.S311.nsII, C143HRLO1.ChII.pieceAllN18 n = true ∧
    ∀ x ∈ Icc F1ESC.Prod.S311.axR F1ESC.Prod.S311.bxR, |x - s0R (decode n).d| ≤ hsR (decode n).d :=
  C143HRLO1.ChII.forall_mem_of_getD18 (fun i hi => by
    have h := F1ESC.K18P.S311.hQ i hi
    unfold C143HRLO1.ChII.slabQII18 at h
    simp only [Bool.and_eq_true] at h
    exact C143HRLO1.ChII.slab_of_pieceSlabN18 h.1)

/-- finite saturated-zero fibres of the chart-II tube, from the per-piece PZ finiteness -/
theorem fin_VII
    (hfinP : ∀ P ∈ slabPsII18 F1ESC.K18P.S311.nsII, ∀ x ∈ Icc F1ESC.Prod.S311.axR F1ESC.Prod.S311.bxR,
      ∀ y ∈ Icc (F1ESC.Prod.S311.ayQ : ℝ) (F1ESC.Prod.S311.byQ : ℝ),
      {X : Fin 7 → ℂ | ∃ xi, C143ONRA.EscTubeG.PZ chartII F1ESC.Prod.S311.axR F1ESC.Prod.S311.bxR
        (F1ESC.Prod.S311.ayQ : ℝ) (F1ESC.Prod.S311.byQ : ℝ) P x y xi X}.Finite) :
    ∀ x ∈ Icc F1ESC.Prod.S311.axR F1ESC.Prod.S311.bxR,
    ∀ y ∈ Icc (F1ESC.Prod.S311.ayQ : ℝ) (F1ESC.Prod.S311.byQ : ℝ),
      {z : Fin 6 → ℂ | IsZero2 P_F6 (x : ℂ) (y : ℂ) z ∧ (satV2 S_F6 (x : ℂ) (y : ℂ) z = 0 → False) ∧
        ((x, y), z) ∈ VII F1ESC.Prod.S311.axR F1ESC.Prod.S311.bxR (F1ESC.Prod.S311.ayQ : ℝ)
          (F1ESC.Prod.S311.byQ : ℝ)}.Finite :=
  C143ONRA.EscTubeG.escTube_fibre_finite chartII _ _ _ _ _ hax famII.2.1 famII.2.2.1 hfinP

/-- finite saturated-zero fibres of the slab set -/
theorem fin_W
    (hfinP : ∀ P ∈ slabPsII18 F1ESC.K18P.S311.nsII, ∀ x ∈ Icc F1ESC.Prod.S311.axR F1ESC.Prod.S311.bxR,
      ∀ y ∈ Icc (F1ESC.Prod.S311.ayQ : ℝ) (F1ESC.Prod.S311.byQ : ℝ),
      {X : Fin 7 → ℂ | ∃ xi, C143ONRA.EscTubeG.PZ chartII F1ESC.Prod.S311.axR F1ESC.Prod.S311.bxR
        (F1ESC.Prod.S311.ayQ : ℝ) (F1ESC.Prod.S311.byQ : ℝ) P x y xi X}.Finite) :
    ∀ x ∈ Icc F1ESC.Prod.S311.axR F1ESC.Prod.S311.bxR,
    ∀ y ∈ Icc (F1ESC.Prod.S311.ayQ : ℝ) (F1ESC.Prod.S311.byQ : ℝ),
      {z : Fin 6 → ℂ | IsZero2 P_F6 (x : ℂ) (y : ℂ) z ∧ (satV2 S_F6 (x : ℂ) (y : ℂ) z = 0 → False) ∧
        ((x, y), z) ∈ W}.Finite := by
  intro x hx y hy
  refine ((fin_VI x hx y hy).union (fin_VII hfinP x hx y hy)).subset ?_
  rintro z ⟨hZ, hS, hV⟩
  rcases hV with h1 | h2
  · exact Or.inl ⟨hZ, hS, h1⟩
  · exact Or.inr ⟨hZ, hS, h2⟩

/-- **Four of a grid cell inside the slab** (given the chart-II per-piece PZ finiteness) -/
theorem four_cell_of_finII
    (hfinP : ∀ P ∈ slabPsII18 F1ESC.K18P.S311.nsII, ∀ x ∈ Icc F1ESC.Prod.S311.axR F1ESC.Prod.S311.bxR,
      ∀ y ∈ Icc (F1ESC.Prod.S311.ayQ : ℝ) (F1ESC.Prod.S311.byQ : ℝ),
      {X : Fin 7 → ℂ | ∃ xi, C143ONRA.EscTubeG.PZ chartII F1ESC.Prod.S311.axR F1ESC.Prod.S311.bxR
        (F1ESC.Prod.S311.ayQ : ℝ) (F1ESC.Prod.S311.byQ : ℝ) P x y xi X}.Finite)
    (m2c h2 m3c h3 : ℤ)
    (ha : F1ESC.Prod.S311.axR ≤ ((m2c - h2 : ℤ) : ℝ) / scaleR)
    (hb : ((m2c + h2 : ℤ) : ℝ) / scaleR ≤ F1ESC.Prod.S311.bxR)
    (hc : (F1ESC.Prod.S311.ayQ : ℝ) ≤ ((m3c - h3 : ℤ) : ℝ) / scaleR)
    (hd : ((m3c + h3 : ℤ) : ℝ) / scaleR ≤ (F1ESC.Prod.S311.byQ : ℝ)) :
    Smale6AllMasses.C143NonReal.CollarC.TreeG.Four (boxSet m2c h2 m3c h3)
      (V (((m2c - h2 : ℤ) : ℝ) / scaleR) (((m2c + h2 : ℤ) : ℝ) / scaleR) (((m3c - h3 : ℤ) : ℝ) / scaleR)
        (((m3c + h3 : ℤ) : ℝ) / scaleR)) := by
  rw [V_cell ha hb hc hd]
  refine C143ONRA.FourOfEsc.four_of_escSetFacts m2c h2 m3c h3 _ (escSetFacts_mono_inter ha hb hc hd facts) ?_ ?_
  · intro q hq
    exact ⟨hq.2.1, hq.2.2⟩
  · intro p hp
    have hx : p.1 ∈ Icc F1ESC.Prod.S311.axR F1ESC.Prod.S311.bxR := ⟨le_trans ha hp.1.1, le_trans hp.1.2 hb⟩
    have hy : p.2 ∈ Icc (F1ESC.Prod.S311.ayQ : ℝ) (F1ESC.Prod.S311.byQ : ℝ) :=
      ⟨le_trans hc hp.2.1, le_trans hp.2.2 hd⟩
    refine (fin_W hfinP p.1 hx p.2 hy).subset ?_
    rintro z ⟨hZ, hS, hW, -⟩
    exact ⟨hZ, hS, hW⟩

/-! ## h3a on boxes inside the slab, from the family's own central pieces -/

theorem nI_mem : F1ESC.Fam311H3a.nF311_327_2048_7_2048I ∈ F1ESC.Prod.S311.nsF := by decide +kernel

theorem nII_mem : F1ESC.Fam311H3a.nF311_327_2048_7_2048II ∈ F1ESC.K18P.S311.nsII := by decide +kernel

theorem PI_I_eq : F1ESC.H3aGen.PI F1ESC.Fam311H3a.nF311_327_2048_7_2048I =
    C143ESC.Pack4.toPG4 (decode F1ESC.Fam311H3a.nF311_327_2048_7_2048I) := by
  have hk := F1ESC.Fam311H3a.F311_327_2048_7_2048I_fields.1
  unfold F1ESC.H3aGen.PI C143ESC.Pack4.toPG4
  simp [hk]

theorem PI_II_eq : F1ESC.H3aGen.PI F1ESC.Fam311H3a.nF311_327_2048_7_2048II =
    toPG18 (decode F1ESC.Fam311H3a.nF311_327_2048_7_2048II) := by
  have hk := F1ESC.Fam311H3a.F311_327_2048_7_2048II_fields.1
  rw [C143HRLO1.ChII.toPG18_of_ne (decode F1ESC.Fam311H3a.nF311_327_2048_7_2048II) (by rw [hk]; decide)]
  unfold F1ESC.H3aGen.PI C143ESC.Pack3.toPG3
  simp [hk]

theorem PsI_sub : ∀ P ∈ F1ESC.H3aGen.PsI F1ESC.Fam311H3a.nF311_327_2048_7_2048I, P ∈ slabPsI5 F1ESC.Prod.S311.nsF := by
  have hA : F1ESC.H3aGen.PI F1ESC.Fam311H3a.nF311_327_2048_7_2048I ∈ slabA5 F1ESC.Prod.S311.nsF := by
    rw [PI_I_eq]
    unfold slabA5
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_, nI_mem, rfl⟩)
  intro P hP
  unfold F1ESC.H3aGen.PsI at hP
  unfold slabPsI5
  rcases List.mem_cons.mp hP with rfl | hP
  · exact List.mem_append_left _ hA
  · rcases List.mem_cons.mp hP with rfl | hP
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hA, rfl⟩)
    · cases hP

theorem PsII_sub : ∀ P ∈ F1ESC.H3aGen.PsII F1ESC.Fam311H3a.nF311_327_2048_7_2048II,
    P ∈ slabPsII18 F1ESC.K18P.S311.nsII := by
  have hA : F1ESC.H3aGen.PI F1ESC.Fam311H3a.nF311_327_2048_7_2048II ∈ slabAII18 F1ESC.K18P.S311.nsII := by
    rw [PI_II_eq]
    unfold slabAII18
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_, nII_mem, rfl⟩)
  intro P hP
  unfold F1ESC.H3aGen.PsII at hP
  unfold slabPsII18
  rcases List.mem_cons.mp hP with rfl | hP
  · exact List.mem_append_left _ hA
  · rcases List.mem_cons.mp hP with rfl | hP
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hA, rfl⟩)
    · cases hP

/-- **h3a on a box inside the slab** for every `U` containing the S311 escape set over the box -/
theorem h3a_cell (a b c d : ℝ) (h1 : (5 / 32 : ℝ) ≤ a) (h2 : b ≤ 167 / 1024) (hc : 0 < c) (hdiag : d ≤ a)
    (U : Set ((ℝ × ℝ) × (Fin 6 → ℂ))) (hU : ∀ p, p ∈ V a b c d → p ∈ U) :
    ∀ x y z S, C143ONRA.LowerHR.OutsideUSeq a b c d U x y z S → C143ONRA.LowerHR.Str3a S → False :=
  F1ESC.Fam311H3a.h3a_F311_327_2048_7_2048 a b c d h1 h2 hc hdiag U
    (fun p hp => by
      obtain ⟨P, hP, hx, hy, ht⟩ := hp
      exact hU p (Or.inl (Or.inl ⟨P, PsI_sub P hP, hx, hy, ht⟩)))
    (fun p hp => by
      obtain ⟨P, hP, hx, hy, ht⟩ := hp
      exact hU p (Or.inr ⟨P, PsII_sub P hP, hx, hy, ht⟩))

end

end F1ESC.Blk2.S311

#print axioms F1ESC.Blk2.S311.facts
#print axioms F1ESC.Blk2.S311.V_cell
#print axioms F1ESC.Blk2.S311.facts_cell
#print axioms F1ESC.Blk2.S311.fin_W
#print axioms F1ESC.Blk2.S311.four_cell_of_finII
#print axioms F1ESC.Blk2.S311.h3a_cell

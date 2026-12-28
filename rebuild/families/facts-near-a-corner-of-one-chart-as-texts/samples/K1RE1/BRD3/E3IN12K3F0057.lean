import NPKG1.FamE3IN12K3V4
import NPKG1.RecTubeDV1
import K1RE1.BRD3.E3IN12K3L0057

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-! # K1RE1.BRD3.E3IN12K3F0057 (k1ringEmit1 e23_glue_emit_v6): per-record member theorems on the leaf `K1RE1.BRD3.E3IN12K3L0057`

8 records (8 glued, 0 omitted: exact-radius replacements elsewhere), K3, check tubeBTD; npkGlue1 V4 family theorem NPKG1.Fam4E3IN12K3.hTex (memTcR). Standard axioms only. -/

namespace K1RE1.BRD3.E3IN12K3F0057

open PTM PTM.KQ PTMCore1 K1RE1.BRD3 K1RE1.BRD3.E3IN12K3L0057

/-- memT1 on `(List.range 12).map z` reads `z j` for `j < 12` only (`hmemT` of `NPKG1.FamGroup.hcert_group2`) -/
theorem hmemT (memL : (ℕ → ℝ) → List ℂ → Prop) :
    ∀ P (z z' : ℕ → ℂ), (∀ j < 12, z j = z' j) → memL P ((List.range 12).map z) →
      memL P ((List.range 12).map z') := by
  intro P z z' h hm
  have e : (List.range 12).map z = (List.range 12).map z' :=
    List.map_congr_left (fun j hj => h j (List.mem_range.mp hj))
  rw [← e]
  exact hm

/-- the BRD3 kind table equals the RC1 one (byte-identical Kinds sources modulo the namespace) -/
theorem KT_eq : K1RE1.BRD3.E3IN12K3Kinds.KT = K1RE1.RC1.E3IN12K3Kinds.KT := rfl

-- record 0: E3 IN12 K3 line 3000229 class 11
theorem chk0_0 : NPKG1.LocK3.chkK3 LAY_n3d4s184.SC R0.atoms XR0 0 = true := by decide +kernel

theorem chk0_1 : NPKG1.LocK3.chkK3 LAY_n3d4s184.SC R0.atoms XR0 1 = true := by decide +kernel

theorem chk0_2 : NPKG1.LocK3.chkK3 LAY_n3d4s184.SC R0.atoms XR0 2 = true := by decide +kernel

theorem hTF0 : ∀ f : ℕ → (ℕ → ℂ) → ℂ, (∀ j < (K1RE1.dP LAY_n3d4s184 PG0).length, ∀ b ∈ boxP LAY_n3d4s184.SC CS0 HS0,
    ‖f j b - cenAt LAY_n3d4s184 ((K1RE1.dP LAY_n3d4s184 PG0).getD j (0, 0)) b‖ ≤
      (XR0.getD j 0 : ℝ) / 2 ^ LAY_n3d4s184.SC) →
    TubeFactsG LAY_n3d4s184 CS0 HS0 (NPKG1.RecTube.psRec LAY_n3d4s184 CS0 HS0 (K1RE1.dP LAY_n3d4s184 PC0)
      (K1RE1.dP LAY_n3d4s184 PG0) f) (K1RE1.RC1.E3IN12K3Kinds.KT.getD R0.kind default) (decTube LAY_n3d4s184 R0) :=
  by
    rw [← KT_eq]
    exact fun _ hx => NPKG1.RecTube.facts_recD NPKG1.KLE3IN12K3.hLay (by decide +kernel) b0
      (kindsOK_of_b K1RE1.BRD3.E3IN12K3Kinds.KT_ok _ (by decide +kernel)) (by decide +kernel) mc0 mg0 c0 hx

theorem hTex0_0 (KP : (ℕ → ℝ) → (ℕ → ℂ) → Prop) :
    ∀ P, InBox LAY_n3d4s184.SC CS0 HS0 P → 0 < P 0 → ∃ fins : List ℂ, fins.length = 12 ∧
      NPKG1.RecTube.memTcR LAY_n3d4s184 CS0 HS0 (K1RE1.dP LAY_n3d4s184 PC0) (K1RE1.dP LAY_n3d4s184 PG0) XR0
        K1RE1.RC1.E3IN12K3Kinds.K_P4 (decTube LAY_n3d4s184 R0) K1RE1.RC1.E3IN12K3Base.tabK 0 3 P fins ∧
      K1RE1.memT LAY_n3d4s184 CS0 HS0 K1RE1.RC1.E3IN12K3KeyB.progK K1RE1.RC1.E3IN12K3KeyB.FoK ((K1RE1.dP LAY_n3d4s184 PG0).getD 0 (0, 0))
        (XR0.getD 0 0) (NPKG1.LocK3.sgnOf R0.atoms 0) (decTube LAY_n3d4s184 R0).keys P fins ∧
      (K1RE.E3.w12Kind KP).zero P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      (K1RE.E3.w12Kind KP).dom P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      ∀ j ∈ [7, 8, 10, 11], ‖fins.getD j 0 - (cenOf LAY_n3d4s184 (decTube LAY_n3d4s184 R0).cen
        (tOf LAY_n3d4s184.SC CS0 HS0 P)).getD (j - 4) 0‖ ≤ ((decTube LAY_n3d4s184 R0).rad.getD (j - 4) 0 : ℝ) /
          2 ^ LAY_n3d4s184.SC :=
  NPKG1.Fam4E3IN12K3.hTex CS0 HS0 PC0 PG0 XR0 R0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hTF0 0 (by norm_num) chk0_0 (decTube LAY_n3d4s184 R0).keys
    (fun j _ => by simp) KP

theorem hTex0_1 (KP : (ℕ → ℝ) → (ℕ → ℂ) → Prop) :
    ∀ P, InBox LAY_n3d4s184.SC CS0 HS0 P → 0 < P 0 → ∃ fins : List ℂ, fins.length = 12 ∧
      NPKG1.RecTube.memTcR LAY_n3d4s184 CS0 HS0 (K1RE1.dP LAY_n3d4s184 PC0) (K1RE1.dP LAY_n3d4s184 PG0) XR0
        K1RE1.RC1.E3IN12K3Kinds.K_P4 (decTube LAY_n3d4s184 R0) K1RE1.RC1.E3IN12K3Base.tabK 1 3 P fins ∧
      K1RE1.memT LAY_n3d4s184 CS0 HS0 K1RE1.RC1.E3IN12K3KeyB.progK K1RE1.RC1.E3IN12K3KeyB.FoK ((K1RE1.dP LAY_n3d4s184 PG0).getD 1 (0, 0))
        (XR0.getD 1 0) (NPKG1.LocK3.sgnOf R0.atoms 1) ((decTube LAY_n3d4s184 R0).keys.drop 10) P fins ∧
      (K1RE.E3.w12Kind KP).zero P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      (K1RE.E3.w12Kind KP).dom P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      ∀ j ∈ [7, 8, 10, 11], ‖fins.getD j 0 - (cenOf LAY_n3d4s184 (decTube LAY_n3d4s184 R0).cen
        (tOf LAY_n3d4s184.SC CS0 HS0 P)).getD (j - 4) 0‖ ≤ ((decTube LAY_n3d4s184 R0).rad.getD (j - 4) 0 : ℝ) /
          2 ^ LAY_n3d4s184.SC :=
  NPKG1.Fam4E3IN12K3.hTex CS0 HS0 PC0 PG0 XR0 R0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hTF0 1 (by norm_num) chk0_1 ((decTube LAY_n3d4s184 R0).keys.drop 10)
    (fun j _ => by simp) KP

theorem hTex0_2 (KP : (ℕ → ℝ) → (ℕ → ℂ) → Prop) :
    ∀ P, InBox LAY_n3d4s184.SC CS0 HS0 P → 0 < P 0 → ∃ fins : List ℂ, fins.length = 12 ∧
      NPKG1.RecTube.memTcR LAY_n3d4s184 CS0 HS0 (K1RE1.dP LAY_n3d4s184 PC0) (K1RE1.dP LAY_n3d4s184 PG0) XR0
        K1RE1.RC1.E3IN12K3Kinds.K_P4 (decTube LAY_n3d4s184 R0) K1RE1.RC1.E3IN12K3Base.tabK 2 3 P fins ∧
      K1RE1.memT LAY_n3d4s184 CS0 HS0 K1RE1.RC1.E3IN12K3KeyB.progK K1RE1.RC1.E3IN12K3KeyB.FoK ((K1RE1.dP LAY_n3d4s184 PG0).getD 2 (0, 0))
        (XR0.getD 2 0) (NPKG1.LocK3.sgnOf R0.atoms 2) ((decTube LAY_n3d4s184 R0).keys.drop 20) P fins ∧
      (K1RE.E3.w12Kind KP).zero P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      (K1RE.E3.w12Kind KP).dom P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      ∀ j ∈ [7, 8, 10, 11], ‖fins.getD j 0 - (cenOf LAY_n3d4s184 (decTube LAY_n3d4s184 R0).cen
        (tOf LAY_n3d4s184.SC CS0 HS0 P)).getD (j - 4) 0‖ ≤ ((decTube LAY_n3d4s184 R0).rad.getD (j - 4) 0 : ℝ) /
          2 ^ LAY_n3d4s184.SC :=
  NPKG1.Fam4E3IN12K3.hTex CS0 HS0 PC0 PG0 XR0 R0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hTF0 2 (by norm_num) chk0_2 ((decTube LAY_n3d4s184 R0).keys.drop 20)
    (fun j _ => by simp) KP

-- record 1: E3 IN12 K3 line 3000229 class 11
theorem chk1_0 : NPKG1.LocK3.chkK3 LAY_n3d4s184.SC R1.atoms XR1 0 = true := by decide +kernel

theorem chk1_1 : NPKG1.LocK3.chkK3 LAY_n3d4s184.SC R1.atoms XR1 1 = true := by decide +kernel

theorem chk1_2 : NPKG1.LocK3.chkK3 LAY_n3d4s184.SC R1.atoms XR1 2 = true := by decide +kernel

theorem hTF1 : ∀ f : ℕ → (ℕ → ℂ) → ℂ, (∀ j < (K1RE1.dP LAY_n3d4s184 PG1).length, ∀ b ∈ boxP LAY_n3d4s184.SC CS1 HS1,
    ‖f j b - cenAt LAY_n3d4s184 ((K1RE1.dP LAY_n3d4s184 PG1).getD j (0, 0)) b‖ ≤
      (XR1.getD j 0 : ℝ) / 2 ^ LAY_n3d4s184.SC) →
    TubeFactsG LAY_n3d4s184 CS1 HS1 (NPKG1.RecTube.psRec LAY_n3d4s184 CS1 HS1 (K1RE1.dP LAY_n3d4s184 PC1)
      (K1RE1.dP LAY_n3d4s184 PG1) f) (K1RE1.RC1.E3IN12K3Kinds.KT.getD R1.kind default) (decTube LAY_n3d4s184 R1) :=
  by
    rw [← KT_eq]
    exact fun _ hx => NPKG1.RecTube.facts_recD NPKG1.KLE3IN12K3.hLay (by decide +kernel) b1
      (kindsOK_of_b K1RE1.BRD3.E3IN12K3Kinds.KT_ok _ (by decide +kernel)) (by decide +kernel) mc1 mg1 c1 hx

theorem hTex1_0 (KP : (ℕ → ℝ) → (ℕ → ℂ) → Prop) :
    ∀ P, InBox LAY_n3d4s184.SC CS1 HS1 P → 0 < P 0 → ∃ fins : List ℂ, fins.length = 12 ∧
      NPKG1.RecTube.memTcR LAY_n3d4s184 CS1 HS1 (K1RE1.dP LAY_n3d4s184 PC1) (K1RE1.dP LAY_n3d4s184 PG1) XR1
        K1RE1.RC1.E3IN12K3Kinds.K_P4 (decTube LAY_n3d4s184 R1) K1RE1.RC1.E3IN12K3Base.tabK 0 3 P fins ∧
      K1RE1.memT LAY_n3d4s184 CS1 HS1 K1RE1.RC1.E3IN12K3KeyB.progK K1RE1.RC1.E3IN12K3KeyB.FoK ((K1RE1.dP LAY_n3d4s184 PG1).getD 0 (0, 0))
        (XR1.getD 0 0) (NPKG1.LocK3.sgnOf R1.atoms 0) (decTube LAY_n3d4s184 R1).keys P fins ∧
      (K1RE.E3.w12Kind KP).zero P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      (K1RE.E3.w12Kind KP).dom P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      ∀ j ∈ [7, 8, 10, 11], ‖fins.getD j 0 - (cenOf LAY_n3d4s184 (decTube LAY_n3d4s184 R1).cen
        (tOf LAY_n3d4s184.SC CS1 HS1 P)).getD (j - 4) 0‖ ≤ ((decTube LAY_n3d4s184 R1).rad.getD (j - 4) 0 : ℝ) /
          2 ^ LAY_n3d4s184.SC :=
  NPKG1.Fam4E3IN12K3.hTex CS1 HS1 PC1 PG1 XR1 R1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hTF1 0 (by norm_num) chk1_0 (decTube LAY_n3d4s184 R1).keys
    (fun j _ => by simp) KP

theorem hTex1_1 (KP : (ℕ → ℝ) → (ℕ → ℂ) → Prop) :
    ∀ P, InBox LAY_n3d4s184.SC CS1 HS1 P → 0 < P 0 → ∃ fins : List ℂ, fins.length = 12 ∧
      NPKG1.RecTube.memTcR LAY_n3d4s184 CS1 HS1 (K1RE1.dP LAY_n3d4s184 PC1) (K1RE1.dP LAY_n3d4s184 PG1) XR1
        K1RE1.RC1.E3IN12K3Kinds.K_P4 (decTube LAY_n3d4s184 R1) K1RE1.RC1.E3IN12K3Base.tabK 1 3 P fins ∧
      K1RE1.memT LAY_n3d4s184 CS1 HS1 K1RE1.RC1.E3IN12K3KeyB.progK K1RE1.RC1.E3IN12K3KeyB.FoK ((K1RE1.dP LAY_n3d4s184 PG1).getD 1 (0, 0))
        (XR1.getD 1 0) (NPKG1.LocK3.sgnOf R1.atoms 1) ((decTube LAY_n3d4s184 R1).keys.drop 10) P fins ∧
      (K1RE.E3.w12Kind KP).zero P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      (K1RE.E3.w12Kind KP).dom P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      ∀ j ∈ [7, 8, 10, 11], ‖fins.getD j 0 - (cenOf LAY_n3d4s184 (decTube LAY_n3d4s184 R1).cen
        (tOf LAY_n3d4s184.SC CS1 HS1 P)).getD (j - 4) 0‖ ≤ ((decTube LAY_n3d4s184 R1).rad.getD (j - 4) 0 : ℝ) /
          2 ^ LAY_n3d4s184.SC :=
  NPKG1.Fam4E3IN12K3.hTex CS1 HS1 PC1 PG1 XR1 R1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hTF1 1 (by norm_num) chk1_1 ((decTube LAY_n3d4s184 R1).keys.drop 10)
    (fun j _ => by simp) KP

theorem hTex1_2 (KP : (ℕ → ℝ) → (ℕ → ℂ) → Prop) :
    ∀ P, InBox LAY_n3d4s184.SC CS1 HS1 P → 0 < P 0 → ∃ fins : List ℂ, fins.length = 12 ∧
      NPKG1.RecTube.memTcR LAY_n3d4s184 CS1 HS1 (K1RE1.dP LAY_n3d4s184 PC1) (K1RE1.dP LAY_n3d4s184 PG1) XR1
        K1RE1.RC1.E3IN12K3Kinds.K_P4 (decTube LAY_n3d4s184 R1) K1RE1.RC1.E3IN12K3Base.tabK 2 3 P fins ∧
      K1RE1.memT LAY_n3d4s184 CS1 HS1 K1RE1.RC1.E3IN12K3KeyB.progK K1RE1.RC1.E3IN12K3KeyB.FoK ((K1RE1.dP LAY_n3d4s184 PG1).getD 2 (0, 0))
        (XR1.getD 2 0) (NPKG1.LocK3.sgnOf R1.atoms 2) ((decTube LAY_n3d4s184 R1).keys.drop 20) P fins ∧
      (K1RE.E3.w12Kind KP).zero P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      (K1RE.E3.w12Kind KP).dom P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      ∀ j ∈ [7, 8, 10, 11], ‖fins.getD j 0 - (cenOf LAY_n3d4s184 (decTube LAY_n3d4s184 R1).cen
        (tOf LAY_n3d4s184.SC CS1 HS1 P)).getD (j - 4) 0‖ ≤ ((decTube LAY_n3d4s184 R1).rad.getD (j - 4) 0 : ℝ) /
          2 ^ LAY_n3d4s184.SC :=
  NPKG1.Fam4E3IN12K3.hTex CS1 HS1 PC1 PG1 XR1 R1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hTF1 2 (by norm_num) chk1_2 ((decTube LAY_n3d4s184 R1).keys.drop 20)
    (fun j _ => by simp) KP

-- record 2: E3 IN12 K3 line 3000229 class 1m
theorem chk2_0 : NPKG1.LocK3.chkK3 LAY_n3d4s184.SC R2.atoms XR2 0 = true := by decide +kernel

theorem chk2_1 : NPKG1.LocK3.chkK3 LAY_n3d4s184.SC R2.atoms XR2 1 = true := by decide +kernel

theorem chk2_2 : NPKG1.LocK3.chkK3 LAY_n3d4s184.SC R2.atoms XR2 2 = true := by decide +kernel

theorem hTF2 : ∀ f : ℕ → (ℕ → ℂ) → ℂ, (∀ j < (K1RE1.dP LAY_n3d4s184 PG2).length, ∀ b ∈ boxP LAY_n3d4s184.SC CS2 HS2,
    ‖f j b - cenAt LAY_n3d4s184 ((K1RE1.dP LAY_n3d4s184 PG2).getD j (0, 0)) b‖ ≤
      (XR2.getD j 0 : ℝ) / 2 ^ LAY_n3d4s184.SC) →
    TubeFactsG LAY_n3d4s184 CS2 HS2 (NPKG1.RecTube.psRec LAY_n3d4s184 CS2 HS2 (K1RE1.dP LAY_n3d4s184 PC2)
      (K1RE1.dP LAY_n3d4s184 PG2) f) (K1RE1.RC1.E3IN12K3Kinds.KT.getD R2.kind default) (decTube LAY_n3d4s184 R2) :=
  by
    rw [← KT_eq]
    exact fun _ hx => NPKG1.RecTube.facts_recD NPKG1.KLE3IN12K3.hLay (by decide +kernel) b2
      (kindsOK_of_b K1RE1.BRD3.E3IN12K3Kinds.KT_ok _ (by decide +kernel)) (by decide +kernel) mc2 mg2 c2 hx

theorem hTex2_0 (KP : (ℕ → ℝ) → (ℕ → ℂ) → Prop) :
    ∀ P, InBox LAY_n3d4s184.SC CS2 HS2 P → 0 < P 0 → ∃ fins : List ℂ, fins.length = 12 ∧
      NPKG1.RecTube.memTcR LAY_n3d4s184 CS2 HS2 (K1RE1.dP LAY_n3d4s184 PC2) (K1RE1.dP LAY_n3d4s184 PG2) XR2
        K1RE1.RC1.E3IN12K3Kinds.K_P4 (decTube LAY_n3d4s184 R2) K1RE1.RC1.E3IN12K3Base.tabK 0 3 P fins ∧
      K1RE1.memT LAY_n3d4s184 CS2 HS2 K1RE1.RC1.E3IN12K3KeyB.progK K1RE1.RC1.E3IN12K3KeyB.FoK ((K1RE1.dP LAY_n3d4s184 PG2).getD 0 (0, 0))
        (XR2.getD 0 0) (NPKG1.LocK3.sgnOf R2.atoms 0) (decTube LAY_n3d4s184 R2).keys P fins ∧
      (K1RE.E3.w12Kind KP).zero P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      (K1RE.E3.w12Kind KP).dom P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      ∀ j ∈ [7, 8, 10, 11], ‖fins.getD j 0 - (cenOf LAY_n3d4s184 (decTube LAY_n3d4s184 R2).cen
        (tOf LAY_n3d4s184.SC CS2 HS2 P)).getD (j - 4) 0‖ ≤ ((decTube LAY_n3d4s184 R2).rad.getD (j - 4) 0 : ℝ) /
          2 ^ LAY_n3d4s184.SC :=
  NPKG1.Fam4E3IN12K3.hTex CS2 HS2 PC2 PG2 XR2 R2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hTF2 0 (by norm_num) chk2_0 (decTube LAY_n3d4s184 R2).keys
    (fun j _ => by simp) KP

theorem hTex2_1 (KP : (ℕ → ℝ) → (ℕ → ℂ) → Prop) :
    ∀ P, InBox LAY_n3d4s184.SC CS2 HS2 P → 0 < P 0 → ∃ fins : List ℂ, fins.length = 12 ∧
      NPKG1.RecTube.memTcR LAY_n3d4s184 CS2 HS2 (K1RE1.dP LAY_n3d4s184 PC2) (K1RE1.dP LAY_n3d4s184 PG2) XR2
        K1RE1.RC1.E3IN12K3Kinds.K_P4 (decTube LAY_n3d4s184 R2) K1RE1.RC1.E3IN12K3Base.tabK 1 3 P fins ∧
      K1RE1.memT LAY_n3d4s184 CS2 HS2 K1RE1.RC1.E3IN12K3KeyB.progK K1RE1.RC1.E3IN12K3KeyB.FoK ((K1RE1.dP LAY_n3d4s184 PG2).getD 1 (0, 0))
        (XR2.getD 1 0) (NPKG1.LocK3.sgnOf R2.atoms 1) ((decTube LAY_n3d4s184 R2).keys.drop 10) P fins ∧
      (K1RE.E3.w12Kind KP).zero P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      (K1RE.E3.w12Kind KP).dom P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      ∀ j ∈ [7, 8, 10, 11], ‖fins.getD j 0 - (cenOf LAY_n3d4s184 (decTube LAY_n3d4s184 R2).cen
        (tOf LAY_n3d4s184.SC CS2 HS2 P)).getD (j - 4) 0‖ ≤ ((decTube LAY_n3d4s184 R2).rad.getD (j - 4) 0 : ℝ) /
          2 ^ LAY_n3d4s184.SC :=
  NPKG1.Fam4E3IN12K3.hTex CS2 HS2 PC2 PG2 XR2 R2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hTF2 1 (by norm_num) chk2_1 ((decTube LAY_n3d4s184 R2).keys.drop 10)
    (fun j _ => by simp) KP

theorem hTex2_2 (KP : (ℕ → ℝ) → (ℕ → ℂ) → Prop) :
    ∀ P, InBox LAY_n3d4s184.SC CS2 HS2 P → 0 < P 0 → ∃ fins : List ℂ, fins.length = 12 ∧
      NPKG1.RecTube.memTcR LAY_n3d4s184 CS2 HS2 (K1RE1.dP LAY_n3d4s184 PC2) (K1RE1.dP LAY_n3d4s184 PG2) XR2
        K1RE1.RC1.E3IN12K3Kinds.K_P4 (decTube LAY_n3d4s184 R2) K1RE1.RC1.E3IN12K3Base.tabK 2 3 P fins ∧
      K1RE1.memT LAY_n3d4s184 CS2 HS2 K1RE1.RC1.E3IN12K3KeyB.progK K1RE1.RC1.E3IN12K3KeyB.FoK ((K1RE1.dP LAY_n3d4s184 PG2).getD 2 (0, 0))
        (XR2.getD 2 0) (NPKG1.LocK3.sgnOf R2.atoms 2) ((decTube LAY_n3d4s184 R2).keys.drop 20) P fins ∧
      (K1RE.E3.w12Kind KP).zero P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      (K1RE.E3.w12Kind KP).dom P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      ∀ j ∈ [7, 8, 10, 11], ‖fins.getD j 0 - (cenOf LAY_n3d4s184 (decTube LAY_n3d4s184 R2).cen
        (tOf LAY_n3d4s184.SC CS2 HS2 P)).getD (j - 4) 0‖ ≤ ((decTube LAY_n3d4s184 R2).rad.getD (j - 4) 0 : ℝ) /
          2 ^ LAY_n3d4s184.SC :=
  NPKG1.Fam4E3IN12K3.hTex CS2 HS2 PC2 PG2 XR2 R2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hTF2 2 (by norm_num) chk2_2 ((decTube LAY_n3d4s184 R2).keys.drop 20)
    (fun j _ => by simp) KP

-- record 3: E3 IN12 K3 line 3000229 class 1m
theorem chk3_0 : NPKG1.LocK3.chkK3 LAY_n3d4s184.SC R3.atoms XR3 0 = true := by decide +kernel

theorem chk3_1 : NPKG1.LocK3.chkK3 LAY_n3d4s184.SC R3.atoms XR3 1 = true := by decide +kernel

theorem chk3_2 : NPKG1.LocK3.chkK3 LAY_n3d4s184.SC R3.atoms XR3 2 = true := by decide +kernel

theorem hTF3 : ∀ f : ℕ → (ℕ → ℂ) → ℂ, (∀ j < (K1RE1.dP LAY_n3d4s184 PG3).length, ∀ b ∈ boxP LAY_n3d4s184.SC CS3 HS3,
    ‖f j b - cenAt LAY_n3d4s184 ((K1RE1.dP LAY_n3d4s184 PG3).getD j (0, 0)) b‖ ≤
      (XR3.getD j 0 : ℝ) / 2 ^ LAY_n3d4s184.SC) →
    TubeFactsG LAY_n3d4s184 CS3 HS3 (NPKG1.RecTube.psRec LAY_n3d4s184 CS3 HS3 (K1RE1.dP LAY_n3d4s184 PC3)
      (K1RE1.dP LAY_n3d4s184 PG3) f) (K1RE1.RC1.E3IN12K3Kinds.KT.getD R3.kind default) (decTube LAY_n3d4s184 R3) :=
  by
    rw [← KT_eq]
    exact fun _ hx => NPKG1.RecTube.facts_recD NPKG1.KLE3IN12K3.hLay (by decide +kernel) b3
      (kindsOK_of_b K1RE1.BRD3.E3IN12K3Kinds.KT_ok _ (by decide +kernel)) (by decide +kernel) mc3 mg3 c3 hx

theorem hTex3_0 (KP : (ℕ → ℝ) → (ℕ → ℂ) → Prop) :
    ∀ P, InBox LAY_n3d4s184.SC CS3 HS3 P → 0 < P 0 → ∃ fins : List ℂ, fins.length = 12 ∧
      NPKG1.RecTube.memTcR LAY_n3d4s184 CS3 HS3 (K1RE1.dP LAY_n3d4s184 PC3) (K1RE1.dP LAY_n3d4s184 PG3) XR3
        K1RE1.RC1.E3IN12K3Kinds.K_P4 (decTube LAY_n3d4s184 R3) K1RE1.RC1.E3IN12K3Base.tabK 0 3 P fins ∧
      K1RE1.memT LAY_n3d4s184 CS3 HS3 K1RE1.RC1.E3IN12K3KeyB.progK K1RE1.RC1.E3IN12K3KeyB.FoK ((K1RE1.dP LAY_n3d4s184 PG3).getD 0 (0, 0))
        (XR3.getD 0 0) (NPKG1.LocK3.sgnOf R3.atoms 0) (decTube LAY_n3d4s184 R3).keys P fins ∧
      (K1RE.E3.w12Kind KP).zero P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      (K1RE.E3.w12Kind KP).dom P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      ∀ j ∈ [7, 8, 10, 11], ‖fins.getD j 0 - (cenOf LAY_n3d4s184 (decTube LAY_n3d4s184 R3).cen
        (tOf LAY_n3d4s184.SC CS3 HS3 P)).getD (j - 4) 0‖ ≤ ((decTube LAY_n3d4s184 R3).rad.getD (j - 4) 0 : ℝ) /
          2 ^ LAY_n3d4s184.SC :=
  NPKG1.Fam4E3IN12K3.hTex CS3 HS3 PC3 PG3 XR3 R3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hTF3 0 (by norm_num) chk3_0 (decTube LAY_n3d4s184 R3).keys
    (fun j _ => by simp) KP

theorem hTex3_1 (KP : (ℕ → ℝ) → (ℕ → ℂ) → Prop) :
    ∀ P, InBox LAY_n3d4s184.SC CS3 HS3 P → 0 < P 0 → ∃ fins : List ℂ, fins.length = 12 ∧
      NPKG1.RecTube.memTcR LAY_n3d4s184 CS3 HS3 (K1RE1.dP LAY_n3d4s184 PC3) (K1RE1.dP LAY_n3d4s184 PG3) XR3
        K1RE1.RC1.E3IN12K3Kinds.K_P4 (decTube LAY_n3d4s184 R3) K1RE1.RC1.E3IN12K3Base.tabK 1 3 P fins ∧
      K1RE1.memT LAY_n3d4s184 CS3 HS3 K1RE1.RC1.E3IN12K3KeyB.progK K1RE1.RC1.E3IN12K3KeyB.FoK ((K1RE1.dP LAY_n3d4s184 PG3).getD 1 (0, 0))
        (XR3.getD 1 0) (NPKG1.LocK3.sgnOf R3.atoms 1) ((decTube LAY_n3d4s184 R3).keys.drop 10) P fins ∧
      (K1RE.E3.w12Kind KP).zero P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      (K1RE.E3.w12Kind KP).dom P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      ∀ j ∈ [7, 8, 10, 11], ‖fins.getD j 0 - (cenOf LAY_n3d4s184 (decTube LAY_n3d4s184 R3).cen
        (tOf LAY_n3d4s184.SC CS3 HS3 P)).getD (j - 4) 0‖ ≤ ((decTube LAY_n3d4s184 R3).rad.getD (j - 4) 0 : ℝ) /
          2 ^ LAY_n3d4s184.SC :=
  NPKG1.Fam4E3IN12K3.hTex CS3 HS3 PC3 PG3 XR3 R3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hTF3 1 (by norm_num) chk3_1 ((decTube LAY_n3d4s184 R3).keys.drop 10)
    (fun j _ => by simp) KP

theorem hTex3_2 (KP : (ℕ → ℝ) → (ℕ → ℂ) → Prop) :
    ∀ P, InBox LAY_n3d4s184.SC CS3 HS3 P → 0 < P 0 → ∃ fins : List ℂ, fins.length = 12 ∧
      NPKG1.RecTube.memTcR LAY_n3d4s184 CS3 HS3 (K1RE1.dP LAY_n3d4s184 PC3) (K1RE1.dP LAY_n3d4s184 PG3) XR3
        K1RE1.RC1.E3IN12K3Kinds.K_P4 (decTube LAY_n3d4s184 R3) K1RE1.RC1.E3IN12K3Base.tabK 2 3 P fins ∧
      K1RE1.memT LAY_n3d4s184 CS3 HS3 K1RE1.RC1.E3IN12K3KeyB.progK K1RE1.RC1.E3IN12K3KeyB.FoK ((K1RE1.dP LAY_n3d4s184 PG3).getD 2 (0, 0))
        (XR3.getD 2 0) (NPKG1.LocK3.sgnOf R3.atoms 2) ((decTube LAY_n3d4s184 R3).keys.drop 20) P fins ∧
      (K1RE.E3.w12Kind KP).zero P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      (K1RE.E3.w12Kind KP).dom P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      ∀ j ∈ [7, 8, 10, 11], ‖fins.getD j 0 - (cenOf LAY_n3d4s184 (decTube LAY_n3d4s184 R3).cen
        (tOf LAY_n3d4s184.SC CS3 HS3 P)).getD (j - 4) 0‖ ≤ ((decTube LAY_n3d4s184 R3).rad.getD (j - 4) 0 : ℝ) /
          2 ^ LAY_n3d4s184.SC :=
  NPKG1.Fam4E3IN12K3.hTex CS3 HS3 PC3 PG3 XR3 R3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hTF3 2 (by norm_num) chk3_2 ((decTube LAY_n3d4s184 R3).keys.drop 20)
    (fun j _ => by simp) KP

-- record 4: E3 IN12 K3 line 3000232 class 11
theorem chk4_0 : NPKG1.LocK3.chkK3 LAY_n3d4s184.SC R4.atoms XR4 0 = true := by decide +kernel

theorem chk4_1 : NPKG1.LocK3.chkK3 LAY_n3d4s184.SC R4.atoms XR4 1 = true := by decide +kernel

theorem chk4_2 : NPKG1.LocK3.chkK3 LAY_n3d4s184.SC R4.atoms XR4 2 = true := by decide +kernel

theorem hTF4 : ∀ f : ℕ → (ℕ → ℂ) → ℂ, (∀ j < (K1RE1.dP LAY_n3d4s184 PG4).length, ∀ b ∈ boxP LAY_n3d4s184.SC CS4 HS4,
    ‖f j b - cenAt LAY_n3d4s184 ((K1RE1.dP LAY_n3d4s184 PG4).getD j (0, 0)) b‖ ≤
      (XR4.getD j 0 : ℝ) / 2 ^ LAY_n3d4s184.SC) →
    TubeFactsG LAY_n3d4s184 CS4 HS4 (NPKG1.RecTube.psRec LAY_n3d4s184 CS4 HS4 (K1RE1.dP LAY_n3d4s184 PC4)
      (K1RE1.dP LAY_n3d4s184 PG4) f) (K1RE1.RC1.E3IN12K3Kinds.KT.getD R4.kind default) (decTube LAY_n3d4s184 R4) :=
  by
    rw [← KT_eq]
    exact fun _ hx => NPKG1.RecTube.facts_recD NPKG1.KLE3IN12K3.hLay (by decide +kernel) b4
      (kindsOK_of_b K1RE1.BRD3.E3IN12K3Kinds.KT_ok _ (by decide +kernel)) (by decide +kernel) mc4 mg4 c4 hx

theorem hTex4_0 (KP : (ℕ → ℝ) → (ℕ → ℂ) → Prop) :
    ∀ P, InBox LAY_n3d4s184.SC CS4 HS4 P → 0 < P 0 → ∃ fins : List ℂ, fins.length = 12 ∧
      NPKG1.RecTube.memTcR LAY_n3d4s184 CS4 HS4 (K1RE1.dP LAY_n3d4s184 PC4) (K1RE1.dP LAY_n3d4s184 PG4) XR4
        K1RE1.RC1.E3IN12K3Kinds.K_P4 (decTube LAY_n3d4s184 R4) K1RE1.RC1.E3IN12K3Base.tabK 0 3 P fins ∧
      K1RE1.memT LAY_n3d4s184 CS4 HS4 K1RE1.RC1.E3IN12K3KeyB.progK K1RE1.RC1.E3IN12K3KeyB.FoK ((K1RE1.dP LAY_n3d4s184 PG4).getD 0 (0, 0))
        (XR4.getD 0 0) (NPKG1.LocK3.sgnOf R4.atoms 0) (decTube LAY_n3d4s184 R4).keys P fins ∧
      (K1RE.E3.w12Kind KP).zero P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      (K1RE.E3.w12Kind KP).dom P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      ∀ j ∈ [7, 8, 10, 11], ‖fins.getD j 0 - (cenOf LAY_n3d4s184 (decTube LAY_n3d4s184 R4).cen
        (tOf LAY_n3d4s184.SC CS4 HS4 P)).getD (j - 4) 0‖ ≤ ((decTube LAY_n3d4s184 R4).rad.getD (j - 4) 0 : ℝ) /
          2 ^ LAY_n3d4s184.SC :=
  NPKG1.Fam4E3IN12K3.hTex CS4 HS4 PC4 PG4 XR4 R4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hTF4 0 (by norm_num) chk4_0 (decTube LAY_n3d4s184 R4).keys
    (fun j _ => by simp) KP

theorem hTex4_1 (KP : (ℕ → ℝ) → (ℕ → ℂ) → Prop) :
    ∀ P, InBox LAY_n3d4s184.SC CS4 HS4 P → 0 < P 0 → ∃ fins : List ℂ, fins.length = 12 ∧
      NPKG1.RecTube.memTcR LAY_n3d4s184 CS4 HS4 (K1RE1.dP LAY_n3d4s184 PC4) (K1RE1.dP LAY_n3d4s184 PG4) XR4
        K1RE1.RC1.E3IN12K3Kinds.K_P4 (decTube LAY_n3d4s184 R4) K1RE1.RC1.E3IN12K3Base.tabK 1 3 P fins ∧
      K1RE1.memT LAY_n3d4s184 CS4 HS4 K1RE1.RC1.E3IN12K3KeyB.progK K1RE1.RC1.E3IN12K3KeyB.FoK ((K1RE1.dP LAY_n3d4s184 PG4).getD 1 (0, 0))
        (XR4.getD 1 0) (NPKG1.LocK3.sgnOf R4.atoms 1) ((decTube LAY_n3d4s184 R4).keys.drop 10) P fins ∧
      (K1RE.E3.w12Kind KP).zero P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      (K1RE.E3.w12Kind KP).dom P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      ∀ j ∈ [7, 8, 10, 11], ‖fins.getD j 0 - (cenOf LAY_n3d4s184 (decTube LAY_n3d4s184 R4).cen
        (tOf LAY_n3d4s184.SC CS4 HS4 P)).getD (j - 4) 0‖ ≤ ((decTube LAY_n3d4s184 R4).rad.getD (j - 4) 0 : ℝ) /
          2 ^ LAY_n3d4s184.SC :=
  NPKG1.Fam4E3IN12K3.hTex CS4 HS4 PC4 PG4 XR4 R4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hTF4 1 (by norm_num) chk4_1 ((decTube LAY_n3d4s184 R4).keys.drop 10)
    (fun j _ => by simp) KP

theorem hTex4_2 (KP : (ℕ → ℝ) → (ℕ → ℂ) → Prop) :
    ∀ P, InBox LAY_n3d4s184.SC CS4 HS4 P → 0 < P 0 → ∃ fins : List ℂ, fins.length = 12 ∧
      NPKG1.RecTube.memTcR LAY_n3d4s184 CS4 HS4 (K1RE1.dP LAY_n3d4s184 PC4) (K1RE1.dP LAY_n3d4s184 PG4) XR4
        K1RE1.RC1.E3IN12K3Kinds.K_P4 (decTube LAY_n3d4s184 R4) K1RE1.RC1.E3IN12K3Base.tabK 2 3 P fins ∧
      K1RE1.memT LAY_n3d4s184 CS4 HS4 K1RE1.RC1.E3IN12K3KeyB.progK K1RE1.RC1.E3IN12K3KeyB.FoK ((K1RE1.dP LAY_n3d4s184 PG4).getD 2 (0, 0))
        (XR4.getD 2 0) (NPKG1.LocK3.sgnOf R4.atoms 2) ((decTube LAY_n3d4s184 R4).keys.drop 20) P fins ∧
      (K1RE.E3.w12Kind KP).zero P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      (K1RE.E3.w12Kind KP).dom P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      ∀ j ∈ [7, 8, 10, 11], ‖fins.getD j 0 - (cenOf LAY_n3d4s184 (decTube LAY_n3d4s184 R4).cen
        (tOf LAY_n3d4s184.SC CS4 HS4 P)).getD (j - 4) 0‖ ≤ ((decTube LAY_n3d4s184 R4).rad.getD (j - 4) 0 : ℝ) /
          2 ^ LAY_n3d4s184.SC :=
  NPKG1.Fam4E3IN12K3.hTex CS4 HS4 PC4 PG4 XR4 R4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hTF4 2 (by norm_num) chk4_2 ((decTube LAY_n3d4s184 R4).keys.drop 20)
    (fun j _ => by simp) KP

-- record 5: E3 IN12 K3 line 3000232 class 11
theorem chk5_0 : NPKG1.LocK3.chkK3 LAY_n3d4s184.SC R5.atoms XR5 0 = true := by decide +kernel

theorem chk5_1 : NPKG1.LocK3.chkK3 LAY_n3d4s184.SC R5.atoms XR5 1 = true := by decide +kernel

theorem chk5_2 : NPKG1.LocK3.chkK3 LAY_n3d4s184.SC R5.atoms XR5 2 = true := by decide +kernel

theorem hTF5 : ∀ f : ℕ → (ℕ → ℂ) → ℂ, (∀ j < (K1RE1.dP LAY_n3d4s184 PG5).length, ∀ b ∈ boxP LAY_n3d4s184.SC CS5 HS5,
    ‖f j b - cenAt LAY_n3d4s184 ((K1RE1.dP LAY_n3d4s184 PG5).getD j (0, 0)) b‖ ≤
      (XR5.getD j 0 : ℝ) / 2 ^ LAY_n3d4s184.SC) →
    TubeFactsG LAY_n3d4s184 CS5 HS5 (NPKG1.RecTube.psRec LAY_n3d4s184 CS5 HS5 (K1RE1.dP LAY_n3d4s184 PC5)
      (K1RE1.dP LAY_n3d4s184 PG5) f) (K1RE1.RC1.E3IN12K3Kinds.KT.getD R5.kind default) (decTube LAY_n3d4s184 R5) :=
  by
    rw [← KT_eq]
    exact fun _ hx => NPKG1.RecTube.facts_recD NPKG1.KLE3IN12K3.hLay (by decide +kernel) b5
      (kindsOK_of_b K1RE1.BRD3.E3IN12K3Kinds.KT_ok _ (by decide +kernel)) (by decide +kernel) mc5 mg5 c5 hx

theorem hTex5_0 (KP : (ℕ → ℝ) → (ℕ → ℂ) → Prop) :
    ∀ P, InBox LAY_n3d4s184.SC CS5 HS5 P → 0 < P 0 → ∃ fins : List ℂ, fins.length = 12 ∧
      NPKG1.RecTube.memTcR LAY_n3d4s184 CS5 HS5 (K1RE1.dP LAY_n3d4s184 PC5) (K1RE1.dP LAY_n3d4s184 PG5) XR5
        K1RE1.RC1.E3IN12K3Kinds.K_P4 (decTube LAY_n3d4s184 R5) K1RE1.RC1.E3IN12K3Base.tabK 0 3 P fins ∧
      K1RE1.memT LAY_n3d4s184 CS5 HS5 K1RE1.RC1.E3IN12K3KeyB.progK K1RE1.RC1.E3IN12K3KeyB.FoK ((K1RE1.dP LAY_n3d4s184 PG5).getD 0 (0, 0))
        (XR5.getD 0 0) (NPKG1.LocK3.sgnOf R5.atoms 0) (decTube LAY_n3d4s184 R5).keys P fins ∧
      (K1RE.E3.w12Kind KP).zero P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      (K1RE.E3.w12Kind KP).dom P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      ∀ j ∈ [7, 8, 10, 11], ‖fins.getD j 0 - (cenOf LAY_n3d4s184 (decTube LAY_n3d4s184 R5).cen
        (tOf LAY_n3d4s184.SC CS5 HS5 P)).getD (j - 4) 0‖ ≤ ((decTube LAY_n3d4s184 R5).rad.getD (j - 4) 0 : ℝ) /
          2 ^ LAY_n3d4s184.SC :=
  NPKG1.Fam4E3IN12K3.hTex CS5 HS5 PC5 PG5 XR5 R5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hTF5 0 (by norm_num) chk5_0 (decTube LAY_n3d4s184 R5).keys
    (fun j _ => by simp) KP

theorem hTex5_1 (KP : (ℕ → ℝ) → (ℕ → ℂ) → Prop) :
    ∀ P, InBox LAY_n3d4s184.SC CS5 HS5 P → 0 < P 0 → ∃ fins : List ℂ, fins.length = 12 ∧
      NPKG1.RecTube.memTcR LAY_n3d4s184 CS5 HS5 (K1RE1.dP LAY_n3d4s184 PC5) (K1RE1.dP LAY_n3d4s184 PG5) XR5
        K1RE1.RC1.E3IN12K3Kinds.K_P4 (decTube LAY_n3d4s184 R5) K1RE1.RC1.E3IN12K3Base.tabK 1 3 P fins ∧
      K1RE1.memT LAY_n3d4s184 CS5 HS5 K1RE1.RC1.E3IN12K3KeyB.progK K1RE1.RC1.E3IN12K3KeyB.FoK ((K1RE1.dP LAY_n3d4s184 PG5).getD 1 (0, 0))
        (XR5.getD 1 0) (NPKG1.LocK3.sgnOf R5.atoms 1) ((decTube LAY_n3d4s184 R5).keys.drop 10) P fins ∧
      (K1RE.E3.w12Kind KP).zero P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      (K1RE.E3.w12Kind KP).dom P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      ∀ j ∈ [7, 8, 10, 11], ‖fins.getD j 0 - (cenOf LAY_n3d4s184 (decTube LAY_n3d4s184 R5).cen
        (tOf LAY_n3d4s184.SC CS5 HS5 P)).getD (j - 4) 0‖ ≤ ((decTube LAY_n3d4s184 R5).rad.getD (j - 4) 0 : ℝ) /
          2 ^ LAY_n3d4s184.SC :=
  NPKG1.Fam4E3IN12K3.hTex CS5 HS5 PC5 PG5 XR5 R5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hTF5 1 (by norm_num) chk5_1 ((decTube LAY_n3d4s184 R5).keys.drop 10)
    (fun j _ => by simp) KP

theorem hTex5_2 (KP : (ℕ → ℝ) → (ℕ → ℂ) → Prop) :
    ∀ P, InBox LAY_n3d4s184.SC CS5 HS5 P → 0 < P 0 → ∃ fins : List ℂ, fins.length = 12 ∧
      NPKG1.RecTube.memTcR LAY_n3d4s184 CS5 HS5 (K1RE1.dP LAY_n3d4s184 PC5) (K1RE1.dP LAY_n3d4s184 PG5) XR5
        K1RE1.RC1.E3IN12K3Kinds.K_P4 (decTube LAY_n3d4s184 R5) K1RE1.RC1.E3IN12K3Base.tabK 2 3 P fins ∧
      K1RE1.memT LAY_n3d4s184 CS5 HS5 K1RE1.RC1.E3IN12K3KeyB.progK K1RE1.RC1.E3IN12K3KeyB.FoK ((K1RE1.dP LAY_n3d4s184 PG5).getD 2 (0, 0))
        (XR5.getD 2 0) (NPKG1.LocK3.sgnOf R5.atoms 2) ((decTube LAY_n3d4s184 R5).keys.drop 20) P fins ∧
      (K1RE.E3.w12Kind KP).zero P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      (K1RE.E3.w12Kind KP).dom P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      ∀ j ∈ [7, 8, 10, 11], ‖fins.getD j 0 - (cenOf LAY_n3d4s184 (decTube LAY_n3d4s184 R5).cen
        (tOf LAY_n3d4s184.SC CS5 HS5 P)).getD (j - 4) 0‖ ≤ ((decTube LAY_n3d4s184 R5).rad.getD (j - 4) 0 : ℝ) /
          2 ^ LAY_n3d4s184.SC :=
  NPKG1.Fam4E3IN12K3.hTex CS5 HS5 PC5 PG5 XR5 R5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hTF5 2 (by norm_num) chk5_2 ((decTube LAY_n3d4s184 R5).keys.drop 20)
    (fun j _ => by simp) KP

-- record 6: E3 IN12 K3 line 3000232 class 1m
theorem chk6_0 : NPKG1.LocK3.chkK3 LAY_n3d4s184.SC R6.atoms XR6 0 = true := by decide +kernel

theorem chk6_1 : NPKG1.LocK3.chkK3 LAY_n3d4s184.SC R6.atoms XR6 1 = true := by decide +kernel

theorem chk6_2 : NPKG1.LocK3.chkK3 LAY_n3d4s184.SC R6.atoms XR6 2 = true := by decide +kernel

theorem hTF6 : ∀ f : ℕ → (ℕ → ℂ) → ℂ, (∀ j < (K1RE1.dP LAY_n3d4s184 PG6).length, ∀ b ∈ boxP LAY_n3d4s184.SC CS6 HS6,
    ‖f j b - cenAt LAY_n3d4s184 ((K1RE1.dP LAY_n3d4s184 PG6).getD j (0, 0)) b‖ ≤
      (XR6.getD j 0 : ℝ) / 2 ^ LAY_n3d4s184.SC) →
    TubeFactsG LAY_n3d4s184 CS6 HS6 (NPKG1.RecTube.psRec LAY_n3d4s184 CS6 HS6 (K1RE1.dP LAY_n3d4s184 PC6)
      (K1RE1.dP LAY_n3d4s184 PG6) f) (K1RE1.RC1.E3IN12K3Kinds.KT.getD R6.kind default) (decTube LAY_n3d4s184 R6) :=
  by
    rw [← KT_eq]
    exact fun _ hx => NPKG1.RecTube.facts_recD NPKG1.KLE3IN12K3.hLay (by decide +kernel) b6
      (kindsOK_of_b K1RE1.BRD3.E3IN12K3Kinds.KT_ok _ (by decide +kernel)) (by decide +kernel) mc6 mg6 c6 hx

theorem hTex6_0 (KP : (ℕ → ℝ) → (ℕ → ℂ) → Prop) :
    ∀ P, InBox LAY_n3d4s184.SC CS6 HS6 P → 0 < P 0 → ∃ fins : List ℂ, fins.length = 12 ∧
      NPKG1.RecTube.memTcR LAY_n3d4s184 CS6 HS6 (K1RE1.dP LAY_n3d4s184 PC6) (K1RE1.dP LAY_n3d4s184 PG6) XR6
        K1RE1.RC1.E3IN12K3Kinds.K_P4 (decTube LAY_n3d4s184 R6) K1RE1.RC1.E3IN12K3Base.tabK 0 3 P fins ∧
      K1RE1.memT LAY_n3d4s184 CS6 HS6 K1RE1.RC1.E3IN12K3KeyB.progK K1RE1.RC1.E3IN12K3KeyB.FoK ((K1RE1.dP LAY_n3d4s184 PG6).getD 0 (0, 0))
        (XR6.getD 0 0) (NPKG1.LocK3.sgnOf R6.atoms 0) (decTube LAY_n3d4s184 R6).keys P fins ∧
      (K1RE.E3.w12Kind KP).zero P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      (K1RE.E3.w12Kind KP).dom P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      ∀ j ∈ [7, 8, 10, 11], ‖fins.getD j 0 - (cenOf LAY_n3d4s184 (decTube LAY_n3d4s184 R6).cen
        (tOf LAY_n3d4s184.SC CS6 HS6 P)).getD (j - 4) 0‖ ≤ ((decTube LAY_n3d4s184 R6).rad.getD (j - 4) 0 : ℝ) /
          2 ^ LAY_n3d4s184.SC :=
  NPKG1.Fam4E3IN12K3.hTex CS6 HS6 PC6 PG6 XR6 R6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hTF6 0 (by norm_num) chk6_0 (decTube LAY_n3d4s184 R6).keys
    (fun j _ => by simp) KP

theorem hTex6_1 (KP : (ℕ → ℝ) → (ℕ → ℂ) → Prop) :
    ∀ P, InBox LAY_n3d4s184.SC CS6 HS6 P → 0 < P 0 → ∃ fins : List ℂ, fins.length = 12 ∧
      NPKG1.RecTube.memTcR LAY_n3d4s184 CS6 HS6 (K1RE1.dP LAY_n3d4s184 PC6) (K1RE1.dP LAY_n3d4s184 PG6) XR6
        K1RE1.RC1.E3IN12K3Kinds.K_P4 (decTube LAY_n3d4s184 R6) K1RE1.RC1.E3IN12K3Base.tabK 1 3 P fins ∧
      K1RE1.memT LAY_n3d4s184 CS6 HS6 K1RE1.RC1.E3IN12K3KeyB.progK K1RE1.RC1.E3IN12K3KeyB.FoK ((K1RE1.dP LAY_n3d4s184 PG6).getD 1 (0, 0))
        (XR6.getD 1 0) (NPKG1.LocK3.sgnOf R6.atoms 1) ((decTube LAY_n3d4s184 R6).keys.drop 10) P fins ∧
      (K1RE.E3.w12Kind KP).zero P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      (K1RE.E3.w12Kind KP).dom P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      ∀ j ∈ [7, 8, 10, 11], ‖fins.getD j 0 - (cenOf LAY_n3d4s184 (decTube LAY_n3d4s184 R6).cen
        (tOf LAY_n3d4s184.SC CS6 HS6 P)).getD (j - 4) 0‖ ≤ ((decTube LAY_n3d4s184 R6).rad.getD (j - 4) 0 : ℝ) /
          2 ^ LAY_n3d4s184.SC :=
  NPKG1.Fam4E3IN12K3.hTex CS6 HS6 PC6 PG6 XR6 R6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hTF6 1 (by norm_num) chk6_1 ((decTube LAY_n3d4s184 R6).keys.drop 10)
    (fun j _ => by simp) KP

theorem hTex6_2 (KP : (ℕ → ℝ) → (ℕ → ℂ) → Prop) :
    ∀ P, InBox LAY_n3d4s184.SC CS6 HS6 P → 0 < P 0 → ∃ fins : List ℂ, fins.length = 12 ∧
      NPKG1.RecTube.memTcR LAY_n3d4s184 CS6 HS6 (K1RE1.dP LAY_n3d4s184 PC6) (K1RE1.dP LAY_n3d4s184 PG6) XR6
        K1RE1.RC1.E3IN12K3Kinds.K_P4 (decTube LAY_n3d4s184 R6) K1RE1.RC1.E3IN12K3Base.tabK 2 3 P fins ∧
      K1RE1.memT LAY_n3d4s184 CS6 HS6 K1RE1.RC1.E3IN12K3KeyB.progK K1RE1.RC1.E3IN12K3KeyB.FoK ((K1RE1.dP LAY_n3d4s184 PG6).getD 2 (0, 0))
        (XR6.getD 2 0) (NPKG1.LocK3.sgnOf R6.atoms 2) ((decTube LAY_n3d4s184 R6).keys.drop 20) P fins ∧
      (K1RE.E3.w12Kind KP).zero P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      (K1RE.E3.w12Kind KP).dom P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      ∀ j ∈ [7, 8, 10, 11], ‖fins.getD j 0 - (cenOf LAY_n3d4s184 (decTube LAY_n3d4s184 R6).cen
        (tOf LAY_n3d4s184.SC CS6 HS6 P)).getD (j - 4) 0‖ ≤ ((decTube LAY_n3d4s184 R6).rad.getD (j - 4) 0 : ℝ) /
          2 ^ LAY_n3d4s184.SC :=
  NPKG1.Fam4E3IN12K3.hTex CS6 HS6 PC6 PG6 XR6 R6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hTF6 2 (by norm_num) chk6_2 ((decTube LAY_n3d4s184 R6).keys.drop 20)
    (fun j _ => by simp) KP

-- record 7: E3 IN12 K3 line 3000232 class 1m
theorem chk7_0 : NPKG1.LocK3.chkK3 LAY_n3d4s184.SC R7.atoms XR7 0 = true := by decide +kernel

theorem chk7_1 : NPKG1.LocK3.chkK3 LAY_n3d4s184.SC R7.atoms XR7 1 = true := by decide +kernel

theorem chk7_2 : NPKG1.LocK3.chkK3 LAY_n3d4s184.SC R7.atoms XR7 2 = true := by decide +kernel

theorem hTF7 : ∀ f : ℕ → (ℕ → ℂ) → ℂ, (∀ j < (K1RE1.dP LAY_n3d4s184 PG7).length, ∀ b ∈ boxP LAY_n3d4s184.SC CS7 HS7,
    ‖f j b - cenAt LAY_n3d4s184 ((K1RE1.dP LAY_n3d4s184 PG7).getD j (0, 0)) b‖ ≤
      (XR7.getD j 0 : ℝ) / 2 ^ LAY_n3d4s184.SC) →
    TubeFactsG LAY_n3d4s184 CS7 HS7 (NPKG1.RecTube.psRec LAY_n3d4s184 CS7 HS7 (K1RE1.dP LAY_n3d4s184 PC7)
      (K1RE1.dP LAY_n3d4s184 PG7) f) (K1RE1.RC1.E3IN12K3Kinds.KT.getD R7.kind default) (decTube LAY_n3d4s184 R7) :=
  by
    rw [← KT_eq]
    exact fun _ hx => NPKG1.RecTube.facts_recD NPKG1.KLE3IN12K3.hLay (by decide +kernel) b7
      (kindsOK_of_b K1RE1.BRD3.E3IN12K3Kinds.KT_ok _ (by decide +kernel)) (by decide +kernel) mc7 mg7 c7 hx

theorem hTex7_0 (KP : (ℕ → ℝ) → (ℕ → ℂ) → Prop) :
    ∀ P, InBox LAY_n3d4s184.SC CS7 HS7 P → 0 < P 0 → ∃ fins : List ℂ, fins.length = 12 ∧
      NPKG1.RecTube.memTcR LAY_n3d4s184 CS7 HS7 (K1RE1.dP LAY_n3d4s184 PC7) (K1RE1.dP LAY_n3d4s184 PG7) XR7
        K1RE1.RC1.E3IN12K3Kinds.K_P4 (decTube LAY_n3d4s184 R7) K1RE1.RC1.E3IN12K3Base.tabK 0 3 P fins ∧
      K1RE1.memT LAY_n3d4s184 CS7 HS7 K1RE1.RC1.E3IN12K3KeyB.progK K1RE1.RC1.E3IN12K3KeyB.FoK ((K1RE1.dP LAY_n3d4s184 PG7).getD 0 (0, 0))
        (XR7.getD 0 0) (NPKG1.LocK3.sgnOf R7.atoms 0) (decTube LAY_n3d4s184 R7).keys P fins ∧
      (K1RE.E3.w12Kind KP).zero P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      (K1RE.E3.w12Kind KP).dom P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      ∀ j ∈ [7, 8, 10, 11], ‖fins.getD j 0 - (cenOf LAY_n3d4s184 (decTube LAY_n3d4s184 R7).cen
        (tOf LAY_n3d4s184.SC CS7 HS7 P)).getD (j - 4) 0‖ ≤ ((decTube LAY_n3d4s184 R7).rad.getD (j - 4) 0 : ℝ) /
          2 ^ LAY_n3d4s184.SC :=
  NPKG1.Fam4E3IN12K3.hTex CS7 HS7 PC7 PG7 XR7 R7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hTF7 0 (by norm_num) chk7_0 (decTube LAY_n3d4s184 R7).keys
    (fun j _ => by simp) KP

theorem hTex7_1 (KP : (ℕ → ℝ) → (ℕ → ℂ) → Prop) :
    ∀ P, InBox LAY_n3d4s184.SC CS7 HS7 P → 0 < P 0 → ∃ fins : List ℂ, fins.length = 12 ∧
      NPKG1.RecTube.memTcR LAY_n3d4s184 CS7 HS7 (K1RE1.dP LAY_n3d4s184 PC7) (K1RE1.dP LAY_n3d4s184 PG7) XR7
        K1RE1.RC1.E3IN12K3Kinds.K_P4 (decTube LAY_n3d4s184 R7) K1RE1.RC1.E3IN12K3Base.tabK 1 3 P fins ∧
      K1RE1.memT LAY_n3d4s184 CS7 HS7 K1RE1.RC1.E3IN12K3KeyB.progK K1RE1.RC1.E3IN12K3KeyB.FoK ((K1RE1.dP LAY_n3d4s184 PG7).getD 1 (0, 0))
        (XR7.getD 1 0) (NPKG1.LocK3.sgnOf R7.atoms 1) ((decTube LAY_n3d4s184 R7).keys.drop 10) P fins ∧
      (K1RE.E3.w12Kind KP).zero P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      (K1RE.E3.w12Kind KP).dom P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      ∀ j ∈ [7, 8, 10, 11], ‖fins.getD j 0 - (cenOf LAY_n3d4s184 (decTube LAY_n3d4s184 R7).cen
        (tOf LAY_n3d4s184.SC CS7 HS7 P)).getD (j - 4) 0‖ ≤ ((decTube LAY_n3d4s184 R7).rad.getD (j - 4) 0 : ℝ) /
          2 ^ LAY_n3d4s184.SC :=
  NPKG1.Fam4E3IN12K3.hTex CS7 HS7 PC7 PG7 XR7 R7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hTF7 1 (by norm_num) chk7_1 ((decTube LAY_n3d4s184 R7).keys.drop 10)
    (fun j _ => by simp) KP

theorem hTex7_2 (KP : (ℕ → ℝ) → (ℕ → ℂ) → Prop) :
    ∀ P, InBox LAY_n3d4s184.SC CS7 HS7 P → 0 < P 0 → ∃ fins : List ℂ, fins.length = 12 ∧
      NPKG1.RecTube.memTcR LAY_n3d4s184 CS7 HS7 (K1RE1.dP LAY_n3d4s184 PC7) (K1RE1.dP LAY_n3d4s184 PG7) XR7
        K1RE1.RC1.E3IN12K3Kinds.K_P4 (decTube LAY_n3d4s184 R7) K1RE1.RC1.E3IN12K3Base.tabK 2 3 P fins ∧
      K1RE1.memT LAY_n3d4s184 CS7 HS7 K1RE1.RC1.E3IN12K3KeyB.progK K1RE1.RC1.E3IN12K3KeyB.FoK ((K1RE1.dP LAY_n3d4s184 PG7).getD 2 (0, 0))
        (XR7.getD 2 0) (NPKG1.LocK3.sgnOf R7.atoms 2) ((decTube LAY_n3d4s184 R7).keys.drop 20) P fins ∧
      (K1RE.E3.w12Kind KP).zero P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      (K1RE.E3.w12Kind KP).dom P (NPKG1.BrE3IN12K3.Sz P fins) ∧
      ∀ j ∈ [7, 8, 10, 11], ‖fins.getD j 0 - (cenOf LAY_n3d4s184 (decTube LAY_n3d4s184 R7).cen
        (tOf LAY_n3d4s184.SC CS7 HS7 P)).getD (j - 4) 0‖ ≤ ((decTube LAY_n3d4s184 R7).rad.getD (j - 4) 0 : ℝ) /
          2 ^ LAY_n3d4s184.SC :=
  NPKG1.Fam4E3IN12K3.hTex CS7 HS7 PC7 PG7 XR7 R7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hTF7 2 (by norm_num) chk7_2 ((decTube LAY_n3d4s184 R7).keys.drop 20)
    (fun j _ => by simp) KP

end K1RE1.BRD3.E3IN12K3F0057

#print axioms K1RE1.BRD3.E3IN12K3F0057.hTex0_0
#print axioms K1RE1.BRD3.E3IN12K3F0057.hTex0_1
#print axioms K1RE1.BRD3.E3IN12K3F0057.hTex0_2
#print axioms K1RE1.BRD3.E3IN12K3F0057.hTex1_0
#print axioms K1RE1.BRD3.E3IN12K3F0057.hTex1_1
#print axioms K1RE1.BRD3.E3IN12K3F0057.hTex1_2
#print axioms K1RE1.BRD3.E3IN12K3F0057.hTex2_0
#print axioms K1RE1.BRD3.E3IN12K3F0057.hTex2_1
#print axioms K1RE1.BRD3.E3IN12K3F0057.hTex2_2
#print axioms K1RE1.BRD3.E3IN12K3F0057.hTex3_0
#print axioms K1RE1.BRD3.E3IN12K3F0057.hTex3_1
#print axioms K1RE1.BRD3.E3IN12K3F0057.hTex3_2
#print axioms K1RE1.BRD3.E3IN12K3F0057.hTex4_0
#print axioms K1RE1.BRD3.E3IN12K3F0057.hTex4_1
#print axioms K1RE1.BRD3.E3IN12K3F0057.hTex4_2
#print axioms K1RE1.BRD3.E3IN12K3F0057.hTex5_0
#print axioms K1RE1.BRD3.E3IN12K3F0057.hTex5_1
#print axioms K1RE1.BRD3.E3IN12K3F0057.hTex5_2
#print axioms K1RE1.BRD3.E3IN12K3F0057.hTex6_0
#print axioms K1RE1.BRD3.E3IN12K3F0057.hTex6_1
#print axioms K1RE1.BRD3.E3IN12K3F0057.hTex6_2
#print axioms K1RE1.BRD3.E3IN12K3F0057.hTex7_0
#print axioms K1RE1.BRD3.E3IN12K3F0057.hTex7_1
#print axioms K1RE1.BRD3.E3IN12K3F0057.hTex7_2

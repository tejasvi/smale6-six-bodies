import E1FR.F2.PT.R700800_0
import E1FR.F2.PT.R700800_1
import E1FR.F2.PT.R700800_2

set_option autoImplicit false
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-! # E1FR.F2.Row.R700800 (e1Free1 e1f_row_emit_v5.py, 2026-12-23; INPUT 3, hD, fold rows with pairs; certificates: famLoWin1, place F2_700800b2): fold row 700800 of hD (class 2, branch 0, scheme D): 3 parts; the tiles cover the branch on every cell inside the row box. Standard axioms only. -/

namespace E1FR.F2.Row.R700800

open HA1.GK HA1.GK.TM2 L8B.F1.Iv RCLOC RCLOC.EdgeW C143L1 GBQ1E1C WCC1 WDL1 WT1L GPH1 K2PL1 HDP1 MixTMKits5 FLW494 E1FR.F2.RB.R700800

def PBf : Nat → LBoxK
  | 0 => E1FR.F2.PT.R700800_0.PB
  | 1 => E1FR.F2.PT.R700800_1.PB
  | 2 => E1FR.F2.PT.R700800_2.PB
  | _ => TB
def pt : PTree := (.cut 0 414535492491953014535077 (.cut 0 370957113741300028079332 (.part 1) (.part 2)) (.part 0))
theorem pt_ok : E1FR.ptL D PBf 3 pt TB = true := by decide +kernel
noncomputable def Lf (Wc : ℝ → ℝ → Prop) {Cell : ℝ → ℝ → ℝ → Prop} (hC : ∀ ρ2 ρ3 τ, Cell ρ2 ρ3 τ → A2FB1.PF.InDBox D ρ2 ρ3 τ) (hBr : BranchRoots3P Wc 2 BrT Cell) : Nat → List TileU
  | 0 => [E1FR.F2.PT.R700800_0.tile Wc hC hBr]
  | 1 => [E1FR.F2.PT.R700800_1.tile Wc hC hBr]
  | 2 => [E1FR.F2.PT.R700800_2.tile Wc hC hBr]
  | _ => []
/-- the tiles of the row -/
noncomputable def tiles (Wc : ℝ → ℝ → Prop) {Cell : ℝ → ℝ → ℝ → Prop} (hC : ∀ ρ2 ρ3 τ, Cell ρ2 ρ3 τ → A2FB1.PF.InDBox D ρ2 ρ3 τ) (hBr : BranchRoots3P Wc 2 BrT Cell) : List TileU := [E1FR.F2.PT.R700800_0.tile Wc hC hBr, E1FR.F2.PT.R700800_1.tile Wc hC hBr, E1FR.F2.PT.R700800_2.tile Wc hC hBr]
theorem hM (Wc : ℝ → ℝ → Prop) {Cell : ℝ → ℝ → ℝ → Prop} (hC : ∀ ρ2 ρ3 τ, Cell ρ2 ρ3 τ → A2FB1.PF.InDBox D ρ2 ρ3 τ) (hBr : BranchRoots3P Wc 2 BrT Cell) : ∀ i, i < 3 → ∀ T ∈ Lf Wc hC hBr i, T ∈ tiles Wc hC hBr := by
  intro i hi T hT
  interval_cases i
  · rw [List.mem_singleton.mp (show T ∈ [E1FR.F2.PT.R700800_0.tile Wc hC hBr] from hT)]; exact List.Mem.head _
  · rw [List.mem_singleton.mp (show T ∈ [E1FR.F2.PT.R700800_1.tile Wc hC hBr] from hT)]; exact List.Mem.tail _ (List.Mem.head _)
  · rw [List.mem_singleton.mp (show T ∈ [E1FR.F2.PT.R700800_2.tile Wc hC hBr] from hT)]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
theorem hCv (Wc : ℝ → ℝ → Prop) {Cell : ℝ → ℝ → ℝ → Prop} (hC : ∀ ρ2 ρ3 τ, Cell ρ2 ρ3 τ → A2FB1.PF.InDBox D ρ2 ρ3 τ) (hBr : BranchRoots3P Wc 2 BrT Cell) : ∀ i, i < 3 → BranchCovU 2 Wc BrT 0 (Lf Wc hC hBr i) (fun ρ2 ρ3 τ => Cell ρ2 ρ3 τ ∧ cornRegK (PBf i) ρ2 ρ3 τ) := by
  intro i hi
  interval_cases i
  · exact E1FR.F2.PT.R700800_0.cov Wc hC hBr
  · exact E1FR.F2.PT.R700800_1.cov Wc hC hBr
  · exact E1FR.F2.PT.R700800_2.cov Wc hC hBr

/-- **row 700800: the tiles cover branch 0 of the tile family on every cell inside the row box** -/
theorem covT (Wc : ℝ → ℝ → Prop) {Cell : ℝ → ℝ → ℝ → Prop} (hC : ∀ ρ2 ρ3 τ, Cell ρ2 ρ3 τ → A2FB1.PF.InDBox D ρ2 ρ3 τ) (hBr : BranchRoots3P Wc 2 BrT Cell) : GPH1.BranchCovU 2 Wc BrT 0 (tiles Wc hC hBr) Cell :=
  E1FR.branchCov_partsH hD hHolds hC PBf 3 (Lf Wc hC hBr) (tiles Wc hC hBr) pt pt_ok (hM Wc hC hBr) (hCv Wc hC hBr)

/-- **row 700800: one root of branch 0 at every point of the row box** (for `WT1L.branchRoots3P_of`) -/
theorem exT (Wc : ℝ → ℝ → Prop) : WT1L.RootEx3P Wc 2 BrT 0 (A2FB1.PF.InDBox D) Set.univ (fun _ _ _ => True) :=
  E1FR.root_partsH hD hHolds PBf 3 pt pt_ok (fun _ => Set.univ) (fun _ _ _ _ => True) (by
    intro i hi
    interval_cases i
    · exact E1FR.F2.PT.R700800_0.rt Wc
    · exact E1FR.F2.PT.R700800_1.rt Wc
    · exact E1FR.F2.PT.R700800_2.rt Wc)

/-- **row 700800: the same tiles cover branch 0 of the TABLE family of the row** -/
theorem cov (Wc : ℝ → ℝ → Prop) {Cell : ℝ → ℝ → ℝ → Prop} (hC : ∀ ρ2 ρ3 τ, Cell ρ2 ρ3 τ → A2FB1.PF.InDBox D ρ2 ρ3 τ) (hBr : BranchRoots3P Wc 2 Br Cell) : GPH1.BranchCovU 2 Wc Br 0 (tiles Wc hC (E1FR.br_mono hLe hBr)) Cell :=
  E1FR.cov_mono hLe (covT Wc hC (E1FR.br_mono hLe hBr))

end E1FR.F2.Row.R700800

#print axioms E1FR.F2.Row.R700800.covT
#print axioms E1FR.F2.Row.R700800.exT
#print axioms E1FR.F2.Row.R700800.cov

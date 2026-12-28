import HUTMP0_L12Tbl_race147i_v1

-- fix_tpok_v1.py (race147i, 2026-12-02): point line (orders 0/0): tp padded to 3 entries / TpOK at 3 (TblChk fix)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! # HUTMP0_L12TblChk_race147i_v1 (race147i, gen_tm_line_v4.py): TblOK of the two tables of line P0_L12 -/

namespace HUTM.P0_L12
open L8B.K5G L8B.ChKey L8B.CountLe C127Asm.HULit HUTM

theorem tauOK : (0 : ℝ) ≤ tau := by unfold tau; positivity
theorem tpOK : TpOK tp tau 3 := tpOK_of_nat tp tauN 3 (by decide)
theorem magsOK : ∀ i : Fin 12, ∀ x ∈ bsL.getD i [], x.b.mag ≤ x.m := by decide +kernel

theorem hbaseV : ∀ i : Fin 12, (baseV i).c.length ≤ nV ∧ TMEncl (baseV i) tau (fun t => xpt t i) := by
  intro i
  refine ⟨trunc_length _ _ _, encl_base (bsL.getD i []) tauOK (tpOK_le tpOK ?_) (magsOK i)⟩
  fin_cases i <;> decide
theorem h0V : ∀ i : Fin 12, tmsub oneTM (tent tblV i 0) = true ∧ (tent tblV i 0).c.length ≤ nV := by decide +kernel
theorem hsV_0 : ∀ a, a < 14 → tmsub (TM.mul nV tp (tent tblV 0 a) (baseV 0)) (tent tblV 0 (a + 1)) = true ∧ (tent tblV 0 (a + 1)).c.length ≤ nV := by decide +kernel
theorem hsV_1 : ∀ a, a < 14 → tmsub (TM.mul nV tp (tent tblV 1 a) (baseV 1)) (tent tblV 1 (a + 1)) = true ∧ (tent tblV 1 (a + 1)).c.length ≤ nV := by decide +kernel
theorem hsV_2 : ∀ a, a < 14 → tmsub (TM.mul nV tp (tent tblV 2 a) (baseV 2)) (tent tblV 2 (a + 1)) = true ∧ (tent tblV 2 (a + 1)).c.length ≤ nV := by decide +kernel
theorem hsV_3 : ∀ a, a < 14 → tmsub (TM.mul nV tp (tent tblV 3 a) (baseV 3)) (tent tblV 3 (a + 1)) = true ∧ (tent tblV 3 (a + 1)).c.length ≤ nV := by decide +kernel
theorem hsV_4 : ∀ a, a < 14 → tmsub (TM.mul nV tp (tent tblV 4 a) (baseV 4)) (tent tblV 4 (a + 1)) = true ∧ (tent tblV 4 (a + 1)).c.length ≤ nV := by decide +kernel
theorem hsV_5 : ∀ a, a < 14 → tmsub (TM.mul nV tp (tent tblV 5 a) (baseV 5)) (tent tblV 5 (a + 1)) = true ∧ (tent tblV 5 (a + 1)).c.length ≤ nV := by decide +kernel
theorem hsV_6 : ∀ a, a < 14 → tmsub (TM.mul nV tp (tent tblV 6 a) (baseV 6)) (tent tblV 6 (a + 1)) = true ∧ (tent tblV 6 (a + 1)).c.length ≤ nV := by decide +kernel
theorem hsV_7 : ∀ a, a < 14 → tmsub (TM.mul nV tp (tent tblV 7 a) (baseV 7)) (tent tblV 7 (a + 1)) = true ∧ (tent tblV 7 (a + 1)).c.length ≤ nV := by decide +kernel
theorem hsV_8 : ∀ a, a < 14 → tmsub (TM.mul nV tp (tent tblV 8 a) (baseV 8)) (tent tblV 8 (a + 1)) = true ∧ (tent tblV 8 (a + 1)).c.length ≤ nV := by decide +kernel
theorem hsV_9 : ∀ a, a < 14 → tmsub (TM.mul nV tp (tent tblV 9 a) (baseV 9)) (tent tblV 9 (a + 1)) = true ∧ (tent tblV 9 (a + 1)).c.length ≤ nV := by decide +kernel
theorem hsV_10 : ∀ a, a < 14 → tmsub (TM.mul nV tp (tent tblV 10 a) (baseV 10)) (tent tblV 10 (a + 1)) = true ∧ (tent tblV 10 (a + 1)).c.length ≤ nV := by decide +kernel
theorem hsV_11 : ∀ a, a < 14 → tmsub (TM.mul nV tp (tent tblV 11 a) (baseV 11)) (tent tblV 11 (a + 1)) = true ∧ (tent tblV 11 (a + 1)).c.length ≤ nV := by decide +kernel
theorem hstepV : ∀ i : Fin 12, ∀ a, a < 14 → tmsub (TM.mul nV tp (tent tblV i a) (baseV i)) (tent tblV i (a + 1)) = true ∧ (tent tblV i (a + 1)).c.length ≤ nV := by
  intro i
  fin_cases i
  · exact hsV_0
  · exact hsV_1
  · exact hsV_2
  · exact hsV_3
  · exact hsV_4
  · exact hsV_5
  · exact hsV_6
  · exact hsV_7
  · exact hsV_8
  · exact hsV_9
  · exact hsV_10
  · exact hsV_11
theorem tpOKV : TpOK tp tau (2 * nV) := tpOK_le tpOK (by decide)
theorem tblOKV : TblOK nV tau tblV xpt 14 := tblOK_of_checks tauOK tpOKV baseV hbaseV h0V hstepV

theorem hbaseJ : ∀ i : Fin 12, (baseJ i).c.length ≤ nJ ∧ TMEncl (baseJ i) tau (fun t => xpt t i) := by
  intro i
  refine ⟨trunc_length _ _ _, encl_base (bsL.getD i []) tauOK (tpOK_le tpOK ?_) (magsOK i)⟩
  fin_cases i <;> decide
theorem h0J : ∀ i : Fin 12, tmsub oneTM (tent tblJ i 0) = true ∧ (tent tblJ i 0).c.length ≤ nJ := by decide +kernel
theorem hsJ_0 : ∀ a, a < 14 → tmsub (TM.mul nJ tp (tent tblJ 0 a) (baseJ 0)) (tent tblJ 0 (a + 1)) = true ∧ (tent tblJ 0 (a + 1)).c.length ≤ nJ := by decide +kernel
theorem hsJ_1 : ∀ a, a < 14 → tmsub (TM.mul nJ tp (tent tblJ 1 a) (baseJ 1)) (tent tblJ 1 (a + 1)) = true ∧ (tent tblJ 1 (a + 1)).c.length ≤ nJ := by decide +kernel
theorem hsJ_2 : ∀ a, a < 14 → tmsub (TM.mul nJ tp (tent tblJ 2 a) (baseJ 2)) (tent tblJ 2 (a + 1)) = true ∧ (tent tblJ 2 (a + 1)).c.length ≤ nJ := by decide +kernel
theorem hsJ_3 : ∀ a, a < 14 → tmsub (TM.mul nJ tp (tent tblJ 3 a) (baseJ 3)) (tent tblJ 3 (a + 1)) = true ∧ (tent tblJ 3 (a + 1)).c.length ≤ nJ := by decide +kernel
theorem hsJ_4 : ∀ a, a < 14 → tmsub (TM.mul nJ tp (tent tblJ 4 a) (baseJ 4)) (tent tblJ 4 (a + 1)) = true ∧ (tent tblJ 4 (a + 1)).c.length ≤ nJ := by decide +kernel
theorem hsJ_5 : ∀ a, a < 14 → tmsub (TM.mul nJ tp (tent tblJ 5 a) (baseJ 5)) (tent tblJ 5 (a + 1)) = true ∧ (tent tblJ 5 (a + 1)).c.length ≤ nJ := by decide +kernel
theorem hsJ_6 : ∀ a, a < 14 → tmsub (TM.mul nJ tp (tent tblJ 6 a) (baseJ 6)) (tent tblJ 6 (a + 1)) = true ∧ (tent tblJ 6 (a + 1)).c.length ≤ nJ := by decide +kernel
theorem hsJ_7 : ∀ a, a < 14 → tmsub (TM.mul nJ tp (tent tblJ 7 a) (baseJ 7)) (tent tblJ 7 (a + 1)) = true ∧ (tent tblJ 7 (a + 1)).c.length ≤ nJ := by decide +kernel
theorem hsJ_8 : ∀ a, a < 14 → tmsub (TM.mul nJ tp (tent tblJ 8 a) (baseJ 8)) (tent tblJ 8 (a + 1)) = true ∧ (tent tblJ 8 (a + 1)).c.length ≤ nJ := by decide +kernel
theorem hsJ_9 : ∀ a, a < 14 → tmsub (TM.mul nJ tp (tent tblJ 9 a) (baseJ 9)) (tent tblJ 9 (a + 1)) = true ∧ (tent tblJ 9 (a + 1)).c.length ≤ nJ := by decide +kernel
theorem hsJ_10 : ∀ a, a < 14 → tmsub (TM.mul nJ tp (tent tblJ 10 a) (baseJ 10)) (tent tblJ 10 (a + 1)) = true ∧ (tent tblJ 10 (a + 1)).c.length ≤ nJ := by decide +kernel
theorem hsJ_11 : ∀ a, a < 14 → tmsub (TM.mul nJ tp (tent tblJ 11 a) (baseJ 11)) (tent tblJ 11 (a + 1)) = true ∧ (tent tblJ 11 (a + 1)).c.length ≤ nJ := by decide +kernel
theorem hstepJ : ∀ i : Fin 12, ∀ a, a < 14 → tmsub (TM.mul nJ tp (tent tblJ i a) (baseJ i)) (tent tblJ i (a + 1)) = true ∧ (tent tblJ i (a + 1)).c.length ≤ nJ := by
  intro i
  fin_cases i
  · exact hsJ_0
  · exact hsJ_1
  · exact hsJ_2
  · exact hsJ_3
  · exact hsJ_4
  · exact hsJ_5
  · exact hsJ_6
  · exact hsJ_7
  · exact hsJ_8
  · exact hsJ_9
  · exact hsJ_10
  · exact hsJ_11
theorem tpOKJ : TpOK tp tau (2 * nJ) := tpOK_le tpOK (by decide)
theorem tblOKJ : TblOK nJ tau tblJ xpt 14 := tblOK_of_checks tauOK tpOKJ baseJ hbaseJ h0J hstepJ

end HUTM.P0_L12

#print axioms HUTM.P0_L12.tblOKV
#print axioms HUTM.P0_L12.tblOKJ

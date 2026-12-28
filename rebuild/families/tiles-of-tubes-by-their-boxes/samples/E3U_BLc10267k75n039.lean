import E3UnionKitM4_e3union1
import WE3P_BLc10267k75n039
import H2E3KT_BLc10267k75n039
import E3F1_BLc10267k75n039
import E3FA_BLc10267k75n039
import AL2E3XK_BLc10267k75n039
import E3UC_BLc10267k75n039_im_00
import E3UC_BLc10267k75n039_ip_00
import E3UC_BLc10267k75n039_iq_00
import E3UC_BLc10267k75n039_jq_00
import E3UC_BLc10267k75n039_rm_00
import E3UC_BLc10267k75n039_rp_00

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 200000

/-! E3U_BLc10267k75n039 (c25kp, e3tube/py/e3u_inst_emit_v1.py): the E3 union piece of hpAL2's pinned strip `WE3PBLc10267k75n039.P0` and my E3 tube column `BLc10267k75n039`
(p1hE1f1 column facts `WE3P_BLc10267k75n039.colFacts`, hpH2 tile kills `H2E3KT_BLc10267k75n039.col_kill`) over x2 in [(295/4096 : ℝ), (37/512 : ℝ)], x3 in [(7913/32768 : ℝ), (4005/16384 : ℝ)], and its
`HpZ1.StripCellKitV1.PieceFacts` via `E3UnionKit.pieceFacts_union3` (mode-4 strips: `E3UnionKitM4.pieceFacts_union4`) ((F1) `E3F1_BLc10267k75n039.hF`, Ku sides `E3FA_BLc10267k75n039.hFU`, strip kill `AL2E3XK_BLc10267k75n039.killB`).
Standard axioms only. -/

noncomputable section

namespace E3U_BLc10267k75n039
open Set Complex HpureE3Zone2 WallE1 WallGen WallGenP WallGenPIntK WallTube WallTube1D WallTube3 WallTubeE3AL2 WallE3UnionF WallE3UnionA
open WallTubeColX3 AL2E3Glue E3UnionKit E3UnionKitM4

theorem andL {a b : Bool} (h : (a && b) = true) : a = true := by cases a <;> simp_all
theorem andR {a b : Bool} (h : (a && b) = true) : b = true := by cases a <;> cases b <;> simp_all

/-- the E3 union piece: strip ∪ tube column -/
def piece : Set ((ℝ × ℝ) × (Fin 7 → ℂ)) :=
  AL2E3Piece.piece (rect WE3PBLc10267k75n039.P0.S.hB) (K3 WE3PBLc10267k75n039.P0.S.Kset) ∪ colPieceE3N (colTiles WE3P_BLc10267k75n039.arms)

theorem x2B_eq : WE3PBLc10267k75n039.P0.S.x2B = CBall.mk (4949278720) (4966055936) 0 0 := rfl
theorem cuts_lo : (WE3PBLc10267k75n039.P0.S.cuts3.getD 0 0 : Int) = 16594763776 := by decide
theorem cuts_hi : (WE3PBLc10267k75n039.P0.S.cuts3.getD (WE3PBLc10267k75n039.P0.S.cuts3.length - 1) 0 : Int) = 16798187520 := by decide
theorem hB_eq : WE3PBLc10267k75n039.P0.S.hB = CBall.mk (-4294967296) 4294967296 (-4294967296) 4294967296 := rfl

theorem hTk : colTiles WE3P_BLc10267k75n039.arms = H2E3KT_BLc10267k75n039.tiles := rfl

noncomputable def Vs : List TVals := [E3UD_BLc10267k75n039_rp.V2_0, E3UD_BLc10267k75n039_rm.V2_0, E3UD_BLc10267k75n039_ip.V2_0, E3UD_BLc10267k75n039_im.V2_0, E3UD_BLc10267k75n039_iq.V2_0, E3UD_BLc10267k75n039_jq.V2_0]

theorem hT : ∀ i, i < E3F1D_BLc10267k75n039.Ts.length → chkVals TE3 (E3F1D_BLc10267k75n039.Ts.getD i dT) (Vs.getD i dV) = true ∧ chkInZ (E3F1D_BLc10267k75n039.Ts.getD i dT) (Vs.getD i dV) = true := by
  intro i hi
  have hl : E3F1D_BLc10267k75n039.Ts.length = 6 := rfl
  rw [hl] at hi
  interval_cases i
  · exact ⟨andL (andL (andL (andL (andL (andL (andL (E3UC_BLc10267k75n039_rp_00.T2_0_all))))))), andR (andL (andL (andL (andL (andL (andL (E3UC_BLc10267k75n039_rp_00.T2_0_all)))))))⟩
  · exact ⟨andL (andL (andL (andL (andL (andL (andL (andL (andL (E3UC_BLc10267k75n039_rm_00.T2_0_all))))))))), andR (andL (andL (andL (andL (andL (andL (andL (andL (E3UC_BLc10267k75n039_rm_00.T2_0_all)))))))))⟩
  · exact ⟨andL (andL (andL (andL (andL (andL (andL (E3UC_BLc10267k75n039_ip_00.T2_0_all))))))), andR (andL (andL (andL (andL (andL (andL (E3UC_BLc10267k75n039_ip_00.T2_0_all)))))))⟩
  · exact ⟨andL (andL (andL (andL (andL (andL (andL (E3UC_BLc10267k75n039_im_00.T2_0_all))))))), andR (andL (andL (andL (andL (andL (andL (E3UC_BLc10267k75n039_im_00.T2_0_all)))))))⟩
  · exact ⟨andL (andL (andL (andL (andL (andL (andL (andL (E3UC_BLc10267k75n039_iq_00.T2_0_all)))))))), andR (andL (andL (andL (andL (andL (andL (andL (E3UC_BLc10267k75n039_iq_00.T2_0_all))))))))⟩
  · exact ⟨andL (andL (andL (andL (andL (andL (andL (andL (E3UC_BLc10267k75n039_jq_00.T2_0_all)))))))), andR (andL (andL (andL (andL (andL (andL (andL (E3UC_BLc10267k75n039_jq_00.T2_0_all))))))))⟩

theorem hTsW : ∀ i, i < E3F1D_BLc10267k75n039.Ts.length → ∀ m, cbSub' ((E3F1D_BLc10267k75n039.Ts.getD i dT).Zb m) ((E3F1D_BLc10267k75n039.Ts.getD i dT).Wb m) = true := by decide +kernel

theorem hTsCol : ∀ i, i < E3F1D_BLc10267k75n039.Ts.length → E3F1D_BLc10267k75n039.Ts.getD i dT ∈ colTiles WE3P_BLc10267k75n039.arms := by
  intro i hi
  have hl : E3F1D_BLc10267k75n039.Ts.length = 6 := rfl
  rw [hl] at hi
  interval_cases i
  · exact mem_col_of_tile (A := WE3P_BLc10267k75n039.arm_rp) (by simp [WE3P_BLc10267k75n039.arms]) (k := 2) (j := 0) (by decide +kernel) (by decide +kernel)
  · exact mem_col_of_tile (A := WE3P_BLc10267k75n039.arm_rm) (by simp [WE3P_BLc10267k75n039.arms]) (k := 2) (j := 0) (by decide +kernel) (by decide +kernel)
  · exact mem_col_of_tile (A := WE3P_BLc10267k75n039.arm_ip) (by simp [WE3P_BLc10267k75n039.arms]) (k := 2) (j := 0) (by decide +kernel) (by decide +kernel)
  · exact mem_col_of_tile (A := WE3P_BLc10267k75n039.arm_im) (by simp [WE3P_BLc10267k75n039.arms]) (k := 2) (j := 0) (by decide +kernel) (by decide +kernel)
  · exact mem_col_of_tile (A := WE3P_BLc10267k75n039.arm_iq) (by simp [WE3P_BLc10267k75n039.arms]) (k := 2) (j := 0) (by decide +kernel) (by decide +kernel)
  · exact mem_col_of_tile (A := WE3P_BLc10267k75n039.arm_jq) (by simp [WE3P_BLc10267k75n039.arms]) (k := 2) (j := 0) (by decide +kernel) (by decide +kernel)

theorem hrow0 : ∀ A ∈ WE3P_BLc10267k75n039.arms, ∀ j, j < A.n 0 → chkInnerB WE3PBLc10267k75n039.P0.S (A.tile 0 j).T (16594763776) (16798187520) = true ∧ cbIn (A.tile 0 j).T.hB WE3PBLc10267k75n039.P0.S.hB = true := by decide +kernel

theorem pieceFacts : HpZ1.StripCellKitV1.PieceFacts (295/4096 : ℝ) (37/512 : ℝ) (7913/32768 : ℝ) (4005/16384 : ℝ) piece := by
  have hsc := scR_eq
  refine pieceFacts_union4 WE3P_BLc10267k75n039.colFacts WE3P_BLc10267k75n039.hchk WE3P_BLc10267k75n039.hrows hTk H2E3KT_BLc10267k75n039.col_kill
    WE3PBLc10267k75n039.P0 WE3PBLc10267k75n039.P0_ok WE3PBLc10267k75n039.P0_int 4294967296 hB_eq E3FAD_BLc10267k75n039.FU E3FA_BLc10267k75n039.hFU E3F1D_BLc10267k75n039.Ts Vs hT E3F1D_BLc10267k75n039.FF E3F1_BLc10267k75n039.hF hTsW hTsCol (16594763776) (16798187520) hrow0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hsc]; norm_num
  · rw [hsc]; norm_num
  · rw [hsc]; norm_num
  · rw [hsc]; norm_num
  · rw [hsc]; norm_num
  · rw [hsc]; norm_num
  · intro x hx
    rw [x2B_eq]
    show ((4949278720 : Int) : ℝ) / scR ≤ (x : ℂ).re ∧ (x : ℂ).re ≤ ((4966055936 : Int) : ℝ) / scR ∧ ((0 : Int) : ℝ) / scR ≤ (x : ℂ).im ∧
      (x : ℂ).im ≤ ((0 : Int) : ℝ) / scR
    simp only [Complex.ofReal_re, Complex.ofReal_im, Int.cast_zero, zero_div, le_refl, and_true]
    rw [hsc]; obtain ⟨h1, h2⟩ := hx; constructor <;> push_cast <;> linarith
  · intro y hy
    rw [cuts_lo, cuts_hi, hsc]; obtain ⟨h1, h2⟩ := hy; constructor <;> push_cast <;> linarith
  · intro s hsc' hx hy h Y hne hhB hY hz
    exact AL2E3XK_BLc10267k75n039.killB s hsc' ⟨hx.1, hx.2, hy.1, hy.2⟩ h Y hne hhB hY hz

end E3U_BLc10267k75n039

end

#print axioms E3U_BLc10267k75n039.pieceFacts


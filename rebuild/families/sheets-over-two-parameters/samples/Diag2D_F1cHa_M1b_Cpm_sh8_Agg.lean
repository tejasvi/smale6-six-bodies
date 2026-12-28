import HpureDiagSeamSplit_v1
import Diag2D_F1cHa_M1b_Cpm_sh8_B00
import Diag2D_F1cHa_M1b_Cpm_sh8_S00

set_option Elab.async false


namespace Diag2D_F1cHa_M1b_Cpm_sh8_Agg
open HpureTM3ProtoV3 HpureTM3ChainV1 HpureDiagTM5V1 HpureDiagShardsV1 HpureDiagSeamSplitV1

private noncomputable def node_0 : SheetTree := SheetTree.splitY (226673591177742970257408) Diag2D_F1cHa_M1b_Cpm_sh8_se00.sub Diag2D_F1cHa_M1b_Cpm_sh8_se01.sub
private theorem hOrd_0 : (L8B.F1.Geo.ilt (151115727451828646838272) (226673591177742970257408) && L8B.F1.Geo.ilt (226673591177742970257408) (302231454903657293676544)) = true := by decide +kernel
private theorem hBox_0 : node_0.checkBox (2455630571092215511121920) (2568967366681086996250624) (151115727451828646838272) (302231454903657293676544) = true :=
  checkBox_splitY (226673591177742970257408) (2455630571092215511121920) (2568967366681086996250624) (151115727451828646838272) (302231454903657293676544) Diag2D_F1cHa_M1b_Cpm_sh8_se00.sub Diag2D_F1cHa_M1b_Cpm_sh8_se01.sub hOrd_0 Diag2D_F1cHa_M1b_Cpm_sh8_se00.hBox Diag2D_F1cHa_M1b_Cpm_sh8_se01.hBox
private theorem hCut_0 : checkSeamStripYFuel (Diag2D_F1cHa_M1b_Cpm_sh8_se00.sub.topEdge.length + Diag2D_F1cHa_M1b_Cpm_sh8_se01.sub.botEdge.length + 1) Diag2D_F1cHa_M1b_Cpm_sh8_se00.sub.topEdge Diag2D_F1cHa_M1b_Cpm_sh8_se01.sub.botEdge (2455630571092215511121920) (2568967366681086996250624) = true := by decide +kernel
private theorem hSeams_0 : checkSeamsFuel node_0 (2455630571092215511121920) (2568967366681086996250624) (151115727451828646838272) (302231454903657293676544) = true :=
  checkSeamsFuel_splitY (226673591177742970257408) (2455630571092215511121920) (2568967366681086996250624) (151115727451828646838272) (302231454903657293676544) Diag2D_F1cHa_M1b_Cpm_sh8_se00.sub Diag2D_F1cHa_M1b_Cpm_sh8_se01.sub Diag2D_F1cHa_M1b_Cpm_sh8_se00.hSeams Diag2D_F1cHa_M1b_Cpm_sh8_se01.hSeams hCut_0
noncomputable def tr : SheetTree := node_0
private theorem hAll : diagTileBatchOk DiagChart.Cpm tr.leaves = true := (diagTileBatchOk_append DiagChart.Cpm ((Diag2D_F1cHa_M1b_Cpm_sh8_b00.batch ++ Diag2D_F1cHa_M1b_Cpm_sh8_b01.batch) ++ Diag2D_F1cHa_M1b_Cpm_sh8_b02.batch) Diag2D_F1cHa_M1b_Cpm_sh8_b03.batch (diagTileBatchOk_append DiagChart.Cpm (Diag2D_F1cHa_M1b_Cpm_sh8_b00.batch ++ Diag2D_F1cHa_M1b_Cpm_sh8_b01.batch) Diag2D_F1cHa_M1b_Cpm_sh8_b02.batch (diagTileBatchOk_append DiagChart.Cpm Diag2D_F1cHa_M1b_Cpm_sh8_b00.batch Diag2D_F1cHa_M1b_Cpm_sh8_b01.batch Diag2D_F1cHa_M1b_Cpm_sh8_b00.batch_ok Diag2D_F1cHa_M1b_Cpm_sh8_b01.batch_ok) Diag2D_F1cHa_M1b_Cpm_sh8_b02.batch_ok) Diag2D_F1cHa_M1b_Cpm_sh8_b03.batch_ok)
theorem tr_ok : checkDiagCoverFuel DiagChart.Cpm tr (2455630571092215511121920) (2568967366681086996250624) (151115727451828646838272) (302231454903657293676544) = true /\
    (forall T, Membership.mem tr.leaves T -> (0 : Int) < T.hw2) /\
    (forall T, Membership.mem tr.leaves T -> Not (T.killKind = 99)) :=
  diagCover_of_parts tr (2455630571092215511121920) (2568967366681086996250624) (151115727451828646838272) (302231454903657293676544) hBox_0 hAll hSeams_0
end Diag2D_F1cHa_M1b_Cpm_sh8_Agg

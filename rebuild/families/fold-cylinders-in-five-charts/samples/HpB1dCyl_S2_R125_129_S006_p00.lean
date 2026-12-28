import HpB1dCyl_S2_R125_129_Box

set_option Elab.async false

namespace HpB1dCyl_S2_R125_129

open L8B.F1.Iv HpureTM3ProtoV3 HpureDiagTM5V1 HpureDiagFoldCylV1 HpH1FoldSeamPruneV1

theorem seam_bb_bk_150 : (foldTreeLeaves cyl.bulk).all (fun b => checkFoldSeam bk_150 b) = true :=
  bulkSeam_of_prune cyl bk_150 cyl_struct_ok cyl_boxes_in rfl rfl (by decide +kernel)
theorem seam_bb_bk_151 : (foldTreeLeaves cyl.bulk).all (fun b => checkFoldSeam bk_151 b) = true :=
  bulkSeam_of_prune cyl bk_151 cyl_struct_ok cyl_boxes_in rfl rfl (by decide +kernel)
theorem seam_bb_bk_152 : (foldTreeLeaves cyl.bulk).all (fun b => checkFoldSeam bk_152 b) = true :=
  bulkSeam_of_prune cyl bk_152 cyl_struct_ok cyl_boxes_in rfl rfl (by decide +kernel)
theorem seam_bb_bk_153 : (foldTreeLeaves cyl.bulk).all (fun b => checkFoldSeam bk_153 b) = true :=
  bulkSeam_of_prune cyl bk_153 cyl_struct_ok cyl_boxes_in rfl rfl (by decide +kernel)
theorem seam_bb_bk_154 : (foldTreeLeaves cyl.bulk).all (fun b => checkFoldSeam bk_154 b) = true :=
  bulkSeam_of_prune cyl bk_154 cyl_struct_ok cyl_boxes_in rfl rfl (by decide +kernel)

end HpB1dCyl_S2_R125_129

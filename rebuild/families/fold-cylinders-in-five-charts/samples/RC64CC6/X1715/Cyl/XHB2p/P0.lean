import RC64CC6.X1715.Cyl.XHB2p.Defs

set_option Elab.async false

namespace RC64CC6.X1715.Cyl.XHB2p

open L8B.F1.Iv HpureTM3ProtoV3 HpureDiagTM5V1 HpureDiagFoldCylV1 RC64CC6.X1715FoldCylCapV1 RC64CC6.X1715ParPartsV1

theorem bk_0_ok : checkFoldBox bk_0 = true := by decide +kernel
theorem seam_bb_bk_0 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_0 b) = true := by decide +kernel
theorem seam_be_bk_0 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_0 b) = true := by decide +kernel
theorem bk_1_ok : checkFoldBox bk_1 = true := by decide +kernel
theorem seam_bb_bk_1 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_1 b) = true := by decide +kernel
theorem seam_be_bk_1 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_1 b) = true := by decide +kernel
theorem bk_2_ok : checkFoldBox bk_2 = true := by decide +kernel
theorem seam_bb_bk_2 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_2 b) = true := by decide +kernel
theorem seam_be_bk_2 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_2 b) = true := by decide +kernel
theorem bk_3_ok : checkFoldBox bk_3 = true := by decide +kernel
theorem seam_bb_bk_3 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_3 b) = true := by decide +kernel
theorem seam_be_bk_3 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_3 b) = true := by decide +kernel
theorem bk_4_ok : checkFoldBox bk_4 = true := by decide +kernel
theorem seam_bb_bk_4 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_4 b) = true := by decide +kernel
theorem seam_be_bk_4 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_4 b) = true := by decide +kernel
theorem bk_5_ok : checkFoldBox bk_5 = true := by decide +kernel
theorem seam_bb_bk_5 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_5 b) = true := by decide +kernel
theorem seam_be_bk_5 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_5 b) = true := by decide +kernel
theorem bk_6_ok : checkFoldBox bk_6 = true := by decide +kernel
theorem seam_bb_bk_6 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_6 b) = true := by decide +kernel
theorem seam_be_bk_6 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_6 b) = true := by decide +kernel
theorem bk_7_ok : checkFoldBox bk_7 = true := by decide +kernel
theorem seam_bb_bk_7 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_7 b) = true := by decide +kernel
theorem seam_be_bk_7 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_7 b) = true := by decide +kernel
theorem bk_8_ok : checkFoldBox bk_8 = true := by decide +kernel
theorem seam_bb_bk_8 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_8 b) = true := by decide +kernel
theorem seam_be_bk_8 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_8 b) = true := by decide +kernel
theorem bk_9_ok : checkFoldBox bk_9 = true := by decide +kernel
theorem seam_bb_bk_9 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_9 b) = true := by decide +kernel
theorem seam_be_bk_9 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_9 b) = true := by decide +kernel
theorem bk_10_ok : checkFoldBox bk_10 = true := by decide +kernel
theorem seam_bb_bk_10 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_10 b) = true := by decide +kernel
theorem seam_be_bk_10 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_10 b) = true := by decide +kernel
theorem bk_11_ok : checkFoldBox bk_11 = true := by decide +kernel
theorem seam_bb_bk_11 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_11 b) = true := by decide +kernel
theorem seam_be_bk_11 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_11 b) = true := by decide +kernel
theorem bk_12_ok : checkFoldBox bk_12 = true := by decide +kernel
theorem seam_bb_bk_12 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_12 b) = true := by decide +kernel
theorem seam_be_bk_12 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_12 b) = true := by decide +kernel
theorem bk_13_ok : checkFoldBox bk_13 = true := by decide +kernel
theorem seam_bb_bk_13 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_13 b) = true := by decide +kernel
theorem seam_be_bk_13 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_13 b) = true := by decide +kernel
theorem bk_14_ok : checkFoldBox bk_14 = true := by decide +kernel
theorem seam_bb_bk_14 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_14 b) = true := by decide +kernel
theorem seam_be_bk_14 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_14 b) = true := by decide +kernel
theorem bk_15_ok : checkFoldBox bk_15 = true := by decide +kernel
theorem seam_bb_bk_15 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_15 b) = true := by decide +kernel
theorem seam_be_bk_15 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_15 b) = true := by decide +kernel
theorem bk_16_ok : checkFoldBox bk_16 = true := by decide +kernel
theorem seam_bb_bk_16 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_16 b) = true := by decide +kernel
theorem seam_be_bk_16 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_16 b) = true := by decide +kernel
theorem bk_17_ok : checkFoldBox bk_17 = true := by decide +kernel
theorem seam_bb_bk_17 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_17 b) = true := by decide +kernel
theorem seam_be_bk_17 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_17 b) = true := by decide +kernel
theorem bk_18_ok : checkFoldBox bk_18 = true := by decide +kernel
theorem seam_bb_bk_18 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_18 b) = true := by decide +kernel
theorem seam_be_bk_18 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_18 b) = true := by decide +kernel
theorem bk_19_ok : checkFoldBox bk_19 = true := by decide +kernel
theorem seam_bb_bk_19 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_19 b) = true := by decide +kernel
theorem seam_be_bk_19 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_19 b) = true := by decide +kernel
theorem bk_20_ok : checkFoldBox bk_20 = true := by decide +kernel
theorem seam_bb_bk_20 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_20 b) = true := by decide +kernel
theorem seam_be_bk_20 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_20 b) = true := by decide +kernel
theorem bk_21_ok : checkFoldBox bk_21 = true := by decide +kernel
theorem seam_bb_bk_21 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_21 b) = true := by decide +kernel
theorem seam_be_bk_21 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_21 b) = true := by decide +kernel
theorem bk_22_ok : checkFoldBox bk_22 = true := by decide +kernel
theorem seam_bb_bk_22 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_22 b) = true := by decide +kernel
theorem seam_be_bk_22 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_22 b) = true := by decide +kernel
theorem bk_23_ok : checkFoldBox bk_23 = true := by decide +kernel
theorem seam_bb_bk_23 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_23 b) = true := by decide +kernel
theorem seam_be_bk_23 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_23 b) = true := by decide +kernel
theorem bk_24_ok : checkFoldBox bk_24 = true := by decide +kernel
theorem seam_bb_bk_24 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_24 b) = true := by decide +kernel
theorem seam_be_bk_24 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_24 b) = true := by decide +kernel
theorem bk_25_ok : checkFoldBox bk_25 = true := by decide +kernel
theorem seam_bb_bk_25 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_25 b) = true := by decide +kernel
theorem seam_be_bk_25 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_25 b) = true := by decide +kernel
theorem bk_26_ok : checkFoldBox bk_26 = true := by decide +kernel
theorem seam_bb_bk_26 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_26 b) = true := by decide +kernel
theorem seam_be_bk_26 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_26 b) = true := by decide +kernel
theorem bk_27_ok : checkFoldBox bk_27 = true := by decide +kernel
theorem seam_bb_bk_27 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_27 b) = true := by decide +kernel
theorem seam_be_bk_27 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_27 b) = true := by decide +kernel
theorem bk_28_ok : checkFoldBox bk_28 = true := by decide +kernel
theorem seam_bb_bk_28 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_28 b) = true := by decide +kernel
theorem seam_be_bk_28 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_28 b) = true := by decide +kernel
theorem bk_29_ok : checkFoldBox bk_29 = true := by decide +kernel
theorem seam_bb_bk_29 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_29 b) = true := by decide +kernel
theorem seam_be_bk_29 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_29 b) = true := by decide +kernel
theorem bk_30_ok : checkFoldBox bk_30 = true := by decide +kernel
theorem seam_bb_bk_30 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_30 b) = true := by decide +kernel
theorem seam_be_bk_30 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_30 b) = true := by decide +kernel
theorem bk_31_ok : checkFoldBox bk_31 = true := by decide +kernel
theorem seam_bb_bk_31 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_31 b) = true := by decide +kernel
theorem seam_be_bk_31 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_31 b) = true := by decide +kernel
theorem bk_32_ok : checkFoldBox bk_32 = true := by decide +kernel
theorem seam_bb_bk_32 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_32 b) = true := by decide +kernel
theorem seam_be_bk_32 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_32 b) = true := by decide +kernel
theorem bk_33_ok : checkFoldBox bk_33 = true := by decide +kernel
theorem seam_bb_bk_33 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_33 b) = true := by decide +kernel
theorem seam_be_bk_33 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_33 b) = true := by decide +kernel
theorem bk_34_ok : checkFoldBox bk_34 = true := by decide +kernel
theorem seam_bb_bk_34 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_34 b) = true := by decide +kernel
theorem seam_be_bk_34 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_34 b) = true := by decide +kernel
theorem bk_35_ok : checkFoldBox bk_35 = true := by decide +kernel
theorem seam_bb_bk_35 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_35 b) = true := by decide +kernel
theorem seam_be_bk_35 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_35 b) = true := by decide +kernel
theorem bk_36_ok : checkFoldBox bk_36 = true := by decide +kernel
theorem seam_bb_bk_36 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_36 b) = true := by decide +kernel
theorem seam_be_bk_36 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_36 b) = true := by decide +kernel
theorem bk_37_ok : checkFoldBox bk_37 = true := by decide +kernel
theorem seam_bb_bk_37 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_37 b) = true := by decide +kernel
theorem seam_be_bk_37 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_37 b) = true := by decide +kernel
theorem bk_38_ok : checkFoldBox bk_38 = true := by decide +kernel
theorem seam_bb_bk_38 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_38 b) = true := by decide +kernel
theorem seam_be_bk_38 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_38 b) = true := by decide +kernel
theorem bk_39_ok : checkFoldBox bk_39 = true := by decide +kernel
theorem seam_bb_bk_39 : (foldTreeLeaves cyl_XHB2p.bulk).all (fun b => checkFoldSeam bk_39 b) = true := by decide +kernel
theorem seam_be_bk_39 : (foldCylEdgeLeaves cyl_XHB2p).all (fun b => checkFoldSeam bk_39 b) = true := by decide +kernel

end RC64CC6.X1715.Cyl.XHB2p

#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_0_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_0
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_0
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_1_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_1
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_1
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_2_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_2
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_2
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_3_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_3
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_3
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_4_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_4
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_4
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_5_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_5
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_5
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_6_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_6
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_6
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_7_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_7
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_7
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_8_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_8
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_8
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_9_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_9
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_9
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_10_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_10
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_10
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_11_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_11
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_11
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_12_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_12
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_12
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_13_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_13
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_13
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_14_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_14
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_14
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_15_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_15
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_15
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_16_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_16
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_16
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_17_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_17
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_17
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_18_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_18
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_18
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_19_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_19
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_19
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_20_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_20
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_20
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_21_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_21
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_21
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_22_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_22
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_22
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_23_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_23
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_23
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_24_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_24
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_24
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_25_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_25
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_25
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_26_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_26
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_26
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_27_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_27
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_27
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_28_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_28
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_28
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_29_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_29
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_29
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_30_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_30
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_30
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_31_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_31
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_31
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_32_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_32
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_32
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_33_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_33
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_33
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_34_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_34
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_34
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_35_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_35
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_35
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_36_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_36
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_36
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_37_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_37
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_37
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_38_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_38
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_38
#print axioms RC64CC6.X1715.Cyl.XHB2p.bk_39_ok
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_bb_bk_39
#print axioms RC64CC6.X1715.Cyl.XHB2p.seam_be_bk_39

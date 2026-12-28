import CTK.E2V1
import CTK.SeamV1
import P2G18T.w6350q11q01s12k223.S000

set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false

namespace P2G18T.w6350q11q01s12k223.Tree
open HpureTM3ProtoV3 HpureTM3ChainV1 CTK.CheckV1 CTK.TubeV1 CTK.E2V1 CTK.LeafV1 CTK.SeamV1

noncomputable def xLo : Int := 1076699558094279108722688
noncomputable def xHi : Int := 1095589024025757689577472
noncomputable def yLo : Int := 5100155801499216830791680
noncomputable def yHi : Int := 5119045267430695411646464

noncomputable def n0 : SheetTree := SheetTree.leaf P2G18T.w6350q11q01s12k223.S000.t0

noncomputable def tr : SheetTree := n0

theorem tr_box : tr.checkBox xLo xHi yLo yHi = true := by decide +kernel

theorem n0_s : checkSeamsFuel n0 (1076699558094279108722688) (1095589024025757689577472) (5100155801499216830791680) (5119045267430695411646464) = true := seamsFuel_leaf _ _ _ _ _
theorem n0_a : AllLeaves (fun T => checkTileG R2N T = true) n0 := P2G18T.w6350q11q01s12k223.S000.t0_ok

theorem tr_seamsF : checkSeamsFuel tr xLo xHi yLo yHi = true := n0_s
theorem tr_seams : tr.checkSeams xLo xHi yLo yHi = true := checkSeamsFuel_sound tr_seamsF
theorem tr_tiles : forall T, Membership.mem tr.leaves T -> checkTileG R2N T = true :=
  allLeaves_mem tr n0_a

/-- the chart image tube of this sheet is a `ValidTubeIS4` tube on the (sub-)box -/
theorem tube_ok : HpG354L.TubeMasterV1.ValidTubeIS4 xLo xHi yLo yHi (sheetTubeC E2NC tr) :=
  sheetTubeC_validTubeIS4 E2NC tr_box tr_tiles tr_seams

end P2G18T.w6350q11q01s12k223.Tree

#print axioms P2G18T.w6350q11q01s12k223.Tree.tube_ok

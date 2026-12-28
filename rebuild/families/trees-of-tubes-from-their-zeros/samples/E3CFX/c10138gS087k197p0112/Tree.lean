import CTK.E2V1
import CTK.SeamV1
import E3CFX.c10138gS087k197p0112.S000

set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false

namespace E3CFX.c10138gS087k197p0112.Tree
open HpureTM3ProtoV3 HpureTM3ChainV1 CTK.CheckV1 CTK.TubeV1 CTK.E2V1 CTK.LeafV1 CTK.SeamV1

noncomputable def xLo : Int := 300755715377760529547264
noncomputable def xHi : Int := 300903289330350205960192
noncomputable def yLo : Int := 417237680831199493226496
noncomputable def yHi : Int := 417431371643973443518464

noncomputable def n0 : SheetTree := SheetTree.leaf E3CFX.c10138gS087k197p0112.S000.t0

noncomputable def tr : SheetTree := n0

theorem tr_box : tr.checkBox xLo xHi yLo yHi = true := by decide +kernel

theorem n0_s : checkSeamsFuel n0 (300755715377760529547264) (300903289330350205960192) (417237680831199493226496) (417431371643973443518464) = true := seamsFuel_leaf _ _ _ _ _
theorem n0_a : AllLeaves (fun T => checkTileG R2N T = true) n0 := E3CFX.c10138gS087k197p0112.S000.t0_ok

theorem tr_seamsF : checkSeamsFuel tr xLo xHi yLo yHi = true := n0_s
theorem tr_seams : tr.checkSeams xLo xHi yLo yHi = true := checkSeamsFuel_sound tr_seamsF
theorem tr_tiles : forall T, Membership.mem tr.leaves T -> checkTileG R2N T = true :=
  allLeaves_mem tr n0_a

/-- the chart image tube of this sheet is a `ValidTubeIS4` tube on the (sub-)box -/
theorem tube_ok : HpG354L.TubeMasterV1.ValidTubeIS4 xLo xHi yLo yHi (sheetTubeC E2NC tr) :=
  sheetTubeC_validTubeIS4 E2NC tr_box tr_tiles tr_seams

end E3CFX.c10138gS087k197p0112.Tree

#print axioms E3CFX.c10138gS087k197p0112.Tree.tube_ok

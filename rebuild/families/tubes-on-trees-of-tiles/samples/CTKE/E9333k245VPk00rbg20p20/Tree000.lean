import CTK.E2V1
import CTK.SeamV1
import CTKE.E9333k245VPk00rbg20p20.S000

set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false

open HpureTM3ProtoV3 HpureTM3ChainV1 CTK.CheckV1 CTK.TubeV1 CTK.E2V1 CTK.LeafV1 CTK.SeamV1

namespace CTKE.E9333k245VPk00rbg20p20.QR

noncomputable def xLo : Int := 624385393406920903098368
noncomputable def xHi : Int := 626377641766881534672896
noncomputable def yLo : Int := 1831097603732704931610624
noncomputable def yHi : Int := 1836631626954817797095424

noncomputable def n0 : SheetTree := SheetTree.leaf CTKE.E9333k245VPk00rbg20p20.S000.t0

noncomputable def tr : SheetTree := n0

theorem tr_box : tr.checkBox xLo xHi yLo yHi = true := by decide +kernel

theorem n0_s : checkSeamsFuel n0 (624385393406920903098368) (626377641766881534672896) (1831097603732704931610624) (1836631626954817797095424) = true := seamsFuel_leaf _ _ _ _ _
theorem n0_a : AllLeaves (fun T => checkTileG R2 T = true) n0 := CTKE.E9333k245VPk00rbg20p20.S000.t0_ok

theorem tr_seamsF : checkSeamsFuel tr xLo xHi yLo yHi = true := n0_s
theorem tr_seams : tr.checkSeams xLo xHi yLo yHi = true := checkSeamsFuel_sound tr_seamsF
theorem tr_tiles : forall T, Membership.mem tr.leaves T -> checkTileG R2 T = true :=
  allLeaves_mem tr n0_a

theorem tube_ok : HpG354L.TubeMasterV1.ValidTubeIS4 xLo xHi yLo yHi (sheetTubeC E2C tr) :=
  sheetTubeC_validTubeIS4 E2C tr_box tr_tiles tr_seams

end CTKE.E9333k245VPk00rbg20p20.QR

#print axioms CTKE.E9333k245VPk00rbg20p20.QR.tube_ok

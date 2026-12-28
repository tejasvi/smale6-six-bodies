import CTK.E6V1
import CTK.SeamV1
import CTK.SigmaTubeV1
import P2WMME6.D9441k292H0E.Sub000

set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false

open HpureTM3ProtoV3 HpureTM3ChainV1 CTK.CheckV1 CTK.TubeV1 CTK.E6V1 CTK.LeafV1 CTK.SeamV1 CTK.SigmaTubeV1

namespace P2WMME6.D9441k292H0E.QR

noncomputable def xLo : Int := 143663242846049987985408
noncomputable def xHi : Int := 151115727451828646838272
noncomputable def yLo : Int := 1284483683340543498125312
noncomputable def yHi : Int := 1322262615203500659834880

noncomputable def n0 : SheetTree := P2WMME6.D9441k292H0E.Sub000.tr

noncomputable def tr : SheetTree := n0

theorem n0_b : n0.checkBox (143663242846049987985408) (151115727451828646838272) (1284483683340543498125312) (1322262615203500659834880) = true := P2WMME6.D9441k292H0E.Sub000.tr_box
theorem n0_s : checkSeamsFuel n0 (143663242846049987985408) (151115727451828646838272) (1284483683340543498125312) (1322262615203500659834880) = true := P2WMME6.D9441k292H0E.Sub000.tr_seamsF
theorem n0_a : AllLeaves (fun T => checkTileG CTK.E6V1.R6 T = true) n0 := P2WMME6.D9441k292H0E.Sub000.tr_a
theorem n0_z : AllLeaves (fun T => checkNZTile CTK.E6V1.nz6 T = true) n0 := P2WMME6.D9441k292H0E.Sub000.tr_z

theorem tr_box : tr.checkBox xLo xHi yLo yHi = true := n0_b
theorem tr_seamsF : checkSeamsFuel tr xLo xHi yLo yHi = true := n0_s
theorem tr_seams : tr.checkSeams xLo xHi yLo yHi = true := checkSeamsFuel_sound tr_seamsF
theorem tr_tiles : forall T, Membership.mem tr.leaves T -> checkTileG CTK.E6V1.R6 T = true :=
  allLeaves_mem tr n0_a

theorem tube_ok : HpG354L.TubeMasterV1.ValidTubeIS4 xLo xHi yLo yHi (sheetTubeC CTK.E6V1.E6C tr) :=
  sheetTubeC_validTubeIS4 CTK.E6V1.E6C tr_box tr_tiles tr_seams

theorem sig_ok : HpG354L.TubeMasterV1.ValidTubeIS4 xLo xHi yLo yHi (HpureTM3CellBridgeV3.sigmaTubeSet (sheetTubeC CTK.E6V1.E6C tr)) :=
  sigma_tube_valid CTK.E6V1.E6C tube_ok CTK.E6V1.nz6 CTK.E6V1.nz6_d0d1 (allLeaves_mem tr n0_z)

end P2WMME6.D9441k292H0E.QR

#print axioms P2WMME6.D9441k292H0E.QR.tube_ok
#print axioms P2WMME6.D9441k292H0E.QR.sig_ok

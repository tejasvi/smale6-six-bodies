import CTK.LinkV1
import CTK.E2V1
import E3CFX.c9331s2p0000k223p000.Tree
import E3CFX.c9331s2p0000k223p002.Tree
import E3CFX.c9331s2p0000k5p000.Tree
import E3CFX.c9331s2p0000k5p002.Tree

/-! rH1G9331EO087q1q1q1b_h000__h001: E3CFX -> E3CFX edge links (e3ChartFold1 ctk_linkemit_v1; point checks by ctk_ptmatch_v1). -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable section

namespace E3CFX.HYB5223srH1G9331EO087q1q1q1bh000h001.Tree

open Complex Filter Topology
open L8B.F1.Iv hiding I sq
open L8B.F1.Geo HpureTM3ProtoV3 HpureTM3SoundV3 HpureTM3CellBridgeV3
open HpureTM3ChainV1 HpureTM5ResV2 HpureTM5SoundV2 HpureF7PersistBridge HpureVirialExterior L8B.Persist
open HpureTM5CapBridgeV1 HpureTM5R3BridgeV1 HpureTM5R3V2 HpureTM5R3BridgeV2
open CTK.CheckV1 CTK.TubeV1

theorem rH1G9331EO087q1q1q1bh000h001_5 : forall z : Fin 7 -> Complex,
    IsZero2 F7_poly ((((1015141764313993803988992 : Int) : Real) / scR : Real) : Complex) ((((1813536303374533438472192 : Int) : Real) / scR : Real) : Complex) z ->
    Membership.mem (CTK.TubeV1.sheetTubeC CTK.E2V1.E2NC E3CFX.c9331s2p0000k5p000.Tree.tr) (Prod.mk (Prod.mk (((1015141764313993803988992 : Int) : Real) / scR) (((1813536303374533438472192 : Int) : Real) / scR)) z) ->
    Membership.mem (CTK.TubeV1.sheetTubeC CTK.E2V1.E2NC E3CFX.c9331s2p0000k5p002.Tree.tr) (Prod.mk (Prod.mk (((1015141764313993803988992 : Int) : Real) / scR) (((1813536303374533438472192 : Int) : Real) / scR)) z) :=
  CTK.LinkV1.ctk_link_pt_same CTK.E2V1.E2NC (px := 1015141764313993803988992) (py := 1813536303374533438472192)
    E3CFX.c9331s2p0000k5p000.Tree.tr_box E3CFX.c9331s2p0000k5p000.Tree.tr_tiles
    E3CFX.c9331s2p0000k5p000.Tree.tr_seams E3CFX.c9331s2p0000k5p002.Tree.tr_tiles
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem rH1G9331EO087q1q1q1bh000h001_223 : forall z : Fin 7 -> Complex,
    IsZero2 F7_poly ((((1015141764313993803988992 : Int) : Real) / scR : Real) : Complex) ((((1813536303374533438472192 : Int) : Real) / scR : Real) : Complex) z ->
    Membership.mem (CTK.TubeV1.sheetTubeC CTK.E2V1.E2NC E3CFX.c9331s2p0000k223p000.Tree.tr) (Prod.mk (Prod.mk (((1015141764313993803988992 : Int) : Real) / scR) (((1813536303374533438472192 : Int) : Real) / scR)) z) ->
    Membership.mem (CTK.TubeV1.sheetTubeC CTK.E2V1.E2NC E3CFX.c9331s2p0000k223p002.Tree.tr) (Prod.mk (Prod.mk (((1015141764313993803988992 : Int) : Real) / scR) (((1813536303374533438472192 : Int) : Real) / scR)) z) :=
  CTK.LinkV1.ctk_link_pt_same CTK.E2V1.E2NC (px := 1015141764313993803988992) (py := 1813536303374533438472192)
    E3CFX.c9331s2p0000k223p000.Tree.tr_box E3CFX.c9331s2p0000k223p000.Tree.tr_tiles
    E3CFX.c9331s2p0000k223p000.Tree.tr_seams E3CFX.c9331s2p0000k223p002.Tree.tr_tiles
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end E3CFX.HYB5223srH1G9331EO087q1q1q1bh000h001.Tree

#print axioms E3CFX.HYB5223srH1G9331EO087q1q1q1bh000h001.Tree.rH1G9331EO087q1q1q1bh000h001_5
#print axioms E3CFX.HYB5223srH1G9331EO087q1q1q1bh000h001.Tree.rH1G9331EO087q1q1q1bh000h001_223

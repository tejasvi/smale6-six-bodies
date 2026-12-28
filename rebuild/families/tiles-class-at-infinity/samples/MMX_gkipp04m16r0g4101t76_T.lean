import MMEXT.TileAuxXV1M
import MmDisc1.TileAuxV2M
import MMX_gkipp04m16r0g4101t76_P
import MMX_gkipp04m16r0g4101t76_L

set_option autoImplicit false
set_option maxRecDepth 100000

/-! The tile: special tile inf+, F3 box +4-16, cell m1c 489894707 m2c 100663299 hq 1342180 T in [67109618, 70821464] over 2^30 (p2escLean1 py/mm_special_v2.py). -/

namespace MMX.gkipp04m16r0g4101t76

open PTMGb1 PTMF3Leaf

noncomputable section

noncomputable def TB : List D3PTM.NP2.TubeF := [⟨0, ⟨false, false, false⟩, C0_cen, C0_rad, C0_Y, C0_seed, D3PTM.NP2.KEvF.u ⟨1, (nat_lit 25719029674308914), (nat_lit 24612409393791778), (nat_lit 1107548550863411174)⟩⟩, ⟨0, ⟨false, false, false⟩, C1_cen, C1_rad, C1_Y, C1_seed, D3PTM.NP2.KEvF.u ⟨1, (nat_lit 25719029746308435), (nat_lit 24612409248633022), (nat_lit 1105390879999854932)⟩⟩, ⟨0, ⟨false, false, false⟩, C2_cen, C2_rad, C2_Y, C2_seed, D3PTM.NP2.KEvF.u ⟨1, (nat_lit 25719029613304136), (nat_lit 24458407699387339), (nat_lit 1104623501861762570)⟩⟩, ⟨0, ⟨false, false, false⟩, C3_cen, C3_rad, C3_Y, C3_seed, D3PTM.NP2.KEvF.u ⟨1, (nat_lit 25719029685330779), (nat_lit 24458407553787293), (nat_lit 1102474878055599827)⟩⟩]

noncomputable def BOX : D3PTM.NP2.NPBox where
  ly0 := LAY6
  ly1 := LAY6
  m1c := 489894707
  m2c := 100663299
  hq := 1342180
  acr := 0
  aci := 0
  raq := 1
  P0 := [PM1, PM2, PM3, PA, PB]
  P1 := [PM1, PM2, PM3, PA, PB]
  sb0 := SB
  sb1 := SB
  tubes := []
  oreg := []
  drops := []

noncomputable def TILE : MmGroup1.Tile8R where
  Tc := 68965541
  dT := 1855923
  r := ⟨(-10551526), (-347139506), (47688725), (-749768792), (161903194), (-2401121792), (-341097881), (485279), 32362⟩
  R := ⟨RSZ, RM1, RM2, RM3, RPZ, RC, RR, RY, XR, XI, (nat_lit 131016650736927744), (nat_lit 753324)⟩
  thq := 433831964
  kl := (nat_lit 25461)
  tlq := 426116321
  kh := (nat_lit 26432)
  X := [MmDisc1.B1.KX.none, MmDisc1.B1.KX.none, MmDisc1.B1.KX.none, MmDisc1.B1.KX.none]

/-- moving discs of the special tubes on all chart coordinates -/
noncomputable def MD : List (List MmGroup1.MDisc) := [[⟨8, (685662255841280, 934101516222464), (-104056535777280, 114447801843712), (-69695351029760, 43205398822912), (73967539191808, 62435151249408), 0, 0, 0, 25204808542285⟩, ⟨9, (910429700239589376, 19066141801644032), (-2550973466148864, 102858681286656), (-1273308960718848, -401782693363712), (78408387330048, 1062003382419456), 0, 0, 0, 36719849356448⟩, ⟨10, (2551164968008482816, 2056410371658350592), (79176283071840256, -118914830674690048), (70159079664779264, -36732589521960960), (-76079839005704192, -47090635989450752), 0, 0, 0, 71134005024124480⟩, ⟨11, (412747762672730112, 2504380933275648), (104614762708992, 27324587704320), (2376544642596864, -55582988828672), (16812071190528, 138993078108160), 0, 0, 0, 16841217167642⟩, ⟨12, (448733023515770880, -21760814307803136), (2350453523546112, -81547360075776), (4158354552193024, 347969088651264), (-84401642209280, -1210460731408384), 0, 0, 0, 52465522357541⟩],
  [⟨8, (-685662256103424, -934101516419072), (104056535842816, -114447802040320), (69695351095296, -43205398888448), (-73967539322880, -62435151314944), 0, 0, 0, 25204808865586⟩, ⟨9, (910429700818075648, 19066141535240192), (-2550973307617280, 102858883596288), (-1273308909338624, -401782566813696), (78408511062016, 1062003280314368), 0, 0, 0, 36719828117602⟩, ⟨10, (2551164968008482816, 2056410371658350592), (79176283071840256, -118914830674690048), (70159079664779264, -36732589521960960), (-76079839005704192, -47090635989450752), 0, 0, 0, 71134005024124158⟩, ⟨11, (-412747762449448960, -2504381040951296), (-104614698942464, -27324510437376), (-2376544620576768, 55583037259776), (-16812023873536, -138993118937088), 0, 0, 0, 16841173940883⟩, ⟨12, (448733023240192000, -21760814156939264), (2350453436383232, -81547453005824), (4158354519425024, 347969029275648), (-84401698963456, -1210460675899392), 0, 0, 0, 52465616238512⟩],
  [⟨8, (684538159693824, 936823521017856), (-104820710309888, 114277353324544), (-70062615822336, 43018317791232), (73877854224384, 62916591616000), 0, 0, 0, 25489512605559⟩, ⟨9, (910429700237557760, 19066141800267776), (-2550973465624576, 102858680041472), (-1273308960260096, -401782693888000), (78408386609152, 1062003382157312), 0, 0, 0, 36719848047465⟩, ⟨10, (-2551164959849775104, -2056410369005780992), (-79176283354759168, 118914833735155712), (-70159080185266176, 36732591074574336), (76079840925384704, 47090636097060864), 0, 0, 0, 71134003414255967⟩, ⟨11, (-412747762673516544, -2504380933799936), (-104614762512384, -27324588163072), (-2376544642465792, 55582988632064), (-16812071518208, -138993078173696), 0, 0, 0, 16841217371074⟩, ⟨12, (448733023695667200, -21760814381072384), (2350453568110592, -81547295653888), (4158354570084352, 347969126268928), (-84401602756608, -1210460760440832), 0, 0, 0, 52465463840872⟩],
  [⟨8, (-684538160021504, -936823521214464), (104820710375424, -114277353521152), (70062615887872, -43018317856768), (-73877854355456, -62916591616000), 0, 0, 0, 25489512966268⟩, ⟨9, (910429700820107264, 19066141536616448), (-2550973308141568, 102858884841472), (-1273308909797376, -401782566289408), (78408511782912, 1062003280576512), 0, 0, 0, 36719829947603⟩, ⟨10, (-2551164959849775104, -2056410369005780992), (-79176283354759168, 118914833735155712), (-70159080185266176, 36732591074574336), (76079840925384704, 47090636097060864), 0, 0, 0, 71134003414256906⟩, ⟨11, (412747762448662528, 2504381040427008), (104614699139072, 27324509913088), (2376544620773376, -55583037456384), (16812023611392, 138993118806016), 0, 0, 0, 16841173876240⟩, ⟨12, (448733023417991168, -21760814231388160), (2350453481406464, -81547389829120), (4158354537644032, 347969066303488), (-84401660297216, -1210460705128448), 0, 0, 0, 52465559237189⟩]]

theorem TUBES_ok : MMExt.TubesXW MMExt.Kind.inf (MMExt.infBox BOX PXL TB) where
  DF0 := MmDisc1.B1.DF6
  DF1 := MmDisc1.B1.DF6
  sc0 := rfl
  sc1 := rfl
  grp := by decide +kernel
  clen := by decide +kernel
  tube := by
    intro i hi
    have hn : (MMExt.infBox BOX PXL TB).tubes.length = 4 := rfl
    have hi2 : i < 4 := hi
    interval_cases i
    exacts [C0_tubeT, C1_tubeT, C2_tubeT, C3_tubeT]
  nz := by decide +kernel
  kill := by
    intro i hi
    have hn : (MMExt.infBox BOX PXL TB).tubes.length = 4 := rfl
    have hi2 : i < 4 := hi
    interval_cases i
    exacts [MMExt.killXU_u rfl C0_kill (by decide), MMExt.killXU_u rfl C1_kill (by decide), MMExt.killXU_u rfl C2_kill (by decide), MMExt.killXU_u rfl C3_kill (by decide)]

theorem PINS_ok : MmGroup1.PinsA BOX where
  ly := rfl
  P := rfl
  len := rfl
  pm1 := by decide +kernel
  pm2 := by decide +kernel
  pm3 := by decide +kernel
  sbok := by decide +kernel
  pbev := by decide +kernel
  pb := by decide +kernel

theorem ROOT_ok : MmGroup1.RootPOK BOX TILE.Tc TILE.dT TILE.r TILE.R where
  ly0 := rfl
  pm1 := by decide +kernel
  pm2 := by decide +kernel
  pm3 := by decide +kernel
  zok := by decide +kernel
  pz := by decide +kernel
  len := by decide +kernel
  tube := by decide +kernel
  small := by decide +kernel
  inside := by decide +kernel
  sqok := by decide +kernel
  rel := by decide +kernel
  pa := by decide +kernel

theorem PX_ok : MMExt.PinsXI BOX.ly0 BOX.P0 PXL SXI where
  sbok := by decide +kernel
  ev := by decide +kernel
  len := rfl
  p0 := by decide +kernel
  p1 := by decide +kernel
  p2 := by decide +kernel
  p3 := by decide +kernel
  p4 := by decide +kernel

theorem TILE_ok : MMExt.S3X.Tile8I BOX TILE PXL SXI TB MD where
  tubes := TUBES_ok
  pins := PINS_ok
  root := ROOT_ok
  px := PX_ok
  hq := by decide
  dT := by decide
  kl := by decide +kernel
  kh := Or.inr (by decide +kernel)
  X := by
    intro i hi
    have hn : (MMExt.infBox BOX PXL TB).tubes.length = 4 := rfl
    have hi2 : i < 4 := hi
    interval_cases i
    exacts [fun hc => MMExt.noXT rfl hc, fun hc => MMExt.noXT rfl hc, fun hc => MMExt.noXT rfl hc, fun hc => MMExt.noXT rfl hc]
  mv := by decide +kernel
  sep := by decide +kernel

/-- **the four special classes as a block of extended classes** -/
theorem BLK_ok : (MMExt.S3X.ofX MMExt.Kind.inf ⟨MmGroup1.of8R (MMExt.infBox BOX PXL TB) TILE, MD⟩).OK MMExt.Kind.inf := MMExt.S3X.ofX_ok8I TILE_ok

end

end MMX.gkipp04m16r0g4101t76

#print axioms MMX.gkipp04m16r0g4101t76.BLK_ok

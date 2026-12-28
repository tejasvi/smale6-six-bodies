import UREC.KitWZ1
import UREC.TinPinV1
import UREC.C5KeyV1
import UREC.C5SemV1
import UREC.CrnSemV1
import PRST.D11S22V31b.UReg
import UREC.LNC5L.KeyC5LV1
import UREC.KeyUV1
import UREC.KeyDegV1
import UREC.LNSes.KeyDSV1
import UREC.LNSes.KeyDXV1
import W3R.RSB31x22s1s1v0v1s1
import W3R.KSB31x22s1s1v0v1s1
import W3LEAF.TileV2
import DT24.KeySubV1
import DT24.MultiKeyV1
import DTM.MSB31x22s1s1v0v1s1
import W3R.RSB31x22s1s1v1v0
import W3R.KSB31x22s1s1v1v0
import W3R.RSB31x22s1s1v1v1s1v0
import W3R.KSB31x22s1s1v1v1s1v0

set_option autoImplicit false
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! # PRST.D11S22V31b.Kk6c0 (dapT1b1; py/gen_urec_region_v7.py): corner chart leaves (E/H1/C5hp/C5hm/C5rp/C5rm) on base 6 as UREC.LeafWZ over Rel_LN -/

namespace PRST.D11S22V31b.Kk6c0

open PTM PTMCore1 CHTail.LC CHTail.GK CHTail.LN D3Mult.D3Inst NECK1.CellGlue3 NECK1.CellGlue4 NECK1.PinPow3 PRST.D11S22V31b.UReg

theorem hL : LayOK NECK1.LAY_n3d9sc96s256 := hLR
noncomputable abbrev CSc : List ℤ := [(4835703278458516698824704 : ℤ), (20973024435825946806773088256 : ℤ), (76084955383266301739307892736 : ℤ)]
noncomputable abbrev HSc : List ℕ := [(4835703278458516698824704 : ℕ), (171163707097643373161349120 : ℕ), (628641426199607170847211520 : ℕ)]

/-! record 0: box with three zeros W3R.RSB31x22s1s1v0v1s1, key lists W3R.KSB31x22s1s1v0v1s1 -/
theorem hbd_0 : W3LEAF.Pcs3.bdB W3R.RSB31x22s1s1v0v1s1.D CSc HSc = true := by decide +kernel
theorem hu_0_6 : W3LEAF.Tile.ckU CSB6 HSB6 (2471637266784652633380683776, -39546573802599363492167680000, 504873378553996582350815232) (-52613236420118273941989163008, -3288291632960703928417288192, 683446582342629700592107520) (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 (.node 0 .out (.leaf 0)) (.node 1 (.leaf 0) (.leaf 0))))))) (.node 1 (.node 1 .out (.leaf 0)) (.leaf 0)))))))))) W3R.RSB31x22s1s1v0v1s1.D.F = true := by decide +kernel
theorem hTin_0 : ∀ P, NECK1H.Cell.cellBase CSR HSR P → InBox 96 CSc HSc P → ∀ z, (W3R.RSB31x22s1s1v0v1s1.D).Mbr P z → memU P (ucInv_LN P (z 0, z 1)) := by
  intro P hR hLf z hz
  exact W3LEAF.Tile.tinAt hL rfl rfl rfl hbox_B6 hmc (2471637266784652633380683776, -39546573802599363492167680000, 504873378553996582350815232) (-52613236420118273941989163008, -3288291632960703928417288192, 683446582342629700592107520) (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 (.node 0 .out (.leaf 0)) (.node 1 (.leaf 0) (.leaf 0))))))) (.node 1 (.node 1 .out (.leaf 0)) (.leaf 0)))))))))) hu_0_6 (2471634733413514123672329023, -39546563909785359968246719901) (-52613258707065770336938217064, -3288294727455467002277893612) 527370766206560914125815971 746699610813372765835614958 mkc_0 mkc_1 sdc_B6_0 sdc_B6_1 (by decide +kernel) (by decide +kernel) hLf hR.2.1 hR.2.2 hz
noncomputable def tile_0 : W3LEAF.Tile.TileK W3R.RSB31x22s1s1v0v1s1.D CSR HSR memU :=
  ⟨W3R.RSB31x22s1s1v0v1s1.ok, rfl, CSc, HSc, hbd_0, fun P hP => (hIn2 P hP).2, hTin_0, hUuniq⟩
noncomputable def leaf_0 : UREC.LeafWZ 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) := tile_0.leaf 107
noncomputable def lfx_0 : UREC.LeafWZK 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.KeyDX.kapDX := tile_0.dx 107 (DT24.KeySub.keyBox_q90 (by decide +kernel) W3R.KSB31x22s1s1v0v1s1.key rfl (q := ⟨7349456519429009617250826395369443688448, -146574480168635882465092332353658814464, 7385627490617630525040800367435155956146⟩) (by decide +kernel)) (by decide +kernel)

noncomputable def part_0_0 : UREC.LeafWZK 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.KeyDX.kapDX := DT24.Parts.partB tile_0 107 (by decide +kernel) DTM.MSB31x22s1s1v0v1s1.Z0 (some ⟨396221842967411622404236409631221481472, 54739140279668712304023017778118131712, 32707027552986031887121826832634913374⟩) (by decide +kernel)
noncomputable def part_0_1 : UREC.LeafWZK 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.KeyDX.kapDX := DT24.Parts.partB tile_0 107 (by decide +kernel) DTM.MSB31x22s1s1v0v1s1.Z1 (some ⟨670738404657762978102179029617928568832, -334142057731759576905603587530737844224, 212460502013732251370734633710123246178⟩) (by decide +kernel)
noncomputable def part_0_2 : UREC.LeafWZK 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.KeyDX.kapDX := DT24.Parts.partB tile_0 107 (by decide +kernel) DTM.MSB31x22s1s1v0v1s1.Z2 (some ⟨513563649121876890693298736128453509120, 42830105401398577089932666888949596160, 64562880785391671153180233064877343493⟩) (by decide +kernel)
noncomputable def part_0_3 : UREC.LeafWZK 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.KeyDX.kapDX := DT24.Parts.partB tile_0 107 (by decide +kernel) DTM.MSB31x22s1s1v0v1s1.Z3 (some ⟨400641423990046245254868088670885249024, 61123545594404969326753645524376616960, 32188629865376631005501897281903285878⟩) (by decide +kernel)
theorem hpart_0 : DT24.Parts.PartL leaf_0 [part_0_0.l, part_0_1.l, part_0_2.l, part_0_3.l] := DT24.Parts.partL_B tile_0 107 DTM.MSB31x22s1s1v0v1s1.alt _ rfl

noncomputable def lfc_0 : UREC.LeafWZK 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.LNC5L.KeyC5L.kapDC5 :=
  UREC.LNC5L.KeyC5L.LeafWZK.ofKC5_none lfx_0

noncomputable def partc_0_0 : UREC.LeafWZK 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.LNC5L.KeyC5L.kapDC5 := UREC.LNC5L.KeyC5L.LeafWZK.ofKC5_none part_0_0

noncomputable def partc_0_1 : UREC.LeafWZK 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.LNC5L.KeyC5L.kapDC5 := UREC.LNC5L.KeyC5L.LeafWZK.ofKC5_none part_0_1

noncomputable def partc_0_2 : UREC.LeafWZK 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.LNC5L.KeyC5L.kapDC5 := UREC.LNC5L.KeyC5L.LeafWZK.ofKC5_none part_0_2

noncomputable def partc_0_3 : UREC.LeafWZK 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.LNC5L.KeyC5L.kapDC5 := UREC.LNC5L.KeyC5L.LeafWZK.ofKC5_none part_0_3

end PRST.D11S22V31b.Kk6c0

#print axioms PRST.D11S22V31b.Kk6c0.leaf_0
#print axioms PRST.D11S22V31b.Kk6c0.lfx_0

/-! # PRST.D11S22V31b.Kk7c0 (dapT1b1; py/gen_urec_region_v7.py): corner chart leaves (E/H1/C5hp/C5hm/C5rp/C5rm) on base 7 as UREC.LeafWZ over Rel_LN -/

namespace PRST.D11S22V31b.Kk7c0

open PTM PTMCore1 CHTail.LC CHTail.GK CHTail.LN D3Mult.D3Inst NECK1.CellGlue3 NECK1.CellGlue4 NECK1.PinPow3 PRST.D11S22V31b.UReg

theorem hL : LayOK NECK1.LAY_n3d9sc96s256 := hLR
noncomputable abbrev CSc : List ℤ := [(4835703278458516698824704 : ℤ), (20973024435825946806773088256 : ℤ), (77342238235665516081002315776 : ℤ)]
noncomputable abbrev HSc : List ℕ := [(4835703278458516698824704 : ℕ), (171163707097643373161349120 : ℕ), (628641426199607170847211520 : ℕ)]

/-! record 0: box with three zeros W3R.RSB31x22s1s1v1v0, key lists W3R.KSB31x22s1s1v1v0 -/
theorem hbd_0 : W3LEAF.Pcs3.bdB W3R.RSB31x22s1s1v1v0.D CSc HSc = true := by decide +kernel
theorem hu_0_7 : W3LEAF.Tile.ckU CSB7 HSB7 (1482436868073667533616185344, -39592771854289054927699574784, 501763982033607851657265152) (-52744809371431353944632655872, -1974874375049465203167330304, 677979871333127845580111872) (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 .out (.node 1 (.node 0 (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 (.leaf 0) (.leaf 0)))))) (.node 1 (.node 1 .out (.leaf 0)) (.leaf 0))) (.node 1 (.node 1 (.node 1 (.node 1 (.node 1 (.node 1 (.leaf 0) .out) .out) .out) .out) .out) .out))))))))) W3R.RSB31x22s1s1v1v0.D.F = true := by decide +kernel
theorem hTin_0 : ∀ P, NECK1H.Cell.cellBase CSR HSR P → InBox 96 CSc HSc P → ∀ z, (W3R.RSB31x22s1s1v1v0.D).Mbr P z → memU P (ucInv_LN P (z 0, z 1)) := by
  intro P hR hLf z hz
  exact W3LEAF.Tile.tinAt hL rfl rfl rfl hbox_B7 hmc (1482436868073667533616185344, -39592771854289054927699574784, 501763982033607851657265152) (-52744809371431353944632655872, -1974874375049465203167330304, 677979871333127845580111872) (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 .out (.node 1 (.node 0 (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 (.leaf 0) (.leaf 0)))))) (.node 1 (.node 1 .out (.leaf 0)) (.leaf 0))) (.node 1 (.node 1 (.node 1 (.node 1 (.node 1 (.node 1 (.leaf 0) .out) .out) .out) .out) .out) .out))))))))) hu_0_7 (1482435389065595821034145059, -39592761950691655586567614071) (-52744831514611718438465592672, -1974876188754030125095109128) 514518589046981328548958701 715823087520647288704762926 mkc_0 mkc_1 sdc_B7_0 sdc_B7_1 (by decide +kernel) (by decide +kernel) hLf hR.2.1 hR.2.2 hz
noncomputable def tile_0 : W3LEAF.Tile.TileK W3R.RSB31x22s1s1v1v0.D CSR HSR memU :=
  ⟨W3R.RSB31x22s1s1v1v0.ok, rfl, CSc, HSc, hbd_0, fun P hP => (hIn2 P hP).2, hTin_0, hUuniq⟩
noncomputable def leaf_0 : UREC.LeafWZ 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) := tile_0.leaf 107
noncomputable def lfx_0 : UREC.LeafWZK 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.KeyDX.kapDX := tile_0.dx 107 (DT24.KeySub.keyBox_q90 (by decide +kernel) W3R.KSB31x22s1s1v1v0.key rfl (q := ⟨1325727325489738710678297970334196826112, -110961609352288968422082134514560139264, 1066705725411084867005621327481567250550⟩) (by decide +kernel)) (by decide +kernel)

noncomputable def lfc_0 : UREC.LeafWZK 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.LNC5L.KeyC5L.kapDC5 :=
  UREC.LNC5L.KeyC5L.LeafWZK.ofKC5_none lfx_0

end PRST.D11S22V31b.Kk7c0

#print axioms PRST.D11S22V31b.Kk7c0.leaf_0
#print axioms PRST.D11S22V31b.Kk7c0.lfx_0

/-! # PRST.D11S22V31b.Kk8c0 (dapT1b1; py/gen_urec_region_v7.py): corner chart leaves (E/H1/C5hp/C5hm/C5rp/C5rm) on base 8 as UREC.LeafWZ over Rel_LN -/

namespace PRST.D11S22V31b.Kk8c0

open PTM PTMCore1 CHTail.LC CHTail.GK CHTail.LN D3Mult.D3Inst NECK1.CellGlue3 NECK1.CellGlue4 NECK1.PinPow3 PRST.D11S22V31b.UReg

theorem hL : LayOK NECK1.LAY_n3d9sc96s256 := hLR
noncomputable abbrev CSc : List ℤ := [(4835703278458516698824704 : ℤ), (20973024435825946806773088256 : ℤ), (78285200374964926837273133056 : ℤ)]
noncomputable abbrev HSc : List ℕ := [(4835703278458516698824704 : ℕ), (171163707097643373161349120 : ℕ), (314320713099803585423605760 : ℕ)]

/-! record 0: box with three zeros W3R.RSB31x22s1s1v1v1s1v0, key lists W3R.KSB31x22s1s1v1v1s1v0 -/
theorem hbd_0 : W3LEAF.Pcs3.bdB W3R.RSB31x22s1s1v1v1s1v0.D CSc HSc = true := by decide +kernel
theorem hu_0_8 : W3LEAF.Tile.ckU CSB8 HSB8 (740861623295923407792963584, -39610612611276205861924995072, 248762728841773973576581120) (-52800281706057159062491398144, -987554833888413818949992448, 334261628290995235381346304) (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 (.node 0 .out (.leaf 0)) (.node 1 (.leaf 0) (.leaf 0))))))) (.node 1 (.node 1 .out (.leaf 0)) (.leaf 0)))))))))) W3R.RSB31x22s1s1v1v1s1v0.D.F = true := by decide +kernel
theorem hTin_0 : ∀ P, NECK1H.Cell.cellBase CSR HSR P → InBox 96 CSc HSc P → ∀ z, (W3R.RSB31x22s1s1v1v1s1v0.D).Mbr P z → memU P (ucInv_LN P (z 0, z 1)) := by
  intro P hR hLf z hz
  exact W3LEAF.Tile.tinAt hL rfl rfl rfl hbox_B8 hmc (740861623295923407792963584, -39610612611276205861924995072, 248762728841773973576581120) (-52800281706057159062491398144, -987554833888413818949992448, 334261628290995235381346304) (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 .out (.node 0 (.node 0 .out (.leaf 0)) (.node 1 (.leaf 0) (.leaf 0))))))) (.node 1 (.node 1 .out (.leaf 0)) (.leaf 0)))))))))) hu_0_8 (740860947409791381399041785, -39610602485556171292442002190) (-52800304085672137960597349441, -987555530762376434183003599) 251485126572303314942188116 343630091946176352960331369 mkc_0 mkc_1 sdc_B8_0 sdc_B8_1 (by decide +kernel) (by decide +kernel) hLf hR.2.1 hR.2.2 hz
noncomputable def tile_0 : W3LEAF.Tile.TileK W3R.RSB31x22s1s1v1v1s1v0.D CSR HSR memU :=
  ⟨W3R.RSB31x22s1s1v1v1s1v0.ok, rfl, CSc, HSc, hbd_0, fun P hP => (hIn2 P hP).2, hTin_0, hUuniq⟩
noncomputable def leaf_0 : UREC.LeafWZ 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) := tile_0.leaf 107
noncomputable def lfx_0 : UREC.LeafWZK 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.KeyDX.kapDX := tile_0.dx 107 (DT24.KeySub.keyBox_q90 (by decide +kernel) W3R.KSB31x22s1s1v1v1s1v0.key rfl (q := ⟨1142541993988407578175292235284280770560, 65327595044242413252587552128452526080, 785451045481970227375132292094950159633⟩) (by decide +kernel)) (by decide +kernel)

noncomputable def lfc_0 : UREC.LeafWZK 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.LNC5L.KeyC5L.kapDC5 :=
  UREC.LNC5L.KeyC5L.LeafWZK.ofKC5_none lfx_0

end PRST.D11S22V31b.Kk8c0

#print axioms PRST.D11S22V31b.Kk8c0.leaf_0
#print axioms PRST.D11S22V31b.Kk8c0.lfx_0


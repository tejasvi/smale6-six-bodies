import HpH2P.CLP.EdgeLLV3
import HpH2R.Chq9332.C4
import HpH2R.Chq9332.C4

/-! # SPS93.LL.ha0001 (spsLean2, 2026-12-23, generator ll_gen_z1 of zetaCL1h3h = ll_gen_v4 of hpH2P2rC2): REST -> REST edge c9332_CI_C008_S03 -> c9332_CI_C008_S06 at (713077338913316427268096, 2133329058636362225287168) / 2^80; the point need not be exact in the tiles (lemma HpH2P.CLP.EdgeLLV2 / V3). Linked entries: [] -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
noncomputable section
namespace SPS93.LL.ha0001
open HpureVirialExterior L8B.Persist L8B.F1.Iv L8B.F1.Geo HpureTM3ProtoV3 HpureTM3ChainV1 HpG354L.EdgeKrawV1 HpG354L.MixEdgeV1 HpG354L.MixMasterV1 HpH2P.CLP.EdgeLLV2 HpH2P.CLP.EdgeLLV3

theorem e0 : entLL HpH2R.Chq9332.C4.cell_rH1I9332C008q3q2 (713077338913316427268096) (2133329058636362225287168) (HpH2R.Chq9332.T41.rH1I9332C008q2q3_sym0.toST HpH2R.Chq9332.L.Ls, false) { isSym := true, idx := 0, flip := false } = true := entL (HpG354L.PackV1.tileAt HpH2R.Chq9332.L.Ls 347 993) (HpG354L.PackV1.tileAt HpH2R.Chq9332.L.Ls 348 2) rfl rfl rfl (by decide +kernel) (by decide +kernel)
theorem e1 : entLL HpH2R.Chq9332.C4.cell_rH1I9332C008q3q2 (713077338913316427268096) (2133329058636362225287168) (HpH2R.Chq9332.T41.rH1I9332C008q2q3_sym0.toST HpH2R.Chq9332.L.Ls, true) { isSym := true, idx := 0, flip := true } = true := entL (HpG354L.PackV1.tileAt HpH2R.Chq9332.L.Ls 347 993) (HpG354L.PackV1.tileAt HpH2R.Chq9332.L.Ls 348 2) rfl rfl rfl (by decide +kernel) (by decide +kernel)

def L0 : List (Prod SheetTree Bool) :=
  (HpH2R.Chq9332.T41.rH1I9332C008q2q3_sym0.toST HpH2R.Chq9332.L.Ls, false) ::
  (HpH2R.Chq9332.T41.rH1I9332C008q2q3_sym0.toST HpH2R.Chq9332.L.Ls, true) :: []
def T0 : List (Option CrossTarget) :=
  some { isSym := true, idx := 0, flip := false } ::
  some { isSym := true, idx := 0, flip := true } :: []
theorem z0 : zipLL HpH2R.Chq9332.C4.cell_rH1I9332C008q3q2 (713077338913316427268096) (2133329058636362225287168) L0 T0 = true :=
  (zip_some e0
    (zip_some e1
    zip_nil))

abbrev ets : List (Option CrossTarget) := T0

theorem chk : checkEdgeLL HpH2R.Chq9332.C4.cell_rH1I9332C008q2q3 HpH2R.Chq9332.C4.cell_rH1I9332C008q3q2 ets (713077338913316427268096) (2133329058636362225287168) = true := check_of (by decide +kernel) (L := L0) rfl z0

def edge : EdgeOK HpH2R.Chq9332.C4.cell_rH1I9332C008q2q3 HpH2R.Chq9332.C4.cell_rH1I9332C008q3q2 := edgeOK_of_LL chk rfl

end SPS93.LL.ha0001

end

#print axioms SPS93.LL.ha0001.edge

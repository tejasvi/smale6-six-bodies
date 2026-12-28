import HpH2P.CLP.EdgeLLV3
import HpH2R.Ej9331.C0
import HpH2R.Dky9331.C1

/-! # P2C93D1.FEL.f14_fs9_00699c0 (p2c93D1 via its copy of hpH2P2rC2 ll_gen_v4, 2026-12-23): REST -> REST edge HpH2R.Ej9331.C0.cell_EJ127w -> HpH2R.Dky9331.C1.cell_rpy7599EW049bslv1 at (1079355889240893284155392, 2080497583609258069458944) / 2^80; the point need not be exact in the tiles (lemma HpH2P.CLP.EdgeLLV2 / V3). Linked entries: [] -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
noncomputable section
namespace P2C93D1.FEL.f14_fs9_00699c0
open HpureVirialExterior L8B.Persist L8B.F1.Iv L8B.F1.Geo HpureTM3ProtoV3 HpureTM3ChainV1 HpG354L.EdgeKrawV1 HpG354L.MixEdgeV1 HpG354L.MixMasterV1 HpH2P.CLP.EdgeLLV2 HpH2P.CLP.EdgeLLV3

theorem e0 : entLL HpH2R.Dky9331.C1.cell_rpy7599EW049bslv1 (1079355889240893284155392) (2080497583609258069458944) (HpH2R.Ej9331.T0.EJ127w_reg0.toST HpH2R.Ej9331.L.Ls, false) { isSym := false, idx := 1, flip := false } = true := entR (HpG354L.PackV1.tileAt HpH2R.Ej9331.L.Ls 0 149) (HpG354L.PackV1.tileAt HpH2R.Dky9331.L.Ls 101 233) rfl rfl rfl (by decide +kernel) (by decide +kernel)

def L0 : List (Prod SheetTree Bool) :=
  (HpH2R.Ej9331.T0.EJ127w_reg0.toST HpH2R.Ej9331.L.Ls, false) :: []
def T0 : List (Option CrossTarget) :=
  some { isSym := false, idx := 1, flip := false } :: []
theorem z0 : zipLL HpH2R.Dky9331.C1.cell_rpy7599EW049bslv1 (1079355889240893284155392) (2080497583609258069458944) L0 T0 = true :=
  (zip_some e0
    zip_nil)

abbrev ets : List (Option CrossTarget) := T0

theorem chk : checkEdgeLL HpH2R.Ej9331.C0.cell_EJ127w HpH2R.Dky9331.C1.cell_rpy7599EW049bslv1 ets (1079355889240893284155392) (2080497583609258069458944) = true := check_of (by decide +kernel) (L := L0) rfl z0

def edge : EdgeOK HpH2R.Ej9331.C0.cell_EJ127w HpH2R.Dky9331.C1.cell_rpy7599EW049bslv1 := edgeOK_of_LL chk rfl

end P2C93D1.FEL.f14_fs9_00699c0

end

#print axioms P2C93D1.FEL.f14_fs9_00699c0.edge

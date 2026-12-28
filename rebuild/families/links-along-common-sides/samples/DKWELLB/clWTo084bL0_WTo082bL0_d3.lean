import DKWELL.clWTo084bL0_WTo082bL0_d3
import DKWRR2.g084
import DKWKit.LinkBridgeV3

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-! DKWELLB.clWTo084bL0_WTo082bL0_d3 (dphyp4aKW1, p2/py/gen_brgedge_v2.py; input 35, c9906): the REST edge HpH2R.Wt9906.C5.cell_WTo084b -> HpH2R.Wt9906.C5.cell_WTo082b at (79435786138353584308224, 998805158808228770873344) / 2^80 with its LINKED entries [86, 243]
(coarse leaves of one sheet on both sides) sent into B by REST -> REST point links (DKWRR2.g084, p1c753cb1's CTK.LinkPtRRV1) - DKWKit.LinkBridgeV1 / V2 / V3.
Standard axioms only. -/

noncomputable section

namespace DKWELLB.clWTo084bL0_WTo082bL0_d3

open HpureVirialExterior L8B.Persist L8B.F1.Iv L8B.F1.Geo HpureTM3ProtoV3 HpureTM3ChainV1 HpG354L.EdgeKrawV1 HpG354L.MixEdgeV1 HpG354L.MixMasterV1
open HpH2P.CLP.EdgeLLV2 HpH2P.CLP.EdgeLLV3

theorem hlink : linkedLL (allSheetEntries (HpH2R.Wt9906.C5.cell_WTo084b).regSheets (HpH2R.Wt9906.C5.cell_WTo084b).symSheets) DKWELL.clWTo084bL0_WTo082bL0_d3.ets = [(HpH2R.Wt9906.T774.WTo084b_sym38.toST HpH2R.Wt9906.L.Ls, false), (HpH2R.Wt9906.T774.WTo084b_sym38.toST HpH2R.Wt9906.L.Ls, true)] := rfl

theorem lfA_86 : findLeafAt ((HpH2R.Wt9906.T774.WTo084b_sym38.toST HpH2R.Wt9906.L.Ls, false)).1 (79435786138353584308224) (998805158808228770873344) = (HpG354L.PackV1.tileAt HpH2R.Wt9906.L.Ls 327 195) := rfl
theorem lkB_86 : DKWKit.LinkBridgeV2.lookupLeafAt HpH2R.Wt9906.C5.cell_WTo082b { isSym := true, idx := 38, flip := false } (79435786138353584308224) (998805158808228770873344) = some ((HpG354L.PackV1.tileAt HpH2R.Wt9906.L.Ls 325 249), false) := rfl

theorem lfA_243 : findLeafAt ((HpH2R.Wt9906.T774.WTo084b_sym38.toST HpH2R.Wt9906.L.Ls, true)).1 (79435786138353584308224) (998805158808228770873344) = (HpG354L.PackV1.tileAt HpH2R.Wt9906.L.Ls 327 195) := rfl
theorem lkB_243 : DKWKit.LinkBridgeV2.lookupLeafAt HpH2R.Wt9906.C5.cell_WTo082b { isSym := true, idx := 38, flip := true } (79435786138353584308224) (998805158808228770873344) = some ((HpG354L.PackV1.tileAt HpH2R.Wt9906.L.Ls 325 249), true) := rfl

def edge : HpG354L.MixMasterV1.EdgeOK HpH2R.Wt9906.C5.cell_WTo084b HpH2R.Wt9906.C5.cell_WTo082b :=
  DKWKit.LinkBridgeV1.edgeOK_of_LL_bridge DKWELL.clWTo084bL0_WTo082bL0_d3.chk (fun e he => by
  have hok := DKWKit.LinkBridgeV1.entry_okK HpH2R.Wt9906.C5.cell_WTo084b e (DKWKit.LinkBridgeV1.linkedLL_sub _ _ e he)
  have hb := DKWKit.LinkBridgeV1.check_boxA DKWELL.clWTo084bL0_WTo082bL0_d3.chk
  rw [hlink] at he
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  . have hf := DKWKit.LinkBridgeV3.leaf_facts hok lfA_86
    exact DKWKit.LinkBridgeV2.bridge_entry_rr hok hb.1 hb.2 lfA_86 (by decide +kernel) lkB_86 (DKWRR2.g084.g084k41 hf.1 hf.2)
  . have hf := DKWKit.LinkBridgeV3.leaf_facts hok lfA_243
    exact DKWKit.LinkBridgeV2.bridge_entry_rr hok hb.1 hb.2 lfA_243 (by decide +kernel) lkB_243 (DKWRR2.g084.g084k226 hf.1 hf.2)
  )

end DKWELLB.clWTo084bL0_WTo082bL0_d3

end

#print axioms DKWELLB.clWTo084bL0_WTo082bL0_d3.edge

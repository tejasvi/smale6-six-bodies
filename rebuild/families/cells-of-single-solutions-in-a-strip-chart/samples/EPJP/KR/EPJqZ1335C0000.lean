import EPJP.StripRKillV1
import EKA2.SgdV1
import PK2.EPJqZ1335C0000

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # EPJP.KR.EPJqZ1335C0000 (escPoleJ1, corner/ek3/py/epj_subr_v1.py; input 33b, F2u pole corner): box `PK2.EPJqZ1335C0000` of the strip chart with `r = (m1/m2)^(1/2)`: facts (`cell`) and the energy kill at every `Z10` zero from
1 sub-boxes of the finished tube (`leafQ`).  Standard axioms only. -/

namespace EPJP.KR.EPJqZ1335C0000

open MixHoTM.V0 MixHoTM.Sem PK2 PK2.RG MixTM5 MixTMS MixTMKitsW192 PK2.EPJqZ1335C0000 EKP1 EKX1 EKX1.PK NKTube NKTube.DC10 GBC127A1.TP EKP3.StripQuad EKP3.StripHold EKP3.Sub EKP3.SubV EPJP.SR

/-- the box as a `PTube1` -/
noncomputable def T : PTube1 := ⟨K10, K10_lok, wd, ts6, tsY, pcs, parSt, lamSt, cenSt, radN, 13, KPT0RowsSR.body, KPT0RowsSR.outB, 0⟩

theorem boxOK : SBoxOKR T where
  ok := ⟨by decide +kernel, by decide +kernel, by decide +kernel, KPT0RowsSR.hwf, fun q => tube q⟩
  hN := rfl
  hb := rfl
  ho := rfl
  hB := by decide +kernel
  hcen1 := by decide +kernel
  hsgd := EKA2.SG.hsgd_of T rfl rfl (by decide +kernel)

theorem diag : DiagOK EPJP.KR.EPJqZ1335C0000.T ![(12500162978231877632), (18430937494548643840), (16959395112398356480)] ![(306948462102970368), (37251453949050880), (135213541937381376)] := ⟨rfl, by decide⟩

theorem cell : CellR EPJP.KR.EPJqZ1335C0000.T ![(12500162978231877632), (18430937494548643840), (16959395112398356480)] ![(306948462102970368), (37251453949050880), (135213541937381376)] rinN := ⟨EPJP.KR.EPJqZ1335C0000.boxOK, diag, fun q y hb hz => loc q y hb hz, by decide +kernel⟩

/-- the sub-boxes and their checks -/
def tree : VTree :=
  .leaf ⟨(14562215 / 16777216 : ℚ), (8915191 / 33554432 : ℚ), (-9098201 / 33554432 : ℚ), (9669295 / 134217728 : ℚ), (9516659 / 562949953421312 : ℚ), (4706929 / 16777216 : ℚ), (10132975 / 16777216 : ℚ)⟩

theorem treeOk : treeOKR EPJP.KR.EPJqZ1335C0000.T ![(12500162978231877632), (18430937494548643840), (16959395112398356480)] ![(306948462102970368), (37251453949050880), (135213541937381376)] tree (cQ EPJP.KR.EPJqZ1335C0000.T.K.S ![(12500162978231877632), (18430937494548643840), (16959395112398356480)]) (cQ EPJP.KR.EPJqZ1335C0000.T.K.S ![(306948462102970368), (37251453949050880), (135213541937381376)]) = true := by decide +kernel

/-- **every `Z10` zero of the box has `EKL1.LeafQ`** -/
theorem leafQ : ∀ y ∈ (ER0 EPJP.KR.EPJqZ1335C0000.T).T, Z10 y.1 y.2 → EKL1.LeafQ y := killR0 EPJP.KR.EPJqZ1335C0000.boxOK diag treeOk

end EPJP.KR.EPJqZ1335C0000

#print axioms EPJP.KR.EPJqZ1335C0000.cell
#print axioms EPJP.KR.EPJqZ1335C0000.leafQ

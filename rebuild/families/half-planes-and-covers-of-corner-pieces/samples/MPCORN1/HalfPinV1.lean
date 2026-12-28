import NPXLC1.PD.PinV1
import LGB.BUExV1

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # MPCORN1.HalfPinV1: the u-root existence half for PINNED kind tables

the tables `NPXLC1.PD.LeafTabPin L2 L3 ly g pin` (edge pieces `NPXLC1.PD.pieceOfTabPinB`, package NPBS3X) carry the
same u-program `up : UPkgNbL L2 L3 g` and the same tube checks as LGB's `LeafTabNb4L`; only the root kinds have the pin predicate. So LGB's
`tabTUNb4L` / `qnb_zero_of_tabNb4L` (LGB.LeafNbV4, LGB.BUExV1) hold for them word for word:
* `tabTUPin`: the tube facts of the u-tube at the band pins `g`;
* `qnb_zero_of_tabPin`: a `QNbG L2 L3 (g P)` zero in the u-disc at every box point with positive band pins.
Standard axioms only. -/

namespace MPCORN1.HalfPin

open PTM PTMCore1 SPSP1.D3PTM SPSP3.D3PTMB LGB NPXLC1.PD

/-- the u-tube facts of a pinned table (text of `LGB.tabTUNb4L`) -/
theorem tabTUPin {ly : Lay} {L2 L3 : ℝ} {g : (ℕ → ℝ) → ℕ → ℝ} {pin : (ℕ → ℝ) → Prop} (tab : LeafTabPin L2 L3 ly g pin)
    (hL : LayOK ly) {cs : List ℤ} {hs : List ℕ} (hbox : boxB ly cs hs = true) {rU : TubeC}
    (hrU : tubeBC ly tab.KT (pins ly cs hs) rU = true) (hUk : rU.kind = tab.uix) :
    TubeFactsC ly cs hs (KR_UNbL tab.up) (decTube ly rU) := by
  have hlt : rU.kind < tab.KT.length := hUk ▸ tab.huix
  have h1 := tubeBC_sound_c hL hbox (tab.hKT _ hlt) hrU
  rw [hUk] at h1
  exact tubeFactsC_congr tab.hU h1

/-- **UEx of a pinned-table piece** -/
theorem qnb_zero_of_tabPin {ly : Lay} {L2 L3 : ℝ} {g : (ℕ → ℝ) → ℕ → ℝ} {pin : (ℕ → ℝ) → Prop} (tab : LeafTabPin L2 L3 ly g pin)
    (hL : LayOK ly) (hSC : ly.SC = 60) {cs : List ℤ} {hs : List ℕ} (hbox : boxB ly cs hs = true) (hcs : cs.length = 3)
    {rU : TubeC} (hrU : tubeBC ly tab.KT (pins ly cs hs) rU = true) (hUk : rU.kind = tab.uix) :
    ∀ P, PTMCore1.InBox 60 cs hs P → PosG g P →
      ∃ U : ℂ, ‖U - SPSP1.D3PTM.cenAt cs hs (cenOf ly (decTube ly rU).cen) P 0‖ ≤
          SPSP1.D3PTM.radAt (decTube ly rU).rad 0 ∧ PMC1.Band.QNbG L2 L3 (g P) U = 0 :=
  LGB.qnb_zero_of_tubeFactsL tab.up hSC hcs (decTube ly rU) (tabTUPin tab hL hbox hrU hUk)

end MPCORN1.HalfPin

#print axioms MPCORN1.HalfPin.tabTUPin
#print axioms MPCORN1.HalfPin.qnb_zero_of_tabPin

import PPAC.P000F7S00Data
import SPSP4.PPAKEq4V1

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option Elab.async false
set_option maxHeartbeats 0

/-! # PPAC.P000F7S00.PairK: the K twin of `pairL` (spsplane4 SPSP4.PPAK: unreduced Int / Nat fractions, proved equal), for the
LPr rows `rw [← pairLK_eq]; decide +kernel` (kL16ift1 emit_ppa_v9). -/

namespace PPAC.P000F7S00

open HA1.GK L8B.F1.Iv CHTail.LC D3Mult.D3Inst CHTail.URoot D3TH2.Fibre2 CHTail.GK CHTail.Twin HAL1.LP1 HRA1.RA HRA1.LP1C PPA1 PPA1C

noncomputable section

/-- K twin of `pairL` -/
def pairLK (r r' : Nat) : Bool :=
  SPSP4.PPAK.pairOKK (mkTAFb (famG (grpOf r)) (leafD r)).toKDataA (mkTAFb (famG (grpOf r')) (leafD r')).toKDataA
      (decide (grpOf r = grpOf r')) (commF2 (famG (grpOf r)) (famG (grpOf r'))) 7 sgF ||
    SPSP4.PPAK.crossOKBG SPSP4.PPAK4.formBK (mkTAFb (famG (grpOf r)) (leafD r)).toKDataA (mkTAFb (famG (grpOf r')) (leafD r')).toKDataA
      ((famG (grpOf r)).val + 7) ((famG (grpOf r')).val + 7) (max (rloG (grpOf r)) (rloG (grpOf r'))) (min (rhiG (grpOf r)) (rhiG (grpOf r'))) (max (rbloG (grpOf r)) (rbloG (grpOf r'))) (min (rbhiG (grpOf r)) (rbhiG (grpOf r')))

end

theorem pairLK_eq : pairLK = pairL := by
  funext r r'
  simp only [pairLK, pairL, SPSP4.PPAK.pairOKK_eq, SPSP4.PPAK.crossOKBG_formBK4]

end PPAC.P000F7S00

#print axioms PPAC.P000F7S00.pairLK_eq

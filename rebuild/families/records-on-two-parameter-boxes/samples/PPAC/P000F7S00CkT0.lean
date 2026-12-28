import NPAL1.FastKrawTV2
import PPAC.P000F7S00Data

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option Elab.async false

namespace PPAC.P000F7S00

open HA1.GK L8B.F1.Iv CHTail.LC D3Mult.D3Inst CHTail.URoot D3TH2.Fibre2 CHTail.GK CHTail.Twin HAL1.LP1 HRA1.RA HRA1.LP1C PPA1 PPA1C

theorem ckT0 : (mkTAFb (famG (grpOf 0)) (leafD 0)).kcheckT = true :=
  NPAL1.FK2.kcheckT_of_TF2 _ (by decide +kernel)

theorem ckT1 : (mkTAFb (famG (grpOf 1)) (leafD 1)).kcheckT = true :=
  NPAL1.FK2.kcheckT_of_TF2 _ (by decide +kernel)

theorem ckT2 : (mkTAFb (famG (grpOf 2)) (leafD 2)).kcheckT = true :=
  NPAL1.FK2.kcheckT_of_TF2 _ (by decide +kernel)

theorem ckT3 : (mkTAFb (famG (grpOf 3)) (leafD 3)).kcheckT = true :=
  NPAL1.FK2.kcheckT_of_TF2 _ (by decide +kernel)

theorem ckT4 : (mkTAFb (famG (grpOf 4)) (leafD 4)).kcheckT = true :=
  NPAL1.FK2.kcheckT_of_TF2 _ (by decide +kernel)

theorem ckT5 : (mkTAFb (famG (grpOf 5)) (leafD 5)).kcheckT = true :=
  NPAL1.FK2.kcheckT_of_TF2 _ (by decide +kernel)

theorem ckT6 : (mkTAFb (famG (grpOf 6)) (leafD 6)).kcheckT = true :=
  NPAL1.FK2.kcheckT_of_TF2 _ (by decide +kernel)

theorem ckT7 : (mkTAFb (famG (grpOf 7)) (leafD 7)).kcheckT = true :=
  NPAL1.FK2.kcheckT_of_TF2 _ (by decide +kernel)

theorem ckT8 : (mkTAFb (famG (grpOf 8)) (leafD 8)).kcheckT = true :=
  NPAL1.FK2.kcheckT_of_TF2 _ (by decide +kernel)

theorem ckT9 : (mkTAFb (famG (grpOf 9)) (leafD 9)).kcheckT = true :=
  NPAL1.FK2.kcheckT_of_TF2 _ (by decide +kernel)

theorem ckT10 : (mkTAFb (famG (grpOf 10)) (leafD 10)).kcheckT = true :=
  NPAL1.FK2.kcheckT_of_TF2 _ (by decide +kernel)

theorem ckT11 : (mkTAFb (famG (grpOf 11)) (leafD 11)).kcheckT = true :=
  NPAL1.FK2.kcheckT_of_TF2 _ (by decide +kernel)

end PPAC.P000F7S00

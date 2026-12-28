import HRA2N.G1__201.Data
import SPSP4.TMKV1

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 200000
set_option Elab.async false

namespace HRA2N.G1__201

open HA1.GK L8B.F1.Iv CHTail.LC D3Mult.D3Inst CHTail.URoot D3TH2.Fibre2 CHTail.GK CHTail.Twin HAL1.LP1
  HAL1.LP1.CERQ HRA1.RA HRA1.LP1C HRA2.CS HRA2.PPM HRA2.NP

theorem ckT0 : (mkTNPA true (codeG (grpOf 0)) (leafD 0)).kcheckT = true := SPSP4.TMK.kcheckT_of_K (by decide +kernel)

theorem ckP0 : (mkTNPA true (codeG (grpOf 0)) (leafD 0)).posT ((kindsNPA true (codeG (grpOf 0))).kill (kcL 0)) = true := SPSP4.TMK.posT_of_K (by decide +kernel)

theorem ckLP0 : allB 124 (fun r' => !decide (0 < r') || !compat 0 r' || pairL 0 r') = true := by
  rw [← pairLK_eq]
  decide +kernel

theorem ckT1 : (mkTNPA true (codeG (grpOf 1)) (leafD 1)).kcheckT = true := SPSP4.TMK.kcheckT_of_K (by decide +kernel)

theorem ckP1 : (mkTNPA true (codeG (grpOf 1)) (leafD 1)).posT ((kindsNPA true (codeG (grpOf 1))).kill (kcL 1)) = true := SPSP4.TMK.posT_of_K (by decide +kernel)

theorem ckLP1 : allB 124 (fun r' => !decide (1 < r') || !compat 1 r' || pairL 1 r') = true := by
  rw [← pairLK_eq]
  decide +kernel

theorem ckT2 : (mkTNPA true (codeG (grpOf 2)) (leafD 2)).kcheckT = true := SPSP4.TMK.kcheckT_of_K (by decide +kernel)

theorem ckP2 : (mkTNPA true (codeG (grpOf 2)) (leafD 2)).posT ((kindsNPA true (codeG (grpOf 2))).kill (kcL 2)) = true := SPSP4.TMK.posT_of_K (by decide +kernel)

theorem ckLP2 : allB 124 (fun r' => !decide (2 < r') || !compat 2 r' || pairL 2 r') = true := by
  rw [← pairLK_eq]
  decide +kernel

theorem ckT3 : (mkTNPA true (codeG (grpOf 3)) (leafD 3)).kcheckT = true := SPSP4.TMK.kcheckT_of_K (by decide +kernel)

theorem ckP3 : (mkTNPA true (codeG (grpOf 3)) (leafD 3)).posT ((kindsNPA true (codeG (grpOf 3))).kill (kcL 3)) = true := SPSP4.TMK.posT_of_K (by decide +kernel)

theorem ckLP3 : allB 124 (fun r' => !decide (3 < r') || !compat 3 r' || pairL 3 r') = true := by
  rw [← pairLK_eq]
  decide +kernel

theorem ckT4 : (mkTNPA true (codeG (grpOf 4)) (leafD 4)).kcheckT = true := SPSP4.TMK.kcheckT_of_K (by decide +kernel)

theorem ckP4 : (mkTNPA true (codeG (grpOf 4)) (leafD 4)).posT ((kindsNPA true (codeG (grpOf 4))).kill (kcL 4)) = true := SPSP4.TMK.posT_of_K (by decide +kernel)

theorem ckLP4 : allB 124 (fun r' => !decide (4 < r') || !compat 4 r' || pairL 4 r') = true := by
  rw [← pairLK_eq]
  decide +kernel

theorem ckT5 : (mkTNPA true (codeG (grpOf 5)) (leafD 5)).kcheckT = true := SPSP4.TMK.kcheckT_of_K (by decide +kernel)

theorem ckP5 : (mkTNPA true (codeG (grpOf 5)) (leafD 5)).posT ((kindsNPA true (codeG (grpOf 5))).kill (kcL 5)) = true := SPSP4.TMK.posT_of_K (by decide +kernel)

theorem ckLP5 : allB 124 (fun r' => !decide (5 < r') || !compat 5 r' || pairL 5 r') = true := by
  rw [← pairLK_eq]
  decide +kernel

theorem ckT6 : (mkTNPA true (codeG (grpOf 6)) (leafD 6)).kcheckT = true := SPSP4.TMK.kcheckT_of_K (by decide +kernel)

theorem ckP6 : (mkTNPA true (codeG (grpOf 6)) (leafD 6)).posT ((kindsNPA true (codeG (grpOf 6))).kill (kcL 6)) = true := SPSP4.TMK.posT_of_K (by decide +kernel)

theorem ckLP6 : allB 124 (fun r' => !decide (6 < r') || !compat 6 r' || pairL 6 r') = true := by
  rw [← pairLK_eq]
  decide +kernel

theorem ckT7 : (mkTNPA true (codeG (grpOf 7)) (leafD 7)).kcheckT = true := SPSP4.TMK.kcheckT_of_K (by decide +kernel)

theorem ckP7 : (mkTNPA true (codeG (grpOf 7)) (leafD 7)).posT ((kindsNPA true (codeG (grpOf 7))).kill (kcL 7)) = true := SPSP4.TMK.posT_of_K (by decide +kernel)

theorem ckLP7 : allB 124 (fun r' => !decide (7 < r') || !compat 7 r' || pairL 7 r') = true := by
  rw [← pairLK_eq]
  decide +kernel

theorem chT_0 : ∀ r, 0 ≤ r → r < 8 → (mkTNPA true (codeG (grpOf r)) (leafD r)).kcheckT = true := by
  intro r h1 h2
  interval_cases r
  · exact ckT0
  · exact ckT1
  · exact ckT2
  · exact ckT3
  · exact ckT4
  · exact ckT5
  · exact ckT6
  · exact ckT7

theorem chP_0 : ∀ r, 0 ≤ r → r < 8 → (mkTNPA true (codeG (grpOf r)) (leafD r)).posT ((kindsNPA true (codeG (grpOf r))).kill (kcL r)) = true := by
  intro r h1 h2
  interval_cases r
  · exact ckP0
  · exact ckP1
  · exact ckP2
  · exact ckP3
  · exact ckP4
  · exact ckP5
  · exact ckP6
  · exact ckP7

theorem chLP_0 : ∀ r, 0 ≤ r → r < 8 → allB 124 (fun r' => !decide (r < r') || !compat r r' || pairL r r') = true := by
  intro r h1 h2
  interval_cases r
  · exact ckLP0
  · exact ckLP1
  · exact ckLP2
  · exact ckLP3
  · exact ckLP4
  · exact ckLP5
  · exact ckLP6
  · exact ckLP7

end HRA2N.G1__201


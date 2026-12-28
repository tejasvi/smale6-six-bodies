import GbP3DCApex_K15x27x16x35sfull_D622_v1
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
namespace Smale6AllMasses.ApexConeTM2MV2.K15x27x16x35sfull
open Smale6AllMasses.ApexConeTM1 Smale6AllMasses.ApexConeTM1M Smale6AllMasses.ApexConeTM2M Smale6AllMasses.ApexConeTM2MV2

private theorem r_2698_0_0 : checkLeafB8QERowTM2 3 false false false 6 14 9 1 boxL_2698 witL_2698_0 0 = true := by decide
private theorem r_2698_0_1 : checkLeafB8QERowTM2 3 false false false 6 14 9 1 boxL_2698 witL_2698_0 1 = true := by decide
private theorem r_2698_0_2 : checkLeafB8QERowTM2 3 false false false 6 14 9 1 boxL_2698 witL_2698_0 2 = true := by decide
private theorem r_2698_0_3 : checkLeafB8QERowTM2 3 false false false 6 14 9 1 boxL_2698 witL_2698_0 3 = true := by decide
private theorem r_2698_0_4 : checkLeafB8QERowTM2 3 false false false 6 14 9 1 boxL_2698 witL_2698_0 4 = true := by decide
private theorem r_2698_0_5 : checkLeafB8QERowTM2 3 false false false 6 14 9 1 boxL_2698 witL_2698_0 5 = true := by decide
private theorem r_2698_0_6 : checkLeafB8QERowTM2 3 false false false 6 14 9 1 boxL_2698 witL_2698_0 6 = true := by decide
private theorem r_2698_0_7 : checkLeafB8QERowTM2 3 false false false 6 14 9 1 boxL_2698 witL_2698_0 7 = true := by decide
theorem chkWit_2698_0 : checkLeafB8QEOneTM2 3 false false false 6 14 9 1 boxL_2698 witL_2698_0 = true :=
  combLB8QEWit8TM2 3 false false false 6 14 9 1 boxL_2698 witL_2698_0 r_2698_0_0 r_2698_0_1 r_2698_0_2 r_2698_0_3 r_2698_0_4 r_2698_0_5 r_2698_0_6 r_2698_0_7
end Smale6AllMasses.ApexConeTM2MV2.K15x27x16x35sfull

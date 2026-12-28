import C143CORNU.CPData.S0.Croot

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

/-! chart-CP sheet row. -/

namespace C143CORNU.CPData.S0.Top

open Smale6AllMasses.C143NonReal.FastCheckV2
open Smale6AllMasses.C143NonReal.TM2CheckV1
open Smale6AllMasses.C143NonReal.CollarC.TreeG
open C143CKIT.Fam
open C143CORNU.CPFam
open C143CORNU.CPPack

theorem sheet_row : rowCheck cpLCy (Int.ofNat (nat_lit 576460752303423488)) (Int.ofNat (nat_lit 576460752303423488)) (Int.ofNat (nat_lit 172938225690607616)) (Int.ofNat (nat_lit 172938225690607616)) [C143CORNU.CPData.S0.Croot.tree] = true := rowCheck_one C143CORNU.CPData.S0.Croot.ok

end C143CORNU.CPData.S0.Top

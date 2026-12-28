import C143CORNU.CPData.S1.L322100
import C143CORNU.CPData.S1.L322101
import C143CORNU.CPData.S1.L322102
import C143CORNU.CPData.S1.L322103

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

/-! chart-CP combining node 32210. -/

namespace C143CORNU.CPData.S1.C32210

open Smale6AllMasses.C143NonReal.FastCheckV2
open Smale6AllMasses.C143NonReal.TM2CheckV1
open Smale6AllMasses.C143NonReal.CollarC.TreeG
open C143CKIT.Fam
open C143CORNU.CPFam
open C143CORNU.CPPack

noncomputable def tree : SheetTree := SheetTree.split C143CORNU.CPData.S1.L322100.tree C143CORNU.CPData.S1.L322101.tree C143CORNU.CPData.S1.L322102.tree C143CORNU.CPData.S1.L322103.tree

theorem ok : checkSheetTreeG cpLCy (Int.ofNat (nat_lit 666532744850833408)) (Int.ofNat (nat_lit 18014398509481984)) (Int.ofNat (nat_lit 308046214511394816)) (Int.ofNat (nat_lit 5404319552831488)) tree = true :=
  cstg_split (m2W := (Int.ofNat (nat_lit 657525545596092416))) (m2E := (Int.ofNat (nat_lit 675539944105574400))) (m3S := (Int.ofNat (nat_lit 305344054734979072))) (m3N := (Int.ofNat (nat_lit 310748374287810560))) (hh2 := (Int.ofNat (nat_lit 9007199254740992))) (hh3 := (Int.ofNat (nat_lit 2702159776415744))) (by decide) C143CORNU.CPData.S1.L322100.ok C143CORNU.CPData.S1.L322101.ok C143CORNU.CPData.S1.L322102.ok C143CORNU.CPData.S1.L322103.ok
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end C143CORNU.CPData.S1.C32210

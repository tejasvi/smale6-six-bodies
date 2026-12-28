import PTMCore1.LeafCoreV2
import PTMCore1.LayV1
import PTMCore1.GeDirCoreV1
set_option maxHeartbeats 0

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

/-! K1o light programs `K1OL.C4.QahmDKinds` for the Q kind Qa|h- (c46Light1 k1o_light_c46_v1 = legO1 k1o_light_v1b programs).
  KPd / KOd outputs: 0 .. 3 : dom_ne u2t, u3t, V, 1 + Ddr*l**10*q**2*sig**2, ge atoms; 4, 5, 6 : -b, I b, -I b (branch q, rule one), reNegS on one.
  YP / YO: keys u2t*(1 + Ddr*l**10*q**2*sig**2), V. Literal data noncomputable (statements unchanged). -/

namespace K1OL.C4.QahmDKinds

open PTM PTMCore1

noncomputable def KPd : List Node := [.pv 0, .pv 1, .pv 2, .fv 0, .fv 1, .fv 2, .fv 3, .fv 4, .fv 5, .fv 6, .fv 7, .cst (Int.ofNat (nat_lit 1152921504606846976)) (Int.ofNat (nat_lit 0)), .mul 12 12, .mul 1 1, .mul 1 1, .mul 3 1, .mul 10 1, .mul 12 12, .mul 2 1, .mul 18 18, .mul 2 1, .add 10 1, .neg 17, .cst (Int.ofNat (nat_lit 0)) (Int.ofNat (nat_lit 1152921504606846976)), .mul 19 1, .neg 1]
noncomputable def KOd : List Nat := [3, 4, 7, 21, 22, 24, 25]
noncomputable def YP : List Node := [.pv 0, .pv 1, .pv 2, .fv 0, .fv 1, .fv 2, .fv 3, .fv 4, .fv 5, .fv 6, .fv 7, .cst (Int.ofNat (nat_lit 1152921504606846976)) (Int.ofNat (nat_lit 0)), .mul 12 12, .mul 1 1, .mul 1 1, .mul 3 1, .mul 10 1, .mul 12 12, .mul 2 1, .mul 18 18, .mul 2 1, .add 10 1, .mul 19 1]
noncomputable def YO : List Nat := [22, 7]

theorem KPd_wf : progWFb 3 KPd = true := by decide +kernel
theorem YP_wf : progWFb 3 YP = true := by decide +kernel

end K1OL.C4.QahmDKinds

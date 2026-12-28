import C7R.TubeKillC7V1
import C7E.D_TCO1TB10000
import SEHV.TK.C7T_TCO1TB10000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! # C7K.K_TCO1TB10000 (seHv1 gen_c7k_v1.py): kills of the tube sides `C7E.t<tube>.set neg` of bundle C7T.TCO1TB10000 -/

namespace C7K
open SEHV.C147

theorem k_TCO1TC100000_A : RG.RestBoxKillAll {g | g.1 ∈ C7E.tCO1TC100000.set false} :=
  kill_CO1T C7E.tCO1TC100000 C7E.rowsCO1T rfl (show (0 : ℤ) < 36028797018963968 by norm_num) (show (0 : ℤ) < 2305843009213693952 by norm_num) (show (0 : ℤ) < 2305843009213693952 by norm_num) false SEHV.TK.TCO1TC100000.killAC
theorem k_TCO1TC100000_B : RG.RestBoxKillAll {g | g.1 ∈ C7E.tCO1TC100000.set true} :=
  kill_CO1T C7E.tCO1TC100000 C7E.rowsCO1T rfl (show (0 : ℤ) < 36028797018963968 by norm_num) (show (0 : ℤ) < 2305843009213693952 by norm_num) (show (0 : ℤ) < 2305843009213693952 by norm_num) true SEHV.TK.TCO1TC100000.killBC
theorem k_TCO1TC100001_A : RG.RestBoxKillAll {g | g.1 ∈ C7E.tCO1TC100001.set false} :=
  kill_CO1T C7E.tCO1TC100001 C7E.rowsCO1T rfl (show (0 : ℤ) < 36028797018963968 by norm_num) (show (0 : ℤ) < 1152921504606846976 by norm_num) (show (0 : ℤ) < 2305843009213693952 by norm_num) false SEHV.TK.TCO1TC100001.killAC
theorem k_TCO1TC100001_B : RG.RestBoxKillAll {g | g.1 ∈ C7E.tCO1TC100001.set true} :=
  kill_CO1T C7E.tCO1TC100001 C7E.rowsCO1T rfl (show (0 : ℤ) < 36028797018963968 by norm_num) (show (0 : ℤ) < 1152921504606846976 by norm_num) (show (0 : ℤ) < 2305843009213693952 by norm_num) true SEHV.TK.TCO1TC100001.killBC
theorem k_TCO1TC100002_A : RG.RestBoxKillAll {g | g.1 ∈ C7E.tCO1TC100002.set false} :=
  kill_CO1T C7E.tCO1TC100002 C7E.rowsCO1T rfl (show (0 : ℤ) < 36028797018963968 by norm_num) (show (0 : ℤ) < 1152921504606846976 by norm_num) (show (0 : ℤ) < 2305843009213693952 by norm_num) false SEHV.TK.TCO1TC100002.killAC
theorem k_TCO1TC100002_B : RG.RestBoxKillAll {g | g.1 ∈ C7E.tCO1TC100002.set true} :=
  kill_CO1T C7E.tCO1TC100002 C7E.rowsCO1T rfl (show (0 : ℤ) < 36028797018963968 by norm_num) (show (0 : ℤ) < 1152921504606846976 by norm_num) (show (0 : ℤ) < 2305843009213693952 by norm_num) true SEHV.TK.TCO1TC100002.killBC
theorem k_TCO1TC100003_A : RG.RestBoxKillAll {g | g.1 ∈ C7E.tCO1TC100003.set false} :=
  kill_CO1T C7E.tCO1TC100003 C7E.rowsCO1T rfl (show (0 : ℤ) < 72057594037927936 by norm_num) (show (0 : ℤ) < 2305843009213693952 by norm_num) (show (0 : ℤ) < 2305843009213693952 by norm_num) false SEHV.TK.TCO1TC100003.killAC
theorem k_TCO1TC100003_B : RG.RestBoxKillAll {g | g.1 ∈ C7E.tCO1TC100003.set true} :=
  kill_CO1T C7E.tCO1TC100003 C7E.rowsCO1T rfl (show (0 : ℤ) < 72057594037927936 by norm_num) (show (0 : ℤ) < 2305843009213693952 by norm_num) (show (0 : ℤ) < 2305843009213693952 by norm_num) true SEHV.TK.TCO1TC100003.killBC
theorem k_TCO1TC100004_A : RG.RestBoxKillAll {g | g.1 ∈ C7E.tCO1TC100004.set false} :=
  kill_CO1T C7E.tCO1TC100004 C7E.rowsCO1T rfl (show (0 : ℤ) < 144115188075855872 by norm_num) (show (0 : ℤ) < 2305843009213693952 by norm_num) (show (0 : ℤ) < 2305843009213693952 by norm_num) false SEHV.TK.TCO1TC100004.killAC
theorem k_TCO1TC100004_B : RG.RestBoxKillAll {g | g.1 ∈ C7E.tCO1TC100004.set true} :=
  kill_CO1T C7E.tCO1TC100004 C7E.rowsCO1T rfl (show (0 : ℤ) < 144115188075855872 by norm_num) (show (0 : ℤ) < 2305843009213693952 by norm_num) (show (0 : ℤ) < 2305843009213693952 by norm_num) true SEHV.TK.TCO1TC100004.killBC
theorem k_TCO1TC100005_A : RG.RestBoxKillAll {g | g.1 ∈ C7E.tCO1TC100005.set false} :=
  kill_CO1T C7E.tCO1TC100005 C7E.rowsCO1T rfl (show (0 : ℤ) < 144115188075855872 by norm_num) (show (0 : ℤ) < 2305843009213693952 by norm_num) (show (0 : ℤ) < 2305843009213693952 by norm_num) false SEHV.TK.TCO1TC100005.killAC
theorem k_TCO1TC100005_B : RG.RestBoxKillAll {g | g.1 ∈ C7E.tCO1TC100005.set true} :=
  kill_CO1T C7E.tCO1TC100005 C7E.rowsCO1T rfl (show (0 : ℤ) < 144115188075855872 by norm_num) (show (0 : ℤ) < 2305843009213693952 by norm_num) (show (0 : ℤ) < 2305843009213693952 by norm_num) true SEHV.TK.TCO1TC100005.killBC
theorem k_TCO1TC100006_A : RG.RestBoxKillAll {g | g.1 ∈ C7E.tCO1TC100006.set false} :=
  kill_CO1T C7E.tCO1TC100006 C7E.rowsCO1T rfl (show (0 : ℤ) < 144115188075855872 by norm_num) (show (0 : ℤ) < 2305843009213693952 by norm_num) (show (0 : ℤ) < 2305843009213693952 by norm_num) false SEHV.TK.TCO1TC100006.killAC
theorem k_TCO1TC100006_B : RG.RestBoxKillAll {g | g.1 ∈ C7E.tCO1TC100006.set true} :=
  kill_CO1T C7E.tCO1TC100006 C7E.rowsCO1T rfl (show (0 : ℤ) < 144115188075855872 by norm_num) (show (0 : ℤ) < 2305843009213693952 by norm_num) (show (0 : ℤ) < 2305843009213693952 by norm_num) true SEHV.TK.TCO1TC100006.killBC
theorem k_TCO1TC100007_A : RG.RestBoxKillAll {g | g.1 ∈ C7E.tCO1TC100007.set false} :=
  kill_CO1T C7E.tCO1TC100007 C7E.rowsCO1T rfl (show (0 : ℤ) < 144115188075855872 by norm_num) (show (0 : ℤ) < 2305843009213693952 by norm_num) (show (0 : ℤ) < 2305843009213693952 by norm_num) false SEHV.TK.TCO1TC100007.killAC
theorem k_TCO1TC100007_B : RG.RestBoxKillAll {g | g.1 ∈ C7E.tCO1TC100007.set true} :=
  kill_CO1T C7E.tCO1TC100007 C7E.rowsCO1T rfl (show (0 : ℤ) < 144115188075855872 by norm_num) (show (0 : ℤ) < 2305843009213693952 by norm_num) (show (0 : ℤ) < 2305843009213693952 by norm_num) true SEHV.TK.TCO1TC100007.killBC
theorem k_TCO1TC100008_A : RG.RestBoxKillAll {g | g.1 ∈ C7E.tCO1TC100008.set false} :=
  kill_CO1T C7E.tCO1TC100008 C7E.rowsCO1T rfl (show (0 : ℤ) < 72057594037927936 by norm_num) (show (0 : ℤ) < 2305843009213693952 by norm_num) (show (0 : ℤ) < 2305843009213693952 by norm_num) false SEHV.TK.TCO1TC100008.killAC
theorem k_TCO1TC100008_B : RG.RestBoxKillAll {g | g.1 ∈ C7E.tCO1TC100008.set true} :=
  kill_CO1T C7E.tCO1TC100008 C7E.rowsCO1T rfl (show (0 : ℤ) < 72057594037927936 by norm_num) (show (0 : ℤ) < 2305843009213693952 by norm_num) (show (0 : ℤ) < 2305843009213693952 by norm_num) true SEHV.TK.TCO1TC100008.killBC
theorem k_TCO1TC100009_A : RG.RestBoxKillAll {g | g.1 ∈ C7E.tCO1TC100009.set false} :=
  kill_CO1T C7E.tCO1TC100009 C7E.rowsCO1T rfl (show (0 : ℤ) < 36028797018963968 by norm_num) (show (0 : ℤ) < 2305843009213693952 by norm_num) (show (0 : ℤ) < 2305843009213693952 by norm_num) false SEHV.TK.TCO1TC100009.killAC
theorem k_TCO1TC100009_B : RG.RestBoxKillAll {g | g.1 ∈ C7E.tCO1TC100009.set true} :=
  kill_CO1T C7E.tCO1TC100009 C7E.rowsCO1T rfl (show (0 : ℤ) < 36028797018963968 by norm_num) (show (0 : ℤ) < 2305843009213693952 by norm_num) (show (0 : ℤ) < 2305843009213693952 by norm_num) true SEHV.TK.TCO1TC100009.killBC

end C7K

#print axioms C7K.k_TCO1TC100000_A
#print axioms C7K.k_TCO1TC100000_B
#print axioms C7K.k_TCO1TC100001_A
#print axioms C7K.k_TCO1TC100001_B
#print axioms C7K.k_TCO1TC100002_A
#print axioms C7K.k_TCO1TC100002_B
#print axioms C7K.k_TCO1TC100003_A
#print axioms C7K.k_TCO1TC100003_B
#print axioms C7K.k_TCO1TC100004_A
#print axioms C7K.k_TCO1TC100004_B
#print axioms C7K.k_TCO1TC100005_A
#print axioms C7K.k_TCO1TC100005_B
#print axioms C7K.k_TCO1TC100006_A
#print axioms C7K.k_TCO1TC100006_B
#print axioms C7K.k_TCO1TC100007_A
#print axioms C7K.k_TCO1TC100007_B
#print axioms C7K.k_TCO1TC100008_A
#print axioms C7K.k_TCO1TC100008_B
#print axioms C7K.k_TCO1TC100009_A
#print axioms C7K.k_TCO1TC100009_B

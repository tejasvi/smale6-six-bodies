/- VQ2GMC00k0N1J19722: part 0 of 1 of its checks: 0 to 36, that is portions 0 to 37 of 37. -/
import VQ2GMC00k0N1J19722D

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 100

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.VQ2GMC00k0N1J19722

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.HLQPack
open Smale6AllMasses.CaseIpB2.NSVQ3F.DispD7MXFL.C00

noncomputable section

kcheck ch_0 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 0 1
kcheck ch_1 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 1 1
kcheck ch_2 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 2 1
kcheck ch_3 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 3 1
kcheck ch_4 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 4 1
kcheck ch_5 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 5 1
kcheck ch_6 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 6 1
kcheck ch_7 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 7 1
kcheck ch_8 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 8 1
kcheck ch_9 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 9 1
kcheck ch_10 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 10 1
kcheck ch_11 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 11 1
kcheck ch_12 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 12 1
kcheck ch_13 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 13 1
kcheck ch_14 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 14 1
kcheck ch_15 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 15 1
kcheck ch_16 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 16 1
kcheck ch_17 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 17 1
kcheck ch_18 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 18 1
kcheck ch_19 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 19 1
kcheck ch_20 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 20 1
kcheck ch_21 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 21 1
kcheck ch_22 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 22 1
kcheck ch_23 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 23 1
kcheck ch_24 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 24 1
kcheck ch_25 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 25 1
kcheck ch_26 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 26 1
kcheck ch_27 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 27 1
kcheck ch_28 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 28 1
kcheck ch_29 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 29 1
kcheck ch_30 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 30 1
kcheck ch_31 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 31 1
kcheck ch_32 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 32 1
kcheck ch_33 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 33 1
kcheck ch_34 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 34 1
kcheck ch_35 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 35 1
kcheck ch_36 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 36 1
kcheck rr_0 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okRoot 0 64

theorem pk_0 : forall k, 0 <= k -> k < 37 -> okAt k = true :=
  (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 37) 0 1 ch_0
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 37) 1 1 ch_1
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 37) 2 1 ch_2
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 37) 3 1 ch_3
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 37) 4 1 ch_4
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 37) 5 1 ch_5
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 37) 6 1 ch_6
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 37) 7 1 ch_7
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 37) 8 1 ch_8
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 37) 9 1 ch_9
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 37) 10 1 ch_10
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 37) 11 1 ch_11
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 37) 12 1 ch_12
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 37) 13 1 ch_13
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 37) 14 1 ch_14
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 37) 15 1 ch_15
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 37) 16 1 ch_16
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 37) 17 1 ch_17
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 37) 18 1 ch_18
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 37) 19 1 ch_19
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 37) 20 1 ch_20
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 37) 21 1 ch_21
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 37) 22 1 ch_22
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 37) 23 1 ch_23
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 37) 24 1 ch_24
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 37) 25 1 ch_25
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 37) 26 1 ch_26
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 37) 27 1 ch_27
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 37) 28 1 ch_28
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 37) 29 1 ch_29
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 37) 30 1 ch_30
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 37) 31 1 ch_31
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 37) 32 1 ch_32
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 37) 33 1 ch_33
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 37) 34 1 ch_34
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 37) 35 1 ch_35
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 37) 36 1 ch_36
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_nil (okAt := okAt) 37))))))))))))))))))))))))))))))))))))))

end

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.VQ2GMC00k0N1J19722

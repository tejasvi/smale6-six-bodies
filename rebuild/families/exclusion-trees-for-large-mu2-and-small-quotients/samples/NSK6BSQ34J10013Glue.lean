/- NSK6BSQ34J10013: from its 117 checks (123 portions) to the statement about the box
   of every tree. -/
import NSVQ3HSK6BandsC01Q34_v1
import NSO2BandSRootsEq_v1
import NSK6BSQ34J10013

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.NSK6BSQ34J10013

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.HLQPack64
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSVQ3HS.K6BandsC01Q34

def OK (B : Box) (A : Nat) : Prop :=
  forall qc, qc < 3 -> forall e, Nat.testBit A e = true -> KillOK Smale6AllMasses.CaseIpB2.NSO2.FarS.FarSHand7 0 1 qc B e

theorem ok_of (B : Box) (A : Nat) (t : NSTree) (L : List (Prod Box Nat))
    (hc : tcK B A t = (true, L)) (hL : forall x, x ∈ L -> OK x.1 x.2) : OK B A :=
  fun qc hqc => Smale6AllMasses.CaseIpB2.NSVQ3HS.K6BandsC01Q34.treeCheckH_sound_BS34 Smale6AllMasses.CaseIpB2.NSO2.FarS.FarSHand7 (fun q h => h) qc B A t L hc (fun x hx => hL x hx qc hqc)

theorem allK : forall k, k < NCH -> okAt k = true := fun k hk =>
  (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 0 4 ch_0
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 4 1 ch_1
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 5 1 ch_2
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 6 1 ch_3
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 7 1 ch_4
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 8 1 ch_5
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 9 1 ch_6
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 10 1 ch_7
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 11 1 ch_8
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 12 1 ch_9
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 13 1 ch_10
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 14 1 ch_11
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 15 1 ch_12
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 16 1 ch_13
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 17 1 ch_14
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 18 1 ch_15
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 19 1 ch_16
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 20 1 ch_17
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 21 1 ch_18
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 22 1 ch_19
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 23 1 ch_20
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 24 1 ch_21
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 25 1 ch_22
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 26 1 ch_23
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 27 1 ch_24
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 28 3 ch_25
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 31 1 ch_26
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 32 1 ch_27
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 33 1 ch_28
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 34 1 ch_29
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 35 1 ch_30
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 36 1 ch_31
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 37 1 ch_32
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 38 1 ch_33
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 39 1 ch_34
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 40 1 ch_35
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 41 1 ch_36
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 42 1 ch_37
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 43 1 ch_38
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 44 1 ch_39
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 45 1 ch_40
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 46 1 ch_41
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 47 1 ch_42
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 48 1 ch_43
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 49 1 ch_44
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 50 1 ch_45
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 51 1 ch_46
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 52 1 ch_47
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 53 1 ch_48
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 54 1 ch_49
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 55 1 ch_50
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 56 1 ch_51
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 57 1 ch_52
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 58 1 ch_53
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 59 1 ch_54
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 60 1 ch_55
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 61 1 ch_56
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 62 1 ch_57
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 63 1 ch_58
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 64 1 ch_59
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 65 1 ch_60
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 66 1 ch_61
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 67 1 ch_62
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 68 1 ch_63
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 69 1 ch_64
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 70 1 ch_65
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 71 1 ch_66
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 72 1 ch_67
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 73 1 ch_68
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 74 1 ch_69
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 75 1 ch_70
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 76 1 ch_71
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 77 1 ch_72
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 78 1 ch_73
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 79 1 ch_74
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 80 1 ch_75
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 81 1 ch_76
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 82 1 ch_77
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 83 1 ch_78
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 84 1 ch_79
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 85 1 ch_80
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 86 1 ch_81
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 87 1 ch_82
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 88 1 ch_83
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 89 1 ch_84
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 90 1 ch_85
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 91 1 ch_86
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 92 1 ch_87
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 93 1 ch_88
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 94 1 ch_89
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 95 1 ch_90
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 96 1 ch_91
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 97 1 ch_92
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 98 1 ch_93
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 99 1 ch_94
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 100 1 ch_95
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 101 1 ch_96
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 102 1 ch_97
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 103 1 ch_98
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 104 1 ch_99
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 105 1 ch_100
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 106 1 ch_101
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 107 1 ch_102
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 108 1 ch_103
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 109 1 ch_104
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 110 1 ch_105
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 111 1 ch_106
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 112 1 ch_107
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 113 1 ch_108
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 114 1 ch_109
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 115 1 ch_110
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 116 1 ch_111
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 117 1 ch_112
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 118 1 ch_113
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 119 1 ch_114
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 120 1 ch_115
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 123) 121 2 ch_116
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_nil (okAt := okAt) 123)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) k (Nat.zero_le k) (Nat.lt_of_lt_of_le hk (by decide))

theorem allR : forall i, i < NR -> okRoot i = true := fun i hi =>
  (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 64) 0 64 rr_0
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_nil (okAt := okRoot) 64)) i (Nat.zero_le i) (Nat.lt_of_lt_of_le hi (by decide))

theorem rootsOK_NSK6BSQ34J10013 :
    forall i, i < 16 -> 10013 * 16 + i < Smale6AllMasses.CaseIpB2.NSTop.BandS.bandSCount -> forall qc, qc < 3 -> RootOK Smale6AllMasses.CaseIpB2.NSO2.FarS.FarSHand7 0 1 qc (Smale6AllMasses.CaseIpB2.NSTop.BandS.bandSRootBox (10013 * 16 + i)) :=
  fun i hi hc => fun qc hqc => 
  have hiR : i < NR := hi
  have ok_r : OK (rootBoxR i) 255 := Smale6AllMasses.CaseIpB2.NSO2.SlabK.roots_ok tcK boxK aK treeK kidsK rK rootBoxR NCH NR OK ok_of allK allR i hiR
  have ok_c0 : OK (Smale6AllMasses.CaseIpB2.NSTop.BandS.bandSRootBox (10013 * 16 + i)) 255 := by
    rw [← Smale6AllMasses.CaseIpB2.NSO2.BandSRoots.bandSBox_eq]; exact ok_r
  fun e he => ok_c0 qc hqc e (Smale6AllMasses.CaseIpB2.NSO2.BoxC01.testBit_255 e he)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.NSK6BSQ34J10013

#print axioms Smale6AllMasses.CaseIpB2.NSO2.SlabCert.NSK6BSQ34J10013.rootsOK_NSK6BSQ34J10013

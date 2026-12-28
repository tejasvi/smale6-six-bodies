/- GSC1Z48U2ZM48mB00: from its 153 checks (1301 portions) to the statement about the box
   of every tree. -/
import NSZFamTreeZM48mU2_v2
import GSC1Z48U2ZM48mB00K0
import GSC1Z48U2ZM48mB00K1
import GSC1Z48U2ZM48mB00K2

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.GSC1Z48U2ZM48mB00

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.HLQPack
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Z1213.F2.ZM48mU2

def OK (B : Box) (A : Nat) : Prop :=
  forall (Reg : NSDFormPoint -> Prop) (hReg : forall p, HandRegZ48u2m p -> Reg p) (qc : Nat), forall e, Nat.testBit A e = true -> KillOKZ Reg qc B e

theorem ok_of (B : Box) (A : Nat) (t : NSTree) (L : List (Prod Box Nat))
    (hc : tcK B A t = (true, L)) (hL : forall x, x ∈ L -> OK x.1 x.2) : OK B A :=
  fun Reg hReg qc => treeCheckAll_sound_ZM48m Reg hReg qc B A t L hc (fun x hx => hL x hx Reg hReg qc)

theorem seg_join {P : Nat -> Prop} {a b c : Nat} (h1 : forall k, a <= k -> k < b -> P k) (h2 : forall k, b <= k -> k < c -> P k) :
    forall k, a <= k -> k < c -> P k := by
  intro k ha hc
  by_cases hk : k < b
  · exact h1 k ha hk
  · exact h2 k (by omega) hc

theorem seg_0 : forall k, 0 <= k -> k < 1301 -> okAt k = true :=
  (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 0 1 ch_0
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 1 1 ch_1
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 2 1 ch_2
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 3 1 ch_3
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 4 1 ch_4
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 5 1 ch_5
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 6 1 ch_6
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 7 1 ch_7
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 8 1 ch_8
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 9 1 ch_9
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 10 3 ch_10
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 13 3 ch_11
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 16 4 ch_12
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 20 9 ch_13
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 29 10 ch_14
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 39 10 ch_15
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 49 1 ch_16
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 50 1 ch_17
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 51 8 ch_18
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 59 7 ch_19
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 66 7 ch_20
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 73 7 ch_21
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 80 9 ch_22
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 89 1 ch_23
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 90 1 ch_24
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 91 8 ch_25
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 99 8 ch_26
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 107 8 ch_27
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 115 8 ch_28
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 123 8 ch_29
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 131 6 ch_30
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 137 4 ch_31
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 141 1 ch_32
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 142 1 ch_33
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 143 9 ch_34
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 152 8 ch_35
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 160 8 ch_36
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 168 7 ch_37
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 175 9 ch_38
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 184 3 ch_39
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 187 1 ch_40
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 188 1 ch_41
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 189 10 ch_42
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 199 7 ch_43
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 206 10 ch_44
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 216 13 ch_45
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 229 8 ch_46
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 237 8 ch_47
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 245 10 ch_48
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 255 9 ch_49
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 264 9 ch_50
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 273 8 ch_51
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 281 8 ch_52
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 289 8 ch_53
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 297 8 ch_54
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 305 8 ch_55
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 313 7 ch_56
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 320 8 ch_57
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 328 10 ch_58
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 338 11 ch_59
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 349 8 ch_60
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 357 8 ch_61
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 365 10 ch_62
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 375 7 ch_63
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 382 7 ch_64
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 389 8 ch_65
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 397 7 ch_66
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 404 6 ch_67
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 410 8 ch_68
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 418 10 ch_69
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 428 11 ch_70
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 439 8 ch_71
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 447 12 ch_72
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 459 11 ch_73
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 470 9 ch_74
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 479 10 ch_75
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 489 14 ch_76
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 503 2 ch_77
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 505 4 ch_78
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 509 8 ch_79
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 517 6 ch_80
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 523 9 ch_81
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 532 4 ch_82
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 536 1 ch_83
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 537 2 ch_84
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 539 4 ch_85
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 543 14 ch_86
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 557 8 ch_87
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 565 10 ch_88
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 575 9 ch_89
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 584 10 ch_90
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 594 13 ch_91
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 607 6 ch_92
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 613 1 ch_93
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 614 6 ch_94
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 620 7 ch_95
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 627 12 ch_96
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 639 10 ch_97
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 649 11 ch_98
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 660 14 ch_99
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 674 14 ch_100
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 688 15 ch_101
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 703 8 ch_102
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 711 12 ch_103
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 723 11 ch_104
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 734 11 ch_105
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 745 9 ch_106
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 754 4 ch_107
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 758 2 ch_108
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 760 8 ch_109
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 768 8 ch_110
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 776 10 ch_111
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 786 14 ch_112
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 800 15 ch_113
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 815 13 ch_114
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 828 14 ch_115
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 842 11 ch_116
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 853 15 ch_117
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 868 14 ch_118
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 882 9 ch_119
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 891 8 ch_120
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 899 13 ch_121
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 912 9 ch_122
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 921 13 ch_123
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 934 7 ch_124
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 941 12 ch_125
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 953 13 ch_126
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 966 15 ch_127
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 981 15 ch_128
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 996 15 ch_129
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 1011 11 ch_130
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 1022 12 ch_131
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 1034 7 ch_132
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 1041 5 ch_133
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 1046 15 ch_134
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 1061 9 ch_135
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 1070 13 ch_136
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 1083 8 ch_137
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 1091 14 ch_138
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 1105 10 ch_139
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 1115 16 ch_140
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 1131 15 ch_141
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 1146 14 ch_142
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 1160 13 ch_143
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 1173 15 ch_144
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 1188 16 ch_145
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 1204 16 ch_146
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 1220 16 ch_147
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 1236 12 ch_148
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 1248 14 ch_149
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 1262 15 ch_150
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 1277 13 ch_151
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1301) 1290 11 ch_152
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_nil (okAt := okAt) 1301))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem allK : forall k, k < NCH -> okAt k = true := fun k hk =>
  seg_0 k (Nat.zero_le k) (Nat.lt_of_lt_of_le hk (by decide))

theorem rseg_0 : forall i, 0 <= i -> i < 1285 -> okRoot i = true :=
  (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1285) 0 256 rr_0
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1285) 256 256 rr_1
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1285) 512 256 rr_2
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1285) 768 256 rr_3
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1285) 1024 256 rr_4
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 1285) 1280 5 rr_5
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_nil (okAt := okRoot) 1285)))))))

theorem allR : forall i, i < NR -> okRoot i = true := fun i hi =>
  rseg_0 i (Nat.zero_le i) (Nat.lt_of_lt_of_le hi (by decide))

theorem rootsOK_GSC1Z48U2ZM48mB00 (Reg : NSDFormPoint -> Prop) (hReg : forall p, HandRegZ48u2m p -> Reg p) (qc : Nat) :
    forall i, i < NR -> RootOKZ Reg qc (rootBoxR i) := fun i hi =>
  have ok_c0 : OK (rootBoxR i) 255 := Smale6AllMasses.CaseIpB2.NSO2.SlabK.roots_ok tcK boxK aK treeK kidsK rK rootBoxR NCH NR OK ok_of allK allR i hi
  fun e he => ok_c0 Reg hReg qc e (Smale6AllMasses.CaseIpB2.NSO2.Z1213.F2.ZM48mU2.testBit_255 e he)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.GSC1Z48U2ZM48mB00

#print axioms Smale6AllMasses.CaseIpB2.NSO2.SlabCert.GSC1Z48U2ZM48mB00.rootsOK_GSC1Z48U2ZM48mB00

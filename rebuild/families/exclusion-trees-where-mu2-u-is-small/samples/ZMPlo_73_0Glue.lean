/- ZMPlo_73_0: from its 230 checks (300 portions) to the statement about the box
   of every tree. -/
import NSZMpX4_v1
import ZMPlo_73_0

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.ZMPlo_73_0

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.HLQPack
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.ZM
open Smale6AllMasses.CaseIpB2.NSO2.ZM.ZMp4

def OK (B : Box) (A : Nat) : Prop :=
  forall (u : Unit), forall e, Nat.testBit A e = true -> Smale6AllMasses.CaseIpB2.NSO2.ZM.KillOKU0Zm true (Smale6AllMasses.CaseIpB2.NSO2.ZM.RegZMp (2 / 25)) B

theorem ok_of (B : Box) (A : Nat) (t : NSTree) (L : List (Prod Box Nat))
    (hc : tcK B A t = (true, L)) (hL : forall x, x ∈ L -> OK x.1 x.2) : OK B A :=
  fun u => Smale6AllMasses.CaseIpB2.NSO2.ZM.ZMp4.treeCheckAll_sound_ZMp4w  0 B A t L hc (fun x hx => hL x hx u)

theorem allK : forall k, k < NCH -> okAt k = true := fun k hk =>
  (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 0 1 ch_0
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 1 2 ch_1
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 3 2 ch_2
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 5 1 ch_3
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 6 1 ch_4
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 7 2 ch_5
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 9 2 ch_6
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 11 2 ch_7
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 13 2 ch_8
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 15 2 ch_9
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 17 1 ch_10
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 18 1 ch_11
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 19 1 ch_12
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 20 1 ch_13
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 21 1 ch_14
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 22 1 ch_15
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 23 1 ch_16
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 24 1 ch_17
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 25 1 ch_18
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 26 1 ch_19
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 27 1 ch_20
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 28 2 ch_21
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 30 2 ch_22
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 32 2 ch_23
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 34 2 ch_24
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 36 2 ch_25
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 38 1 ch_26
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 39 1 ch_27
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 40 1 ch_28
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 41 1 ch_29
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 42 1 ch_30
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 43 1 ch_31
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 44 1 ch_32
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 45 1 ch_33
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 46 1 ch_34
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 47 1 ch_35
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 48 2 ch_36
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 50 2 ch_37
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 52 2 ch_38
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 54 2 ch_39
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 56 1 ch_40
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 57 1 ch_41
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 58 1 ch_42
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 59 1 ch_43
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 60 1 ch_44
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 61 1 ch_45
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 62 1 ch_46
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 63 1 ch_47
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 64 1 ch_48
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 65 1 ch_49
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 66 1 ch_50
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 67 1 ch_51
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 68 1 ch_52
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 69 1 ch_53
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 70 1 ch_54
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 71 1 ch_55
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 72 1 ch_56
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 73 1 ch_57
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 74 1 ch_58
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 75 1 ch_59
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 76 1 ch_60
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 77 1 ch_61
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 78 1 ch_62
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 79 1 ch_63
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 80 2 ch_64
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 82 2 ch_65
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 84 2 ch_66
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 86 2 ch_67
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 88 2 ch_68
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 90 1 ch_69
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 91 1 ch_70
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 92 1 ch_71
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 93 1 ch_72
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 94 1 ch_73
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 95 1 ch_74
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 96 1 ch_75
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 97 1 ch_76
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 98 1 ch_77
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 99 1 ch_78
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 100 1 ch_79
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 101 1 ch_80
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 102 1 ch_81
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 103 1 ch_82
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 104 2 ch_83
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 106 2 ch_84
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 108 2 ch_85
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 110 2 ch_86
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 112 2 ch_87
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 114 2 ch_88
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 116 1 ch_89
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 117 1 ch_90
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 118 1 ch_91
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 119 1 ch_92
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 120 1 ch_93
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 121 1 ch_94
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 122 1 ch_95
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 123 1 ch_96
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 124 1 ch_97
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 125 1 ch_98
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 126 1 ch_99
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 127 1 ch_100
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 128 1 ch_101
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 129 1 ch_102
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 130 1 ch_103
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 131 1 ch_104
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 132 1 ch_105
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 133 1 ch_106
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 134 1 ch_107
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 135 1 ch_108
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 136 1 ch_109
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 137 2 ch_110
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 139 2 ch_111
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 141 1 ch_112
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 142 2 ch_113
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 144 1 ch_114
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 145 2 ch_115
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 147 2 ch_116
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 149 2 ch_117
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 151 2 ch_118
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 153 1 ch_119
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 154 1 ch_120
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 155 1 ch_121
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 156 1 ch_122
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 157 1 ch_123
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 158 1 ch_124
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 159 1 ch_125
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 160 1 ch_126
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 161 1 ch_127
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 162 2 ch_128
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 164 2 ch_129
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 166 2 ch_130
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 168 2 ch_131
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 170 1 ch_132
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 171 1 ch_133
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 172 1 ch_134
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 173 1 ch_135
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 174 1 ch_136
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 175 1 ch_137
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 176 1 ch_138
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 177 2 ch_139
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 179 2 ch_140
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 181 1 ch_141
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 182 2 ch_142
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 184 2 ch_143
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 186 2 ch_144
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 188 2 ch_145
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 190 1 ch_146
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 191 1 ch_147
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 192 1 ch_148
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 193 1 ch_149
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 194 2 ch_150
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 196 2 ch_151
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 198 2 ch_152
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 200 2 ch_153
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 202 2 ch_154
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 204 1 ch_155
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 205 1 ch_156
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 206 2 ch_157
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 208 1 ch_158
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 209 1 ch_159
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 210 1 ch_160
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 211 2 ch_161
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 213 2 ch_162
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 215 1 ch_163
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 216 1 ch_164
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 217 1 ch_165
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 218 1 ch_166
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 219 1 ch_167
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 220 1 ch_168
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 221 1 ch_169
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 222 2 ch_170
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 224 1 ch_171
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 225 1 ch_172
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 226 1 ch_173
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 227 1 ch_174
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 228 2 ch_175
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 230 2 ch_176
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 232 1 ch_177
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 233 1 ch_178
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 234 1 ch_179
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 235 1 ch_180
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 236 1 ch_181
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 237 1 ch_182
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 238 1 ch_183
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 239 1 ch_184
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 240 1 ch_185
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 241 1 ch_186
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 242 1 ch_187
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 243 1 ch_188
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 244 2 ch_189
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 246 1 ch_190
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 247 1 ch_191
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 248 1 ch_192
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 249 1 ch_193
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 250 1 ch_194
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 251 1 ch_195
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 252 1 ch_196
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 253 2 ch_197
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 255 1 ch_198
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 256 1 ch_199
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 257 1 ch_200
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 258 1 ch_201
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 259 1 ch_202
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 260 1 ch_203
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 261 2 ch_204
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 263 1 ch_205
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 264 1 ch_206
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 265 1 ch_207
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 266 1 ch_208
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 267 1 ch_209
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 268 1 ch_210
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 269 1 ch_211
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 270 2 ch_212
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 272 1 ch_213
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 273 2 ch_214
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 275 2 ch_215
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 277 1 ch_216
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 278 2 ch_217
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 280 1 ch_218
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 281 2 ch_219
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 283 2 ch_220
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 285 2 ch_221
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 287 1 ch_222
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 288 2 ch_223
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 290 1 ch_224
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 291 2 ch_225
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 293 2 ch_226
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 295 2 ch_227
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 297 2 ch_228
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 300) 299 1 ch_229
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_nil (okAt := okAt) 300))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) k (Nat.zero_le k) (Nat.lt_of_lt_of_le hk (by decide))

theorem allR : forall i, i < NR -> okRoot i = true := fun i hi =>
  (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 64) 0 64 rr_0
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_nil (okAt := okRoot) 64)) i (Nat.zero_le i) (Nat.lt_of_lt_of_le hi (by decide))

theorem rootsOK_ZMPlo_73_0 (u : Unit) :
    forall i, i < NR -> forall e, e < 8 -> Smale6AllMasses.CaseIpB2.NSO2.ZM.KillOKU0Zm true (Smale6AllMasses.CaseIpB2.NSO2.ZM.RegZMp (2 / 25)) (rootBoxR i) := fun i hi =>
  have ok_c0 : OK (rootBoxR i) 255 := Smale6AllMasses.CaseIpB2.NSO2.SlabK.roots_ok tcK boxK aK treeK kidsK rK rootBoxR NCH NR OK ok_of allK allR i hi
  fun e he => ok_c0 u e (Smale6AllMasses.CaseIpB2.NSO2.ZM.ZMp3w.testBit_255 e he)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.ZMPlo_73_0

#print axioms Smale6AllMasses.CaseIpB2.NSO2.SlabCert.ZMPlo_73_0.rootsOK_ZMPlo_73_0

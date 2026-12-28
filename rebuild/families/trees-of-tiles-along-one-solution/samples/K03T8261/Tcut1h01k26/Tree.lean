import CTK.E3KV1
import CTK.SeamV1
import CTK.SigmaTubeV1
import K03T8261.Tcut1h01k26.S000
import K03T8261.Tcut1h01k26.S001
import K03T8261.Tcut1h01k26.S002
import K03T8261.Tcut1h01k26.S003
import K03T8261.Tcut1h01k26.S004

set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false

namespace K03T8261.Tcut1h01k26.Tree
open HpureTM3ProtoV3 HpureTM3ChainV1 HpureTM5ResV2 HpureTM3CellBridgeV3 CTK.CheckV1 CTK.TubeV1 CTK.LeafV1 CTK.SeamV1 CTK.SigmaTubeV1 CTK.E3KV1

noncomputable def xLo : Int := 1511157274518286468382720
noncomputable def xHi : Int := 1586715138244200791801856
noncomputable def yLo : Int := 2795640957858829966508032
noncomputable def yHi : Int := 2852309355653265709072384

noncomputable def n7 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S000.t0
noncomputable def n9 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S000.t1
noncomputable def n10 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S000.t2
noncomputable def n8 : SheetTree := SheetTree.splitX (1513518457759721290989568) n9 n10
noncomputable def n6 : SheetTree := SheetTree.splitY (2802724507583134434328576) n7 n8
noncomputable def n12 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S000.t3
noncomputable def n13 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S000.t4
noncomputable def n11 : SheetTree := SheetTree.splitY (2802724507583134434328576) n12 n13
noncomputable def n5 : SheetTree := SheetTree.splitX (1515879641001156113596416) n6 n11
noncomputable def n17 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S000.t5
noncomputable def n18 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S000.t6
noncomputable def n16 : SheetTree := SheetTree.splitX (1513518457759721290989568) n17 n18
noncomputable def n20 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S000.t7
noncomputable def n21 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S000.t8
noncomputable def n19 : SheetTree := SheetTree.splitX (1513518457759721290989568) n20 n21
noncomputable def n15 : SheetTree := SheetTree.splitY (2816891607031743369969664) n16 n19
noncomputable def n24 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S000.t9
noncomputable def n25 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S000.t10
noncomputable def n23 : SheetTree := SheetTree.splitX (1518240824242590936203264) n24 n25
noncomputable def n27 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S000.t11
noncomputable def n28 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S000.t12
noncomputable def n26 : SheetTree := SheetTree.splitX (1518240824242590936203264) n27 n28
noncomputable def n22 : SheetTree := SheetTree.splitY (2816891607031743369969664) n23 n26
noncomputable def n14 : SheetTree := SheetTree.splitX (1515879641001156113596416) n15 n22
noncomputable def n4 : SheetTree := SheetTree.splitY (2809808057307438902149120) n5 n14
noncomputable def n32 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S000.t13
noncomputable def n33 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S000.t14
noncomputable def n31 : SheetTree := SheetTree.splitY (2802724507583134434328576) n32 n33
noncomputable def n35 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S000.t15
noncomputable def n36 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S000.t16
noncomputable def n34 : SheetTree := SheetTree.splitY (2802724507583134434328576) n35 n36
noncomputable def n30 : SheetTree := SheetTree.splitX (1525324373966895404023808) n31 n34
noncomputable def n39 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S000.t17
noncomputable def n40 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S000.t18
noncomputable def n38 : SheetTree := SheetTree.splitY (2816891607031743369969664) n39 n40
noncomputable def n42 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S000.t19
noncomputable def n43 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S000.t20
noncomputable def n41 : SheetTree := SheetTree.splitY (2816891607031743369969664) n42 n43
noncomputable def n37 : SheetTree := SheetTree.splitX (1525324373966895404023808) n38 n41
noncomputable def n29 : SheetTree := SheetTree.splitY (2809808057307438902149120) n30 n37
noncomputable def n3 : SheetTree := SheetTree.splitX (1520602007484025758810112) n4 n29
noncomputable def n49 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S000.t21
noncomputable def n50 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S000.t22
noncomputable def n48 : SheetTree := SheetTree.splitX (1513518457759721290989568) n49 n50
noncomputable def n53 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S000.t23
noncomputable def n54 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S001.t0
noncomputable def n52 : SheetTree := SheetTree.splitY (2834600481342504539521024) n53 n54
noncomputable def n56 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S001.t1
noncomputable def n57 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S001.t2
noncomputable def n55 : SheetTree := SheetTree.splitY (2834600481342504539521024) n56 n57
noncomputable def n51 : SheetTree := SheetTree.splitX (1513518457759721290989568) n52 n55
noncomputable def n47 : SheetTree := SheetTree.splitY (2831058706480352305610752) n48 n51
noncomputable def n60 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S001.t3
noncomputable def n61 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S001.t4
noncomputable def n59 : SheetTree := SheetTree.splitX (1518240824242590936203264) n60 n61
noncomputable def n63 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S001.t5
noncomputable def n64 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S001.t6
noncomputable def n62 : SheetTree := SheetTree.splitX (1518240824242590936203264) n63 n64
noncomputable def n58 : SheetTree := SheetTree.splitY (2831058706480352305610752) n59 n62
noncomputable def n46 : SheetTree := SheetTree.splitX (1515879641001156113596416) n47 n58
noncomputable def n69 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S001.t7
noncomputable def n70 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S001.t8
noncomputable def n68 : SheetTree := SheetTree.splitY (2841684031066809007341568) n69 n70
noncomputable def n72 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S001.t9
noncomputable def n73 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S001.t10
noncomputable def n71 : SheetTree := SheetTree.splitY (2841684031066809007341568) n72 n73
noncomputable def n67 : SheetTree := SheetTree.splitX (1513518457759721290989568) n68 n71
noncomputable def n76 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S001.t11
noncomputable def n77 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S001.t12
noncomputable def n75 : SheetTree := SheetTree.splitY (2848767580791113475162112) n76 n77
noncomputable def n79 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S001.t13
noncomputable def n80 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S001.t14
noncomputable def n78 : SheetTree := SheetTree.splitY (2848767580791113475162112) n79 n80
noncomputable def n74 : SheetTree := SheetTree.splitX (1513518457759721290989568) n75 n78
noncomputable def n66 : SheetTree := SheetTree.splitY (2845225805928961241251840) n67 n74
noncomputable def n84 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S001.t15
noncomputable def n85 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S001.t16
noncomputable def n83 : SheetTree := SheetTree.splitY (2841684031066809007341568) n84 n85
noncomputable def n86 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S001.t17
noncomputable def n82 : SheetTree := SheetTree.splitX (1518240824242590936203264) n83 n86
noncomputable def n89 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S001.t18
noncomputable def n90 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S001.t19
noncomputable def n88 : SheetTree := SheetTree.splitY (2848767580791113475162112) n89 n90
noncomputable def n92 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S001.t20
noncomputable def n93 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S001.t21
noncomputable def n91 : SheetTree := SheetTree.splitY (2848767580791113475162112) n92 n93
noncomputable def n87 : SheetTree := SheetTree.splitX (1518240824242590936203264) n88 n91
noncomputable def n81 : SheetTree := SheetTree.splitY (2845225805928961241251840) n82 n87
noncomputable def n65 : SheetTree := SheetTree.splitX (1515879641001156113596416) n66 n81
noncomputable def n45 : SheetTree := SheetTree.splitY (2838142256204656773431296) n46 n65
noncomputable def n98 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S001.t22
noncomputable def n99 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S001.t23
noncomputable def n97 : SheetTree := SheetTree.splitX (1522963190725460581416960) n98 n99
noncomputable def n101 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S002.t0
noncomputable def n102 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S002.t1
noncomputable def n100 : SheetTree := SheetTree.splitX (1522963190725460581416960) n101 n102
noncomputable def n96 : SheetTree := SheetTree.splitY (2831058706480352305610752) n97 n100
noncomputable def n104 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S002.t2
noncomputable def n106 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S002.t3
noncomputable def n107 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S002.t4
noncomputable def n105 : SheetTree := SheetTree.splitX (1527685557208330226630656) n106 n107
noncomputable def n103 : SheetTree := SheetTree.splitY (2831058706480352305610752) n104 n105
noncomputable def n95 : SheetTree := SheetTree.splitX (1525324373966895404023808) n96 n103
noncomputable def n111 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S002.t5
noncomputable def n112 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S002.t6
noncomputable def n110 : SheetTree := SheetTree.splitX (1522963190725460581416960) n111 n112
noncomputable def n115 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S002.t7
noncomputable def n116 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S002.t8
noncomputable def n114 : SheetTree := SheetTree.splitY (2848767580791113475162112) n115 n116
noncomputable def n117 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S002.t9
noncomputable def n113 : SheetTree := SheetTree.splitX (1522963190725460581416960) n114 n117
noncomputable def n109 : SheetTree := SheetTree.splitY (2845225805928961241251840) n110 n113
noncomputable def n120 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S002.t10
noncomputable def n121 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S002.t11
noncomputable def n119 : SheetTree := SheetTree.splitX (1527685557208330226630656) n120 n121
noncomputable def n123 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S002.t12
noncomputable def n124 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S002.t13
noncomputable def n122 : SheetTree := SheetTree.splitX (1527685557208330226630656) n123 n124
noncomputable def n118 : SheetTree := SheetTree.splitY (2845225805928961241251840) n119 n122
noncomputable def n108 : SheetTree := SheetTree.splitX (1525324373966895404023808) n109 n118
noncomputable def n94 : SheetTree := SheetTree.splitY (2838142256204656773431296) n95 n108
noncomputable def n44 : SheetTree := SheetTree.splitX (1520602007484025758810112) n45 n94
noncomputable def n2 : SheetTree := SheetTree.splitY (2823975156756047837790208) n3 n44
noncomputable def n130 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S002.t14
noncomputable def n131 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S002.t15
noncomputable def n129 : SheetTree := SheetTree.splitY (2802724507583134434328576) n130 n131
noncomputable def n132 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S002.t16
noncomputable def n128 : SheetTree := SheetTree.splitX (1534769106932634694451200) n129 n132
noncomputable def n135 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S002.t17
noncomputable def n136 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S002.t18
noncomputable def n134 : SheetTree := SheetTree.splitY (2816891607031743369969664) n135 n136
noncomputable def n138 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S002.t19
noncomputable def n139 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S002.t20
noncomputable def n137 : SheetTree := SheetTree.splitY (2816891607031743369969664) n138 n139
noncomputable def n133 : SheetTree := SheetTree.splitX (1534769106932634694451200) n134 n137
noncomputable def n127 : SheetTree := SheetTree.splitY (2809808057307438902149120) n128 n133
noncomputable def n142 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S002.t21
noncomputable def n143 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S002.t22
noncomputable def n141 : SheetTree := SheetTree.splitX (1544213839898373984878592) n142 n143
noncomputable def n145 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S002.t23
noncomputable def n146 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S003.t0
noncomputable def n144 : SheetTree := SheetTree.splitX (1544213839898373984878592) n145 n146
noncomputable def n140 : SheetTree := SheetTree.splitY (2809808057307438902149120) n141 n144
noncomputable def n126 : SheetTree := SheetTree.splitX (1539491473415504339664896) n127 n140
noncomputable def n151 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S003.t1
noncomputable def n152 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S003.t2
noncomputable def n150 : SheetTree := SheetTree.splitY (2831058706480352305610752) n151 n152
noncomputable def n154 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S003.t3
noncomputable def n155 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S003.t4
noncomputable def n153 : SheetTree := SheetTree.splitY (2831058706480352305610752) n154 n155
noncomputable def n149 : SheetTree := SheetTree.splitX (1534769106932634694451200) n150 n153
noncomputable def n159 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S003.t5
noncomputable def n160 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S003.t6
noncomputable def n158 : SheetTree := SheetTree.splitX (1532407923691199871844352) n159 n160
noncomputable def n162 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S003.t7
noncomputable def n163 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S003.t8
noncomputable def n161 : SheetTree := SheetTree.splitX (1532407923691199871844352) n162 n163
noncomputable def n157 : SheetTree := SheetTree.splitY (2845225805928961241251840) n158 n161
noncomputable def n165 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S003.t9
noncomputable def n167 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S003.t10
noncomputable def n168 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S003.t11
noncomputable def n166 : SheetTree := SheetTree.splitX (1537130290174069517058048) n167 n168
noncomputable def n164 : SheetTree := SheetTree.splitY (2845225805928961241251840) n165 n166
noncomputable def n156 : SheetTree := SheetTree.splitX (1534769106932634694451200) n157 n164
noncomputable def n148 : SheetTree := SheetTree.splitY (2838142256204656773431296) n149 n156
noncomputable def n172 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S003.t12
noncomputable def n173 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S003.t13
noncomputable def n171 : SheetTree := SheetTree.splitY (2831058706480352305610752) n172 n173
noncomputable def n175 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S003.t14
noncomputable def n176 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S003.t15
noncomputable def n174 : SheetTree := SheetTree.splitY (2831058706480352305610752) n175 n176
noncomputable def n170 : SheetTree := SheetTree.splitX (1544213839898373984878592) n171 n174
noncomputable def n179 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S003.t16
noncomputable def n180 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S003.t17
noncomputable def n178 : SheetTree := SheetTree.splitY (2845225805928961241251840) n179 n180
noncomputable def n182 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S003.t18
noncomputable def n183 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S003.t19
noncomputable def n181 : SheetTree := SheetTree.splitY (2845225805928961241251840) n182 n183
noncomputable def n177 : SheetTree := SheetTree.splitX (1544213839898373984878592) n178 n181
noncomputable def n169 : SheetTree := SheetTree.splitY (2838142256204656773431296) n170 n177
noncomputable def n147 : SheetTree := SheetTree.splitX (1539491473415504339664896) n148 n169
noncomputable def n125 : SheetTree := SheetTree.splitY (2823975156756047837790208) n126 n147
noncomputable def n1 : SheetTree := SheetTree.splitX (1530046740449765049237504) n2 n125
noncomputable def n189 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S003.t20
noncomputable def n190 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S003.t21
noncomputable def n188 : SheetTree := SheetTree.splitX (1553658572864113275305984) n189 n190
noncomputable def n192 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S003.t22
noncomputable def n193 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S003.t23
noncomputable def n191 : SheetTree := SheetTree.splitX (1553658572864113275305984) n192 n193
noncomputable def n187 : SheetTree := SheetTree.splitY (2809808057307438902149120) n188 n191
noncomputable def n195 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S004.t0
noncomputable def n197 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S004.t1
noncomputable def n198 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S004.t2
noncomputable def n196 : SheetTree := SheetTree.splitX (1563103305829852565733376) n197 n198
noncomputable def n194 : SheetTree := SheetTree.splitY (2809808057307438902149120) n195 n196
noncomputable def n186 : SheetTree := SheetTree.splitX (1558380939346982920519680) n187 n194
noncomputable def n202 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S004.t3
noncomputable def n203 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S004.t4
noncomputable def n201 : SheetTree := SheetTree.splitX (1553658572864113275305984) n202 n203
noncomputable def n206 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S004.t5
noncomputable def n207 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S004.t6
noncomputable def n205 : SheetTree := SheetTree.splitY (2845225805928961241251840) n206 n207
noncomputable def n209 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S004.t7
noncomputable def n210 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S004.t8
noncomputable def n208 : SheetTree := SheetTree.splitY (2845225805928961241251840) n209 n210
noncomputable def n204 : SheetTree := SheetTree.splitX (1553658572864113275305984) n205 n208
noncomputable def n200 : SheetTree := SheetTree.splitY (2838142256204656773431296) n201 n204
noncomputable def n213 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S004.t9
noncomputable def n214 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S004.t10
noncomputable def n212 : SheetTree := SheetTree.splitX (1563103305829852565733376) n213 n214
noncomputable def n216 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S004.t11
noncomputable def n217 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S004.t12
noncomputable def n215 : SheetTree := SheetTree.splitX (1563103305829852565733376) n216 n217
noncomputable def n211 : SheetTree := SheetTree.splitY (2838142256204656773431296) n212 n215
noncomputable def n199 : SheetTree := SheetTree.splitX (1558380939346982920519680) n200 n211
noncomputable def n185 : SheetTree := SheetTree.splitY (2823975156756047837790208) n186 n199
noncomputable def n221 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S004.t13
noncomputable def n222 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S004.t14
noncomputable def n220 : SheetTree := SheetTree.splitY (2809808057307438902149120) n221 n222
noncomputable def n224 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S004.t15
noncomputable def n225 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S004.t16
noncomputable def n223 : SheetTree := SheetTree.splitY (2809808057307438902149120) n224 n225
noncomputable def n219 : SheetTree := SheetTree.splitX (1577270405278461501374464) n220 n223
noncomputable def n229 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S004.t17
noncomputable def n230 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S004.t18
noncomputable def n228 : SheetTree := SheetTree.splitX (1572548038795591856160768) n229 n230
noncomputable def n232 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S004.t19
noncomputable def n233 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S004.t20
noncomputable def n231 : SheetTree := SheetTree.splitX (1572548038795591856160768) n232 n233
noncomputable def n227 : SheetTree := SheetTree.splitY (2838142256204656773431296) n228 n231
noncomputable def n235 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S004.t21
noncomputable def n237 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S004.t22
noncomputable def n238 : SheetTree := SheetTree.leaf K03T8261.Tcut1h01k26.S004.t23
noncomputable def n236 : SheetTree := SheetTree.splitX (1581992771761331146588160) n237 n238
noncomputable def n234 : SheetTree := SheetTree.splitY (2838142256204656773431296) n235 n236
noncomputable def n226 : SheetTree := SheetTree.splitX (1577270405278461501374464) n227 n234
noncomputable def n218 : SheetTree := SheetTree.splitY (2823975156756047837790208) n219 n226
noncomputable def n184 : SheetTree := SheetTree.splitX (1567825672312722210947072) n185 n218
noncomputable def n0 : SheetTree := SheetTree.splitX (1548936206381243630092288) n1 n184

noncomputable def tr : SheetTree := n0

theorem tr_box : tr.checkBox xLo xHi yLo yHi = true := by decide +kernel

theorem n7_s : checkSeamsFuel n7 (1511157274518286468382720) (1515879641001156113596416) (2795640957858829966508032) (2802724507583134434328576) = true := seamsFuel_leaf _ _ _ _ _
theorem n7_a : AllLeaves (fun T => checkTileG R3K T = true) n7 := K03T8261.Tcut1h01k26.S000.t0_ok
theorem n7_z : AllLeaves (fun T => checkNZTile nz3 T = true) n7 := K03T8261.Tcut1h01k26.S000.t0_nz
theorem n9_s : checkSeamsFuel n9 (1511157274518286468382720) (1513518457759721290989568) (2802724507583134434328576) (2809808057307438902149120) = true := seamsFuel_leaf _ _ _ _ _
theorem n9_a : AllLeaves (fun T => checkTileG R3K T = true) n9 := K03T8261.Tcut1h01k26.S000.t1_ok
theorem n9_z : AllLeaves (fun T => checkNZTile nz3 T = true) n9 := K03T8261.Tcut1h01k26.S000.t1_nz
theorem n10_s : checkSeamsFuel n10 (1513518457759721290989568) (1515879641001156113596416) (2802724507583134434328576) (2809808057307438902149120) = true := seamsFuel_leaf _ _ _ _ _
theorem n10_a : AllLeaves (fun T => checkTileG R3K T = true) n10 := K03T8261.Tcut1h01k26.S000.t2_ok
theorem n10_z : AllLeaves (fun T => checkNZTile nz3 T = true) n10 := K03T8261.Tcut1h01k26.S000.t2_nz
theorem n8_st : checkSeamStripXFuel (n9.rightEdge.length + n10.leftEdge.length + 1) n9.rightEdge n10.leftEdge (2802724507583134434328576) (2809808057307438902149120) = true := by decide +kernel
theorem n8_s : checkSeamsFuel n8 (1511157274518286468382720) (1515879641001156113596416) (2802724507583134434328576) (2809808057307438902149120) = true := seamsFuel_splitX n9_s n10_s n8_st
theorem n8_a : AllLeaves (fun T => checkTileG R3K T = true) n8 := And.intro n9_a n10_a
theorem n8_z : AllLeaves (fun T => checkNZTile nz3 T = true) n8 := And.intro n9_z n10_z
theorem n6_st : checkSeamStripYFuel (n7.topEdge.length + n8.botEdge.length + 1) n7.topEdge n8.botEdge (1511157274518286468382720) (1515879641001156113596416) = true := by decide +kernel
theorem n6_s : checkSeamsFuel n6 (1511157274518286468382720) (1515879641001156113596416) (2795640957858829966508032) (2809808057307438902149120) = true := seamsFuel_splitY n7_s n8_s n6_st
theorem n6_a : AllLeaves (fun T => checkTileG R3K T = true) n6 := And.intro n7_a n8_a
theorem n6_z : AllLeaves (fun T => checkNZTile nz3 T = true) n6 := And.intro n7_z n8_z
theorem n12_s : checkSeamsFuel n12 (1515879641001156113596416) (1520602007484025758810112) (2795640957858829966508032) (2802724507583134434328576) = true := seamsFuel_leaf _ _ _ _ _
theorem n12_a : AllLeaves (fun T => checkTileG R3K T = true) n12 := K03T8261.Tcut1h01k26.S000.t3_ok
theorem n12_z : AllLeaves (fun T => checkNZTile nz3 T = true) n12 := K03T8261.Tcut1h01k26.S000.t3_nz
theorem n13_s : checkSeamsFuel n13 (1515879641001156113596416) (1520602007484025758810112) (2802724507583134434328576) (2809808057307438902149120) = true := seamsFuel_leaf _ _ _ _ _
theorem n13_a : AllLeaves (fun T => checkTileG R3K T = true) n13 := K03T8261.Tcut1h01k26.S000.t4_ok
theorem n13_z : AllLeaves (fun T => checkNZTile nz3 T = true) n13 := K03T8261.Tcut1h01k26.S000.t4_nz
theorem n11_st : checkSeamStripYFuel (n12.topEdge.length + n13.botEdge.length + 1) n12.topEdge n13.botEdge (1515879641001156113596416) (1520602007484025758810112) = true := by decide +kernel
theorem n11_s : checkSeamsFuel n11 (1515879641001156113596416) (1520602007484025758810112) (2795640957858829966508032) (2809808057307438902149120) = true := seamsFuel_splitY n12_s n13_s n11_st
theorem n11_a : AllLeaves (fun T => checkTileG R3K T = true) n11 := And.intro n12_a n13_a
theorem n11_z : AllLeaves (fun T => checkNZTile nz3 T = true) n11 := And.intro n12_z n13_z
theorem n5_st : checkSeamStripXFuel (n6.rightEdge.length + n11.leftEdge.length + 1) n6.rightEdge n11.leftEdge (2795640957858829966508032) (2809808057307438902149120) = true := by decide +kernel
theorem n5_s : checkSeamsFuel n5 (1511157274518286468382720) (1520602007484025758810112) (2795640957858829966508032) (2809808057307438902149120) = true := seamsFuel_splitX n6_s n11_s n5_st
theorem n5_a : AllLeaves (fun T => checkTileG R3K T = true) n5 := And.intro n6_a n11_a
theorem n5_z : AllLeaves (fun T => checkNZTile nz3 T = true) n5 := And.intro n6_z n11_z
theorem n17_s : checkSeamsFuel n17 (1511157274518286468382720) (1513518457759721290989568) (2809808057307438902149120) (2816891607031743369969664) = true := seamsFuel_leaf _ _ _ _ _
theorem n17_a : AllLeaves (fun T => checkTileG R3K T = true) n17 := K03T8261.Tcut1h01k26.S000.t5_ok
theorem n17_z : AllLeaves (fun T => checkNZTile nz3 T = true) n17 := K03T8261.Tcut1h01k26.S000.t5_nz
theorem n18_s : checkSeamsFuel n18 (1513518457759721290989568) (1515879641001156113596416) (2809808057307438902149120) (2816891607031743369969664) = true := seamsFuel_leaf _ _ _ _ _
theorem n18_a : AllLeaves (fun T => checkTileG R3K T = true) n18 := K03T8261.Tcut1h01k26.S000.t6_ok
theorem n18_z : AllLeaves (fun T => checkNZTile nz3 T = true) n18 := K03T8261.Tcut1h01k26.S000.t6_nz
theorem n16_st : checkSeamStripXFuel (n17.rightEdge.length + n18.leftEdge.length + 1) n17.rightEdge n18.leftEdge (2809808057307438902149120) (2816891607031743369969664) = true := by decide +kernel
theorem n16_s : checkSeamsFuel n16 (1511157274518286468382720) (1515879641001156113596416) (2809808057307438902149120) (2816891607031743369969664) = true := seamsFuel_splitX n17_s n18_s n16_st
theorem n16_a : AllLeaves (fun T => checkTileG R3K T = true) n16 := And.intro n17_a n18_a
theorem n16_z : AllLeaves (fun T => checkNZTile nz3 T = true) n16 := And.intro n17_z n18_z
theorem n20_s : checkSeamsFuel n20 (1511157274518286468382720) (1513518457759721290989568) (2816891607031743369969664) (2823975156756047837790208) = true := seamsFuel_leaf _ _ _ _ _
theorem n20_a : AllLeaves (fun T => checkTileG R3K T = true) n20 := K03T8261.Tcut1h01k26.S000.t7_ok
theorem n20_z : AllLeaves (fun T => checkNZTile nz3 T = true) n20 := K03T8261.Tcut1h01k26.S000.t7_nz
theorem n21_s : checkSeamsFuel n21 (1513518457759721290989568) (1515879641001156113596416) (2816891607031743369969664) (2823975156756047837790208) = true := seamsFuel_leaf _ _ _ _ _
theorem n21_a : AllLeaves (fun T => checkTileG R3K T = true) n21 := K03T8261.Tcut1h01k26.S000.t8_ok
theorem n21_z : AllLeaves (fun T => checkNZTile nz3 T = true) n21 := K03T8261.Tcut1h01k26.S000.t8_nz
theorem n19_st : checkSeamStripXFuel (n20.rightEdge.length + n21.leftEdge.length + 1) n20.rightEdge n21.leftEdge (2816891607031743369969664) (2823975156756047837790208) = true := by decide +kernel
theorem n19_s : checkSeamsFuel n19 (1511157274518286468382720) (1515879641001156113596416) (2816891607031743369969664) (2823975156756047837790208) = true := seamsFuel_splitX n20_s n21_s n19_st
theorem n19_a : AllLeaves (fun T => checkTileG R3K T = true) n19 := And.intro n20_a n21_a
theorem n19_z : AllLeaves (fun T => checkNZTile nz3 T = true) n19 := And.intro n20_z n21_z
theorem n15_st : checkSeamStripYFuel (n16.topEdge.length + n19.botEdge.length + 1) n16.topEdge n19.botEdge (1511157274518286468382720) (1515879641001156113596416) = true := by decide +kernel
theorem n15_s : checkSeamsFuel n15 (1511157274518286468382720) (1515879641001156113596416) (2809808057307438902149120) (2823975156756047837790208) = true := seamsFuel_splitY n16_s n19_s n15_st
theorem n15_a : AllLeaves (fun T => checkTileG R3K T = true) n15 := And.intro n16_a n19_a
theorem n15_z : AllLeaves (fun T => checkNZTile nz3 T = true) n15 := And.intro n16_z n19_z
theorem n24_s : checkSeamsFuel n24 (1515879641001156113596416) (1518240824242590936203264) (2809808057307438902149120) (2816891607031743369969664) = true := seamsFuel_leaf _ _ _ _ _
theorem n24_a : AllLeaves (fun T => checkTileG R3K T = true) n24 := K03T8261.Tcut1h01k26.S000.t9_ok
theorem n24_z : AllLeaves (fun T => checkNZTile nz3 T = true) n24 := K03T8261.Tcut1h01k26.S000.t9_nz
theorem n25_s : checkSeamsFuel n25 (1518240824242590936203264) (1520602007484025758810112) (2809808057307438902149120) (2816891607031743369969664) = true := seamsFuel_leaf _ _ _ _ _
theorem n25_a : AllLeaves (fun T => checkTileG R3K T = true) n25 := K03T8261.Tcut1h01k26.S000.t10_ok
theorem n25_z : AllLeaves (fun T => checkNZTile nz3 T = true) n25 := K03T8261.Tcut1h01k26.S000.t10_nz
theorem n23_st : checkSeamStripXFuel (n24.rightEdge.length + n25.leftEdge.length + 1) n24.rightEdge n25.leftEdge (2809808057307438902149120) (2816891607031743369969664) = true := by decide +kernel
theorem n23_s : checkSeamsFuel n23 (1515879641001156113596416) (1520602007484025758810112) (2809808057307438902149120) (2816891607031743369969664) = true := seamsFuel_splitX n24_s n25_s n23_st
theorem n23_a : AllLeaves (fun T => checkTileG R3K T = true) n23 := And.intro n24_a n25_a
theorem n23_z : AllLeaves (fun T => checkNZTile nz3 T = true) n23 := And.intro n24_z n25_z
theorem n27_s : checkSeamsFuel n27 (1515879641001156113596416) (1518240824242590936203264) (2816891607031743369969664) (2823975156756047837790208) = true := seamsFuel_leaf _ _ _ _ _
theorem n27_a : AllLeaves (fun T => checkTileG R3K T = true) n27 := K03T8261.Tcut1h01k26.S000.t11_ok
theorem n27_z : AllLeaves (fun T => checkNZTile nz3 T = true) n27 := K03T8261.Tcut1h01k26.S000.t11_nz
theorem n28_s : checkSeamsFuel n28 (1518240824242590936203264) (1520602007484025758810112) (2816891607031743369969664) (2823975156756047837790208) = true := seamsFuel_leaf _ _ _ _ _
theorem n28_a : AllLeaves (fun T => checkTileG R3K T = true) n28 := K03T8261.Tcut1h01k26.S000.t12_ok
theorem n28_z : AllLeaves (fun T => checkNZTile nz3 T = true) n28 := K03T8261.Tcut1h01k26.S000.t12_nz
theorem n26_st : checkSeamStripXFuel (n27.rightEdge.length + n28.leftEdge.length + 1) n27.rightEdge n28.leftEdge (2816891607031743369969664) (2823975156756047837790208) = true := by decide +kernel
theorem n26_s : checkSeamsFuel n26 (1515879641001156113596416) (1520602007484025758810112) (2816891607031743369969664) (2823975156756047837790208) = true := seamsFuel_splitX n27_s n28_s n26_st
theorem n26_a : AllLeaves (fun T => checkTileG R3K T = true) n26 := And.intro n27_a n28_a
theorem n26_z : AllLeaves (fun T => checkNZTile nz3 T = true) n26 := And.intro n27_z n28_z
theorem n22_st : checkSeamStripYFuel (n23.topEdge.length + n26.botEdge.length + 1) n23.topEdge n26.botEdge (1515879641001156113596416) (1520602007484025758810112) = true := by decide +kernel
theorem n22_s : checkSeamsFuel n22 (1515879641001156113596416) (1520602007484025758810112) (2809808057307438902149120) (2823975156756047837790208) = true := seamsFuel_splitY n23_s n26_s n22_st
theorem n22_a : AllLeaves (fun T => checkTileG R3K T = true) n22 := And.intro n23_a n26_a
theorem n22_z : AllLeaves (fun T => checkNZTile nz3 T = true) n22 := And.intro n23_z n26_z
theorem n14_st : checkSeamStripXFuel (n15.rightEdge.length + n22.leftEdge.length + 1) n15.rightEdge n22.leftEdge (2809808057307438902149120) (2823975156756047837790208) = true := by decide +kernel
theorem n14_s : checkSeamsFuel n14 (1511157274518286468382720) (1520602007484025758810112) (2809808057307438902149120) (2823975156756047837790208) = true := seamsFuel_splitX n15_s n22_s n14_st
theorem n14_a : AllLeaves (fun T => checkTileG R3K T = true) n14 := And.intro n15_a n22_a
theorem n14_z : AllLeaves (fun T => checkNZTile nz3 T = true) n14 := And.intro n15_z n22_z
theorem n4_st : checkSeamStripYFuel (n5.topEdge.length + n14.botEdge.length + 1) n5.topEdge n14.botEdge (1511157274518286468382720) (1520602007484025758810112) = true := by decide +kernel
theorem n4_s : checkSeamsFuel n4 (1511157274518286468382720) (1520602007484025758810112) (2795640957858829966508032) (2823975156756047837790208) = true := seamsFuel_splitY n5_s n14_s n4_st
theorem n4_a : AllLeaves (fun T => checkTileG R3K T = true) n4 := And.intro n5_a n14_a
theorem n4_z : AllLeaves (fun T => checkNZTile nz3 T = true) n4 := And.intro n5_z n14_z
theorem n32_s : checkSeamsFuel n32 (1520602007484025758810112) (1525324373966895404023808) (2795640957858829966508032) (2802724507583134434328576) = true := seamsFuel_leaf _ _ _ _ _
theorem n32_a : AllLeaves (fun T => checkTileG R3K T = true) n32 := K03T8261.Tcut1h01k26.S000.t13_ok
theorem n32_z : AllLeaves (fun T => checkNZTile nz3 T = true) n32 := K03T8261.Tcut1h01k26.S000.t13_nz
theorem n33_s : checkSeamsFuel n33 (1520602007484025758810112) (1525324373966895404023808) (2802724507583134434328576) (2809808057307438902149120) = true := seamsFuel_leaf _ _ _ _ _
theorem n33_a : AllLeaves (fun T => checkTileG R3K T = true) n33 := K03T8261.Tcut1h01k26.S000.t14_ok
theorem n33_z : AllLeaves (fun T => checkNZTile nz3 T = true) n33 := K03T8261.Tcut1h01k26.S000.t14_nz
theorem n31_st : checkSeamStripYFuel (n32.topEdge.length + n33.botEdge.length + 1) n32.topEdge n33.botEdge (1520602007484025758810112) (1525324373966895404023808) = true := by decide +kernel
theorem n31_s : checkSeamsFuel n31 (1520602007484025758810112) (1525324373966895404023808) (2795640957858829966508032) (2809808057307438902149120) = true := seamsFuel_splitY n32_s n33_s n31_st
theorem n31_a : AllLeaves (fun T => checkTileG R3K T = true) n31 := And.intro n32_a n33_a
theorem n31_z : AllLeaves (fun T => checkNZTile nz3 T = true) n31 := And.intro n32_z n33_z
theorem n35_s : checkSeamsFuel n35 (1525324373966895404023808) (1530046740449765049237504) (2795640957858829966508032) (2802724507583134434328576) = true := seamsFuel_leaf _ _ _ _ _
theorem n35_a : AllLeaves (fun T => checkTileG R3K T = true) n35 := K03T8261.Tcut1h01k26.S000.t15_ok
theorem n35_z : AllLeaves (fun T => checkNZTile nz3 T = true) n35 := K03T8261.Tcut1h01k26.S000.t15_nz
theorem n36_s : checkSeamsFuel n36 (1525324373966895404023808) (1530046740449765049237504) (2802724507583134434328576) (2809808057307438902149120) = true := seamsFuel_leaf _ _ _ _ _
theorem n36_a : AllLeaves (fun T => checkTileG R3K T = true) n36 := K03T8261.Tcut1h01k26.S000.t16_ok
theorem n36_z : AllLeaves (fun T => checkNZTile nz3 T = true) n36 := K03T8261.Tcut1h01k26.S000.t16_nz
theorem n34_st : checkSeamStripYFuel (n35.topEdge.length + n36.botEdge.length + 1) n35.topEdge n36.botEdge (1525324373966895404023808) (1530046740449765049237504) = true := by decide +kernel
theorem n34_s : checkSeamsFuel n34 (1525324373966895404023808) (1530046740449765049237504) (2795640957858829966508032) (2809808057307438902149120) = true := seamsFuel_splitY n35_s n36_s n34_st
theorem n34_a : AllLeaves (fun T => checkTileG R3K T = true) n34 := And.intro n35_a n36_a
theorem n34_z : AllLeaves (fun T => checkNZTile nz3 T = true) n34 := And.intro n35_z n36_z
theorem n30_st : checkSeamStripXFuel (n31.rightEdge.length + n34.leftEdge.length + 1) n31.rightEdge n34.leftEdge (2795640957858829966508032) (2809808057307438902149120) = true := by decide +kernel
theorem n30_s : checkSeamsFuel n30 (1520602007484025758810112) (1530046740449765049237504) (2795640957858829966508032) (2809808057307438902149120) = true := seamsFuel_splitX n31_s n34_s n30_st
theorem n30_a : AllLeaves (fun T => checkTileG R3K T = true) n30 := And.intro n31_a n34_a
theorem n30_z : AllLeaves (fun T => checkNZTile nz3 T = true) n30 := And.intro n31_z n34_z
theorem n39_s : checkSeamsFuel n39 (1520602007484025758810112) (1525324373966895404023808) (2809808057307438902149120) (2816891607031743369969664) = true := seamsFuel_leaf _ _ _ _ _
theorem n39_a : AllLeaves (fun T => checkTileG R3K T = true) n39 := K03T8261.Tcut1h01k26.S000.t17_ok
theorem n39_z : AllLeaves (fun T => checkNZTile nz3 T = true) n39 := K03T8261.Tcut1h01k26.S000.t17_nz
theorem n40_s : checkSeamsFuel n40 (1520602007484025758810112) (1525324373966895404023808) (2816891607031743369969664) (2823975156756047837790208) = true := seamsFuel_leaf _ _ _ _ _
theorem n40_a : AllLeaves (fun T => checkTileG R3K T = true) n40 := K03T8261.Tcut1h01k26.S000.t18_ok
theorem n40_z : AllLeaves (fun T => checkNZTile nz3 T = true) n40 := K03T8261.Tcut1h01k26.S000.t18_nz
theorem n38_st : checkSeamStripYFuel (n39.topEdge.length + n40.botEdge.length + 1) n39.topEdge n40.botEdge (1520602007484025758810112) (1525324373966895404023808) = true := by decide +kernel
theorem n38_s : checkSeamsFuel n38 (1520602007484025758810112) (1525324373966895404023808) (2809808057307438902149120) (2823975156756047837790208) = true := seamsFuel_splitY n39_s n40_s n38_st
theorem n38_a : AllLeaves (fun T => checkTileG R3K T = true) n38 := And.intro n39_a n40_a
theorem n38_z : AllLeaves (fun T => checkNZTile nz3 T = true) n38 := And.intro n39_z n40_z
theorem n42_s : checkSeamsFuel n42 (1525324373966895404023808) (1530046740449765049237504) (2809808057307438902149120) (2816891607031743369969664) = true := seamsFuel_leaf _ _ _ _ _
theorem n42_a : AllLeaves (fun T => checkTileG R3K T = true) n42 := K03T8261.Tcut1h01k26.S000.t19_ok
theorem n42_z : AllLeaves (fun T => checkNZTile nz3 T = true) n42 := K03T8261.Tcut1h01k26.S000.t19_nz
theorem n43_s : checkSeamsFuel n43 (1525324373966895404023808) (1530046740449765049237504) (2816891607031743369969664) (2823975156756047837790208) = true := seamsFuel_leaf _ _ _ _ _
theorem n43_a : AllLeaves (fun T => checkTileG R3K T = true) n43 := K03T8261.Tcut1h01k26.S000.t20_ok
theorem n43_z : AllLeaves (fun T => checkNZTile nz3 T = true) n43 := K03T8261.Tcut1h01k26.S000.t20_nz
theorem n41_st : checkSeamStripYFuel (n42.topEdge.length + n43.botEdge.length + 1) n42.topEdge n43.botEdge (1525324373966895404023808) (1530046740449765049237504) = true := by decide +kernel
theorem n41_s : checkSeamsFuel n41 (1525324373966895404023808) (1530046740449765049237504) (2809808057307438902149120) (2823975156756047837790208) = true := seamsFuel_splitY n42_s n43_s n41_st
theorem n41_a : AllLeaves (fun T => checkTileG R3K T = true) n41 := And.intro n42_a n43_a
theorem n41_z : AllLeaves (fun T => checkNZTile nz3 T = true) n41 := And.intro n42_z n43_z
theorem n37_st : checkSeamStripXFuel (n38.rightEdge.length + n41.leftEdge.length + 1) n38.rightEdge n41.leftEdge (2809808057307438902149120) (2823975156756047837790208) = true := by decide +kernel
theorem n37_s : checkSeamsFuel n37 (1520602007484025758810112) (1530046740449765049237504) (2809808057307438902149120) (2823975156756047837790208) = true := seamsFuel_splitX n38_s n41_s n37_st
theorem n37_a : AllLeaves (fun T => checkTileG R3K T = true) n37 := And.intro n38_a n41_a
theorem n37_z : AllLeaves (fun T => checkNZTile nz3 T = true) n37 := And.intro n38_z n41_z
theorem n29_st : checkSeamStripYFuel (n30.topEdge.length + n37.botEdge.length + 1) n30.topEdge n37.botEdge (1520602007484025758810112) (1530046740449765049237504) = true := by decide +kernel
theorem n29_s : checkSeamsFuel n29 (1520602007484025758810112) (1530046740449765049237504) (2795640957858829966508032) (2823975156756047837790208) = true := seamsFuel_splitY n30_s n37_s n29_st
theorem n29_a : AllLeaves (fun T => checkTileG R3K T = true) n29 := And.intro n30_a n37_a
theorem n29_z : AllLeaves (fun T => checkNZTile nz3 T = true) n29 := And.intro n30_z n37_z
theorem n3_st : checkSeamStripXFuel (n4.rightEdge.length + n29.leftEdge.length + 1) n4.rightEdge n29.leftEdge (2795640957858829966508032) (2823975156756047837790208) = true := by decide +kernel
theorem n3_s : checkSeamsFuel n3 (1511157274518286468382720) (1530046740449765049237504) (2795640957858829966508032) (2823975156756047837790208) = true := seamsFuel_splitX n4_s n29_s n3_st
theorem n3_a : AllLeaves (fun T => checkTileG R3K T = true) n3 := And.intro n4_a n29_a
theorem n3_z : AllLeaves (fun T => checkNZTile nz3 T = true) n3 := And.intro n4_z n29_z
theorem n49_s : checkSeamsFuel n49 (1511157274518286468382720) (1513518457759721290989568) (2823975156756047837790208) (2831058706480352305610752) = true := seamsFuel_leaf _ _ _ _ _
theorem n49_a : AllLeaves (fun T => checkTileG R3K T = true) n49 := K03T8261.Tcut1h01k26.S000.t21_ok
theorem n49_z : AllLeaves (fun T => checkNZTile nz3 T = true) n49 := K03T8261.Tcut1h01k26.S000.t21_nz
theorem n50_s : checkSeamsFuel n50 (1513518457759721290989568) (1515879641001156113596416) (2823975156756047837790208) (2831058706480352305610752) = true := seamsFuel_leaf _ _ _ _ _
theorem n50_a : AllLeaves (fun T => checkTileG R3K T = true) n50 := K03T8261.Tcut1h01k26.S000.t22_ok
theorem n50_z : AllLeaves (fun T => checkNZTile nz3 T = true) n50 := K03T8261.Tcut1h01k26.S000.t22_nz
theorem n48_st : checkSeamStripXFuel (n49.rightEdge.length + n50.leftEdge.length + 1) n49.rightEdge n50.leftEdge (2823975156756047837790208) (2831058706480352305610752) = true := by decide +kernel
theorem n48_s : checkSeamsFuel n48 (1511157274518286468382720) (1515879641001156113596416) (2823975156756047837790208) (2831058706480352305610752) = true := seamsFuel_splitX n49_s n50_s n48_st
theorem n48_a : AllLeaves (fun T => checkTileG R3K T = true) n48 := And.intro n49_a n50_a
theorem n48_z : AllLeaves (fun T => checkNZTile nz3 T = true) n48 := And.intro n49_z n50_z
theorem n53_s : checkSeamsFuel n53 (1511157274518286468382720) (1513518457759721290989568) (2831058706480352305610752) (2834600481342504539521024) = true := seamsFuel_leaf _ _ _ _ _
theorem n53_a : AllLeaves (fun T => checkTileG R3K T = true) n53 := K03T8261.Tcut1h01k26.S000.t23_ok
theorem n53_z : AllLeaves (fun T => checkNZTile nz3 T = true) n53 := K03T8261.Tcut1h01k26.S000.t23_nz
theorem n54_s : checkSeamsFuel n54 (1511157274518286468382720) (1513518457759721290989568) (2834600481342504539521024) (2838142256204656773431296) = true := seamsFuel_leaf _ _ _ _ _
theorem n54_a : AllLeaves (fun T => checkTileG R3K T = true) n54 := K03T8261.Tcut1h01k26.S001.t0_ok
theorem n54_z : AllLeaves (fun T => checkNZTile nz3 T = true) n54 := K03T8261.Tcut1h01k26.S001.t0_nz
theorem n52_st : checkSeamStripYFuel (n53.topEdge.length + n54.botEdge.length + 1) n53.topEdge n54.botEdge (1511157274518286468382720) (1513518457759721290989568) = true := by decide +kernel
theorem n52_s : checkSeamsFuel n52 (1511157274518286468382720) (1513518457759721290989568) (2831058706480352305610752) (2838142256204656773431296) = true := seamsFuel_splitY n53_s n54_s n52_st
theorem n52_a : AllLeaves (fun T => checkTileG R3K T = true) n52 := And.intro n53_a n54_a
theorem n52_z : AllLeaves (fun T => checkNZTile nz3 T = true) n52 := And.intro n53_z n54_z
theorem n56_s : checkSeamsFuel n56 (1513518457759721290989568) (1515879641001156113596416) (2831058706480352305610752) (2834600481342504539521024) = true := seamsFuel_leaf _ _ _ _ _
theorem n56_a : AllLeaves (fun T => checkTileG R3K T = true) n56 := K03T8261.Tcut1h01k26.S001.t1_ok
theorem n56_z : AllLeaves (fun T => checkNZTile nz3 T = true) n56 := K03T8261.Tcut1h01k26.S001.t1_nz
theorem n57_s : checkSeamsFuel n57 (1513518457759721290989568) (1515879641001156113596416) (2834600481342504539521024) (2838142256204656773431296) = true := seamsFuel_leaf _ _ _ _ _
theorem n57_a : AllLeaves (fun T => checkTileG R3K T = true) n57 := K03T8261.Tcut1h01k26.S001.t2_ok
theorem n57_z : AllLeaves (fun T => checkNZTile nz3 T = true) n57 := K03T8261.Tcut1h01k26.S001.t2_nz
theorem n55_st : checkSeamStripYFuel (n56.topEdge.length + n57.botEdge.length + 1) n56.topEdge n57.botEdge (1513518457759721290989568) (1515879641001156113596416) = true := by decide +kernel
theorem n55_s : checkSeamsFuel n55 (1513518457759721290989568) (1515879641001156113596416) (2831058706480352305610752) (2838142256204656773431296) = true := seamsFuel_splitY n56_s n57_s n55_st
theorem n55_a : AllLeaves (fun T => checkTileG R3K T = true) n55 := And.intro n56_a n57_a
theorem n55_z : AllLeaves (fun T => checkNZTile nz3 T = true) n55 := And.intro n56_z n57_z
theorem n51_st : checkSeamStripXFuel (n52.rightEdge.length + n55.leftEdge.length + 1) n52.rightEdge n55.leftEdge (2831058706480352305610752) (2838142256204656773431296) = true := by decide +kernel
theorem n51_s : checkSeamsFuel n51 (1511157274518286468382720) (1515879641001156113596416) (2831058706480352305610752) (2838142256204656773431296) = true := seamsFuel_splitX n52_s n55_s n51_st
theorem n51_a : AllLeaves (fun T => checkTileG R3K T = true) n51 := And.intro n52_a n55_a
theorem n51_z : AllLeaves (fun T => checkNZTile nz3 T = true) n51 := And.intro n52_z n55_z
theorem n47_st : checkSeamStripYFuel (n48.topEdge.length + n51.botEdge.length + 1) n48.topEdge n51.botEdge (1511157274518286468382720) (1515879641001156113596416) = true := by decide +kernel
theorem n47_s : checkSeamsFuel n47 (1511157274518286468382720) (1515879641001156113596416) (2823975156756047837790208) (2838142256204656773431296) = true := seamsFuel_splitY n48_s n51_s n47_st
theorem n47_a : AllLeaves (fun T => checkTileG R3K T = true) n47 := And.intro n48_a n51_a
theorem n47_z : AllLeaves (fun T => checkNZTile nz3 T = true) n47 := And.intro n48_z n51_z
theorem n60_s : checkSeamsFuel n60 (1515879641001156113596416) (1518240824242590936203264) (2823975156756047837790208) (2831058706480352305610752) = true := seamsFuel_leaf _ _ _ _ _
theorem n60_a : AllLeaves (fun T => checkTileG R3K T = true) n60 := K03T8261.Tcut1h01k26.S001.t3_ok
theorem n60_z : AllLeaves (fun T => checkNZTile nz3 T = true) n60 := K03T8261.Tcut1h01k26.S001.t3_nz
theorem n61_s : checkSeamsFuel n61 (1518240824242590936203264) (1520602007484025758810112) (2823975156756047837790208) (2831058706480352305610752) = true := seamsFuel_leaf _ _ _ _ _
theorem n61_a : AllLeaves (fun T => checkTileG R3K T = true) n61 := K03T8261.Tcut1h01k26.S001.t4_ok
theorem n61_z : AllLeaves (fun T => checkNZTile nz3 T = true) n61 := K03T8261.Tcut1h01k26.S001.t4_nz
theorem n59_st : checkSeamStripXFuel (n60.rightEdge.length + n61.leftEdge.length + 1) n60.rightEdge n61.leftEdge (2823975156756047837790208) (2831058706480352305610752) = true := by decide +kernel
theorem n59_s : checkSeamsFuel n59 (1515879641001156113596416) (1520602007484025758810112) (2823975156756047837790208) (2831058706480352305610752) = true := seamsFuel_splitX n60_s n61_s n59_st
theorem n59_a : AllLeaves (fun T => checkTileG R3K T = true) n59 := And.intro n60_a n61_a
theorem n59_z : AllLeaves (fun T => checkNZTile nz3 T = true) n59 := And.intro n60_z n61_z
theorem n63_s : checkSeamsFuel n63 (1515879641001156113596416) (1518240824242590936203264) (2831058706480352305610752) (2838142256204656773431296) = true := seamsFuel_leaf _ _ _ _ _
theorem n63_a : AllLeaves (fun T => checkTileG R3K T = true) n63 := K03T8261.Tcut1h01k26.S001.t5_ok
theorem n63_z : AllLeaves (fun T => checkNZTile nz3 T = true) n63 := K03T8261.Tcut1h01k26.S001.t5_nz
theorem n64_s : checkSeamsFuel n64 (1518240824242590936203264) (1520602007484025758810112) (2831058706480352305610752) (2838142256204656773431296) = true := seamsFuel_leaf _ _ _ _ _
theorem n64_a : AllLeaves (fun T => checkTileG R3K T = true) n64 := K03T8261.Tcut1h01k26.S001.t6_ok
theorem n64_z : AllLeaves (fun T => checkNZTile nz3 T = true) n64 := K03T8261.Tcut1h01k26.S001.t6_nz
theorem n62_st : checkSeamStripXFuel (n63.rightEdge.length + n64.leftEdge.length + 1) n63.rightEdge n64.leftEdge (2831058706480352305610752) (2838142256204656773431296) = true := by decide +kernel
theorem n62_s : checkSeamsFuel n62 (1515879641001156113596416) (1520602007484025758810112) (2831058706480352305610752) (2838142256204656773431296) = true := seamsFuel_splitX n63_s n64_s n62_st
theorem n62_a : AllLeaves (fun T => checkTileG R3K T = true) n62 := And.intro n63_a n64_a
theorem n62_z : AllLeaves (fun T => checkNZTile nz3 T = true) n62 := And.intro n63_z n64_z
theorem n58_st : checkSeamStripYFuel (n59.topEdge.length + n62.botEdge.length + 1) n59.topEdge n62.botEdge (1515879641001156113596416) (1520602007484025758810112) = true := by decide +kernel
theorem n58_s : checkSeamsFuel n58 (1515879641001156113596416) (1520602007484025758810112) (2823975156756047837790208) (2838142256204656773431296) = true := seamsFuel_splitY n59_s n62_s n58_st
theorem n58_a : AllLeaves (fun T => checkTileG R3K T = true) n58 := And.intro n59_a n62_a
theorem n58_z : AllLeaves (fun T => checkNZTile nz3 T = true) n58 := And.intro n59_z n62_z
theorem n46_st : checkSeamStripXFuel (n47.rightEdge.length + n58.leftEdge.length + 1) n47.rightEdge n58.leftEdge (2823975156756047837790208) (2838142256204656773431296) = true := by decide +kernel
theorem n46_s : checkSeamsFuel n46 (1511157274518286468382720) (1520602007484025758810112) (2823975156756047837790208) (2838142256204656773431296) = true := seamsFuel_splitX n47_s n58_s n46_st
theorem n46_a : AllLeaves (fun T => checkTileG R3K T = true) n46 := And.intro n47_a n58_a
theorem n46_z : AllLeaves (fun T => checkNZTile nz3 T = true) n46 := And.intro n47_z n58_z
theorem n69_s : checkSeamsFuel n69 (1511157274518286468382720) (1513518457759721290989568) (2838142256204656773431296) (2841684031066809007341568) = true := seamsFuel_leaf _ _ _ _ _
theorem n69_a : AllLeaves (fun T => checkTileG R3K T = true) n69 := K03T8261.Tcut1h01k26.S001.t7_ok
theorem n69_z : AllLeaves (fun T => checkNZTile nz3 T = true) n69 := K03T8261.Tcut1h01k26.S001.t7_nz
theorem n70_s : checkSeamsFuel n70 (1511157274518286468382720) (1513518457759721290989568) (2841684031066809007341568) (2845225805928961241251840) = true := seamsFuel_leaf _ _ _ _ _
theorem n70_a : AllLeaves (fun T => checkTileG R3K T = true) n70 := K03T8261.Tcut1h01k26.S001.t8_ok
theorem n70_z : AllLeaves (fun T => checkNZTile nz3 T = true) n70 := K03T8261.Tcut1h01k26.S001.t8_nz
theorem n68_st : checkSeamStripYFuel (n69.topEdge.length + n70.botEdge.length + 1) n69.topEdge n70.botEdge (1511157274518286468382720) (1513518457759721290989568) = true := by decide +kernel
theorem n68_s : checkSeamsFuel n68 (1511157274518286468382720) (1513518457759721290989568) (2838142256204656773431296) (2845225805928961241251840) = true := seamsFuel_splitY n69_s n70_s n68_st
theorem n68_a : AllLeaves (fun T => checkTileG R3K T = true) n68 := And.intro n69_a n70_a
theorem n68_z : AllLeaves (fun T => checkNZTile nz3 T = true) n68 := And.intro n69_z n70_z
theorem n72_s : checkSeamsFuel n72 (1513518457759721290989568) (1515879641001156113596416) (2838142256204656773431296) (2841684031066809007341568) = true := seamsFuel_leaf _ _ _ _ _
theorem n72_a : AllLeaves (fun T => checkTileG R3K T = true) n72 := K03T8261.Tcut1h01k26.S001.t9_ok
theorem n72_z : AllLeaves (fun T => checkNZTile nz3 T = true) n72 := K03T8261.Tcut1h01k26.S001.t9_nz
theorem n73_s : checkSeamsFuel n73 (1513518457759721290989568) (1515879641001156113596416) (2841684031066809007341568) (2845225805928961241251840) = true := seamsFuel_leaf _ _ _ _ _
theorem n73_a : AllLeaves (fun T => checkTileG R3K T = true) n73 := K03T8261.Tcut1h01k26.S001.t10_ok
theorem n73_z : AllLeaves (fun T => checkNZTile nz3 T = true) n73 := K03T8261.Tcut1h01k26.S001.t10_nz
theorem n71_st : checkSeamStripYFuel (n72.topEdge.length + n73.botEdge.length + 1) n72.topEdge n73.botEdge (1513518457759721290989568) (1515879641001156113596416) = true := by decide +kernel
theorem n71_s : checkSeamsFuel n71 (1513518457759721290989568) (1515879641001156113596416) (2838142256204656773431296) (2845225805928961241251840) = true := seamsFuel_splitY n72_s n73_s n71_st
theorem n71_a : AllLeaves (fun T => checkTileG R3K T = true) n71 := And.intro n72_a n73_a
theorem n71_z : AllLeaves (fun T => checkNZTile nz3 T = true) n71 := And.intro n72_z n73_z
theorem n67_st : checkSeamStripXFuel (n68.rightEdge.length + n71.leftEdge.length + 1) n68.rightEdge n71.leftEdge (2838142256204656773431296) (2845225805928961241251840) = true := by decide +kernel
theorem n67_s : checkSeamsFuel n67 (1511157274518286468382720) (1515879641001156113596416) (2838142256204656773431296) (2845225805928961241251840) = true := seamsFuel_splitX n68_s n71_s n67_st
theorem n67_a : AllLeaves (fun T => checkTileG R3K T = true) n67 := And.intro n68_a n71_a
theorem n67_z : AllLeaves (fun T => checkNZTile nz3 T = true) n67 := And.intro n68_z n71_z
theorem n76_s : checkSeamsFuel n76 (1511157274518286468382720) (1513518457759721290989568) (2845225805928961241251840) (2848767580791113475162112) = true := seamsFuel_leaf _ _ _ _ _
theorem n76_a : AllLeaves (fun T => checkTileG R3K T = true) n76 := K03T8261.Tcut1h01k26.S001.t11_ok
theorem n76_z : AllLeaves (fun T => checkNZTile nz3 T = true) n76 := K03T8261.Tcut1h01k26.S001.t11_nz
theorem n77_s : checkSeamsFuel n77 (1511157274518286468382720) (1513518457759721290989568) (2848767580791113475162112) (2852309355653265709072384) = true := seamsFuel_leaf _ _ _ _ _
theorem n77_a : AllLeaves (fun T => checkTileG R3K T = true) n77 := K03T8261.Tcut1h01k26.S001.t12_ok
theorem n77_z : AllLeaves (fun T => checkNZTile nz3 T = true) n77 := K03T8261.Tcut1h01k26.S001.t12_nz
theorem n75_st : checkSeamStripYFuel (n76.topEdge.length + n77.botEdge.length + 1) n76.topEdge n77.botEdge (1511157274518286468382720) (1513518457759721290989568) = true := by decide +kernel
theorem n75_s : checkSeamsFuel n75 (1511157274518286468382720) (1513518457759721290989568) (2845225805928961241251840) (2852309355653265709072384) = true := seamsFuel_splitY n76_s n77_s n75_st
theorem n75_a : AllLeaves (fun T => checkTileG R3K T = true) n75 := And.intro n76_a n77_a
theorem n75_z : AllLeaves (fun T => checkNZTile nz3 T = true) n75 := And.intro n76_z n77_z
theorem n79_s : checkSeamsFuel n79 (1513518457759721290989568) (1515879641001156113596416) (2845225805928961241251840) (2848767580791113475162112) = true := seamsFuel_leaf _ _ _ _ _
theorem n79_a : AllLeaves (fun T => checkTileG R3K T = true) n79 := K03T8261.Tcut1h01k26.S001.t13_ok
theorem n79_z : AllLeaves (fun T => checkNZTile nz3 T = true) n79 := K03T8261.Tcut1h01k26.S001.t13_nz
theorem n80_s : checkSeamsFuel n80 (1513518457759721290989568) (1515879641001156113596416) (2848767580791113475162112) (2852309355653265709072384) = true := seamsFuel_leaf _ _ _ _ _
theorem n80_a : AllLeaves (fun T => checkTileG R3K T = true) n80 := K03T8261.Tcut1h01k26.S001.t14_ok
theorem n80_z : AllLeaves (fun T => checkNZTile nz3 T = true) n80 := K03T8261.Tcut1h01k26.S001.t14_nz
theorem n78_st : checkSeamStripYFuel (n79.topEdge.length + n80.botEdge.length + 1) n79.topEdge n80.botEdge (1513518457759721290989568) (1515879641001156113596416) = true := by decide +kernel
theorem n78_s : checkSeamsFuel n78 (1513518457759721290989568) (1515879641001156113596416) (2845225805928961241251840) (2852309355653265709072384) = true := seamsFuel_splitY n79_s n80_s n78_st
theorem n78_a : AllLeaves (fun T => checkTileG R3K T = true) n78 := And.intro n79_a n80_a
theorem n78_z : AllLeaves (fun T => checkNZTile nz3 T = true) n78 := And.intro n79_z n80_z
theorem n74_st : checkSeamStripXFuel (n75.rightEdge.length + n78.leftEdge.length + 1) n75.rightEdge n78.leftEdge (2845225805928961241251840) (2852309355653265709072384) = true := by decide +kernel
theorem n74_s : checkSeamsFuel n74 (1511157274518286468382720) (1515879641001156113596416) (2845225805928961241251840) (2852309355653265709072384) = true := seamsFuel_splitX n75_s n78_s n74_st
theorem n74_a : AllLeaves (fun T => checkTileG R3K T = true) n74 := And.intro n75_a n78_a
theorem n74_z : AllLeaves (fun T => checkNZTile nz3 T = true) n74 := And.intro n75_z n78_z
theorem n66_st : checkSeamStripYFuel (n67.topEdge.length + n74.botEdge.length + 1) n67.topEdge n74.botEdge (1511157274518286468382720) (1515879641001156113596416) = true := by decide +kernel
theorem n66_s : checkSeamsFuel n66 (1511157274518286468382720) (1515879641001156113596416) (2838142256204656773431296) (2852309355653265709072384) = true := seamsFuel_splitY n67_s n74_s n66_st
theorem n66_a : AllLeaves (fun T => checkTileG R3K T = true) n66 := And.intro n67_a n74_a
theorem n66_z : AllLeaves (fun T => checkNZTile nz3 T = true) n66 := And.intro n67_z n74_z
theorem n84_s : checkSeamsFuel n84 (1515879641001156113596416) (1518240824242590936203264) (2838142256204656773431296) (2841684031066809007341568) = true := seamsFuel_leaf _ _ _ _ _
theorem n84_a : AllLeaves (fun T => checkTileG R3K T = true) n84 := K03T8261.Tcut1h01k26.S001.t15_ok
theorem n84_z : AllLeaves (fun T => checkNZTile nz3 T = true) n84 := K03T8261.Tcut1h01k26.S001.t15_nz
theorem n85_s : checkSeamsFuel n85 (1515879641001156113596416) (1518240824242590936203264) (2841684031066809007341568) (2845225805928961241251840) = true := seamsFuel_leaf _ _ _ _ _
theorem n85_a : AllLeaves (fun T => checkTileG R3K T = true) n85 := K03T8261.Tcut1h01k26.S001.t16_ok
theorem n85_z : AllLeaves (fun T => checkNZTile nz3 T = true) n85 := K03T8261.Tcut1h01k26.S001.t16_nz
theorem n83_st : checkSeamStripYFuel (n84.topEdge.length + n85.botEdge.length + 1) n84.topEdge n85.botEdge (1515879641001156113596416) (1518240824242590936203264) = true := by decide +kernel
theorem n83_s : checkSeamsFuel n83 (1515879641001156113596416) (1518240824242590936203264) (2838142256204656773431296) (2845225805928961241251840) = true := seamsFuel_splitY n84_s n85_s n83_st
theorem n83_a : AllLeaves (fun T => checkTileG R3K T = true) n83 := And.intro n84_a n85_a
theorem n83_z : AllLeaves (fun T => checkNZTile nz3 T = true) n83 := And.intro n84_z n85_z
theorem n86_s : checkSeamsFuel n86 (1518240824242590936203264) (1520602007484025758810112) (2838142256204656773431296) (2845225805928961241251840) = true := seamsFuel_leaf _ _ _ _ _
theorem n86_a : AllLeaves (fun T => checkTileG R3K T = true) n86 := K03T8261.Tcut1h01k26.S001.t17_ok
theorem n86_z : AllLeaves (fun T => checkNZTile nz3 T = true) n86 := K03T8261.Tcut1h01k26.S001.t17_nz
theorem n82_st : checkSeamStripXFuel (n83.rightEdge.length + n86.leftEdge.length + 1) n83.rightEdge n86.leftEdge (2838142256204656773431296) (2845225805928961241251840) = true := by decide +kernel
theorem n82_s : checkSeamsFuel n82 (1515879641001156113596416) (1520602007484025758810112) (2838142256204656773431296) (2845225805928961241251840) = true := seamsFuel_splitX n83_s n86_s n82_st
theorem n82_a : AllLeaves (fun T => checkTileG R3K T = true) n82 := And.intro n83_a n86_a
theorem n82_z : AllLeaves (fun T => checkNZTile nz3 T = true) n82 := And.intro n83_z n86_z
theorem n89_s : checkSeamsFuel n89 (1515879641001156113596416) (1518240824242590936203264) (2845225805928961241251840) (2848767580791113475162112) = true := seamsFuel_leaf _ _ _ _ _
theorem n89_a : AllLeaves (fun T => checkTileG R3K T = true) n89 := K03T8261.Tcut1h01k26.S001.t18_ok
theorem n89_z : AllLeaves (fun T => checkNZTile nz3 T = true) n89 := K03T8261.Tcut1h01k26.S001.t18_nz
theorem n90_s : checkSeamsFuel n90 (1515879641001156113596416) (1518240824242590936203264) (2848767580791113475162112) (2852309355653265709072384) = true := seamsFuel_leaf _ _ _ _ _
theorem n90_a : AllLeaves (fun T => checkTileG R3K T = true) n90 := K03T8261.Tcut1h01k26.S001.t19_ok
theorem n90_z : AllLeaves (fun T => checkNZTile nz3 T = true) n90 := K03T8261.Tcut1h01k26.S001.t19_nz
theorem n88_st : checkSeamStripYFuel (n89.topEdge.length + n90.botEdge.length + 1) n89.topEdge n90.botEdge (1515879641001156113596416) (1518240824242590936203264) = true := by decide +kernel
theorem n88_s : checkSeamsFuel n88 (1515879641001156113596416) (1518240824242590936203264) (2845225805928961241251840) (2852309355653265709072384) = true := seamsFuel_splitY n89_s n90_s n88_st
theorem n88_a : AllLeaves (fun T => checkTileG R3K T = true) n88 := And.intro n89_a n90_a
theorem n88_z : AllLeaves (fun T => checkNZTile nz3 T = true) n88 := And.intro n89_z n90_z
theorem n92_s : checkSeamsFuel n92 (1518240824242590936203264) (1520602007484025758810112) (2845225805928961241251840) (2848767580791113475162112) = true := seamsFuel_leaf _ _ _ _ _
theorem n92_a : AllLeaves (fun T => checkTileG R3K T = true) n92 := K03T8261.Tcut1h01k26.S001.t20_ok
theorem n92_z : AllLeaves (fun T => checkNZTile nz3 T = true) n92 := K03T8261.Tcut1h01k26.S001.t20_nz
theorem n93_s : checkSeamsFuel n93 (1518240824242590936203264) (1520602007484025758810112) (2848767580791113475162112) (2852309355653265709072384) = true := seamsFuel_leaf _ _ _ _ _
theorem n93_a : AllLeaves (fun T => checkTileG R3K T = true) n93 := K03T8261.Tcut1h01k26.S001.t21_ok
theorem n93_z : AllLeaves (fun T => checkNZTile nz3 T = true) n93 := K03T8261.Tcut1h01k26.S001.t21_nz
theorem n91_st : checkSeamStripYFuel (n92.topEdge.length + n93.botEdge.length + 1) n92.topEdge n93.botEdge (1518240824242590936203264) (1520602007484025758810112) = true := by decide +kernel
theorem n91_s : checkSeamsFuel n91 (1518240824242590936203264) (1520602007484025758810112) (2845225805928961241251840) (2852309355653265709072384) = true := seamsFuel_splitY n92_s n93_s n91_st
theorem n91_a : AllLeaves (fun T => checkTileG R3K T = true) n91 := And.intro n92_a n93_a
theorem n91_z : AllLeaves (fun T => checkNZTile nz3 T = true) n91 := And.intro n92_z n93_z
theorem n87_st : checkSeamStripXFuel (n88.rightEdge.length + n91.leftEdge.length + 1) n88.rightEdge n91.leftEdge (2845225805928961241251840) (2852309355653265709072384) = true := by decide +kernel
theorem n87_s : checkSeamsFuel n87 (1515879641001156113596416) (1520602007484025758810112) (2845225805928961241251840) (2852309355653265709072384) = true := seamsFuel_splitX n88_s n91_s n87_st
theorem n87_a : AllLeaves (fun T => checkTileG R3K T = true) n87 := And.intro n88_a n91_a
theorem n87_z : AllLeaves (fun T => checkNZTile nz3 T = true) n87 := And.intro n88_z n91_z
theorem n81_st : checkSeamStripYFuel (n82.topEdge.length + n87.botEdge.length + 1) n82.topEdge n87.botEdge (1515879641001156113596416) (1520602007484025758810112) = true := by decide +kernel
theorem n81_s : checkSeamsFuel n81 (1515879641001156113596416) (1520602007484025758810112) (2838142256204656773431296) (2852309355653265709072384) = true := seamsFuel_splitY n82_s n87_s n81_st
theorem n81_a : AllLeaves (fun T => checkTileG R3K T = true) n81 := And.intro n82_a n87_a
theorem n81_z : AllLeaves (fun T => checkNZTile nz3 T = true) n81 := And.intro n82_z n87_z
theorem n65_st : checkSeamStripXFuel (n66.rightEdge.length + n81.leftEdge.length + 1) n66.rightEdge n81.leftEdge (2838142256204656773431296) (2852309355653265709072384) = true := by decide +kernel
theorem n65_s : checkSeamsFuel n65 (1511157274518286468382720) (1520602007484025758810112) (2838142256204656773431296) (2852309355653265709072384) = true := seamsFuel_splitX n66_s n81_s n65_st
theorem n65_a : AllLeaves (fun T => checkTileG R3K T = true) n65 := And.intro n66_a n81_a
theorem n65_z : AllLeaves (fun T => checkNZTile nz3 T = true) n65 := And.intro n66_z n81_z
theorem n45_st : checkSeamStripYFuel (n46.topEdge.length + n65.botEdge.length + 1) n46.topEdge n65.botEdge (1511157274518286468382720) (1520602007484025758810112) = true := by decide +kernel
theorem n45_s : checkSeamsFuel n45 (1511157274518286468382720) (1520602007484025758810112) (2823975156756047837790208) (2852309355653265709072384) = true := seamsFuel_splitY n46_s n65_s n45_st
theorem n45_a : AllLeaves (fun T => checkTileG R3K T = true) n45 := And.intro n46_a n65_a
theorem n45_z : AllLeaves (fun T => checkNZTile nz3 T = true) n45 := And.intro n46_z n65_z
theorem n98_s : checkSeamsFuel n98 (1520602007484025758810112) (1522963190725460581416960) (2823975156756047837790208) (2831058706480352305610752) = true := seamsFuel_leaf _ _ _ _ _
theorem n98_a : AllLeaves (fun T => checkTileG R3K T = true) n98 := K03T8261.Tcut1h01k26.S001.t22_ok
theorem n98_z : AllLeaves (fun T => checkNZTile nz3 T = true) n98 := K03T8261.Tcut1h01k26.S001.t22_nz
theorem n99_s : checkSeamsFuel n99 (1522963190725460581416960) (1525324373966895404023808) (2823975156756047837790208) (2831058706480352305610752) = true := seamsFuel_leaf _ _ _ _ _
theorem n99_a : AllLeaves (fun T => checkTileG R3K T = true) n99 := K03T8261.Tcut1h01k26.S001.t23_ok
theorem n99_z : AllLeaves (fun T => checkNZTile nz3 T = true) n99 := K03T8261.Tcut1h01k26.S001.t23_nz
theorem n97_st : checkSeamStripXFuel (n98.rightEdge.length + n99.leftEdge.length + 1) n98.rightEdge n99.leftEdge (2823975156756047837790208) (2831058706480352305610752) = true := by decide +kernel
theorem n97_s : checkSeamsFuel n97 (1520602007484025758810112) (1525324373966895404023808) (2823975156756047837790208) (2831058706480352305610752) = true := seamsFuel_splitX n98_s n99_s n97_st
theorem n97_a : AllLeaves (fun T => checkTileG R3K T = true) n97 := And.intro n98_a n99_a
theorem n97_z : AllLeaves (fun T => checkNZTile nz3 T = true) n97 := And.intro n98_z n99_z
theorem n101_s : checkSeamsFuel n101 (1520602007484025758810112) (1522963190725460581416960) (2831058706480352305610752) (2838142256204656773431296) = true := seamsFuel_leaf _ _ _ _ _
theorem n101_a : AllLeaves (fun T => checkTileG R3K T = true) n101 := K03T8261.Tcut1h01k26.S002.t0_ok
theorem n101_z : AllLeaves (fun T => checkNZTile nz3 T = true) n101 := K03T8261.Tcut1h01k26.S002.t0_nz
theorem n102_s : checkSeamsFuel n102 (1522963190725460581416960) (1525324373966895404023808) (2831058706480352305610752) (2838142256204656773431296) = true := seamsFuel_leaf _ _ _ _ _
theorem n102_a : AllLeaves (fun T => checkTileG R3K T = true) n102 := K03T8261.Tcut1h01k26.S002.t1_ok
theorem n102_z : AllLeaves (fun T => checkNZTile nz3 T = true) n102 := K03T8261.Tcut1h01k26.S002.t1_nz
theorem n100_st : checkSeamStripXFuel (n101.rightEdge.length + n102.leftEdge.length + 1) n101.rightEdge n102.leftEdge (2831058706480352305610752) (2838142256204656773431296) = true := by decide +kernel
theorem n100_s : checkSeamsFuel n100 (1520602007484025758810112) (1525324373966895404023808) (2831058706480352305610752) (2838142256204656773431296) = true := seamsFuel_splitX n101_s n102_s n100_st
theorem n100_a : AllLeaves (fun T => checkTileG R3K T = true) n100 := And.intro n101_a n102_a
theorem n100_z : AllLeaves (fun T => checkNZTile nz3 T = true) n100 := And.intro n101_z n102_z
theorem n96_st : checkSeamStripYFuel (n97.topEdge.length + n100.botEdge.length + 1) n97.topEdge n100.botEdge (1520602007484025758810112) (1525324373966895404023808) = true := by decide +kernel
theorem n96_s : checkSeamsFuel n96 (1520602007484025758810112) (1525324373966895404023808) (2823975156756047837790208) (2838142256204656773431296) = true := seamsFuel_splitY n97_s n100_s n96_st
theorem n96_a : AllLeaves (fun T => checkTileG R3K T = true) n96 := And.intro n97_a n100_a
theorem n96_z : AllLeaves (fun T => checkNZTile nz3 T = true) n96 := And.intro n97_z n100_z
theorem n104_s : checkSeamsFuel n104 (1525324373966895404023808) (1530046740449765049237504) (2823975156756047837790208) (2831058706480352305610752) = true := seamsFuel_leaf _ _ _ _ _
theorem n104_a : AllLeaves (fun T => checkTileG R3K T = true) n104 := K03T8261.Tcut1h01k26.S002.t2_ok
theorem n104_z : AllLeaves (fun T => checkNZTile nz3 T = true) n104 := K03T8261.Tcut1h01k26.S002.t2_nz
theorem n106_s : checkSeamsFuel n106 (1525324373966895404023808) (1527685557208330226630656) (2831058706480352305610752) (2838142256204656773431296) = true := seamsFuel_leaf _ _ _ _ _
theorem n106_a : AllLeaves (fun T => checkTileG R3K T = true) n106 := K03T8261.Tcut1h01k26.S002.t3_ok
theorem n106_z : AllLeaves (fun T => checkNZTile nz3 T = true) n106 := K03T8261.Tcut1h01k26.S002.t3_nz
theorem n107_s : checkSeamsFuel n107 (1527685557208330226630656) (1530046740449765049237504) (2831058706480352305610752) (2838142256204656773431296) = true := seamsFuel_leaf _ _ _ _ _
theorem n107_a : AllLeaves (fun T => checkTileG R3K T = true) n107 := K03T8261.Tcut1h01k26.S002.t4_ok
theorem n107_z : AllLeaves (fun T => checkNZTile nz3 T = true) n107 := K03T8261.Tcut1h01k26.S002.t4_nz
theorem n105_st : checkSeamStripXFuel (n106.rightEdge.length + n107.leftEdge.length + 1) n106.rightEdge n107.leftEdge (2831058706480352305610752) (2838142256204656773431296) = true := by decide +kernel
theorem n105_s : checkSeamsFuel n105 (1525324373966895404023808) (1530046740449765049237504) (2831058706480352305610752) (2838142256204656773431296) = true := seamsFuel_splitX n106_s n107_s n105_st
theorem n105_a : AllLeaves (fun T => checkTileG R3K T = true) n105 := And.intro n106_a n107_a
theorem n105_z : AllLeaves (fun T => checkNZTile nz3 T = true) n105 := And.intro n106_z n107_z
theorem n103_st : checkSeamStripYFuel (n104.topEdge.length + n105.botEdge.length + 1) n104.topEdge n105.botEdge (1525324373966895404023808) (1530046740449765049237504) = true := by decide +kernel
theorem n103_s : checkSeamsFuel n103 (1525324373966895404023808) (1530046740449765049237504) (2823975156756047837790208) (2838142256204656773431296) = true := seamsFuel_splitY n104_s n105_s n103_st
theorem n103_a : AllLeaves (fun T => checkTileG R3K T = true) n103 := And.intro n104_a n105_a
theorem n103_z : AllLeaves (fun T => checkNZTile nz3 T = true) n103 := And.intro n104_z n105_z
theorem n95_st : checkSeamStripXFuel (n96.rightEdge.length + n103.leftEdge.length + 1) n96.rightEdge n103.leftEdge (2823975156756047837790208) (2838142256204656773431296) = true := by decide +kernel
theorem n95_s : checkSeamsFuel n95 (1520602007484025758810112) (1530046740449765049237504) (2823975156756047837790208) (2838142256204656773431296) = true := seamsFuel_splitX n96_s n103_s n95_st
theorem n95_a : AllLeaves (fun T => checkTileG R3K T = true) n95 := And.intro n96_a n103_a
theorem n95_z : AllLeaves (fun T => checkNZTile nz3 T = true) n95 := And.intro n96_z n103_z
theorem n111_s : checkSeamsFuel n111 (1520602007484025758810112) (1522963190725460581416960) (2838142256204656773431296) (2845225805928961241251840) = true := seamsFuel_leaf _ _ _ _ _
theorem n111_a : AllLeaves (fun T => checkTileG R3K T = true) n111 := K03T8261.Tcut1h01k26.S002.t5_ok
theorem n111_z : AllLeaves (fun T => checkNZTile nz3 T = true) n111 := K03T8261.Tcut1h01k26.S002.t5_nz
theorem n112_s : checkSeamsFuel n112 (1522963190725460581416960) (1525324373966895404023808) (2838142256204656773431296) (2845225805928961241251840) = true := seamsFuel_leaf _ _ _ _ _
theorem n112_a : AllLeaves (fun T => checkTileG R3K T = true) n112 := K03T8261.Tcut1h01k26.S002.t6_ok
theorem n112_z : AllLeaves (fun T => checkNZTile nz3 T = true) n112 := K03T8261.Tcut1h01k26.S002.t6_nz
theorem n110_st : checkSeamStripXFuel (n111.rightEdge.length + n112.leftEdge.length + 1) n111.rightEdge n112.leftEdge (2838142256204656773431296) (2845225805928961241251840) = true := by decide +kernel
theorem n110_s : checkSeamsFuel n110 (1520602007484025758810112) (1525324373966895404023808) (2838142256204656773431296) (2845225805928961241251840) = true := seamsFuel_splitX n111_s n112_s n110_st
theorem n110_a : AllLeaves (fun T => checkTileG R3K T = true) n110 := And.intro n111_a n112_a
theorem n110_z : AllLeaves (fun T => checkNZTile nz3 T = true) n110 := And.intro n111_z n112_z
theorem n115_s : checkSeamsFuel n115 (1520602007484025758810112) (1522963190725460581416960) (2845225805928961241251840) (2848767580791113475162112) = true := seamsFuel_leaf _ _ _ _ _
theorem n115_a : AllLeaves (fun T => checkTileG R3K T = true) n115 := K03T8261.Tcut1h01k26.S002.t7_ok
theorem n115_z : AllLeaves (fun T => checkNZTile nz3 T = true) n115 := K03T8261.Tcut1h01k26.S002.t7_nz
theorem n116_s : checkSeamsFuel n116 (1520602007484025758810112) (1522963190725460581416960) (2848767580791113475162112) (2852309355653265709072384) = true := seamsFuel_leaf _ _ _ _ _
theorem n116_a : AllLeaves (fun T => checkTileG R3K T = true) n116 := K03T8261.Tcut1h01k26.S002.t8_ok
theorem n116_z : AllLeaves (fun T => checkNZTile nz3 T = true) n116 := K03T8261.Tcut1h01k26.S002.t8_nz
theorem n114_st : checkSeamStripYFuel (n115.topEdge.length + n116.botEdge.length + 1) n115.topEdge n116.botEdge (1520602007484025758810112) (1522963190725460581416960) = true := by decide +kernel
theorem n114_s : checkSeamsFuel n114 (1520602007484025758810112) (1522963190725460581416960) (2845225805928961241251840) (2852309355653265709072384) = true := seamsFuel_splitY n115_s n116_s n114_st
theorem n114_a : AllLeaves (fun T => checkTileG R3K T = true) n114 := And.intro n115_a n116_a
theorem n114_z : AllLeaves (fun T => checkNZTile nz3 T = true) n114 := And.intro n115_z n116_z
theorem n117_s : checkSeamsFuel n117 (1522963190725460581416960) (1525324373966895404023808) (2845225805928961241251840) (2852309355653265709072384) = true := seamsFuel_leaf _ _ _ _ _
theorem n117_a : AllLeaves (fun T => checkTileG R3K T = true) n117 := K03T8261.Tcut1h01k26.S002.t9_ok
theorem n117_z : AllLeaves (fun T => checkNZTile nz3 T = true) n117 := K03T8261.Tcut1h01k26.S002.t9_nz
theorem n113_st : checkSeamStripXFuel (n114.rightEdge.length + n117.leftEdge.length + 1) n114.rightEdge n117.leftEdge (2845225805928961241251840) (2852309355653265709072384) = true := by decide +kernel
theorem n113_s : checkSeamsFuel n113 (1520602007484025758810112) (1525324373966895404023808) (2845225805928961241251840) (2852309355653265709072384) = true := seamsFuel_splitX n114_s n117_s n113_st
theorem n113_a : AllLeaves (fun T => checkTileG R3K T = true) n113 := And.intro n114_a n117_a
theorem n113_z : AllLeaves (fun T => checkNZTile nz3 T = true) n113 := And.intro n114_z n117_z
theorem n109_st : checkSeamStripYFuel (n110.topEdge.length + n113.botEdge.length + 1) n110.topEdge n113.botEdge (1520602007484025758810112) (1525324373966895404023808) = true := by decide +kernel
theorem n109_s : checkSeamsFuel n109 (1520602007484025758810112) (1525324373966895404023808) (2838142256204656773431296) (2852309355653265709072384) = true := seamsFuel_splitY n110_s n113_s n109_st
theorem n109_a : AllLeaves (fun T => checkTileG R3K T = true) n109 := And.intro n110_a n113_a
theorem n109_z : AllLeaves (fun T => checkNZTile nz3 T = true) n109 := And.intro n110_z n113_z
theorem n120_s : checkSeamsFuel n120 (1525324373966895404023808) (1527685557208330226630656) (2838142256204656773431296) (2845225805928961241251840) = true := seamsFuel_leaf _ _ _ _ _
theorem n120_a : AllLeaves (fun T => checkTileG R3K T = true) n120 := K03T8261.Tcut1h01k26.S002.t10_ok
theorem n120_z : AllLeaves (fun T => checkNZTile nz3 T = true) n120 := K03T8261.Tcut1h01k26.S002.t10_nz
theorem n121_s : checkSeamsFuel n121 (1527685557208330226630656) (1530046740449765049237504) (2838142256204656773431296) (2845225805928961241251840) = true := seamsFuel_leaf _ _ _ _ _
theorem n121_a : AllLeaves (fun T => checkTileG R3K T = true) n121 := K03T8261.Tcut1h01k26.S002.t11_ok
theorem n121_z : AllLeaves (fun T => checkNZTile nz3 T = true) n121 := K03T8261.Tcut1h01k26.S002.t11_nz
theorem n119_st : checkSeamStripXFuel (n120.rightEdge.length + n121.leftEdge.length + 1) n120.rightEdge n121.leftEdge (2838142256204656773431296) (2845225805928961241251840) = true := by decide +kernel
theorem n119_s : checkSeamsFuel n119 (1525324373966895404023808) (1530046740449765049237504) (2838142256204656773431296) (2845225805928961241251840) = true := seamsFuel_splitX n120_s n121_s n119_st
theorem n119_a : AllLeaves (fun T => checkTileG R3K T = true) n119 := And.intro n120_a n121_a
theorem n119_z : AllLeaves (fun T => checkNZTile nz3 T = true) n119 := And.intro n120_z n121_z
theorem n123_s : checkSeamsFuel n123 (1525324373966895404023808) (1527685557208330226630656) (2845225805928961241251840) (2852309355653265709072384) = true := seamsFuel_leaf _ _ _ _ _
theorem n123_a : AllLeaves (fun T => checkTileG R3K T = true) n123 := K03T8261.Tcut1h01k26.S002.t12_ok
theorem n123_z : AllLeaves (fun T => checkNZTile nz3 T = true) n123 := K03T8261.Tcut1h01k26.S002.t12_nz
theorem n124_s : checkSeamsFuel n124 (1527685557208330226630656) (1530046740449765049237504) (2845225805928961241251840) (2852309355653265709072384) = true := seamsFuel_leaf _ _ _ _ _
theorem n124_a : AllLeaves (fun T => checkTileG R3K T = true) n124 := K03T8261.Tcut1h01k26.S002.t13_ok
theorem n124_z : AllLeaves (fun T => checkNZTile nz3 T = true) n124 := K03T8261.Tcut1h01k26.S002.t13_nz
theorem n122_st : checkSeamStripXFuel (n123.rightEdge.length + n124.leftEdge.length + 1) n123.rightEdge n124.leftEdge (2845225805928961241251840) (2852309355653265709072384) = true := by decide +kernel
theorem n122_s : checkSeamsFuel n122 (1525324373966895404023808) (1530046740449765049237504) (2845225805928961241251840) (2852309355653265709072384) = true := seamsFuel_splitX n123_s n124_s n122_st
theorem n122_a : AllLeaves (fun T => checkTileG R3K T = true) n122 := And.intro n123_a n124_a
theorem n122_z : AllLeaves (fun T => checkNZTile nz3 T = true) n122 := And.intro n123_z n124_z
theorem n118_st : checkSeamStripYFuel (n119.topEdge.length + n122.botEdge.length + 1) n119.topEdge n122.botEdge (1525324373966895404023808) (1530046740449765049237504) = true := by decide +kernel
theorem n118_s : checkSeamsFuel n118 (1525324373966895404023808) (1530046740449765049237504) (2838142256204656773431296) (2852309355653265709072384) = true := seamsFuel_splitY n119_s n122_s n118_st
theorem n118_a : AllLeaves (fun T => checkTileG R3K T = true) n118 := And.intro n119_a n122_a
theorem n118_z : AllLeaves (fun T => checkNZTile nz3 T = true) n118 := And.intro n119_z n122_z
theorem n108_st : checkSeamStripXFuel (n109.rightEdge.length + n118.leftEdge.length + 1) n109.rightEdge n118.leftEdge (2838142256204656773431296) (2852309355653265709072384) = true := by decide +kernel
theorem n108_s : checkSeamsFuel n108 (1520602007484025758810112) (1530046740449765049237504) (2838142256204656773431296) (2852309355653265709072384) = true := seamsFuel_splitX n109_s n118_s n108_st
theorem n108_a : AllLeaves (fun T => checkTileG R3K T = true) n108 := And.intro n109_a n118_a
theorem n108_z : AllLeaves (fun T => checkNZTile nz3 T = true) n108 := And.intro n109_z n118_z
theorem n94_st : checkSeamStripYFuel (n95.topEdge.length + n108.botEdge.length + 1) n95.topEdge n108.botEdge (1520602007484025758810112) (1530046740449765049237504) = true := by decide +kernel
theorem n94_s : checkSeamsFuel n94 (1520602007484025758810112) (1530046740449765049237504) (2823975156756047837790208) (2852309355653265709072384) = true := seamsFuel_splitY n95_s n108_s n94_st
theorem n94_a : AllLeaves (fun T => checkTileG R3K T = true) n94 := And.intro n95_a n108_a
theorem n94_z : AllLeaves (fun T => checkNZTile nz3 T = true) n94 := And.intro n95_z n108_z
theorem n44_st : checkSeamStripXFuel (n45.rightEdge.length + n94.leftEdge.length + 1) n45.rightEdge n94.leftEdge (2823975156756047837790208) (2852309355653265709072384) = true := by decide +kernel
theorem n44_s : checkSeamsFuel n44 (1511157274518286468382720) (1530046740449765049237504) (2823975156756047837790208) (2852309355653265709072384) = true := seamsFuel_splitX n45_s n94_s n44_st
theorem n44_a : AllLeaves (fun T => checkTileG R3K T = true) n44 := And.intro n45_a n94_a
theorem n44_z : AllLeaves (fun T => checkNZTile nz3 T = true) n44 := And.intro n45_z n94_z
theorem n2_st : checkSeamStripYFuel (n3.topEdge.length + n44.botEdge.length + 1) n3.topEdge n44.botEdge (1511157274518286468382720) (1530046740449765049237504) = true := by decide +kernel
theorem n2_s : checkSeamsFuel n2 (1511157274518286468382720) (1530046740449765049237504) (2795640957858829966508032) (2852309355653265709072384) = true := seamsFuel_splitY n3_s n44_s n2_st
theorem n2_a : AllLeaves (fun T => checkTileG R3K T = true) n2 := And.intro n3_a n44_a
theorem n2_z : AllLeaves (fun T => checkNZTile nz3 T = true) n2 := And.intro n3_z n44_z
theorem n130_s : checkSeamsFuel n130 (1530046740449765049237504) (1534769106932634694451200) (2795640957858829966508032) (2802724507583134434328576) = true := seamsFuel_leaf _ _ _ _ _
theorem n130_a : AllLeaves (fun T => checkTileG R3K T = true) n130 := K03T8261.Tcut1h01k26.S002.t14_ok
theorem n130_z : AllLeaves (fun T => checkNZTile nz3 T = true) n130 := K03T8261.Tcut1h01k26.S002.t14_nz
theorem n131_s : checkSeamsFuel n131 (1530046740449765049237504) (1534769106932634694451200) (2802724507583134434328576) (2809808057307438902149120) = true := seamsFuel_leaf _ _ _ _ _
theorem n131_a : AllLeaves (fun T => checkTileG R3K T = true) n131 := K03T8261.Tcut1h01k26.S002.t15_ok
theorem n131_z : AllLeaves (fun T => checkNZTile nz3 T = true) n131 := K03T8261.Tcut1h01k26.S002.t15_nz
theorem n129_st : checkSeamStripYFuel (n130.topEdge.length + n131.botEdge.length + 1) n130.topEdge n131.botEdge (1530046740449765049237504) (1534769106932634694451200) = true := by decide +kernel
theorem n129_s : checkSeamsFuel n129 (1530046740449765049237504) (1534769106932634694451200) (2795640957858829966508032) (2809808057307438902149120) = true := seamsFuel_splitY n130_s n131_s n129_st
theorem n129_a : AllLeaves (fun T => checkTileG R3K T = true) n129 := And.intro n130_a n131_a
theorem n129_z : AllLeaves (fun T => checkNZTile nz3 T = true) n129 := And.intro n130_z n131_z
theorem n132_s : checkSeamsFuel n132 (1534769106932634694451200) (1539491473415504339664896) (2795640957858829966508032) (2809808057307438902149120) = true := seamsFuel_leaf _ _ _ _ _
theorem n132_a : AllLeaves (fun T => checkTileG R3K T = true) n132 := K03T8261.Tcut1h01k26.S002.t16_ok
theorem n132_z : AllLeaves (fun T => checkNZTile nz3 T = true) n132 := K03T8261.Tcut1h01k26.S002.t16_nz
theorem n128_st : checkSeamStripXFuel (n129.rightEdge.length + n132.leftEdge.length + 1) n129.rightEdge n132.leftEdge (2795640957858829966508032) (2809808057307438902149120) = true := by decide +kernel
theorem n128_s : checkSeamsFuel n128 (1530046740449765049237504) (1539491473415504339664896) (2795640957858829966508032) (2809808057307438902149120) = true := seamsFuel_splitX n129_s n132_s n128_st
theorem n128_a : AllLeaves (fun T => checkTileG R3K T = true) n128 := And.intro n129_a n132_a
theorem n128_z : AllLeaves (fun T => checkNZTile nz3 T = true) n128 := And.intro n129_z n132_z
theorem n135_s : checkSeamsFuel n135 (1530046740449765049237504) (1534769106932634694451200) (2809808057307438902149120) (2816891607031743369969664) = true := seamsFuel_leaf _ _ _ _ _
theorem n135_a : AllLeaves (fun T => checkTileG R3K T = true) n135 := K03T8261.Tcut1h01k26.S002.t17_ok
theorem n135_z : AllLeaves (fun T => checkNZTile nz3 T = true) n135 := K03T8261.Tcut1h01k26.S002.t17_nz
theorem n136_s : checkSeamsFuel n136 (1530046740449765049237504) (1534769106932634694451200) (2816891607031743369969664) (2823975156756047837790208) = true := seamsFuel_leaf _ _ _ _ _
theorem n136_a : AllLeaves (fun T => checkTileG R3K T = true) n136 := K03T8261.Tcut1h01k26.S002.t18_ok
theorem n136_z : AllLeaves (fun T => checkNZTile nz3 T = true) n136 := K03T8261.Tcut1h01k26.S002.t18_nz
theorem n134_st : checkSeamStripYFuel (n135.topEdge.length + n136.botEdge.length + 1) n135.topEdge n136.botEdge (1530046740449765049237504) (1534769106932634694451200) = true := by decide +kernel
theorem n134_s : checkSeamsFuel n134 (1530046740449765049237504) (1534769106932634694451200) (2809808057307438902149120) (2823975156756047837790208) = true := seamsFuel_splitY n135_s n136_s n134_st
theorem n134_a : AllLeaves (fun T => checkTileG R3K T = true) n134 := And.intro n135_a n136_a
theorem n134_z : AllLeaves (fun T => checkNZTile nz3 T = true) n134 := And.intro n135_z n136_z
theorem n138_s : checkSeamsFuel n138 (1534769106932634694451200) (1539491473415504339664896) (2809808057307438902149120) (2816891607031743369969664) = true := seamsFuel_leaf _ _ _ _ _
theorem n138_a : AllLeaves (fun T => checkTileG R3K T = true) n138 := K03T8261.Tcut1h01k26.S002.t19_ok
theorem n138_z : AllLeaves (fun T => checkNZTile nz3 T = true) n138 := K03T8261.Tcut1h01k26.S002.t19_nz
theorem n139_s : checkSeamsFuel n139 (1534769106932634694451200) (1539491473415504339664896) (2816891607031743369969664) (2823975156756047837790208) = true := seamsFuel_leaf _ _ _ _ _
theorem n139_a : AllLeaves (fun T => checkTileG R3K T = true) n139 := K03T8261.Tcut1h01k26.S002.t20_ok
theorem n139_z : AllLeaves (fun T => checkNZTile nz3 T = true) n139 := K03T8261.Tcut1h01k26.S002.t20_nz
theorem n137_st : checkSeamStripYFuel (n138.topEdge.length + n139.botEdge.length + 1) n138.topEdge n139.botEdge (1534769106932634694451200) (1539491473415504339664896) = true := by decide +kernel
theorem n137_s : checkSeamsFuel n137 (1534769106932634694451200) (1539491473415504339664896) (2809808057307438902149120) (2823975156756047837790208) = true := seamsFuel_splitY n138_s n139_s n137_st
theorem n137_a : AllLeaves (fun T => checkTileG R3K T = true) n137 := And.intro n138_a n139_a
theorem n137_z : AllLeaves (fun T => checkNZTile nz3 T = true) n137 := And.intro n138_z n139_z
theorem n133_st : checkSeamStripXFuel (n134.rightEdge.length + n137.leftEdge.length + 1) n134.rightEdge n137.leftEdge (2809808057307438902149120) (2823975156756047837790208) = true := by decide +kernel
theorem n133_s : checkSeamsFuel n133 (1530046740449765049237504) (1539491473415504339664896) (2809808057307438902149120) (2823975156756047837790208) = true := seamsFuel_splitX n134_s n137_s n133_st
theorem n133_a : AllLeaves (fun T => checkTileG R3K T = true) n133 := And.intro n134_a n137_a
theorem n133_z : AllLeaves (fun T => checkNZTile nz3 T = true) n133 := And.intro n134_z n137_z
theorem n127_st : checkSeamStripYFuel (n128.topEdge.length + n133.botEdge.length + 1) n128.topEdge n133.botEdge (1530046740449765049237504) (1539491473415504339664896) = true := by decide +kernel
theorem n127_s : checkSeamsFuel n127 (1530046740449765049237504) (1539491473415504339664896) (2795640957858829966508032) (2823975156756047837790208) = true := seamsFuel_splitY n128_s n133_s n127_st
theorem n127_a : AllLeaves (fun T => checkTileG R3K T = true) n127 := And.intro n128_a n133_a
theorem n127_z : AllLeaves (fun T => checkNZTile nz3 T = true) n127 := And.intro n128_z n133_z
theorem n142_s : checkSeamsFuel n142 (1539491473415504339664896) (1544213839898373984878592) (2795640957858829966508032) (2809808057307438902149120) = true := seamsFuel_leaf _ _ _ _ _
theorem n142_a : AllLeaves (fun T => checkTileG R3K T = true) n142 := K03T8261.Tcut1h01k26.S002.t21_ok
theorem n142_z : AllLeaves (fun T => checkNZTile nz3 T = true) n142 := K03T8261.Tcut1h01k26.S002.t21_nz
theorem n143_s : checkSeamsFuel n143 (1544213839898373984878592) (1548936206381243630092288) (2795640957858829966508032) (2809808057307438902149120) = true := seamsFuel_leaf _ _ _ _ _
theorem n143_a : AllLeaves (fun T => checkTileG R3K T = true) n143 := K03T8261.Tcut1h01k26.S002.t22_ok
theorem n143_z : AllLeaves (fun T => checkNZTile nz3 T = true) n143 := K03T8261.Tcut1h01k26.S002.t22_nz
theorem n141_st : checkSeamStripXFuel (n142.rightEdge.length + n143.leftEdge.length + 1) n142.rightEdge n143.leftEdge (2795640957858829966508032) (2809808057307438902149120) = true := by decide +kernel
theorem n141_s : checkSeamsFuel n141 (1539491473415504339664896) (1548936206381243630092288) (2795640957858829966508032) (2809808057307438902149120) = true := seamsFuel_splitX n142_s n143_s n141_st
theorem n141_a : AllLeaves (fun T => checkTileG R3K T = true) n141 := And.intro n142_a n143_a
theorem n141_z : AllLeaves (fun T => checkNZTile nz3 T = true) n141 := And.intro n142_z n143_z
theorem n145_s : checkSeamsFuel n145 (1539491473415504339664896) (1544213839898373984878592) (2809808057307438902149120) (2823975156756047837790208) = true := seamsFuel_leaf _ _ _ _ _
theorem n145_a : AllLeaves (fun T => checkTileG R3K T = true) n145 := K03T8261.Tcut1h01k26.S002.t23_ok
theorem n145_z : AllLeaves (fun T => checkNZTile nz3 T = true) n145 := K03T8261.Tcut1h01k26.S002.t23_nz
theorem n146_s : checkSeamsFuel n146 (1544213839898373984878592) (1548936206381243630092288) (2809808057307438902149120) (2823975156756047837790208) = true := seamsFuel_leaf _ _ _ _ _
theorem n146_a : AllLeaves (fun T => checkTileG R3K T = true) n146 := K03T8261.Tcut1h01k26.S003.t0_ok
theorem n146_z : AllLeaves (fun T => checkNZTile nz3 T = true) n146 := K03T8261.Tcut1h01k26.S003.t0_nz
theorem n144_st : checkSeamStripXFuel (n145.rightEdge.length + n146.leftEdge.length + 1) n145.rightEdge n146.leftEdge (2809808057307438902149120) (2823975156756047837790208) = true := by decide +kernel
theorem n144_s : checkSeamsFuel n144 (1539491473415504339664896) (1548936206381243630092288) (2809808057307438902149120) (2823975156756047837790208) = true := seamsFuel_splitX n145_s n146_s n144_st
theorem n144_a : AllLeaves (fun T => checkTileG R3K T = true) n144 := And.intro n145_a n146_a
theorem n144_z : AllLeaves (fun T => checkNZTile nz3 T = true) n144 := And.intro n145_z n146_z
theorem n140_st : checkSeamStripYFuel (n141.topEdge.length + n144.botEdge.length + 1) n141.topEdge n144.botEdge (1539491473415504339664896) (1548936206381243630092288) = true := by decide +kernel
theorem n140_s : checkSeamsFuel n140 (1539491473415504339664896) (1548936206381243630092288) (2795640957858829966508032) (2823975156756047837790208) = true := seamsFuel_splitY n141_s n144_s n140_st
theorem n140_a : AllLeaves (fun T => checkTileG R3K T = true) n140 := And.intro n141_a n144_a
theorem n140_z : AllLeaves (fun T => checkNZTile nz3 T = true) n140 := And.intro n141_z n144_z
theorem n126_st : checkSeamStripXFuel (n127.rightEdge.length + n140.leftEdge.length + 1) n127.rightEdge n140.leftEdge (2795640957858829966508032) (2823975156756047837790208) = true := by decide +kernel
theorem n126_s : checkSeamsFuel n126 (1530046740449765049237504) (1548936206381243630092288) (2795640957858829966508032) (2823975156756047837790208) = true := seamsFuel_splitX n127_s n140_s n126_st
theorem n126_a : AllLeaves (fun T => checkTileG R3K T = true) n126 := And.intro n127_a n140_a
theorem n126_z : AllLeaves (fun T => checkNZTile nz3 T = true) n126 := And.intro n127_z n140_z
theorem n151_s : checkSeamsFuel n151 (1530046740449765049237504) (1534769106932634694451200) (2823975156756047837790208) (2831058706480352305610752) = true := seamsFuel_leaf _ _ _ _ _
theorem n151_a : AllLeaves (fun T => checkTileG R3K T = true) n151 := K03T8261.Tcut1h01k26.S003.t1_ok
theorem n151_z : AllLeaves (fun T => checkNZTile nz3 T = true) n151 := K03T8261.Tcut1h01k26.S003.t1_nz
theorem n152_s : checkSeamsFuel n152 (1530046740449765049237504) (1534769106932634694451200) (2831058706480352305610752) (2838142256204656773431296) = true := seamsFuel_leaf _ _ _ _ _
theorem n152_a : AllLeaves (fun T => checkTileG R3K T = true) n152 := K03T8261.Tcut1h01k26.S003.t2_ok
theorem n152_z : AllLeaves (fun T => checkNZTile nz3 T = true) n152 := K03T8261.Tcut1h01k26.S003.t2_nz
theorem n150_st : checkSeamStripYFuel (n151.topEdge.length + n152.botEdge.length + 1) n151.topEdge n152.botEdge (1530046740449765049237504) (1534769106932634694451200) = true := by decide +kernel
theorem n150_s : checkSeamsFuel n150 (1530046740449765049237504) (1534769106932634694451200) (2823975156756047837790208) (2838142256204656773431296) = true := seamsFuel_splitY n151_s n152_s n150_st
theorem n150_a : AllLeaves (fun T => checkTileG R3K T = true) n150 := And.intro n151_a n152_a
theorem n150_z : AllLeaves (fun T => checkNZTile nz3 T = true) n150 := And.intro n151_z n152_z
theorem n154_s : checkSeamsFuel n154 (1534769106932634694451200) (1539491473415504339664896) (2823975156756047837790208) (2831058706480352305610752) = true := seamsFuel_leaf _ _ _ _ _
theorem n154_a : AllLeaves (fun T => checkTileG R3K T = true) n154 := K03T8261.Tcut1h01k26.S003.t3_ok
theorem n154_z : AllLeaves (fun T => checkNZTile nz3 T = true) n154 := K03T8261.Tcut1h01k26.S003.t3_nz
theorem n155_s : checkSeamsFuel n155 (1534769106932634694451200) (1539491473415504339664896) (2831058706480352305610752) (2838142256204656773431296) = true := seamsFuel_leaf _ _ _ _ _
theorem n155_a : AllLeaves (fun T => checkTileG R3K T = true) n155 := K03T8261.Tcut1h01k26.S003.t4_ok
theorem n155_z : AllLeaves (fun T => checkNZTile nz3 T = true) n155 := K03T8261.Tcut1h01k26.S003.t4_nz
theorem n153_st : checkSeamStripYFuel (n154.topEdge.length + n155.botEdge.length + 1) n154.topEdge n155.botEdge (1534769106932634694451200) (1539491473415504339664896) = true := by decide +kernel
theorem n153_s : checkSeamsFuel n153 (1534769106932634694451200) (1539491473415504339664896) (2823975156756047837790208) (2838142256204656773431296) = true := seamsFuel_splitY n154_s n155_s n153_st
theorem n153_a : AllLeaves (fun T => checkTileG R3K T = true) n153 := And.intro n154_a n155_a
theorem n153_z : AllLeaves (fun T => checkNZTile nz3 T = true) n153 := And.intro n154_z n155_z
theorem n149_st : checkSeamStripXFuel (n150.rightEdge.length + n153.leftEdge.length + 1) n150.rightEdge n153.leftEdge (2823975156756047837790208) (2838142256204656773431296) = true := by decide +kernel
theorem n149_s : checkSeamsFuel n149 (1530046740449765049237504) (1539491473415504339664896) (2823975156756047837790208) (2838142256204656773431296) = true := seamsFuel_splitX n150_s n153_s n149_st
theorem n149_a : AllLeaves (fun T => checkTileG R3K T = true) n149 := And.intro n150_a n153_a
theorem n149_z : AllLeaves (fun T => checkNZTile nz3 T = true) n149 := And.intro n150_z n153_z
theorem n159_s : checkSeamsFuel n159 (1530046740449765049237504) (1532407923691199871844352) (2838142256204656773431296) (2845225805928961241251840) = true := seamsFuel_leaf _ _ _ _ _
theorem n159_a : AllLeaves (fun T => checkTileG R3K T = true) n159 := K03T8261.Tcut1h01k26.S003.t5_ok
theorem n159_z : AllLeaves (fun T => checkNZTile nz3 T = true) n159 := K03T8261.Tcut1h01k26.S003.t5_nz
theorem n160_s : checkSeamsFuel n160 (1532407923691199871844352) (1534769106932634694451200) (2838142256204656773431296) (2845225805928961241251840) = true := seamsFuel_leaf _ _ _ _ _
theorem n160_a : AllLeaves (fun T => checkTileG R3K T = true) n160 := K03T8261.Tcut1h01k26.S003.t6_ok
theorem n160_z : AllLeaves (fun T => checkNZTile nz3 T = true) n160 := K03T8261.Tcut1h01k26.S003.t6_nz
theorem n158_st : checkSeamStripXFuel (n159.rightEdge.length + n160.leftEdge.length + 1) n159.rightEdge n160.leftEdge (2838142256204656773431296) (2845225805928961241251840) = true := by decide +kernel
theorem n158_s : checkSeamsFuel n158 (1530046740449765049237504) (1534769106932634694451200) (2838142256204656773431296) (2845225805928961241251840) = true := seamsFuel_splitX n159_s n160_s n158_st
theorem n158_a : AllLeaves (fun T => checkTileG R3K T = true) n158 := And.intro n159_a n160_a
theorem n158_z : AllLeaves (fun T => checkNZTile nz3 T = true) n158 := And.intro n159_z n160_z
theorem n162_s : checkSeamsFuel n162 (1530046740449765049237504) (1532407923691199871844352) (2845225805928961241251840) (2852309355653265709072384) = true := seamsFuel_leaf _ _ _ _ _
theorem n162_a : AllLeaves (fun T => checkTileG R3K T = true) n162 := K03T8261.Tcut1h01k26.S003.t7_ok
theorem n162_z : AllLeaves (fun T => checkNZTile nz3 T = true) n162 := K03T8261.Tcut1h01k26.S003.t7_nz
theorem n163_s : checkSeamsFuel n163 (1532407923691199871844352) (1534769106932634694451200) (2845225805928961241251840) (2852309355653265709072384) = true := seamsFuel_leaf _ _ _ _ _
theorem n163_a : AllLeaves (fun T => checkTileG R3K T = true) n163 := K03T8261.Tcut1h01k26.S003.t8_ok
theorem n163_z : AllLeaves (fun T => checkNZTile nz3 T = true) n163 := K03T8261.Tcut1h01k26.S003.t8_nz
theorem n161_st : checkSeamStripXFuel (n162.rightEdge.length + n163.leftEdge.length + 1) n162.rightEdge n163.leftEdge (2845225805928961241251840) (2852309355653265709072384) = true := by decide +kernel
theorem n161_s : checkSeamsFuel n161 (1530046740449765049237504) (1534769106932634694451200) (2845225805928961241251840) (2852309355653265709072384) = true := seamsFuel_splitX n162_s n163_s n161_st
theorem n161_a : AllLeaves (fun T => checkTileG R3K T = true) n161 := And.intro n162_a n163_a
theorem n161_z : AllLeaves (fun T => checkNZTile nz3 T = true) n161 := And.intro n162_z n163_z
theorem n157_st : checkSeamStripYFuel (n158.topEdge.length + n161.botEdge.length + 1) n158.topEdge n161.botEdge (1530046740449765049237504) (1534769106932634694451200) = true := by decide +kernel
theorem n157_s : checkSeamsFuel n157 (1530046740449765049237504) (1534769106932634694451200) (2838142256204656773431296) (2852309355653265709072384) = true := seamsFuel_splitY n158_s n161_s n157_st
theorem n157_a : AllLeaves (fun T => checkTileG R3K T = true) n157 := And.intro n158_a n161_a
theorem n157_z : AllLeaves (fun T => checkNZTile nz3 T = true) n157 := And.intro n158_z n161_z
theorem n165_s : checkSeamsFuel n165 (1534769106932634694451200) (1539491473415504339664896) (2838142256204656773431296) (2845225805928961241251840) = true := seamsFuel_leaf _ _ _ _ _
theorem n165_a : AllLeaves (fun T => checkTileG R3K T = true) n165 := K03T8261.Tcut1h01k26.S003.t9_ok
theorem n165_z : AllLeaves (fun T => checkNZTile nz3 T = true) n165 := K03T8261.Tcut1h01k26.S003.t9_nz
theorem n167_s : checkSeamsFuel n167 (1534769106932634694451200) (1537130290174069517058048) (2845225805928961241251840) (2852309355653265709072384) = true := seamsFuel_leaf _ _ _ _ _
theorem n167_a : AllLeaves (fun T => checkTileG R3K T = true) n167 := K03T8261.Tcut1h01k26.S003.t10_ok
theorem n167_z : AllLeaves (fun T => checkNZTile nz3 T = true) n167 := K03T8261.Tcut1h01k26.S003.t10_nz
theorem n168_s : checkSeamsFuel n168 (1537130290174069517058048) (1539491473415504339664896) (2845225805928961241251840) (2852309355653265709072384) = true := seamsFuel_leaf _ _ _ _ _
theorem n168_a : AllLeaves (fun T => checkTileG R3K T = true) n168 := K03T8261.Tcut1h01k26.S003.t11_ok
theorem n168_z : AllLeaves (fun T => checkNZTile nz3 T = true) n168 := K03T8261.Tcut1h01k26.S003.t11_nz
theorem n166_st : checkSeamStripXFuel (n167.rightEdge.length + n168.leftEdge.length + 1) n167.rightEdge n168.leftEdge (2845225805928961241251840) (2852309355653265709072384) = true := by decide +kernel
theorem n166_s : checkSeamsFuel n166 (1534769106932634694451200) (1539491473415504339664896) (2845225805928961241251840) (2852309355653265709072384) = true := seamsFuel_splitX n167_s n168_s n166_st
theorem n166_a : AllLeaves (fun T => checkTileG R3K T = true) n166 := And.intro n167_a n168_a
theorem n166_z : AllLeaves (fun T => checkNZTile nz3 T = true) n166 := And.intro n167_z n168_z
theorem n164_st : checkSeamStripYFuel (n165.topEdge.length + n166.botEdge.length + 1) n165.topEdge n166.botEdge (1534769106932634694451200) (1539491473415504339664896) = true := by decide +kernel
theorem n164_s : checkSeamsFuel n164 (1534769106932634694451200) (1539491473415504339664896) (2838142256204656773431296) (2852309355653265709072384) = true := seamsFuel_splitY n165_s n166_s n164_st
theorem n164_a : AllLeaves (fun T => checkTileG R3K T = true) n164 := And.intro n165_a n166_a
theorem n164_z : AllLeaves (fun T => checkNZTile nz3 T = true) n164 := And.intro n165_z n166_z
theorem n156_st : checkSeamStripXFuel (n157.rightEdge.length + n164.leftEdge.length + 1) n157.rightEdge n164.leftEdge (2838142256204656773431296) (2852309355653265709072384) = true := by decide +kernel
theorem n156_s : checkSeamsFuel n156 (1530046740449765049237504) (1539491473415504339664896) (2838142256204656773431296) (2852309355653265709072384) = true := seamsFuel_splitX n157_s n164_s n156_st
theorem n156_a : AllLeaves (fun T => checkTileG R3K T = true) n156 := And.intro n157_a n164_a
theorem n156_z : AllLeaves (fun T => checkNZTile nz3 T = true) n156 := And.intro n157_z n164_z
theorem n148_st : checkSeamStripYFuel (n149.topEdge.length + n156.botEdge.length + 1) n149.topEdge n156.botEdge (1530046740449765049237504) (1539491473415504339664896) = true := by decide +kernel
theorem n148_s : checkSeamsFuel n148 (1530046740449765049237504) (1539491473415504339664896) (2823975156756047837790208) (2852309355653265709072384) = true := seamsFuel_splitY n149_s n156_s n148_st
theorem n148_a : AllLeaves (fun T => checkTileG R3K T = true) n148 := And.intro n149_a n156_a
theorem n148_z : AllLeaves (fun T => checkNZTile nz3 T = true) n148 := And.intro n149_z n156_z
theorem n172_s : checkSeamsFuel n172 (1539491473415504339664896) (1544213839898373984878592) (2823975156756047837790208) (2831058706480352305610752) = true := seamsFuel_leaf _ _ _ _ _
theorem n172_a : AllLeaves (fun T => checkTileG R3K T = true) n172 := K03T8261.Tcut1h01k26.S003.t12_ok
theorem n172_z : AllLeaves (fun T => checkNZTile nz3 T = true) n172 := K03T8261.Tcut1h01k26.S003.t12_nz
theorem n173_s : checkSeamsFuel n173 (1539491473415504339664896) (1544213839898373984878592) (2831058706480352305610752) (2838142256204656773431296) = true := seamsFuel_leaf _ _ _ _ _
theorem n173_a : AllLeaves (fun T => checkTileG R3K T = true) n173 := K03T8261.Tcut1h01k26.S003.t13_ok
theorem n173_z : AllLeaves (fun T => checkNZTile nz3 T = true) n173 := K03T8261.Tcut1h01k26.S003.t13_nz
theorem n171_st : checkSeamStripYFuel (n172.topEdge.length + n173.botEdge.length + 1) n172.topEdge n173.botEdge (1539491473415504339664896) (1544213839898373984878592) = true := by decide +kernel
theorem n171_s : checkSeamsFuel n171 (1539491473415504339664896) (1544213839898373984878592) (2823975156756047837790208) (2838142256204656773431296) = true := seamsFuel_splitY n172_s n173_s n171_st
theorem n171_a : AllLeaves (fun T => checkTileG R3K T = true) n171 := And.intro n172_a n173_a
theorem n171_z : AllLeaves (fun T => checkNZTile nz3 T = true) n171 := And.intro n172_z n173_z
theorem n175_s : checkSeamsFuel n175 (1544213839898373984878592) (1548936206381243630092288) (2823975156756047837790208) (2831058706480352305610752) = true := seamsFuel_leaf _ _ _ _ _
theorem n175_a : AllLeaves (fun T => checkTileG R3K T = true) n175 := K03T8261.Tcut1h01k26.S003.t14_ok
theorem n175_z : AllLeaves (fun T => checkNZTile nz3 T = true) n175 := K03T8261.Tcut1h01k26.S003.t14_nz
theorem n176_s : checkSeamsFuel n176 (1544213839898373984878592) (1548936206381243630092288) (2831058706480352305610752) (2838142256204656773431296) = true := seamsFuel_leaf _ _ _ _ _
theorem n176_a : AllLeaves (fun T => checkTileG R3K T = true) n176 := K03T8261.Tcut1h01k26.S003.t15_ok
theorem n176_z : AllLeaves (fun T => checkNZTile nz3 T = true) n176 := K03T8261.Tcut1h01k26.S003.t15_nz
theorem n174_st : checkSeamStripYFuel (n175.topEdge.length + n176.botEdge.length + 1) n175.topEdge n176.botEdge (1544213839898373984878592) (1548936206381243630092288) = true := by decide +kernel
theorem n174_s : checkSeamsFuel n174 (1544213839898373984878592) (1548936206381243630092288) (2823975156756047837790208) (2838142256204656773431296) = true := seamsFuel_splitY n175_s n176_s n174_st
theorem n174_a : AllLeaves (fun T => checkTileG R3K T = true) n174 := And.intro n175_a n176_a
theorem n174_z : AllLeaves (fun T => checkNZTile nz3 T = true) n174 := And.intro n175_z n176_z
theorem n170_st : checkSeamStripXFuel (n171.rightEdge.length + n174.leftEdge.length + 1) n171.rightEdge n174.leftEdge (2823975156756047837790208) (2838142256204656773431296) = true := by decide +kernel
theorem n170_s : checkSeamsFuel n170 (1539491473415504339664896) (1548936206381243630092288) (2823975156756047837790208) (2838142256204656773431296) = true := seamsFuel_splitX n171_s n174_s n170_st
theorem n170_a : AllLeaves (fun T => checkTileG R3K T = true) n170 := And.intro n171_a n174_a
theorem n170_z : AllLeaves (fun T => checkNZTile nz3 T = true) n170 := And.intro n171_z n174_z
theorem n179_s : checkSeamsFuel n179 (1539491473415504339664896) (1544213839898373984878592) (2838142256204656773431296) (2845225805928961241251840) = true := seamsFuel_leaf _ _ _ _ _
theorem n179_a : AllLeaves (fun T => checkTileG R3K T = true) n179 := K03T8261.Tcut1h01k26.S003.t16_ok
theorem n179_z : AllLeaves (fun T => checkNZTile nz3 T = true) n179 := K03T8261.Tcut1h01k26.S003.t16_nz
theorem n180_s : checkSeamsFuel n180 (1539491473415504339664896) (1544213839898373984878592) (2845225805928961241251840) (2852309355653265709072384) = true := seamsFuel_leaf _ _ _ _ _
theorem n180_a : AllLeaves (fun T => checkTileG R3K T = true) n180 := K03T8261.Tcut1h01k26.S003.t17_ok
theorem n180_z : AllLeaves (fun T => checkNZTile nz3 T = true) n180 := K03T8261.Tcut1h01k26.S003.t17_nz
theorem n178_st : checkSeamStripYFuel (n179.topEdge.length + n180.botEdge.length + 1) n179.topEdge n180.botEdge (1539491473415504339664896) (1544213839898373984878592) = true := by decide +kernel
theorem n178_s : checkSeamsFuel n178 (1539491473415504339664896) (1544213839898373984878592) (2838142256204656773431296) (2852309355653265709072384) = true := seamsFuel_splitY n179_s n180_s n178_st
theorem n178_a : AllLeaves (fun T => checkTileG R3K T = true) n178 := And.intro n179_a n180_a
theorem n178_z : AllLeaves (fun T => checkNZTile nz3 T = true) n178 := And.intro n179_z n180_z
theorem n182_s : checkSeamsFuel n182 (1544213839898373984878592) (1548936206381243630092288) (2838142256204656773431296) (2845225805928961241251840) = true := seamsFuel_leaf _ _ _ _ _
theorem n182_a : AllLeaves (fun T => checkTileG R3K T = true) n182 := K03T8261.Tcut1h01k26.S003.t18_ok
theorem n182_z : AllLeaves (fun T => checkNZTile nz3 T = true) n182 := K03T8261.Tcut1h01k26.S003.t18_nz
theorem n183_s : checkSeamsFuel n183 (1544213839898373984878592) (1548936206381243630092288) (2845225805928961241251840) (2852309355653265709072384) = true := seamsFuel_leaf _ _ _ _ _
theorem n183_a : AllLeaves (fun T => checkTileG R3K T = true) n183 := K03T8261.Tcut1h01k26.S003.t19_ok
theorem n183_z : AllLeaves (fun T => checkNZTile nz3 T = true) n183 := K03T8261.Tcut1h01k26.S003.t19_nz
theorem n181_st : checkSeamStripYFuel (n182.topEdge.length + n183.botEdge.length + 1) n182.topEdge n183.botEdge (1544213839898373984878592) (1548936206381243630092288) = true := by decide +kernel
theorem n181_s : checkSeamsFuel n181 (1544213839898373984878592) (1548936206381243630092288) (2838142256204656773431296) (2852309355653265709072384) = true := seamsFuel_splitY n182_s n183_s n181_st
theorem n181_a : AllLeaves (fun T => checkTileG R3K T = true) n181 := And.intro n182_a n183_a
theorem n181_z : AllLeaves (fun T => checkNZTile nz3 T = true) n181 := And.intro n182_z n183_z
theorem n177_st : checkSeamStripXFuel (n178.rightEdge.length + n181.leftEdge.length + 1) n178.rightEdge n181.leftEdge (2838142256204656773431296) (2852309355653265709072384) = true := by decide +kernel
theorem n177_s : checkSeamsFuel n177 (1539491473415504339664896) (1548936206381243630092288) (2838142256204656773431296) (2852309355653265709072384) = true := seamsFuel_splitX n178_s n181_s n177_st
theorem n177_a : AllLeaves (fun T => checkTileG R3K T = true) n177 := And.intro n178_a n181_a
theorem n177_z : AllLeaves (fun T => checkNZTile nz3 T = true) n177 := And.intro n178_z n181_z
theorem n169_st : checkSeamStripYFuel (n170.topEdge.length + n177.botEdge.length + 1) n170.topEdge n177.botEdge (1539491473415504339664896) (1548936206381243630092288) = true := by decide +kernel
theorem n169_s : checkSeamsFuel n169 (1539491473415504339664896) (1548936206381243630092288) (2823975156756047837790208) (2852309355653265709072384) = true := seamsFuel_splitY n170_s n177_s n169_st
theorem n169_a : AllLeaves (fun T => checkTileG R3K T = true) n169 := And.intro n170_a n177_a
theorem n169_z : AllLeaves (fun T => checkNZTile nz3 T = true) n169 := And.intro n170_z n177_z
theorem n147_st : checkSeamStripXFuel (n148.rightEdge.length + n169.leftEdge.length + 1) n148.rightEdge n169.leftEdge (2823975156756047837790208) (2852309355653265709072384) = true := by decide +kernel
theorem n147_s : checkSeamsFuel n147 (1530046740449765049237504) (1548936206381243630092288) (2823975156756047837790208) (2852309355653265709072384) = true := seamsFuel_splitX n148_s n169_s n147_st
theorem n147_a : AllLeaves (fun T => checkTileG R3K T = true) n147 := And.intro n148_a n169_a
theorem n147_z : AllLeaves (fun T => checkNZTile nz3 T = true) n147 := And.intro n148_z n169_z
theorem n125_st : checkSeamStripYFuel (n126.topEdge.length + n147.botEdge.length + 1) n126.topEdge n147.botEdge (1530046740449765049237504) (1548936206381243630092288) = true := by decide +kernel
theorem n125_s : checkSeamsFuel n125 (1530046740449765049237504) (1548936206381243630092288) (2795640957858829966508032) (2852309355653265709072384) = true := seamsFuel_splitY n126_s n147_s n125_st
theorem n125_a : AllLeaves (fun T => checkTileG R3K T = true) n125 := And.intro n126_a n147_a
theorem n125_z : AllLeaves (fun T => checkNZTile nz3 T = true) n125 := And.intro n126_z n147_z
theorem n1_st : checkSeamStripXFuel (n2.rightEdge.length + n125.leftEdge.length + 1) n2.rightEdge n125.leftEdge (2795640957858829966508032) (2852309355653265709072384) = true := by decide +kernel
theorem n1_s : checkSeamsFuel n1 (1511157274518286468382720) (1548936206381243630092288) (2795640957858829966508032) (2852309355653265709072384) = true := seamsFuel_splitX n2_s n125_s n1_st
theorem n1_a : AllLeaves (fun T => checkTileG R3K T = true) n1 := And.intro n2_a n125_a
theorem n1_z : AllLeaves (fun T => checkNZTile nz3 T = true) n1 := And.intro n2_z n125_z
theorem n189_s : checkSeamsFuel n189 (1548936206381243630092288) (1553658572864113275305984) (2795640957858829966508032) (2809808057307438902149120) = true := seamsFuel_leaf _ _ _ _ _
theorem n189_a : AllLeaves (fun T => checkTileG R3K T = true) n189 := K03T8261.Tcut1h01k26.S003.t20_ok
theorem n189_z : AllLeaves (fun T => checkNZTile nz3 T = true) n189 := K03T8261.Tcut1h01k26.S003.t20_nz
theorem n190_s : checkSeamsFuel n190 (1553658572864113275305984) (1558380939346982920519680) (2795640957858829966508032) (2809808057307438902149120) = true := seamsFuel_leaf _ _ _ _ _
theorem n190_a : AllLeaves (fun T => checkTileG R3K T = true) n190 := K03T8261.Tcut1h01k26.S003.t21_ok
theorem n190_z : AllLeaves (fun T => checkNZTile nz3 T = true) n190 := K03T8261.Tcut1h01k26.S003.t21_nz
theorem n188_st : checkSeamStripXFuel (n189.rightEdge.length + n190.leftEdge.length + 1) n189.rightEdge n190.leftEdge (2795640957858829966508032) (2809808057307438902149120) = true := by decide +kernel
theorem n188_s : checkSeamsFuel n188 (1548936206381243630092288) (1558380939346982920519680) (2795640957858829966508032) (2809808057307438902149120) = true := seamsFuel_splitX n189_s n190_s n188_st
theorem n188_a : AllLeaves (fun T => checkTileG R3K T = true) n188 := And.intro n189_a n190_a
theorem n188_z : AllLeaves (fun T => checkNZTile nz3 T = true) n188 := And.intro n189_z n190_z
theorem n192_s : checkSeamsFuel n192 (1548936206381243630092288) (1553658572864113275305984) (2809808057307438902149120) (2823975156756047837790208) = true := seamsFuel_leaf _ _ _ _ _
theorem n192_a : AllLeaves (fun T => checkTileG R3K T = true) n192 := K03T8261.Tcut1h01k26.S003.t22_ok
theorem n192_z : AllLeaves (fun T => checkNZTile nz3 T = true) n192 := K03T8261.Tcut1h01k26.S003.t22_nz
theorem n193_s : checkSeamsFuel n193 (1553658572864113275305984) (1558380939346982920519680) (2809808057307438902149120) (2823975156756047837790208) = true := seamsFuel_leaf _ _ _ _ _
theorem n193_a : AllLeaves (fun T => checkTileG R3K T = true) n193 := K03T8261.Tcut1h01k26.S003.t23_ok
theorem n193_z : AllLeaves (fun T => checkNZTile nz3 T = true) n193 := K03T8261.Tcut1h01k26.S003.t23_nz
theorem n191_st : checkSeamStripXFuel (n192.rightEdge.length + n193.leftEdge.length + 1) n192.rightEdge n193.leftEdge (2809808057307438902149120) (2823975156756047837790208) = true := by decide +kernel
theorem n191_s : checkSeamsFuel n191 (1548936206381243630092288) (1558380939346982920519680) (2809808057307438902149120) (2823975156756047837790208) = true := seamsFuel_splitX n192_s n193_s n191_st
theorem n191_a : AllLeaves (fun T => checkTileG R3K T = true) n191 := And.intro n192_a n193_a
theorem n191_z : AllLeaves (fun T => checkNZTile nz3 T = true) n191 := And.intro n192_z n193_z
theorem n187_st : checkSeamStripYFuel (n188.topEdge.length + n191.botEdge.length + 1) n188.topEdge n191.botEdge (1548936206381243630092288) (1558380939346982920519680) = true := by decide +kernel
theorem n187_s : checkSeamsFuel n187 (1548936206381243630092288) (1558380939346982920519680) (2795640957858829966508032) (2823975156756047837790208) = true := seamsFuel_splitY n188_s n191_s n187_st
theorem n187_a : AllLeaves (fun T => checkTileG R3K T = true) n187 := And.intro n188_a n191_a
theorem n187_z : AllLeaves (fun T => checkNZTile nz3 T = true) n187 := And.intro n188_z n191_z
theorem n195_s : checkSeamsFuel n195 (1558380939346982920519680) (1567825672312722210947072) (2795640957858829966508032) (2809808057307438902149120) = true := seamsFuel_leaf _ _ _ _ _
theorem n195_a : AllLeaves (fun T => checkTileG R3K T = true) n195 := K03T8261.Tcut1h01k26.S004.t0_ok
theorem n195_z : AllLeaves (fun T => checkNZTile nz3 T = true) n195 := K03T8261.Tcut1h01k26.S004.t0_nz
theorem n197_s : checkSeamsFuel n197 (1558380939346982920519680) (1563103305829852565733376) (2809808057307438902149120) (2823975156756047837790208) = true := seamsFuel_leaf _ _ _ _ _
theorem n197_a : AllLeaves (fun T => checkTileG R3K T = true) n197 := K03T8261.Tcut1h01k26.S004.t1_ok
theorem n197_z : AllLeaves (fun T => checkNZTile nz3 T = true) n197 := K03T8261.Tcut1h01k26.S004.t1_nz
theorem n198_s : checkSeamsFuel n198 (1563103305829852565733376) (1567825672312722210947072) (2809808057307438902149120) (2823975156756047837790208) = true := seamsFuel_leaf _ _ _ _ _
theorem n198_a : AllLeaves (fun T => checkTileG R3K T = true) n198 := K03T8261.Tcut1h01k26.S004.t2_ok
theorem n198_z : AllLeaves (fun T => checkNZTile nz3 T = true) n198 := K03T8261.Tcut1h01k26.S004.t2_nz
theorem n196_st : checkSeamStripXFuel (n197.rightEdge.length + n198.leftEdge.length + 1) n197.rightEdge n198.leftEdge (2809808057307438902149120) (2823975156756047837790208) = true := by decide +kernel
theorem n196_s : checkSeamsFuel n196 (1558380939346982920519680) (1567825672312722210947072) (2809808057307438902149120) (2823975156756047837790208) = true := seamsFuel_splitX n197_s n198_s n196_st
theorem n196_a : AllLeaves (fun T => checkTileG R3K T = true) n196 := And.intro n197_a n198_a
theorem n196_z : AllLeaves (fun T => checkNZTile nz3 T = true) n196 := And.intro n197_z n198_z
theorem n194_st : checkSeamStripYFuel (n195.topEdge.length + n196.botEdge.length + 1) n195.topEdge n196.botEdge (1558380939346982920519680) (1567825672312722210947072) = true := by decide +kernel
theorem n194_s : checkSeamsFuel n194 (1558380939346982920519680) (1567825672312722210947072) (2795640957858829966508032) (2823975156756047837790208) = true := seamsFuel_splitY n195_s n196_s n194_st
theorem n194_a : AllLeaves (fun T => checkTileG R3K T = true) n194 := And.intro n195_a n196_a
theorem n194_z : AllLeaves (fun T => checkNZTile nz3 T = true) n194 := And.intro n195_z n196_z
theorem n186_st : checkSeamStripXFuel (n187.rightEdge.length + n194.leftEdge.length + 1) n187.rightEdge n194.leftEdge (2795640957858829966508032) (2823975156756047837790208) = true := by decide +kernel
theorem n186_s : checkSeamsFuel n186 (1548936206381243630092288) (1567825672312722210947072) (2795640957858829966508032) (2823975156756047837790208) = true := seamsFuel_splitX n187_s n194_s n186_st
theorem n186_a : AllLeaves (fun T => checkTileG R3K T = true) n186 := And.intro n187_a n194_a
theorem n186_z : AllLeaves (fun T => checkNZTile nz3 T = true) n186 := And.intro n187_z n194_z
theorem n202_s : checkSeamsFuel n202 (1548936206381243630092288) (1553658572864113275305984) (2823975156756047837790208) (2838142256204656773431296) = true := seamsFuel_leaf _ _ _ _ _
theorem n202_a : AllLeaves (fun T => checkTileG R3K T = true) n202 := K03T8261.Tcut1h01k26.S004.t3_ok
theorem n202_z : AllLeaves (fun T => checkNZTile nz3 T = true) n202 := K03T8261.Tcut1h01k26.S004.t3_nz
theorem n203_s : checkSeamsFuel n203 (1553658572864113275305984) (1558380939346982920519680) (2823975156756047837790208) (2838142256204656773431296) = true := seamsFuel_leaf _ _ _ _ _
theorem n203_a : AllLeaves (fun T => checkTileG R3K T = true) n203 := K03T8261.Tcut1h01k26.S004.t4_ok
theorem n203_z : AllLeaves (fun T => checkNZTile nz3 T = true) n203 := K03T8261.Tcut1h01k26.S004.t4_nz
theorem n201_st : checkSeamStripXFuel (n202.rightEdge.length + n203.leftEdge.length + 1) n202.rightEdge n203.leftEdge (2823975156756047837790208) (2838142256204656773431296) = true := by decide +kernel
theorem n201_s : checkSeamsFuel n201 (1548936206381243630092288) (1558380939346982920519680) (2823975156756047837790208) (2838142256204656773431296) = true := seamsFuel_splitX n202_s n203_s n201_st
theorem n201_a : AllLeaves (fun T => checkTileG R3K T = true) n201 := And.intro n202_a n203_a
theorem n201_z : AllLeaves (fun T => checkNZTile nz3 T = true) n201 := And.intro n202_z n203_z
theorem n206_s : checkSeamsFuel n206 (1548936206381243630092288) (1553658572864113275305984) (2838142256204656773431296) (2845225805928961241251840) = true := seamsFuel_leaf _ _ _ _ _
theorem n206_a : AllLeaves (fun T => checkTileG R3K T = true) n206 := K03T8261.Tcut1h01k26.S004.t5_ok
theorem n206_z : AllLeaves (fun T => checkNZTile nz3 T = true) n206 := K03T8261.Tcut1h01k26.S004.t5_nz
theorem n207_s : checkSeamsFuel n207 (1548936206381243630092288) (1553658572864113275305984) (2845225805928961241251840) (2852309355653265709072384) = true := seamsFuel_leaf _ _ _ _ _
theorem n207_a : AllLeaves (fun T => checkTileG R3K T = true) n207 := K03T8261.Tcut1h01k26.S004.t6_ok
theorem n207_z : AllLeaves (fun T => checkNZTile nz3 T = true) n207 := K03T8261.Tcut1h01k26.S004.t6_nz
theorem n205_st : checkSeamStripYFuel (n206.topEdge.length + n207.botEdge.length + 1) n206.topEdge n207.botEdge (1548936206381243630092288) (1553658572864113275305984) = true := by decide +kernel
theorem n205_s : checkSeamsFuel n205 (1548936206381243630092288) (1553658572864113275305984) (2838142256204656773431296) (2852309355653265709072384) = true := seamsFuel_splitY n206_s n207_s n205_st
theorem n205_a : AllLeaves (fun T => checkTileG R3K T = true) n205 := And.intro n206_a n207_a
theorem n205_z : AllLeaves (fun T => checkNZTile nz3 T = true) n205 := And.intro n206_z n207_z
theorem n209_s : checkSeamsFuel n209 (1553658572864113275305984) (1558380939346982920519680) (2838142256204656773431296) (2845225805928961241251840) = true := seamsFuel_leaf _ _ _ _ _
theorem n209_a : AllLeaves (fun T => checkTileG R3K T = true) n209 := K03T8261.Tcut1h01k26.S004.t7_ok
theorem n209_z : AllLeaves (fun T => checkNZTile nz3 T = true) n209 := K03T8261.Tcut1h01k26.S004.t7_nz
theorem n210_s : checkSeamsFuel n210 (1553658572864113275305984) (1558380939346982920519680) (2845225805928961241251840) (2852309355653265709072384) = true := seamsFuel_leaf _ _ _ _ _
theorem n210_a : AllLeaves (fun T => checkTileG R3K T = true) n210 := K03T8261.Tcut1h01k26.S004.t8_ok
theorem n210_z : AllLeaves (fun T => checkNZTile nz3 T = true) n210 := K03T8261.Tcut1h01k26.S004.t8_nz
theorem n208_st : checkSeamStripYFuel (n209.topEdge.length + n210.botEdge.length + 1) n209.topEdge n210.botEdge (1553658572864113275305984) (1558380939346982920519680) = true := by decide +kernel
theorem n208_s : checkSeamsFuel n208 (1553658572864113275305984) (1558380939346982920519680) (2838142256204656773431296) (2852309355653265709072384) = true := seamsFuel_splitY n209_s n210_s n208_st
theorem n208_a : AllLeaves (fun T => checkTileG R3K T = true) n208 := And.intro n209_a n210_a
theorem n208_z : AllLeaves (fun T => checkNZTile nz3 T = true) n208 := And.intro n209_z n210_z
theorem n204_st : checkSeamStripXFuel (n205.rightEdge.length + n208.leftEdge.length + 1) n205.rightEdge n208.leftEdge (2838142256204656773431296) (2852309355653265709072384) = true := by decide +kernel
theorem n204_s : checkSeamsFuel n204 (1548936206381243630092288) (1558380939346982920519680) (2838142256204656773431296) (2852309355653265709072384) = true := seamsFuel_splitX n205_s n208_s n204_st
theorem n204_a : AllLeaves (fun T => checkTileG R3K T = true) n204 := And.intro n205_a n208_a
theorem n204_z : AllLeaves (fun T => checkNZTile nz3 T = true) n204 := And.intro n205_z n208_z
theorem n200_st : checkSeamStripYFuel (n201.topEdge.length + n204.botEdge.length + 1) n201.topEdge n204.botEdge (1548936206381243630092288) (1558380939346982920519680) = true := by decide +kernel
theorem n200_s : checkSeamsFuel n200 (1548936206381243630092288) (1558380939346982920519680) (2823975156756047837790208) (2852309355653265709072384) = true := seamsFuel_splitY n201_s n204_s n200_st
theorem n200_a : AllLeaves (fun T => checkTileG R3K T = true) n200 := And.intro n201_a n204_a
theorem n200_z : AllLeaves (fun T => checkNZTile nz3 T = true) n200 := And.intro n201_z n204_z
theorem n213_s : checkSeamsFuel n213 (1558380939346982920519680) (1563103305829852565733376) (2823975156756047837790208) (2838142256204656773431296) = true := seamsFuel_leaf _ _ _ _ _
theorem n213_a : AllLeaves (fun T => checkTileG R3K T = true) n213 := K03T8261.Tcut1h01k26.S004.t9_ok
theorem n213_z : AllLeaves (fun T => checkNZTile nz3 T = true) n213 := K03T8261.Tcut1h01k26.S004.t9_nz
theorem n214_s : checkSeamsFuel n214 (1563103305829852565733376) (1567825672312722210947072) (2823975156756047837790208) (2838142256204656773431296) = true := seamsFuel_leaf _ _ _ _ _
theorem n214_a : AllLeaves (fun T => checkTileG R3K T = true) n214 := K03T8261.Tcut1h01k26.S004.t10_ok
theorem n214_z : AllLeaves (fun T => checkNZTile nz3 T = true) n214 := K03T8261.Tcut1h01k26.S004.t10_nz
theorem n212_st : checkSeamStripXFuel (n213.rightEdge.length + n214.leftEdge.length + 1) n213.rightEdge n214.leftEdge (2823975156756047837790208) (2838142256204656773431296) = true := by decide +kernel
theorem n212_s : checkSeamsFuel n212 (1558380939346982920519680) (1567825672312722210947072) (2823975156756047837790208) (2838142256204656773431296) = true := seamsFuel_splitX n213_s n214_s n212_st
theorem n212_a : AllLeaves (fun T => checkTileG R3K T = true) n212 := And.intro n213_a n214_a
theorem n212_z : AllLeaves (fun T => checkNZTile nz3 T = true) n212 := And.intro n213_z n214_z
theorem n216_s : checkSeamsFuel n216 (1558380939346982920519680) (1563103305829852565733376) (2838142256204656773431296) (2852309355653265709072384) = true := seamsFuel_leaf _ _ _ _ _
theorem n216_a : AllLeaves (fun T => checkTileG R3K T = true) n216 := K03T8261.Tcut1h01k26.S004.t11_ok
theorem n216_z : AllLeaves (fun T => checkNZTile nz3 T = true) n216 := K03T8261.Tcut1h01k26.S004.t11_nz
theorem n217_s : checkSeamsFuel n217 (1563103305829852565733376) (1567825672312722210947072) (2838142256204656773431296) (2852309355653265709072384) = true := seamsFuel_leaf _ _ _ _ _
theorem n217_a : AllLeaves (fun T => checkTileG R3K T = true) n217 := K03T8261.Tcut1h01k26.S004.t12_ok
theorem n217_z : AllLeaves (fun T => checkNZTile nz3 T = true) n217 := K03T8261.Tcut1h01k26.S004.t12_nz
theorem n215_st : checkSeamStripXFuel (n216.rightEdge.length + n217.leftEdge.length + 1) n216.rightEdge n217.leftEdge (2838142256204656773431296) (2852309355653265709072384) = true := by decide +kernel
theorem n215_s : checkSeamsFuel n215 (1558380939346982920519680) (1567825672312722210947072) (2838142256204656773431296) (2852309355653265709072384) = true := seamsFuel_splitX n216_s n217_s n215_st
theorem n215_a : AllLeaves (fun T => checkTileG R3K T = true) n215 := And.intro n216_a n217_a
theorem n215_z : AllLeaves (fun T => checkNZTile nz3 T = true) n215 := And.intro n216_z n217_z
theorem n211_st : checkSeamStripYFuel (n212.topEdge.length + n215.botEdge.length + 1) n212.topEdge n215.botEdge (1558380939346982920519680) (1567825672312722210947072) = true := by decide +kernel
theorem n211_s : checkSeamsFuel n211 (1558380939346982920519680) (1567825672312722210947072) (2823975156756047837790208) (2852309355653265709072384) = true := seamsFuel_splitY n212_s n215_s n211_st
theorem n211_a : AllLeaves (fun T => checkTileG R3K T = true) n211 := And.intro n212_a n215_a
theorem n211_z : AllLeaves (fun T => checkNZTile nz3 T = true) n211 := And.intro n212_z n215_z
theorem n199_st : checkSeamStripXFuel (n200.rightEdge.length + n211.leftEdge.length + 1) n200.rightEdge n211.leftEdge (2823975156756047837790208) (2852309355653265709072384) = true := by decide +kernel
theorem n199_s : checkSeamsFuel n199 (1548936206381243630092288) (1567825672312722210947072) (2823975156756047837790208) (2852309355653265709072384) = true := seamsFuel_splitX n200_s n211_s n199_st
theorem n199_a : AllLeaves (fun T => checkTileG R3K T = true) n199 := And.intro n200_a n211_a
theorem n199_z : AllLeaves (fun T => checkNZTile nz3 T = true) n199 := And.intro n200_z n211_z
theorem n185_st : checkSeamStripYFuel (n186.topEdge.length + n199.botEdge.length + 1) n186.topEdge n199.botEdge (1548936206381243630092288) (1567825672312722210947072) = true := by decide +kernel
theorem n185_s : checkSeamsFuel n185 (1548936206381243630092288) (1567825672312722210947072) (2795640957858829966508032) (2852309355653265709072384) = true := seamsFuel_splitY n186_s n199_s n185_st
theorem n185_a : AllLeaves (fun T => checkTileG R3K T = true) n185 := And.intro n186_a n199_a
theorem n185_z : AllLeaves (fun T => checkNZTile nz3 T = true) n185 := And.intro n186_z n199_z
theorem n221_s : checkSeamsFuel n221 (1567825672312722210947072) (1577270405278461501374464) (2795640957858829966508032) (2809808057307438902149120) = true := seamsFuel_leaf _ _ _ _ _
theorem n221_a : AllLeaves (fun T => checkTileG R3K T = true) n221 := K03T8261.Tcut1h01k26.S004.t13_ok
theorem n221_z : AllLeaves (fun T => checkNZTile nz3 T = true) n221 := K03T8261.Tcut1h01k26.S004.t13_nz
theorem n222_s : checkSeamsFuel n222 (1567825672312722210947072) (1577270405278461501374464) (2809808057307438902149120) (2823975156756047837790208) = true := seamsFuel_leaf _ _ _ _ _
theorem n222_a : AllLeaves (fun T => checkTileG R3K T = true) n222 := K03T8261.Tcut1h01k26.S004.t14_ok
theorem n222_z : AllLeaves (fun T => checkNZTile nz3 T = true) n222 := K03T8261.Tcut1h01k26.S004.t14_nz
theorem n220_st : checkSeamStripYFuel (n221.topEdge.length + n222.botEdge.length + 1) n221.topEdge n222.botEdge (1567825672312722210947072) (1577270405278461501374464) = true := by decide +kernel
theorem n220_s : checkSeamsFuel n220 (1567825672312722210947072) (1577270405278461501374464) (2795640957858829966508032) (2823975156756047837790208) = true := seamsFuel_splitY n221_s n222_s n220_st
theorem n220_a : AllLeaves (fun T => checkTileG R3K T = true) n220 := And.intro n221_a n222_a
theorem n220_z : AllLeaves (fun T => checkNZTile nz3 T = true) n220 := And.intro n221_z n222_z
theorem n224_s : checkSeamsFuel n224 (1577270405278461501374464) (1586715138244200791801856) (2795640957858829966508032) (2809808057307438902149120) = true := seamsFuel_leaf _ _ _ _ _
theorem n224_a : AllLeaves (fun T => checkTileG R3K T = true) n224 := K03T8261.Tcut1h01k26.S004.t15_ok
theorem n224_z : AllLeaves (fun T => checkNZTile nz3 T = true) n224 := K03T8261.Tcut1h01k26.S004.t15_nz
theorem n225_s : checkSeamsFuel n225 (1577270405278461501374464) (1586715138244200791801856) (2809808057307438902149120) (2823975156756047837790208) = true := seamsFuel_leaf _ _ _ _ _
theorem n225_a : AllLeaves (fun T => checkTileG R3K T = true) n225 := K03T8261.Tcut1h01k26.S004.t16_ok
theorem n225_z : AllLeaves (fun T => checkNZTile nz3 T = true) n225 := K03T8261.Tcut1h01k26.S004.t16_nz
theorem n223_st : checkSeamStripYFuel (n224.topEdge.length + n225.botEdge.length + 1) n224.topEdge n225.botEdge (1577270405278461501374464) (1586715138244200791801856) = true := by decide +kernel
theorem n223_s : checkSeamsFuel n223 (1577270405278461501374464) (1586715138244200791801856) (2795640957858829966508032) (2823975156756047837790208) = true := seamsFuel_splitY n224_s n225_s n223_st
theorem n223_a : AllLeaves (fun T => checkTileG R3K T = true) n223 := And.intro n224_a n225_a
theorem n223_z : AllLeaves (fun T => checkNZTile nz3 T = true) n223 := And.intro n224_z n225_z
theorem n219_st : checkSeamStripXFuel (n220.rightEdge.length + n223.leftEdge.length + 1) n220.rightEdge n223.leftEdge (2795640957858829966508032) (2823975156756047837790208) = true := by decide +kernel
theorem n219_s : checkSeamsFuel n219 (1567825672312722210947072) (1586715138244200791801856) (2795640957858829966508032) (2823975156756047837790208) = true := seamsFuel_splitX n220_s n223_s n219_st
theorem n219_a : AllLeaves (fun T => checkTileG R3K T = true) n219 := And.intro n220_a n223_a
theorem n219_z : AllLeaves (fun T => checkNZTile nz3 T = true) n219 := And.intro n220_z n223_z
theorem n229_s : checkSeamsFuel n229 (1567825672312722210947072) (1572548038795591856160768) (2823975156756047837790208) (2838142256204656773431296) = true := seamsFuel_leaf _ _ _ _ _
theorem n229_a : AllLeaves (fun T => checkTileG R3K T = true) n229 := K03T8261.Tcut1h01k26.S004.t17_ok
theorem n229_z : AllLeaves (fun T => checkNZTile nz3 T = true) n229 := K03T8261.Tcut1h01k26.S004.t17_nz
theorem n230_s : checkSeamsFuel n230 (1572548038795591856160768) (1577270405278461501374464) (2823975156756047837790208) (2838142256204656773431296) = true := seamsFuel_leaf _ _ _ _ _
theorem n230_a : AllLeaves (fun T => checkTileG R3K T = true) n230 := K03T8261.Tcut1h01k26.S004.t18_ok
theorem n230_z : AllLeaves (fun T => checkNZTile nz3 T = true) n230 := K03T8261.Tcut1h01k26.S004.t18_nz
theorem n228_st : checkSeamStripXFuel (n229.rightEdge.length + n230.leftEdge.length + 1) n229.rightEdge n230.leftEdge (2823975156756047837790208) (2838142256204656773431296) = true := by decide +kernel
theorem n228_s : checkSeamsFuel n228 (1567825672312722210947072) (1577270405278461501374464) (2823975156756047837790208) (2838142256204656773431296) = true := seamsFuel_splitX n229_s n230_s n228_st
theorem n228_a : AllLeaves (fun T => checkTileG R3K T = true) n228 := And.intro n229_a n230_a
theorem n228_z : AllLeaves (fun T => checkNZTile nz3 T = true) n228 := And.intro n229_z n230_z
theorem n232_s : checkSeamsFuel n232 (1567825672312722210947072) (1572548038795591856160768) (2838142256204656773431296) (2852309355653265709072384) = true := seamsFuel_leaf _ _ _ _ _
theorem n232_a : AllLeaves (fun T => checkTileG R3K T = true) n232 := K03T8261.Tcut1h01k26.S004.t19_ok
theorem n232_z : AllLeaves (fun T => checkNZTile nz3 T = true) n232 := K03T8261.Tcut1h01k26.S004.t19_nz
theorem n233_s : checkSeamsFuel n233 (1572548038795591856160768) (1577270405278461501374464) (2838142256204656773431296) (2852309355653265709072384) = true := seamsFuel_leaf _ _ _ _ _
theorem n233_a : AllLeaves (fun T => checkTileG R3K T = true) n233 := K03T8261.Tcut1h01k26.S004.t20_ok
theorem n233_z : AllLeaves (fun T => checkNZTile nz3 T = true) n233 := K03T8261.Tcut1h01k26.S004.t20_nz
theorem n231_st : checkSeamStripXFuel (n232.rightEdge.length + n233.leftEdge.length + 1) n232.rightEdge n233.leftEdge (2838142256204656773431296) (2852309355653265709072384) = true := by decide +kernel
theorem n231_s : checkSeamsFuel n231 (1567825672312722210947072) (1577270405278461501374464) (2838142256204656773431296) (2852309355653265709072384) = true := seamsFuel_splitX n232_s n233_s n231_st
theorem n231_a : AllLeaves (fun T => checkTileG R3K T = true) n231 := And.intro n232_a n233_a
theorem n231_z : AllLeaves (fun T => checkNZTile nz3 T = true) n231 := And.intro n232_z n233_z
theorem n227_st : checkSeamStripYFuel (n228.topEdge.length + n231.botEdge.length + 1) n228.topEdge n231.botEdge (1567825672312722210947072) (1577270405278461501374464) = true := by decide +kernel
theorem n227_s : checkSeamsFuel n227 (1567825672312722210947072) (1577270405278461501374464) (2823975156756047837790208) (2852309355653265709072384) = true := seamsFuel_splitY n228_s n231_s n227_st
theorem n227_a : AllLeaves (fun T => checkTileG R3K T = true) n227 := And.intro n228_a n231_a
theorem n227_z : AllLeaves (fun T => checkNZTile nz3 T = true) n227 := And.intro n228_z n231_z
theorem n235_s : checkSeamsFuel n235 (1577270405278461501374464) (1586715138244200791801856) (2823975156756047837790208) (2838142256204656773431296) = true := seamsFuel_leaf _ _ _ _ _
theorem n235_a : AllLeaves (fun T => checkTileG R3K T = true) n235 := K03T8261.Tcut1h01k26.S004.t21_ok
theorem n235_z : AllLeaves (fun T => checkNZTile nz3 T = true) n235 := K03T8261.Tcut1h01k26.S004.t21_nz
theorem n237_s : checkSeamsFuel n237 (1577270405278461501374464) (1581992771761331146588160) (2838142256204656773431296) (2852309355653265709072384) = true := seamsFuel_leaf _ _ _ _ _
theorem n237_a : AllLeaves (fun T => checkTileG R3K T = true) n237 := K03T8261.Tcut1h01k26.S004.t22_ok
theorem n237_z : AllLeaves (fun T => checkNZTile nz3 T = true) n237 := K03T8261.Tcut1h01k26.S004.t22_nz
theorem n238_s : checkSeamsFuel n238 (1581992771761331146588160) (1586715138244200791801856) (2838142256204656773431296) (2852309355653265709072384) = true := seamsFuel_leaf _ _ _ _ _
theorem n238_a : AllLeaves (fun T => checkTileG R3K T = true) n238 := K03T8261.Tcut1h01k26.S004.t23_ok
theorem n238_z : AllLeaves (fun T => checkNZTile nz3 T = true) n238 := K03T8261.Tcut1h01k26.S004.t23_nz
theorem n236_st : checkSeamStripXFuel (n237.rightEdge.length + n238.leftEdge.length + 1) n237.rightEdge n238.leftEdge (2838142256204656773431296) (2852309355653265709072384) = true := by decide +kernel
theorem n236_s : checkSeamsFuel n236 (1577270405278461501374464) (1586715138244200791801856) (2838142256204656773431296) (2852309355653265709072384) = true := seamsFuel_splitX n237_s n238_s n236_st
theorem n236_a : AllLeaves (fun T => checkTileG R3K T = true) n236 := And.intro n237_a n238_a
theorem n236_z : AllLeaves (fun T => checkNZTile nz3 T = true) n236 := And.intro n237_z n238_z
theorem n234_st : checkSeamStripYFuel (n235.topEdge.length + n236.botEdge.length + 1) n235.topEdge n236.botEdge (1577270405278461501374464) (1586715138244200791801856) = true := by decide +kernel
theorem n234_s : checkSeamsFuel n234 (1577270405278461501374464) (1586715138244200791801856) (2823975156756047837790208) (2852309355653265709072384) = true := seamsFuel_splitY n235_s n236_s n234_st
theorem n234_a : AllLeaves (fun T => checkTileG R3K T = true) n234 := And.intro n235_a n236_a
theorem n234_z : AllLeaves (fun T => checkNZTile nz3 T = true) n234 := And.intro n235_z n236_z
theorem n226_st : checkSeamStripXFuel (n227.rightEdge.length + n234.leftEdge.length + 1) n227.rightEdge n234.leftEdge (2823975156756047837790208) (2852309355653265709072384) = true := by decide +kernel
theorem n226_s : checkSeamsFuel n226 (1567825672312722210947072) (1586715138244200791801856) (2823975156756047837790208) (2852309355653265709072384) = true := seamsFuel_splitX n227_s n234_s n226_st
theorem n226_a : AllLeaves (fun T => checkTileG R3K T = true) n226 := And.intro n227_a n234_a
theorem n226_z : AllLeaves (fun T => checkNZTile nz3 T = true) n226 := And.intro n227_z n234_z
theorem n218_st : checkSeamStripYFuel (n219.topEdge.length + n226.botEdge.length + 1) n219.topEdge n226.botEdge (1567825672312722210947072) (1586715138244200791801856) = true := by decide +kernel
theorem n218_s : checkSeamsFuel n218 (1567825672312722210947072) (1586715138244200791801856) (2795640957858829966508032) (2852309355653265709072384) = true := seamsFuel_splitY n219_s n226_s n218_st
theorem n218_a : AllLeaves (fun T => checkTileG R3K T = true) n218 := And.intro n219_a n226_a
theorem n218_z : AllLeaves (fun T => checkNZTile nz3 T = true) n218 := And.intro n219_z n226_z
theorem n184_st : checkSeamStripXFuel (n185.rightEdge.length + n218.leftEdge.length + 1) n185.rightEdge n218.leftEdge (2795640957858829966508032) (2852309355653265709072384) = true := by decide +kernel
theorem n184_s : checkSeamsFuel n184 (1548936206381243630092288) (1586715138244200791801856) (2795640957858829966508032) (2852309355653265709072384) = true := seamsFuel_splitX n185_s n218_s n184_st
theorem n184_a : AllLeaves (fun T => checkTileG R3K T = true) n184 := And.intro n185_a n218_a
theorem n184_z : AllLeaves (fun T => checkNZTile nz3 T = true) n184 := And.intro n185_z n218_z
theorem n0_st : checkSeamStripXFuel (n1.rightEdge.length + n184.leftEdge.length + 1) n1.rightEdge n184.leftEdge (2795640957858829966508032) (2852309355653265709072384) = true := by decide +kernel
theorem n0_s : checkSeamsFuel n0 (1511157274518286468382720) (1586715138244200791801856) (2795640957858829966508032) (2852309355653265709072384) = true := seamsFuel_splitX n1_s n184_s n0_st
theorem n0_a : AllLeaves (fun T => checkTileG R3K T = true) n0 := And.intro n1_a n184_a
theorem n0_z : AllLeaves (fun T => checkNZTile nz3 T = true) n0 := And.intro n1_z n184_z

theorem tr_seamsF : checkSeamsFuel tr xLo xHi yLo yHi = true := n0_s
theorem tr_seams : tr.checkSeams xLo xHi yLo yHi = true := checkSeamsFuel_sound tr_seamsF
theorem tr_tiles : forall T, Membership.mem tr.leaves T -> checkTileG R3K T = true := allLeaves_mem tr n0_a

theorem tube_ok : HpG354L.TubeMasterV1.ValidTubeIS4 xLo xHi yLo yHi (sheetTubeC CTK.E3KV1.E3KC tr) := sheetTubeC_validTubeIS4 CTK.E3KV1.E3KC tr_box tr_tiles tr_seams

theorem sig_ok : HpG354L.TubeMasterV1.ValidTubeIS4 xLo xHi yLo yHi (sigmaTubeSet (sheetTubeC CTK.E3KV1.E3KC tr)) := sigma_tube_valid_E3K tube_ok (allLeaves_mem tr n0_z)

end K03T8261.Tcut1h01k26.Tree

#print axioms K03T8261.Tcut1h01k26.Tree.tube_ok
#print axioms K03T8261.Tcut1h01k26.Tree.sig_ok

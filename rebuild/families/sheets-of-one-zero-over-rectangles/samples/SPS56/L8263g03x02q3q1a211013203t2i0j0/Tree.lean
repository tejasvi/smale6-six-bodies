import CTK.E1V1
import CTK.SeamV1
import SPS56.L8263g03x02q3q1a211013203t2i0j0.S000
import SPS56.L8263g03x02q3q1a211013203t2i0j0.S001

set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false

namespace SPS56.L8263g03x02q3q1a211013203t2i0j0.Tree
open HpureTM3ProtoV3 HpureTM3ChainV1 CTK.CheckV1 CTK.TubeV1 CTK.E1V1 CTK.LeafV1 CTK.SeamV1

noncomputable def xLo : Int := 1500273695514797832929280
noncomputable def xHi : Int := 1500310589002945252032512
noncomputable def yLo : Int := 2918902101759357190406144
noncomputable def yHi : Int := 2918938995247504609509376

noncomputable def n6 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t0
noncomputable def n8 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t1
noncomputable def n9 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t2
noncomputable def n7 : SheetTree := SheetTree.splitX (1500276001357807046623232) n8 n9
noncomputable def n5 : SheetTree := SheetTree.splitY (2918906713445375617794048) n6 n7
noncomputable def n11 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t3
noncomputable def n12 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t4
noncomputable def n10 : SheetTree := SheetTree.splitY (2918906713445375617794048) n11 n12
noncomputable def n4 : SheetTree := SheetTree.splitX (1500278307200816260317184) n5 n10
noncomputable def n16 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t5
noncomputable def n17 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t6
noncomputable def n15 : SheetTree := SheetTree.splitX (1500276001357807046623232) n16 n17
noncomputable def n19 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t7
noncomputable def n20 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t8
noncomputable def n18 : SheetTree := SheetTree.splitX (1500276001357807046623232) n19 n20
noncomputable def n14 : SheetTree := SheetTree.splitY (2918915936817412472569856) n15 n18
noncomputable def n22 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t9
noncomputable def n24 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t10
noncomputable def n25 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t11
noncomputable def n23 : SheetTree := SheetTree.splitX (1500280613043825474011136) n24 n25
noncomputable def n21 : SheetTree := SheetTree.splitY (2918915936817412472569856) n22 n23
noncomputable def n13 : SheetTree := SheetTree.splitX (1500278307200816260317184) n14 n21
noncomputable def n3 : SheetTree := SheetTree.splitY (2918911325131394045181952) n4 n13
noncomputable def n29 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t12
noncomputable def n30 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t13
noncomputable def n28 : SheetTree := SheetTree.splitY (2918906713445375617794048) n29 n30
noncomputable def n32 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t14
noncomputable def n33 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t15
noncomputable def n31 : SheetTree := SheetTree.splitY (2918906713445375617794048) n32 n33
noncomputable def n27 : SheetTree := SheetTree.splitX (1500287530572853115092992) n28 n31
noncomputable def n36 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t16
noncomputable def n37 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t17
noncomputable def n35 : SheetTree := SheetTree.splitY (2918915936817412472569856) n36 n37
noncomputable def n39 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t18
noncomputable def n40 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t19
noncomputable def n38 : SheetTree := SheetTree.splitY (2918915936817412472569856) n39 n40
noncomputable def n34 : SheetTree := SheetTree.splitX (1500287530572853115092992) n35 n38
noncomputable def n26 : SheetTree := SheetTree.splitY (2918911325131394045181952) n27 n34
noncomputable def n2 : SheetTree := SheetTree.splitX (1500282918886834687705088) n3 n26
noncomputable def n46 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t20
noncomputable def n47 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t21
noncomputable def n45 : SheetTree := SheetTree.splitX (1500276001357807046623232) n46 n47
noncomputable def n49 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t22
noncomputable def n50 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t23
noncomputable def n48 : SheetTree := SheetTree.splitX (1500276001357807046623232) n49 n50
noncomputable def n44 : SheetTree := SheetTree.splitY (2918925160189449327345664) n45 n48
noncomputable def n53 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t24
noncomputable def n54 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t25
noncomputable def n52 : SheetTree := SheetTree.splitX (1500280613043825474011136) n53 n54
noncomputable def n56 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t26
noncomputable def n57 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t27
noncomputable def n55 : SheetTree := SheetTree.splitX (1500280613043825474011136) n56 n57
noncomputable def n51 : SheetTree := SheetTree.splitY (2918925160189449327345664) n52 n55
noncomputable def n43 : SheetTree := SheetTree.splitX (1500278307200816260317184) n44 n51
noncomputable def n61 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t28
noncomputable def n62 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t29
noncomputable def n60 : SheetTree := SheetTree.splitX (1500276001357807046623232) n61 n62
noncomputable def n64 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t30
noncomputable def n65 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t31
noncomputable def n63 : SheetTree := SheetTree.splitX (1500276001357807046623232) n64 n65
noncomputable def n59 : SheetTree := SheetTree.splitY (2918934383561486182121472) n60 n63
noncomputable def n68 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t32
noncomputable def n69 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t33
noncomputable def n67 : SheetTree := SheetTree.splitX (1500280613043825474011136) n68 n69
noncomputable def n71 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t34
noncomputable def n72 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t35
noncomputable def n70 : SheetTree := SheetTree.splitX (1500280613043825474011136) n71 n72
noncomputable def n66 : SheetTree := SheetTree.splitY (2918934383561486182121472) n67 n70
noncomputable def n58 : SheetTree := SheetTree.splitX (1500278307200816260317184) n59 n66
noncomputable def n42 : SheetTree := SheetTree.splitY (2918929771875467754733568) n43 n58
noncomputable def n77 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t36
noncomputable def n78 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t37
noncomputable def n76 : SheetTree := SheetTree.splitX (1500285224729843901399040) n77 n78
noncomputable def n80 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t38
noncomputable def n81 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t39
noncomputable def n79 : SheetTree := SheetTree.splitX (1500285224729843901399040) n80 n81
noncomputable def n75 : SheetTree := SheetTree.splitY (2918925160189449327345664) n76 n79
noncomputable def n83 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t40
noncomputable def n84 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t41
noncomputable def n82 : SheetTree := SheetTree.splitY (2918925160189449327345664) n83 n84
noncomputable def n74 : SheetTree := SheetTree.splitX (1500287530572853115092992) n75 n82
noncomputable def n88 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t42
noncomputable def n89 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t43
noncomputable def n87 : SheetTree := SheetTree.splitX (1500285224729843901399040) n88 n89
noncomputable def n91 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t44
noncomputable def n92 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t45
noncomputable def n90 : SheetTree := SheetTree.splitX (1500285224729843901399040) n91 n92
noncomputable def n86 : SheetTree := SheetTree.splitY (2918934383561486182121472) n87 n90
noncomputable def n95 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t46
noncomputable def n96 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t47
noncomputable def n94 : SheetTree := SheetTree.splitX (1500289836415862328786944) n95 n96
noncomputable def n98 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t0
noncomputable def n99 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t1
noncomputable def n97 : SheetTree := SheetTree.splitX (1500289836415862328786944) n98 n99
noncomputable def n93 : SheetTree := SheetTree.splitY (2918934383561486182121472) n94 n97
noncomputable def n85 : SheetTree := SheetTree.splitX (1500287530572853115092992) n86 n93
noncomputable def n73 : SheetTree := SheetTree.splitY (2918929771875467754733568) n74 n85
noncomputable def n41 : SheetTree := SheetTree.splitX (1500282918886834687705088) n42 n73
noncomputable def n1 : SheetTree := SheetTree.splitY (2918920548503430899957760) n2 n41
noncomputable def n105 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t2
noncomputable def n106 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t3
noncomputable def n104 : SheetTree := SheetTree.splitY (2918906713445375617794048) n105 n106
noncomputable def n108 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t4
noncomputable def n109 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t5
noncomputable def n107 : SheetTree := SheetTree.splitY (2918906713445375617794048) n108 n109
noncomputable def n103 : SheetTree := SheetTree.splitX (1500296753944889969868800) n104 n107
noncomputable def n112 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t6
noncomputable def n113 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t7
noncomputable def n111 : SheetTree := SheetTree.splitY (2918915936817412472569856) n112 n113
noncomputable def n115 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t8
noncomputable def n116 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t9
noncomputable def n114 : SheetTree := SheetTree.splitY (2918915936817412472569856) n115 n116
noncomputable def n110 : SheetTree := SheetTree.splitX (1500296753944889969868800) n111 n114
noncomputable def n102 : SheetTree := SheetTree.splitY (2918911325131394045181952) n103 n110
noncomputable def n120 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t10
noncomputable def n121 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t11
noncomputable def n119 : SheetTree := SheetTree.splitY (2918906713445375617794048) n120 n121
noncomputable def n122 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t12
noncomputable def n118 : SheetTree := SheetTree.splitX (1500305977316926824644608) n119 n122
noncomputable def n125 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t13
noncomputable def n126 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t14
noncomputable def n124 : SheetTree := SheetTree.splitY (2918915936817412472569856) n125 n126
noncomputable def n128 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t15
noncomputable def n129 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t16
noncomputable def n127 : SheetTree := SheetTree.splitY (2918915936817412472569856) n128 n129
noncomputable def n123 : SheetTree := SheetTree.splitX (1500305977316926824644608) n124 n127
noncomputable def n117 : SheetTree := SheetTree.splitY (2918911325131394045181952) n118 n123
noncomputable def n101 : SheetTree := SheetTree.splitX (1500301365630908397256704) n102 n117
noncomputable def n134 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t17
noncomputable def n135 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t18
noncomputable def n133 : SheetTree := SheetTree.splitY (2918925160189449327345664) n134 n135
noncomputable def n137 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t19
noncomputable def n138 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t20
noncomputable def n136 : SheetTree := SheetTree.splitY (2918925160189449327345664) n137 n138
noncomputable def n132 : SheetTree := SheetTree.splitX (1500296753944889969868800) n133 n136
noncomputable def n141 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t21
noncomputable def n143 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t22
noncomputable def n144 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t23
noncomputable def n142 : SheetTree := SheetTree.splitX (1500294448101880756174848) n143 n144
noncomputable def n140 : SheetTree := SheetTree.splitY (2918934383561486182121472) n141 n142
noncomputable def n146 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t24
noncomputable def n147 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t25
noncomputable def n145 : SheetTree := SheetTree.splitY (2918934383561486182121472) n146 n147
noncomputable def n139 : SheetTree := SheetTree.splitX (1500296753944889969868800) n140 n145
noncomputable def n131 : SheetTree := SheetTree.splitY (2918929771875467754733568) n132 n139
noncomputable def n151 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t26
noncomputable def n152 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t27
noncomputable def n150 : SheetTree := SheetTree.splitY (2918925160189449327345664) n151 n152
noncomputable def n154 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t28
noncomputable def n155 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t29
noncomputable def n153 : SheetTree := SheetTree.splitY (2918925160189449327345664) n154 n155
noncomputable def n149 : SheetTree := SheetTree.splitX (1500305977316926824644608) n150 n153
noncomputable def n158 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t30
noncomputable def n159 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t31
noncomputable def n157 : SheetTree := SheetTree.splitY (2918934383561486182121472) n158 n159
noncomputable def n161 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t32
noncomputable def n162 : SheetTree := SheetTree.leaf SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t33
noncomputable def n160 : SheetTree := SheetTree.splitY (2918934383561486182121472) n161 n162
noncomputable def n156 : SheetTree := SheetTree.splitX (1500305977316926824644608) n157 n160
noncomputable def n148 : SheetTree := SheetTree.splitY (2918929771875467754733568) n149 n156
noncomputable def n130 : SheetTree := SheetTree.splitX (1500301365630908397256704) n131 n148
noncomputable def n100 : SheetTree := SheetTree.splitY (2918920548503430899957760) n101 n130
noncomputable def n0 : SheetTree := SheetTree.splitX (1500292142258871542480896) n1 n100

noncomputable def tr : SheetTree := n0

theorem tr_box : tr.checkBox xLo xHi yLo yHi = true := by decide +kernel

theorem n6_s : checkSeamsFuel n6 (1500273695514797832929280) (1500278307200816260317184) (2918902101759357190406144) (2918906713445375617794048) = true := seamsFuel_leaf _ _ _ _ _
theorem n6_a : AllLeaves (fun T => checkTileG R1 T = true) n6 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t0_ok
theorem n8_s : checkSeamsFuel n8 (1500273695514797832929280) (1500276001357807046623232) (2918906713445375617794048) (2918911325131394045181952) = true := seamsFuel_leaf _ _ _ _ _
theorem n8_a : AllLeaves (fun T => checkTileG R1 T = true) n8 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t1_ok
theorem n9_s : checkSeamsFuel n9 (1500276001357807046623232) (1500278307200816260317184) (2918906713445375617794048) (2918911325131394045181952) = true := seamsFuel_leaf _ _ _ _ _
theorem n9_a : AllLeaves (fun T => checkTileG R1 T = true) n9 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t2_ok
theorem n7_st : checkSeamStripXFuel (n8.rightEdge.length + n9.leftEdge.length + 1) n8.rightEdge n9.leftEdge (2918906713445375617794048) (2918911325131394045181952) = true := by decide +kernel
theorem n7_s : checkSeamsFuel n7 (1500273695514797832929280) (1500278307200816260317184) (2918906713445375617794048) (2918911325131394045181952) = true := seamsFuel_splitX n8_s n9_s n7_st
theorem n7_a : AllLeaves (fun T => checkTileG R1 T = true) n7 := And.intro n8_a n9_a
theorem n5_st : checkSeamStripYFuel (n6.topEdge.length + n7.botEdge.length + 1) n6.topEdge n7.botEdge (1500273695514797832929280) (1500278307200816260317184) = true := by decide +kernel
theorem n5_s : checkSeamsFuel n5 (1500273695514797832929280) (1500278307200816260317184) (2918902101759357190406144) (2918911325131394045181952) = true := seamsFuel_splitY n6_s n7_s n5_st
theorem n5_a : AllLeaves (fun T => checkTileG R1 T = true) n5 := And.intro n6_a n7_a
theorem n11_s : checkSeamsFuel n11 (1500278307200816260317184) (1500282918886834687705088) (2918902101759357190406144) (2918906713445375617794048) = true := seamsFuel_leaf _ _ _ _ _
theorem n11_a : AllLeaves (fun T => checkTileG R1 T = true) n11 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t3_ok
theorem n12_s : checkSeamsFuel n12 (1500278307200816260317184) (1500282918886834687705088) (2918906713445375617794048) (2918911325131394045181952) = true := seamsFuel_leaf _ _ _ _ _
theorem n12_a : AllLeaves (fun T => checkTileG R1 T = true) n12 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t4_ok
theorem n10_st : checkSeamStripYFuel (n11.topEdge.length + n12.botEdge.length + 1) n11.topEdge n12.botEdge (1500278307200816260317184) (1500282918886834687705088) = true := by decide +kernel
theorem n10_s : checkSeamsFuel n10 (1500278307200816260317184) (1500282918886834687705088) (2918902101759357190406144) (2918911325131394045181952) = true := seamsFuel_splitY n11_s n12_s n10_st
theorem n10_a : AllLeaves (fun T => checkTileG R1 T = true) n10 := And.intro n11_a n12_a
theorem n4_st : checkSeamStripXFuel (n5.rightEdge.length + n10.leftEdge.length + 1) n5.rightEdge n10.leftEdge (2918902101759357190406144) (2918911325131394045181952) = true := by decide +kernel
theorem n4_s : checkSeamsFuel n4 (1500273695514797832929280) (1500282918886834687705088) (2918902101759357190406144) (2918911325131394045181952) = true := seamsFuel_splitX n5_s n10_s n4_st
theorem n4_a : AllLeaves (fun T => checkTileG R1 T = true) n4 := And.intro n5_a n10_a
theorem n16_s : checkSeamsFuel n16 (1500273695514797832929280) (1500276001357807046623232) (2918911325131394045181952) (2918915936817412472569856) = true := seamsFuel_leaf _ _ _ _ _
theorem n16_a : AllLeaves (fun T => checkTileG R1 T = true) n16 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t5_ok
theorem n17_s : checkSeamsFuel n17 (1500276001357807046623232) (1500278307200816260317184) (2918911325131394045181952) (2918915936817412472569856) = true := seamsFuel_leaf _ _ _ _ _
theorem n17_a : AllLeaves (fun T => checkTileG R1 T = true) n17 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t6_ok
theorem n15_st : checkSeamStripXFuel (n16.rightEdge.length + n17.leftEdge.length + 1) n16.rightEdge n17.leftEdge (2918911325131394045181952) (2918915936817412472569856) = true := by decide +kernel
theorem n15_s : checkSeamsFuel n15 (1500273695514797832929280) (1500278307200816260317184) (2918911325131394045181952) (2918915936817412472569856) = true := seamsFuel_splitX n16_s n17_s n15_st
theorem n15_a : AllLeaves (fun T => checkTileG R1 T = true) n15 := And.intro n16_a n17_a
theorem n19_s : checkSeamsFuel n19 (1500273695514797832929280) (1500276001357807046623232) (2918915936817412472569856) (2918920548503430899957760) = true := seamsFuel_leaf _ _ _ _ _
theorem n19_a : AllLeaves (fun T => checkTileG R1 T = true) n19 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t7_ok
theorem n20_s : checkSeamsFuel n20 (1500276001357807046623232) (1500278307200816260317184) (2918915936817412472569856) (2918920548503430899957760) = true := seamsFuel_leaf _ _ _ _ _
theorem n20_a : AllLeaves (fun T => checkTileG R1 T = true) n20 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t8_ok
theorem n18_st : checkSeamStripXFuel (n19.rightEdge.length + n20.leftEdge.length + 1) n19.rightEdge n20.leftEdge (2918915936817412472569856) (2918920548503430899957760) = true := by decide +kernel
theorem n18_s : checkSeamsFuel n18 (1500273695514797832929280) (1500278307200816260317184) (2918915936817412472569856) (2918920548503430899957760) = true := seamsFuel_splitX n19_s n20_s n18_st
theorem n18_a : AllLeaves (fun T => checkTileG R1 T = true) n18 := And.intro n19_a n20_a
theorem n14_st : checkSeamStripYFuel (n15.topEdge.length + n18.botEdge.length + 1) n15.topEdge n18.botEdge (1500273695514797832929280) (1500278307200816260317184) = true := by decide +kernel
theorem n14_s : checkSeamsFuel n14 (1500273695514797832929280) (1500278307200816260317184) (2918911325131394045181952) (2918920548503430899957760) = true := seamsFuel_splitY n15_s n18_s n14_st
theorem n14_a : AllLeaves (fun T => checkTileG R1 T = true) n14 := And.intro n15_a n18_a
theorem n22_s : checkSeamsFuel n22 (1500278307200816260317184) (1500282918886834687705088) (2918911325131394045181952) (2918915936817412472569856) = true := seamsFuel_leaf _ _ _ _ _
theorem n22_a : AllLeaves (fun T => checkTileG R1 T = true) n22 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t9_ok
theorem n24_s : checkSeamsFuel n24 (1500278307200816260317184) (1500280613043825474011136) (2918915936817412472569856) (2918920548503430899957760) = true := seamsFuel_leaf _ _ _ _ _
theorem n24_a : AllLeaves (fun T => checkTileG R1 T = true) n24 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t10_ok
theorem n25_s : checkSeamsFuel n25 (1500280613043825474011136) (1500282918886834687705088) (2918915936817412472569856) (2918920548503430899957760) = true := seamsFuel_leaf _ _ _ _ _
theorem n25_a : AllLeaves (fun T => checkTileG R1 T = true) n25 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t11_ok
theorem n23_st : checkSeamStripXFuel (n24.rightEdge.length + n25.leftEdge.length + 1) n24.rightEdge n25.leftEdge (2918915936817412472569856) (2918920548503430899957760) = true := by decide +kernel
theorem n23_s : checkSeamsFuel n23 (1500278307200816260317184) (1500282918886834687705088) (2918915936817412472569856) (2918920548503430899957760) = true := seamsFuel_splitX n24_s n25_s n23_st
theorem n23_a : AllLeaves (fun T => checkTileG R1 T = true) n23 := And.intro n24_a n25_a
theorem n21_st : checkSeamStripYFuel (n22.topEdge.length + n23.botEdge.length + 1) n22.topEdge n23.botEdge (1500278307200816260317184) (1500282918886834687705088) = true := by decide +kernel
theorem n21_s : checkSeamsFuel n21 (1500278307200816260317184) (1500282918886834687705088) (2918911325131394045181952) (2918920548503430899957760) = true := seamsFuel_splitY n22_s n23_s n21_st
theorem n21_a : AllLeaves (fun T => checkTileG R1 T = true) n21 := And.intro n22_a n23_a
theorem n13_st : checkSeamStripXFuel (n14.rightEdge.length + n21.leftEdge.length + 1) n14.rightEdge n21.leftEdge (2918911325131394045181952) (2918920548503430899957760) = true := by decide +kernel
theorem n13_s : checkSeamsFuel n13 (1500273695514797832929280) (1500282918886834687705088) (2918911325131394045181952) (2918920548503430899957760) = true := seamsFuel_splitX n14_s n21_s n13_st
theorem n13_a : AllLeaves (fun T => checkTileG R1 T = true) n13 := And.intro n14_a n21_a
theorem n3_st : checkSeamStripYFuel (n4.topEdge.length + n13.botEdge.length + 1) n4.topEdge n13.botEdge (1500273695514797832929280) (1500282918886834687705088) = true := by decide +kernel
theorem n3_s : checkSeamsFuel n3 (1500273695514797832929280) (1500282918886834687705088) (2918902101759357190406144) (2918920548503430899957760) = true := seamsFuel_splitY n4_s n13_s n3_st
theorem n3_a : AllLeaves (fun T => checkTileG R1 T = true) n3 := And.intro n4_a n13_a
theorem n29_s : checkSeamsFuel n29 (1500282918886834687705088) (1500287530572853115092992) (2918902101759357190406144) (2918906713445375617794048) = true := seamsFuel_leaf _ _ _ _ _
theorem n29_a : AllLeaves (fun T => checkTileG R1 T = true) n29 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t12_ok
theorem n30_s : checkSeamsFuel n30 (1500282918886834687705088) (1500287530572853115092992) (2918906713445375617794048) (2918911325131394045181952) = true := seamsFuel_leaf _ _ _ _ _
theorem n30_a : AllLeaves (fun T => checkTileG R1 T = true) n30 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t13_ok
theorem n28_st : checkSeamStripYFuel (n29.topEdge.length + n30.botEdge.length + 1) n29.topEdge n30.botEdge (1500282918886834687705088) (1500287530572853115092992) = true := by decide +kernel
theorem n28_s : checkSeamsFuel n28 (1500282918886834687705088) (1500287530572853115092992) (2918902101759357190406144) (2918911325131394045181952) = true := seamsFuel_splitY n29_s n30_s n28_st
theorem n28_a : AllLeaves (fun T => checkTileG R1 T = true) n28 := And.intro n29_a n30_a
theorem n32_s : checkSeamsFuel n32 (1500287530572853115092992) (1500292142258871542480896) (2918902101759357190406144) (2918906713445375617794048) = true := seamsFuel_leaf _ _ _ _ _
theorem n32_a : AllLeaves (fun T => checkTileG R1 T = true) n32 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t14_ok
theorem n33_s : checkSeamsFuel n33 (1500287530572853115092992) (1500292142258871542480896) (2918906713445375617794048) (2918911325131394045181952) = true := seamsFuel_leaf _ _ _ _ _
theorem n33_a : AllLeaves (fun T => checkTileG R1 T = true) n33 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t15_ok
theorem n31_st : checkSeamStripYFuel (n32.topEdge.length + n33.botEdge.length + 1) n32.topEdge n33.botEdge (1500287530572853115092992) (1500292142258871542480896) = true := by decide +kernel
theorem n31_s : checkSeamsFuel n31 (1500287530572853115092992) (1500292142258871542480896) (2918902101759357190406144) (2918911325131394045181952) = true := seamsFuel_splitY n32_s n33_s n31_st
theorem n31_a : AllLeaves (fun T => checkTileG R1 T = true) n31 := And.intro n32_a n33_a
theorem n27_st : checkSeamStripXFuel (n28.rightEdge.length + n31.leftEdge.length + 1) n28.rightEdge n31.leftEdge (2918902101759357190406144) (2918911325131394045181952) = true := by decide +kernel
theorem n27_s : checkSeamsFuel n27 (1500282918886834687705088) (1500292142258871542480896) (2918902101759357190406144) (2918911325131394045181952) = true := seamsFuel_splitX n28_s n31_s n27_st
theorem n27_a : AllLeaves (fun T => checkTileG R1 T = true) n27 := And.intro n28_a n31_a
theorem n36_s : checkSeamsFuel n36 (1500282918886834687705088) (1500287530572853115092992) (2918911325131394045181952) (2918915936817412472569856) = true := seamsFuel_leaf _ _ _ _ _
theorem n36_a : AllLeaves (fun T => checkTileG R1 T = true) n36 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t16_ok
theorem n37_s : checkSeamsFuel n37 (1500282918886834687705088) (1500287530572853115092992) (2918915936817412472569856) (2918920548503430899957760) = true := seamsFuel_leaf _ _ _ _ _
theorem n37_a : AllLeaves (fun T => checkTileG R1 T = true) n37 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t17_ok
theorem n35_st : checkSeamStripYFuel (n36.topEdge.length + n37.botEdge.length + 1) n36.topEdge n37.botEdge (1500282918886834687705088) (1500287530572853115092992) = true := by decide +kernel
theorem n35_s : checkSeamsFuel n35 (1500282918886834687705088) (1500287530572853115092992) (2918911325131394045181952) (2918920548503430899957760) = true := seamsFuel_splitY n36_s n37_s n35_st
theorem n35_a : AllLeaves (fun T => checkTileG R1 T = true) n35 := And.intro n36_a n37_a
theorem n39_s : checkSeamsFuel n39 (1500287530572853115092992) (1500292142258871542480896) (2918911325131394045181952) (2918915936817412472569856) = true := seamsFuel_leaf _ _ _ _ _
theorem n39_a : AllLeaves (fun T => checkTileG R1 T = true) n39 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t18_ok
theorem n40_s : checkSeamsFuel n40 (1500287530572853115092992) (1500292142258871542480896) (2918915936817412472569856) (2918920548503430899957760) = true := seamsFuel_leaf _ _ _ _ _
theorem n40_a : AllLeaves (fun T => checkTileG R1 T = true) n40 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t19_ok
theorem n38_st : checkSeamStripYFuel (n39.topEdge.length + n40.botEdge.length + 1) n39.topEdge n40.botEdge (1500287530572853115092992) (1500292142258871542480896) = true := by decide +kernel
theorem n38_s : checkSeamsFuel n38 (1500287530572853115092992) (1500292142258871542480896) (2918911325131394045181952) (2918920548503430899957760) = true := seamsFuel_splitY n39_s n40_s n38_st
theorem n38_a : AllLeaves (fun T => checkTileG R1 T = true) n38 := And.intro n39_a n40_a
theorem n34_st : checkSeamStripXFuel (n35.rightEdge.length + n38.leftEdge.length + 1) n35.rightEdge n38.leftEdge (2918911325131394045181952) (2918920548503430899957760) = true := by decide +kernel
theorem n34_s : checkSeamsFuel n34 (1500282918886834687705088) (1500292142258871542480896) (2918911325131394045181952) (2918920548503430899957760) = true := seamsFuel_splitX n35_s n38_s n34_st
theorem n34_a : AllLeaves (fun T => checkTileG R1 T = true) n34 := And.intro n35_a n38_a
theorem n26_st : checkSeamStripYFuel (n27.topEdge.length + n34.botEdge.length + 1) n27.topEdge n34.botEdge (1500282918886834687705088) (1500292142258871542480896) = true := by decide +kernel
theorem n26_s : checkSeamsFuel n26 (1500282918886834687705088) (1500292142258871542480896) (2918902101759357190406144) (2918920548503430899957760) = true := seamsFuel_splitY n27_s n34_s n26_st
theorem n26_a : AllLeaves (fun T => checkTileG R1 T = true) n26 := And.intro n27_a n34_a
theorem n2_st : checkSeamStripXFuel (n3.rightEdge.length + n26.leftEdge.length + 1) n3.rightEdge n26.leftEdge (2918902101759357190406144) (2918920548503430899957760) = true := by decide +kernel
theorem n2_s : checkSeamsFuel n2 (1500273695514797832929280) (1500292142258871542480896) (2918902101759357190406144) (2918920548503430899957760) = true := seamsFuel_splitX n3_s n26_s n2_st
theorem n2_a : AllLeaves (fun T => checkTileG R1 T = true) n2 := And.intro n3_a n26_a
theorem n46_s : checkSeamsFuel n46 (1500273695514797832929280) (1500276001357807046623232) (2918920548503430899957760) (2918925160189449327345664) = true := seamsFuel_leaf _ _ _ _ _
theorem n46_a : AllLeaves (fun T => checkTileG R1 T = true) n46 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t20_ok
theorem n47_s : checkSeamsFuel n47 (1500276001357807046623232) (1500278307200816260317184) (2918920548503430899957760) (2918925160189449327345664) = true := seamsFuel_leaf _ _ _ _ _
theorem n47_a : AllLeaves (fun T => checkTileG R1 T = true) n47 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t21_ok
theorem n45_st : checkSeamStripXFuel (n46.rightEdge.length + n47.leftEdge.length + 1) n46.rightEdge n47.leftEdge (2918920548503430899957760) (2918925160189449327345664) = true := by decide +kernel
theorem n45_s : checkSeamsFuel n45 (1500273695514797832929280) (1500278307200816260317184) (2918920548503430899957760) (2918925160189449327345664) = true := seamsFuel_splitX n46_s n47_s n45_st
theorem n45_a : AllLeaves (fun T => checkTileG R1 T = true) n45 := And.intro n46_a n47_a
theorem n49_s : checkSeamsFuel n49 (1500273695514797832929280) (1500276001357807046623232) (2918925160189449327345664) (2918929771875467754733568) = true := seamsFuel_leaf _ _ _ _ _
theorem n49_a : AllLeaves (fun T => checkTileG R1 T = true) n49 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t22_ok
theorem n50_s : checkSeamsFuel n50 (1500276001357807046623232) (1500278307200816260317184) (2918925160189449327345664) (2918929771875467754733568) = true := seamsFuel_leaf _ _ _ _ _
theorem n50_a : AllLeaves (fun T => checkTileG R1 T = true) n50 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t23_ok
theorem n48_st : checkSeamStripXFuel (n49.rightEdge.length + n50.leftEdge.length + 1) n49.rightEdge n50.leftEdge (2918925160189449327345664) (2918929771875467754733568) = true := by decide +kernel
theorem n48_s : checkSeamsFuel n48 (1500273695514797832929280) (1500278307200816260317184) (2918925160189449327345664) (2918929771875467754733568) = true := seamsFuel_splitX n49_s n50_s n48_st
theorem n48_a : AllLeaves (fun T => checkTileG R1 T = true) n48 := And.intro n49_a n50_a
theorem n44_st : checkSeamStripYFuel (n45.topEdge.length + n48.botEdge.length + 1) n45.topEdge n48.botEdge (1500273695514797832929280) (1500278307200816260317184) = true := by decide +kernel
theorem n44_s : checkSeamsFuel n44 (1500273695514797832929280) (1500278307200816260317184) (2918920548503430899957760) (2918929771875467754733568) = true := seamsFuel_splitY n45_s n48_s n44_st
theorem n44_a : AllLeaves (fun T => checkTileG R1 T = true) n44 := And.intro n45_a n48_a
theorem n53_s : checkSeamsFuel n53 (1500278307200816260317184) (1500280613043825474011136) (2918920548503430899957760) (2918925160189449327345664) = true := seamsFuel_leaf _ _ _ _ _
theorem n53_a : AllLeaves (fun T => checkTileG R1 T = true) n53 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t24_ok
theorem n54_s : checkSeamsFuel n54 (1500280613043825474011136) (1500282918886834687705088) (2918920548503430899957760) (2918925160189449327345664) = true := seamsFuel_leaf _ _ _ _ _
theorem n54_a : AllLeaves (fun T => checkTileG R1 T = true) n54 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t25_ok
theorem n52_st : checkSeamStripXFuel (n53.rightEdge.length + n54.leftEdge.length + 1) n53.rightEdge n54.leftEdge (2918920548503430899957760) (2918925160189449327345664) = true := by decide +kernel
theorem n52_s : checkSeamsFuel n52 (1500278307200816260317184) (1500282918886834687705088) (2918920548503430899957760) (2918925160189449327345664) = true := seamsFuel_splitX n53_s n54_s n52_st
theorem n52_a : AllLeaves (fun T => checkTileG R1 T = true) n52 := And.intro n53_a n54_a
theorem n56_s : checkSeamsFuel n56 (1500278307200816260317184) (1500280613043825474011136) (2918925160189449327345664) (2918929771875467754733568) = true := seamsFuel_leaf _ _ _ _ _
theorem n56_a : AllLeaves (fun T => checkTileG R1 T = true) n56 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t26_ok
theorem n57_s : checkSeamsFuel n57 (1500280613043825474011136) (1500282918886834687705088) (2918925160189449327345664) (2918929771875467754733568) = true := seamsFuel_leaf _ _ _ _ _
theorem n57_a : AllLeaves (fun T => checkTileG R1 T = true) n57 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t27_ok
theorem n55_st : checkSeamStripXFuel (n56.rightEdge.length + n57.leftEdge.length + 1) n56.rightEdge n57.leftEdge (2918925160189449327345664) (2918929771875467754733568) = true := by decide +kernel
theorem n55_s : checkSeamsFuel n55 (1500278307200816260317184) (1500282918886834687705088) (2918925160189449327345664) (2918929771875467754733568) = true := seamsFuel_splitX n56_s n57_s n55_st
theorem n55_a : AllLeaves (fun T => checkTileG R1 T = true) n55 := And.intro n56_a n57_a
theorem n51_st : checkSeamStripYFuel (n52.topEdge.length + n55.botEdge.length + 1) n52.topEdge n55.botEdge (1500278307200816260317184) (1500282918886834687705088) = true := by decide +kernel
theorem n51_s : checkSeamsFuel n51 (1500278307200816260317184) (1500282918886834687705088) (2918920548503430899957760) (2918929771875467754733568) = true := seamsFuel_splitY n52_s n55_s n51_st
theorem n51_a : AllLeaves (fun T => checkTileG R1 T = true) n51 := And.intro n52_a n55_a
theorem n43_st : checkSeamStripXFuel (n44.rightEdge.length + n51.leftEdge.length + 1) n44.rightEdge n51.leftEdge (2918920548503430899957760) (2918929771875467754733568) = true := by decide +kernel
theorem n43_s : checkSeamsFuel n43 (1500273695514797832929280) (1500282918886834687705088) (2918920548503430899957760) (2918929771875467754733568) = true := seamsFuel_splitX n44_s n51_s n43_st
theorem n43_a : AllLeaves (fun T => checkTileG R1 T = true) n43 := And.intro n44_a n51_a
theorem n61_s : checkSeamsFuel n61 (1500273695514797832929280) (1500276001357807046623232) (2918929771875467754733568) (2918934383561486182121472) = true := seamsFuel_leaf _ _ _ _ _
theorem n61_a : AllLeaves (fun T => checkTileG R1 T = true) n61 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t28_ok
theorem n62_s : checkSeamsFuel n62 (1500276001357807046623232) (1500278307200816260317184) (2918929771875467754733568) (2918934383561486182121472) = true := seamsFuel_leaf _ _ _ _ _
theorem n62_a : AllLeaves (fun T => checkTileG R1 T = true) n62 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t29_ok
theorem n60_st : checkSeamStripXFuel (n61.rightEdge.length + n62.leftEdge.length + 1) n61.rightEdge n62.leftEdge (2918929771875467754733568) (2918934383561486182121472) = true := by decide +kernel
theorem n60_s : checkSeamsFuel n60 (1500273695514797832929280) (1500278307200816260317184) (2918929771875467754733568) (2918934383561486182121472) = true := seamsFuel_splitX n61_s n62_s n60_st
theorem n60_a : AllLeaves (fun T => checkTileG R1 T = true) n60 := And.intro n61_a n62_a
theorem n64_s : checkSeamsFuel n64 (1500273695514797832929280) (1500276001357807046623232) (2918934383561486182121472) (2918938995247504609509376) = true := seamsFuel_leaf _ _ _ _ _
theorem n64_a : AllLeaves (fun T => checkTileG R1 T = true) n64 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t30_ok
theorem n65_s : checkSeamsFuel n65 (1500276001357807046623232) (1500278307200816260317184) (2918934383561486182121472) (2918938995247504609509376) = true := seamsFuel_leaf _ _ _ _ _
theorem n65_a : AllLeaves (fun T => checkTileG R1 T = true) n65 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t31_ok
theorem n63_st : checkSeamStripXFuel (n64.rightEdge.length + n65.leftEdge.length + 1) n64.rightEdge n65.leftEdge (2918934383561486182121472) (2918938995247504609509376) = true := by decide +kernel
theorem n63_s : checkSeamsFuel n63 (1500273695514797832929280) (1500278307200816260317184) (2918934383561486182121472) (2918938995247504609509376) = true := seamsFuel_splitX n64_s n65_s n63_st
theorem n63_a : AllLeaves (fun T => checkTileG R1 T = true) n63 := And.intro n64_a n65_a
theorem n59_st : checkSeamStripYFuel (n60.topEdge.length + n63.botEdge.length + 1) n60.topEdge n63.botEdge (1500273695514797832929280) (1500278307200816260317184) = true := by decide +kernel
theorem n59_s : checkSeamsFuel n59 (1500273695514797832929280) (1500278307200816260317184) (2918929771875467754733568) (2918938995247504609509376) = true := seamsFuel_splitY n60_s n63_s n59_st
theorem n59_a : AllLeaves (fun T => checkTileG R1 T = true) n59 := And.intro n60_a n63_a
theorem n68_s : checkSeamsFuel n68 (1500278307200816260317184) (1500280613043825474011136) (2918929771875467754733568) (2918934383561486182121472) = true := seamsFuel_leaf _ _ _ _ _
theorem n68_a : AllLeaves (fun T => checkTileG R1 T = true) n68 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t32_ok
theorem n69_s : checkSeamsFuel n69 (1500280613043825474011136) (1500282918886834687705088) (2918929771875467754733568) (2918934383561486182121472) = true := seamsFuel_leaf _ _ _ _ _
theorem n69_a : AllLeaves (fun T => checkTileG R1 T = true) n69 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t33_ok
theorem n67_st : checkSeamStripXFuel (n68.rightEdge.length + n69.leftEdge.length + 1) n68.rightEdge n69.leftEdge (2918929771875467754733568) (2918934383561486182121472) = true := by decide +kernel
theorem n67_s : checkSeamsFuel n67 (1500278307200816260317184) (1500282918886834687705088) (2918929771875467754733568) (2918934383561486182121472) = true := seamsFuel_splitX n68_s n69_s n67_st
theorem n67_a : AllLeaves (fun T => checkTileG R1 T = true) n67 := And.intro n68_a n69_a
theorem n71_s : checkSeamsFuel n71 (1500278307200816260317184) (1500280613043825474011136) (2918934383561486182121472) (2918938995247504609509376) = true := seamsFuel_leaf _ _ _ _ _
theorem n71_a : AllLeaves (fun T => checkTileG R1 T = true) n71 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t34_ok
theorem n72_s : checkSeamsFuel n72 (1500280613043825474011136) (1500282918886834687705088) (2918934383561486182121472) (2918938995247504609509376) = true := seamsFuel_leaf _ _ _ _ _
theorem n72_a : AllLeaves (fun T => checkTileG R1 T = true) n72 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t35_ok
theorem n70_st : checkSeamStripXFuel (n71.rightEdge.length + n72.leftEdge.length + 1) n71.rightEdge n72.leftEdge (2918934383561486182121472) (2918938995247504609509376) = true := by decide +kernel
theorem n70_s : checkSeamsFuel n70 (1500278307200816260317184) (1500282918886834687705088) (2918934383561486182121472) (2918938995247504609509376) = true := seamsFuel_splitX n71_s n72_s n70_st
theorem n70_a : AllLeaves (fun T => checkTileG R1 T = true) n70 := And.intro n71_a n72_a
theorem n66_st : checkSeamStripYFuel (n67.topEdge.length + n70.botEdge.length + 1) n67.topEdge n70.botEdge (1500278307200816260317184) (1500282918886834687705088) = true := by decide +kernel
theorem n66_s : checkSeamsFuel n66 (1500278307200816260317184) (1500282918886834687705088) (2918929771875467754733568) (2918938995247504609509376) = true := seamsFuel_splitY n67_s n70_s n66_st
theorem n66_a : AllLeaves (fun T => checkTileG R1 T = true) n66 := And.intro n67_a n70_a
theorem n58_st : checkSeamStripXFuel (n59.rightEdge.length + n66.leftEdge.length + 1) n59.rightEdge n66.leftEdge (2918929771875467754733568) (2918938995247504609509376) = true := by decide +kernel
theorem n58_s : checkSeamsFuel n58 (1500273695514797832929280) (1500282918886834687705088) (2918929771875467754733568) (2918938995247504609509376) = true := seamsFuel_splitX n59_s n66_s n58_st
theorem n58_a : AllLeaves (fun T => checkTileG R1 T = true) n58 := And.intro n59_a n66_a
theorem n42_st : checkSeamStripYFuel (n43.topEdge.length + n58.botEdge.length + 1) n43.topEdge n58.botEdge (1500273695514797832929280) (1500282918886834687705088) = true := by decide +kernel
theorem n42_s : checkSeamsFuel n42 (1500273695514797832929280) (1500282918886834687705088) (2918920548503430899957760) (2918938995247504609509376) = true := seamsFuel_splitY n43_s n58_s n42_st
theorem n42_a : AllLeaves (fun T => checkTileG R1 T = true) n42 := And.intro n43_a n58_a
theorem n77_s : checkSeamsFuel n77 (1500282918886834687705088) (1500285224729843901399040) (2918920548503430899957760) (2918925160189449327345664) = true := seamsFuel_leaf _ _ _ _ _
theorem n77_a : AllLeaves (fun T => checkTileG R1 T = true) n77 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t36_ok
theorem n78_s : checkSeamsFuel n78 (1500285224729843901399040) (1500287530572853115092992) (2918920548503430899957760) (2918925160189449327345664) = true := seamsFuel_leaf _ _ _ _ _
theorem n78_a : AllLeaves (fun T => checkTileG R1 T = true) n78 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t37_ok
theorem n76_st : checkSeamStripXFuel (n77.rightEdge.length + n78.leftEdge.length + 1) n77.rightEdge n78.leftEdge (2918920548503430899957760) (2918925160189449327345664) = true := by decide +kernel
theorem n76_s : checkSeamsFuel n76 (1500282918886834687705088) (1500287530572853115092992) (2918920548503430899957760) (2918925160189449327345664) = true := seamsFuel_splitX n77_s n78_s n76_st
theorem n76_a : AllLeaves (fun T => checkTileG R1 T = true) n76 := And.intro n77_a n78_a
theorem n80_s : checkSeamsFuel n80 (1500282918886834687705088) (1500285224729843901399040) (2918925160189449327345664) (2918929771875467754733568) = true := seamsFuel_leaf _ _ _ _ _
theorem n80_a : AllLeaves (fun T => checkTileG R1 T = true) n80 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t38_ok
theorem n81_s : checkSeamsFuel n81 (1500285224729843901399040) (1500287530572853115092992) (2918925160189449327345664) (2918929771875467754733568) = true := seamsFuel_leaf _ _ _ _ _
theorem n81_a : AllLeaves (fun T => checkTileG R1 T = true) n81 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t39_ok
theorem n79_st : checkSeamStripXFuel (n80.rightEdge.length + n81.leftEdge.length + 1) n80.rightEdge n81.leftEdge (2918925160189449327345664) (2918929771875467754733568) = true := by decide +kernel
theorem n79_s : checkSeamsFuel n79 (1500282918886834687705088) (1500287530572853115092992) (2918925160189449327345664) (2918929771875467754733568) = true := seamsFuel_splitX n80_s n81_s n79_st
theorem n79_a : AllLeaves (fun T => checkTileG R1 T = true) n79 := And.intro n80_a n81_a
theorem n75_st : checkSeamStripYFuel (n76.topEdge.length + n79.botEdge.length + 1) n76.topEdge n79.botEdge (1500282918886834687705088) (1500287530572853115092992) = true := by decide +kernel
theorem n75_s : checkSeamsFuel n75 (1500282918886834687705088) (1500287530572853115092992) (2918920548503430899957760) (2918929771875467754733568) = true := seamsFuel_splitY n76_s n79_s n75_st
theorem n75_a : AllLeaves (fun T => checkTileG R1 T = true) n75 := And.intro n76_a n79_a
theorem n83_s : checkSeamsFuel n83 (1500287530572853115092992) (1500292142258871542480896) (2918920548503430899957760) (2918925160189449327345664) = true := seamsFuel_leaf _ _ _ _ _
theorem n83_a : AllLeaves (fun T => checkTileG R1 T = true) n83 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t40_ok
theorem n84_s : checkSeamsFuel n84 (1500287530572853115092992) (1500292142258871542480896) (2918925160189449327345664) (2918929771875467754733568) = true := seamsFuel_leaf _ _ _ _ _
theorem n84_a : AllLeaves (fun T => checkTileG R1 T = true) n84 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t41_ok
theorem n82_st : checkSeamStripYFuel (n83.topEdge.length + n84.botEdge.length + 1) n83.topEdge n84.botEdge (1500287530572853115092992) (1500292142258871542480896) = true := by decide +kernel
theorem n82_s : checkSeamsFuel n82 (1500287530572853115092992) (1500292142258871542480896) (2918920548503430899957760) (2918929771875467754733568) = true := seamsFuel_splitY n83_s n84_s n82_st
theorem n82_a : AllLeaves (fun T => checkTileG R1 T = true) n82 := And.intro n83_a n84_a
theorem n74_st : checkSeamStripXFuel (n75.rightEdge.length + n82.leftEdge.length + 1) n75.rightEdge n82.leftEdge (2918920548503430899957760) (2918929771875467754733568) = true := by decide +kernel
theorem n74_s : checkSeamsFuel n74 (1500282918886834687705088) (1500292142258871542480896) (2918920548503430899957760) (2918929771875467754733568) = true := seamsFuel_splitX n75_s n82_s n74_st
theorem n74_a : AllLeaves (fun T => checkTileG R1 T = true) n74 := And.intro n75_a n82_a
theorem n88_s : checkSeamsFuel n88 (1500282918886834687705088) (1500285224729843901399040) (2918929771875467754733568) (2918934383561486182121472) = true := seamsFuel_leaf _ _ _ _ _
theorem n88_a : AllLeaves (fun T => checkTileG R1 T = true) n88 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t42_ok
theorem n89_s : checkSeamsFuel n89 (1500285224729843901399040) (1500287530572853115092992) (2918929771875467754733568) (2918934383561486182121472) = true := seamsFuel_leaf _ _ _ _ _
theorem n89_a : AllLeaves (fun T => checkTileG R1 T = true) n89 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t43_ok
theorem n87_st : checkSeamStripXFuel (n88.rightEdge.length + n89.leftEdge.length + 1) n88.rightEdge n89.leftEdge (2918929771875467754733568) (2918934383561486182121472) = true := by decide +kernel
theorem n87_s : checkSeamsFuel n87 (1500282918886834687705088) (1500287530572853115092992) (2918929771875467754733568) (2918934383561486182121472) = true := seamsFuel_splitX n88_s n89_s n87_st
theorem n87_a : AllLeaves (fun T => checkTileG R1 T = true) n87 := And.intro n88_a n89_a
theorem n91_s : checkSeamsFuel n91 (1500282918886834687705088) (1500285224729843901399040) (2918934383561486182121472) (2918938995247504609509376) = true := seamsFuel_leaf _ _ _ _ _
theorem n91_a : AllLeaves (fun T => checkTileG R1 T = true) n91 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t44_ok
theorem n92_s : checkSeamsFuel n92 (1500285224729843901399040) (1500287530572853115092992) (2918934383561486182121472) (2918938995247504609509376) = true := seamsFuel_leaf _ _ _ _ _
theorem n92_a : AllLeaves (fun T => checkTileG R1 T = true) n92 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t45_ok
theorem n90_st : checkSeamStripXFuel (n91.rightEdge.length + n92.leftEdge.length + 1) n91.rightEdge n92.leftEdge (2918934383561486182121472) (2918938995247504609509376) = true := by decide +kernel
theorem n90_s : checkSeamsFuel n90 (1500282918886834687705088) (1500287530572853115092992) (2918934383561486182121472) (2918938995247504609509376) = true := seamsFuel_splitX n91_s n92_s n90_st
theorem n90_a : AllLeaves (fun T => checkTileG R1 T = true) n90 := And.intro n91_a n92_a
theorem n86_st : checkSeamStripYFuel (n87.topEdge.length + n90.botEdge.length + 1) n87.topEdge n90.botEdge (1500282918886834687705088) (1500287530572853115092992) = true := by decide +kernel
theorem n86_s : checkSeamsFuel n86 (1500282918886834687705088) (1500287530572853115092992) (2918929771875467754733568) (2918938995247504609509376) = true := seamsFuel_splitY n87_s n90_s n86_st
theorem n86_a : AllLeaves (fun T => checkTileG R1 T = true) n86 := And.intro n87_a n90_a
theorem n95_s : checkSeamsFuel n95 (1500287530572853115092992) (1500289836415862328786944) (2918929771875467754733568) (2918934383561486182121472) = true := seamsFuel_leaf _ _ _ _ _
theorem n95_a : AllLeaves (fun T => checkTileG R1 T = true) n95 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t46_ok
theorem n96_s : checkSeamsFuel n96 (1500289836415862328786944) (1500292142258871542480896) (2918929771875467754733568) (2918934383561486182121472) = true := seamsFuel_leaf _ _ _ _ _
theorem n96_a : AllLeaves (fun T => checkTileG R1 T = true) n96 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S000.t47_ok
theorem n94_st : checkSeamStripXFuel (n95.rightEdge.length + n96.leftEdge.length + 1) n95.rightEdge n96.leftEdge (2918929771875467754733568) (2918934383561486182121472) = true := by decide +kernel
theorem n94_s : checkSeamsFuel n94 (1500287530572853115092992) (1500292142258871542480896) (2918929771875467754733568) (2918934383561486182121472) = true := seamsFuel_splitX n95_s n96_s n94_st
theorem n94_a : AllLeaves (fun T => checkTileG R1 T = true) n94 := And.intro n95_a n96_a
theorem n98_s : checkSeamsFuel n98 (1500287530572853115092992) (1500289836415862328786944) (2918934383561486182121472) (2918938995247504609509376) = true := seamsFuel_leaf _ _ _ _ _
theorem n98_a : AllLeaves (fun T => checkTileG R1 T = true) n98 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t0_ok
theorem n99_s : checkSeamsFuel n99 (1500289836415862328786944) (1500292142258871542480896) (2918934383561486182121472) (2918938995247504609509376) = true := seamsFuel_leaf _ _ _ _ _
theorem n99_a : AllLeaves (fun T => checkTileG R1 T = true) n99 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t1_ok
theorem n97_st : checkSeamStripXFuel (n98.rightEdge.length + n99.leftEdge.length + 1) n98.rightEdge n99.leftEdge (2918934383561486182121472) (2918938995247504609509376) = true := by decide +kernel
theorem n97_s : checkSeamsFuel n97 (1500287530572853115092992) (1500292142258871542480896) (2918934383561486182121472) (2918938995247504609509376) = true := seamsFuel_splitX n98_s n99_s n97_st
theorem n97_a : AllLeaves (fun T => checkTileG R1 T = true) n97 := And.intro n98_a n99_a
theorem n93_st : checkSeamStripYFuel (n94.topEdge.length + n97.botEdge.length + 1) n94.topEdge n97.botEdge (1500287530572853115092992) (1500292142258871542480896) = true := by decide +kernel
theorem n93_s : checkSeamsFuel n93 (1500287530572853115092992) (1500292142258871542480896) (2918929771875467754733568) (2918938995247504609509376) = true := seamsFuel_splitY n94_s n97_s n93_st
theorem n93_a : AllLeaves (fun T => checkTileG R1 T = true) n93 := And.intro n94_a n97_a
theorem n85_st : checkSeamStripXFuel (n86.rightEdge.length + n93.leftEdge.length + 1) n86.rightEdge n93.leftEdge (2918929771875467754733568) (2918938995247504609509376) = true := by decide +kernel
theorem n85_s : checkSeamsFuel n85 (1500282918886834687705088) (1500292142258871542480896) (2918929771875467754733568) (2918938995247504609509376) = true := seamsFuel_splitX n86_s n93_s n85_st
theorem n85_a : AllLeaves (fun T => checkTileG R1 T = true) n85 := And.intro n86_a n93_a
theorem n73_st : checkSeamStripYFuel (n74.topEdge.length + n85.botEdge.length + 1) n74.topEdge n85.botEdge (1500282918886834687705088) (1500292142258871542480896) = true := by decide +kernel
theorem n73_s : checkSeamsFuel n73 (1500282918886834687705088) (1500292142258871542480896) (2918920548503430899957760) (2918938995247504609509376) = true := seamsFuel_splitY n74_s n85_s n73_st
theorem n73_a : AllLeaves (fun T => checkTileG R1 T = true) n73 := And.intro n74_a n85_a
theorem n41_st : checkSeamStripXFuel (n42.rightEdge.length + n73.leftEdge.length + 1) n42.rightEdge n73.leftEdge (2918920548503430899957760) (2918938995247504609509376) = true := by decide +kernel
theorem n41_s : checkSeamsFuel n41 (1500273695514797832929280) (1500292142258871542480896) (2918920548503430899957760) (2918938995247504609509376) = true := seamsFuel_splitX n42_s n73_s n41_st
theorem n41_a : AllLeaves (fun T => checkTileG R1 T = true) n41 := And.intro n42_a n73_a
theorem n1_st : checkSeamStripYFuel (n2.topEdge.length + n41.botEdge.length + 1) n2.topEdge n41.botEdge (1500273695514797832929280) (1500292142258871542480896) = true := by decide +kernel
theorem n1_s : checkSeamsFuel n1 (1500273695514797832929280) (1500292142258871542480896) (2918902101759357190406144) (2918938995247504609509376) = true := seamsFuel_splitY n2_s n41_s n1_st
theorem n1_a : AllLeaves (fun T => checkTileG R1 T = true) n1 := And.intro n2_a n41_a
theorem n105_s : checkSeamsFuel n105 (1500292142258871542480896) (1500296753944889969868800) (2918902101759357190406144) (2918906713445375617794048) = true := seamsFuel_leaf _ _ _ _ _
theorem n105_a : AllLeaves (fun T => checkTileG R1 T = true) n105 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t2_ok
theorem n106_s : checkSeamsFuel n106 (1500292142258871542480896) (1500296753944889969868800) (2918906713445375617794048) (2918911325131394045181952) = true := seamsFuel_leaf _ _ _ _ _
theorem n106_a : AllLeaves (fun T => checkTileG R1 T = true) n106 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t3_ok
theorem n104_st : checkSeamStripYFuel (n105.topEdge.length + n106.botEdge.length + 1) n105.topEdge n106.botEdge (1500292142258871542480896) (1500296753944889969868800) = true := by decide +kernel
theorem n104_s : checkSeamsFuel n104 (1500292142258871542480896) (1500296753944889969868800) (2918902101759357190406144) (2918911325131394045181952) = true := seamsFuel_splitY n105_s n106_s n104_st
theorem n104_a : AllLeaves (fun T => checkTileG R1 T = true) n104 := And.intro n105_a n106_a
theorem n108_s : checkSeamsFuel n108 (1500296753944889969868800) (1500301365630908397256704) (2918902101759357190406144) (2918906713445375617794048) = true := seamsFuel_leaf _ _ _ _ _
theorem n108_a : AllLeaves (fun T => checkTileG R1 T = true) n108 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t4_ok
theorem n109_s : checkSeamsFuel n109 (1500296753944889969868800) (1500301365630908397256704) (2918906713445375617794048) (2918911325131394045181952) = true := seamsFuel_leaf _ _ _ _ _
theorem n109_a : AllLeaves (fun T => checkTileG R1 T = true) n109 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t5_ok
theorem n107_st : checkSeamStripYFuel (n108.topEdge.length + n109.botEdge.length + 1) n108.topEdge n109.botEdge (1500296753944889969868800) (1500301365630908397256704) = true := by decide +kernel
theorem n107_s : checkSeamsFuel n107 (1500296753944889969868800) (1500301365630908397256704) (2918902101759357190406144) (2918911325131394045181952) = true := seamsFuel_splitY n108_s n109_s n107_st
theorem n107_a : AllLeaves (fun T => checkTileG R1 T = true) n107 := And.intro n108_a n109_a
theorem n103_st : checkSeamStripXFuel (n104.rightEdge.length + n107.leftEdge.length + 1) n104.rightEdge n107.leftEdge (2918902101759357190406144) (2918911325131394045181952) = true := by decide +kernel
theorem n103_s : checkSeamsFuel n103 (1500292142258871542480896) (1500301365630908397256704) (2918902101759357190406144) (2918911325131394045181952) = true := seamsFuel_splitX n104_s n107_s n103_st
theorem n103_a : AllLeaves (fun T => checkTileG R1 T = true) n103 := And.intro n104_a n107_a
theorem n112_s : checkSeamsFuel n112 (1500292142258871542480896) (1500296753944889969868800) (2918911325131394045181952) (2918915936817412472569856) = true := seamsFuel_leaf _ _ _ _ _
theorem n112_a : AllLeaves (fun T => checkTileG R1 T = true) n112 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t6_ok
theorem n113_s : checkSeamsFuel n113 (1500292142258871542480896) (1500296753944889969868800) (2918915936817412472569856) (2918920548503430899957760) = true := seamsFuel_leaf _ _ _ _ _
theorem n113_a : AllLeaves (fun T => checkTileG R1 T = true) n113 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t7_ok
theorem n111_st : checkSeamStripYFuel (n112.topEdge.length + n113.botEdge.length + 1) n112.topEdge n113.botEdge (1500292142258871542480896) (1500296753944889969868800) = true := by decide +kernel
theorem n111_s : checkSeamsFuel n111 (1500292142258871542480896) (1500296753944889969868800) (2918911325131394045181952) (2918920548503430899957760) = true := seamsFuel_splitY n112_s n113_s n111_st
theorem n111_a : AllLeaves (fun T => checkTileG R1 T = true) n111 := And.intro n112_a n113_a
theorem n115_s : checkSeamsFuel n115 (1500296753944889969868800) (1500301365630908397256704) (2918911325131394045181952) (2918915936817412472569856) = true := seamsFuel_leaf _ _ _ _ _
theorem n115_a : AllLeaves (fun T => checkTileG R1 T = true) n115 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t8_ok
theorem n116_s : checkSeamsFuel n116 (1500296753944889969868800) (1500301365630908397256704) (2918915936817412472569856) (2918920548503430899957760) = true := seamsFuel_leaf _ _ _ _ _
theorem n116_a : AllLeaves (fun T => checkTileG R1 T = true) n116 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t9_ok
theorem n114_st : checkSeamStripYFuel (n115.topEdge.length + n116.botEdge.length + 1) n115.topEdge n116.botEdge (1500296753944889969868800) (1500301365630908397256704) = true := by decide +kernel
theorem n114_s : checkSeamsFuel n114 (1500296753944889969868800) (1500301365630908397256704) (2918911325131394045181952) (2918920548503430899957760) = true := seamsFuel_splitY n115_s n116_s n114_st
theorem n114_a : AllLeaves (fun T => checkTileG R1 T = true) n114 := And.intro n115_a n116_a
theorem n110_st : checkSeamStripXFuel (n111.rightEdge.length + n114.leftEdge.length + 1) n111.rightEdge n114.leftEdge (2918911325131394045181952) (2918920548503430899957760) = true := by decide +kernel
theorem n110_s : checkSeamsFuel n110 (1500292142258871542480896) (1500301365630908397256704) (2918911325131394045181952) (2918920548503430899957760) = true := seamsFuel_splitX n111_s n114_s n110_st
theorem n110_a : AllLeaves (fun T => checkTileG R1 T = true) n110 := And.intro n111_a n114_a
theorem n102_st : checkSeamStripYFuel (n103.topEdge.length + n110.botEdge.length + 1) n103.topEdge n110.botEdge (1500292142258871542480896) (1500301365630908397256704) = true := by decide +kernel
theorem n102_s : checkSeamsFuel n102 (1500292142258871542480896) (1500301365630908397256704) (2918902101759357190406144) (2918920548503430899957760) = true := seamsFuel_splitY n103_s n110_s n102_st
theorem n102_a : AllLeaves (fun T => checkTileG R1 T = true) n102 := And.intro n103_a n110_a
theorem n120_s : checkSeamsFuel n120 (1500301365630908397256704) (1500305977316926824644608) (2918902101759357190406144) (2918906713445375617794048) = true := seamsFuel_leaf _ _ _ _ _
theorem n120_a : AllLeaves (fun T => checkTileG R1 T = true) n120 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t10_ok
theorem n121_s : checkSeamsFuel n121 (1500301365630908397256704) (1500305977316926824644608) (2918906713445375617794048) (2918911325131394045181952) = true := seamsFuel_leaf _ _ _ _ _
theorem n121_a : AllLeaves (fun T => checkTileG R1 T = true) n121 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t11_ok
theorem n119_st : checkSeamStripYFuel (n120.topEdge.length + n121.botEdge.length + 1) n120.topEdge n121.botEdge (1500301365630908397256704) (1500305977316926824644608) = true := by decide +kernel
theorem n119_s : checkSeamsFuel n119 (1500301365630908397256704) (1500305977316926824644608) (2918902101759357190406144) (2918911325131394045181952) = true := seamsFuel_splitY n120_s n121_s n119_st
theorem n119_a : AllLeaves (fun T => checkTileG R1 T = true) n119 := And.intro n120_a n121_a
theorem n122_s : checkSeamsFuel n122 (1500305977316926824644608) (1500310589002945252032512) (2918902101759357190406144) (2918911325131394045181952) = true := seamsFuel_leaf _ _ _ _ _
theorem n122_a : AllLeaves (fun T => checkTileG R1 T = true) n122 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t12_ok
theorem n118_st : checkSeamStripXFuel (n119.rightEdge.length + n122.leftEdge.length + 1) n119.rightEdge n122.leftEdge (2918902101759357190406144) (2918911325131394045181952) = true := by decide +kernel
theorem n118_s : checkSeamsFuel n118 (1500301365630908397256704) (1500310589002945252032512) (2918902101759357190406144) (2918911325131394045181952) = true := seamsFuel_splitX n119_s n122_s n118_st
theorem n118_a : AllLeaves (fun T => checkTileG R1 T = true) n118 := And.intro n119_a n122_a
theorem n125_s : checkSeamsFuel n125 (1500301365630908397256704) (1500305977316926824644608) (2918911325131394045181952) (2918915936817412472569856) = true := seamsFuel_leaf _ _ _ _ _
theorem n125_a : AllLeaves (fun T => checkTileG R1 T = true) n125 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t13_ok
theorem n126_s : checkSeamsFuel n126 (1500301365630908397256704) (1500305977316926824644608) (2918915936817412472569856) (2918920548503430899957760) = true := seamsFuel_leaf _ _ _ _ _
theorem n126_a : AllLeaves (fun T => checkTileG R1 T = true) n126 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t14_ok
theorem n124_st : checkSeamStripYFuel (n125.topEdge.length + n126.botEdge.length + 1) n125.topEdge n126.botEdge (1500301365630908397256704) (1500305977316926824644608) = true := by decide +kernel
theorem n124_s : checkSeamsFuel n124 (1500301365630908397256704) (1500305977316926824644608) (2918911325131394045181952) (2918920548503430899957760) = true := seamsFuel_splitY n125_s n126_s n124_st
theorem n124_a : AllLeaves (fun T => checkTileG R1 T = true) n124 := And.intro n125_a n126_a
theorem n128_s : checkSeamsFuel n128 (1500305977316926824644608) (1500310589002945252032512) (2918911325131394045181952) (2918915936817412472569856) = true := seamsFuel_leaf _ _ _ _ _
theorem n128_a : AllLeaves (fun T => checkTileG R1 T = true) n128 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t15_ok
theorem n129_s : checkSeamsFuel n129 (1500305977316926824644608) (1500310589002945252032512) (2918915936817412472569856) (2918920548503430899957760) = true := seamsFuel_leaf _ _ _ _ _
theorem n129_a : AllLeaves (fun T => checkTileG R1 T = true) n129 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t16_ok
theorem n127_st : checkSeamStripYFuel (n128.topEdge.length + n129.botEdge.length + 1) n128.topEdge n129.botEdge (1500305977316926824644608) (1500310589002945252032512) = true := by decide +kernel
theorem n127_s : checkSeamsFuel n127 (1500305977316926824644608) (1500310589002945252032512) (2918911325131394045181952) (2918920548503430899957760) = true := seamsFuel_splitY n128_s n129_s n127_st
theorem n127_a : AllLeaves (fun T => checkTileG R1 T = true) n127 := And.intro n128_a n129_a
theorem n123_st : checkSeamStripXFuel (n124.rightEdge.length + n127.leftEdge.length + 1) n124.rightEdge n127.leftEdge (2918911325131394045181952) (2918920548503430899957760) = true := by decide +kernel
theorem n123_s : checkSeamsFuel n123 (1500301365630908397256704) (1500310589002945252032512) (2918911325131394045181952) (2918920548503430899957760) = true := seamsFuel_splitX n124_s n127_s n123_st
theorem n123_a : AllLeaves (fun T => checkTileG R1 T = true) n123 := And.intro n124_a n127_a
theorem n117_st : checkSeamStripYFuel (n118.topEdge.length + n123.botEdge.length + 1) n118.topEdge n123.botEdge (1500301365630908397256704) (1500310589002945252032512) = true := by decide +kernel
theorem n117_s : checkSeamsFuel n117 (1500301365630908397256704) (1500310589002945252032512) (2918902101759357190406144) (2918920548503430899957760) = true := seamsFuel_splitY n118_s n123_s n117_st
theorem n117_a : AllLeaves (fun T => checkTileG R1 T = true) n117 := And.intro n118_a n123_a
theorem n101_st : checkSeamStripXFuel (n102.rightEdge.length + n117.leftEdge.length + 1) n102.rightEdge n117.leftEdge (2918902101759357190406144) (2918920548503430899957760) = true := by decide +kernel
theorem n101_s : checkSeamsFuel n101 (1500292142258871542480896) (1500310589002945252032512) (2918902101759357190406144) (2918920548503430899957760) = true := seamsFuel_splitX n102_s n117_s n101_st
theorem n101_a : AllLeaves (fun T => checkTileG R1 T = true) n101 := And.intro n102_a n117_a
theorem n134_s : checkSeamsFuel n134 (1500292142258871542480896) (1500296753944889969868800) (2918920548503430899957760) (2918925160189449327345664) = true := seamsFuel_leaf _ _ _ _ _
theorem n134_a : AllLeaves (fun T => checkTileG R1 T = true) n134 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t17_ok
theorem n135_s : checkSeamsFuel n135 (1500292142258871542480896) (1500296753944889969868800) (2918925160189449327345664) (2918929771875467754733568) = true := seamsFuel_leaf _ _ _ _ _
theorem n135_a : AllLeaves (fun T => checkTileG R1 T = true) n135 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t18_ok
theorem n133_st : checkSeamStripYFuel (n134.topEdge.length + n135.botEdge.length + 1) n134.topEdge n135.botEdge (1500292142258871542480896) (1500296753944889969868800) = true := by decide +kernel
theorem n133_s : checkSeamsFuel n133 (1500292142258871542480896) (1500296753944889969868800) (2918920548503430899957760) (2918929771875467754733568) = true := seamsFuel_splitY n134_s n135_s n133_st
theorem n133_a : AllLeaves (fun T => checkTileG R1 T = true) n133 := And.intro n134_a n135_a
theorem n137_s : checkSeamsFuel n137 (1500296753944889969868800) (1500301365630908397256704) (2918920548503430899957760) (2918925160189449327345664) = true := seamsFuel_leaf _ _ _ _ _
theorem n137_a : AllLeaves (fun T => checkTileG R1 T = true) n137 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t19_ok
theorem n138_s : checkSeamsFuel n138 (1500296753944889969868800) (1500301365630908397256704) (2918925160189449327345664) (2918929771875467754733568) = true := seamsFuel_leaf _ _ _ _ _
theorem n138_a : AllLeaves (fun T => checkTileG R1 T = true) n138 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t20_ok
theorem n136_st : checkSeamStripYFuel (n137.topEdge.length + n138.botEdge.length + 1) n137.topEdge n138.botEdge (1500296753944889969868800) (1500301365630908397256704) = true := by decide +kernel
theorem n136_s : checkSeamsFuel n136 (1500296753944889969868800) (1500301365630908397256704) (2918920548503430899957760) (2918929771875467754733568) = true := seamsFuel_splitY n137_s n138_s n136_st
theorem n136_a : AllLeaves (fun T => checkTileG R1 T = true) n136 := And.intro n137_a n138_a
theorem n132_st : checkSeamStripXFuel (n133.rightEdge.length + n136.leftEdge.length + 1) n133.rightEdge n136.leftEdge (2918920548503430899957760) (2918929771875467754733568) = true := by decide +kernel
theorem n132_s : checkSeamsFuel n132 (1500292142258871542480896) (1500301365630908397256704) (2918920548503430899957760) (2918929771875467754733568) = true := seamsFuel_splitX n133_s n136_s n132_st
theorem n132_a : AllLeaves (fun T => checkTileG R1 T = true) n132 := And.intro n133_a n136_a
theorem n141_s : checkSeamsFuel n141 (1500292142258871542480896) (1500296753944889969868800) (2918929771875467754733568) (2918934383561486182121472) = true := seamsFuel_leaf _ _ _ _ _
theorem n141_a : AllLeaves (fun T => checkTileG R1 T = true) n141 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t21_ok
theorem n143_s : checkSeamsFuel n143 (1500292142258871542480896) (1500294448101880756174848) (2918934383561486182121472) (2918938995247504609509376) = true := seamsFuel_leaf _ _ _ _ _
theorem n143_a : AllLeaves (fun T => checkTileG R1 T = true) n143 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t22_ok
theorem n144_s : checkSeamsFuel n144 (1500294448101880756174848) (1500296753944889969868800) (2918934383561486182121472) (2918938995247504609509376) = true := seamsFuel_leaf _ _ _ _ _
theorem n144_a : AllLeaves (fun T => checkTileG R1 T = true) n144 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t23_ok
theorem n142_st : checkSeamStripXFuel (n143.rightEdge.length + n144.leftEdge.length + 1) n143.rightEdge n144.leftEdge (2918934383561486182121472) (2918938995247504609509376) = true := by decide +kernel
theorem n142_s : checkSeamsFuel n142 (1500292142258871542480896) (1500296753944889969868800) (2918934383561486182121472) (2918938995247504609509376) = true := seamsFuel_splitX n143_s n144_s n142_st
theorem n142_a : AllLeaves (fun T => checkTileG R1 T = true) n142 := And.intro n143_a n144_a
theorem n140_st : checkSeamStripYFuel (n141.topEdge.length + n142.botEdge.length + 1) n141.topEdge n142.botEdge (1500292142258871542480896) (1500296753944889969868800) = true := by decide +kernel
theorem n140_s : checkSeamsFuel n140 (1500292142258871542480896) (1500296753944889969868800) (2918929771875467754733568) (2918938995247504609509376) = true := seamsFuel_splitY n141_s n142_s n140_st
theorem n140_a : AllLeaves (fun T => checkTileG R1 T = true) n140 := And.intro n141_a n142_a
theorem n146_s : checkSeamsFuel n146 (1500296753944889969868800) (1500301365630908397256704) (2918929771875467754733568) (2918934383561486182121472) = true := seamsFuel_leaf _ _ _ _ _
theorem n146_a : AllLeaves (fun T => checkTileG R1 T = true) n146 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t24_ok
theorem n147_s : checkSeamsFuel n147 (1500296753944889969868800) (1500301365630908397256704) (2918934383561486182121472) (2918938995247504609509376) = true := seamsFuel_leaf _ _ _ _ _
theorem n147_a : AllLeaves (fun T => checkTileG R1 T = true) n147 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t25_ok
theorem n145_st : checkSeamStripYFuel (n146.topEdge.length + n147.botEdge.length + 1) n146.topEdge n147.botEdge (1500296753944889969868800) (1500301365630908397256704) = true := by decide +kernel
theorem n145_s : checkSeamsFuel n145 (1500296753944889969868800) (1500301365630908397256704) (2918929771875467754733568) (2918938995247504609509376) = true := seamsFuel_splitY n146_s n147_s n145_st
theorem n145_a : AllLeaves (fun T => checkTileG R1 T = true) n145 := And.intro n146_a n147_a
theorem n139_st : checkSeamStripXFuel (n140.rightEdge.length + n145.leftEdge.length + 1) n140.rightEdge n145.leftEdge (2918929771875467754733568) (2918938995247504609509376) = true := by decide +kernel
theorem n139_s : checkSeamsFuel n139 (1500292142258871542480896) (1500301365630908397256704) (2918929771875467754733568) (2918938995247504609509376) = true := seamsFuel_splitX n140_s n145_s n139_st
theorem n139_a : AllLeaves (fun T => checkTileG R1 T = true) n139 := And.intro n140_a n145_a
theorem n131_st : checkSeamStripYFuel (n132.topEdge.length + n139.botEdge.length + 1) n132.topEdge n139.botEdge (1500292142258871542480896) (1500301365630908397256704) = true := by decide +kernel
theorem n131_s : checkSeamsFuel n131 (1500292142258871542480896) (1500301365630908397256704) (2918920548503430899957760) (2918938995247504609509376) = true := seamsFuel_splitY n132_s n139_s n131_st
theorem n131_a : AllLeaves (fun T => checkTileG R1 T = true) n131 := And.intro n132_a n139_a
theorem n151_s : checkSeamsFuel n151 (1500301365630908397256704) (1500305977316926824644608) (2918920548503430899957760) (2918925160189449327345664) = true := seamsFuel_leaf _ _ _ _ _
theorem n151_a : AllLeaves (fun T => checkTileG R1 T = true) n151 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t26_ok
theorem n152_s : checkSeamsFuel n152 (1500301365630908397256704) (1500305977316926824644608) (2918925160189449327345664) (2918929771875467754733568) = true := seamsFuel_leaf _ _ _ _ _
theorem n152_a : AllLeaves (fun T => checkTileG R1 T = true) n152 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t27_ok
theorem n150_st : checkSeamStripYFuel (n151.topEdge.length + n152.botEdge.length + 1) n151.topEdge n152.botEdge (1500301365630908397256704) (1500305977316926824644608) = true := by decide +kernel
theorem n150_s : checkSeamsFuel n150 (1500301365630908397256704) (1500305977316926824644608) (2918920548503430899957760) (2918929771875467754733568) = true := seamsFuel_splitY n151_s n152_s n150_st
theorem n150_a : AllLeaves (fun T => checkTileG R1 T = true) n150 := And.intro n151_a n152_a
theorem n154_s : checkSeamsFuel n154 (1500305977316926824644608) (1500310589002945252032512) (2918920548503430899957760) (2918925160189449327345664) = true := seamsFuel_leaf _ _ _ _ _
theorem n154_a : AllLeaves (fun T => checkTileG R1 T = true) n154 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t28_ok
theorem n155_s : checkSeamsFuel n155 (1500305977316926824644608) (1500310589002945252032512) (2918925160189449327345664) (2918929771875467754733568) = true := seamsFuel_leaf _ _ _ _ _
theorem n155_a : AllLeaves (fun T => checkTileG R1 T = true) n155 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t29_ok
theorem n153_st : checkSeamStripYFuel (n154.topEdge.length + n155.botEdge.length + 1) n154.topEdge n155.botEdge (1500305977316926824644608) (1500310589002945252032512) = true := by decide +kernel
theorem n153_s : checkSeamsFuel n153 (1500305977316926824644608) (1500310589002945252032512) (2918920548503430899957760) (2918929771875467754733568) = true := seamsFuel_splitY n154_s n155_s n153_st
theorem n153_a : AllLeaves (fun T => checkTileG R1 T = true) n153 := And.intro n154_a n155_a
theorem n149_st : checkSeamStripXFuel (n150.rightEdge.length + n153.leftEdge.length + 1) n150.rightEdge n153.leftEdge (2918920548503430899957760) (2918929771875467754733568) = true := by decide +kernel
theorem n149_s : checkSeamsFuel n149 (1500301365630908397256704) (1500310589002945252032512) (2918920548503430899957760) (2918929771875467754733568) = true := seamsFuel_splitX n150_s n153_s n149_st
theorem n149_a : AllLeaves (fun T => checkTileG R1 T = true) n149 := And.intro n150_a n153_a
theorem n158_s : checkSeamsFuel n158 (1500301365630908397256704) (1500305977316926824644608) (2918929771875467754733568) (2918934383561486182121472) = true := seamsFuel_leaf _ _ _ _ _
theorem n158_a : AllLeaves (fun T => checkTileG R1 T = true) n158 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t30_ok
theorem n159_s : checkSeamsFuel n159 (1500301365630908397256704) (1500305977316926824644608) (2918934383561486182121472) (2918938995247504609509376) = true := seamsFuel_leaf _ _ _ _ _
theorem n159_a : AllLeaves (fun T => checkTileG R1 T = true) n159 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t31_ok
theorem n157_st : checkSeamStripYFuel (n158.topEdge.length + n159.botEdge.length + 1) n158.topEdge n159.botEdge (1500301365630908397256704) (1500305977316926824644608) = true := by decide +kernel
theorem n157_s : checkSeamsFuel n157 (1500301365630908397256704) (1500305977316926824644608) (2918929771875467754733568) (2918938995247504609509376) = true := seamsFuel_splitY n158_s n159_s n157_st
theorem n157_a : AllLeaves (fun T => checkTileG R1 T = true) n157 := And.intro n158_a n159_a
theorem n161_s : checkSeamsFuel n161 (1500305977316926824644608) (1500310589002945252032512) (2918929771875467754733568) (2918934383561486182121472) = true := seamsFuel_leaf _ _ _ _ _
theorem n161_a : AllLeaves (fun T => checkTileG R1 T = true) n161 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t32_ok
theorem n162_s : checkSeamsFuel n162 (1500305977316926824644608) (1500310589002945252032512) (2918934383561486182121472) (2918938995247504609509376) = true := seamsFuel_leaf _ _ _ _ _
theorem n162_a : AllLeaves (fun T => checkTileG R1 T = true) n162 := SPS56.L8263g03x02q3q1a211013203t2i0j0.S001.t33_ok
theorem n160_st : checkSeamStripYFuel (n161.topEdge.length + n162.botEdge.length + 1) n161.topEdge n162.botEdge (1500305977316926824644608) (1500310589002945252032512) = true := by decide +kernel
theorem n160_s : checkSeamsFuel n160 (1500305977316926824644608) (1500310589002945252032512) (2918929771875467754733568) (2918938995247504609509376) = true := seamsFuel_splitY n161_s n162_s n160_st
theorem n160_a : AllLeaves (fun T => checkTileG R1 T = true) n160 := And.intro n161_a n162_a
theorem n156_st : checkSeamStripXFuel (n157.rightEdge.length + n160.leftEdge.length + 1) n157.rightEdge n160.leftEdge (2918929771875467754733568) (2918938995247504609509376) = true := by decide +kernel
theorem n156_s : checkSeamsFuel n156 (1500301365630908397256704) (1500310589002945252032512) (2918929771875467754733568) (2918938995247504609509376) = true := seamsFuel_splitX n157_s n160_s n156_st
theorem n156_a : AllLeaves (fun T => checkTileG R1 T = true) n156 := And.intro n157_a n160_a
theorem n148_st : checkSeamStripYFuel (n149.topEdge.length + n156.botEdge.length + 1) n149.topEdge n156.botEdge (1500301365630908397256704) (1500310589002945252032512) = true := by decide +kernel
theorem n148_s : checkSeamsFuel n148 (1500301365630908397256704) (1500310589002945252032512) (2918920548503430899957760) (2918938995247504609509376) = true := seamsFuel_splitY n149_s n156_s n148_st
theorem n148_a : AllLeaves (fun T => checkTileG R1 T = true) n148 := And.intro n149_a n156_a
theorem n130_st : checkSeamStripXFuel (n131.rightEdge.length + n148.leftEdge.length + 1) n131.rightEdge n148.leftEdge (2918920548503430899957760) (2918938995247504609509376) = true := by decide +kernel
theorem n130_s : checkSeamsFuel n130 (1500292142258871542480896) (1500310589002945252032512) (2918920548503430899957760) (2918938995247504609509376) = true := seamsFuel_splitX n131_s n148_s n130_st
theorem n130_a : AllLeaves (fun T => checkTileG R1 T = true) n130 := And.intro n131_a n148_a
theorem n100_st : checkSeamStripYFuel (n101.topEdge.length + n130.botEdge.length + 1) n101.topEdge n130.botEdge (1500292142258871542480896) (1500310589002945252032512) = true := by decide +kernel
theorem n100_s : checkSeamsFuel n100 (1500292142258871542480896) (1500310589002945252032512) (2918902101759357190406144) (2918938995247504609509376) = true := seamsFuel_splitY n101_s n130_s n100_st
theorem n100_a : AllLeaves (fun T => checkTileG R1 T = true) n100 := And.intro n101_a n130_a
theorem n0_st : checkSeamStripXFuel (n1.rightEdge.length + n100.leftEdge.length + 1) n1.rightEdge n100.leftEdge (2918902101759357190406144) (2918938995247504609509376) = true := by decide +kernel
theorem n0_s : checkSeamsFuel n0 (1500273695514797832929280) (1500310589002945252032512) (2918902101759357190406144) (2918938995247504609509376) = true := seamsFuel_splitX n1_s n100_s n0_st
theorem n0_a : AllLeaves (fun T => checkTileG R1 T = true) n0 := And.intro n1_a n100_a

theorem tr_seamsF : checkSeamsFuel tr xLo xHi yLo yHi = true := n0_s
theorem tr_seams : tr.checkSeams xLo xHi yLo yHi = true := checkSeamsFuel_sound tr_seamsF
theorem tr_tiles : forall T, Membership.mem tr.leaves T -> checkTileG R1 T = true :=
  allLeaves_mem tr n0_a

/-- the chart image tube of this sheet is a `ValidTubeIS4` tube on the (sub-)box -/
theorem tube_ok : HpG354L.TubeMasterV1.ValidTubeIS4 xLo xHi yLo yHi (sheetTubeC E1C tr) :=
  sheetTubeC_validTubeIS4 E1C tr_box tr_tiles tr_seams

end SPS56.L8263g03x02q3q1a211013203t2i0j0.Tree

#print axioms SPS56.L8263g03x02q3q1a211013203t2i0j0.Tree.tube_ok

import CTK.E5V1
import CTK.SeamV1
import CTK.SigmaTubeV1
import P2WT10028.Tg15x2xk365.S000
import P2WT10028.Tg15x2xk365.S001

set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false

namespace P2WT10028.Tg15x2xk365.Tree
open HpureTM3ProtoV3 HpureTM3ChainV1 HpureTM5ResV2 HpureTM3CellBridgeV3 CTK.CheckV1 CTK.TubeV1 CTK.LeafV1 CTK.SeamV1 CTK.SigmaTubeV1 CTK.E5V1

noncomputable def xLo : Int := 448624815872616295301120
noncomputable def xHi : Int := 453347182355485940514816
noncomputable def yLo : Int := 538349779047139554361344
noncomputable def yHi : Int := 543072145530009199575040

noncomputable def n4 : SheetTree := SheetTree.leaf P2WT10028.Tg15x2xk365.S000.t0
noncomputable def n5 : SheetTree := SheetTree.leaf P2WT10028.Tg15x2xk365.S000.t1
noncomputable def n3 : SheetTree := SheetTree.splitY (539530370667856965664768) n4 n5
noncomputable def n7 : SheetTree := SheetTree.leaf P2WT10028.Tg15x2xk365.S000.t2
noncomputable def n8 : SheetTree := SheetTree.leaf P2WT10028.Tg15x2xk365.S000.t3
noncomputable def n6 : SheetTree := SheetTree.splitY (539530370667856965664768) n7 n8
noncomputable def n2 : SheetTree := SheetTree.splitX (449805407493333706604544) n3 n6
noncomputable def n10 : SheetTree := SheetTree.leaf P2WT10028.Tg15x2xk365.S000.t4
noncomputable def n11 : SheetTree := SheetTree.leaf P2WT10028.Tg15x2xk365.S000.t5
noncomputable def n9 : SheetTree := SheetTree.splitX (449805407493333706604544) n10 n11
noncomputable def n1 : SheetTree := SheetTree.splitY (540710962288574376968192) n2 n9
noncomputable def n17 : SheetTree := SheetTree.leaf P2WT10028.Tg15x2xk365.S000.t6
noncomputable def n18 : SheetTree := SheetTree.leaf P2WT10028.Tg15x2xk365.S000.t7
noncomputable def n16 : SheetTree := SheetTree.splitX (451576294924409823559680) n17 n18
noncomputable def n19 : SheetTree := SheetTree.leaf P2WT10028.Tg15x2xk365.S000.t8
noncomputable def n15 : SheetTree := SheetTree.splitY (538940074857498260013056) n16 n19
noncomputable def n21 : SheetTree := SheetTree.leaf P2WT10028.Tg15x2xk365.S000.t9
noncomputable def n22 : SheetTree := SheetTree.leaf P2WT10028.Tg15x2xk365.S000.t10
noncomputable def n20 : SheetTree := SheetTree.splitY (540120666478215671316480) n21 n22
noncomputable def n14 : SheetTree := SheetTree.splitY (539530370667856965664768) n15 n20
noncomputable def n27 : SheetTree := SheetTree.leaf P2WT10028.Tg15x2xk365.S000.t11
noncomputable def n28 : SheetTree := SheetTree.leaf P2WT10028.Tg15x2xk365.S000.t12
noncomputable def n26 : SheetTree := SheetTree.splitX (452461738639947882037248) n27 n28
noncomputable def n29 : SheetTree := SheetTree.leaf P2WT10028.Tg15x2xk365.S000.t13
noncomputable def n25 : SheetTree := SheetTree.splitY (538940074857498260013056) n26 n29
noncomputable def n33 : SheetTree := SheetTree.leaf P2WT10028.Tg15x2xk365.S000.t14
noncomputable def n34 : SheetTree := SheetTree.leaf P2WT10028.Tg15x2xk365.S000.t15
noncomputable def n32 : SheetTree := SheetTree.splitY (538644926952318907187200) n33 n34
noncomputable def n36 : SheetTree := SheetTree.leaf P2WT10028.Tg15x2xk365.S000.t16
noncomputable def n37 : SheetTree := SheetTree.leaf P2WT10028.Tg15x2xk365.S000.t17
noncomputable def n35 : SheetTree := SheetTree.splitY (538644926952318907187200) n36 n37
noncomputable def n31 : SheetTree := SheetTree.splitX (453052034450306587688960) n32 n35
noncomputable def n39 : SheetTree := SheetTree.leaf P2WT10028.Tg15x2xk365.S000.t18
noncomputable def n40 : SheetTree := SheetTree.leaf P2WT10028.Tg15x2xk365.S000.t19
noncomputable def n38 : SheetTree := SheetTree.splitY (539235222762677612838912) n39 n40
noncomputable def n30 : SheetTree := SheetTree.splitY (538940074857498260013056) n31 n38
noncomputable def n24 : SheetTree := SheetTree.splitX (452756886545127234863104) n25 n30
noncomputable def n43 : SheetTree := SheetTree.leaf P2WT10028.Tg15x2xk365.S000.t20
noncomputable def n44 : SheetTree := SheetTree.leaf P2WT10028.Tg15x2xk365.S000.t21
noncomputable def n42 : SheetTree := SheetTree.splitY (540120666478215671316480) n43 n44
noncomputable def n46 : SheetTree := SheetTree.leaf P2WT10028.Tg15x2xk365.S000.t22
noncomputable def n47 : SheetTree := SheetTree.leaf P2WT10028.Tg15x2xk365.S000.t23
noncomputable def n45 : SheetTree := SheetTree.splitY (540120666478215671316480) n46 n47
noncomputable def n41 : SheetTree := SheetTree.splitX (452756886545127234863104) n42 n45
noncomputable def n23 : SheetTree := SheetTree.splitY (539530370667856965664768) n24 n41
noncomputable def n13 : SheetTree := SheetTree.splitX (452166590734768529211392) n14 n23
noncomputable def n50 : SheetTree := SheetTree.leaf P2WT10028.Tg15x2xk365.S001.t0
noncomputable def n52 : SheetTree := SheetTree.leaf P2WT10028.Tg15x2xk365.S001.t1
noncomputable def n53 : SheetTree := SheetTree.leaf P2WT10028.Tg15x2xk365.S001.t2
noncomputable def n51 : SheetTree := SheetTree.splitX (452756886545127234863104) n52 n53
noncomputable def n49 : SheetTree := SheetTree.splitX (452166590734768529211392) n50 n51
noncomputable def n55 : SheetTree := SheetTree.leaf P2WT10028.Tg15x2xk365.S001.t3
noncomputable def n56 : SheetTree := SheetTree.leaf P2WT10028.Tg15x2xk365.S001.t4
noncomputable def n54 : SheetTree := SheetTree.splitX (452166590734768529211392) n55 n56
noncomputable def n48 : SheetTree := SheetTree.splitY (541891553909291788271616) n49 n54
noncomputable def n12 : SheetTree := SheetTree.splitY (540710962288574376968192) n13 n48
noncomputable def n0 : SheetTree := SheetTree.splitX (450985999114051117907968) n1 n12

noncomputable def tr : SheetTree := n0

theorem tr_box : tr.checkBox xLo xHi yLo yHi = true := by decide +kernel

theorem n4_s : checkSeamsFuel n4 (448624815872616295301120) (449805407493333706604544) (538349779047139554361344) (539530370667856965664768) = true := seamsFuel_leaf _ _ _ _ _
theorem n4_a : AllLeaves (fun T => checkTileG R5 T = true) n4 := P2WT10028.Tg15x2xk365.S000.t0_ok
theorem n5_s : checkSeamsFuel n5 (448624815872616295301120) (449805407493333706604544) (539530370667856965664768) (540710962288574376968192) = true := seamsFuel_leaf _ _ _ _ _
theorem n5_a : AllLeaves (fun T => checkTileG R5 T = true) n5 := P2WT10028.Tg15x2xk365.S000.t1_ok
theorem n3_st : checkSeamStripYFuel (n4.topEdge.length + n5.botEdge.length + 1) n4.topEdge n5.botEdge (448624815872616295301120) (449805407493333706604544) = true := by decide +kernel
theorem n3_s : checkSeamsFuel n3 (448624815872616295301120) (449805407493333706604544) (538349779047139554361344) (540710962288574376968192) = true := seamsFuel_splitY n4_s n5_s n3_st
theorem n3_a : AllLeaves (fun T => checkTileG R5 T = true) n3 := And.intro n4_a n5_a
theorem n7_s : checkSeamsFuel n7 (449805407493333706604544) (450985999114051117907968) (538349779047139554361344) (539530370667856965664768) = true := seamsFuel_leaf _ _ _ _ _
theorem n7_a : AllLeaves (fun T => checkTileG R5 T = true) n7 := P2WT10028.Tg15x2xk365.S000.t2_ok
theorem n8_s : checkSeamsFuel n8 (449805407493333706604544) (450985999114051117907968) (539530370667856965664768) (540710962288574376968192) = true := seamsFuel_leaf _ _ _ _ _
theorem n8_a : AllLeaves (fun T => checkTileG R5 T = true) n8 := P2WT10028.Tg15x2xk365.S000.t3_ok
theorem n6_st : checkSeamStripYFuel (n7.topEdge.length + n8.botEdge.length + 1) n7.topEdge n8.botEdge (449805407493333706604544) (450985999114051117907968) = true := by decide +kernel
theorem n6_s : checkSeamsFuel n6 (449805407493333706604544) (450985999114051117907968) (538349779047139554361344) (540710962288574376968192) = true := seamsFuel_splitY n7_s n8_s n6_st
theorem n6_a : AllLeaves (fun T => checkTileG R5 T = true) n6 := And.intro n7_a n8_a
theorem n2_st : checkSeamStripXFuel (n3.rightEdge.length + n6.leftEdge.length + 1) n3.rightEdge n6.leftEdge (538349779047139554361344) (540710962288574376968192) = true := by decide +kernel
theorem n2_s : checkSeamsFuel n2 (448624815872616295301120) (450985999114051117907968) (538349779047139554361344) (540710962288574376968192) = true := seamsFuel_splitX n3_s n6_s n2_st
theorem n2_a : AllLeaves (fun T => checkTileG R5 T = true) n2 := And.intro n3_a n6_a
theorem n10_s : checkSeamsFuel n10 (448624815872616295301120) (449805407493333706604544) (540710962288574376968192) (543072145530009199575040) = true := seamsFuel_leaf _ _ _ _ _
theorem n10_a : AllLeaves (fun T => checkTileG R5 T = true) n10 := P2WT10028.Tg15x2xk365.S000.t4_ok
theorem n11_s : checkSeamsFuel n11 (449805407493333706604544) (450985999114051117907968) (540710962288574376968192) (543072145530009199575040) = true := seamsFuel_leaf _ _ _ _ _
theorem n11_a : AllLeaves (fun T => checkTileG R5 T = true) n11 := P2WT10028.Tg15x2xk365.S000.t5_ok
theorem n9_st : checkSeamStripXFuel (n10.rightEdge.length + n11.leftEdge.length + 1) n10.rightEdge n11.leftEdge (540710962288574376968192) (543072145530009199575040) = true := by decide +kernel
theorem n9_s : checkSeamsFuel n9 (448624815872616295301120) (450985999114051117907968) (540710962288574376968192) (543072145530009199575040) = true := seamsFuel_splitX n10_s n11_s n9_st
theorem n9_a : AllLeaves (fun T => checkTileG R5 T = true) n9 := And.intro n10_a n11_a
theorem n1_st : checkSeamStripYFuel (n2.topEdge.length + n9.botEdge.length + 1) n2.topEdge n9.botEdge (448624815872616295301120) (450985999114051117907968) = true := by decide +kernel
theorem n1_s : checkSeamsFuel n1 (448624815872616295301120) (450985999114051117907968) (538349779047139554361344) (543072145530009199575040) = true := seamsFuel_splitY n2_s n9_s n1_st
theorem n1_a : AllLeaves (fun T => checkTileG R5 T = true) n1 := And.intro n2_a n9_a
theorem n17_s : checkSeamsFuel n17 (450985999114051117907968) (451576294924409823559680) (538349779047139554361344) (538940074857498260013056) = true := seamsFuel_leaf _ _ _ _ _
theorem n17_a : AllLeaves (fun T => checkTileG R5 T = true) n17 := P2WT10028.Tg15x2xk365.S000.t6_ok
theorem n18_s : checkSeamsFuel n18 (451576294924409823559680) (452166590734768529211392) (538349779047139554361344) (538940074857498260013056) = true := seamsFuel_leaf _ _ _ _ _
theorem n18_a : AllLeaves (fun T => checkTileG R5 T = true) n18 := P2WT10028.Tg15x2xk365.S000.t7_ok
theorem n16_st : checkSeamStripXFuel (n17.rightEdge.length + n18.leftEdge.length + 1) n17.rightEdge n18.leftEdge (538349779047139554361344) (538940074857498260013056) = true := by decide +kernel
theorem n16_s : checkSeamsFuel n16 (450985999114051117907968) (452166590734768529211392) (538349779047139554361344) (538940074857498260013056) = true := seamsFuel_splitX n17_s n18_s n16_st
theorem n16_a : AllLeaves (fun T => checkTileG R5 T = true) n16 := And.intro n17_a n18_a
theorem n19_s : checkSeamsFuel n19 (450985999114051117907968) (452166590734768529211392) (538940074857498260013056) (539530370667856965664768) = true := seamsFuel_leaf _ _ _ _ _
theorem n19_a : AllLeaves (fun T => checkTileG R5 T = true) n19 := P2WT10028.Tg15x2xk365.S000.t8_ok
theorem n15_st : checkSeamStripYFuel (n16.topEdge.length + n19.botEdge.length + 1) n16.topEdge n19.botEdge (450985999114051117907968) (452166590734768529211392) = true := by decide +kernel
theorem n15_s : checkSeamsFuel n15 (450985999114051117907968) (452166590734768529211392) (538349779047139554361344) (539530370667856965664768) = true := seamsFuel_splitY n16_s n19_s n15_st
theorem n15_a : AllLeaves (fun T => checkTileG R5 T = true) n15 := And.intro n16_a n19_a
theorem n21_s : checkSeamsFuel n21 (450985999114051117907968) (452166590734768529211392) (539530370667856965664768) (540120666478215671316480) = true := seamsFuel_leaf _ _ _ _ _
theorem n21_a : AllLeaves (fun T => checkTileG R5 T = true) n21 := P2WT10028.Tg15x2xk365.S000.t9_ok
theorem n22_s : checkSeamsFuel n22 (450985999114051117907968) (452166590734768529211392) (540120666478215671316480) (540710962288574376968192) = true := seamsFuel_leaf _ _ _ _ _
theorem n22_a : AllLeaves (fun T => checkTileG R5 T = true) n22 := P2WT10028.Tg15x2xk365.S000.t10_ok
theorem n20_st : checkSeamStripYFuel (n21.topEdge.length + n22.botEdge.length + 1) n21.topEdge n22.botEdge (450985999114051117907968) (452166590734768529211392) = true := by decide +kernel
theorem n20_s : checkSeamsFuel n20 (450985999114051117907968) (452166590734768529211392) (539530370667856965664768) (540710962288574376968192) = true := seamsFuel_splitY n21_s n22_s n20_st
theorem n20_a : AllLeaves (fun T => checkTileG R5 T = true) n20 := And.intro n21_a n22_a
theorem n14_st : checkSeamStripYFuel (n15.topEdge.length + n20.botEdge.length + 1) n15.topEdge n20.botEdge (450985999114051117907968) (452166590734768529211392) = true := by decide +kernel
theorem n14_s : checkSeamsFuel n14 (450985999114051117907968) (452166590734768529211392) (538349779047139554361344) (540710962288574376968192) = true := seamsFuel_splitY n15_s n20_s n14_st
theorem n14_a : AllLeaves (fun T => checkTileG R5 T = true) n14 := And.intro n15_a n20_a
theorem n27_s : checkSeamsFuel n27 (452166590734768529211392) (452461738639947882037248) (538349779047139554361344) (538940074857498260013056) = true := seamsFuel_leaf _ _ _ _ _
theorem n27_a : AllLeaves (fun T => checkTileG R5 T = true) n27 := P2WT10028.Tg15x2xk365.S000.t11_ok
theorem n28_s : checkSeamsFuel n28 (452461738639947882037248) (452756886545127234863104) (538349779047139554361344) (538940074857498260013056) = true := seamsFuel_leaf _ _ _ _ _
theorem n28_a : AllLeaves (fun T => checkTileG R5 T = true) n28 := P2WT10028.Tg15x2xk365.S000.t12_ok
theorem n26_st : checkSeamStripXFuel (n27.rightEdge.length + n28.leftEdge.length + 1) n27.rightEdge n28.leftEdge (538349779047139554361344) (538940074857498260013056) = true := by decide +kernel
theorem n26_s : checkSeamsFuel n26 (452166590734768529211392) (452756886545127234863104) (538349779047139554361344) (538940074857498260013056) = true := seamsFuel_splitX n27_s n28_s n26_st
theorem n26_a : AllLeaves (fun T => checkTileG R5 T = true) n26 := And.intro n27_a n28_a
theorem n29_s : checkSeamsFuel n29 (452166590734768529211392) (452756886545127234863104) (538940074857498260013056) (539530370667856965664768) = true := seamsFuel_leaf _ _ _ _ _
theorem n29_a : AllLeaves (fun T => checkTileG R5 T = true) n29 := P2WT10028.Tg15x2xk365.S000.t13_ok
theorem n25_st : checkSeamStripYFuel (n26.topEdge.length + n29.botEdge.length + 1) n26.topEdge n29.botEdge (452166590734768529211392) (452756886545127234863104) = true := by decide +kernel
theorem n25_s : checkSeamsFuel n25 (452166590734768529211392) (452756886545127234863104) (538349779047139554361344) (539530370667856965664768) = true := seamsFuel_splitY n26_s n29_s n25_st
theorem n25_a : AllLeaves (fun T => checkTileG R5 T = true) n25 := And.intro n26_a n29_a
theorem n33_s : checkSeamsFuel n33 (452756886545127234863104) (453052034450306587688960) (538349779047139554361344) (538644926952318907187200) = true := seamsFuel_leaf _ _ _ _ _
theorem n33_a : AllLeaves (fun T => checkTileG R5 T = true) n33 := P2WT10028.Tg15x2xk365.S000.t14_ok
theorem n34_s : checkSeamsFuel n34 (452756886545127234863104) (453052034450306587688960) (538644926952318907187200) (538940074857498260013056) = true := seamsFuel_leaf _ _ _ _ _
theorem n34_a : AllLeaves (fun T => checkTileG R5 T = true) n34 := P2WT10028.Tg15x2xk365.S000.t15_ok
theorem n32_st : checkSeamStripYFuel (n33.topEdge.length + n34.botEdge.length + 1) n33.topEdge n34.botEdge (452756886545127234863104) (453052034450306587688960) = true := by decide +kernel
theorem n32_s : checkSeamsFuel n32 (452756886545127234863104) (453052034450306587688960) (538349779047139554361344) (538940074857498260013056) = true := seamsFuel_splitY n33_s n34_s n32_st
theorem n32_a : AllLeaves (fun T => checkTileG R5 T = true) n32 := And.intro n33_a n34_a
theorem n36_s : checkSeamsFuel n36 (453052034450306587688960) (453347182355485940514816) (538349779047139554361344) (538644926952318907187200) = true := seamsFuel_leaf _ _ _ _ _
theorem n36_a : AllLeaves (fun T => checkTileG R5 T = true) n36 := P2WT10028.Tg15x2xk365.S000.t16_ok
theorem n37_s : checkSeamsFuel n37 (453052034450306587688960) (453347182355485940514816) (538644926952318907187200) (538940074857498260013056) = true := seamsFuel_leaf _ _ _ _ _
theorem n37_a : AllLeaves (fun T => checkTileG R5 T = true) n37 := P2WT10028.Tg15x2xk365.S000.t17_ok
theorem n35_st : checkSeamStripYFuel (n36.topEdge.length + n37.botEdge.length + 1) n36.topEdge n37.botEdge (453052034450306587688960) (453347182355485940514816) = true := by decide +kernel
theorem n35_s : checkSeamsFuel n35 (453052034450306587688960) (453347182355485940514816) (538349779047139554361344) (538940074857498260013056) = true := seamsFuel_splitY n36_s n37_s n35_st
theorem n35_a : AllLeaves (fun T => checkTileG R5 T = true) n35 := And.intro n36_a n37_a
theorem n31_st : checkSeamStripXFuel (n32.rightEdge.length + n35.leftEdge.length + 1) n32.rightEdge n35.leftEdge (538349779047139554361344) (538940074857498260013056) = true := by decide +kernel
theorem n31_s : checkSeamsFuel n31 (452756886545127234863104) (453347182355485940514816) (538349779047139554361344) (538940074857498260013056) = true := seamsFuel_splitX n32_s n35_s n31_st
theorem n31_a : AllLeaves (fun T => checkTileG R5 T = true) n31 := And.intro n32_a n35_a
theorem n39_s : checkSeamsFuel n39 (452756886545127234863104) (453347182355485940514816) (538940074857498260013056) (539235222762677612838912) = true := seamsFuel_leaf _ _ _ _ _
theorem n39_a : AllLeaves (fun T => checkTileG R5 T = true) n39 := P2WT10028.Tg15x2xk365.S000.t18_ok
theorem n40_s : checkSeamsFuel n40 (452756886545127234863104) (453347182355485940514816) (539235222762677612838912) (539530370667856965664768) = true := seamsFuel_leaf _ _ _ _ _
theorem n40_a : AllLeaves (fun T => checkTileG R5 T = true) n40 := P2WT10028.Tg15x2xk365.S000.t19_ok
theorem n38_st : checkSeamStripYFuel (n39.topEdge.length + n40.botEdge.length + 1) n39.topEdge n40.botEdge (452756886545127234863104) (453347182355485940514816) = true := by decide +kernel
theorem n38_s : checkSeamsFuel n38 (452756886545127234863104) (453347182355485940514816) (538940074857498260013056) (539530370667856965664768) = true := seamsFuel_splitY n39_s n40_s n38_st
theorem n38_a : AllLeaves (fun T => checkTileG R5 T = true) n38 := And.intro n39_a n40_a
theorem n30_st : checkSeamStripYFuel (n31.topEdge.length + n38.botEdge.length + 1) n31.topEdge n38.botEdge (452756886545127234863104) (453347182355485940514816) = true := by decide +kernel
theorem n30_s : checkSeamsFuel n30 (452756886545127234863104) (453347182355485940514816) (538349779047139554361344) (539530370667856965664768) = true := seamsFuel_splitY n31_s n38_s n30_st
theorem n30_a : AllLeaves (fun T => checkTileG R5 T = true) n30 := And.intro n31_a n38_a
theorem n24_st : checkSeamStripXFuel (n25.rightEdge.length + n30.leftEdge.length + 1) n25.rightEdge n30.leftEdge (538349779047139554361344) (539530370667856965664768) = true := by decide +kernel
theorem n24_s : checkSeamsFuel n24 (452166590734768529211392) (453347182355485940514816) (538349779047139554361344) (539530370667856965664768) = true := seamsFuel_splitX n25_s n30_s n24_st
theorem n24_a : AllLeaves (fun T => checkTileG R5 T = true) n24 := And.intro n25_a n30_a
theorem n43_s : checkSeamsFuel n43 (452166590734768529211392) (452756886545127234863104) (539530370667856965664768) (540120666478215671316480) = true := seamsFuel_leaf _ _ _ _ _
theorem n43_a : AllLeaves (fun T => checkTileG R5 T = true) n43 := P2WT10028.Tg15x2xk365.S000.t20_ok
theorem n44_s : checkSeamsFuel n44 (452166590734768529211392) (452756886545127234863104) (540120666478215671316480) (540710962288574376968192) = true := seamsFuel_leaf _ _ _ _ _
theorem n44_a : AllLeaves (fun T => checkTileG R5 T = true) n44 := P2WT10028.Tg15x2xk365.S000.t21_ok
theorem n42_st : checkSeamStripYFuel (n43.topEdge.length + n44.botEdge.length + 1) n43.topEdge n44.botEdge (452166590734768529211392) (452756886545127234863104) = true := by decide +kernel
theorem n42_s : checkSeamsFuel n42 (452166590734768529211392) (452756886545127234863104) (539530370667856965664768) (540710962288574376968192) = true := seamsFuel_splitY n43_s n44_s n42_st
theorem n42_a : AllLeaves (fun T => checkTileG R5 T = true) n42 := And.intro n43_a n44_a
theorem n46_s : checkSeamsFuel n46 (452756886545127234863104) (453347182355485940514816) (539530370667856965664768) (540120666478215671316480) = true := seamsFuel_leaf _ _ _ _ _
theorem n46_a : AllLeaves (fun T => checkTileG R5 T = true) n46 := P2WT10028.Tg15x2xk365.S000.t22_ok
theorem n47_s : checkSeamsFuel n47 (452756886545127234863104) (453347182355485940514816) (540120666478215671316480) (540710962288574376968192) = true := seamsFuel_leaf _ _ _ _ _
theorem n47_a : AllLeaves (fun T => checkTileG R5 T = true) n47 := P2WT10028.Tg15x2xk365.S000.t23_ok
theorem n45_st : checkSeamStripYFuel (n46.topEdge.length + n47.botEdge.length + 1) n46.topEdge n47.botEdge (452756886545127234863104) (453347182355485940514816) = true := by decide +kernel
theorem n45_s : checkSeamsFuel n45 (452756886545127234863104) (453347182355485940514816) (539530370667856965664768) (540710962288574376968192) = true := seamsFuel_splitY n46_s n47_s n45_st
theorem n45_a : AllLeaves (fun T => checkTileG R5 T = true) n45 := And.intro n46_a n47_a
theorem n41_st : checkSeamStripXFuel (n42.rightEdge.length + n45.leftEdge.length + 1) n42.rightEdge n45.leftEdge (539530370667856965664768) (540710962288574376968192) = true := by decide +kernel
theorem n41_s : checkSeamsFuel n41 (452166590734768529211392) (453347182355485940514816) (539530370667856965664768) (540710962288574376968192) = true := seamsFuel_splitX n42_s n45_s n41_st
theorem n41_a : AllLeaves (fun T => checkTileG R5 T = true) n41 := And.intro n42_a n45_a
theorem n23_st : checkSeamStripYFuel (n24.topEdge.length + n41.botEdge.length + 1) n24.topEdge n41.botEdge (452166590734768529211392) (453347182355485940514816) = true := by decide +kernel
theorem n23_s : checkSeamsFuel n23 (452166590734768529211392) (453347182355485940514816) (538349779047139554361344) (540710962288574376968192) = true := seamsFuel_splitY n24_s n41_s n23_st
theorem n23_a : AllLeaves (fun T => checkTileG R5 T = true) n23 := And.intro n24_a n41_a
theorem n13_st : checkSeamStripXFuel (n14.rightEdge.length + n23.leftEdge.length + 1) n14.rightEdge n23.leftEdge (538349779047139554361344) (540710962288574376968192) = true := by decide +kernel
theorem n13_s : checkSeamsFuel n13 (450985999114051117907968) (453347182355485940514816) (538349779047139554361344) (540710962288574376968192) = true := seamsFuel_splitX n14_s n23_s n13_st
theorem n13_a : AllLeaves (fun T => checkTileG R5 T = true) n13 := And.intro n14_a n23_a
theorem n50_s : checkSeamsFuel n50 (450985999114051117907968) (452166590734768529211392) (540710962288574376968192) (541891553909291788271616) = true := seamsFuel_leaf _ _ _ _ _
theorem n50_a : AllLeaves (fun T => checkTileG R5 T = true) n50 := P2WT10028.Tg15x2xk365.S001.t0_ok
theorem n52_s : checkSeamsFuel n52 (452166590734768529211392) (452756886545127234863104) (540710962288574376968192) (541891553909291788271616) = true := seamsFuel_leaf _ _ _ _ _
theorem n52_a : AllLeaves (fun T => checkTileG R5 T = true) n52 := P2WT10028.Tg15x2xk365.S001.t1_ok
theorem n53_s : checkSeamsFuel n53 (452756886545127234863104) (453347182355485940514816) (540710962288574376968192) (541891553909291788271616) = true := seamsFuel_leaf _ _ _ _ _
theorem n53_a : AllLeaves (fun T => checkTileG R5 T = true) n53 := P2WT10028.Tg15x2xk365.S001.t2_ok
theorem n51_st : checkSeamStripXFuel (n52.rightEdge.length + n53.leftEdge.length + 1) n52.rightEdge n53.leftEdge (540710962288574376968192) (541891553909291788271616) = true := by decide +kernel
theorem n51_s : checkSeamsFuel n51 (452166590734768529211392) (453347182355485940514816) (540710962288574376968192) (541891553909291788271616) = true := seamsFuel_splitX n52_s n53_s n51_st
theorem n51_a : AllLeaves (fun T => checkTileG R5 T = true) n51 := And.intro n52_a n53_a
theorem n49_st : checkSeamStripXFuel (n50.rightEdge.length + n51.leftEdge.length + 1) n50.rightEdge n51.leftEdge (540710962288574376968192) (541891553909291788271616) = true := by decide +kernel
theorem n49_s : checkSeamsFuel n49 (450985999114051117907968) (453347182355485940514816) (540710962288574376968192) (541891553909291788271616) = true := seamsFuel_splitX n50_s n51_s n49_st
theorem n49_a : AllLeaves (fun T => checkTileG R5 T = true) n49 := And.intro n50_a n51_a
theorem n55_s : checkSeamsFuel n55 (450985999114051117907968) (452166590734768529211392) (541891553909291788271616) (543072145530009199575040) = true := seamsFuel_leaf _ _ _ _ _
theorem n55_a : AllLeaves (fun T => checkTileG R5 T = true) n55 := P2WT10028.Tg15x2xk365.S001.t3_ok
theorem n56_s : checkSeamsFuel n56 (452166590734768529211392) (453347182355485940514816) (541891553909291788271616) (543072145530009199575040) = true := seamsFuel_leaf _ _ _ _ _
theorem n56_a : AllLeaves (fun T => checkTileG R5 T = true) n56 := P2WT10028.Tg15x2xk365.S001.t4_ok
theorem n54_st : checkSeamStripXFuel (n55.rightEdge.length + n56.leftEdge.length + 1) n55.rightEdge n56.leftEdge (541891553909291788271616) (543072145530009199575040) = true := by decide +kernel
theorem n54_s : checkSeamsFuel n54 (450985999114051117907968) (453347182355485940514816) (541891553909291788271616) (543072145530009199575040) = true := seamsFuel_splitX n55_s n56_s n54_st
theorem n54_a : AllLeaves (fun T => checkTileG R5 T = true) n54 := And.intro n55_a n56_a
theorem n48_st : checkSeamStripYFuel (n49.topEdge.length + n54.botEdge.length + 1) n49.topEdge n54.botEdge (450985999114051117907968) (453347182355485940514816) = true := by decide +kernel
theorem n48_s : checkSeamsFuel n48 (450985999114051117907968) (453347182355485940514816) (540710962288574376968192) (543072145530009199575040) = true := seamsFuel_splitY n49_s n54_s n48_st
theorem n48_a : AllLeaves (fun T => checkTileG R5 T = true) n48 := And.intro n49_a n54_a
theorem n12_st : checkSeamStripYFuel (n13.topEdge.length + n48.botEdge.length + 1) n13.topEdge n48.botEdge (450985999114051117907968) (453347182355485940514816) = true := by decide +kernel
theorem n12_s : checkSeamsFuel n12 (450985999114051117907968) (453347182355485940514816) (538349779047139554361344) (543072145530009199575040) = true := seamsFuel_splitY n13_s n48_s n12_st
theorem n12_a : AllLeaves (fun T => checkTileG R5 T = true) n12 := And.intro n13_a n48_a
theorem n0_st : checkSeamStripXFuel (n1.rightEdge.length + n12.leftEdge.length + 1) n1.rightEdge n12.leftEdge (538349779047139554361344) (543072145530009199575040) = true := by decide +kernel
theorem n0_s : checkSeamsFuel n0 (448624815872616295301120) (453347182355485940514816) (538349779047139554361344) (543072145530009199575040) = true := seamsFuel_splitX n1_s n12_s n0_st
theorem n0_a : AllLeaves (fun T => checkTileG R5 T = true) n0 := And.intro n1_a n12_a

theorem tr_seamsF : checkSeamsFuel tr xLo xHi yLo yHi = true := n0_s
theorem tr_seams : tr.checkSeams xLo xHi yLo yHi = true := checkSeamsFuel_sound tr_seamsF
theorem tr_tiles : forall T, Membership.mem tr.leaves T -> checkTileG R5 T = true := allLeaves_mem tr n0_a

theorem tube_ok : HpG354L.TubeMasterV1.ValidTubeIS4 xLo xHi yLo yHi (sheetTubeC CTK.E5V1.E5C tr) := sheetTubeC_validTubeIS4 CTK.E5V1.E5C tr_box tr_tiles tr_seams

end P2WT10028.Tg15x2xk365.Tree

#print axioms P2WT10028.Tg15x2xk365.Tree.tube_ok

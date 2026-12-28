import LCW.B4.Qm10_10_31w
import LCW.V4.Qm10_10_31w_0
import LCW.V4.Qm10_10_31w_1
import LCW.V4.Qm10_10_31w_2
import LCW.V4.Qm10_10_31w_3
import LCW.V4.Qm10_10_31w_4

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-! written by gen_lcw_v7.py (coneBoth2, after stripEx1, rkLFH1 and lean2Desk1, 2026-12-24): cell -10_10_31 of the light chart (count 65_85_31, branch 2), with windows of the count at place B: the cut tree in (Re p, Im p, rho2 / rho3) and its leaves, from its 5 parts -/

namespace LCW.T4.Qm10_10_31w

open LCJ LCW

@[reducible] noncomputable def C : BN := LCW.B4.Qm10_10_31w.C
@[reducible] noncomputable def A : RN := LCW.B4.Qm10_10_31w.A
@[reducible] noncomputable def c : CC := LCW.B4.Qm10_10_31w.c
@[reducible] noncomputable def e : Ends := LCW.B4.Qm10_10_31w.e
@[reducible] noncomputable def R : ℕ := LCW.B4.Qm10_10_31w.R
@[reducible] noncomputable def n0 : ℕ := LCW.B4.Qm10_10_31w.n0
@[reducible] noncomputable def n1 : ℕ := LCW.B4.Qm10_10_31w.n1
@[reducible] noncomputable def G : List (BN × Lo × List ℕ) := LCW.B4.Qm10_10_31w.G
@[reducible] noncomputable def W : List (ℕ × WK) := LCW.B4.Qm10_10_31w.W

theorem st : EZGCP.startB (zbOf C) (cvR A) (R : ℤ) = true := LCW.B4.Qm10_10_31w.st
theorem nu : EZGCP.nuB (zbOf C) (n0 : ℤ) (n1 : ℤ) = true := LCW.B4.Qm10_10_31w.nu
theorem cc : okCC c C (cfR A) e = true := LCW.B4.Qm10_10_31w.cc
theorem hR : (Nat.ble R O1 && Nat.blt O1 A.c) = true := LCW.B4.Qm10_10_31w.hR

theorem idn {n ax m : ℕ} {l r : FT} (h1 : (l.ids.all fun j => Nat.blt j n) = true) (h2 : (r.ids.all fun j => Nat.blt j n) = true) : ((FT.nd ax m l r).ids.all fun j => Nat.blt j n) = true := by
  simp only [FT.ids, List.all_append, h1, h2, Bool.and_self]

noncomputable def N132 : FT := .nd 2 1267650600236275963672950062584 LCW.V4.Qm10_10_31w_4.T133 LCW.V4.Qm10_10_31w_4.T134
theorem c132 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N132 LCW.B4.Qm10_10_31w.b132 = true := covF_nd LCW.V4.Qm10_10_31w_4.cv133 LCW.V4.Qm10_10_31w_4.cv134
theorem i132 : (N132.ids.all fun j => Nat.blt j 1409) = true := idn LCW.V4.Qm10_10_31w_4.ids133 LCW.V4.Qm10_10_31w_4.ids134
noncomputable def N131 : FT := .nd 2 1267650600236358872346474372080 N132 LCW.V4.Qm10_10_31w_4.T135
theorem c131 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N131 LCW.B4.Qm10_10_31w.b131 = true := covF_nd c132 LCW.V4.Qm10_10_31w_4.cv135
theorem i131 : (N131.ids.all fun j => Nat.blt j 1409) = true := idn i132 LCW.V4.Qm10_10_31w_4.ids135
noncomputable def N129 : FT := .nd 1 1267650600234132031934133283455 LCW.V4.Qm10_10_31w_4.T130 N131
theorem c129 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N129 LCW.B4.Qm10_10_31w.b129 = true := covF_nd LCW.V4.Qm10_10_31w_4.cv130 c131
theorem i129 : (N129.ids.all fun j => Nat.blt j 1409) = true := idn LCW.V4.Qm10_10_31w_4.ids130 i131
noncomputable def N128 : FT := .nd 0 1267650600228317960617937986177 N129 LCW.V4.Qm10_10_31w_4.T136
theorem c128 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N128 LCW.B4.Qm10_10_31w.b128 = true := covF_nd c129 LCW.V4.Qm10_10_31w_4.cv136
theorem i128 : (N128.ids.all fun j => Nat.blt j 1409) = true := idn i129 LCW.V4.Qm10_10_31w_4.ids136
noncomputable def N126 : FT := .nd 0 1267650600228232121318395754296 LCW.V4.Qm10_10_31w_4.T127 N128
theorem c126 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N126 LCW.B4.Qm10_10_31w.b126 = true := covF_nd LCW.V4.Qm10_10_31w_4.cv127 c128
theorem i126 : (N126.ids.all fun j => Nat.blt j 1409) = true := idn LCW.V4.Qm10_10_31w_4.ids127 i128
noncomputable def N125 : FT := .nd 2 1267650600236358872383376249360 N126 LCW.V4.Qm10_10_31w_4.T137
theorem c125 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N125 LCW.B4.Qm10_10_31w.b125 = true := covF_nd c126 LCW.V4.Qm10_10_31w_4.cv137
theorem i125 : (N125.ids.all fun j => Nat.blt j 1409) = true := idn i126 LCW.V4.Qm10_10_31w_4.ids137
noncomputable def N124 : FT := .nd 1 1267650600234288111610582299648 N125 LCW.V4.Qm10_10_31w_4.T138
theorem c124 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N124 LCW.B4.Qm10_10_31w.b124 = true := covF_nd c125 LCW.V4.Qm10_10_31w_4.cv138
theorem i124 : (N124.ids.all fun j => Nat.blt j 1409) = true := idn i125 LCW.V4.Qm10_10_31w_4.ids138
noncomputable def N123 : FT := .nd 2 1267650600236524689711978257664 N124 LCW.V4.Qm10_10_31w_4.T139
theorem c123 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N123 LCW.B4.Qm10_10_31w.b123 = true := covF_nd c124 LCW.V4.Qm10_10_31w_4.cv139
theorem i123 : (N123.ids.all fun j => Nat.blt j 1409) = true := idn i124 LCW.V4.Qm10_10_31w_4.ids139
noncomputable def N118 : FT := .nd 0 1267650600228103362304509037344 LCW.V4.Qm10_10_31w_3.T119 LCW.V4.Qm10_10_31w_3.T120
theorem c118 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N118 LCW.B4.Qm10_10_31w.b118 = true := covF_nd LCW.V4.Qm10_10_31w_3.cv119 LCW.V4.Qm10_10_31w_3.cv120
theorem i118 : (N118.ids.all fun j => Nat.blt j 1409) = true := idn LCW.V4.Qm10_10_31w_3.ids119 LCW.V4.Qm10_10_31w_3.ids120
noncomputable def N117 : FT := .nd 1 1267650600234245544412683693920 N118 LCW.V4.Qm10_10_31w_3.T121
theorem c117 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N117 LCW.B4.Qm10_10_31w.b117 = true := covF_nd c118 LCW.V4.Qm10_10_31w_3.cv121
theorem i117 : (N117.ids.all fun j => Nat.blt j 1409) = true := idn i118 LCW.V4.Qm10_10_31w_3.ids121
noncomputable def N116 : FT := .nd 2 1267650600236524689711978257664 N117 LCW.V4.Qm10_10_31w_3.T122
theorem c116 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N116 LCW.B4.Qm10_10_31w.b116 = true := covF_nd c117 LCW.V4.Qm10_10_31w_3.cv122
theorem i116 : (N116.ids.all fun j => Nat.blt j 1409) = true := idn i117 LCW.V4.Qm10_10_31w_3.ids122
noncomputable def N115 : FT := .nd 0 1267650600228146281981956265984 N116 N123
theorem c115 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N115 LCW.B4.Qm10_10_31w.b115 = true := covF_nd c116 c123
theorem i115 : (N115.ids.all fun j => Nat.blt j 1409) = true := idn i116 i123
noncomputable def N114 : FT := .nd 1 1267650600234359056891216935232 N115 LCW.V4.Qm10_10_31w_4.T140
theorem c114 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N114 LCW.B4.Qm10_10_31w.b114 = true := covF_nd c115 LCW.V4.Qm10_10_31w_4.cv140
theorem i114 : (N114.ids.all fun j => Nat.blt j 1409) = true := idn i115 LCW.V4.Qm10_10_31w_4.ids140
noncomputable def N111 : FT := .nd 1 1267650600234359056891216935232 LCW.V4.Qm10_10_31w_3.T112 LCW.V4.Qm10_10_31w_3.T113
theorem c111 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N111 LCW.B4.Qm10_10_31w.b111 = true := covF_nd LCW.V4.Qm10_10_31w_3.cv112 LCW.V4.Qm10_10_31w_3.cv113
theorem i111 : (N111.ids.all fun j => Nat.blt j 1409) = true := idn LCW.V4.Qm10_10_31w_3.ids112 LCW.V4.Qm10_10_31w_3.ids113
noncomputable def N110 : FT := .nd 0 1267650600227974603345965763968 N111 N114
theorem c110 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N110 LCW.B4.Qm10_10_31w.b110 = true := covF_nd c111 c114
theorem i110 : (N110.ids.all fun j => Nat.blt j 1409) = true := idn i111 i114
noncomputable def N105 : FT := .nd 1 1267650600233961763197874052088 LCW.V4.Qm10_10_31w_3.T106 LCW.V4.Qm10_10_31w_3.T107
theorem c105 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N105 LCW.B4.Qm10_10_31w.b105 = true := covF_nd LCW.V4.Qm10_10_31w_3.cv106 LCW.V4.Qm10_10_31w_3.cv107
theorem i105 : (N105.ids.all fun j => Nat.blt j 1409) = true := idn LCW.V4.Qm10_10_31w_3.ids106 LCW.V4.Qm10_10_31w_3.ids107
noncomputable def N103 : FT := .nd 2 1267650600236358872364930751616 LCW.V4.Qm10_10_31w_3.T104 N105
theorem c103 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N103 LCW.B4.Qm10_10_31w.b103 = true := covF_nd LCW.V4.Qm10_10_31w_3.cv104 c105
theorem i103 : (N103.ids.all fun j => Nat.blt j 1409) = true := idn LCW.V4.Qm10_10_31w_3.ids104 i105
noncomputable def N102 : FT := .nd 1 1267650600234018519437145066488 N103 LCW.V4.Qm10_10_31w_3.T108
theorem c102 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N102 LCW.B4.Qm10_10_31w.b102 = true := covF_nd c103 LCW.V4.Qm10_10_31w_3.cv108
theorem i102 : (N102.ids.all fun j => Nat.blt j 1409) = true := idn i103 LCW.V4.Qm10_10_31w_3.ids108
noncomputable def N101 : FT := .nd 2 1267650600236524689730424869904 N102 LCW.V4.Qm10_10_31w_3.T109
theorem c101 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N101 LCW.B4.Qm10_10_31w.b101 = true := covF_nd c102 LCW.V4.Qm10_10_31w_3.cv109
theorem i101 : (N101.ids.all fun j => Nat.blt j 1409) = true := idn i102 LCW.V4.Qm10_10_31w_3.ids109
noncomputable def N97 : FT := .nd 0 1267650600228060442663965340352 LCW.V4.Qm10_10_31w_2.T98 LCW.V4.Qm10_10_31w_2.T99
theorem c97 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N97 LCW.B4.Qm10_10_31w.b97 = true := covF_nd LCW.V4.Qm10_10_31w_2.cv98 LCW.V4.Qm10_10_31w_2.cv99
theorem i97 : (N97.ids.all fun j => Nat.blt j 1409) = true := idn LCW.V4.Qm10_10_31w_2.ids98 LCW.V4.Qm10_10_31w_2.ids99
noncomputable def N96 : FT := .nd 2 1267650600236524689711978257664 N97 LCW.V4.Qm10_10_31w_3.T100
theorem c96 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N96 LCW.B4.Qm10_10_31w.b96 = true := covF_nd c97 LCW.V4.Qm10_10_31w_3.cv100
theorem i96 : (N96.ids.all fun j => Nat.blt j 1409) = true := idn i97 LCW.V4.Qm10_10_31w_3.ids100
noncomputable def N95 : FT := .nd 0 1267650600228146281981956265984 N96 N101
theorem c95 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N95 LCW.B4.Qm10_10_31w.b95 = true := covF_nd c96 c101
theorem i95 : (N95.ids.all fun j => Nat.blt j 1409) = true := idn i96 i101
noncomputable def N91 : FT := .nd 2 1267650600236358872364922100608 LCW.V4.Qm10_10_31w_2.T92 LCW.V4.Qm10_10_31w_2.T93
theorem c91 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N91 LCW.B4.Qm10_10_31w.b91 = true := covF_nd LCW.V4.Qm10_10_31w_2.cv92 LCW.V4.Qm10_10_31w_2.cv93
theorem i91 : (N91.ids.all fun j => Nat.blt j 1409) = true := idn LCW.V4.Qm10_10_31w_2.ids92 LCW.V4.Qm10_10_31w_2.ids93
noncomputable def N89 : FT := .nd 1 1267650600233848250737778424400 LCW.V4.Qm10_10_31w_2.T90 N91
theorem c89 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N89 LCW.B4.Qm10_10_31w.b89 = true := covF_nd LCW.V4.Qm10_10_31w_2.cv90 c91
theorem i89 : (N89.ids.all fun j => Nat.blt j 1409) = true := idn LCW.V4.Qm10_10_31w_2.ids90 i91
noncomputable def N88 : FT := .nd 2 1267650600236524689711978257536 N89 LCW.V4.Qm10_10_31w_2.T94
theorem c88 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N88 LCW.B4.Qm10_10_31w.b88 = true := covF_nd c89 LCW.V4.Qm10_10_31w_2.cv94
theorem i88 : (N88.ids.all fun j => Nat.blt j 1409) = true := idn i89 LCW.V4.Qm10_10_31w_2.ids94
noncomputable def N85 : FT := .nd 2 1267650600236524689711978257664 LCW.V4.Qm10_10_31w_2.T86 LCW.V4.Qm10_10_31w_2.T87
theorem c85 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N85 LCW.B4.Qm10_10_31w.b85 = true := covF_nd LCW.V4.Qm10_10_31w_2.cv86 LCW.V4.Qm10_10_31w_2.cv87
theorem i85 : (N85.ids.all fun j => Nat.blt j 1409) = true := idn LCW.V4.Qm10_10_31w_2.ids86 LCW.V4.Qm10_10_31w_2.ids87
noncomputable def N84 : FT := .nd 1 1267650600233791494498516129632 N85 N88
theorem c84 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N84 LCW.B4.Qm10_10_31w.b84 = true := covF_nd c85 c88
theorem i84 : (N84.ids.all fun j => Nat.blt j 1409) = true := idn i85 i88
noncomputable def N83 : FT := .nd 1 1267650600233905006977058021056 N84 N95
theorem c83 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N83 LCW.B4.Qm10_10_31w.b83 = true := covF_nd c84 c95
theorem i83 : (N83.ids.all fun j => Nat.blt j 1409) = true := idn i84 i95
noncomputable def N81 : FT := .nd 0 1267650600227974603345965763968 LCW.V4.Qm10_10_31w_2.T82 N83
theorem c81 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N81 LCW.B4.Qm10_10_31w.b81 = true := covF_nd LCW.V4.Qm10_10_31w_2.cv82 c83
theorem i81 : (N81.ids.all fun j => Nat.blt j 1409) = true := idn LCW.V4.Qm10_10_31w_2.ids82 i83
noncomputable def N80 : FT := .nd 1 1267650600234132031934133152384 N81 N110
theorem c80 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N80 LCW.B4.Qm10_10_31w.b80 = true := covF_nd c81 c110
theorem i80 : (N80.ids.all fun j => Nat.blt j 1409) = true := idn i81 i110
noncomputable def N69 : FT := .nd 2 1267650600236255236538011285230 LCW.V4.Qm10_10_31w_1.T70 LCW.V4.Qm10_10_31w_1.T71
theorem c69 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N69 LCW.B4.Qm10_10_31w.b69 = true := covF_nd LCW.V4.Qm10_10_31w_1.cv70 LCW.V4.Qm10_10_31w_1.cv71
theorem i69 : (N69.ids.all fun j => Nat.blt j 1409) = true := idn LCW.V4.Qm10_10_31w_1.ids70 LCW.V4.Qm10_10_31w_1.ids71
noncomputable def N67 : FT := .nd 2 1267650600236234509370783066664 LCW.V4.Qm10_10_31w_1.T68 N69
theorem c67 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N67 LCW.B4.Qm10_10_31w.b67 = true := covF_nd LCW.V4.Qm10_10_31w_1.cv68 c69
theorem i67 : (N67.ids.all fun j => Nat.blt j 1409) = true := idn LCW.V4.Qm10_10_31w_1.ids68 i69
noncomputable def N66 : FT := .nd 2 1267650600236275963705239503797 N67 LCW.V4.Qm10_10_31w_1.T72
theorem c66 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N66 LCW.B4.Qm10_10_31w.b66 = true := covF_nd c67 LCW.V4.Qm10_10_31w_1.cv72
theorem i66 : (N66.ids.all fun j => Nat.blt j 1409) = true := idn i67 LCW.V4.Qm10_10_31w_1.ids72
noncomputable def N65 : FT := .nd 2 1267650600236358872374152378062 N66 LCW.V4.Qm10_10_31w_2.T73
theorem c65 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N65 LCW.B4.Qm10_10_31w.b65 = true := covF_nd c66 LCW.V4.Qm10_10_31w_2.cv73
theorem i65 : (N65.ids.all fun j => Nat.blt j 1409) = true := idn i66 LCW.V4.Qm10_10_31w_2.ids73
noncomputable def N63 : FT := .nd 1 1267650600234359056891225585504 LCW.V4.Qm10_10_31w_1.T64 N65
theorem c63 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N63 LCW.B4.Qm10_10_31w.b63 = true := covF_nd LCW.V4.Qm10_10_31w_1.cv64 c65
theorem i63 : (N63.ids.all fun j => Nat.blt j 1409) = true := idn LCW.V4.Qm10_10_31w_1.ids64 i65
noncomputable def N62 : FT := .nd 0 1267650600227287888802038490047 N63 LCW.V4.Qm10_10_31w_2.T74
theorem c62 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N62 LCW.B4.Qm10_10_31w.b62 = true := covF_nd c63 LCW.V4.Qm10_10_31w_2.cv74
theorem i62 : (N62.ids.all fun j => Nat.blt j 1409) = true := idn i63 LCW.V4.Qm10_10_31w_2.ids74
noncomputable def N60 : FT := .nd 0 1267650600227116210166056507584 LCW.V4.Qm10_10_31w_1.T61 N62
theorem c60 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N60 LCW.B4.Qm10_10_31w.b60 = true := covF_nd LCW.V4.Qm10_10_31w_1.cv61 c62
theorem i60 : (N60.ids.all fun j => Nat.blt j 1409) = true := idn LCW.V4.Qm10_10_31w_1.ids61 i62
noncomputable def N58 : FT := .nd 0 1267650600226944531530074787455 LCW.V4.Qm10_10_31w_1.T59 N60
theorem c58 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N58 LCW.B4.Qm10_10_31w.b58 = true := covF_nd LCW.V4.Qm10_10_31w_1.cv59 c60
theorem i58 : (N58.ids.all fun j => Nat.blt j 1409) = true := idn LCW.V4.Qm10_10_31w_1.ids59 i60
noncomputable def N57 : FT := .nd 0 1267650600227287888802046878593 N58 LCW.V4.Qm10_10_31w_2.T75
theorem c57 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N57 LCW.B4.Qm10_10_31w.b57 = true := covF_nd c58 LCW.V4.Qm10_10_31w_2.cv75
theorem i57 : (N57.ids.all fun j => Nat.blt j 1409) = true := idn i58 LCW.V4.Qm10_10_31w_2.ids75
noncomputable def N56 : FT := .nd 2 1267650600236524689711978126593 N57 LCW.V4.Qm10_10_31w_2.T76
theorem c56 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N56 LCW.B4.Qm10_10_31w.b56 = true := covF_nd c57 LCW.V4.Qm10_10_31w_2.cv76
theorem i56 : (N56.ids.all fun j => Nat.blt j 1409) = true := idn i57 LCW.V4.Qm10_10_31w_2.ids76
noncomputable def N54 : FT := .nd 1 1267650600234359056891217066303 LCW.V4.Qm10_10_31w_1.T55 N56
theorem c54 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N54 LCW.B4.Qm10_10_31w.b54 = true := covF_nd LCW.V4.Qm10_10_31w_1.cv55 c56
theorem i54 : (N54.ids.all fun j => Nat.blt j 1409) = true := idn LCW.V4.Qm10_10_31w_1.ids55 i56
noncomputable def N53 : FT := .nd 1 1267650600234586081848309237441 N54 LCW.V4.Qm10_10_31w_2.T77
theorem c53 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N53 LCW.B4.Qm10_10_31w.b53 = true := covF_nd c54 LCW.V4.Qm10_10_31w_2.cv77
theorem i53 : (N53.ids.all fun j => Nat.blt j 1409) = true := idn i54 LCW.V4.Qm10_10_31w_2.ids77
noncomputable def N52 : FT := .nd 2 1267650600236524689711978257664 N53 LCW.V4.Qm10_10_31w_2.T78
theorem c52 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N52 LCW.B4.Qm10_10_31w.b52 = true := covF_nd c53 LCW.V4.Qm10_10_31w_2.cv78
theorem i52 : (N52.ids.all fun j => Nat.blt j 1409) = true := idn i53 LCW.V4.Qm10_10_31w_2.ids78
noncomputable def N50 : FT := .nd 1 1267650600234359056891216935232 LCW.V4.Qm10_10_31w_1.T51 N52
theorem c50 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N50 LCW.B4.Qm10_10_31w.b50 = true := covF_nd LCW.V4.Qm10_10_31w_1.cv51 c52
theorem i50 : (N50.ids.all fun j => Nat.blt j 1409) = true := idn LCW.V4.Qm10_10_31w_1.ids51 i52
noncomputable def N49 : FT := .nd 0 1267650600227287888802047009664 N50 LCW.V4.Qm10_10_31w_2.T79
theorem c49 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N49 LCW.B4.Qm10_10_31w.b49 = true := covF_nd c50 LCW.V4.Qm10_10_31w_2.cv79
theorem i49 : (N49.ids.all fun j => Nat.blt j 1409) = true := idn i50 LCW.V4.Qm10_10_31w_2.ids79
noncomputable def N46 : FT := .nd 0 1267650600227287888802047009664 LCW.V4.Qm10_10_31w_1.T47 LCW.V4.Qm10_10_31w_1.T48
theorem c46 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N46 LCW.B4.Qm10_10_31w.b46 = true := covF_nd LCW.V4.Qm10_10_31w_1.cv47 LCW.V4.Qm10_10_31w_1.cv48
theorem i46 : (N46.ids.all fun j => Nat.blt j 1409) = true := idn LCW.V4.Qm10_10_31w_1.ids47 LCW.V4.Qm10_10_31w_1.ids48
noncomputable def N45 : FT := .nd 1 1267650600234132031934133152384 N46 N49
theorem c45 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N45 LCW.B4.Qm10_10_31w.b45 = true := covF_nd c46 c49
theorem i45 : (N45.ids.all fun j => Nat.blt j 1409) = true := idn i46 i49
noncomputable def N44 : FT := .nd 0 1267650600227631246074010712192 N45 N80
theorem c44 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N44 LCW.B4.Qm10_10_31w.b44 = true := covF_nd c45 c80
theorem i44 : (N44.ids.all fun j => Nat.blt j 1409) = true := idn i45 i80
noncomputable def N42 : FT := .nd 0 1267650600226944531530074656384 LCW.V4.Qm10_10_31w_1.T43 N44
theorem c42 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N42 LCW.B4.Qm10_10_31w.b42 = true := covF_nd LCW.V4.Qm10_10_31w_1.cv43 c44
theorem i42 : (N42.ids.all fun j => Nat.blt j 1409) = true := idn LCW.V4.Qm10_10_31w_1.ids43 i44
noncomputable def N41 : FT := .nd 1 1267650600234586081848309368576 N42 LCW.V4.Qm10_10_31w_4.T141
theorem c41 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N41 LCW.B4.Qm10_10_31w.b41 = true := covF_nd c42 LCW.V4.Qm10_10_31w_4.cv141
theorem i41 : (N41.ids.all fun j => Nat.blt j 1409) = true := idn i42 LCW.V4.Qm10_10_31w_4.ids141
noncomputable def N37 : FT := .nd 0 1267650600228232121299947191616 LCW.V4.Qm10_10_31w_0.T38 LCW.V4.Qm10_10_31w_1.T39
theorem c37 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N37 LCW.B4.Qm10_10_31w.b37 = true := covF_nd LCW.V4.Qm10_10_31w_0.cv38 LCW.V4.Qm10_10_31w_1.cv39
theorem i37 : (N37.ids.all fun j => Nat.blt j 1409) = true := idn LCW.V4.Qm10_10_31w_0.ids38 LCW.V4.Qm10_10_31w_1.ids39
noncomputable def N35 : FT := .nd 0 1267650600228146281981956265984 LCW.V4.Qm10_10_31w_0.T36 N37
theorem c35 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N35 LCW.B4.Qm10_10_31w.b35 = true := covF_nd LCW.V4.Qm10_10_31w_0.cv36 c37
theorem i35 : (N35.ids.all fun j => Nat.blt j 1409) = true := idn LCW.V4.Qm10_10_31w_0.ids36 i37
noncomputable def N34 : FT := .nd 1 1267650600233564469541432346464 N35 LCW.V4.Qm10_10_31w_1.T40
theorem c34 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N34 LCW.B4.Qm10_10_31w.b34 = true := covF_nd c35 LCW.V4.Qm10_10_31w_1.cv40
theorem i34 : (N34.ids.all fun j => Nat.blt j 1409) = true := idn i35 LCW.V4.Qm10_10_31w_1.ids40
noncomputable def N32 : FT := .nd 2 1267650600236524689711978257664 LCW.V4.Qm10_10_31w_0.T33 N34
theorem c32 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N32 LCW.B4.Qm10_10_31w.b32 = true := covF_nd LCW.V4.Qm10_10_31w_0.cv33 c34
theorem i32 : (N32.ids.all fun j => Nat.blt j 1409) = true := idn LCW.V4.Qm10_10_31w_0.ids33 i34
noncomputable def N30 : FT := .nd 1 1267650600233450957062890454720 LCW.V4.Qm10_10_31w_0.T31 N32
theorem c30 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N30 LCW.B4.Qm10_10_31w.b30 = true := covF_nd LCW.V4.Qm10_10_31w_0.cv31 c32
theorem i30 : (N30.ids.all fun j => Nat.blt j 1409) = true := idn LCW.V4.Qm10_10_31w_0.ids31 i32
noncomputable def N28 : FT := .nd 0 1267650600227974603345965763968 LCW.V4.Qm10_10_31w_0.T29 N30
theorem c28 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N28 LCW.B4.Qm10_10_31w.b28 = true := covF_nd LCW.V4.Qm10_10_31w_0.cv29 c30
theorem i28 : (N28.ids.all fun j => Nat.blt j 1409) = true := idn LCW.V4.Qm10_10_31w_0.ids29 i30
noncomputable def N26 : FT := .nd 1 1267650600233223932105806673280 LCW.V4.Qm10_10_31w_0.T27 N28
theorem c26 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N26 LCW.B4.Qm10_10_31w.b26 = true := covF_nd LCW.V4.Qm10_10_31w_0.cv27 c28
theorem i26 : (N26.ids.all fun j => Nat.blt j 1409) = true := idn LCW.V4.Qm10_10_31w_0.ids27 i28
noncomputable def N21 : FT := .nd 2 1267650600236524689711978257664 LCW.V4.Qm10_10_31w_0.T22 LCW.V4.Qm10_10_31w_0.T23
theorem c21 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N21 LCW.B4.Qm10_10_31w.b21 = true := covF_nd LCW.V4.Qm10_10_31w_0.cv22 LCW.V4.Qm10_10_31w_0.cv23
theorem i21 : (N21.ids.all fun j => Nat.blt j 1409) = true := idn LCW.V4.Qm10_10_31w_0.ids22 LCW.V4.Qm10_10_31w_0.ids23
noncomputable def N19 : FT := .nd 0 1267650600227030370848065582176 LCW.V4.Qm10_10_31w_0.T20 N21
theorem c19 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N19 LCW.B4.Qm10_10_31w.b19 = true := covF_nd LCW.V4.Qm10_10_31w_0.cv20 c21
theorem i19 : (N19.ids.all fun j => Nat.blt j 1409) = true := idn LCW.V4.Qm10_10_31w_0.ids20 i21
noncomputable def N18 : FT := .nd 0 1267650600227116210166056507584 N19 LCW.V4.Qm10_10_31w_0.T24
theorem c18 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N18 LCW.B4.Qm10_10_31w.b18 = true := covF_nd c19 LCW.V4.Qm10_10_31w_0.cv24
theorem i18 : (N18.ids.all fun j => Nat.blt j 1409) = true := idn i19 LCW.V4.Qm10_10_31w_0.ids24
noncomputable def N16 : FT := .nd 1 1267650600233450957062881804608 LCW.V4.Qm10_10_31w_0.T17 N18
theorem c16 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N16 LCW.B4.Qm10_10_31w.b16 = true := covF_nd LCW.V4.Qm10_10_31w_0.cv17 c18
theorem i16 : (N16.ids.all fun j => Nat.blt j 1409) = true := idn LCW.V4.Qm10_10_31w_0.ids17 i18
noncomputable def N15 : FT := .nd 0 1267650600227287888802047009664 N16 LCW.V4.Qm10_10_31w_0.T25
theorem c15 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N15 LCW.B4.Qm10_10_31w.b15 = true := covF_nd c16 LCW.V4.Qm10_10_31w_0.cv25
theorem i15 : (N15.ids.all fun j => Nat.blt j 1409) = true := idn i16 LCW.V4.Qm10_10_31w_0.ids25
noncomputable def N13 : FT := .nd 1 1267650600233223932105806673280 LCW.V4.Qm10_10_31w_0.T14 N15
theorem c13 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N13 LCW.B4.Qm10_10_31w.b13 = true := covF_nd LCW.V4.Qm10_10_31w_0.cv14 c15
theorem i13 : (N13.ids.all fun j => Nat.blt j 1409) = true := idn LCW.V4.Qm10_10_31w_0.ids14 i15
noncomputable def N12 : FT := .nd 0 1267650600227631246074010712192 N13 N26
theorem c12 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N12 LCW.B4.Qm10_10_31w.b12 = true := covF_nd c13 c26
theorem i12 : (N12.ids.all fun j => Nat.blt j 1409) = true := idn i13 i26
noncomputable def N9 : FT := .nd 2 1267650600236524689711973899291 LCW.V4.Qm10_10_31w_0.T10 LCW.V4.Qm10_10_31w_0.T11
theorem c9 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N9 LCW.B4.Qm10_10_31w.b9 = true := covF_nd LCW.V4.Qm10_10_31w_0.cv10 LCW.V4.Qm10_10_31w_0.cv11
theorem i9 : (N9.ids.all fun j => Nat.blt j 1409) = true := idn LCW.V4.Qm10_10_31w_0.ids10 LCW.V4.Qm10_10_31w_0.ids11
noncomputable def N7 : FT := .nd 0 1267650600223805383978278473024 LCW.V4.Qm10_10_31w_0.T8 N9
theorem c7 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N7 LCW.B4.Qm10_10_31w.b7 = true := covF_nd LCW.V4.Qm10_10_31w_0.cv8 c9
theorem i7 : (N7.ids.all fun j => Nat.blt j 1409) = true := idn LCW.V4.Qm10_10_31w_0.ids8 i9
noncomputable def N6 : FT := .nd 0 1267650600226944531530074656384 N7 N12
theorem c6 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N6 LCW.B4.Qm10_10_31w.b6 = true := covF_nd c7 c12
theorem i6 : (N6.ids.all fun j => Nat.blt j 1409) = true := idn i7 i12
noncomputable def N4 : FT := .nd 1 1267650600232769882191630457088 LCW.V4.Qm10_10_31w_0.T5 N6
theorem c4 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N4 LCW.B4.Qm10_10_31w.b4 = true := covF_nd LCW.V4.Qm10_10_31w_0.cv5 c6
theorem i4 : (N4.ids.all fun j => Nat.blt j 1409) = true := idn LCW.V4.Qm10_10_31w_0.ids5 i6
noncomputable def N3 : FT := .nd 1 1267650600233677982019974238208 N4 N41
theorem c3 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N3 LCW.B4.Qm10_10_31w.b3 = true := covF_nd c4 c41
theorem i3 : (N3.ids.all fun j => Nat.blt j 1409) = true := idn i4 i41
noncomputable def N1 : FT := .nd 1 1267650600231861782363295327232 LCW.V4.Qm10_10_31w_0.T2 N3
theorem c1 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N1 LCW.B4.Qm10_10_31w.b1 = true := covF_nd LCW.V4.Qm10_10_31w_0.cv2 c3
theorem i1 : (N1.ids.all fun j => Nat.blt j 1409) = true := idn LCW.V4.Qm10_10_31w_0.ids2 i3
noncomputable def N0 : FT := .nd 0 1267650600228317960617938117248 N1 LCW.V4.Qm10_10_31w_4.T142
theorem c0 : covF LCW.B4.Qm10_10_31w.c (fun j => (LCW.B4.Qm10_10_31w.G.getD j g0).1) N0 LCW.B4.Qm10_10_31w.b0 = true := covF_nd c1 LCW.V4.Qm10_10_31w_4.cv142
theorem i0 : (N0.ids.all fun j => Nat.blt j 1409) = true := idn i1 LCW.V4.Qm10_10_31w_4.ids142

noncomputable def T : FT := N0
theorem cv : covF c (fun j => (G.getD j g0).1) T (bst R n0 n1) = true := c0
theorem ids : (T.ids.all fun j => Nat.blt j 1409) = true := i0

end LCW.T4.Qm10_10_31w

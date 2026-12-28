import LCW.T4.Qm10_10_31w
import LCW.D4.Qm10_10_31w
import LCW.S4.Qm10_10_31w_0
import LCW.S4.Qm10_10_31w_1
import LCW.S4.Qm10_10_31w_2
import LCW.S4.Qm10_10_31w_3
import LCW.S4.Qm10_10_31w_4
import LCW.S4.Qm10_10_31w_5
import LCW.S4.Qm10_10_31w_6
import LCW.S4.Qm10_10_31w_7
import LCW.S4.Qm10_10_31w_8
import LCW.S4.Qm10_10_31w_9
import LCW.S4.Qm10_10_31w_10
import LCW.S4.Qm10_10_31w_11
import LCW.S4.Qm10_10_31w_12
import LCW.S4.Qm10_10_31w_13
import LCW.S4.Qm10_10_31w_14
import LCW.S4.Qm10_10_31w_15
import LCW.S4.Qm10_10_31w_16
import LCW.S4.Qm10_10_31w_17
import LCW.S4.Qm10_10_31w_18
import LCW.S4.Qm10_10_31w_19
import LCW.S4.Qm10_10_31w_20
import LCW.S4.Qm10_10_31w_21
import LCW.S4.Qm10_10_31w_22
import LCW.S4.Qm10_10_31w_23

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-! written by gen_lcw_v7.py (coneBoth2, after stripEx1, rkLFH1 and lean2Desk1, 2026-12-24): cell -10_10_31 of the light chart (count 65_85_31, branch 2), with windows of the count at place B: the solutions at every place, from good records -/

namespace LCW.P4.Qm10_10_31w

open LCJ LCW

theorem bun : ∀ j ∈ LCW.T4.Qm10_10_31w.T.ids, LCW.leafV LCW.T4.Qm10_10_31w.C LCW.T4.Qm10_10_31w.G LCW.T4.Qm10_10_31w.W LCW.D4.Qm10_10_31w.L j = true := by
  intro j hj
  have h : j < 1409 := Nat.blt_eq.mp (List.all_eq_true.mp LCW.T4.Qm10_10_31w.ids j hj)
  rcases Nat.lt_or_ge j 60 with k0 | k0
  · exact LCW.S4.Qm10_10_31w_0.bun j (Nat.zero_le _) k0
  rcases Nat.lt_or_ge j 120 with k1 | k1
  · exact LCW.S4.Qm10_10_31w_1.bun j k0 k1
  rcases Nat.lt_or_ge j 180 with k2 | k2
  · exact LCW.S4.Qm10_10_31w_2.bun j k1 k2
  rcases Nat.lt_or_ge j 240 with k3 | k3
  · exact LCW.S4.Qm10_10_31w_3.bun j k2 k3
  rcases Nat.lt_or_ge j 300 with k4 | k4
  · exact LCW.S4.Qm10_10_31w_4.bun j k3 k4
  rcases Nat.lt_or_ge j 360 with k5 | k5
  · exact LCW.S4.Qm10_10_31w_5.bun j k4 k5
  rcases Nat.lt_or_ge j 420 with k6 | k6
  · exact LCW.S4.Qm10_10_31w_6.bun j k5 k6
  rcases Nat.lt_or_ge j 480 with k7 | k7
  · exact LCW.S4.Qm10_10_31w_7.bun j k6 k7
  rcases Nat.lt_or_ge j 540 with k8 | k8
  · exact LCW.S4.Qm10_10_31w_8.bun j k7 k8
  rcases Nat.lt_or_ge j 600 with k9 | k9
  · exact LCW.S4.Qm10_10_31w_9.bun j k8 k9
  rcases Nat.lt_or_ge j 660 with k10 | k10
  · exact LCW.S4.Qm10_10_31w_10.bun j k9 k10
  rcases Nat.lt_or_ge j 720 with k11 | k11
  · exact LCW.S4.Qm10_10_31w_11.bun j k10 k11
  rcases Nat.lt_or_ge j 780 with k12 | k12
  · exact LCW.S4.Qm10_10_31w_12.bun j k11 k12
  rcases Nat.lt_or_ge j 840 with k13 | k13
  · exact LCW.S4.Qm10_10_31w_13.bun j k12 k13
  rcases Nat.lt_or_ge j 900 with k14 | k14
  · exact LCW.S4.Qm10_10_31w_14.bun j k13 k14
  rcases Nat.lt_or_ge j 960 with k15 | k15
  · exact LCW.S4.Qm10_10_31w_15.bun j k14 k15
  rcases Nat.lt_or_ge j 1020 with k16 | k16
  · exact LCW.S4.Qm10_10_31w_16.bun j k15 k16
  rcases Nat.lt_or_ge j 1080 with k17 | k17
  · exact LCW.S4.Qm10_10_31w_17.bun j k16 k17
  rcases Nat.lt_or_ge j 1140 with k18 | k18
  · exact LCW.S4.Qm10_10_31w_18.bun j k17 k18
  rcases Nat.lt_or_ge j 1200 with k19 | k19
  · exact LCW.S4.Qm10_10_31w_19.bun j k18 k19
  rcases Nat.lt_or_ge j 1260 with k20 | k20
  · exact LCW.S4.Qm10_10_31w_20.bun j k19 k20
  rcases Nat.lt_or_ge j 1320 with k21 | k21
  · exact LCW.S4.Qm10_10_31w_21.bun j k20 k21
  rcases Nat.lt_or_ge j 1380 with k22 | k22
  · exact LCW.S4.Qm10_10_31w_22.bun j k21 k22
  exact LCW.S4.Qm10_10_31w_23.bun j k22 h

/-- **the cell -10_10_31**: at every place `a3 = - a2`, or 120 different own solutions (116 on a curve where four are missing), or the window with 108, 112 or 116 of them outside the region -/
theorem pts (KW : KP) (SG : SP) (hg : ∀ l ∈ LCW.D4.Qm10_10_31w.L, ∀ x ∈ l, Good2 KW SG LCW.T4.Qm10_10_31w.C LCW.T4.Qm10_10_31w.A x) : CellPtsW KW SG KRV LCW.T4.Qm10_10_31w.C LCW.T4.Qm10_10_31w.A := by
  intro ρ2 ρ3 s a2 s0 s1 p2 p3 h23 hC ha hQ
  exact cellW LCW.T4.Qm10_10_31w.st LCW.T4.Qm10_10_31w.nu LCW.T4.Qm10_10_31w.cc LCW.T4.Qm10_10_31w.hR LCW.T4.Qm10_10_31w.cv (fun j hj => leafV_sound (bun j hj)) hg s0 s1 p2 p3 h23 hC ha hQ

end LCW.P4.Qm10_10_31w

#print axioms LCW.P4.Qm10_10_31w.pts

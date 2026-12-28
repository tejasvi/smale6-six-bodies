import F2FB.CT.c318_l.mx1.R2_72App_em
import GBQ1E1C.C5.Cell.c318_l
import C143L1.SubCellV1

set_option autoImplicit false
set_option maxRecDepth 100000

/-! # F2FB.CTG.c318_l.mx1.R2_72App_em (f2foldB2h1, gen_reroot_v1.py): the 12 mx1 cluster roots of `F2FB.CT.c318_l.mx1.R2_72App_em` over gbipq1's strip cell `GBQ1E1C.C5.Cell.c318_l`.
The cell box lies inside `F2FB.Cell.c318_l.box` (`C143L1.subB`, by decide +kernel) and `F2FB.ClusterEx3W` is antitone in the cell, so each
`clu<k>` restricts the delivered root's `clu<k>` through `C143L1.mem_of_subB`; set / sep are the delivered root's terms. -/

namespace F2FB.CTG.c318_l.mx1.R2_72App_em

theorem hsub : C143L1.subB GBQ1E1C.C5.Cell.c318_l.box F2FB.Cell.c318_l.box = true := by decide +kernel

theorem clu0 : F2FB.ClusterEx3W (RCLOC.EdgeW.WcCornerP 12) GBQ1E1C.C5.mx1.R2_72App_em.chart.cls GBQ1E1C.C5.mx1.R2_72App_em.chart.brb (WCC1.cellLe GBQ1E1C.C5.Cell.c318_l.box)
    (F2FBL.treeImgCC F2FB.C1.mx1.R2_72App_em.cluChart F2FB.CT.c318_l.mx1.R2_72App_em.cf0 F2FB.CT.c318_l.mx1.R2_72App_em.cb0 F2FB.CT.c318_l.mx1.R2_72App_em.tree0 F2FB.CT.c318_l.mx1.R2_72App_em.Tr0) (F2FBL.SepCC F2FB.CT.c318_l.mx1.R2_72App_em.R0 F2FB.CT.c318_l.mx1.R2_72App_em.R0 GBQ1E1C.C5.mx1.R2_72App_em.chart.qs GBQ1E1C.C5.mx1.R2_72App_em.chart.as) :=
  fun ρ2 ρ3 τ h2 h3 hc hw => F2FB.CT.c318_l.mx1.R2_72App_em.clu0 ρ2 ρ3 τ h2 h3
    (by unfold WCC1.cellLe at hc ⊢; exact C143L1.mem_of_subB _ _ hsub _ _ _ hc) hw

theorem clu1 : F2FB.ClusterEx3W (RCLOC.EdgeW.WcCornerP 12) GBQ1E1C.C5.mx1.R2_72App_em.chart.cls GBQ1E1C.C5.mx1.R2_72App_em.chart.brb (WCC1.cellLe GBQ1E1C.C5.Cell.c318_l.box)
    (F2FBL.treeImgCC F2FB.C1.mx1.R2_72App_em.cluChart F2FB.CT.c318_l.mx1.R2_72App_em.cf1 F2FB.CT.c318_l.mx1.R2_72App_em.cb1 F2FB.CT.c318_l.mx1.R2_72App_em.tree1 F2FB.CT.c318_l.mx1.R2_72App_em.Tr1) (F2FBL.SepCC F2FB.CT.c318_l.mx1.R2_72App_em.R1 F2FB.CT.c318_l.mx1.R2_72App_em.R1 GBQ1E1C.C5.mx1.R2_72App_em.chart.qs GBQ1E1C.C5.mx1.R2_72App_em.chart.as) :=
  fun ρ2 ρ3 τ h2 h3 hc hw => F2FB.CT.c318_l.mx1.R2_72App_em.clu1 ρ2 ρ3 τ h2 h3
    (by unfold WCC1.cellLe at hc ⊢; exact C143L1.mem_of_subB _ _ hsub _ _ _ hc) hw

theorem clu2 : F2FB.ClusterEx3W (RCLOC.EdgeW.WcCornerP 12) GBQ1E1C.C5.mx1.R2_72App_em.chart.cls GBQ1E1C.C5.mx1.R2_72App_em.chart.brb (WCC1.cellLe GBQ1E1C.C5.Cell.c318_l.box)
    (F2FBL.treeImgCC F2FB.C1.mx1.R2_72App_em.cluChart F2FB.CT.c318_l.mx1.R2_72App_em.cf2 F2FB.CT.c318_l.mx1.R2_72App_em.cb2 F2FB.CT.c318_l.mx1.R2_72App_em.tree2 F2FB.CT.c318_l.mx1.R2_72App_em.Tr2) (F2FBL.SepCC F2FB.CT.c318_l.mx1.R2_72App_em.R2 F2FB.CT.c318_l.mx1.R2_72App_em.R2 GBQ1E1C.C5.mx1.R2_72App_em.chart.qs GBQ1E1C.C5.mx1.R2_72App_em.chart.as) :=
  fun ρ2 ρ3 τ h2 h3 hc hw => F2FB.CT.c318_l.mx1.R2_72App_em.clu2 ρ2 ρ3 τ h2 h3
    (by unfold WCC1.cellLe at hc ⊢; exact C143L1.mem_of_subB _ _ hsub _ _ _ hc) hw

theorem clu3 : F2FB.ClusterEx3W (RCLOC.EdgeW.WcCornerP 12) GBQ1E1C.C5.mx1.R2_72App_em.chart.cls GBQ1E1C.C5.mx1.R2_72App_em.chart.brb (WCC1.cellLe GBQ1E1C.C5.Cell.c318_l.box)
    (F2FBL.treeImgCC F2FB.C1.mx1.R2_72App_em.cluChart F2FB.CT.c318_l.mx1.R2_72App_em.cf3 F2FB.CT.c318_l.mx1.R2_72App_em.cb3 F2FB.CT.c318_l.mx1.R2_72App_em.tree3 F2FB.CT.c318_l.mx1.R2_72App_em.Tr3) (F2FBL.SepCC F2FB.CT.c318_l.mx1.R2_72App_em.R3 F2FB.CT.c318_l.mx1.R2_72App_em.R3 GBQ1E1C.C5.mx1.R2_72App_em.chart.qs GBQ1E1C.C5.mx1.R2_72App_em.chart.as) :=
  fun ρ2 ρ3 τ h2 h3 hc hw => F2FB.CT.c318_l.mx1.R2_72App_em.clu3 ρ2 ρ3 τ h2 h3
    (by unfold WCC1.cellLe at hc ⊢; exact C143L1.mem_of_subB _ _ hsub _ _ _ hc) hw

theorem clu4 : F2FB.ClusterEx3W (RCLOC.EdgeW.WcCornerP 12) GBQ1E1C.C5.mx1.R2_72App_em.chart.cls GBQ1E1C.C5.mx1.R2_72App_em.chart.brb (WCC1.cellLe GBQ1E1C.C5.Cell.c318_l.box)
    (F2FBL.treeImgCC F2FB.C1.mx1.R2_72App_em.cluChart F2FB.CT.c318_l.mx1.R2_72App_em.cf4 F2FB.CT.c318_l.mx1.R2_72App_em.cb4 F2FB.CT.c318_l.mx1.R2_72App_em.tree4 F2FB.CT.c318_l.mx1.R2_72App_em.Tr4) (F2FBL.SepCC F2FB.CT.c318_l.mx1.R2_72App_em.R4 F2FB.CT.c318_l.mx1.R2_72App_em.R4 GBQ1E1C.C5.mx1.R2_72App_em.chart.qs GBQ1E1C.C5.mx1.R2_72App_em.chart.as) :=
  fun ρ2 ρ3 τ h2 h3 hc hw => F2FB.CT.c318_l.mx1.R2_72App_em.clu4 ρ2 ρ3 τ h2 h3
    (by unfold WCC1.cellLe at hc ⊢; exact C143L1.mem_of_subB _ _ hsub _ _ _ hc) hw

theorem clu5 : F2FB.ClusterEx3W (RCLOC.EdgeW.WcCornerP 12) GBQ1E1C.C5.mx1.R2_72App_em.chart.cls GBQ1E1C.C5.mx1.R2_72App_em.chart.brb (WCC1.cellLe GBQ1E1C.C5.Cell.c318_l.box)
    (F2FBL.treeImgCC F2FB.C1.mx1.R2_72App_em.cluChart F2FB.CT.c318_l.mx1.R2_72App_em.cf5 F2FB.CT.c318_l.mx1.R2_72App_em.cb5 F2FB.CT.c318_l.mx1.R2_72App_em.tree5 F2FB.CT.c318_l.mx1.R2_72App_em.Tr5) (F2FBL.SepCC F2FB.CT.c318_l.mx1.R2_72App_em.R5 F2FB.CT.c318_l.mx1.R2_72App_em.R5 GBQ1E1C.C5.mx1.R2_72App_em.chart.qs GBQ1E1C.C5.mx1.R2_72App_em.chart.as) :=
  fun ρ2 ρ3 τ h2 h3 hc hw => F2FB.CT.c318_l.mx1.R2_72App_em.clu5 ρ2 ρ3 τ h2 h3
    (by unfold WCC1.cellLe at hc ⊢; exact C143L1.mem_of_subB _ _ hsub _ _ _ hc) hw

theorem clu6 : F2FB.ClusterEx3W (RCLOC.EdgeW.WcCornerP 12) GBQ1E1C.C5.mx1.R2_72App_em.chart.cls GBQ1E1C.C5.mx1.R2_72App_em.chart.brb (WCC1.cellLe GBQ1E1C.C5.Cell.c318_l.box)
    (F2FBL.treeImgCC F2FB.C1.mx1.R2_72App_em.cluChart F2FB.CT.c318_l.mx1.R2_72App_em.cf6 F2FB.CT.c318_l.mx1.R2_72App_em.cb6 F2FB.CT.c318_l.mx1.R2_72App_em.tree6 F2FB.CT.c318_l.mx1.R2_72App_em.Tr6) (F2FBL.SepCC F2FB.CT.c318_l.mx1.R2_72App_em.R6 F2FB.CT.c318_l.mx1.R2_72App_em.R6 GBQ1E1C.C5.mx1.R2_72App_em.chart.qs GBQ1E1C.C5.mx1.R2_72App_em.chart.as) :=
  fun ρ2 ρ3 τ h2 h3 hc hw => F2FB.CT.c318_l.mx1.R2_72App_em.clu6 ρ2 ρ3 τ h2 h3
    (by unfold WCC1.cellLe at hc ⊢; exact C143L1.mem_of_subB _ _ hsub _ _ _ hc) hw

theorem clu7 : F2FB.ClusterEx3W (RCLOC.EdgeW.WcCornerP 12) GBQ1E1C.C5.mx1.R2_72App_em.chart.cls GBQ1E1C.C5.mx1.R2_72App_em.chart.brb (WCC1.cellLe GBQ1E1C.C5.Cell.c318_l.box)
    (F2FBL.treeImgCC F2FB.C1.mx1.R2_72App_em.cluChart F2FB.CT.c318_l.mx1.R2_72App_em.cf7 F2FB.CT.c318_l.mx1.R2_72App_em.cb7 F2FB.CT.c318_l.mx1.R2_72App_em.tree7 F2FB.CT.c318_l.mx1.R2_72App_em.Tr7) (F2FBL.SepCC F2FB.CT.c318_l.mx1.R2_72App_em.R7 F2FB.CT.c318_l.mx1.R2_72App_em.R7 GBQ1E1C.C5.mx1.R2_72App_em.chart.qs GBQ1E1C.C5.mx1.R2_72App_em.chart.as) :=
  fun ρ2 ρ3 τ h2 h3 hc hw => F2FB.CT.c318_l.mx1.R2_72App_em.clu7 ρ2 ρ3 τ h2 h3
    (by unfold WCC1.cellLe at hc ⊢; exact C143L1.mem_of_subB _ _ hsub _ _ _ hc) hw

theorem clu8 : F2FB.ClusterEx3W (RCLOC.EdgeW.WcCornerP 12) GBQ1E1C.C5.mx1.R2_72App_em.chart.cls GBQ1E1C.C5.mx1.R2_72App_em.chart.brb (WCC1.cellLe GBQ1E1C.C5.Cell.c318_l.box)
    (F2FBL.treeImgCC F2FB.C1.mx1.R2_72App_em.cluChart F2FB.CT.c318_l.mx1.R2_72App_em.cf8 F2FB.CT.c318_l.mx1.R2_72App_em.cb8 F2FB.CT.c318_l.mx1.R2_72App_em.tree8 F2FB.CT.c318_l.mx1.R2_72App_em.Tr8) (F2FBL.SepCC F2FB.CT.c318_l.mx1.R2_72App_em.R8 F2FB.CT.c318_l.mx1.R2_72App_em.R8 GBQ1E1C.C5.mx1.R2_72App_em.chart.qs GBQ1E1C.C5.mx1.R2_72App_em.chart.as) :=
  fun ρ2 ρ3 τ h2 h3 hc hw => F2FB.CT.c318_l.mx1.R2_72App_em.clu8 ρ2 ρ3 τ h2 h3
    (by unfold WCC1.cellLe at hc ⊢; exact C143L1.mem_of_subB _ _ hsub _ _ _ hc) hw

theorem clu9 : F2FB.ClusterEx3W (RCLOC.EdgeW.WcCornerP 12) GBQ1E1C.C5.mx1.R2_72App_em.chart.cls GBQ1E1C.C5.mx1.R2_72App_em.chart.brb (WCC1.cellLe GBQ1E1C.C5.Cell.c318_l.box)
    (F2FBL.treeImgCC F2FB.C1.mx1.R2_72App_em.cluChart F2FB.CT.c318_l.mx1.R2_72App_em.cf9 F2FB.CT.c318_l.mx1.R2_72App_em.cb9 F2FB.CT.c318_l.mx1.R2_72App_em.tree9 F2FB.CT.c318_l.mx1.R2_72App_em.Tr9) (F2FBL.SepCC F2FB.CT.c318_l.mx1.R2_72App_em.R9 F2FB.CT.c318_l.mx1.R2_72App_em.R9 GBQ1E1C.C5.mx1.R2_72App_em.chart.qs GBQ1E1C.C5.mx1.R2_72App_em.chart.as) :=
  fun ρ2 ρ3 τ h2 h3 hc hw => F2FB.CT.c318_l.mx1.R2_72App_em.clu9 ρ2 ρ3 τ h2 h3
    (by unfold WCC1.cellLe at hc ⊢; exact C143L1.mem_of_subB _ _ hsub _ _ _ hc) hw

theorem clu10 : F2FB.ClusterEx3W (RCLOC.EdgeW.WcCornerP 12) GBQ1E1C.C5.mx1.R2_72App_em.chart.cls GBQ1E1C.C5.mx1.R2_72App_em.chart.brb (WCC1.cellLe GBQ1E1C.C5.Cell.c318_l.box)
    (F2FBL.treeImgCC F2FB.C1.mx1.R2_72App_em.cluChart F2FB.CT.c318_l.mx1.R2_72App_em.cf10 F2FB.CT.c318_l.mx1.R2_72App_em.cb10 F2FB.CT.c318_l.mx1.R2_72App_em.tree10 F2FB.CT.c318_l.mx1.R2_72App_em.Tr10) (F2FBL.SepCC F2FB.CT.c318_l.mx1.R2_72App_em.R10 F2FB.CT.c318_l.mx1.R2_72App_em.R10 GBQ1E1C.C5.mx1.R2_72App_em.chart.qs GBQ1E1C.C5.mx1.R2_72App_em.chart.as) :=
  fun ρ2 ρ3 τ h2 h3 hc hw => F2FB.CT.c318_l.mx1.R2_72App_em.clu10 ρ2 ρ3 τ h2 h3
    (by unfold WCC1.cellLe at hc ⊢; exact C143L1.mem_of_subB _ _ hsub _ _ _ hc) hw

theorem clu11 : F2FB.ClusterEx3W (RCLOC.EdgeW.WcCornerP 12) GBQ1E1C.C5.mx1.R2_72App_em.chart.cls GBQ1E1C.C5.mx1.R2_72App_em.chart.brb (WCC1.cellLe GBQ1E1C.C5.Cell.c318_l.box)
    (F2FBL.treeImgCC F2FB.C1.mx1.R2_72App_em.cluChart F2FB.CT.c318_l.mx1.R2_72App_em.cf11 F2FB.CT.c318_l.mx1.R2_72App_em.cb11 F2FB.CT.c318_l.mx1.R2_72App_em.tree11 F2FB.CT.c318_l.mx1.R2_72App_em.Tr11) (F2FBL.SepCC F2FB.CT.c318_l.mx1.R2_72App_em.R11 F2FB.CT.c318_l.mx1.R2_72App_em.R11 GBQ1E1C.C5.mx1.R2_72App_em.chart.qs GBQ1E1C.C5.mx1.R2_72App_em.chart.as) :=
  fun ρ2 ρ3 τ h2 h3 hc hw => F2FB.CT.c318_l.mx1.R2_72App_em.clu11 ρ2 ρ3 τ h2 h3
    (by unfold WCC1.cellLe at hc ⊢; exact C143L1.mem_of_subB _ _ hsub _ _ _ hc) hw

end F2FB.CTG.c318_l.mx1.R2_72App_em

#print axioms F2FB.CTG.c318_l.mx1.R2_72App_em.clu0
#print axioms F2FB.CTG.c318_l.mx1.R2_72App_em.clu1
#print axioms F2FB.CTG.c318_l.mx1.R2_72App_em.clu2
#print axioms F2FB.CTG.c318_l.mx1.R2_72App_em.clu3
#print axioms F2FB.CTG.c318_l.mx1.R2_72App_em.clu4
#print axioms F2FB.CTG.c318_l.mx1.R2_72App_em.clu5
#print axioms F2FB.CTG.c318_l.mx1.R2_72App_em.clu6
#print axioms F2FB.CTG.c318_l.mx1.R2_72App_em.clu7
#print axioms F2FB.CTG.c318_l.mx1.R2_72App_em.clu8
#print axioms F2FB.CTG.c318_l.mx1.R2_72App_em.clu9
#print axioms F2FB.CTG.c318_l.mx1.R2_72App_em.clu10
#print axioms F2FB.CTG.c318_l.mx1.R2_72App_em.clu11

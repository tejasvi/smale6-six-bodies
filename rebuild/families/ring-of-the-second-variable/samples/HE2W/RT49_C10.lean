import HE2W.RT49_Root

namespace HE2W.RT49
open HE1.BoxCheckV1 HX4W.ChartBV1 HX4W.ChartBZV1

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

noncomputable def t_593 : HE1.BoxCheckV1.Tree Nat :=
  (.node 5 (.node 5 (.node 4 (.leaf 6) (.leaf 6)) (.node 2 (.node 4 (.node 1 (.leaf 0) (.leaf 0)) (.leaf 0)) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 3 (.leaf 0) (.leaf 0))))) (.leaf 0))) (.node 2 (.leaf 0) (.leaf 0))))) (.node 2 (.leaf 0) (.node 2 (.node 3 (.leaf 0) (.leaf 0)) (.node 3 (.node 3 (.node 2 (.leaf 0) (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 3 (.leaf 0) (.leaf 0))))) (.leaf 0)) (.leaf 0)))))

theorem c_593 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 1) 4) t_593 = true := by decide +kernel

theorem k_593 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 1) 4) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 1) 4) t_593 c_593

noncomputable def t_594 : HE1.BoxCheckV1.Tree Nat :=
  (.node 5 (.node 2 (.node 5 (.leaf 0) (.leaf 0)) (.node 3 (.node 2 (.node 1 (.leaf 0) (.leaf 0)) (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 3 (.leaf 0) (.leaf 0)))) (.leaf 0)))) (.node 2 (.node 1 (.leaf 0) (.leaf 0)) (.node 4 (.node 1 (.leaf 0) (.leaf 0)) (.leaf 0))))) (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.leaf 0)))) (.leaf 0)))) (.node 2 (.leaf 0) (.leaf 0)))))

theorem c_594 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 1) 4) t_594 = true := by decide +kernel

theorem k_594 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 1) 4) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 1) 4) t_594 c_594

noncomputable def t_595 : HE1.BoxCheckV1.Tree Nat :=
  (.node 5 (.node 2 (.node 4 (.node 5 (.leaf 6) (.leaf 0)) (.node 5 (.leaf 6) (.leaf 0))) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 3 (.leaf 0) (.leaf 0))))) (.leaf 0))) (.node 2 (.leaf 0) (.leaf 0)))) (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 3 (.leaf 0) (.leaf 0))))) (.leaf 0))) (.node 2 (.leaf 0) (.leaf 0)))))

theorem c_595 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 1) 4) t_595 = true := by decide +kernel

theorem k_595 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 1) 4) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 1) 4) t_595 c_595

noncomputable def t_596 : HE1.BoxCheckV1.Tree Nat :=
  (.node 5 (.node 2 (.node 5 (.leaf 0) (.leaf 0)) (.node 3 (.node 2 (.node 1 (.leaf 0) (.leaf 0)) (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 3 (.leaf 0) (.leaf 0)))) (.leaf 0)))) (.node 2 (.leaf 0) (.node 3 (.node 1 (.leaf 0) (.leaf 0)) (.leaf 0))))) (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.leaf 0)))) (.leaf 0)))) (.node 2 (.leaf 0) (.leaf 0)))))

theorem c_596 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 1) 4) t_596 = true := by decide +kernel

theorem k_596 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 1) 4) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 1) 4) t_596 c_596

noncomputable def t_597 : HE1.BoxCheckV1.Tree Nat :=
  (.node 1 (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 2 (.node 4 (.leaf 0) (.leaf 0)) (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 2 (.leaf 0) (.leaf 0))))) (.node 2 (.leaf 0) (.leaf 0)))) (.node 2 (.leaf 0) (.leaf 0)))) (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 2 (.node 4 (.leaf 0) (.leaf 0)) (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 2 (.leaf 0) (.leaf 0))))) (.node 2 (.leaf 0) (.leaf 0)))) (.node 2 (.leaf 0) (.leaf 0)))))

theorem c_597 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) t_597 = true := by decide +kernel

theorem k_597 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) t_597 c_597

noncomputable def t_598 : HE1.BoxCheckV1.Tree Nat :=
  (.node 5 (.node 2 (.node 4 (.node 5 (.leaf 6) (.leaf 0)) (.node 5 (.leaf 6) (.leaf 0))) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 3 (.leaf 0) (.leaf 0))))) (.leaf 0))) (.node 2 (.leaf 0) (.leaf 0)))) (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 3 (.leaf 0) (.leaf 0))))) (.leaf 0))) (.node 2 (.leaf 0) (.leaf 0)))))

theorem c_598 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 1) 4) t_598 = true := by decide +kernel

theorem k_598 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 1) 4) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 1) 4) t_598 c_598

noncomputable def t_599 : HE1.BoxCheckV1.Tree Nat :=
  (.node 5 (.node 2 (.node 5 (.leaf 0) (.leaf 0)) (.node 3 (.node 2 (.node 1 (.leaf 0) (.leaf 0)) (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 3 (.leaf 0) (.leaf 0)))) (.leaf 0)))) (.node 2 (.leaf 0) (.node 5 (.leaf 0) (.leaf 0))))) (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 3 (.leaf 0) (.leaf 0)))) (.leaf 0)))) (.node 2 (.leaf 0) (.leaf 0)))))

theorem c_599 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 1) 4) t_599 = true := by decide +kernel

theorem k_599 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 1) 4) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 1) 4) t_599 c_599

noncomputable def t_600 : HE1.BoxCheckV1.Tree Nat :=
  (.node 5 (.node 2 (.node 4 (.node 5 (.leaf 6) (.leaf 0)) (.node 5 (.leaf 6) (.leaf 0))) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.leaf 0)))) (.leaf 0))) (.node 2 (.leaf 0) (.leaf 0)))) (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 3 (.leaf 0) (.leaf 0))))) (.leaf 0))) (.node 2 (.leaf 0) (.leaf 0)))))

theorem c_600 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 1) 4) t_600 = true := by decide +kernel

theorem k_600 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 1) 4) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 1) 4) t_600 c_600

noncomputable def t_601 : HE1.BoxCheckV1.Tree Nat :=
  (.node 5 (.node 2 (.leaf 0) (.node 2 (.node 3 (.node 1 (.leaf 0) (.leaf 0)) (.leaf 0)) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.leaf 0))) (.leaf 0))) (.node 5 (.leaf 0) (.leaf 0))))) (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 3 (.leaf 0) (.leaf 0)))) (.leaf 0)))) (.node 1 (.leaf 0) (.leaf 0)))))

theorem c_601 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 1) 4) t_601 = true := by decide +kernel

theorem k_601 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 1) 4) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 1) 4) t_601 c_601

noncomputable def t_602 : HE1.BoxCheckV1.Tree Nat :=
  (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 2 (.node 4 (.leaf 0) (.leaf 0)) (.node 2 (.node 1 (.leaf 0) (.leaf 0)) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 3 (.node 2 (.leaf 0) (.leaf 0)) (.leaf 0))))) (.node 2 (.leaf 0) (.leaf 0)))) (.node 2 (.leaf 0) (.leaf 0))))

theorem c_602 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) t_602 = true := by decide +kernel

theorem k_602 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) t_602 c_602

noncomputable def t_603 : HE1.BoxCheckV1.Tree Nat :=
  (.node 2 (.leaf 0) (.node 2 (.node 3 (.leaf 0) (.leaf 0)) (.node 3 (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 1 (.node 2 (.leaf 0) (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0)))) (.node 2 (.leaf 0) (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))))) (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.leaf 0)) (.leaf 0))))) (.node 2 (.leaf 0) (.leaf 0))) (.leaf 0))))

theorem c_603 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 5) 4) 5) 1) t_603 = true := by decide +kernel

theorem k_603 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 5) 4) 5) 1) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 5) 4) 5) 1) t_603 c_603

noncomputable def t_604 : HE1.BoxCheckV1.Tree Nat :=
  (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 2 (.leaf 0) (.node 3 (.node 1 (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 2 (.leaf 0) (.leaf 0)))) (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 2 (.leaf 0) (.leaf 0))))) (.leaf 0)))) (.leaf 0)))

theorem c_604 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 5) 4) 5) 1) t_604 = true := by decide +kernel

theorem k_604 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 5) 4) 5) 1) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 5) 4) 5) 1) t_604 c_604

noncomputable def t_605 : HE1.BoxCheckV1.Tree Nat :=
  (.leaf 2)

theorem c_605 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 5) 4) 5) t_605 = true := by decide +kernel

theorem k_605 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 5) 4) 5) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 5) 4) 5) t_605 c_605

noncomputable def t_606 : HE1.BoxCheckV1.Tree Nat :=
  (.leaf 2)

theorem c_606 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 5) 4) t_606 = true := by decide +kernel

theorem k_606 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 5) 4) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 5) 4) t_606 c_606

noncomputable def t_607 : HE1.BoxCheckV1.Tree Nat :=
  (.leaf 2)

theorem c_607 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 5) t_607 = true := by decide +kernel

theorem k_607 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 5) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 5) t_607 c_607

noncomputable def t_608 : HE1.BoxCheckV1.Tree Nat :=
  (.leaf 2)

theorem c_608 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) t_608 = true := by decide +kernel

theorem k_608 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) t_608 c_608

noncomputable def t_609 : HE1.BoxCheckV1.Tree Nat :=
  (.leaf 2)

theorem c_609 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) t_609 = true := by decide +kernel

theorem k_609 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) t_609 c_609

noncomputable def t_610 : HE1.BoxCheckV1.Tree Nat :=
  (.node 4 (.node 5 (.node 2 (.leaf 0) (.node 5 (.leaf 2) (.node 0 (.node 5 (.leaf 2) (.node 0 (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.leaf 0)))) (.leaf 0))) (.node 1 (.leaf 0) (.leaf 0))) (.leaf 2))) (.leaf 2)))) (.node 2 (.leaf 0) (.node 3 (.node 2 (.node 1 (.leaf 0) (.leaf 0)) (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.leaf 0)))) (.leaf 0)))) (.node 2 (.leaf 0) (.leaf 0))))) (.leaf 2))

theorem c_610 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) 1) t_610 = true := by decide +kernel

theorem k_610 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) 1) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) 1) t_610 c_610

noncomputable def t_611 : HE1.BoxCheckV1.Tree Nat :=
  (.node 4 (.node 5 (.node 2 (.leaf 0) (.node 5 (.leaf 2) (.node 0 (.node 3 (.node 2 (.leaf 0) (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.leaf 0))) (.leaf 0)))) (.leaf 0)) (.leaf 2)))) (.node 2 (.leaf 0) (.node 3 (.node 2 (.node 1 (.leaf 0) (.leaf 0)) (.node 2 (.node 3 (.leaf 0) (.leaf 0)) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.leaf 0)))) (.leaf 0)))) (.node 2 (.leaf 0) (.leaf 0))))) (.leaf 2))

theorem c_611 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) 1) t_611 = true := by decide +kernel

theorem k_611 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) 1) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) 1) t_611 c_611

noncomputable def t_612 : HE1.BoxCheckV1.Tree Nat :=
  (.leaf 2)

theorem c_612 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) t_612 = true := by decide +kernel

theorem k_612 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) t_612 c_612

noncomputable def t_613 : HE1.BoxCheckV1.Tree Nat :=
  (.node 4 (.node 5 (.node 2 (.leaf 0) (.node 5 (.leaf 2) (.node 3 (.node 2 (.leaf 0) (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 0 (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.leaf 0)) (.leaf 2))) (.leaf 0)))) (.leaf 0)))) (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 2 (.node 3 (.leaf 0) (.leaf 0)) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.leaf 0)))) (.leaf 0)))) (.node 2 (.leaf 0) (.leaf 0))))) (.leaf 2))

theorem c_613 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) 1) t_613 = true := by decide +kernel

theorem k_613 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) 1) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) 1) t_613 c_613

noncomputable def t_614 : HE1.BoxCheckV1.Tree Nat :=
  (.node 4 (.node 5 (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 5 (.leaf 2) (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 0 (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.leaf 0)) (.leaf 2))) (.leaf 0))))) (.leaf 0))) (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 2 (.node 3 (.leaf 0) (.leaf 0)) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.leaf 0)))) (.leaf 0)))) (.node 5 (.leaf 0) (.leaf 0))))) (.leaf 2))

theorem c_614 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) 1) t_614 = true := by decide +kernel

theorem k_614 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) 1) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) 1) t_614 c_614

noncomputable def t_615 : HE1.BoxCheckV1.Tree Nat :=
  (.leaf 2)

theorem c_615 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) t_615 = true := by decide +kernel

theorem k_615 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) t_615 c_615

noncomputable def t_616 : HE1.BoxCheckV1.Tree Nat :=
  (.leaf 2)

theorem c_616 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) t_616 = true := by decide +kernel

theorem k_616 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) t_616 c_616

noncomputable def t_617 : HE1.BoxCheckV1.Tree Nat :=
  (.node 4 (.node 5 (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 5 (.leaf 2) (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 0 (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.leaf 0)) (.leaf 2))) (.leaf 0))))) (.leaf 0))) (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 2 (.node 3 (.leaf 0) (.leaf 0)) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.leaf 0)))) (.leaf 0)))) (.node 5 (.leaf 0) (.leaf 0))))) (.leaf 2))

theorem c_617 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) 1) t_617 = true := by decide +kernel

theorem k_617 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) 1) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) 1) t_617 c_617

noncomputable def t_618 : HE1.BoxCheckV1.Tree Nat :=
  (.node 4 (.node 2 (.node 5 (.leaf 0) (.leaf 0)) (.node 3 (.node 2 (.node 5 (.leaf 0) (.leaf 0)) (.node 2 (.node 3 (.leaf 0) (.leaf 0)) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.leaf 0)))) (.leaf 0)))) (.node 5 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))))) (.leaf 2))

theorem c_618 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) 1) t_618 = true := by decide +kernel

theorem k_618 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) 1) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) 1) t_618 c_618

noncomputable def t_619 : HE1.BoxCheckV1.Tree Nat :=
  (.leaf 2)

theorem c_619 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) t_619 = true := by decide +kernel

theorem k_619 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) t_619 c_619

noncomputable def t_620 : HE1.BoxCheckV1.Tree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 0) (.leaf 0)) (.node 3 (.node 1 (.node 4 (.node 2 (.node 5 (.leaf 0) (.leaf 0)) (.node 2 (.node 3 (.leaf 0) (.leaf 0)) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.leaf 0)))) (.leaf 0)))) (.leaf 2)) (.node 4 (.node 2 (.node 5 (.leaf 0) (.leaf 0)) (.node 2 (.node 3 (.leaf 0) (.leaf 0)) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 5 (.leaf 0) (.leaf 0)))) (.leaf 0)))) (.leaf 2))) (.node 5 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))))) (.leaf 2))

theorem c_620 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) t_620 = true := by decide +kernel

theorem k_620 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) t_620 c_620

noncomputable def t_621 : HE1.BoxCheckV1.Tree Nat :=
  (.leaf 2)

theorem c_621 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) t_621 = true := by decide +kernel

theorem k_621 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) t_621 c_621

noncomputable def t_622 : HE1.BoxCheckV1.Tree Nat :=
  (.node 4 (.node 5 (.node 2 (.leaf 0) (.node 3 (.node 2 (.node 1 (.leaf 0) (.leaf 0)) (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.leaf 0)))) (.leaf 0)))) (.node 2 (.leaf 0) (.leaf 0)))) (.node 2 (.leaf 0) (.node 5 (.node 0 (.node 5 (.node 0 (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.leaf 0)))) (.leaf 0))) (.node 1 (.leaf 0) (.leaf 0))) (.leaf 2)) (.leaf 2)) (.leaf 2)) (.leaf 2)))) (.leaf 2))

theorem c_622 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) 1) t_622 = true := by decide +kernel

theorem k_622 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) 1) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) 1) t_622 c_622

noncomputable def t_623 : HE1.BoxCheckV1.Tree Nat :=
  (.node 4 (.node 5 (.node 2 (.leaf 0) (.node 3 (.node 2 (.node 1 (.leaf 0) (.leaf 0)) (.node 2 (.node 3 (.leaf 0) (.leaf 0)) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.leaf 0)))) (.leaf 0)))) (.node 2 (.leaf 0) (.leaf 0)))) (.node 2 (.leaf 0) (.node 5 (.node 0 (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.leaf 0)))) (.leaf 0))) (.leaf 0)) (.leaf 2)) (.leaf 2)))) (.leaf 2))

theorem c_623 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) 1) t_623 = true := by decide +kernel

theorem k_623 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) 1) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) 1) t_623 c_623

noncomputable def t_624 : HE1.BoxCheckV1.Tree Nat :=
  (.leaf 2)

theorem c_624 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) t_624 = true := by decide +kernel

theorem k_624 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) t_624 c_624

noncomputable def t_625 : HE1.BoxCheckV1.Tree Nat :=
  (.node 4 (.node 5 (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 2 (.node 3 (.leaf 0) (.leaf 0)) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.leaf 0)))) (.leaf 0)))) (.node 2 (.leaf 0) (.leaf 0)))) (.node 2 (.leaf 0) (.node 5 (.node 3 (.node 2 (.leaf 0) (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 0 (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.leaf 0)) (.leaf 2))) (.leaf 0)))) (.leaf 0)) (.leaf 2)))) (.leaf 2))

theorem c_625 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) 1) t_625 = true := by decide +kernel

theorem k_625 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) 1) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) 1) t_625 c_625

noncomputable def t_626 : HE1.BoxCheckV1.Tree Nat :=
  (.node 4 (.node 5 (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 2 (.node 3 (.leaf 0) (.leaf 0)) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.leaf 0)))) (.leaf 0)))) (.node 5 (.leaf 0) (.leaf 0)))) (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 5 (.node 3 (.node 2 (.leaf 0) (.node 2 (.leaf 0) (.node 0 (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.leaf 0)) (.leaf 2)))) (.leaf 0)) (.leaf 2))) (.leaf 0)))) (.leaf 2))

theorem c_626 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) 1) t_626 = true := by decide +kernel

theorem k_626 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) 1) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) 1) t_626 c_626

noncomputable def t_627 : HE1.BoxCheckV1.Tree Nat :=
  (.leaf 2)

theorem c_627 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) t_627 = true := by decide +kernel

theorem k_627 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) t_627 c_627

noncomputable def t_628 : HE1.BoxCheckV1.Tree Nat :=
  (.leaf 2)

theorem c_628 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) t_628 = true := by decide +kernel

theorem k_628 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) t_628 c_628

noncomputable def t_629 : HE1.BoxCheckV1.Tree Nat :=
  (.node 1 (.node 4 (.node 2 (.node 5 (.leaf 0) (.leaf 0)) (.node 3 (.node 2 (.node 5 (.leaf 0) (.leaf 0)) (.node 2 (.node 3 (.leaf 0) (.leaf 0)) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.leaf 0)))) (.leaf 0)))) (.node 5 (.node 5 (.leaf 0) (.leaf 0)) (.leaf 0)))) (.leaf 2)) (.node 2 (.leaf 0) (.node 3 (.node 4 (.node 2 (.node 5 (.leaf 0) (.leaf 0)) (.node 2 (.node 3 (.leaf 0) (.leaf 0)) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.leaf 0)))) (.leaf 0)))) (.leaf 2)) (.node 2 (.leaf 0) (.leaf 0)))))

theorem c_629 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) t_629 = true := by decide +kernel

theorem k_629 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) t_629 c_629

noncomputable def t_630 : HE1.BoxCheckV1.Tree Nat :=
  (.leaf 2)

theorem c_630 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) t_630 = true := by decide +kernel

theorem k_630 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) 4) t_630 c_630

noncomputable def t_631 : HE1.BoxCheckV1.Tree Nat :=
  (.node 2 (.leaf 0) (.node 4 (.node 3 (.node 1 (.node 4 (.node 2 (.node 5 (.leaf 0) (.leaf 0)) (.node 2 (.node 5 (.leaf 0) (.leaf 0)) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 2 (.leaf 0) (.leaf 0)))) (.leaf 0)))) (.leaf 2)) (.node 4 (.node 2 (.node 5 (.leaf 0) (.leaf 0)) (.node 3 (.node 2 (.leaf 0) (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 5 (.leaf 0) (.leaf 0))))) (.node 2 (.leaf 0) (.leaf 0)))) (.leaf 2))) (.node 2 (.leaf 0) (.leaf 0))) (.leaf 2)))

theorem c_631 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) t_631 = true := by decide +kernel

theorem k_631 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) 1) t_631 c_631

noncomputable def t_632 : HE1.BoxCheckV1.Tree Nat :=
  (.leaf 2)

theorem c_632 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) t_632 = true := by decide +kernel

theorem k_632 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) 1) 4) t_632 c_632

noncomputable def t_633 : HE1.BoxCheckV1.Tree Nat :=
  (.leaf 2)

theorem c_633 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) t_633 = true := by decide +kernel

theorem k_633 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) 5) t_633 c_633

noncomputable def t_634 : HE1.BoxCheckV1.Tree Nat :=
  (.leaf 2)

theorem c_634 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) t_634 = true := by decide +kernel

theorem k_634 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) 5) 5) t_634 c_634

noncomputable def t_635 : HE1.BoxCheckV1.Tree Nat :=
  (.leaf 2)

theorem c_635 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) t_635 = true := by decide +kernel

theorem k_635 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 4) t_635 c_635

noncomputable def t_636 : HE1.BoxCheckV1.Tree Nat :=
  (.node 5 (.leaf 2) (.node 4 (.node 5 (.leaf 2) (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 1 (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 3 (.leaf 0) (.leaf 0))) (.node 3 (.node 2 (.leaf 0) (.leaf 0)) (.leaf 0)))) (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 3 (.leaf 0) (.leaf 0))) (.node 3 (.node 2 (.leaf 0) (.leaf 0)) (.leaf 0)))))) (.node 1 (.leaf 0) (.leaf 0)))) (.node 1 (.leaf 0) (.leaf 0))))) (.leaf 2)))

theorem c_636 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) t_636 = true := by decide +kernel

theorem k_636 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) t_636 c_636

noncomputable def t_637 : HE1.BoxCheckV1.Tree Nat :=
  (.node 4 (.node 2 (.leaf 0) (.node 2 (.node 1 (.leaf 0) (.leaf 0)) (.node 3 (.node 3 (.node 2 (.leaf 0) (.node 2 (.node 1 (.leaf 0) (.leaf 0)) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.leaf 0))))) (.node 2 (.leaf 0) (.leaf 0))) (.leaf 0)))) (.node 2 (.leaf 0) (.node 2 (.node 1 (.leaf 0) (.leaf 0)) (.node 3 (.node 3 (.node 2 (.leaf 0) (.node 2 (.node 1 (.leaf 0) (.leaf 0)) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.leaf 0))))) (.node 1 (.leaf 0) (.leaf 0))) (.leaf 0)))))

theorem c_637 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) t_637 = true := by decide +kernel

theorem k_637 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) t_637 c_637

noncomputable def t_638 : HE1.BoxCheckV1.Tree Nat :=
  (.node 5 (.node 2 (.leaf 0) (.node 2 (.node 3 (.leaf 0) (.leaf 0)) (.node 3 (.node 3 (.node 2 (.leaf 0) (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 3 (.leaf 0) (.leaf 0))))) (.leaf 0)) (.leaf 0)))) (.node 2 (.node 4 (.node 5 (.leaf 0) (.leaf 6)) (.node 5 (.leaf 0) (.leaf 6))) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.leaf 0)))) (.leaf 0))) (.node 2 (.leaf 0) (.leaf 0)))))

theorem c_638 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 1) 4) t_638 = true := by decide +kernel

theorem k_638 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 1) 4) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 1) 4) t_638 c_638

noncomputable def t_639 : HE1.BoxCheckV1.Tree Nat :=
  (.node 5 (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 2 (.node 3 (.leaf 0) (.leaf 0)) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.leaf 0)))) (.leaf 0)))) (.leaf 0))) (.node 2 (.leaf 0) (.node 2 (.node 3 (.node 4 (.leaf 0) (.leaf 0)) (.leaf 0)) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.leaf 0))) (.leaf 0))) (.node 5 (.leaf 0) (.leaf 0))))))

theorem c_639 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 1) 4) t_639 = true := by decide +kernel

theorem k_639 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 1) 4) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 1) 4) t_639 c_639

noncomputable def t_640 : HE1.BoxCheckV1.Tree Nat :=
  (.node 5 (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 3 (.leaf 0) (.leaf 0))))) (.leaf 0))) (.node 2 (.leaf 0) (.leaf 0)))) (.node 2 (.node 4 (.node 5 (.leaf 0) (.leaf 6)) (.node 5 (.leaf 0) (.leaf 6))) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.leaf 0)))) (.leaf 0))) (.node 2 (.leaf 0) (.leaf 0)))))

theorem c_640 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 1) 4) t_640 = true := by decide +kernel

theorem k_640 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 1) 4) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 1) 4) t_640 c_640

noncomputable def t_641 : HE1.BoxCheckV1.Tree Nat :=
  (.node 5 (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 2 (.node 3 (.leaf 0) (.leaf 0)) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.leaf 0))) (.leaf 0)))) (.leaf 0))) (.node 2 (.leaf 0) (.node 2 (.node 3 (.node 4 (.leaf 0) (.leaf 0)) (.leaf 0)) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.leaf 0))) (.leaf 0))) (.node 5 (.leaf 0) (.leaf 0))))))

theorem c_641 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 1) 4) t_641 = true := by decide +kernel

theorem k_641 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 1) 4) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 1) 4) t_641 c_641

noncomputable def t_642 : HE1.BoxCheckV1.Tree Nat :=
  (.node 2 (.node 4 (.leaf 0) (.leaf 0)) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 2 (.node 3 (.leaf 0) (.leaf 0)) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.leaf 0))))) (.node 2 (.leaf 0) (.leaf 0)))) (.node 2 (.leaf 0) (.leaf 0))))

theorem c_642 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) t_642 = true := by decide +kernel

theorem k_642 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) t_642 c_642

noncomputable def t_643 : HE1.BoxCheckV1.Tree Nat :=
  (.node 2 (.leaf 0) (.node 2 (.node 3 (.leaf 0) (.leaf 0)) (.node 3 (.node 2 (.node 3 (.leaf 0) (.leaf 0)) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 2 (.leaf 0) (.leaf 0)))) (.leaf 0))) (.leaf 0))))

theorem c_643 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 4) 5) t_643 = true := by decide +kernel

theorem k_643 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 4) 5) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 4) 5) t_643 c_643

noncomputable def t_644 : HE1.BoxCheckV1.Tree Nat :=
  (.node 2 (.node 1 (.node 4 (.node 5 (.leaf 0) (.leaf 6)) (.node 5 (.leaf 0) (.leaf 6))) (.node 4 (.node 5 (.leaf 0) (.leaf 6)) (.node 5 (.leaf 0) (.leaf 6)))) (.node 2 (.node 3 (.node 1 (.leaf 0) (.leaf 0)) (.node 1 (.leaf 0) (.leaf 0))) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 3 (.leaf 0) (.leaf 0)))) (.leaf 0))) (.node 1 (.leaf 0) (.leaf 0)))))

theorem c_644 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 4) 5) t_644 = true := by decide +kernel

theorem k_644 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 4) 5) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 4) 5) t_644 c_644

noncomputable def t_645 : HE1.BoxCheckV1.Tree Nat :=
  (.node 5 (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.leaf 0))))) (.node 2 (.leaf 0) (.leaf 0)))) (.leaf 0))) (.node 2 (.leaf 0) (.node 3 (.node 2 (.node 5 (.leaf 0) (.leaf 0)) (.node 3 (.node 2 (.leaf 0) (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.leaf 0))))) (.node 2 (.leaf 0) (.leaf 0)))) (.node 2 (.leaf 0) (.node 1 (.leaf 0) (.leaf 0))))))

theorem c_645 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 4) t_645 = true := by decide +kernel

theorem k_645 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 4) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 1) 5) 4) t_645 c_645

noncomputable def t_646 : HE1.BoxCheckV1.Tree Nat :=
  (.node 1 (.node 2 (.leaf 0) (.node 2 (.node 4 (.leaf 0) (.leaf 0)) (.node 3 (.node 3 (.node 2 (.leaf 0) (.node 2 (.node 3 (.leaf 0) (.leaf 0)) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.leaf 0))))) (.node 4 (.leaf 0) (.leaf 0))) (.leaf 0)))) (.node 2 (.leaf 0) (.node 2 (.leaf 0) (.node 3 (.node 2 (.node 4 (.leaf 0) (.leaf 0)) (.node 3 (.node 2 (.node 3 (.leaf 0) (.leaf 0)) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.leaf 0)))) (.leaf 0))) (.leaf 0)))))

theorem c_646 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 5) t_646 = true := by decide +kernel

theorem k_646 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 5) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 5) t_646 c_646

noncomputable def t_647 : HE1.BoxCheckV1.Tree Nat :=
  (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 2 (.node 3 (.leaf 0) (.leaf 0)) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 2 (.leaf 0) (.leaf 0)))) (.leaf 0)))) (.node 4 (.leaf 0) (.leaf 0))))

theorem c_647 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 5) 1) 4) 5) t_647 = true := by decide +kernel

theorem k_647 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 5) 1) 4) 5) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 5) 1) 4) 5) t_647 c_647

noncomputable def t_648 : HE1.BoxCheckV1.Tree Nat :=
  (.node 2 (.node 4 (.node 5 (.leaf 0) (.leaf 6)) (.node 5 (.leaf 0) (.leaf 6))) (.node 3 (.node 2 (.node 1 (.leaf 0) (.leaf 0)) (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 3 (.leaf 0) (.leaf 0)))) (.leaf 0)))) (.node 1 (.node 2 (.node 4 (.leaf 0) (.leaf 0)) (.leaf 0)) (.node 2 (.node 5 (.leaf 0) (.leaf 0)) (.leaf 0)))))

theorem c_648 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 5) 1) 4) 5) t_648 = true := by decide +kernel

theorem k_648 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 5) 1) 4) 5) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 5) 1) 4) 5) t_648 c_648

noncomputable def t_649 : HE1.BoxCheckV1.Tree Nat :=
  (.node 5 (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 2 (.node 3 (.leaf 0) (.leaf 0)) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.leaf 0)))) (.leaf 0)))) (.leaf 0))) (.node 2 (.leaf 0) (.node 2 (.node 3 (.node 5 (.leaf 0) (.leaf 0)) (.leaf 0)) (.node 3 (.node 2 (.node 3 (.leaf 0) (.leaf 0)) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.leaf 0)))) (.leaf 0))) (.leaf 0)))))

theorem c_649 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 5) 1) 4) t_649 = true := by decide +kernel

theorem k_649 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 5) 1) 4) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 5) 1) 4) t_649 c_649

noncomputable def t_650 : HE1.BoxCheckV1.Tree Nat :=
  (.node 5 (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 2 (.node 3 (.leaf 0) (.leaf 0)) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 3 (.leaf 0) (.leaf 0)))) (.leaf 0)))) (.leaf 0))) (.node 2 (.node 4 (.node 5 (.leaf 0) (.leaf 6)) (.node 5 (.leaf 0) (.leaf 6))) (.node 3 (.node 2 (.node 1 (.leaf 0) (.leaf 0)) (.node 2 (.leaf 0) (.node 3 (.node 2 (.leaf 0) (.node 3 (.node 3 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 3 (.leaf 0) (.leaf 0)))) (.leaf 0)))) (.node 2 (.node 1 (.node 5 (.leaf 0) (.leaf 0)) (.node 5 (.leaf 0) (.leaf 0))) (.node 1 (.leaf 0) (.leaf 0))))))

theorem c_650 : checkTreeWith (leafOKBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ)) (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 5) 1) 4) t_650 = true := by decide +kernel

theorem k_650 : KilledBZ ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 5) 1) 4) := killedBZ_of_tree ((1 : ℚ) / 2) (1 : ℚ) (17 : ℚ) (Box6.splitL (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitR (Box6.splitL (Box6.splitL (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitR (Box6.splitL (Box6.splitL root 2) 3) 4) 1) 1) 1) 4) 5) 5) 1) 5) 1) 4) t_650 c_650

end HE2W.RT49

import H2E3MixHRV1
import H2NBXe3_A1Uc1893k127n000_b0_t8a_s000
import H2NBXe3_A1Uc1893k127n000_b0_t8b_s000
import H2NBXe3_A1Uc1893k127n000_b0_dp7_s000
import H2NBXe3_A1Uc1893k127n000_b0_e5_s000
import H2NBXe3_A1Uc1893k127n000_b0_e1_s000
import H2NBXe3_A1Uc1893k127n000_b0_e2_s000

set_option Elab.async false

noncomputable section

namespace H2NBXe3_A1Uc1893k127n000_b0
open L8B.F1.Iv L8B.F1.Geo HpureTM3ProtoV3 HpureHRParDefsV1 H2HRPar6b H2E3MixHR

noncomputable def t8a_tree : HRParTree T8AParLeaf := H2NBXe3_A1Uc1893k127n000_b0_t8a_s000.tr_0
theorem t8a_ok : t8a_tree.checkCover checkT8APar (5137934733362173992501248) (5140295916603608815108096) (6668571769622297747390464) (6764199690900408062967808) = true :=
  H2NBXe3_A1Uc1893k127n000_b0_t8a_s000.tr_0_ok

noncomputable def t8b_tree : HRParTree T8BParLeaf := H2NBXe3_A1Uc1893k127n000_b0_t8b_s000.tr_0
theorem t8b_ok : t8b_tree.checkCover checkT8BPar (5137934733362173992501248) (5140295916603608815108096) (6668571769622297747390464) (6764199690900408062967808) = true :=
  H2NBXe3_A1Uc1893k127n000_b0_t8b_s000.tr_0_ok

noncomputable def dp7_tree : HRParTree DP7ParLeaf := H2NBXe3_A1Uc1893k127n000_b0_dp7_s000.tr_0
theorem dp7_ok : dp7_tree.checkCover checkDP7Par (5137934733362173992501248) (5140295916603608815108096) (6668571769622297747390464) (6764199690900408062967808) = true :=
  H2NBXe3_A1Uc1893k127n000_b0_dp7_s000.tr_0_ok

noncomputable def e5_tree : HRParTree E5ParLeaf := H2NBXe3_A1Uc1893k127n000_b0_e5_s000.tr_0
theorem e5_ok : e5_tree.checkCover checkE5Par (5137934733362173992501248) (5140295916603608815108096) (6668571769622297747390464) (6764199690900408062967808) = true :=
  H2NBXe3_A1Uc1893k127n000_b0_e5_s000.tr_0_ok

noncomputable def e1_tree : HRParTree E1ParLeaf := H2NBXe3_A1Uc1893k127n000_b0_e1_s000.tr_0
theorem e1_ok : e1_tree.checkCover checkE1Par (5137934733362173992501248) (5140295916603608815108096) (6668571769622297747390464) (6764199690900408062967808) = true :=
  H2NBXe3_A1Uc1893k127n000_b0_e1_s000.tr_0_ok

noncomputable def e2_tree : HRParTree E2ParLeaf := H2NBXe3_A1Uc1893k127n000_b0_e2_s000.tr_0
theorem e2_ok : e2_tree.checkCover checkE2Par (5137934733362173992501248) (5140295916603608815108096) (6668571769622297747390464) (6764199690900408062967808) = true :=
  H2NBXe3_A1Uc1893k127n000_b0_e2_s000.tr_0_ok

noncomputable def cert : ParBand6CertE3 :=
  { xLo := 5137934733362173992501248, xHi := 5140295916603608815108096, tLo := 6668571769622297747390464, tHi := 6764199690900408062967808, t8a := t8a_tree, t8b := t8b_tree, dp7 := dp7_tree, e5 := e5_tree, e1 := e1_tree, e2 := e2_tree }

theorem cert_ok : checkPB6E3 cert = true :=
  pb6E3_of_parts cert (by decide) t8a_ok t8b_ok dp7_ok e5_ok e1_ok e2_ok

end H2NBXe3_A1Uc1893k127n000_b0

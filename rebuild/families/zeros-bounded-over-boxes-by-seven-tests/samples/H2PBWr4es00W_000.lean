import H2PBWr4es00S_000
import H2PBWr4es00S_001

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

noncomputable section

namespace H2PBWr4es00W_000

/-! H2PBWr4es00W_000 (race64c for hpH2, gen_pureboxes_split_v3): slot-free hR on box c6377_p1 from 5 pieces where all seven escape cones pass (H2WallLeaf.hrOut_box_pure + H2CellHRMix.hrOut_split_x / _y). -/

open L8B.F1.Iv L8B.F1.Geo HpureTM3ProtoV3 HpureHRParDefsV1 H2HRPar6b H2WallLeaf

noncomputable def c6377p1s0000_t8a_tree : HRParTree T8AParLeaf := H2PBWr4es00S_000.tr_c6377p1s0000_t8a_0
theorem c6377p1s0000_t8a_ok : c6377p1s0000_t8a_tree.checkCover checkT8APar (167939158047051757912064) (184725695154127449882624) (5406556220563532483133440) (5498900621396522498523136) = true :=
  H2PBWr4es00S_000.tr_c6377p1s0000_t8a_0_ok
noncomputable def c6377p1s0000_t8b_tree : HRParTree T8BParLeaf := H2PBWr4es00S_000.tr_c6377p1s0000_t8b_0
theorem c6377p1s0000_t8b_ok : c6377p1s0000_t8b_tree.checkCover checkT8BPar (167939158047051757912064) (184725695154127449882624) (5406556220563532483133440) (5498900621396522498523136) = true :=
  H2PBWr4es00S_000.tr_c6377p1s0000_t8b_0_ok
noncomputable def c6377p1s0000_dp7_tree : HRParTree DP7ParLeaf := H2PBWr4es00S_000.tr_c6377p1s0000_dp7_0
theorem c6377p1s0000_dp7_ok : c6377p1s0000_dp7_tree.checkCover checkDP7Par (167939158047051757912064) (184725695154127449882624) (5406556220563532483133440) (5498900621396522498523136) = true :=
  H2PBWr4es00S_000.tr_c6377p1s0000_dp7_0_ok
noncomputable def c6377p1s0000_e5_tree : HRParTree E5ParLeaf := H2PBWr4es00S_000.tr_c6377p1s0000_e5_0
theorem c6377p1s0000_e5_ok : c6377p1s0000_e5_tree.checkCover checkE5Par (167939158047051757912064) (184725695154127449882624) (5406556220563532483133440) (5498900621396522498523136) = true :=
  H2PBWr4es00S_000.tr_c6377p1s0000_e5_0_ok
noncomputable def c6377p1s0000_e1_tree : HRParTree E1ParLeaf := H2PBWr4es00S_000.tr_c6377p1s0000_e1_0
theorem c6377p1s0000_e1_ok : c6377p1s0000_e1_tree.checkCover checkE1Par (167939158047051757912064) (184725695154127449882624) (5406556220563532483133440) (5498900621396522498523136) = true :=
  H2PBWr4es00S_000.tr_c6377p1s0000_e1_0_ok
noncomputable def c6377p1s0000_e2_tree : HRParTree E2ParLeaf := H2PBWr4es00S_000.tr_c6377p1s0000_e2_0
theorem c6377p1s0000_e2_ok : c6377p1s0000_e2_tree.checkCover checkE2Par (167939158047051757912064) (184725695154127449882624) (5406556220563532483133440) (5498900621396522498523136) = true :=
  H2PBWr4es00S_000.tr_c6377p1s0000_e2_0_ok
noncomputable def c6377p1s0000_e3_tree : HRParTree E3UParLeaf := H2PBWr4es00S_000.tr_c6377p1s0000_e3_0
theorem c6377p1s0000_e3_ok : c6377p1s0000_e3_tree.checkCover checkE3UPar (167939158047051757912064) (184725695154127449882624) (5406556220563532483133440) (5498900621396522498523136) = true :=
  H2PBWr4es00S_000.tr_c6377p1s0000_e3_0_ok
noncomputable def cert_c6377p1s0000 : ParBand7Cert :=
  { xLo := 167939158047051757912064, xHi := 184725695154127449882624, tLo := 5406556220563532483133440, tHi := 5498900621396522498523136, t8a := c6377p1s0000_t8a_tree, t8b := c6377p1s0000_t8b_tree, dp7 := c6377p1s0000_dp7_tree, e5 := c6377p1s0000_e5_tree, e1 := c6377p1s0000_e1_tree, e2 := c6377p1s0000_e2_tree, e3 := c6377p1s0000_e3_tree }
theorem cert_c6377p1s0000_ok : checkPB7 cert_c6377p1s0000 = true :=
  pb7_of_parts cert_c6377p1s0000 (by decide) c6377p1s0000_t8a_ok c6377p1s0000_t8b_ok c6377p1s0000_dp7_ok c6377p1s0000_e5_ok c6377p1s0000_e1_ok c6377p1s0000_e2_ok c6377p1s0000_e3_ok
/-- slot-free hR on piece c6377p1s0000 (all seven cones pass) -/
theorem hR_c6377p1s0000 (U : Set ((ℝ × ℝ) × (Fin 7 → ℂ))) : H2CellHRMix.HROut (H2CellHRMix.QBox (569/4096 : ℚ) (5007/32768 : ℚ) (37/8 : ℚ) (75/16 : ℚ)) U :=
  hrOut_box_pure cert_c6377p1s0000 cert_c6377p1s0000_ok (by norm_num) (by simp only [cert_c6377p1s0000, HpureTM3SoundV3.scR, L8B.F1.Iv.SC]; norm_num) (by simp only [cert_c6377p1s0000, HpureTM3SoundV3.scR, L8B.F1.Iv.SC]; norm_num) (by simp only [cert_c6377p1s0000, HpureTM3SoundV3.scR, L8B.F1.Iv.SC]; norm_num) (by simp only [cert_c6377p1s0000, HpureTM3SoundV3.scR, L8B.F1.Iv.SC]; norm_num) U

noncomputable def c6377p1s0001_t8a_tree : HRParTree T8AParLeaf := H2PBWr4es00S_000.tr_c6377p1s0001_t8a_0
theorem c6377p1s0001_t8a_ok : c6377p1s0001_t8a_tree.checkCover checkT8APar (184725695154127449882624) (201512232261203141853184) (5389769683456456791162880) (5482114084289446806552576) = true :=
  H2PBWr4es00S_000.tr_c6377p1s0001_t8a_0_ok
noncomputable def c6377p1s0001_t8b_tree : HRParTree T8BParLeaf := H2PBWr4es00S_000.tr_c6377p1s0001_t8b_0
theorem c6377p1s0001_t8b_ok : c6377p1s0001_t8b_tree.checkCover checkT8BPar (184725695154127449882624) (201512232261203141853184) (5389769683456456791162880) (5482114084289446806552576) = true :=
  H2PBWr4es00S_000.tr_c6377p1s0001_t8b_0_ok
noncomputable def c6377p1s0001_dp7_tree : HRParTree DP7ParLeaf := H2PBWr4es00S_000.tr_c6377p1s0001_dp7_0
theorem c6377p1s0001_dp7_ok : c6377p1s0001_dp7_tree.checkCover checkDP7Par (184725695154127449882624) (201512232261203141853184) (5389769683456456791162880) (5482114084289446806552576) = true :=
  H2PBWr4es00S_000.tr_c6377p1s0001_dp7_0_ok
noncomputable def c6377p1s0001_e5_tree : HRParTree E5ParLeaf := H2PBWr4es00S_000.tr_c6377p1s0001_e5_0
theorem c6377p1s0001_e5_ok : c6377p1s0001_e5_tree.checkCover checkE5Par (184725695154127449882624) (201512232261203141853184) (5389769683456456791162880) (5482114084289446806552576) = true :=
  H2PBWr4es00S_000.tr_c6377p1s0001_e5_0_ok
noncomputable def c6377p1s0001_e1_tree : HRParTree E1ParLeaf := H2PBWr4es00S_000.tr_c6377p1s0001_e1_0
theorem c6377p1s0001_e1_ok : c6377p1s0001_e1_tree.checkCover checkE1Par (184725695154127449882624) (201512232261203141853184) (5389769683456456791162880) (5482114084289446806552576) = true :=
  H2PBWr4es00S_000.tr_c6377p1s0001_e1_0_ok
noncomputable def c6377p1s0001_e2_tree : HRParTree E2ParLeaf := H2PBWr4es00S_000.tr_c6377p1s0001_e2_0
theorem c6377p1s0001_e2_ok : c6377p1s0001_e2_tree.checkCover checkE2Par (184725695154127449882624) (201512232261203141853184) (5389769683456456791162880) (5482114084289446806552576) = true :=
  H2PBWr4es00S_000.tr_c6377p1s0001_e2_0_ok
noncomputable def c6377p1s0001_e3_tree : HRParTree E3UParLeaf := H2PBWr4es00S_000.tr_c6377p1s0001_e3_0
theorem c6377p1s0001_e3_ok : c6377p1s0001_e3_tree.checkCover checkE3UPar (184725695154127449882624) (201512232261203141853184) (5389769683456456791162880) (5482114084289446806552576) = true :=
  H2PBWr4es00S_000.tr_c6377p1s0001_e3_0_ok
noncomputable def cert_c6377p1s0001 : ParBand7Cert :=
  { xLo := 184725695154127449882624, xHi := 201512232261203141853184, tLo := 5389769683456456791162880, tHi := 5482114084289446806552576, t8a := c6377p1s0001_t8a_tree, t8b := c6377p1s0001_t8b_tree, dp7 := c6377p1s0001_dp7_tree, e5 := c6377p1s0001_e5_tree, e1 := c6377p1s0001_e1_tree, e2 := c6377p1s0001_e2_tree, e3 := c6377p1s0001_e3_tree }
theorem cert_c6377p1s0001_ok : checkPB7 cert_c6377p1s0001 = true :=
  pb7_of_parts cert_c6377p1s0001 (by decide) c6377p1s0001_t8a_ok c6377p1s0001_t8b_ok c6377p1s0001_dp7_ok c6377p1s0001_e5_ok c6377p1s0001_e1_ok c6377p1s0001_e2_ok c6377p1s0001_e3_ok
/-- slot-free hR on piece c6377p1s0001 (all seven cones pass) -/
theorem hR_c6377p1s0001 (U : Set ((ℝ × ℝ) × (Fin 7 → ℂ))) : H2CellHRMix.HROut (H2CellHRMix.QBox (5007/32768 : ℚ) (2731/16384 : ℚ) (37/8 : ℚ) (75/16 : ℚ)) U :=
  hrOut_box_pure cert_c6377p1s0001 cert_c6377p1s0001_ok (by norm_num) (by simp only [cert_c6377p1s0001, HpureTM3SoundV3.scR, L8B.F1.Iv.SC]; norm_num) (by simp only [cert_c6377p1s0001, HpureTM3SoundV3.scR, L8B.F1.Iv.SC]; norm_num) (by simp only [cert_c6377p1s0001, HpureTM3SoundV3.scR, L8B.F1.Iv.SC]; norm_num) (by simp only [cert_c6377p1s0001, HpureTM3SoundV3.scR, L8B.F1.Iv.SC]; norm_num) U

noncomputable def c6377p1s001_t8a_tree : HRParTree T8AParLeaf := H2PBWr4es00S_000.tr_c6377p1s001_t8a_0
theorem c6377p1s001_t8a_ok : c6377p1s001_t8a_tree.checkCover checkT8APar (167939158047051757912064) (201512232261203141853184) (5465327547182371114582016) (5574458485122436821942272) = true :=
  H2PBWr4es00S_000.tr_c6377p1s001_t8a_0_ok
noncomputable def c6377p1s001_t8b_tree : HRParTree T8BParLeaf := H2PBWr4es00S_000.tr_c6377p1s001_t8b_0
theorem c6377p1s001_t8b_ok : c6377p1s001_t8b_tree.checkCover checkT8BPar (167939158047051757912064) (201512232261203141853184) (5465327547182371114582016) (5574458485122436821942272) = true :=
  H2PBWr4es00S_000.tr_c6377p1s001_t8b_0_ok
noncomputable def c6377p1s001_dp7_tree : HRParTree DP7ParLeaf := H2PBWr4es00S_000.tr_c6377p1s001_dp7_0
theorem c6377p1s001_dp7_ok : c6377p1s001_dp7_tree.checkCover checkDP7Par (167939158047051757912064) (201512232261203141853184) (5465327547182371114582016) (5574458485122436821942272) = true :=
  H2PBWr4es00S_000.tr_c6377p1s001_dp7_0_ok
noncomputable def c6377p1s001_e5_tree : HRParTree E5ParLeaf := H2PBWr4es00S_000.tr_c6377p1s001_e5_0
theorem c6377p1s001_e5_ok : c6377p1s001_e5_tree.checkCover checkE5Par (167939158047051757912064) (201512232261203141853184) (5465327547182371114582016) (5574458485122436821942272) = true :=
  H2PBWr4es00S_000.tr_c6377p1s001_e5_0_ok
noncomputable def c6377p1s001_e1_tree : HRParTree E1ParLeaf := H2PBWr4es00S_000.tr_c6377p1s001_e1_0
theorem c6377p1s001_e1_ok : c6377p1s001_e1_tree.checkCover checkE1Par (167939158047051757912064) (201512232261203141853184) (5465327547182371114582016) (5574458485122436821942272) = true :=
  H2PBWr4es00S_000.tr_c6377p1s001_e1_0_ok
noncomputable def c6377p1s001_e2_tree : HRParTree E2ParLeaf := H2PBWr4es00S_000.tr_c6377p1s001_e2_0
theorem c6377p1s001_e2_ok : c6377p1s001_e2_tree.checkCover checkE2Par (167939158047051757912064) (201512232261203141853184) (5465327547182371114582016) (5574458485122436821942272) = true :=
  H2PBWr4es00S_000.tr_c6377p1s001_e2_0_ok
noncomputable def c6377p1s001_e3_tree : HRParTree E3UParLeaf := H2PBWr4es00S_000.tr_c6377p1s001_e3_0
theorem c6377p1s001_e3_ok : c6377p1s001_e3_tree.checkCover checkE3UPar (167939158047051757912064) (201512232261203141853184) (5465327547182371114582016) (5574458485122436821942272) = true :=
  H2PBWr4es00S_000.tr_c6377p1s001_e3_0_ok
noncomputable def cert_c6377p1s001 : ParBand7Cert :=
  { xLo := 167939158047051757912064, xHi := 201512232261203141853184, tLo := 5465327547182371114582016, tHi := 5574458485122436821942272, t8a := c6377p1s001_t8a_tree, t8b := c6377p1s001_t8b_tree, dp7 := c6377p1s001_dp7_tree, e5 := c6377p1s001_e5_tree, e1 := c6377p1s001_e1_tree, e2 := c6377p1s001_e2_tree, e3 := c6377p1s001_e3_tree }
theorem cert_c6377p1s001_ok : checkPB7 cert_c6377p1s001 = true :=
  pb7_of_parts cert_c6377p1s001 (by decide) c6377p1s001_t8a_ok c6377p1s001_t8b_ok c6377p1s001_dp7_ok c6377p1s001_e5_ok c6377p1s001_e1_ok c6377p1s001_e2_ok c6377p1s001_e3_ok
/-- slot-free hR on piece c6377p1s001 (all seven cones pass) -/
theorem hR_c6377p1s001 (U : Set ((ℝ × ℝ) × (Fin 7 → ℂ))) : H2CellHRMix.HROut (H2CellHRMix.QBox (569/4096 : ℚ) (2731/16384 : ℚ) (75/16 : ℚ) (19/4 : ℚ)) U :=
  hrOut_box_pure cert_c6377p1s001 cert_c6377p1s001_ok (by norm_num) (by simp only [cert_c6377p1s001, HpureTM3SoundV3.scR, L8B.F1.Iv.SC]; norm_num) (by simp only [cert_c6377p1s001, HpureTM3SoundV3.scR, L8B.F1.Iv.SC]; norm_num) (by simp only [cert_c6377p1s001, HpureTM3SoundV3.scR, L8B.F1.Iv.SC]; norm_num) (by simp only [cert_c6377p1s001, HpureTM3SoundV3.scR, L8B.F1.Iv.SC]; norm_num) U

noncomputable def c6377p1s01_t8a_tree : HRParTree T8AParLeaf := H2PBWr4es00S_000.tr_c6377p1s01_t8a_0
theorem c6377p1s01_t8a_ok : c6377p1s01_t8a_tree.checkCover checkT8APar (201512232261203141853184) (235085306475354525794304) (5356196609242305407221760) (5540885410908285438001152) = true :=
  H2PBWr4es00S_000.tr_c6377p1s01_t8a_0_ok
noncomputable def c6377p1s01_t8b_tree : HRParTree T8BParLeaf := H2PBWr4es00S_000.tr_c6377p1s01_t8b_0
theorem c6377p1s01_t8b_ok : c6377p1s01_t8b_tree.checkCover checkT8BPar (201512232261203141853184) (235085306475354525794304) (5356196609242305407221760) (5540885410908285438001152) = true :=
  H2PBWr4es00S_000.tr_c6377p1s01_t8b_0_ok
noncomputable def c6377p1s01_dp7_tree : HRParTree DP7ParLeaf := H2PBWr4es00S_000.tr_c6377p1s01_dp7_0
theorem c6377p1s01_dp7_ok : c6377p1s01_dp7_tree.checkCover checkDP7Par (201512232261203141853184) (235085306475354525794304) (5356196609242305407221760) (5540885410908285438001152) = true :=
  H2PBWr4es00S_000.tr_c6377p1s01_dp7_0_ok
noncomputable def c6377p1s01_e5_tree : HRParTree E5ParLeaf := H2PBWr4es00S_000.tr_c6377p1s01_e5_0
theorem c6377p1s01_e5_ok : c6377p1s01_e5_tree.checkCover checkE5Par (201512232261203141853184) (235085306475354525794304) (5356196609242305407221760) (5540885410908285438001152) = true :=
  H2PBWr4es00S_000.tr_c6377p1s01_e5_0_ok
noncomputable def c6377p1s01_e1_tree : HRParTree E1ParLeaf := H2PBWr4es00S_000.tr_c6377p1s01_e1_0
theorem c6377p1s01_e1_ok : c6377p1s01_e1_tree.checkCover checkE1Par (201512232261203141853184) (235085306475354525794304) (5356196609242305407221760) (5540885410908285438001152) = true :=
  H2PBWr4es00S_000.tr_c6377p1s01_e1_0_ok
noncomputable def c6377p1s01_e2_tree : HRParTree E2ParLeaf := H2PBWr4es00S_000.tr_c6377p1s01_e2_0
theorem c6377p1s01_e2_ok : c6377p1s01_e2_tree.checkCover checkE2Par (201512232261203141853184) (235085306475354525794304) (5356196609242305407221760) (5540885410908285438001152) = true :=
  H2PBWr4es00S_000.tr_c6377p1s01_e2_0_ok
noncomputable def c6377p1s01_e3_tree : HRParTree E3UParLeaf := H2PBWr4es00S_000.tr_c6377p1s01_e3_0
theorem c6377p1s01_e3_ok : c6377p1s01_e3_tree.checkCover checkE3UPar (201512232261203141853184) (235085306475354525794304) (5356196609242305407221760) (5540885410908285438001152) = true :=
  H2PBWr4es00S_000.tr_c6377p1s01_e3_0_ok
noncomputable def cert_c6377p1s01 : ParBand7Cert :=
  { xLo := 201512232261203141853184, xHi := 235085306475354525794304, tLo := 5356196609242305407221760, tHi := 5540885410908285438001152, t8a := c6377p1s01_t8a_tree, t8b := c6377p1s01_t8b_tree, dp7 := c6377p1s01_dp7_tree, e5 := c6377p1s01_e5_tree, e1 := c6377p1s01_e1_tree, e2 := c6377p1s01_e2_tree, e3 := c6377p1s01_e3_tree }
theorem cert_c6377p1s01_ok : checkPB7 cert_c6377p1s01 = true :=
  pb7_of_parts cert_c6377p1s01 (by decide) c6377p1s01_t8a_ok c6377p1s01_t8b_ok c6377p1s01_dp7_ok c6377p1s01_e5_ok c6377p1s01_e1_ok c6377p1s01_e2_ok c6377p1s01_e3_ok
/-- slot-free hR on piece c6377p1s01 (all seven cones pass) -/
theorem hR_c6377p1s01 (U : Set ((ℝ × ℝ) × (Fin 7 → ℂ))) : H2CellHRMix.HROut (H2CellHRMix.QBox (2731/16384 : ℚ) (1593/8192 : ℚ) (37/8 : ℚ) (19/4 : ℚ)) U :=
  hrOut_box_pure cert_c6377p1s01 cert_c6377p1s01_ok (by norm_num) (by simp only [cert_c6377p1s01, HpureTM3SoundV3.scR, L8B.F1.Iv.SC]; norm_num) (by simp only [cert_c6377p1s01, HpureTM3SoundV3.scR, L8B.F1.Iv.SC]; norm_num) (by simp only [cert_c6377p1s01, HpureTM3SoundV3.scR, L8B.F1.Iv.SC]; norm_num) (by simp only [cert_c6377p1s01, HpureTM3SoundV3.scR, L8B.F1.Iv.SC]; norm_num) U

noncomputable def c6377p1s1_t8a_tree : HRParTree T8AParLeaf := H2PBWr4es00S_000.tr_c6377p1s1_t8a_0
theorem c6377p1s1_t8a_ok : c6377p1s1_t8a_tree.checkCover checkT8APar (235085306475354525794304) (302231454903657293676544) (5289050460814002639339520) (5507312336694134054060032) = true :=
  H2PBWr4es00S_000.tr_c6377p1s1_t8a_0_ok
noncomputable def c6377p1s1_t8b_tree : HRParTree T8BParLeaf := H2PBWr4es00S_001.tr_c6377p1s1_t8b_0
theorem c6377p1s1_t8b_ok : c6377p1s1_t8b_tree.checkCover checkT8BPar (235085306475354525794304) (302231454903657293676544) (5289050460814002639339520) (5507312336694134054060032) = true :=
  H2PBWr4es00S_001.tr_c6377p1s1_t8b_0_ok
noncomputable def c6377p1s1_dp7_tree : HRParTree DP7ParLeaf := H2PBWr4es00S_001.tr_c6377p1s1_dp7_0
theorem c6377p1s1_dp7_ok : c6377p1s1_dp7_tree.checkCover checkDP7Par (235085306475354525794304) (302231454903657293676544) (5289050460814002639339520) (5507312336694134054060032) = true :=
  H2PBWr4es00S_001.tr_c6377p1s1_dp7_0_ok
noncomputable def c6377p1s1_e5_tree : HRParTree E5ParLeaf := H2PBWr4es00S_001.tr_c6377p1s1_e5_0
theorem c6377p1s1_e5_ok : c6377p1s1_e5_tree.checkCover checkE5Par (235085306475354525794304) (302231454903657293676544) (5289050460814002639339520) (5507312336694134054060032) = true :=
  H2PBWr4es00S_001.tr_c6377p1s1_e5_0_ok
noncomputable def c6377p1s1_e1_tree : HRParTree E1ParLeaf := H2PBWr4es00S_001.tr_c6377p1s1_e1_0
theorem c6377p1s1_e1_ok : c6377p1s1_e1_tree.checkCover checkE1Par (235085306475354525794304) (302231454903657293676544) (5289050460814002639339520) (5507312336694134054060032) = true :=
  H2PBWr4es00S_001.tr_c6377p1s1_e1_0_ok
noncomputable def c6377p1s1_e2_tree : HRParTree E2ParLeaf := H2PBWr4es00S_001.tr_c6377p1s1_e2_0
theorem c6377p1s1_e2_ok : c6377p1s1_e2_tree.checkCover checkE2Par (235085306475354525794304) (302231454903657293676544) (5289050460814002639339520) (5507312336694134054060032) = true :=
  H2PBWr4es00S_001.tr_c6377p1s1_e2_0_ok
noncomputable def c6377p1s1_e3_tree : HRParTree E3UParLeaf := H2PBWr4es00S_001.tr_c6377p1s1_e3_0
theorem c6377p1s1_e3_ok : c6377p1s1_e3_tree.checkCover checkE3UPar (235085306475354525794304) (302231454903657293676544) (5289050460814002639339520) (5507312336694134054060032) = true :=
  H2PBWr4es00S_001.tr_c6377p1s1_e3_0_ok
noncomputable def cert_c6377p1s1 : ParBand7Cert :=
  { xLo := 235085306475354525794304, xHi := 302231454903657293676544, tLo := 5289050460814002639339520, tHi := 5507312336694134054060032, t8a := c6377p1s1_t8a_tree, t8b := c6377p1s1_t8b_tree, dp7 := c6377p1s1_dp7_tree, e5 := c6377p1s1_e5_tree, e1 := c6377p1s1_e1_tree, e2 := c6377p1s1_e2_tree, e3 := c6377p1s1_e3_tree }
theorem cert_c6377p1s1_ok : checkPB7 cert_c6377p1s1 = true :=
  pb7_of_parts cert_c6377p1s1 (by decide) c6377p1s1_t8a_ok c6377p1s1_t8b_ok c6377p1s1_dp7_ok c6377p1s1_e5_ok c6377p1s1_e1_ok c6377p1s1_e2_ok c6377p1s1_e3_ok
/-- slot-free hR on piece c6377p1s1 (all seven cones pass) -/
theorem hR_c6377p1s1 (U : Set ((ℝ × ℝ) × (Fin 7 → ℂ))) : H2CellHRMix.HROut (H2CellHRMix.QBox (1593/8192 : ℚ) (1/4 : ℚ) (37/8 : ℚ) (19/4 : ℚ)) U :=
  hrOut_box_pure cert_c6377p1s1 cert_c6377p1s1_ok (by norm_num) (by simp only [cert_c6377p1s1, HpureTM3SoundV3.scR, L8B.F1.Iv.SC]; norm_num) (by simp only [cert_c6377p1s1, HpureTM3SoundV3.scR, L8B.F1.Iv.SC]; norm_num) (by simp only [cert_c6377p1s1, HpureTM3SoundV3.scR, L8B.F1.Iv.SC]; norm_num) (by simp only [cert_c6377p1s1, HpureTM3SoundV3.scR, L8B.F1.Iv.SC]; norm_num) U

/-- slot-free hR on box c6377_p1 (5 pieces, all seven cones pass on each) -/
theorem hR_c6377p1 (U : Set ((ℝ × ℝ) × (Fin 7 → ℂ))) : H2CellHRMix.HROut (H2CellHRMix.QBox (569/4096 : ℚ) (1/4 : ℚ) (37/8 : ℚ) (19/4 : ℚ)) U :=
  H2CellHRMix.hrOut_split_x (1593/8192 : ℚ) (H2CellHRMix.hrOut_split_x (2731/16384 : ℚ) (H2CellHRMix.hrOut_split_y (75/16 : ℚ) (H2CellHRMix.hrOut_split_x (5007/32768 : ℚ) (hR_c6377p1s0000 U) (hR_c6377p1s0001 U)) (hR_c6377p1s001 U)) (hR_c6377p1s01 U)) (hR_c6377p1s1 U)

end H2PBWr4es00W_000

end

#print axioms H2PBWr4es00W_000.hR_c6377p1


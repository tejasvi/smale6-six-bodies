import H2E3HTileV1
import E3UD_BLc10267k75n039_im
import E3UD_BLc10267k75n039_ip
import E3UD_BLc10267k75n039_iq
import E3UD_BLc10267k75n039_jq
import E3UD_BLc10267k75n039_rm
import E3UD_BLc10267k75n039_rp

set_option maxRecDepth 100000

/-! H2E3KT_BLc10267k75n039 (hpH2, gen_e3hk_tiles_v1): E3 scope kills (kernel V2) on the 30 tube tiles of c25kp's E3 column BLc10267k75n039. -/

namespace H2E3KT_BLc10267k75n039
open H2E3HK H2E3HK2 H2E3HTile WallTube

def t_T0_0_rep : E3HTree := E3HTree.leaf
theorem T0_0_rep_kill : chkTileKillE3 E3UD_BLc10267k75n039_rp.T0_0 t_T0_0_rep = true := by decide +kernel
def t_T1_0_rep : E3HTree := E3HTree.leaf
theorem T1_0_rep_kill : chkTileKillE3 E3UD_BLc10267k75n039_rp.T1_0 t_T1_0_rep = true := by decide +kernel
def t_T2_0_rep : E3HTree := E3HTree.leaf
theorem T2_0_rep_kill : chkTileKillE3 E3UD_BLc10267k75n039_rp.T2_0 t_T2_0_rep = true := by decide +kernel
def t_T3_0_rep : E3HTree := E3HTree.leaf
theorem T3_0_rep_kill : chkTileKillE3 E3UD_BLc10267k75n039_rp.T3_0 t_T3_0_rep = true := by decide +kernel
def t_T4_0_rep : E3HTree := E3HTree.leaf
theorem T4_0_rep_kill : chkTileKillE3 E3UD_BLc10267k75n039_rp.T4_0 t_T4_0_rep = true := by decide +kernel
def t_T0_0_rem : E3HTree := E3HTree.leaf
theorem T0_0_rem_kill : chkTileKillE3 E3UD_BLc10267k75n039_rm.T0_0 t_T0_0_rem = true := by decide +kernel
def t_T1_0_rem : E3HTree := E3HTree.leaf
theorem T1_0_rem_kill : chkTileKillE3 E3UD_BLc10267k75n039_rm.T1_0 t_T1_0_rem = true := by decide +kernel
def t_T2_0_rem : E3HTree := E3HTree.leaf
theorem T2_0_rem_kill : chkTileKillE3 E3UD_BLc10267k75n039_rm.T2_0 t_T2_0_rem = true := by decide +kernel
def t_T3_0_rem : E3HTree := E3HTree.leaf
theorem T3_0_rem_kill : chkTileKillE3 E3UD_BLc10267k75n039_rm.T3_0 t_T3_0_rem = true := by decide +kernel
def t_T4_0_rem : E3HTree := E3HTree.leaf
theorem T4_0_rem_kill : chkTileKillE3 E3UD_BLc10267k75n039_rm.T4_0 t_T4_0_rem = true := by decide +kernel
def t_T0_0_imp : E3HTree := E3HTree.leaf
theorem T0_0_imp_kill : chkTileKillE3 E3UD_BLc10267k75n039_ip.T0_0 t_T0_0_imp = true := by decide +kernel
def t_T1_0_imp : E3HTree := E3HTree.leaf
theorem T1_0_imp_kill : chkTileKillE3 E3UD_BLc10267k75n039_ip.T1_0 t_T1_0_imp = true := by decide +kernel
def t_T2_0_imp : E3HTree := E3HTree.leaf
theorem T2_0_imp_kill : chkTileKillE3 E3UD_BLc10267k75n039_ip.T2_0 t_T2_0_imp = true := by decide +kernel
def t_T3_0_imp : E3HTree := E3HTree.leaf
theorem T3_0_imp_kill : chkTileKillE3 E3UD_BLc10267k75n039_ip.T3_0 t_T3_0_imp = true := by decide +kernel
def t_T4_0_imp : E3HTree := E3HTree.leaf
theorem T4_0_imp_kill : chkTileKillE3 E3UD_BLc10267k75n039_ip.T4_0 t_T4_0_imp = true := by decide +kernel
def t_T0_0_imm : E3HTree := E3HTree.leaf
theorem T0_0_imm_kill : chkTileKillE3 E3UD_BLc10267k75n039_im.T0_0 t_T0_0_imm = true := by decide +kernel
def t_T1_0_imm : E3HTree := E3HTree.leaf
theorem T1_0_imm_kill : chkTileKillE3 E3UD_BLc10267k75n039_im.T1_0 t_T1_0_imm = true := by decide +kernel
def t_T2_0_imm : E3HTree := E3HTree.leaf
theorem T2_0_imm_kill : chkTileKillE3 E3UD_BLc10267k75n039_im.T2_0 t_T2_0_imm = true := by decide +kernel
def t_T3_0_imm : E3HTree := E3HTree.leaf
theorem T3_0_imm_kill : chkTileKillE3 E3UD_BLc10267k75n039_im.T3_0 t_T3_0_imm = true := by decide +kernel
def t_T4_0_imm : E3HTree := E3HTree.leaf
theorem T4_0_imm_kill : chkTileKillE3 E3UD_BLc10267k75n039_im.T4_0 t_T4_0_imm = true := by decide +kernel
def t_T0_0_ip2 : E3HTree := E3HTree.leaf
theorem T0_0_ip2_kill : chkTileKillE3 E3UD_BLc10267k75n039_iq.T0_0 t_T0_0_ip2 = true := by decide +kernel
def t_T1_0_ip2 : E3HTree := E3HTree.leaf
theorem T1_0_ip2_kill : chkTileKillE3 E3UD_BLc10267k75n039_iq.T1_0 t_T1_0_ip2 = true := by decide +kernel
def t_T2_0_ip2 : E3HTree := E3HTree.leaf
theorem T2_0_ip2_kill : chkTileKillE3 E3UD_BLc10267k75n039_iq.T2_0 t_T2_0_ip2 = true := by decide +kernel
def t_T3_0_ip2 : E3HTree := E3HTree.leaf
theorem T3_0_ip2_kill : chkTileKillE3 E3UD_BLc10267k75n039_iq.T3_0 t_T3_0_ip2 = true := by decide +kernel
def t_T4_0_ip2 : E3HTree := E3HTree.leaf
theorem T4_0_ip2_kill : chkTileKillE3 E3UD_BLc10267k75n039_iq.T4_0 t_T4_0_ip2 = true := by decide +kernel
def t_T0_0_im2 : E3HTree := E3HTree.leaf
theorem T0_0_im2_kill : chkTileKillE3 E3UD_BLc10267k75n039_jq.T0_0 t_T0_0_im2 = true := by decide +kernel
def t_T1_0_im2 : E3HTree := E3HTree.leaf
theorem T1_0_im2_kill : chkTileKillE3 E3UD_BLc10267k75n039_jq.T1_0 t_T1_0_im2 = true := by decide +kernel
def t_T2_0_im2 : E3HTree := E3HTree.leaf
theorem T2_0_im2_kill : chkTileKillE3 E3UD_BLc10267k75n039_jq.T2_0 t_T2_0_im2 = true := by decide +kernel
def t_T3_0_im2 : E3HTree := E3HTree.leaf
theorem T3_0_im2_kill : chkTileKillE3 E3UD_BLc10267k75n039_jq.T3_0 t_T3_0_im2 = true := by decide +kernel
def t_T4_0_im2 : E3HTree := E3HTree.leaf
theorem T4_0_im2_kill : chkTileKillE3 E3UD_BLc10267k75n039_jq.T4_0 t_T4_0_im2 = true := by decide +kernel

noncomputable def tiles0 : List TTile := [E3UD_BLc10267k75n039_rp.T0_0, E3UD_BLc10267k75n039_rp.T1_0, E3UD_BLc10267k75n039_rp.T2_0, E3UD_BLc10267k75n039_rp.T3_0, E3UD_BLc10267k75n039_rp.T4_0, E3UD_BLc10267k75n039_rm.T0_0, E3UD_BLc10267k75n039_rm.T1_0, E3UD_BLc10267k75n039_rm.T2_0, E3UD_BLc10267k75n039_rm.T3_0, E3UD_BLc10267k75n039_rm.T4_0, E3UD_BLc10267k75n039_ip.T0_0, E3UD_BLc10267k75n039_ip.T1_0, E3UD_BLc10267k75n039_ip.T2_0, E3UD_BLc10267k75n039_ip.T3_0, E3UD_BLc10267k75n039_ip.T4_0, E3UD_BLc10267k75n039_im.T0_0, E3UD_BLc10267k75n039_im.T1_0, E3UD_BLc10267k75n039_im.T2_0, E3UD_BLc10267k75n039_im.T3_0, E3UD_BLc10267k75n039_im.T4_0, E3UD_BLc10267k75n039_iq.T0_0, E3UD_BLc10267k75n039_iq.T1_0, E3UD_BLc10267k75n039_iq.T2_0, E3UD_BLc10267k75n039_iq.T3_0, E3UD_BLc10267k75n039_iq.T4_0, E3UD_BLc10267k75n039_jq.T0_0, E3UD_BLc10267k75n039_jq.T1_0, E3UD_BLc10267k75n039_jq.T2_0, E3UD_BLc10267k75n039_jq.T3_0, E3UD_BLc10267k75n039_jq.T4_0]
theorem kill0 : ∀ T ∈ tiles0, ∃ t : E3HTree, chkTileKillE3 T t = true :=
  List.forall_mem_cons.mpr ⟨⟨t_T0_0_rep, T0_0_rep_kill⟩, List.forall_mem_cons.mpr ⟨⟨t_T1_0_rep, T1_0_rep_kill⟩, List.forall_mem_cons.mpr ⟨⟨t_T2_0_rep, T2_0_rep_kill⟩, List.forall_mem_cons.mpr ⟨⟨t_T3_0_rep, T3_0_rep_kill⟩, List.forall_mem_cons.mpr ⟨⟨t_T4_0_rep, T4_0_rep_kill⟩, List.forall_mem_cons.mpr ⟨⟨t_T0_0_rem, T0_0_rem_kill⟩, List.forall_mem_cons.mpr ⟨⟨t_T1_0_rem, T1_0_rem_kill⟩, List.forall_mem_cons.mpr ⟨⟨t_T2_0_rem, T2_0_rem_kill⟩, List.forall_mem_cons.mpr ⟨⟨t_T3_0_rem, T3_0_rem_kill⟩, List.forall_mem_cons.mpr ⟨⟨t_T4_0_rem, T4_0_rem_kill⟩, List.forall_mem_cons.mpr ⟨⟨t_T0_0_imp, T0_0_imp_kill⟩, List.forall_mem_cons.mpr ⟨⟨t_T1_0_imp, T1_0_imp_kill⟩, List.forall_mem_cons.mpr ⟨⟨t_T2_0_imp, T2_0_imp_kill⟩, List.forall_mem_cons.mpr ⟨⟨t_T3_0_imp, T3_0_imp_kill⟩, List.forall_mem_cons.mpr ⟨⟨t_T4_0_imp, T4_0_imp_kill⟩, List.forall_mem_cons.mpr ⟨⟨t_T0_0_imm, T0_0_imm_kill⟩, List.forall_mem_cons.mpr ⟨⟨t_T1_0_imm, T1_0_imm_kill⟩, List.forall_mem_cons.mpr ⟨⟨t_T2_0_imm, T2_0_imm_kill⟩, List.forall_mem_cons.mpr ⟨⟨t_T3_0_imm, T3_0_imm_kill⟩, List.forall_mem_cons.mpr ⟨⟨t_T4_0_imm, T4_0_imm_kill⟩, List.forall_mem_cons.mpr ⟨⟨t_T0_0_ip2, T0_0_ip2_kill⟩, List.forall_mem_cons.mpr ⟨⟨t_T1_0_ip2, T1_0_ip2_kill⟩, List.forall_mem_cons.mpr ⟨⟨t_T2_0_ip2, T2_0_ip2_kill⟩, List.forall_mem_cons.mpr ⟨⟨t_T3_0_ip2, T3_0_ip2_kill⟩, List.forall_mem_cons.mpr ⟨⟨t_T4_0_ip2, T4_0_ip2_kill⟩, List.forall_mem_cons.mpr ⟨⟨t_T0_0_im2, T0_0_im2_kill⟩, List.forall_mem_cons.mpr ⟨⟨t_T1_0_im2, T1_0_im2_kill⟩, List.forall_mem_cons.mpr ⟨⟨t_T2_0_im2, T2_0_im2_kill⟩, List.forall_mem_cons.mpr ⟨⟨t_T3_0_im2, T3_0_im2_kill⟩, List.forall_mem_cons.mpr ⟨⟨t_T4_0_im2, T4_0_im2_kill⟩, fun _ h => False.elim (List.not_mem_nil h)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

noncomputable def tiles : List TTile := tiles0
theorem col_kill : ∀ T ∈ tiles, ∃ t : E3HTree, chkTileKillE3 T t = true := kill0

end H2E3KT_BLc10267k75n039

#print axioms H2E3KT_BLc10267k75n039.col_kill

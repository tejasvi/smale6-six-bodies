import HS2ChS12ft108_30
import HS2ChS12ft108_31
import HS2ChS12ft108_32
import HS2ChS12ft108_33

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! HS2ChS12ft108_3 (hpSeam2, sheet_chunk_emit_v9): assembly of the four parts of seed S12 variant ft sub-box 108 path 3. -/

noncomputable section

namespace HS2
open HS1U HS1

def T_S12_ft_4_108_3 : TT2 :=
  (TT2.sp T_S12_ft_4_108_30 T_S12_ft_4_108_31 T_S12_ft_4_108_32 T_S12_ft_4_108_33)

theorem cov_T_S12_ft_4_108_3 (hl : ∀ b ∈ leftsTT2 (chC (chC (chC (chC (chC ⟨0, 0⟩ (3 * 2 ^ 47) false true) ((3 * 2 ^ 47) / 2) true true) (((3 * 2 ^ 47) / 2) / 2) true false) ((((3 * 2 ^ 47) / 2) / 2) / 2) false false) (((((3 * 2 ^ 47) / 2) / 2) / 2) / 2) true true) (((((((3 * 2 ^ 47) / 2) / 2) / 2) / 2) / 2)) T_S12_ft_4_108_3, CovT 48 ((1 : ℝ) / 4) ((1073 : ℝ) / 4096) k2_S12 k2p_S12 k3_S12 k3p_S12 false true boxesS12 b.1 b.2) :
    CovT 48 ((1 : ℝ) / 4) ((1073 : ℝ) / 4096) k2_S12 k2p_S12 k3_S12 k3p_S12 false true boxesS12 (chC (chC (chC (chC (chC ⟨0, 0⟩ (3 * 2 ^ 47) false true) ((3 * 2 ^ 47) / 2) true true) (((3 * 2 ^ 47) / 2) / 2) true false) ((((3 * 2 ^ 47) / 2) / 2) / 2) false false) (((((3 * 2 ^ 47) / 2) / 2) / 2) / 2) true true) (((((((3 * 2 ^ 47) / 2) / 2) / 2) / 2) / 2)) :=
  (covT_split 48 ((1 : ℝ) / 4) ((1073 : ℝ) / 4096) k2_S12 k2p_S12 k3_S12 k3p_S12 false true boxesS12 (chC (chC (chC (chC (chC ⟨0, 0⟩ (3 * 2 ^ 47) false true) ((3 * 2 ^ 47) / 2) true true) (((3 * 2 ^ 47) / 2) / 2) true false) ((((3 * 2 ^ 47) / 2) / 2) / 2) false false) (((((3 * 2 ^ 47) / 2) / 2) / 2) / 2) true true) (((((((3 * 2 ^ 47) / 2) / 2) / 2) / 2) / 2)) (by decide)
    (cov_T_S12_ft_4_108_30 (fun bb hb => hl bb (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (hb)))))))))
    (cov_T_S12_ft_4_108_31 (fun bb hb => hl bb (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr (hb)))))))))
    (cov_T_S12_ft_4_108_32 (fun bb hb => hl bb (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr (hb)))))))
    (cov_T_S12_ft_4_108_33 (fun bb hb => hl bb (List.mem_append.2 (Or.inr (hb))))))

end HS2

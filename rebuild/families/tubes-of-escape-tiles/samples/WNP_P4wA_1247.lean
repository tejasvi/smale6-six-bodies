import WUD_P4wA_1247_rp
import WUC_P4wA_1247_rp_00
import WUD_P4wA_1247_rm
import WUC_P4wA_1247_rm_00
import WUD_P4wA_1247_ip
import WUC_P4wA_1247_ip_00
import WUD_P4wA_1247_im
import WUC_P4wA_1247_im_00
import WallTubeColN3c_p1hE1f1_v1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-! WNP_P4wA_1247 (p1hE1f1, py/emit_colpf_n1.py): column facts (N orientation) of h4s2port class-1 E1 escape tube column e1c0_P4_wallA row 1247:
tile / face records (h4s2port WUD literals) with `chkRecN` from the emitted check theorems, decided arm checks, `colFacts : ColFactsN arms LO HI KA KB`
(closed, bounded zero fibres, cover off `E_innerN arms`). -/

noncomputable section

namespace WNP_P4wA_1247

open HpureE3Zone2 WallCE WallE1 WallTube WallTube2 WallTube3 WallTubeE1 WallTubeColX WallTubeColX3

theorem andL {a b : Bool} (h : (a && b) = true) : a = true := by cases a <;> simp_all
theorem andR {a b : Bool} (h : (a && b) = true) : b = true := by cases a <;> cases b <;> simp_all

/-! ### arm re+ (dir 0), data WUD_P4wA_1247_rp -/

noncomputable def rp_R0_0 : TRec := ⟨WUD_P4wA_1247_rp.T0_0, WUD_P4wA_1247_rp.V0_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (33554432) (41943040) (-33554432) (-33554432), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (33554432) (41943040) (33554432) (33554432), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (41943040) (41943040) (-33554432) (33554432), WUD_P4wA_1247_rp.F0, 1, 0, 0⟩,
    ⟨3, CBall.mk (123446755328) (123446755328) (0) (0), CBall.mk (33554432) (41943040) (-33554432) (33554432), WUD_P4wA_1247_rp.T0_1, 0, 0, 1⟩]⟩

theorem rp_R0_0_ok : chkRecN (445281771958) (449379210538) rp_R0_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T0_0_all))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T0_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rp_00.T0_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rp_00.T0_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.T0_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.T0_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩)

noncomputable def rp_R0_1 : TRec := ⟨WUD_P4wA_1247_rp.T0_1, WUD_P4wA_1247_rp.V0_1, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (33554432) (41943040) (-33554432) (-33554432), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (33554432) (41943040) (33554432) (33554432), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (41943040) (41943040) (-33554432) (33554432), WUD_P4wA_1247_rp.F1, 1, 1, 0⟩,
    ⟨3, CBall.mk (123446755328) (123446755328) (0) (0), CBall.mk (33554432) (41943040) (-33554432) (33554432), WUD_P4wA_1247_rp.T0_0, 0, 0, 0⟩]⟩

theorem rp_R0_1_ok : chkRecN (445281771958) (449379210538) rp_R0_1 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T0_1_all))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T0_1_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rp_00.T0_1_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rp_00.T0_1_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.T0_1_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.T0_1_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩)

noncomputable def rp_row0 : List TRec := [rp_R0_0, rp_R0_1]

theorem rp_row0_ok : ∀ r ∈ rp_row0, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rp_R0_0_ok, List.forall_mem_cons.2 ⟨rp_R0_1_ok, forall_nil'⟩⟩

noncomputable def rp_R1_0 : TRec := ⟨WUD_P4wA_1247_rp.T1_0, WUD_P4wA_1247_rp.V1_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (41943040) (52428800) (-41943040) (-41943040), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (41943040) (52428800) (41943040) (41943040), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (41943040) (41943040) (-41943040) (-33554432), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (41943040) (41943040) (33554432) (41943040), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (41943040) (41943040) (-33554432) (33554432), WUD_P4wA_1247_rp.F0, 1, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (52428800) (52428800) (-41943040) (41943040), WUD_P4wA_1247_rp.F2, 1, 2, 0⟩,
    ⟨3, CBall.mk (123446755328) (123446755328) (0) (0), CBall.mk (41943040) (52428800) (-41943040) (41943040), WUD_P4wA_1247_rp.T1_1, 0, 1, 1⟩]⟩

theorem rp_R1_0_ok : chkRecN (445281771958) (449379210538) rp_R1_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T1_0_all)))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T1_0_all)))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T1_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T1_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T1_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rp_00.T1_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rp_00.T1_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.T1_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.T1_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rp_R1_1 : TRec := ⟨WUD_P4wA_1247_rp.T1_1, WUD_P4wA_1247_rp.V1_1, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (41943040) (52428800) (-41943040) (-41943040), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (41943040) (52428800) (41943040) (41943040), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (41943040) (41943040) (-41943040) (-33554432), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (41943040) (41943040) (33554432) (41943040), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (41943040) (41943040) (-33554432) (33554432), WUD_P4wA_1247_rp.F1, 1, 1, 0⟩,
    ⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (52428800) (52428800) (-41943040) (41943040), WUD_P4wA_1247_rp.F3, 1, 3, 0⟩,
    ⟨3, CBall.mk (123446755328) (123446755328) (0) (0), CBall.mk (41943040) (52428800) (-41943040) (41943040), WUD_P4wA_1247_rp.T1_0, 0, 1, 0⟩]⟩

theorem rp_R1_1_ok : chkRecN (445281771958) (449379210538) rp_R1_1 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T1_1_all)))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T1_1_all)))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T1_1_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T1_1_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T1_1_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rp_00.T1_1_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rp_00.T1_1_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.T1_1_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.T1_1_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rp_row1 : List TRec := [rp_R1_0, rp_R1_1]

theorem rp_row1_ok : ∀ r ∈ rp_row1, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rp_R1_0_ok, List.forall_mem_cons.2 ⟨rp_R1_1_ok, forall_nil'⟩⟩

noncomputable def rp_R2_0 : TRec := ⟨WUD_P4wA_1247_rp.T2_0, WUD_P4wA_1247_rp.V2_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (52428800) (65536000) (-52428800) (-52428800), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (52428800) (65536000) (52428800) (52428800), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (52428800) (52428800) (-52428800) (-41943040), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (52428800) (52428800) (41943040) (52428800), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (52428800) (52428800) (-41943040) (41943040), WUD_P4wA_1247_rp.F2, 1, 2, 0⟩,
    ⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (65536000) (65536000) (-52428800) (52428800), WUD_P4wA_1247_rp.F6, 1, 6, 0⟩,
    ⟨3, CBall.mk (123446755328) (123446755328) (0) (0), CBall.mk (52428800) (65536000) (-52428800) (52428800), WUD_P4wA_1247_rp.T2_1, 0, 2, 1⟩]⟩

theorem rp_R2_0_ok : chkRecN (445281771958) (449379210538) rp_R2_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T2_0_all)))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T2_0_all)))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T2_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T2_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T2_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rp_00.T2_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rp_00.T2_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.T2_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.T2_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rp_R2_1 : TRec := ⟨WUD_P4wA_1247_rp.T2_1, WUD_P4wA_1247_rp.V2_1, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (52428800) (65536000) (-52428800) (-52428800), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (52428800) (65536000) (52428800) (52428800), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (52428800) (52428800) (-52428800) (-41943040), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (52428800) (52428800) (41943040) (52428800), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (52428800) (52428800) (-41943040) (41943040), WUD_P4wA_1247_rp.F3, 1, 3, 0⟩,
    ⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (65536000) (65536000) (-52428800) (52428800), WUD_P4wA_1247_rp.F7, 1, 7, 0⟩,
    ⟨3, CBall.mk (123446755328) (123446755328) (0) (0), CBall.mk (52428800) (65536000) (-52428800) (52428800), WUD_P4wA_1247_rp.T2_0, 0, 2, 0⟩]⟩

theorem rp_R2_1_ok : chkRecN (445281771958) (449379210538) rp_R2_1 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T2_1_all)))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T2_1_all)))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T2_1_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T2_1_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T2_1_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rp_00.T2_1_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rp_00.T2_1_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.T2_1_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.T2_1_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rp_row2 : List TRec := [rp_R2_0, rp_R2_1]

theorem rp_row2_ok : ∀ r ∈ rp_row2, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rp_R2_0_ok, List.forall_mem_cons.2 ⟨rp_R2_1_ok, forall_nil'⟩⟩

noncomputable def rp_R3_0 : TRec := ⟨WUD_P4wA_1247_rp.T3_0, WUD_P4wA_1247_rp.V3_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (65536000) (81920000) (-65536000) (-65536000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (65536000) (81920000) (65536000) (65536000), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (65536000) (65536000) (-65536000) (-52428800), WUD_P4wA_1247_rp.F4, 1, 4, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (65536000) (65536000) (52428800) (65536000), WUD_P4wA_1247_rp.F5, 1, 5, 0⟩,
    ⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (65536000) (65536000) (-52428800) (52428800), WUD_P4wA_1247_rp.F6, 1, 6, 0⟩,
    ⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (65536000) (65536000) (-52428800) (52428800), WUD_P4wA_1247_rp.F7, 1, 7, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (81920000) (81920000) (-65536000) (65536000), WUD_P4wA_1247_rp.F8, 1, 8, 0⟩]⟩

theorem rp_R3_0_ok : chkRecN (445281771958) (449379210538) rp_R3_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T3_0_all)))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T3_0_all)))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T3_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T3_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T3_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rp_00.T3_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rp_00.T3_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.T3_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.T3_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rp_row3 : List TRec := [rp_R3_0]

theorem rp_row3_ok : ∀ r ∈ rp_row3, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rp_R3_0_ok, forall_nil'⟩

noncomputable def rp_R4_0 : TRec := ⟨WUD_P4wA_1247_rp.T4_0, WUD_P4wA_1247_rp.V4_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (81920000) (102400000) (-81920000) (-81920000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (81920000) (102400000) (81920000) (81920000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (81920000) (81920000) (-81920000) (-65536000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (81920000) (81920000) (65536000) (81920000), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (81920000) (81920000) (-65536000) (65536000), WUD_P4wA_1247_rp.F8, 1, 8, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (102400000) (102400000) (-81920000) (81920000), WUD_P4wA_1247_rp.F9, 1, 9, 0⟩]⟩

theorem rp_R4_0_ok : chkRecN (445281771958) (449379210538) rp_R4_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T4_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T4_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T4_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T4_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rp_00.T4_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rp_00.T4_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.T4_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.T4_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rp_row4 : List TRec := [rp_R4_0]

theorem rp_row4_ok : ∀ r ∈ rp_row4, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rp_R4_0_ok, forall_nil'⟩

noncomputable def rp_R5_0 : TRec := ⟨WUD_P4wA_1247_rp.T5_0, WUD_P4wA_1247_rp.V5_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (102400000) (128000000) (-102400000) (-102400000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (102400000) (128000000) (102400000) (102400000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (102400000) (102400000) (-102400000) (-81920000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (102400000) (102400000) (81920000) (102400000), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (102400000) (102400000) (-81920000) (81920000), WUD_P4wA_1247_rp.F9, 1, 9, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (128000000) (128000000) (-102400000) (102400000), WUD_P4wA_1247_rp.F10, 1, 10, 0⟩]⟩

theorem rp_R5_0_ok : chkRecN (445281771958) (449379210538) rp_R5_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T5_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T5_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T5_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T5_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rp_00.T5_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rp_00.T5_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.T5_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.T5_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rp_row5 : List TRec := [rp_R5_0]

theorem rp_row5_ok : ∀ r ∈ rp_row5, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rp_R5_0_ok, forall_nil'⟩

noncomputable def rp_R6_0 : TRec := ⟨WUD_P4wA_1247_rp.T6_0, WUD_P4wA_1247_rp.V6_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (128000000) (160000000) (-128000000) (-128000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (128000000) (160000000) (128000000) (128000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (128000000) (128000000) (-128000000) (-102400000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (128000000) (128000000) (102400000) (128000000), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (128000000) (128000000) (-102400000) (102400000), WUD_P4wA_1247_rp.F10, 1, 10, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (160000000) (160000000) (-128000000) (128000000), WUD_P4wA_1247_rp.F11, 1, 11, 0⟩]⟩

theorem rp_R6_0_ok : chkRecN (445281771958) (449379210538) rp_R6_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T6_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T6_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T6_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T6_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rp_00.T6_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rp_00.T6_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.T6_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.T6_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rp_row6 : List TRec := [rp_R6_0]

theorem rp_row6_ok : ∀ r ∈ rp_row6, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rp_R6_0_ok, forall_nil'⟩

noncomputable def rp_R7_0 : TRec := ⟨WUD_P4wA_1247_rp.T7_0, WUD_P4wA_1247_rp.V7_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (160000000) (200000000) (-160000000) (-160000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (160000000) (200000000) (160000000) (160000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (160000000) (160000000) (-160000000) (-128000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (160000000) (160000000) (128000000) (160000000), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (160000000) (160000000) (-128000000) (128000000), WUD_P4wA_1247_rp.F11, 1, 11, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (200000000) (200000000) (-160000000) (160000000), WUD_P4wA_1247_rp.F12, 1, 12, 0⟩]⟩

theorem rp_R7_0_ok : chkRecN (445281771958) (449379210538) rp_R7_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T7_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T7_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T7_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T7_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rp_00.T7_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rp_00.T7_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.T7_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.T7_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rp_row7 : List TRec := [rp_R7_0]

theorem rp_row7_ok : ∀ r ∈ rp_row7, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rp_R7_0_ok, forall_nil'⟩

noncomputable def rp_R8_0 : TRec := ⟨WUD_P4wA_1247_rp.T8_0, WUD_P4wA_1247_rp.V8_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (200000000) (250000000) (-200000000) (-200000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (200000000) (250000000) (200000000) (200000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (200000000) (200000000) (-200000000) (-160000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (200000000) (200000000) (160000000) (200000000), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (200000000) (200000000) (-160000000) (160000000), WUD_P4wA_1247_rp.F12, 1, 12, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (250000000) (250000000) (-200000000) (200000000), WUD_P4wA_1247_rp.F13, 1, 13, 0⟩]⟩

theorem rp_R8_0_ok : chkRecN (445281771958) (449379210538) rp_R8_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T8_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T8_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T8_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T8_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rp_00.T8_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rp_00.T8_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.T8_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.T8_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rp_row8 : List TRec := [rp_R8_0]

theorem rp_row8_ok : ∀ r ∈ rp_row8, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rp_R8_0_ok, forall_nil'⟩

noncomputable def rp_R9_0 : TRec := ⟨WUD_P4wA_1247_rp.T9_0, WUD_P4wA_1247_rp.V9_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (250000000) (312500000) (-250000000) (-250000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (250000000) (312500000) (250000000) (250000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (250000000) (250000000) (-250000000) (-200000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (250000000) (250000000) (200000000) (250000000), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (250000000) (250000000) (-200000000) (200000000), WUD_P4wA_1247_rp.F13, 1, 13, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (312500000) (312500000) (-250000000) (250000000), WUD_P4wA_1247_rp.F14, 1, 14, 0⟩]⟩

theorem rp_R9_0_ok : chkRecN (445281771958) (449379210538) rp_R9_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T9_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T9_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T9_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T9_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rp_00.T9_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rp_00.T9_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.T9_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.T9_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rp_row9 : List TRec := [rp_R9_0]

theorem rp_row9_ok : ∀ r ∈ rp_row9, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rp_R9_0_ok, forall_nil'⟩

noncomputable def rp_R10_0 : TRec := ⟨WUD_P4wA_1247_rp.T10_0, WUD_P4wA_1247_rp.V10_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (312500000) (390625000) (-312500000) (-312500000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (312500000) (390625000) (312500000) (312500000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (312500000) (312500000) (-312500000) (-250000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (312500000) (312500000) (250000000) (312500000), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (312500000) (312500000) (-250000000) (250000000), WUD_P4wA_1247_rp.F14, 1, 14, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (390625000) (390625000) (-312500000) (312500000), WUD_P4wA_1247_rp.F15, 1, 15, 0⟩]⟩

theorem rp_R10_0_ok : chkRecN (445281771958) (449379210538) rp_R10_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T10_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T10_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T10_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T10_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rp_00.T10_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rp_00.T10_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.T10_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.T10_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rp_row10 : List TRec := [rp_R10_0]

theorem rp_row10_ok : ∀ r ∈ rp_row10, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rp_R10_0_ok, forall_nil'⟩

noncomputable def rp_R11_0 : TRec := ⟨WUD_P4wA_1247_rp.T11_0, WUD_P4wA_1247_rp.V11_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (390625000) (488281250) (-390625000) (-390625000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (390625000) (488281250) (390625000) (390625000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (390625000) (390625000) (-390625000) (-312500000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (390625000) (390625000) (312500000) (390625000), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (390625000) (390625000) (-312500000) (312500000), WUD_P4wA_1247_rp.F15, 1, 15, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (488281250) (488281250) (-390625000) (390625000), WUD_P4wA_1247_rp.F16, 1, 16, 0⟩]⟩

theorem rp_R11_0_ok : chkRecN (445281771958) (449379210538) rp_R11_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T11_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T11_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T11_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T11_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rp_00.T11_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rp_00.T11_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.T11_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.T11_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rp_row11 : List TRec := [rp_R11_0]

theorem rp_row11_ok : ∀ r ∈ rp_row11, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rp_R11_0_ok, forall_nil'⟩

noncomputable def rp_R12_0 : TRec := ⟨WUD_P4wA_1247_rp.T12_0, WUD_P4wA_1247_rp.V12_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (488281250) (610351562) (-488281248) (-488281248), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (488281250) (610351562) (488281248) (488281248), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (488281250) (488281250) (-488281248) (-390625000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (488281250) (488281250) (390625000) (488281248), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (488281250) (488281250) (-390625000) (390625000), WUD_P4wA_1247_rp.F16, 1, 16, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (610351562) (610351562) (-488281248) (488281248), WUD_P4wA_1247_rp.F17, 1, 17, 0⟩]⟩

theorem rp_R12_0_ok : chkRecN (445281771958) (449379210538) rp_R12_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T12_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T12_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T12_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T12_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rp_00.T12_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rp_00.T12_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.T12_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.T12_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rp_row12 : List TRec := [rp_R12_0]

theorem rp_row12_ok : ∀ r ∈ rp_row12, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rp_R12_0_ok, forall_nil'⟩

noncomputable def rp_R13_0 : TRec := ⟨WUD_P4wA_1247_rp.T13_0, WUD_P4wA_1247_rp.V13_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (610351562) (762939452) (-610351560) (-610351560), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (610351562) (762939452) (610351560) (610351560), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (610351562) (610351562) (-610351560) (-488281248), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (610351562) (610351562) (488281248) (610351560), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (610351562) (610351562) (-488281248) (488281248), WUD_P4wA_1247_rp.F17, 1, 17, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (762939452) (762939452) (-610351560) (610351560), WUD_P4wA_1247_rp.F18, 1, 18, 0⟩]⟩

theorem rp_R13_0_ok : chkRecN (445281771958) (449379210538) rp_R13_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T13_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T13_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T13_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T13_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rp_00.T13_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rp_00.T13_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.T13_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.T13_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rp_row13 : List TRec := [rp_R13_0]

theorem rp_row13_ok : ∀ r ∈ rp_row13, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rp_R13_0_ok, forall_nil'⟩

noncomputable def rp_R14_0 : TRec := ⟨WUD_P4wA_1247_rp.T14_0, WUD_P4wA_1247_rp.V14_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (762939452) (953674315) (-762939452) (-762939452), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (762939452) (953674315) (762939452) (762939452), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (762939452) (762939452) (-762939452) (-610351560), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (762939452) (762939452) (610351560) (762939452), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (762939452) (762939452) (-610351560) (610351560), WUD_P4wA_1247_rp.F18, 1, 18, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (953674315) (953674315) (-762939452) (762939452), WUD_P4wA_1247_rp.F19, 1, 19, 0⟩]⟩

theorem rp_R14_0_ok : chkRecN (445281771958) (449379210538) rp_R14_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T14_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T14_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T14_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T14_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rp_00.T14_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rp_00.T14_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.T14_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.T14_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rp_row14 : List TRec := [rp_R14_0]

theorem rp_row14_ok : ∀ r ∈ rp_row14, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rp_R14_0_ok, forall_nil'⟩

noncomputable def rp_R15_0 : TRec := ⟨WUD_P4wA_1247_rp.T15_0, WUD_P4wA_1247_rp.V15_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (953674315) (1192092893) (-953674312) (-953674312), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (953674315) (1192092893) (953674312) (953674312), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (953674315) (953674315) (-953674312) (-762939452), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (953674315) (953674315) (762939452) (953674312), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (953674315) (953674315) (-762939452) (762939452), WUD_P4wA_1247_rp.F19, 1, 19, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1192092893) (1192092893) (-953674312) (953674312), WUD_P4wA_1247_rp.F20, 1, 20, 0⟩]⟩

theorem rp_R15_0_ok : chkRecN (445281771958) (449379210538) rp_R15_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T15_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T15_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T15_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T15_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rp_00.T15_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rp_00.T15_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.T15_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.T15_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rp_row15 : List TRec := [rp_R15_0]

theorem rp_row15_ok : ∀ r ∈ rp_row15, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rp_R15_0_ok, forall_nil'⟩

noncomputable def rp_R16_0 : TRec := ⟨WUD_P4wA_1247_rp.T16_0, WUD_P4wA_1247_rp.V16_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1192092893) (1490116116) (-1192092892) (-1192092892), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1192092893) (1490116116) (1192092892) (1192092892), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1192092893) (1192092893) (-1192092892) (-953674312), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1192092893) (1192092893) (953674312) (1192092892), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1192092893) (1192092893) (-953674312) (953674312), WUD_P4wA_1247_rp.F20, 1, 20, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1490116116) (1490116116) (-1192092892) (1192092892), WUD_P4wA_1247_rp.F21, 1, 21, 0⟩]⟩

theorem rp_R16_0_ok : chkRecN (445281771958) (449379210538) rp_R16_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T16_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T16_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T16_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T16_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rp_00.T16_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rp_00.T16_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.T16_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.T16_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rp_row16 : List TRec := [rp_R16_0]

theorem rp_row16_ok : ∀ r ∈ rp_row16, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rp_R16_0_ok, forall_nil'⟩

noncomputable def rp_R17_0 : TRec := ⟨WUD_P4wA_1247_rp.T17_0, WUD_P4wA_1247_rp.V17_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1490116116) (1862645145) (-1490116116) (-1490116116), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1490116116) (1862645145) (1490116116) (1490116116), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1490116116) (1490116116) (-1490116116) (-1192092892), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1490116116) (1490116116) (1192092892) (1490116116), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1490116116) (1490116116) (-1192092892) (1192092892), WUD_P4wA_1247_rp.F21, 1, 21, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1862645145) (1862645145) (-1490116116) (1490116116), WUD_P4wA_1247_rp.F22, 1, 22, 0⟩]⟩

theorem rp_R17_0_ok : chkRecN (445281771958) (449379210538) rp_R17_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T17_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T17_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T17_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T17_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rp_00.T17_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rp_00.T17_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.T17_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.T17_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rp_row17 : List TRec := [rp_R17_0]

theorem rp_row17_ok : ∀ r ∈ rp_row17, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rp_R17_0_ok, forall_nil'⟩

noncomputable def rp_R18_0 : TRec := ⟨WUD_P4wA_1247_rp.T18_0, WUD_P4wA_1247_rp.V18_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1862645145) (2328306431) (-1862645144) (-1862645144), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1862645145) (2328306431) (1862645144) (1862645144), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1862645145) (1862645145) (-1862645144) (-1490116116), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1862645145) (1862645145) (1490116116) (1862645144), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1862645145) (1862645145) (-1490116116) (1490116116), WUD_P4wA_1247_rp.F22, 1, 22, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (2328306431) (2328306431) (-1862645144) (1862645144), WUD_P4wA_1247_rp.F23, 1, 23, 0⟩]⟩

theorem rp_R18_0_ok : chkRecN (445281771958) (449379210538) rp_R18_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T18_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T18_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T18_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T18_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rp_00.T18_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rp_00.T18_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.T18_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.T18_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rp_row18 : List TRec := [rp_R18_0]

theorem rp_row18_ok : ∀ r ∈ rp_row18, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rp_R18_0_ok, forall_nil'⟩

noncomputable def rp_R19_0 : TRec := ⟨WUD_P4wA_1247_rp.T19_0, WUD_P4wA_1247_rp.V19_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (2328306431) (2910383038) (-2328306428) (-2328306428), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (2328306431) (2910383038) (2328306428) (2328306428), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (2328306431) (2328306431) (-2328306428) (-1862645144), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (2328306431) (2328306431) (1862645144) (2328306428), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (2328306431) (2328306431) (-1862645144) (1862645144), WUD_P4wA_1247_rp.F23, 1, 23, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (2910383038) (2910383038) (-2328306428) (-1455191518), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (2910383038) (2910383038) (1455191518) (2328306428), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (2910383038) (2910383038) (-1455191518) (1455191518), WUD_P4wA_1247_rp.F24, 1, 24, 0⟩]⟩

theorem rp_R19_0_ok : chkRecN (445281771958) (449379210538) rp_R19_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T19_0_all))))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T19_0_all))))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T19_0_all)))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T19_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T19_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T19_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rp_00.T19_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rp_00.T19_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.T19_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.T19_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rp_row19 : List TRec := [rp_R19_0]

theorem rp_row19_ok : ∀ r ∈ rp_row19, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rp_R19_0_ok, forall_nil'⟩

noncomputable def rp_R20_0 : TRec := ⟨WUD_P4wA_1247_rp.T20_0, WUD_P4wA_1247_rp.V20_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (2910383038) (3637978797) (-1455191518) (-1455191518), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (2910383038) (3637978797) (1455191518) (1455191518), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (2910383038) (2910383038) (-1455191518) (1455191518), WUD_P4wA_1247_rp.F24, 1, 24, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (3637978797) (3637978797) (-1455191518) (-1313976998), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (3637978797) (3637978797) (1313976998) (1455191518), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (3637978797) (3637978797) (-1313976998) (1313976998), WUD_P4wA_1247_rp.T21_0, 0, 21, 0⟩]⟩

theorem rp_R20_0_ok : chkRecN (445281771958) (449379210538) rp_R20_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T20_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T20_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T20_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T20_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rp_00.T20_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rp_00.T20_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.T20_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.T20_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rp_row20 : List TRec := [rp_R20_0]

theorem rp_row20_ok : ∀ r ∈ rp_row20, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rp_R20_0_ok, forall_nil'⟩

noncomputable def rp_R21_0 : TRec := ⟨WUD_P4wA_1247_rp.T21_0, WUD_P4wA_1247_rp.V21_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (3637978797) (4294967296) (-1313976998) (-1313976998), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (3637978797) (4294967296) (1313976998) (1313976998), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (3637978797) (3637978797) (-1313976998) (1313976998), WUD_P4wA_1247_rp.T20_0, 0, 20, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (4294967296) (4294967296) (-1313976998) (-1073741824), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (4294967296) (4294967296) (1073741824) (1313976998), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (4294967296) (4294967296) (-1073741824) (1073741824), WUD_P4wA_1247_rp.T22_0, 0, 22, 0⟩]⟩

theorem rp_R21_0_ok : chkRecN (445281771958) (449379210538) rp_R21_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T21_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T21_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T21_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T21_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rp_00.T21_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rp_00.T21_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.T21_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.T21_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rp_row21 : List TRec := [rp_R21_0]

theorem rp_row21_ok : ∀ r ∈ rp_row21, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rp_R21_0_ok, forall_nil'⟩

noncomputable def rp_R22_0 : TRec := ⟨WUD_P4wA_1247_rp.T22_0, WUD_P4wA_1247_rp.V22_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (4294967296) (5368709120) (-1073741824) (-1073741824), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (4294967296) (5368709120) (1073741824) (1073741824), dTile, 0, 0, 0⟩,
    ⟨2, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (5368709120) (5368709120) (-1073741824) (1073741824), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (4294967296) (4294967296) (-1073741824) (1073741824), WUD_P4wA_1247_rp.T21_0, 0, 21, 0⟩]⟩

theorem rp_R22_0_ok : chkRecN (445281771958) (449379210538) rp_R22_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T22_0_all))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rp_00.T22_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rp_00.T22_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rp_00.T22_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.T22_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.T22_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩)

noncomputable def rp_row22 : List TRec := [rp_R22_0]

theorem rp_row22_ok : ∀ r ∈ rp_row22, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rp_R22_0_ok, forall_nil'⟩

noncomputable def rp_F0 : TRec := ⟨WUD_P4wA_1247_rp.F0, WUD_P4wA_1247_rp.VF0, [⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (41943040) (41943040) (-33554432) (33554432), WUD_P4wA_1247_rp.T0_0, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (41943040) (41943040) (-33554432) (33554432), WUD_P4wA_1247_rp.T1_0, 0, 1, 0⟩]⟩

theorem rp_F0_ok : chkRecN (445281771958) (449379210538) rp_F0 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rp_00.F0_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.F0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.F0_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rp_F1 : TRec := ⟨WUD_P4wA_1247_rp.F1, WUD_P4wA_1247_rp.VF1, [⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (41943040) (41943040) (-33554432) (33554432), WUD_P4wA_1247_rp.T0_1, 0, 0, 1⟩,
    ⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (41943040) (41943040) (-33554432) (33554432), WUD_P4wA_1247_rp.T1_1, 0, 1, 1⟩]⟩

theorem rp_F1_ok : chkRecN (445281771958) (449379210538) rp_F1 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rp_00.F1_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.F1_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.F1_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rp_F2 : TRec := ⟨WUD_P4wA_1247_rp.F2, WUD_P4wA_1247_rp.VF2, [⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (52428800) (52428800) (-41943040) (41943040), WUD_P4wA_1247_rp.T1_0, 0, 1, 0⟩,
    ⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (52428800) (52428800) (-41943040) (41943040), WUD_P4wA_1247_rp.T2_0, 0, 2, 0⟩]⟩

theorem rp_F2_ok : chkRecN (445281771958) (449379210538) rp_F2 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rp_00.F2_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.F2_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.F2_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rp_F3 : TRec := ⟨WUD_P4wA_1247_rp.F3, WUD_P4wA_1247_rp.VF3, [⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (52428800) (52428800) (-41943040) (41943040), WUD_P4wA_1247_rp.T1_1, 0, 1, 1⟩,
    ⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (52428800) (52428800) (-41943040) (41943040), WUD_P4wA_1247_rp.T2_1, 0, 2, 1⟩]⟩

theorem rp_F3_ok : chkRecN (445281771958) (449379210538) rp_F3 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rp_00.F3_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.F3_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.F3_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rp_F4 : TRec := ⟨WUD_P4wA_1247_rp.F4, WUD_P4wA_1247_rp.VF4, [⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (65536000) (65536000) (-65536000) (-52428800), dTile, 0, 0, 0⟩]⟩

theorem rp_F4_ok : chkRecN (445281771958) (449379210538) rp_F4 = true :=
  chkRecN_mk (andL (WUC_P4wA_1247_rp_00.F4_all))
    (List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.F4_all), fun _ h => absurd h (by simp)⟩)

noncomputable def rp_F5 : TRec := ⟨WUD_P4wA_1247_rp.F5, WUD_P4wA_1247_rp.VF5, [⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (65536000) (65536000) (52428800) (65536000), dTile, 0, 0, 0⟩]⟩

theorem rp_F5_ok : chkRecN (445281771958) (449379210538) rp_F5 = true :=
  chkRecN_mk (andL (WUC_P4wA_1247_rp_00.F5_all))
    (List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.F5_all), fun _ h => absurd h (by simp)⟩)

noncomputable def rp_F6 : TRec := ⟨WUD_P4wA_1247_rp.F6, WUD_P4wA_1247_rp.VF6, [⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (65536000) (65536000) (-52428800) (52428800), WUD_P4wA_1247_rp.T2_0, 0, 2, 0⟩,
    ⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (65536000) (65536000) (-52428800) (52428800), WUD_P4wA_1247_rp.T3_0, 0, 3, 0⟩]⟩

theorem rp_F6_ok : chkRecN (445281771958) (449379210538) rp_F6 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rp_00.F6_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.F6_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.F6_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rp_F7 : TRec := ⟨WUD_P4wA_1247_rp.F7, WUD_P4wA_1247_rp.VF7, [⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (65536000) (65536000) (-52428800) (52428800), WUD_P4wA_1247_rp.T2_1, 0, 2, 1⟩,
    ⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (65536000) (65536000) (-52428800) (52428800), WUD_P4wA_1247_rp.T3_0, 0, 3, 0⟩]⟩

theorem rp_F7_ok : chkRecN (445281771958) (449379210538) rp_F7 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rp_00.F7_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.F7_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.F7_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rp_F8 : TRec := ⟨WUD_P4wA_1247_rp.F8, WUD_P4wA_1247_rp.VF8, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (81920000) (81920000) (-65536000) (65536000), WUD_P4wA_1247_rp.T3_0, 0, 3, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (81920000) (81920000) (-65536000) (65536000), WUD_P4wA_1247_rp.T4_0, 0, 4, 0⟩]⟩

theorem rp_F8_ok : chkRecN (445281771958) (449379210538) rp_F8 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rp_00.F8_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.F8_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.F8_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rp_F9 : TRec := ⟨WUD_P4wA_1247_rp.F9, WUD_P4wA_1247_rp.VF9, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (102400000) (102400000) (-81920000) (81920000), WUD_P4wA_1247_rp.T4_0, 0, 4, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (102400000) (102400000) (-81920000) (81920000), WUD_P4wA_1247_rp.T5_0, 0, 5, 0⟩]⟩

theorem rp_F9_ok : chkRecN (445281771958) (449379210538) rp_F9 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rp_00.F9_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.F9_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.F9_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rp_F10 : TRec := ⟨WUD_P4wA_1247_rp.F10, WUD_P4wA_1247_rp.VF10, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (128000000) (128000000) (-102400000) (102400000), WUD_P4wA_1247_rp.T5_0, 0, 5, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (128000000) (128000000) (-102400000) (102400000), WUD_P4wA_1247_rp.T6_0, 0, 6, 0⟩]⟩

theorem rp_F10_ok : chkRecN (445281771958) (449379210538) rp_F10 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rp_00.F10_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.F10_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.F10_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rp_F11 : TRec := ⟨WUD_P4wA_1247_rp.F11, WUD_P4wA_1247_rp.VF11, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (160000000) (160000000) (-128000000) (128000000), WUD_P4wA_1247_rp.T6_0, 0, 6, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (160000000) (160000000) (-128000000) (128000000), WUD_P4wA_1247_rp.T7_0, 0, 7, 0⟩]⟩

theorem rp_F11_ok : chkRecN (445281771958) (449379210538) rp_F11 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rp_00.F11_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.F11_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.F11_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rp_F12 : TRec := ⟨WUD_P4wA_1247_rp.F12, WUD_P4wA_1247_rp.VF12, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (200000000) (200000000) (-160000000) (160000000), WUD_P4wA_1247_rp.T7_0, 0, 7, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (200000000) (200000000) (-160000000) (160000000), WUD_P4wA_1247_rp.T8_0, 0, 8, 0⟩]⟩

theorem rp_F12_ok : chkRecN (445281771958) (449379210538) rp_F12 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rp_00.F12_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.F12_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.F12_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rp_F13 : TRec := ⟨WUD_P4wA_1247_rp.F13, WUD_P4wA_1247_rp.VF13, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (250000000) (250000000) (-200000000) (200000000), WUD_P4wA_1247_rp.T8_0, 0, 8, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (250000000) (250000000) (-200000000) (200000000), WUD_P4wA_1247_rp.T9_0, 0, 9, 0⟩]⟩

theorem rp_F13_ok : chkRecN (445281771958) (449379210538) rp_F13 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rp_00.F13_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.F13_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.F13_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rp_F14 : TRec := ⟨WUD_P4wA_1247_rp.F14, WUD_P4wA_1247_rp.VF14, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (312500000) (312500000) (-250000000) (250000000), WUD_P4wA_1247_rp.T9_0, 0, 9, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (312500000) (312500000) (-250000000) (250000000), WUD_P4wA_1247_rp.T10_0, 0, 10, 0⟩]⟩

theorem rp_F14_ok : chkRecN (445281771958) (449379210538) rp_F14 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rp_00.F14_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.F14_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.F14_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rp_F15 : TRec := ⟨WUD_P4wA_1247_rp.F15, WUD_P4wA_1247_rp.VF15, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (390625000) (390625000) (-312500000) (312500000), WUD_P4wA_1247_rp.T10_0, 0, 10, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (390625000) (390625000) (-312500000) (312500000), WUD_P4wA_1247_rp.T11_0, 0, 11, 0⟩]⟩

theorem rp_F15_ok : chkRecN (445281771958) (449379210538) rp_F15 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rp_00.F15_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.F15_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.F15_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rp_F16 : TRec := ⟨WUD_P4wA_1247_rp.F16, WUD_P4wA_1247_rp.VF16, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (488281250) (488281250) (-390625000) (390625000), WUD_P4wA_1247_rp.T11_0, 0, 11, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (488281250) (488281250) (-390625000) (390625000), WUD_P4wA_1247_rp.T12_0, 0, 12, 0⟩]⟩

theorem rp_F16_ok : chkRecN (445281771958) (449379210538) rp_F16 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rp_00.F16_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.F16_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.F16_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rp_F17 : TRec := ⟨WUD_P4wA_1247_rp.F17, WUD_P4wA_1247_rp.VF17, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (610351562) (610351562) (-488281248) (488281248), WUD_P4wA_1247_rp.T12_0, 0, 12, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (610351562) (610351562) (-488281248) (488281248), WUD_P4wA_1247_rp.T13_0, 0, 13, 0⟩]⟩

theorem rp_F17_ok : chkRecN (445281771958) (449379210538) rp_F17 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rp_00.F17_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.F17_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.F17_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rp_F18 : TRec := ⟨WUD_P4wA_1247_rp.F18, WUD_P4wA_1247_rp.VF18, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (762939452) (762939452) (-610351560) (610351560), WUD_P4wA_1247_rp.T13_0, 0, 13, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (762939452) (762939452) (-610351560) (610351560), WUD_P4wA_1247_rp.T14_0, 0, 14, 0⟩]⟩

theorem rp_F18_ok : chkRecN (445281771958) (449379210538) rp_F18 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rp_00.F18_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.F18_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.F18_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rp_F19 : TRec := ⟨WUD_P4wA_1247_rp.F19, WUD_P4wA_1247_rp.VF19, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (953674315) (953674315) (-762939452) (762939452), WUD_P4wA_1247_rp.T14_0, 0, 14, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (953674315) (953674315) (-762939452) (762939452), WUD_P4wA_1247_rp.T15_0, 0, 15, 0⟩]⟩

theorem rp_F19_ok : chkRecN (445281771958) (449379210538) rp_F19 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rp_00.F19_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.F19_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.F19_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rp_F20 : TRec := ⟨WUD_P4wA_1247_rp.F20, WUD_P4wA_1247_rp.VF20, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1192092893) (1192092893) (-953674312) (953674312), WUD_P4wA_1247_rp.T15_0, 0, 15, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1192092893) (1192092893) (-953674312) (953674312), WUD_P4wA_1247_rp.T16_0, 0, 16, 0⟩]⟩

theorem rp_F20_ok : chkRecN (445281771958) (449379210538) rp_F20 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rp_00.F20_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.F20_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.F20_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rp_F21 : TRec := ⟨WUD_P4wA_1247_rp.F21, WUD_P4wA_1247_rp.VF21, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1490116116) (1490116116) (-1192092892) (1192092892), WUD_P4wA_1247_rp.T16_0, 0, 16, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1490116116) (1490116116) (-1192092892) (1192092892), WUD_P4wA_1247_rp.T17_0, 0, 17, 0⟩]⟩

theorem rp_F21_ok : chkRecN (445281771958) (449379210538) rp_F21 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rp_00.F21_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.F21_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.F21_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rp_F22 : TRec := ⟨WUD_P4wA_1247_rp.F22, WUD_P4wA_1247_rp.VF22, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1862645145) (1862645145) (-1490116116) (1490116116), WUD_P4wA_1247_rp.T17_0, 0, 17, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1862645145) (1862645145) (-1490116116) (1490116116), WUD_P4wA_1247_rp.T18_0, 0, 18, 0⟩]⟩

theorem rp_F22_ok : chkRecN (445281771958) (449379210538) rp_F22 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rp_00.F22_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.F22_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.F22_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rp_F23 : TRec := ⟨WUD_P4wA_1247_rp.F23, WUD_P4wA_1247_rp.VF23, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (2328306431) (2328306431) (-1862645144) (1862645144), WUD_P4wA_1247_rp.T18_0, 0, 18, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (2328306431) (2328306431) (-1862645144) (1862645144), WUD_P4wA_1247_rp.T19_0, 0, 19, 0⟩]⟩

theorem rp_F23_ok : chkRecN (445281771958) (449379210538) rp_F23 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rp_00.F23_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.F23_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.F23_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rp_F24 : TRec := ⟨WUD_P4wA_1247_rp.F24, WUD_P4wA_1247_rp.VF24, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (2910383038) (2910383038) (-1455191518) (1455191518), WUD_P4wA_1247_rp.T19_0, 0, 19, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (2910383038) (2910383038) (-1455191518) (1455191518), WUD_P4wA_1247_rp.T20_0, 0, 20, 0⟩]⟩

theorem rp_F24_ok : chkRecN (445281771958) (449379210538) rp_F24 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rp_00.F24_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rp_00.F24_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rp_00.F24_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rp_rows : List (List TRec) := [rp_row0, rp_row1, rp_row2, rp_row3, rp_row4, rp_row5, rp_row6, rp_row7, rp_row8, rp_row9, rp_row10, rp_row11, rp_row12, rp_row13, rp_row14, rp_row15, rp_row16, rp_row17, rp_row18, rp_row19, rp_row20, rp_row21, rp_row22]

theorem rp_rows_ok : ∀ row ∈ rp_rows, ∀ r ∈ row, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rp_row0_ok, List.forall_mem_cons.2 ⟨rp_row1_ok, List.forall_mem_cons.2 ⟨rp_row2_ok, List.forall_mem_cons.2 ⟨rp_row3_ok, List.forall_mem_cons.2 ⟨rp_row4_ok, List.forall_mem_cons.2 ⟨rp_row5_ok, List.forall_mem_cons.2 ⟨rp_row6_ok, List.forall_mem_cons.2 ⟨rp_row7_ok, List.forall_mem_cons.2 ⟨rp_row8_ok, List.forall_mem_cons.2 ⟨rp_row9_ok, List.forall_mem_cons.2 ⟨rp_row10_ok, List.forall_mem_cons.2 ⟨rp_row11_ok, List.forall_mem_cons.2 ⟨rp_row12_ok, List.forall_mem_cons.2 ⟨rp_row13_ok, List.forall_mem_cons.2 ⟨rp_row14_ok, List.forall_mem_cons.2 ⟨rp_row15_ok, List.forall_mem_cons.2 ⟨rp_row16_ok, List.forall_mem_cons.2 ⟨rp_row17_ok, List.forall_mem_cons.2 ⟨rp_row18_ok, List.forall_mem_cons.2 ⟨rp_row19_ok, List.forall_mem_cons.2 ⟨rp_row20_ok, List.forall_mem_cons.2 ⟨rp_row21_ok, List.forall_mem_cons.2 ⟨rp_row22_ok, forall_nil'⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

noncomputable def rp_faces : List TRec := [rp_F0, rp_F1, rp_F2, rp_F3, rp_F4, rp_F5, rp_F6, rp_F7, rp_F8, rp_F9, rp_F10, rp_F11, rp_F12, rp_F13, rp_F14, rp_F15, rp_F16, rp_F17, rp_F18, rp_F19, rp_F20, rp_F21, rp_F22, rp_F23, rp_F24]

theorem rp_faces_ok : ∀ f ∈ rp_faces, chkRecN (445281771958) (449379210538) f = true :=
  List.forall_mem_cons.2 ⟨rp_F0_ok, List.forall_mem_cons.2 ⟨rp_F1_ok, List.forall_mem_cons.2 ⟨rp_F2_ok, List.forall_mem_cons.2 ⟨rp_F3_ok, List.forall_mem_cons.2 ⟨rp_F4_ok, List.forall_mem_cons.2 ⟨rp_F5_ok, List.forall_mem_cons.2 ⟨rp_F6_ok, List.forall_mem_cons.2 ⟨rp_F7_ok, List.forall_mem_cons.2 ⟨rp_F8_ok, List.forall_mem_cons.2 ⟨rp_F9_ok, List.forall_mem_cons.2 ⟨rp_F10_ok, List.forall_mem_cons.2 ⟨rp_F11_ok, List.forall_mem_cons.2 ⟨rp_F12_ok, List.forall_mem_cons.2 ⟨rp_F13_ok, List.forall_mem_cons.2 ⟨rp_F14_ok, List.forall_mem_cons.2 ⟨rp_F15_ok, List.forall_mem_cons.2 ⟨rp_F16_ok, List.forall_mem_cons.2 ⟨rp_F17_ok, List.forall_mem_cons.2 ⟨rp_F18_ok, List.forall_mem_cons.2 ⟨rp_F19_ok, List.forall_mem_cons.2 ⟨rp_F20_ok, List.forall_mem_cons.2 ⟨rp_F21_ok, List.forall_mem_cons.2 ⟨rp_F22_ok, List.forall_mem_cons.2 ⟨rp_F23_ok, List.forall_mem_cons.2 ⟨rp_F24_ok, forall_nil'⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

noncomputable def arm_rp : ArmRec := ⟨0, rp_rows, rp_faces⟩

/-! ### arm re- (dir 1), data WUD_P4wA_1247_rm -/

noncomputable def rm_R0_0 : TRec := ⟨WUD_P4wA_1247_rm.T0_0, WUD_P4wA_1247_rm.V0_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-41943040) (-33554432) (-33554432) (-33554432), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-41943040) (-33554432) (33554432) (33554432), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-41943040) (-41943040) (-33554432) (33554432), WUD_P4wA_1247_rm.F0, 1, 0, 0⟩,
    ⟨3, CBall.mk (123446755328) (123446755328) (0) (0), CBall.mk (-41943040) (-33554432) (-33554432) (33554432), WUD_P4wA_1247_rm.T0_1, 0, 0, 1⟩]⟩

theorem rm_R0_0_ok : chkRecN (445281771958) (449379210538) rm_R0_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T0_0_all))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T0_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rm_00.T0_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rm_00.T0_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.T0_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.T0_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩)

noncomputable def rm_R0_1 : TRec := ⟨WUD_P4wA_1247_rm.T0_1, WUD_P4wA_1247_rm.V0_1, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-41943040) (-33554432) (-33554432) (-33554432), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-41943040) (-33554432) (33554432) (33554432), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-41943040) (-41943040) (-33554432) (33554432), WUD_P4wA_1247_rm.F1, 1, 1, 0⟩,
    ⟨3, CBall.mk (123446755328) (123446755328) (0) (0), CBall.mk (-41943040) (-33554432) (-33554432) (33554432), WUD_P4wA_1247_rm.T0_0, 0, 0, 0⟩]⟩

theorem rm_R0_1_ok : chkRecN (445281771958) (449379210538) rm_R0_1 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T0_1_all))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T0_1_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rm_00.T0_1_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rm_00.T0_1_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.T0_1_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.T0_1_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩)

noncomputable def rm_row0 : List TRec := [rm_R0_0, rm_R0_1]

theorem rm_row0_ok : ∀ r ∈ rm_row0, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rm_R0_0_ok, List.forall_mem_cons.2 ⟨rm_R0_1_ok, forall_nil'⟩⟩

noncomputable def rm_R1_0 : TRec := ⟨WUD_P4wA_1247_rm.T1_0, WUD_P4wA_1247_rm.V1_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-52428800) (-41943040) (-41943040) (-41943040), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-52428800) (-41943040) (41943040) (41943040), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-41943040) (-41943040) (-41943040) (-33554432), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-41943040) (-41943040) (33554432) (41943040), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-41943040) (-41943040) (-33554432) (33554432), WUD_P4wA_1247_rm.F0, 1, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-52428800) (-52428800) (-41943040) (41943040), WUD_P4wA_1247_rm.F2, 1, 2, 0⟩,
    ⟨3, CBall.mk (123446755328) (123446755328) (0) (0), CBall.mk (-52428800) (-41943040) (-41943040) (41943040), WUD_P4wA_1247_rm.T1_1, 0, 1, 1⟩]⟩

theorem rm_R1_0_ok : chkRecN (445281771958) (449379210538) rm_R1_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T1_0_all)))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T1_0_all)))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T1_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T1_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T1_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rm_00.T1_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rm_00.T1_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.T1_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.T1_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rm_R1_1 : TRec := ⟨WUD_P4wA_1247_rm.T1_1, WUD_P4wA_1247_rm.V1_1, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-52428800) (-41943040) (-41943040) (-41943040), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-52428800) (-41943040) (41943040) (41943040), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-41943040) (-41943040) (-41943040) (-33554432), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-41943040) (-41943040) (33554432) (41943040), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-41943040) (-41943040) (-33554432) (33554432), WUD_P4wA_1247_rm.F1, 1, 1, 0⟩,
    ⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-52428800) (-52428800) (-41943040) (41943040), WUD_P4wA_1247_rm.F3, 1, 3, 0⟩,
    ⟨3, CBall.mk (123446755328) (123446755328) (0) (0), CBall.mk (-52428800) (-41943040) (-41943040) (41943040), WUD_P4wA_1247_rm.T1_0, 0, 1, 0⟩]⟩

theorem rm_R1_1_ok : chkRecN (445281771958) (449379210538) rm_R1_1 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T1_1_all)))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T1_1_all)))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T1_1_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T1_1_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T1_1_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rm_00.T1_1_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rm_00.T1_1_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.T1_1_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.T1_1_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rm_row1 : List TRec := [rm_R1_0, rm_R1_1]

theorem rm_row1_ok : ∀ r ∈ rm_row1, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rm_R1_0_ok, List.forall_mem_cons.2 ⟨rm_R1_1_ok, forall_nil'⟩⟩

noncomputable def rm_R2_0 : TRec := ⟨WUD_P4wA_1247_rm.T2_0, WUD_P4wA_1247_rm.V2_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-65536000) (-52428800) (-52428800) (-52428800), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-65536000) (-52428800) (52428800) (52428800), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-52428800) (-52428800) (-52428800) (-41943040), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-52428800) (-52428800) (41943040) (52428800), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-52428800) (-52428800) (-41943040) (41943040), WUD_P4wA_1247_rm.F2, 1, 2, 0⟩,
    ⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-65536000) (-65536000) (-52428800) (52428800), WUD_P4wA_1247_rm.F6, 1, 6, 0⟩,
    ⟨3, CBall.mk (123446755328) (123446755328) (0) (0), CBall.mk (-65536000) (-52428800) (-52428800) (52428800), WUD_P4wA_1247_rm.T2_1, 0, 2, 1⟩]⟩

theorem rm_R2_0_ok : chkRecN (445281771958) (449379210538) rm_R2_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T2_0_all)))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T2_0_all)))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T2_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T2_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T2_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rm_00.T2_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rm_00.T2_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.T2_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.T2_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rm_R2_1 : TRec := ⟨WUD_P4wA_1247_rm.T2_1, WUD_P4wA_1247_rm.V2_1, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-65536000) (-52428800) (-52428800) (-52428800), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-65536000) (-52428800) (52428800) (52428800), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-52428800) (-52428800) (-52428800) (-41943040), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-52428800) (-52428800) (41943040) (52428800), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-52428800) (-52428800) (-41943040) (41943040), WUD_P4wA_1247_rm.F3, 1, 3, 0⟩,
    ⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-65536000) (-65536000) (-52428800) (52428800), WUD_P4wA_1247_rm.F7, 1, 7, 0⟩,
    ⟨3, CBall.mk (123446755328) (123446755328) (0) (0), CBall.mk (-65536000) (-52428800) (-52428800) (52428800), WUD_P4wA_1247_rm.T2_0, 0, 2, 0⟩]⟩

theorem rm_R2_1_ok : chkRecN (445281771958) (449379210538) rm_R2_1 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T2_1_all)))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T2_1_all)))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T2_1_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T2_1_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T2_1_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rm_00.T2_1_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rm_00.T2_1_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.T2_1_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.T2_1_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rm_row2 : List TRec := [rm_R2_0, rm_R2_1]

theorem rm_row2_ok : ∀ r ∈ rm_row2, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rm_R2_0_ok, List.forall_mem_cons.2 ⟨rm_R2_1_ok, forall_nil'⟩⟩

noncomputable def rm_R3_0 : TRec := ⟨WUD_P4wA_1247_rm.T3_0, WUD_P4wA_1247_rm.V3_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-81920000) (-65536000) (-65536000) (-65536000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-81920000) (-65536000) (65536000) (65536000), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-65536000) (-65536000) (-65536000) (-52428800), WUD_P4wA_1247_rm.F4, 1, 4, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-65536000) (-65536000) (52428800) (65536000), WUD_P4wA_1247_rm.F5, 1, 5, 0⟩,
    ⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-65536000) (-65536000) (-52428800) (52428800), WUD_P4wA_1247_rm.F6, 1, 6, 0⟩,
    ⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-65536000) (-65536000) (-52428800) (52428800), WUD_P4wA_1247_rm.F7, 1, 7, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-81920000) (-81920000) (-65536000) (65536000), WUD_P4wA_1247_rm.F8, 1, 8, 0⟩]⟩

theorem rm_R3_0_ok : chkRecN (445281771958) (449379210538) rm_R3_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T3_0_all)))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T3_0_all)))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T3_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T3_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T3_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rm_00.T3_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rm_00.T3_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.T3_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.T3_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rm_row3 : List TRec := [rm_R3_0]

theorem rm_row3_ok : ∀ r ∈ rm_row3, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rm_R3_0_ok, forall_nil'⟩

noncomputable def rm_R4_0 : TRec := ⟨WUD_P4wA_1247_rm.T4_0, WUD_P4wA_1247_rm.V4_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-102400000) (-81920000) (-81920000) (-81920000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-102400000) (-81920000) (81920000) (81920000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-81920000) (-81920000) (-81920000) (-65536000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-81920000) (-81920000) (65536000) (81920000), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-81920000) (-81920000) (-65536000) (65536000), WUD_P4wA_1247_rm.F8, 1, 8, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-102400000) (-102400000) (-81920000) (81920000), WUD_P4wA_1247_rm.F9, 1, 9, 0⟩]⟩

theorem rm_R4_0_ok : chkRecN (445281771958) (449379210538) rm_R4_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T4_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T4_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T4_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T4_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rm_00.T4_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rm_00.T4_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.T4_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.T4_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rm_row4 : List TRec := [rm_R4_0]

theorem rm_row4_ok : ∀ r ∈ rm_row4, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rm_R4_0_ok, forall_nil'⟩

noncomputable def rm_R5_0 : TRec := ⟨WUD_P4wA_1247_rm.T5_0, WUD_P4wA_1247_rm.V5_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-128000000) (-102400000) (-102400000) (-102400000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-128000000) (-102400000) (102400000) (102400000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-102400000) (-102400000) (-102400000) (-81920000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-102400000) (-102400000) (81920000) (102400000), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-102400000) (-102400000) (-81920000) (81920000), WUD_P4wA_1247_rm.F9, 1, 9, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-128000000) (-128000000) (-102400000) (102400000), WUD_P4wA_1247_rm.F10, 1, 10, 0⟩]⟩

theorem rm_R5_0_ok : chkRecN (445281771958) (449379210538) rm_R5_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T5_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T5_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T5_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T5_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rm_00.T5_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rm_00.T5_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.T5_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.T5_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rm_row5 : List TRec := [rm_R5_0]

theorem rm_row5_ok : ∀ r ∈ rm_row5, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rm_R5_0_ok, forall_nil'⟩

noncomputable def rm_R6_0 : TRec := ⟨WUD_P4wA_1247_rm.T6_0, WUD_P4wA_1247_rm.V6_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-160000000) (-128000000) (-128000000) (-128000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-160000000) (-128000000) (128000000) (128000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-128000000) (-128000000) (-128000000) (-102400000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-128000000) (-128000000) (102400000) (128000000), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-128000000) (-128000000) (-102400000) (102400000), WUD_P4wA_1247_rm.F10, 1, 10, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-160000000) (-160000000) (-128000000) (128000000), WUD_P4wA_1247_rm.T7_0, 0, 7, 0⟩]⟩

theorem rm_R6_0_ok : chkRecN (445281771958) (449379210538) rm_R6_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T6_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T6_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T6_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T6_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rm_00.T6_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rm_00.T6_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.T6_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.T6_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rm_row6 : List TRec := [rm_R6_0]

theorem rm_row6_ok : ∀ r ∈ rm_row6, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rm_R6_0_ok, forall_nil'⟩

noncomputable def rm_R7_0 : TRec := ⟨WUD_P4wA_1247_rm.T7_0, WUD_P4wA_1247_rm.V7_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-200000000) (-160000000) (-160000000) (-160000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-200000000) (-160000000) (160000000) (160000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-160000000) (-160000000) (-160000000) (-128000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-160000000) (-160000000) (128000000) (160000000), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-160000000) (-160000000) (-128000000) (128000000), WUD_P4wA_1247_rm.T6_0, 0, 6, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-200000000) (-200000000) (-160000000) (160000000), WUD_P4wA_1247_rm.F11, 1, 11, 0⟩]⟩

theorem rm_R7_0_ok : chkRecN (445281771958) (449379210538) rm_R7_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T7_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T7_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T7_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T7_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rm_00.T7_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rm_00.T7_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.T7_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.T7_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rm_row7 : List TRec := [rm_R7_0]

theorem rm_row7_ok : ∀ r ∈ rm_row7, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rm_R7_0_ok, forall_nil'⟩

noncomputable def rm_R8_0 : TRec := ⟨WUD_P4wA_1247_rm.T8_0, WUD_P4wA_1247_rm.V8_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-250000000) (-200000000) (-200000000) (-200000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-250000000) (-200000000) (200000000) (200000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-200000000) (-200000000) (-200000000) (-160000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-200000000) (-200000000) (160000000) (200000000), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-200000000) (-200000000) (-160000000) (160000000), WUD_P4wA_1247_rm.F11, 1, 11, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-250000000) (-250000000) (-200000000) (200000000), WUD_P4wA_1247_rm.F12, 1, 12, 0⟩]⟩

theorem rm_R8_0_ok : chkRecN (445281771958) (449379210538) rm_R8_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T8_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T8_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T8_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T8_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rm_00.T8_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rm_00.T8_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.T8_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.T8_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rm_row8 : List TRec := [rm_R8_0]

theorem rm_row8_ok : ∀ r ∈ rm_row8, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rm_R8_0_ok, forall_nil'⟩

noncomputable def rm_R9_0 : TRec := ⟨WUD_P4wA_1247_rm.T9_0, WUD_P4wA_1247_rm.V9_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-312500000) (-250000000) (-250000000) (-250000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-312500000) (-250000000) (250000000) (250000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-250000000) (-250000000) (-250000000) (-200000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-250000000) (-250000000) (200000000) (250000000), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-250000000) (-250000000) (-200000000) (200000000), WUD_P4wA_1247_rm.F12, 1, 12, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-312500000) (-312500000) (-250000000) (250000000), WUD_P4wA_1247_rm.F13, 1, 13, 0⟩]⟩

theorem rm_R9_0_ok : chkRecN (445281771958) (449379210538) rm_R9_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T9_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T9_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T9_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T9_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rm_00.T9_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rm_00.T9_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.T9_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.T9_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rm_row9 : List TRec := [rm_R9_0]

theorem rm_row9_ok : ∀ r ∈ rm_row9, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rm_R9_0_ok, forall_nil'⟩

noncomputable def rm_R10_0 : TRec := ⟨WUD_P4wA_1247_rm.T10_0, WUD_P4wA_1247_rm.V10_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-390625000) (-312500000) (-312500000) (-312500000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-390625000) (-312500000) (312500000) (312500000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-312500000) (-312500000) (-312500000) (-250000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-312500000) (-312500000) (250000000) (312500000), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-312500000) (-312500000) (-250000000) (250000000), WUD_P4wA_1247_rm.F13, 1, 13, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-390625000) (-390625000) (-312500000) (312500000), WUD_P4wA_1247_rm.F14, 1, 14, 0⟩]⟩

theorem rm_R10_0_ok : chkRecN (445281771958) (449379210538) rm_R10_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T10_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T10_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T10_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T10_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rm_00.T10_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rm_00.T10_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.T10_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.T10_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rm_row10 : List TRec := [rm_R10_0]

theorem rm_row10_ok : ∀ r ∈ rm_row10, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rm_R10_0_ok, forall_nil'⟩

noncomputable def rm_R11_0 : TRec := ⟨WUD_P4wA_1247_rm.T11_0, WUD_P4wA_1247_rm.V11_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-488281250) (-390625000) (-390625000) (-390625000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-488281250) (-390625000) (390625000) (390625000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-390625000) (-390625000) (-390625000) (-312500000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-390625000) (-390625000) (312500000) (390625000), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-390625000) (-390625000) (-312500000) (312500000), WUD_P4wA_1247_rm.F14, 1, 14, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-488281250) (-488281250) (-390625000) (390625000), WUD_P4wA_1247_rm.F15, 1, 15, 0⟩]⟩

theorem rm_R11_0_ok : chkRecN (445281771958) (449379210538) rm_R11_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T11_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T11_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T11_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T11_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rm_00.T11_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rm_00.T11_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.T11_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.T11_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rm_row11 : List TRec := [rm_R11_0]

theorem rm_row11_ok : ∀ r ∈ rm_row11, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rm_R11_0_ok, forall_nil'⟩

noncomputable def rm_R12_0 : TRec := ⟨WUD_P4wA_1247_rm.T12_0, WUD_P4wA_1247_rm.V12_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-610351562) (-488281250) (-488281248) (-488281248), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-610351562) (-488281250) (488281248) (488281248), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-488281250) (-488281250) (-488281248) (-390625000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-488281250) (-488281250) (390625000) (488281248), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-488281250) (-488281250) (-390625000) (390625000), WUD_P4wA_1247_rm.F15, 1, 15, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-610351562) (-610351562) (-488281248) (488281248), WUD_P4wA_1247_rm.F16, 1, 16, 0⟩]⟩

theorem rm_R12_0_ok : chkRecN (445281771958) (449379210538) rm_R12_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T12_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T12_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T12_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T12_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rm_00.T12_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rm_00.T12_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.T12_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.T12_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rm_row12 : List TRec := [rm_R12_0]

theorem rm_row12_ok : ∀ r ∈ rm_row12, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rm_R12_0_ok, forall_nil'⟩

noncomputable def rm_R13_0 : TRec := ⟨WUD_P4wA_1247_rm.T13_0, WUD_P4wA_1247_rm.V13_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-762939452) (-610351562) (-610351560) (-610351560), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-762939452) (-610351562) (610351560) (610351560), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-610351562) (-610351562) (-610351560) (-488281248), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-610351562) (-610351562) (488281248) (610351560), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-610351562) (-610351562) (-488281248) (488281248), WUD_P4wA_1247_rm.F16, 1, 16, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-762939452) (-762939452) (-610351560) (610351560), WUD_P4wA_1247_rm.F17, 1, 17, 0⟩]⟩

theorem rm_R13_0_ok : chkRecN (445281771958) (449379210538) rm_R13_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T13_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T13_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T13_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T13_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rm_00.T13_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rm_00.T13_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.T13_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.T13_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rm_row13 : List TRec := [rm_R13_0]

theorem rm_row13_ok : ∀ r ∈ rm_row13, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rm_R13_0_ok, forall_nil'⟩

noncomputable def rm_R14_0 : TRec := ⟨WUD_P4wA_1247_rm.T14_0, WUD_P4wA_1247_rm.V14_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-953674315) (-762939452) (-762939452) (-762939452), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-953674315) (-762939452) (762939452) (762939452), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-762939452) (-762939452) (-762939452) (-610351560), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-762939452) (-762939452) (610351560) (762939452), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-762939452) (-762939452) (-610351560) (610351560), WUD_P4wA_1247_rm.F17, 1, 17, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-953674315) (-953674315) (-762939452) (762939452), WUD_P4wA_1247_rm.F18, 1, 18, 0⟩]⟩

theorem rm_R14_0_ok : chkRecN (445281771958) (449379210538) rm_R14_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T14_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T14_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T14_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T14_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rm_00.T14_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rm_00.T14_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.T14_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.T14_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rm_row14 : List TRec := [rm_R14_0]

theorem rm_row14_ok : ∀ r ∈ rm_row14, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rm_R14_0_ok, forall_nil'⟩

noncomputable def rm_R15_0 : TRec := ⟨WUD_P4wA_1247_rm.T15_0, WUD_P4wA_1247_rm.V15_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1192092893) (-953674315) (-953674312) (-953674312), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1192092893) (-953674315) (953674312) (953674312), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-953674315) (-953674315) (-953674312) (-762939452), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-953674315) (-953674315) (762939452) (953674312), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-953674315) (-953674315) (-762939452) (762939452), WUD_P4wA_1247_rm.F18, 1, 18, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1192092893) (-1192092893) (-953674312) (953674312), WUD_P4wA_1247_rm.F19, 1, 19, 0⟩]⟩

theorem rm_R15_0_ok : chkRecN (445281771958) (449379210538) rm_R15_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T15_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T15_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T15_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T15_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rm_00.T15_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rm_00.T15_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.T15_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.T15_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rm_row15 : List TRec := [rm_R15_0]

theorem rm_row15_ok : ∀ r ∈ rm_row15, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rm_R15_0_ok, forall_nil'⟩

noncomputable def rm_R16_0 : TRec := ⟨WUD_P4wA_1247_rm.T16_0, WUD_P4wA_1247_rm.V16_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1490116116) (-1192092893) (-1192092892) (-1192092892), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1490116116) (-1192092893) (1192092892) (1192092892), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1192092893) (-1192092893) (-1192092892) (-953674312), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1192092893) (-1192092893) (953674312) (1192092892), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1192092893) (-1192092893) (-953674312) (953674312), WUD_P4wA_1247_rm.F19, 1, 19, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1490116116) (-1490116116) (-1192092892) (1192092892), WUD_P4wA_1247_rm.F20, 1, 20, 0⟩]⟩

theorem rm_R16_0_ok : chkRecN (445281771958) (449379210538) rm_R16_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T16_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T16_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T16_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T16_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rm_00.T16_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rm_00.T16_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.T16_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.T16_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rm_row16 : List TRec := [rm_R16_0]

theorem rm_row16_ok : ∀ r ∈ rm_row16, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rm_R16_0_ok, forall_nil'⟩

noncomputable def rm_R17_0 : TRec := ⟨WUD_P4wA_1247_rm.T17_0, WUD_P4wA_1247_rm.V17_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1862645145) (-1490116116) (-1490116116) (-1490116116), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1862645145) (-1490116116) (1490116116) (1490116116), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1490116116) (-1490116116) (-1490116116) (-1192092892), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1490116116) (-1490116116) (1192092892) (1490116116), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1490116116) (-1490116116) (-1192092892) (1192092892), WUD_P4wA_1247_rm.F20, 1, 20, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1862645145) (-1862645145) (-1490116116) (1490116116), WUD_P4wA_1247_rm.F21, 1, 21, 0⟩]⟩

theorem rm_R17_0_ok : chkRecN (445281771958) (449379210538) rm_R17_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T17_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T17_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T17_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T17_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rm_00.T17_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rm_00.T17_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.T17_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.T17_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rm_row17 : List TRec := [rm_R17_0]

theorem rm_row17_ok : ∀ r ∈ rm_row17, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rm_R17_0_ok, forall_nil'⟩

noncomputable def rm_R18_0 : TRec := ⟨WUD_P4wA_1247_rm.T18_0, WUD_P4wA_1247_rm.V18_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-2328306431) (-1862645145) (-1862645144) (-1862645144), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-2328306431) (-1862645145) (1862645144) (1862645144), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1862645145) (-1862645145) (-1862645144) (-1490116116), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1862645145) (-1862645145) (1490116116) (1862645144), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1862645145) (-1862645145) (-1490116116) (1490116116), WUD_P4wA_1247_rm.F21, 1, 21, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-2328306431) (-2328306431) (-1862645144) (1862645144), WUD_P4wA_1247_rm.F22, 1, 22, 0⟩]⟩

theorem rm_R18_0_ok : chkRecN (445281771958) (449379210538) rm_R18_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T18_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T18_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T18_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T18_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rm_00.T18_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rm_00.T18_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.T18_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.T18_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rm_row18 : List TRec := [rm_R18_0]

theorem rm_row18_ok : ∀ r ∈ rm_row18, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rm_R18_0_ok, forall_nil'⟩

noncomputable def rm_R19_0 : TRec := ⟨WUD_P4wA_1247_rm.T19_0, WUD_P4wA_1247_rm.V19_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-2910383038) (-2328306431) (-2328306428) (-2328306428), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-2910383038) (-2328306431) (2328306428) (2328306428), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-2328306431) (-2328306431) (-2328306428) (-1862645144), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-2328306431) (-2328306431) (1862645144) (2328306428), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-2328306431) (-2328306431) (-1862645144) (1862645144), WUD_P4wA_1247_rm.F22, 1, 22, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-2910383038) (-2910383038) (-2328306428) (-1455191518), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-2910383038) (-2910383038) (1455191518) (2328306428), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-2910383038) (-2910383038) (-1455191518) (1455191518), WUD_P4wA_1247_rm.F23, 1, 23, 0⟩]⟩

theorem rm_R19_0_ok : chkRecN (445281771958) (449379210538) rm_R19_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T19_0_all))))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T19_0_all))))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T19_0_all)))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T19_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T19_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T19_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rm_00.T19_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rm_00.T19_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.T19_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.T19_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rm_row19 : List TRec := [rm_R19_0]

theorem rm_row19_ok : ∀ r ∈ rm_row19, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rm_R19_0_ok, forall_nil'⟩

noncomputable def rm_R20_0 : TRec := ⟨WUD_P4wA_1247_rm.T20_0, WUD_P4wA_1247_rm.V20_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-3637978797) (-2910383038) (-1455191518) (-1455191518), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-3637978797) (-2910383038) (1455191518) (1455191518), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-2910383038) (-2910383038) (-1455191518) (1455191518), WUD_P4wA_1247_rm.F23, 1, 23, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-3637978797) (-3637978797) (-1455191518) (-1313976998), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-3637978797) (-3637978797) (1313976998) (1455191518), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-3637978797) (-3637978797) (-1313976998) (1313976998), WUD_P4wA_1247_rm.F24, 1, 24, 0⟩]⟩

theorem rm_R20_0_ok : chkRecN (445281771958) (449379210538) rm_R20_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T20_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T20_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T20_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T20_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rm_00.T20_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rm_00.T20_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.T20_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.T20_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rm_row20 : List TRec := [rm_R20_0]

theorem rm_row20_ok : ∀ r ∈ rm_row20, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rm_R20_0_ok, forall_nil'⟩

noncomputable def rm_R21_0 : TRec := ⟨WUD_P4wA_1247_rm.T21_0, WUD_P4wA_1247_rm.V21_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-4294967296) (-3637978797) (-1313976998) (-1313976998), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-4294967296) (-3637978797) (1313976998) (1313976998), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-3637978797) (-3637978797) (-1313976998) (1313976998), WUD_P4wA_1247_rm.F24, 1, 24, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-4294967296) (-4294967296) (-1313976998) (-1073741824), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-4294967296) (-4294967296) (1073741824) (1313976998), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-4294967296) (-4294967296) (-1073741824) (1073741824), WUD_P4wA_1247_rm.F25, 1, 25, 0⟩]⟩

theorem rm_R21_0_ok : chkRecN (445281771958) (449379210538) rm_R21_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T21_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T21_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T21_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T21_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rm_00.T21_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rm_00.T21_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.T21_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.T21_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def rm_row21 : List TRec := [rm_R21_0]

theorem rm_row21_ok : ∀ r ∈ rm_row21, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rm_R21_0_ok, forall_nil'⟩

noncomputable def rm_R22_0 : TRec := ⟨WUD_P4wA_1247_rm.T22_0, WUD_P4wA_1247_rm.V22_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-5368709120) (-4294967296) (-1073741824) (-1073741824), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-5368709120) (-4294967296) (1073741824) (1073741824), dTile, 0, 0, 0⟩,
    ⟨2, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-5368709120) (-5368709120) (-1073741824) (1073741824), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-4294967296) (-4294967296) (-1073741824) (1073741824), WUD_P4wA_1247_rm.F25, 1, 25, 0⟩]⟩

theorem rm_R22_0_ok : chkRecN (445281771958) (449379210538) rm_R22_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T22_0_all))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_rm_00.T22_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_rm_00.T22_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_rm_00.T22_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.T22_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.T22_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩)

noncomputable def rm_row22 : List TRec := [rm_R22_0]

theorem rm_row22_ok : ∀ r ∈ rm_row22, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rm_R22_0_ok, forall_nil'⟩

noncomputable def rm_F0 : TRec := ⟨WUD_P4wA_1247_rm.F0, WUD_P4wA_1247_rm.VF0, [⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-41943040) (-41943040) (-33554432) (33554432), WUD_P4wA_1247_rm.T0_0, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-41943040) (-41943040) (-33554432) (33554432), WUD_P4wA_1247_rm.T1_0, 0, 1, 0⟩]⟩

theorem rm_F0_ok : chkRecN (445281771958) (449379210538) rm_F0 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rm_00.F0_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.F0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.F0_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rm_F1 : TRec := ⟨WUD_P4wA_1247_rm.F1, WUD_P4wA_1247_rm.VF1, [⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-41943040) (-41943040) (-33554432) (33554432), WUD_P4wA_1247_rm.T0_1, 0, 0, 1⟩,
    ⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-41943040) (-41943040) (-33554432) (33554432), WUD_P4wA_1247_rm.T1_1, 0, 1, 1⟩]⟩

theorem rm_F1_ok : chkRecN (445281771958) (449379210538) rm_F1 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rm_00.F1_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.F1_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.F1_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rm_F2 : TRec := ⟨WUD_P4wA_1247_rm.F2, WUD_P4wA_1247_rm.VF2, [⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-52428800) (-52428800) (-41943040) (41943040), WUD_P4wA_1247_rm.T1_0, 0, 1, 0⟩,
    ⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-52428800) (-52428800) (-41943040) (41943040), WUD_P4wA_1247_rm.T2_0, 0, 2, 0⟩]⟩

theorem rm_F2_ok : chkRecN (445281771958) (449379210538) rm_F2 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rm_00.F2_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.F2_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.F2_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rm_F3 : TRec := ⟨WUD_P4wA_1247_rm.F3, WUD_P4wA_1247_rm.VF3, [⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-52428800) (-52428800) (-41943040) (41943040), WUD_P4wA_1247_rm.T1_1, 0, 1, 1⟩,
    ⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-52428800) (-52428800) (-41943040) (41943040), WUD_P4wA_1247_rm.T2_1, 0, 2, 1⟩]⟩

theorem rm_F3_ok : chkRecN (445281771958) (449379210538) rm_F3 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rm_00.F3_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.F3_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.F3_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rm_F4 : TRec := ⟨WUD_P4wA_1247_rm.F4, WUD_P4wA_1247_rm.VF4, [⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-65536000) (-65536000) (-65536000) (-52428800), dTile, 0, 0, 0⟩]⟩

theorem rm_F4_ok : chkRecN (445281771958) (449379210538) rm_F4 = true :=
  chkRecN_mk (andL (WUC_P4wA_1247_rm_00.F4_all))
    (List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.F4_all), fun _ h => absurd h (by simp)⟩)

noncomputable def rm_F5 : TRec := ⟨WUD_P4wA_1247_rm.F5, WUD_P4wA_1247_rm.VF5, [⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-65536000) (-65536000) (52428800) (65536000), dTile, 0, 0, 0⟩]⟩

theorem rm_F5_ok : chkRecN (445281771958) (449379210538) rm_F5 = true :=
  chkRecN_mk (andL (WUC_P4wA_1247_rm_00.F5_all))
    (List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.F5_all), fun _ h => absurd h (by simp)⟩)

noncomputable def rm_F6 : TRec := ⟨WUD_P4wA_1247_rm.F6, WUD_P4wA_1247_rm.VF6, [⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-65536000) (-65536000) (-52428800) (52428800), WUD_P4wA_1247_rm.T2_0, 0, 2, 0⟩,
    ⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-65536000) (-65536000) (-52428800) (52428800), WUD_P4wA_1247_rm.T3_0, 0, 3, 0⟩]⟩

theorem rm_F6_ok : chkRecN (445281771958) (449379210538) rm_F6 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rm_00.F6_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.F6_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.F6_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rm_F7 : TRec := ⟨WUD_P4wA_1247_rm.F7, WUD_P4wA_1247_rm.VF7, [⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-65536000) (-65536000) (-52428800) (52428800), WUD_P4wA_1247_rm.T2_1, 0, 2, 1⟩,
    ⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-65536000) (-65536000) (-52428800) (52428800), WUD_P4wA_1247_rm.T3_0, 0, 3, 0⟩]⟩

theorem rm_F7_ok : chkRecN (445281771958) (449379210538) rm_F7 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rm_00.F7_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.F7_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.F7_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rm_F8 : TRec := ⟨WUD_P4wA_1247_rm.F8, WUD_P4wA_1247_rm.VF8, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-81920000) (-81920000) (-65536000) (65536000), WUD_P4wA_1247_rm.T3_0, 0, 3, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-81920000) (-81920000) (-65536000) (65536000), WUD_P4wA_1247_rm.T4_0, 0, 4, 0⟩]⟩

theorem rm_F8_ok : chkRecN (445281771958) (449379210538) rm_F8 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rm_00.F8_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.F8_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.F8_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rm_F9 : TRec := ⟨WUD_P4wA_1247_rm.F9, WUD_P4wA_1247_rm.VF9, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-102400000) (-102400000) (-81920000) (81920000), WUD_P4wA_1247_rm.T4_0, 0, 4, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-102400000) (-102400000) (-81920000) (81920000), WUD_P4wA_1247_rm.T5_0, 0, 5, 0⟩]⟩

theorem rm_F9_ok : chkRecN (445281771958) (449379210538) rm_F9 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rm_00.F9_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.F9_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.F9_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rm_F10 : TRec := ⟨WUD_P4wA_1247_rm.F10, WUD_P4wA_1247_rm.VF10, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-128000000) (-128000000) (-102400000) (102400000), WUD_P4wA_1247_rm.T5_0, 0, 5, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-128000000) (-128000000) (-102400000) (102400000), WUD_P4wA_1247_rm.T6_0, 0, 6, 0⟩]⟩

theorem rm_F10_ok : chkRecN (445281771958) (449379210538) rm_F10 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rm_00.F10_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.F10_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.F10_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rm_F11 : TRec := ⟨WUD_P4wA_1247_rm.F11, WUD_P4wA_1247_rm.VF11, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-200000000) (-200000000) (-160000000) (160000000), WUD_P4wA_1247_rm.T7_0, 0, 7, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-200000000) (-200000000) (-160000000) (160000000), WUD_P4wA_1247_rm.T8_0, 0, 8, 0⟩]⟩

theorem rm_F11_ok : chkRecN (445281771958) (449379210538) rm_F11 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rm_00.F11_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.F11_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.F11_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rm_F12 : TRec := ⟨WUD_P4wA_1247_rm.F12, WUD_P4wA_1247_rm.VF12, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-250000000) (-250000000) (-200000000) (200000000), WUD_P4wA_1247_rm.T8_0, 0, 8, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-250000000) (-250000000) (-200000000) (200000000), WUD_P4wA_1247_rm.T9_0, 0, 9, 0⟩]⟩

theorem rm_F12_ok : chkRecN (445281771958) (449379210538) rm_F12 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rm_00.F12_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.F12_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.F12_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rm_F13 : TRec := ⟨WUD_P4wA_1247_rm.F13, WUD_P4wA_1247_rm.VF13, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-312500000) (-312500000) (-250000000) (250000000), WUD_P4wA_1247_rm.T9_0, 0, 9, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-312500000) (-312500000) (-250000000) (250000000), WUD_P4wA_1247_rm.T10_0, 0, 10, 0⟩]⟩

theorem rm_F13_ok : chkRecN (445281771958) (449379210538) rm_F13 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rm_00.F13_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.F13_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.F13_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rm_F14 : TRec := ⟨WUD_P4wA_1247_rm.F14, WUD_P4wA_1247_rm.VF14, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-390625000) (-390625000) (-312500000) (312500000), WUD_P4wA_1247_rm.T10_0, 0, 10, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-390625000) (-390625000) (-312500000) (312500000), WUD_P4wA_1247_rm.T11_0, 0, 11, 0⟩]⟩

theorem rm_F14_ok : chkRecN (445281771958) (449379210538) rm_F14 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rm_00.F14_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.F14_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.F14_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rm_F15 : TRec := ⟨WUD_P4wA_1247_rm.F15, WUD_P4wA_1247_rm.VF15, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-488281250) (-488281250) (-390625000) (390625000), WUD_P4wA_1247_rm.T11_0, 0, 11, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-488281250) (-488281250) (-390625000) (390625000), WUD_P4wA_1247_rm.T12_0, 0, 12, 0⟩]⟩

theorem rm_F15_ok : chkRecN (445281771958) (449379210538) rm_F15 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rm_00.F15_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.F15_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.F15_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rm_F16 : TRec := ⟨WUD_P4wA_1247_rm.F16, WUD_P4wA_1247_rm.VF16, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-610351562) (-610351562) (-488281248) (488281248), WUD_P4wA_1247_rm.T12_0, 0, 12, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-610351562) (-610351562) (-488281248) (488281248), WUD_P4wA_1247_rm.T13_0, 0, 13, 0⟩]⟩

theorem rm_F16_ok : chkRecN (445281771958) (449379210538) rm_F16 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rm_00.F16_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.F16_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.F16_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rm_F17 : TRec := ⟨WUD_P4wA_1247_rm.F17, WUD_P4wA_1247_rm.VF17, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-762939452) (-762939452) (-610351560) (610351560), WUD_P4wA_1247_rm.T13_0, 0, 13, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-762939452) (-762939452) (-610351560) (610351560), WUD_P4wA_1247_rm.T14_0, 0, 14, 0⟩]⟩

theorem rm_F17_ok : chkRecN (445281771958) (449379210538) rm_F17 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rm_00.F17_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.F17_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.F17_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rm_F18 : TRec := ⟨WUD_P4wA_1247_rm.F18, WUD_P4wA_1247_rm.VF18, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-953674315) (-953674315) (-762939452) (762939452), WUD_P4wA_1247_rm.T14_0, 0, 14, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-953674315) (-953674315) (-762939452) (762939452), WUD_P4wA_1247_rm.T15_0, 0, 15, 0⟩]⟩

theorem rm_F18_ok : chkRecN (445281771958) (449379210538) rm_F18 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rm_00.F18_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.F18_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.F18_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rm_F19 : TRec := ⟨WUD_P4wA_1247_rm.F19, WUD_P4wA_1247_rm.VF19, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1192092893) (-1192092893) (-953674312) (953674312), WUD_P4wA_1247_rm.T15_0, 0, 15, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1192092893) (-1192092893) (-953674312) (953674312), WUD_P4wA_1247_rm.T16_0, 0, 16, 0⟩]⟩

theorem rm_F19_ok : chkRecN (445281771958) (449379210538) rm_F19 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rm_00.F19_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.F19_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.F19_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rm_F20 : TRec := ⟨WUD_P4wA_1247_rm.F20, WUD_P4wA_1247_rm.VF20, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1490116116) (-1490116116) (-1192092892) (1192092892), WUD_P4wA_1247_rm.T16_0, 0, 16, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1490116116) (-1490116116) (-1192092892) (1192092892), WUD_P4wA_1247_rm.T17_0, 0, 17, 0⟩]⟩

theorem rm_F20_ok : chkRecN (445281771958) (449379210538) rm_F20 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rm_00.F20_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.F20_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.F20_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rm_F21 : TRec := ⟨WUD_P4wA_1247_rm.F21, WUD_P4wA_1247_rm.VF21, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1862645145) (-1862645145) (-1490116116) (1490116116), WUD_P4wA_1247_rm.T17_0, 0, 17, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1862645145) (-1862645145) (-1490116116) (1490116116), WUD_P4wA_1247_rm.T18_0, 0, 18, 0⟩]⟩

theorem rm_F21_ok : chkRecN (445281771958) (449379210538) rm_F21 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rm_00.F21_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.F21_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.F21_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rm_F22 : TRec := ⟨WUD_P4wA_1247_rm.F22, WUD_P4wA_1247_rm.VF22, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-2328306431) (-2328306431) (-1862645144) (1862645144), WUD_P4wA_1247_rm.T18_0, 0, 18, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-2328306431) (-2328306431) (-1862645144) (1862645144), WUD_P4wA_1247_rm.T19_0, 0, 19, 0⟩]⟩

theorem rm_F22_ok : chkRecN (445281771958) (449379210538) rm_F22 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rm_00.F22_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.F22_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.F22_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rm_F23 : TRec := ⟨WUD_P4wA_1247_rm.F23, WUD_P4wA_1247_rm.VF23, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-2910383038) (-2910383038) (-1455191518) (1455191518), WUD_P4wA_1247_rm.T19_0, 0, 19, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-2910383038) (-2910383038) (-1455191518) (1455191518), WUD_P4wA_1247_rm.T20_0, 0, 20, 0⟩]⟩

theorem rm_F23_ok : chkRecN (445281771958) (449379210538) rm_F23 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rm_00.F23_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.F23_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.F23_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rm_F24 : TRec := ⟨WUD_P4wA_1247_rm.F24, WUD_P4wA_1247_rm.VF24, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-3637978797) (-3637978797) (-1313976998) (1313976998), WUD_P4wA_1247_rm.T20_0, 0, 20, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-3637978797) (-3637978797) (-1313976998) (1313976998), WUD_P4wA_1247_rm.T21_0, 0, 21, 0⟩]⟩

theorem rm_F24_ok : chkRecN (445281771958) (449379210538) rm_F24 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rm_00.F24_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.F24_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.F24_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rm_F25 : TRec := ⟨WUD_P4wA_1247_rm.F25, WUD_P4wA_1247_rm.VF25, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-4294967296) (-4294967296) (-1073741824) (1073741824), WUD_P4wA_1247_rm.T21_0, 0, 21, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-4294967296) (-4294967296) (-1073741824) (1073741824), WUD_P4wA_1247_rm.T22_0, 0, 22, 0⟩]⟩

theorem rm_F25_ok : chkRecN (445281771958) (449379210538) rm_F25 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_rm_00.F25_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_rm_00.F25_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_rm_00.F25_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def rm_rows : List (List TRec) := [rm_row0, rm_row1, rm_row2, rm_row3, rm_row4, rm_row5, rm_row6, rm_row7, rm_row8, rm_row9, rm_row10, rm_row11, rm_row12, rm_row13, rm_row14, rm_row15, rm_row16, rm_row17, rm_row18, rm_row19, rm_row20, rm_row21, rm_row22]

theorem rm_rows_ok : ∀ row ∈ rm_rows, ∀ r ∈ row, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rm_row0_ok, List.forall_mem_cons.2 ⟨rm_row1_ok, List.forall_mem_cons.2 ⟨rm_row2_ok, List.forall_mem_cons.2 ⟨rm_row3_ok, List.forall_mem_cons.2 ⟨rm_row4_ok, List.forall_mem_cons.2 ⟨rm_row5_ok, List.forall_mem_cons.2 ⟨rm_row6_ok, List.forall_mem_cons.2 ⟨rm_row7_ok, List.forall_mem_cons.2 ⟨rm_row8_ok, List.forall_mem_cons.2 ⟨rm_row9_ok, List.forall_mem_cons.2 ⟨rm_row10_ok, List.forall_mem_cons.2 ⟨rm_row11_ok, List.forall_mem_cons.2 ⟨rm_row12_ok, List.forall_mem_cons.2 ⟨rm_row13_ok, List.forall_mem_cons.2 ⟨rm_row14_ok, List.forall_mem_cons.2 ⟨rm_row15_ok, List.forall_mem_cons.2 ⟨rm_row16_ok, List.forall_mem_cons.2 ⟨rm_row17_ok, List.forall_mem_cons.2 ⟨rm_row18_ok, List.forall_mem_cons.2 ⟨rm_row19_ok, List.forall_mem_cons.2 ⟨rm_row20_ok, List.forall_mem_cons.2 ⟨rm_row21_ok, List.forall_mem_cons.2 ⟨rm_row22_ok, forall_nil'⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

noncomputable def rm_faces : List TRec := [rm_F0, rm_F1, rm_F2, rm_F3, rm_F4, rm_F5, rm_F6, rm_F7, rm_F8, rm_F9, rm_F10, rm_F11, rm_F12, rm_F13, rm_F14, rm_F15, rm_F16, rm_F17, rm_F18, rm_F19, rm_F20, rm_F21, rm_F22, rm_F23, rm_F24, rm_F25]

theorem rm_faces_ok : ∀ f ∈ rm_faces, chkRecN (445281771958) (449379210538) f = true :=
  List.forall_mem_cons.2 ⟨rm_F0_ok, List.forall_mem_cons.2 ⟨rm_F1_ok, List.forall_mem_cons.2 ⟨rm_F2_ok, List.forall_mem_cons.2 ⟨rm_F3_ok, List.forall_mem_cons.2 ⟨rm_F4_ok, List.forall_mem_cons.2 ⟨rm_F5_ok, List.forall_mem_cons.2 ⟨rm_F6_ok, List.forall_mem_cons.2 ⟨rm_F7_ok, List.forall_mem_cons.2 ⟨rm_F8_ok, List.forall_mem_cons.2 ⟨rm_F9_ok, List.forall_mem_cons.2 ⟨rm_F10_ok, List.forall_mem_cons.2 ⟨rm_F11_ok, List.forall_mem_cons.2 ⟨rm_F12_ok, List.forall_mem_cons.2 ⟨rm_F13_ok, List.forall_mem_cons.2 ⟨rm_F14_ok, List.forall_mem_cons.2 ⟨rm_F15_ok, List.forall_mem_cons.2 ⟨rm_F16_ok, List.forall_mem_cons.2 ⟨rm_F17_ok, List.forall_mem_cons.2 ⟨rm_F18_ok, List.forall_mem_cons.2 ⟨rm_F19_ok, List.forall_mem_cons.2 ⟨rm_F20_ok, List.forall_mem_cons.2 ⟨rm_F21_ok, List.forall_mem_cons.2 ⟨rm_F22_ok, List.forall_mem_cons.2 ⟨rm_F23_ok, List.forall_mem_cons.2 ⟨rm_F24_ok, List.forall_mem_cons.2 ⟨rm_F25_ok, forall_nil'⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

noncomputable def arm_rm : ArmRec := ⟨1, rm_rows, rm_faces⟩

/-! ### arm im+ (dir 2), data WUD_P4wA_1247_ip -/

noncomputable def ip_R0_0 : TRec := ⟨WUD_P4wA_1247_ip.T0_0, WUD_P4wA_1247_ip.V0_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-33547314) (-33547314) (33554432) (41943040), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (33565562) (33565562) (33554432) (41943040), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-33547314) (33565562) (41943040) (41943040), WUD_P4wA_1247_ip.F0, 1, 0, 0⟩,
    ⟨3, CBall.mk (123446755328) (123446755328) (0) (0), CBall.mk (-33547314) (33565562) (33554432) (41943040), WUD_P4wA_1247_ip.T0_1, 0, 0, 1⟩]⟩

theorem ip_R0_0_ok : chkRecN (445281771958) (449379210538) ip_R0_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T0_0_all))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T0_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_ip_00.T0_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_ip_00.T0_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.T0_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.T0_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩)

noncomputable def ip_R0_1 : TRec := ⟨WUD_P4wA_1247_ip.T0_1, WUD_P4wA_1247_ip.V0_1, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-33547314) (-33547314) (33554432) (41943040), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (33565562) (33565562) (33554432) (41943040), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-33547314) (33565562) (41943040) (41943040), WUD_P4wA_1247_ip.F1, 1, 1, 0⟩,
    ⟨3, CBall.mk (123446755328) (123446755328) (0) (0), CBall.mk (-33547314) (33565562) (33554432) (41943040), WUD_P4wA_1247_ip.T0_0, 0, 0, 0⟩]⟩

theorem ip_R0_1_ok : chkRecN (445281771958) (449379210538) ip_R0_1 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T0_1_all))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T0_1_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_ip_00.T0_1_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_ip_00.T0_1_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.T0_1_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.T0_1_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩)

noncomputable def ip_row0 : List TRec := [ip_R0_0, ip_R0_1]

theorem ip_row0_ok : ∀ r ∈ ip_row0, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨ip_R0_0_ok, List.forall_mem_cons.2 ⟨ip_R0_1_ok, forall_nil'⟩⟩

noncomputable def ip_R1_0 : TRec := ⟨WUD_P4wA_1247_ip.T1_0, WUD_P4wA_1247_ip.V1_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-41931918) (-41931918) (41943040) (52428800), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (41960431) (41960431) (41943040) (52428800), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-41931918) (-33547314) (41943040) (41943040), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (33565562) (41960431) (41943040) (41943040), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-33547314) (33565562) (41943040) (41943040), WUD_P4wA_1247_ip.F0, 1, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-41931918) (41960431) (52428800) (52428800), WUD_P4wA_1247_ip.F2, 1, 2, 0⟩,
    ⟨3, CBall.mk (123446755328) (123446755328) (0) (0), CBall.mk (-41931918) (41960431) (41943040) (52428800), WUD_P4wA_1247_ip.T1_1, 0, 1, 1⟩]⟩

theorem ip_R1_0_ok : chkRecN (445281771958) (449379210538) ip_R1_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T1_0_all)))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T1_0_all)))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T1_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T1_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T1_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_ip_00.T1_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_ip_00.T1_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.T1_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.T1_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩⟩)

noncomputable def ip_R1_1 : TRec := ⟨WUD_P4wA_1247_ip.T1_1, WUD_P4wA_1247_ip.V1_1, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-41931918) (-41931918) (41943040) (52428800), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (41960431) (41960431) (41943040) (52428800), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-41931918) (-33547314) (41943040) (41943040), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (33565562) (41960431) (41943040) (41943040), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-33547314) (33565562) (41943040) (41943040), WUD_P4wA_1247_ip.F1, 1, 1, 0⟩,
    ⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-41931918) (41960431) (52428800) (52428800), WUD_P4wA_1247_ip.F3, 1, 3, 0⟩,
    ⟨3, CBall.mk (123446755328) (123446755328) (0) (0), CBall.mk (-41931918) (41960431) (41943040) (52428800), WUD_P4wA_1247_ip.T1_0, 0, 1, 0⟩]⟩

theorem ip_R1_1_ok : chkRecN (445281771958) (449379210538) ip_R1_1 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T1_1_all)))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T1_1_all)))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T1_1_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T1_1_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T1_1_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_ip_00.T1_1_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_ip_00.T1_1_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.T1_1_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.T1_1_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩⟩)

noncomputable def ip_row1 : List TRec := [ip_R1_0, ip_R1_1]

theorem ip_row1_ok : ∀ r ∈ ip_row1, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨ip_R1_0_ok, List.forall_mem_cons.2 ⟨ip_R1_1_ok, forall_nil'⟩⟩

noncomputable def ip_R2_0 : TRec := ⟨WUD_P4wA_1247_ip.T2_0, WUD_P4wA_1247_ip.V2_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-52411422) (-52411422) (52428800) (65536000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (52455973) (52455973) (52428800) (65536000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-52411422) (-41931918) (52428800) (52428800), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (41960431) (52455973) (52428800) (52428800), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-41931918) (41960431) (52428800) (52428800), WUD_P4wA_1247_ip.F2, 1, 2, 0⟩,
    ⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-52411422) (52455973) (65536000) (65536000), WUD_P4wA_1247_ip.F6, 1, 6, 0⟩,
    ⟨3, CBall.mk (123446755328) (123446755328) (0) (0), CBall.mk (-52411422) (52455973) (52428800) (65536000), WUD_P4wA_1247_ip.T2_1, 0, 2, 1⟩]⟩

theorem ip_R2_0_ok : chkRecN (445281771958) (449379210538) ip_R2_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T2_0_all)))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T2_0_all)))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T2_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T2_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T2_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_ip_00.T2_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_ip_00.T2_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.T2_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.T2_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩⟩)

noncomputable def ip_R2_1 : TRec := ⟨WUD_P4wA_1247_ip.T2_1, WUD_P4wA_1247_ip.V2_1, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-52411422) (-52411422) (52428800) (65536000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (52455973) (52455973) (52428800) (65536000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-52411422) (-41931918) (52428800) (52428800), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (41960431) (52455973) (52428800) (52428800), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-41931918) (41960431) (52428800) (52428800), WUD_P4wA_1247_ip.F3, 1, 3, 0⟩,
    ⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-52411422) (52455973) (65536000) (65536000), WUD_P4wA_1247_ip.F7, 1, 7, 0⟩,
    ⟨3, CBall.mk (123446755328) (123446755328) (0) (0), CBall.mk (-52411422) (52455973) (52428800) (65536000), WUD_P4wA_1247_ip.T2_0, 0, 2, 0⟩]⟩

theorem ip_R2_1_ok : chkRecN (445281771958) (449379210538) ip_R2_1 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T2_1_all)))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T2_1_all)))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T2_1_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T2_1_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T2_1_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_ip_00.T2_1_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_ip_00.T2_1_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.T2_1_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.T2_1_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩⟩)

noncomputable def ip_row2 : List TRec := [ip_R2_0, ip_R2_1]

theorem ip_row2_ok : ∀ r ∈ ip_row2, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨ip_R2_0_ok, List.forall_mem_cons.2 ⟨ip_R2_1_ok, forall_nil'⟩⟩

noncomputable def ip_R3_0 : TRec := ⟨WUD_P4wA_1247_ip.T3_0, WUD_P4wA_1247_ip.V3_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-65508847) (-65508847) (65536000) (81920000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (65578457) (65578457) (65536000) (81920000), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-65508847) (-52411422) (65536000) (65536000), WUD_P4wA_1247_ip.F4, 1, 4, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (52455973) (65578457) (65536000) (65536000), WUD_P4wA_1247_ip.F5, 1, 5, 0⟩,
    ⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-52411422) (52455973) (65536000) (65536000), WUD_P4wA_1247_ip.F6, 1, 6, 0⟩,
    ⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-52411422) (52455973) (65536000) (65536000), WUD_P4wA_1247_ip.F7, 1, 7, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-65508847) (65578457) (81920000) (81920000), WUD_P4wA_1247_ip.F8, 1, 8, 0⟩]⟩

theorem ip_R3_0_ok : chkRecN (445281771958) (449379210538) ip_R3_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T3_0_all)))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T3_0_all)))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T3_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T3_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T3_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_ip_00.T3_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_ip_00.T3_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.T3_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.T3_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩⟩)

noncomputable def ip_row3 : List TRec := [ip_R3_0]

theorem ip_row3_ok : ∀ r ∈ ip_row3, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨ip_R3_0_ok, forall_nil'⟩

noncomputable def ip_R4_0 : TRec := ⟨WUD_P4wA_1247_ip.T4_0, WUD_P4wA_1247_ip.V4_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-81877573) (-81877573) (81920000) (102400000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (81986339) (81986339) (81920000) (102400000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-81877573) (-65508847) (81920000) (81920000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (65578457) (81986339) (81920000) (81920000), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-65508847) (65578457) (81920000) (81920000), WUD_P4wA_1247_ip.F8, 1, 8, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-81877573) (81986339) (102400000) (102400000), WUD_P4wA_1247_ip.F9, 1, 9, 0⟩]⟩

theorem ip_R4_0_ok : chkRecN (445281771958) (449379210538) ip_R4_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T4_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T4_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T4_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T4_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_ip_00.T4_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_ip_00.T4_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.T4_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.T4_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def ip_row4 : List TRec := [ip_R4_0]

theorem ip_row4_ok : ∀ r ∈ ip_row4, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨ip_R4_0_ok, forall_nil'⟩

noncomputable def ip_R5_0 : TRec := ⟨WUD_P4wA_1247_ip.T5_0, WUD_P4wA_1247_ip.V5_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-102333707) (-102333707) (102400000) (128000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (102503654) (102503654) (102400000) (128000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-102333707) (-81877573) (102400000) (102400000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (81986339) (102503654) (102400000) (102400000), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-81877573) (81986339) (102400000) (102400000), WUD_P4wA_1247_ip.F9, 1, 9, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-102333707) (102503654) (128000000) (128000000), WUD_P4wA_1247_ip.F10, 1, 10, 0⟩]⟩

theorem ip_R5_0_ok : chkRecN (445281771958) (449379210538) ip_R5_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T5_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T5_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T5_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T5_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_ip_00.T5_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_ip_00.T5_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.T5_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.T5_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def ip_row5 : List TRec := [ip_R5_0]

theorem ip_row5_ok : ∀ r ∈ ip_row5, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨ip_R5_0_ok, forall_nil'⟩

noncomputable def ip_R6_0 : TRec := ⟨WUD_P4wA_1247_ip.T6_0, WUD_P4wA_1247_ip.V6_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-127896417) (-127896417) (128000000) (160000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (128161959) (128161959) (128000000) (160000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-127896417) (-102333707) (128000000) (128000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (102503654) (128161959) (128000000) (128000000), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-102333707) (102503654) (128000000) (128000000), WUD_P4wA_1247_ip.F10, 1, 10, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-127896417) (128161959) (160000000) (160000000), WUD_P4wA_1247_ip.F11, 1, 11, 0⟩]⟩

theorem ip_R6_0_ok : chkRecN (445281771958) (449379210538) ip_R6_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T6_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T6_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T6_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T6_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_ip_00.T6_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_ip_00.T6_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.T6_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.T6_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def ip_row6 : List TRec := [ip_R6_0]

theorem ip_row6_ok : ∀ r ∈ ip_row6, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨ip_R6_0_ok, forall_nil'⟩

noncomputable def ip_R7_0 : TRec := ⟨WUD_P4wA_1247_ip.T7_0, WUD_P4wA_1247_ip.V7_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-159838152) (-159838152) (160000000) (200000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (160253060) (160253060) (160000000) (200000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-159838152) (-127896417) (160000000) (160000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (128161959) (160253060) (160000000) (160000000), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-127896417) (128161959) (160000000) (160000000), WUD_P4wA_1247_ip.F11, 1, 11, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-159838152) (160253060) (200000000) (200000000), WUD_P4wA_1247_ip.F12, 1, 12, 0⟩]⟩

theorem ip_R7_0_ok : chkRecN (445281771958) (449379210538) ip_R7_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T7_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T7_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T7_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T7_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_ip_00.T7_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_ip_00.T7_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.T7_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.T7_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def ip_row7 : List TRec := [ip_R7_0]

theorem ip_row7_ok : ∀ r ∈ ip_row7, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨ip_R7_0_ok, forall_nil'⟩

noncomputable def ip_R8_0 : TRec := ⟨WUD_P4wA_1247_ip.T8_0, WUD_P4wA_1247_ip.V8_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-199747113) (-199747113) (200000000) (250000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (200395403) (200395403) (200000000) (250000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-199747113) (-159838152) (200000000) (200000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (160253060) (200395403) (200000000) (200000000), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-159838152) (160253060) (200000000) (200000000), WUD_P4wA_1247_ip.F12, 1, 12, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-199747113) (200395403) (250000000) (250000000), WUD_P4wA_1247_ip.F13, 1, 13, 0⟩]⟩

theorem ip_R8_0_ok : chkRecN (445281771958) (449379210538) ip_R8_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T8_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T8_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T8_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T8_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_ip_00.T8_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_ip_00.T8_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.T8_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.T8_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def ip_row8 : List TRec := [ip_R8_0]

theorem ip_row8_ok : ∀ r ∈ ip_row8, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨ip_R8_0_ok, forall_nil'⟩

noncomputable def ip_R9_0 : TRec := ⟨WUD_P4wA_1247_ip.T9_0, WUD_P4wA_1247_ip.V9_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-249604866) (-249604866) (250000000) (312500000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (250617810) (250617810) (250000000) (312500000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-249604866) (-199747113) (250000000) (250000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (200395403) (250617810) (250000000) (250000000), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-199747113) (200395403) (250000000) (250000000), WUD_P4wA_1247_ip.F13, 1, 13, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-249604866) (250617810) (312500000) (312500000), WUD_P4wA_1247_ip.F14, 1, 14, 0⟩]⟩

theorem ip_R9_0_ok : chkRecN (445281771958) (449379210538) ip_R9_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T9_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T9_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T9_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T9_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_ip_00.T9_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_ip_00.T9_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.T9_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.T9_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def ip_row9 : List TRec := [ip_R9_0]

theorem ip_row9_ok : ∀ r ∈ ip_row9, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨ip_R9_0_ok, forall_nil'⟩

noncomputable def ip_R10_0 : TRec := ⟨WUD_P4wA_1247_ip.T10_0, WUD_P4wA_1247_ip.V10_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-311882610) (-311882610) (312500000) (390625000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (313465312) (313465312) (312500000) (390625000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-311882610) (-249604866) (312500000) (312500000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (250617810) (313465312) (312500000) (312500000), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-249604866) (250617810) (312500000) (312500000), WUD_P4wA_1247_ip.F14, 1, 14, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-311882610) (313465312) (390625000) (390625000), WUD_P4wA_1247_ip.F15, 1, 15, 0⟩]⟩

theorem ip_R10_0_ok : chkRecN (445281771958) (449379210538) ip_R10_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T10_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T10_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T10_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T10_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_ip_00.T10_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_ip_00.T10_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.T10_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.T10_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def ip_row10 : List TRec := [ip_R10_0]

theorem ip_row10_ok : ∀ r ∈ ip_row10, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨ip_R10_0_ok, forall_nil'⟩

noncomputable def ip_R11_0 : TRec := ⟨WUD_P4wA_1247_ip.T11_0, WUD_P4wA_1247_ip.V11_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-389660344) (-389660344) (390625000) (488281250), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (392133260) (392133260) (390625000) (488281250), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-389660344) (-311882610) (390625000) (390625000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (313465312) (392133260) (390625000) (390625000), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-311882610) (313465312) (390625000) (390625000), WUD_P4wA_1247_ip.F15, 1, 15, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-389660344) (392133260) (488281250) (488281250), WUD_P4wA_1247_ip.F16, 1, 16, 0⟩]⟩

theorem ip_R11_0_ok : chkRecN (445281771958) (449379210538) ip_R11_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T11_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T11_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T11_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T11_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_ip_00.T11_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_ip_00.T11_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.T11_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.T11_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def ip_row11 : List TRec := [ip_R11_0]

theorem ip_row11_ok : ∀ r ∈ ip_row11, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨ip_R11_0_ok, forall_nil'⟩

noncomputable def ip_R12_0 : TRec := ⟨WUD_P4wA_1247_ip.T12_0, WUD_P4wA_1247_ip.V12_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-486774011) (-486774011) (488281250) (610351562), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (490637808) (490637808) (488281250) (610351562), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-486774011) (-389660344) (488281250) (488281250), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (392133260) (490637808) (488281250) (488281250), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-389660344) (392133260) (488281250) (488281250), WUD_P4wA_1247_ip.F16, 1, 16, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-486774011) (490637808) (610351562) (610351562), WUD_P4wA_1247_ip.F17, 1, 17, 0⟩]⟩

theorem ip_R12_0_ok : chkRecN (445281771958) (449379210538) ip_R12_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T12_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T12_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T12_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T12_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_ip_00.T12_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_ip_00.T12_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.T12_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.T12_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def ip_row12 : List TRec := [ip_R12_0]

theorem ip_row12_ok : ∀ r ∈ ip_row12, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨ip_R12_0_ok, forall_nil'⟩

noncomputable def ip_R13_0 : TRec := ⟨WUD_P4wA_1247_ip.T13_0, WUD_P4wA_1247_ip.V13_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-607996598) (-607996598) (610351562) (762939452), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (614033451) (614033451) (610351562) (762939452), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-607996598) (-486774011) (610351562) (610351562), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (490637808) (614033451) (610351562) (610351562), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-486774011) (490637808) (610351562) (610351562), WUD_P4wA_1247_ip.F17, 1, 17, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-607996598) (614033451) (762939452) (762939452), WUD_P4wA_1247_ip.F18, 1, 18, 0⟩]⟩

theorem ip_R13_0_ok : chkRecN (445281771958) (449379210538) ip_R13_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T13_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T13_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T13_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T13_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_ip_00.T13_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_ip_00.T13_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.T13_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.T13_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def ip_row13 : List TRec := [ip_R13_0]

theorem ip_row13_ok : ∀ r ∈ ip_row13, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨ip_R13_0_ok, forall_nil'⟩

noncomputable def ip_R14_0 : TRec := ⟨WUD_P4wA_1247_ip.T14_0, WUD_P4wA_1247_ip.V14_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-759260058) (-759260058) (762939452) (953674315), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (768691835) (768691835) (762939452) (953674315), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-759260058) (-607996598) (762939452) (762939452), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (614033451) (768691835) (762939452) (762939452), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-607996598) (614033451) (762939452) (762939452), WUD_P4wA_1247_ip.F18, 1, 18, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-759260058) (768691835) (953674315) (953674315), WUD_P4wA_1247_ip.F19, 1, 19, 0⟩]⟩

theorem ip_R14_0_ok : chkRecN (445281771958) (449379210538) ip_R14_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T14_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T14_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T14_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T14_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_ip_00.T14_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_ip_00.T14_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.T14_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.T14_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def ip_row14 : List TRec := [ip_R14_0]

theorem ip_row14_ok : ∀ r ∈ ip_row14, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨ip_R14_0_ok, forall_nil'⟩

noncomputable def ip_R15_0 : TRec := ⟨WUD_P4wA_1247_ip.T15_0, WUD_P4wA_1247_ip.V15_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-947925829) (-947925829) (953674315) (1192092893), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (962661016) (962661016) (953674315) (1192092893), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-947925829) (-759260058) (953674315) (953674315), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (768691835) (962661016) (953674315) (953674315), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-759260058) (768691835) (953674315) (953674315), WUD_P4wA_1247_ip.F19, 1, 19, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-947925829) (962661016) (1192092893) (1192092893), WUD_P4wA_1247_ip.F20, 1, 20, 0⟩]⟩

theorem ip_R15_0_ok : chkRecN (445281771958) (449379210538) ip_R15_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T15_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T15_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T15_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T15_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_ip_00.T15_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_ip_00.T15_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.T15_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.T15_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def ip_row15 : List TRec := [ip_R15_0]

theorem ip_row15_ok : ∀ r ∈ ip_row15, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨ip_R15_0_ok, forall_nil'⟩

noncomputable def ip_R16_0 : TRec := ⟨WUD_P4wA_1247_ip.T16_0, WUD_P4wA_1247_ip.V16_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1183112283) (-1183112283) (1192092893) (1490116116), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1206131209) (1206131209) (1192092893) (1490116116), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1183112283) (-947925829) (1192092893) (1192092893), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (962661016) (1206131209) (1192092893) (1192092893), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-947925829) (962661016) (1192092893) (1192092893), WUD_P4wA_1247_ip.F20, 1, 20, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1183112283) (1206131209) (1490116116) (1490116116), WUD_P4wA_1247_ip.F21, 1, 21, 0⟩]⟩

theorem ip_R16_0_ok : chkRecN (445281771958) (449379210538) ip_R16_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T16_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T16_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T16_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T16_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_ip_00.T16_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_ip_00.T16_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.T16_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.T16_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def ip_row16 : List TRec := [ip_R16_0]

theorem ip_row16_ok : ∀ r ∈ ip_row16, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨ip_R16_0_ok, forall_nil'⟩

noncomputable def ip_R17_0 : TRec := ⟨WUD_P4wA_1247_ip.T17_0, WUD_P4wA_1247_ip.V17_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1476087323) (-1476087323) (1490116116) (1862645145), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1512042659) (1512042659) (1490116116) (1862645145), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1476087323) (-1183112283) (1490116116) (1490116116), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1206131209) (1512042659) (1490116116) (1490116116), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1183112283) (1206131209) (1490116116) (1490116116), WUD_P4wA_1247_ip.F21, 1, 21, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1476087323) (1512042659) (1862645145) (1862645145), WUD_P4wA_1247_ip.F22, 1, 22, 0⟩]⟩

theorem ip_R17_0_ok : chkRecN (445281771958) (449379210538) ip_R17_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T17_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T17_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T17_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T17_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_ip_00.T17_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_ip_00.T17_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.T17_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.T17_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def ip_row17 : List TRec := [ip_R17_0]

theorem ip_row17_ok : ∀ r ∈ ip_row17, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨ip_R17_0_ok, forall_nil'⟩

noncomputable def ip_R18_0 : TRec := ⟨WUD_P4wA_1247_ip.T18_0, WUD_P4wA_1247_ip.V18_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1840733487) (-1840733487) (1862645145) (2328306431), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1896885003) (1896885003) (1862645145) (2328306431), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1840733487) (-1476087323) (1862645145) (1862645145), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1512042659) (1896885003) (1862645145) (1862645145), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1476087323) (1512042659) (1862645145) (1862645145), WUD_P4wA_1247_ip.F22, 1, 22, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1840733487) (1896885003) (2328306431) (2328306431), WUD_P4wA_1247_ip.F23, 1, 23, 0⟩]⟩

theorem ip_R18_0_ok : chkRecN (445281771958) (449379210538) ip_R18_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T18_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T18_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T18_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T18_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_ip_00.T18_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_ip_00.T18_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.T18_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.T18_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def ip_row18 : List TRec := [ip_R18_0]

theorem ip_row18_ok : ∀ r ∈ ip_row18, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨ip_R18_0_ok, forall_nil'⟩

noncomputable def ip_R19_0 : TRec := ⟨WUD_P4wA_1247_ip.T19_0, WUD_P4wA_1247_ip.V19_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-2294089839) (-2294089839) (2328306431) (2910383038), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (2381756357) (2381756357) (2328306431) (2910383038), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-2294089839) (-1840733487) (2328306431) (2328306431), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1896885003) (2381756357) (2328306431) (2328306431), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1840733487) (1896885003) (2328306431) (2328306431), WUD_P4wA_1247_ip.F23, 1, 23, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-2294089839) (-1401777976) (2910383038) (2910383038), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1538584822) (2381756357) (2910383038) (2910383038), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1401777976) (1538584822) (2910383038) (2910383038), WUD_P4wA_1247_ip.F24, 1, 24, 0⟩]⟩

theorem ip_R19_0_ok : chkRecN (445281771958) (449379210538) ip_R19_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T19_0_all))))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T19_0_all))))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T19_0_all)))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T19_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T19_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T19_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_ip_00.T19_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_ip_00.T19_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.T19_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.T19_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩)

noncomputable def ip_row19 : List TRec := [ip_R19_0]

theorem ip_row19_ok : ∀ r ∈ ip_row19, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨ip_R19_0_ok, forall_nil'⟩

noncomputable def ip_R20_0 : TRec := ⟨WUD_P4wA_1247_ip.T20_0, WUD_P4wA_1247_ip.V20_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1401777976) (-1401777976) (2910383038) (3637978797), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1538584822) (1538584822) (2910383038) (3637978797), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1401777976) (1538584822) (2910383038) (2910383038), WUD_P4wA_1247_ip.F24, 1, 24, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1401777976) (-1230640619) (3637978797) (3637978797), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1430022981) (1538584822) (3637978797) (3637978797), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1230640619) (1430022981) (3637978797) (3637978797), WUD_P4wA_1247_ip.T21_0, 0, 21, 0⟩]⟩

theorem ip_R20_0_ok : chkRecN (445281771958) (449379210538) ip_R20_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T20_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T20_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T20_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T20_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_ip_00.T20_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_ip_00.T20_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.T20_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.T20_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def ip_row20 : List TRec := [ip_R20_0]

theorem ip_row20_ok : ∀ r ∈ ip_row20, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨ip_R20_0_ok, forall_nil'⟩

noncomputable def ip_R21_0 : TRec := ⟨WUD_P4wA_1247_ip.T21_0, WUD_P4wA_1247_ip.V21_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1230640619) (-1230640619) (3637978797) (4294967296), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1430022981) (1430022981) (3637978797) (4294967296), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1230640619) (1430022981) (3637978797) (3637978797), WUD_P4wA_1247_ip.T20_0, 0, 20, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1230640619) (-957775288) (4294967296) (4294967296), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1254476111) (1430022981) (4294967296) (4294967296), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-957775288) (1254476111) (4294967296) (4294967296), WUD_P4wA_1247_ip.F25, 1, 25, 0⟩]⟩

theorem ip_R21_0_ok : chkRecN (445281771958) (449379210538) ip_R21_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T21_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T21_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T21_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T21_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_ip_00.T21_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_ip_00.T21_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.T21_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.T21_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def ip_row21 : List TRec := [ip_R21_0]

theorem ip_row21_ok : ∀ r ∈ ip_row21, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨ip_R21_0_ok, forall_nil'⟩

noncomputable def ip_R22_0 : TRec := ⟨WUD_P4wA_1247_ip.T22_0, WUD_P4wA_1247_ip.V22_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-957775288) (-957775288) (4294967296) (5368709120), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1254476111) (1254476111) (4294967296) (5368709120), dTile, 0, 0, 0⟩,
    ⟨2, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-957775288) (1254476111) (5368709120) (5368709120), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-957775288) (1254476111) (4294967296) (4294967296), WUD_P4wA_1247_ip.F25, 1, 25, 0⟩]⟩

theorem ip_R22_0_ok : chkRecN (445281771958) (449379210538) ip_R22_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T22_0_all))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_ip_00.T22_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_ip_00.T22_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_ip_00.T22_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.T22_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.T22_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩)

noncomputable def ip_row22 : List TRec := [ip_R22_0]

theorem ip_row22_ok : ∀ r ∈ ip_row22, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨ip_R22_0_ok, forall_nil'⟩

noncomputable def ip_F0 : TRec := ⟨WUD_P4wA_1247_ip.F0, WUD_P4wA_1247_ip.VF0, [⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-33547314) (33565562) (41943040) (41943040), WUD_P4wA_1247_ip.T0_0, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-33547314) (33565562) (41943040) (41943040), WUD_P4wA_1247_ip.T1_0, 0, 1, 0⟩]⟩

theorem ip_F0_ok : chkRecN (445281771958) (449379210538) ip_F0 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_ip_00.F0_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.F0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.F0_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def ip_F1 : TRec := ⟨WUD_P4wA_1247_ip.F1, WUD_P4wA_1247_ip.VF1, [⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-33547314) (33565562) (41943040) (41943040), WUD_P4wA_1247_ip.T0_1, 0, 0, 1⟩,
    ⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-33547314) (33565562) (41943040) (41943040), WUD_P4wA_1247_ip.T1_1, 0, 1, 1⟩]⟩

theorem ip_F1_ok : chkRecN (445281771958) (449379210538) ip_F1 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_ip_00.F1_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.F1_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.F1_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def ip_F2 : TRec := ⟨WUD_P4wA_1247_ip.F2, WUD_P4wA_1247_ip.VF2, [⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-41931918) (41960431) (52428800) (52428800), WUD_P4wA_1247_ip.T1_0, 0, 1, 0⟩,
    ⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-41931918) (41960431) (52428800) (52428800), WUD_P4wA_1247_ip.T2_0, 0, 2, 0⟩]⟩

theorem ip_F2_ok : chkRecN (445281771958) (449379210538) ip_F2 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_ip_00.F2_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.F2_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.F2_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def ip_F3 : TRec := ⟨WUD_P4wA_1247_ip.F3, WUD_P4wA_1247_ip.VF3, [⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-41931918) (41960431) (52428800) (52428800), WUD_P4wA_1247_ip.T1_1, 0, 1, 1⟩,
    ⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-41931918) (41960431) (52428800) (52428800), WUD_P4wA_1247_ip.T2_1, 0, 2, 1⟩]⟩

theorem ip_F3_ok : chkRecN (445281771958) (449379210538) ip_F3 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_ip_00.F3_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.F3_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.F3_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def ip_F4 : TRec := ⟨WUD_P4wA_1247_ip.F4, WUD_P4wA_1247_ip.VF4, [⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-65508847) (-52411422) (65536000) (65536000), dTile, 0, 0, 0⟩]⟩

theorem ip_F4_ok : chkRecN (445281771958) (449379210538) ip_F4 = true :=
  chkRecN_mk (andL (WUC_P4wA_1247_ip_00.F4_all))
    (List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.F4_all), fun _ h => absurd h (by simp)⟩)

noncomputable def ip_F5 : TRec := ⟨WUD_P4wA_1247_ip.F5, WUD_P4wA_1247_ip.VF5, [⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (52455973) (65578457) (65536000) (65536000), dTile, 0, 0, 0⟩]⟩

theorem ip_F5_ok : chkRecN (445281771958) (449379210538) ip_F5 = true :=
  chkRecN_mk (andL (WUC_P4wA_1247_ip_00.F5_all))
    (List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.F5_all), fun _ h => absurd h (by simp)⟩)

noncomputable def ip_F6 : TRec := ⟨WUD_P4wA_1247_ip.F6, WUD_P4wA_1247_ip.VF6, [⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-52411422) (52455973) (65536000) (65536000), WUD_P4wA_1247_ip.T2_0, 0, 2, 0⟩,
    ⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-52411422) (52455973) (65536000) (65536000), WUD_P4wA_1247_ip.T3_0, 0, 3, 0⟩]⟩

theorem ip_F6_ok : chkRecN (445281771958) (449379210538) ip_F6 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_ip_00.F6_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.F6_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.F6_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def ip_F7 : TRec := ⟨WUD_P4wA_1247_ip.F7, WUD_P4wA_1247_ip.VF7, [⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-52411422) (52455973) (65536000) (65536000), WUD_P4wA_1247_ip.T2_1, 0, 2, 1⟩,
    ⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-52411422) (52455973) (65536000) (65536000), WUD_P4wA_1247_ip.T3_0, 0, 3, 0⟩]⟩

theorem ip_F7_ok : chkRecN (445281771958) (449379210538) ip_F7 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_ip_00.F7_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.F7_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.F7_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def ip_F8 : TRec := ⟨WUD_P4wA_1247_ip.F8, WUD_P4wA_1247_ip.VF8, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-65508847) (65578457) (81920000) (81920000), WUD_P4wA_1247_ip.T3_0, 0, 3, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-65508847) (65578457) (81920000) (81920000), WUD_P4wA_1247_ip.T4_0, 0, 4, 0⟩]⟩

theorem ip_F8_ok : chkRecN (445281771958) (449379210538) ip_F8 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_ip_00.F8_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.F8_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.F8_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def ip_F9 : TRec := ⟨WUD_P4wA_1247_ip.F9, WUD_P4wA_1247_ip.VF9, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-81877573) (81986339) (102400000) (102400000), WUD_P4wA_1247_ip.T4_0, 0, 4, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-81877573) (81986339) (102400000) (102400000), WUD_P4wA_1247_ip.T5_0, 0, 5, 0⟩]⟩

theorem ip_F9_ok : chkRecN (445281771958) (449379210538) ip_F9 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_ip_00.F9_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.F9_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.F9_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def ip_F10 : TRec := ⟨WUD_P4wA_1247_ip.F10, WUD_P4wA_1247_ip.VF10, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-102333707) (102503654) (128000000) (128000000), WUD_P4wA_1247_ip.T5_0, 0, 5, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-102333707) (102503654) (128000000) (128000000), WUD_P4wA_1247_ip.T6_0, 0, 6, 0⟩]⟩

theorem ip_F10_ok : chkRecN (445281771958) (449379210538) ip_F10 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_ip_00.F10_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.F10_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.F10_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def ip_F11 : TRec := ⟨WUD_P4wA_1247_ip.F11, WUD_P4wA_1247_ip.VF11, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-127896417) (128161959) (160000000) (160000000), WUD_P4wA_1247_ip.T6_0, 0, 6, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-127896417) (128161959) (160000000) (160000000), WUD_P4wA_1247_ip.T7_0, 0, 7, 0⟩]⟩

theorem ip_F11_ok : chkRecN (445281771958) (449379210538) ip_F11 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_ip_00.F11_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.F11_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.F11_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def ip_F12 : TRec := ⟨WUD_P4wA_1247_ip.F12, WUD_P4wA_1247_ip.VF12, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-159838152) (160253060) (200000000) (200000000), WUD_P4wA_1247_ip.T7_0, 0, 7, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-159838152) (160253060) (200000000) (200000000), WUD_P4wA_1247_ip.T8_0, 0, 8, 0⟩]⟩

theorem ip_F12_ok : chkRecN (445281771958) (449379210538) ip_F12 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_ip_00.F12_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.F12_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.F12_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def ip_F13 : TRec := ⟨WUD_P4wA_1247_ip.F13, WUD_P4wA_1247_ip.VF13, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-199747113) (200395403) (250000000) (250000000), WUD_P4wA_1247_ip.T8_0, 0, 8, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-199747113) (200395403) (250000000) (250000000), WUD_P4wA_1247_ip.T9_0, 0, 9, 0⟩]⟩

theorem ip_F13_ok : chkRecN (445281771958) (449379210538) ip_F13 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_ip_00.F13_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.F13_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.F13_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def ip_F14 : TRec := ⟨WUD_P4wA_1247_ip.F14, WUD_P4wA_1247_ip.VF14, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-249604866) (250617810) (312500000) (312500000), WUD_P4wA_1247_ip.T9_0, 0, 9, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-249604866) (250617810) (312500000) (312500000), WUD_P4wA_1247_ip.T10_0, 0, 10, 0⟩]⟩

theorem ip_F14_ok : chkRecN (445281771958) (449379210538) ip_F14 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_ip_00.F14_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.F14_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.F14_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def ip_F15 : TRec := ⟨WUD_P4wA_1247_ip.F15, WUD_P4wA_1247_ip.VF15, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-311882610) (313465312) (390625000) (390625000), WUD_P4wA_1247_ip.T10_0, 0, 10, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-311882610) (313465312) (390625000) (390625000), WUD_P4wA_1247_ip.T11_0, 0, 11, 0⟩]⟩

theorem ip_F15_ok : chkRecN (445281771958) (449379210538) ip_F15 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_ip_00.F15_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.F15_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.F15_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def ip_F16 : TRec := ⟨WUD_P4wA_1247_ip.F16, WUD_P4wA_1247_ip.VF16, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-389660344) (392133260) (488281250) (488281250), WUD_P4wA_1247_ip.T11_0, 0, 11, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-389660344) (392133260) (488281250) (488281250), WUD_P4wA_1247_ip.T12_0, 0, 12, 0⟩]⟩

theorem ip_F16_ok : chkRecN (445281771958) (449379210538) ip_F16 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_ip_00.F16_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.F16_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.F16_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def ip_F17 : TRec := ⟨WUD_P4wA_1247_ip.F17, WUD_P4wA_1247_ip.VF17, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-486774011) (490637808) (610351562) (610351562), WUD_P4wA_1247_ip.T12_0, 0, 12, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-486774011) (490637808) (610351562) (610351562), WUD_P4wA_1247_ip.T13_0, 0, 13, 0⟩]⟩

theorem ip_F17_ok : chkRecN (445281771958) (449379210538) ip_F17 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_ip_00.F17_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.F17_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.F17_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def ip_F18 : TRec := ⟨WUD_P4wA_1247_ip.F18, WUD_P4wA_1247_ip.VF18, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-607996598) (614033451) (762939452) (762939452), WUD_P4wA_1247_ip.T13_0, 0, 13, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-607996598) (614033451) (762939452) (762939452), WUD_P4wA_1247_ip.T14_0, 0, 14, 0⟩]⟩

theorem ip_F18_ok : chkRecN (445281771958) (449379210538) ip_F18 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_ip_00.F18_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.F18_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.F18_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def ip_F19 : TRec := ⟨WUD_P4wA_1247_ip.F19, WUD_P4wA_1247_ip.VF19, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-759260058) (768691835) (953674315) (953674315), WUD_P4wA_1247_ip.T14_0, 0, 14, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-759260058) (768691835) (953674315) (953674315), WUD_P4wA_1247_ip.T15_0, 0, 15, 0⟩]⟩

theorem ip_F19_ok : chkRecN (445281771958) (449379210538) ip_F19 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_ip_00.F19_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.F19_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.F19_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def ip_F20 : TRec := ⟨WUD_P4wA_1247_ip.F20, WUD_P4wA_1247_ip.VF20, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-947925829) (962661016) (1192092893) (1192092893), WUD_P4wA_1247_ip.T15_0, 0, 15, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-947925829) (962661016) (1192092893) (1192092893), WUD_P4wA_1247_ip.T16_0, 0, 16, 0⟩]⟩

theorem ip_F20_ok : chkRecN (445281771958) (449379210538) ip_F20 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_ip_00.F20_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.F20_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.F20_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def ip_F21 : TRec := ⟨WUD_P4wA_1247_ip.F21, WUD_P4wA_1247_ip.VF21, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1183112283) (1206131209) (1490116116) (1490116116), WUD_P4wA_1247_ip.T16_0, 0, 16, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1183112283) (1206131209) (1490116116) (1490116116), WUD_P4wA_1247_ip.T17_0, 0, 17, 0⟩]⟩

theorem ip_F21_ok : chkRecN (445281771958) (449379210538) ip_F21 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_ip_00.F21_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.F21_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.F21_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def ip_F22 : TRec := ⟨WUD_P4wA_1247_ip.F22, WUD_P4wA_1247_ip.VF22, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1476087323) (1512042659) (1862645145) (1862645145), WUD_P4wA_1247_ip.T17_0, 0, 17, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1476087323) (1512042659) (1862645145) (1862645145), WUD_P4wA_1247_ip.T18_0, 0, 18, 0⟩]⟩

theorem ip_F22_ok : chkRecN (445281771958) (449379210538) ip_F22 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_ip_00.F22_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.F22_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.F22_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def ip_F23 : TRec := ⟨WUD_P4wA_1247_ip.F23, WUD_P4wA_1247_ip.VF23, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1840733487) (1896885003) (2328306431) (2328306431), WUD_P4wA_1247_ip.T18_0, 0, 18, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1840733487) (1896885003) (2328306431) (2328306431), WUD_P4wA_1247_ip.T19_0, 0, 19, 0⟩]⟩

theorem ip_F23_ok : chkRecN (445281771958) (449379210538) ip_F23 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_ip_00.F23_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.F23_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.F23_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def ip_F24 : TRec := ⟨WUD_P4wA_1247_ip.F24, WUD_P4wA_1247_ip.VF24, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1401777976) (1538584822) (2910383038) (2910383038), WUD_P4wA_1247_ip.T19_0, 0, 19, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1401777976) (1538584822) (2910383038) (2910383038), WUD_P4wA_1247_ip.T20_0, 0, 20, 0⟩]⟩

theorem ip_F24_ok : chkRecN (445281771958) (449379210538) ip_F24 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_ip_00.F24_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.F24_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.F24_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def ip_F25 : TRec := ⟨WUD_P4wA_1247_ip.F25, WUD_P4wA_1247_ip.VF25, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-957775288) (1254476111) (4294967296) (4294967296), WUD_P4wA_1247_ip.T21_0, 0, 21, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-957775288) (1254476111) (4294967296) (4294967296), WUD_P4wA_1247_ip.T22_0, 0, 22, 0⟩]⟩

theorem ip_F25_ok : chkRecN (445281771958) (449379210538) ip_F25 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_ip_00.F25_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_ip_00.F25_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_ip_00.F25_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def ip_rows : List (List TRec) := [ip_row0, ip_row1, ip_row2, ip_row3, ip_row4, ip_row5, ip_row6, ip_row7, ip_row8, ip_row9, ip_row10, ip_row11, ip_row12, ip_row13, ip_row14, ip_row15, ip_row16, ip_row17, ip_row18, ip_row19, ip_row20, ip_row21, ip_row22]

theorem ip_rows_ok : ∀ row ∈ ip_rows, ∀ r ∈ row, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨ip_row0_ok, List.forall_mem_cons.2 ⟨ip_row1_ok, List.forall_mem_cons.2 ⟨ip_row2_ok, List.forall_mem_cons.2 ⟨ip_row3_ok, List.forall_mem_cons.2 ⟨ip_row4_ok, List.forall_mem_cons.2 ⟨ip_row5_ok, List.forall_mem_cons.2 ⟨ip_row6_ok, List.forall_mem_cons.2 ⟨ip_row7_ok, List.forall_mem_cons.2 ⟨ip_row8_ok, List.forall_mem_cons.2 ⟨ip_row9_ok, List.forall_mem_cons.2 ⟨ip_row10_ok, List.forall_mem_cons.2 ⟨ip_row11_ok, List.forall_mem_cons.2 ⟨ip_row12_ok, List.forall_mem_cons.2 ⟨ip_row13_ok, List.forall_mem_cons.2 ⟨ip_row14_ok, List.forall_mem_cons.2 ⟨ip_row15_ok, List.forall_mem_cons.2 ⟨ip_row16_ok, List.forall_mem_cons.2 ⟨ip_row17_ok, List.forall_mem_cons.2 ⟨ip_row18_ok, List.forall_mem_cons.2 ⟨ip_row19_ok, List.forall_mem_cons.2 ⟨ip_row20_ok, List.forall_mem_cons.2 ⟨ip_row21_ok, List.forall_mem_cons.2 ⟨ip_row22_ok, forall_nil'⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

noncomputable def ip_faces : List TRec := [ip_F0, ip_F1, ip_F2, ip_F3, ip_F4, ip_F5, ip_F6, ip_F7, ip_F8, ip_F9, ip_F10, ip_F11, ip_F12, ip_F13, ip_F14, ip_F15, ip_F16, ip_F17, ip_F18, ip_F19, ip_F20, ip_F21, ip_F22, ip_F23, ip_F24, ip_F25]

theorem ip_faces_ok : ∀ f ∈ ip_faces, chkRecN (445281771958) (449379210538) f = true :=
  List.forall_mem_cons.2 ⟨ip_F0_ok, List.forall_mem_cons.2 ⟨ip_F1_ok, List.forall_mem_cons.2 ⟨ip_F2_ok, List.forall_mem_cons.2 ⟨ip_F3_ok, List.forall_mem_cons.2 ⟨ip_F4_ok, List.forall_mem_cons.2 ⟨ip_F5_ok, List.forall_mem_cons.2 ⟨ip_F6_ok, List.forall_mem_cons.2 ⟨ip_F7_ok, List.forall_mem_cons.2 ⟨ip_F8_ok, List.forall_mem_cons.2 ⟨ip_F9_ok, List.forall_mem_cons.2 ⟨ip_F10_ok, List.forall_mem_cons.2 ⟨ip_F11_ok, List.forall_mem_cons.2 ⟨ip_F12_ok, List.forall_mem_cons.2 ⟨ip_F13_ok, List.forall_mem_cons.2 ⟨ip_F14_ok, List.forall_mem_cons.2 ⟨ip_F15_ok, List.forall_mem_cons.2 ⟨ip_F16_ok, List.forall_mem_cons.2 ⟨ip_F17_ok, List.forall_mem_cons.2 ⟨ip_F18_ok, List.forall_mem_cons.2 ⟨ip_F19_ok, List.forall_mem_cons.2 ⟨ip_F20_ok, List.forall_mem_cons.2 ⟨ip_F21_ok, List.forall_mem_cons.2 ⟨ip_F22_ok, List.forall_mem_cons.2 ⟨ip_F23_ok, List.forall_mem_cons.2 ⟨ip_F24_ok, List.forall_mem_cons.2 ⟨ip_F25_ok, forall_nil'⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

noncomputable def arm_ip : ArmRec := ⟨2, ip_rows, ip_faces⟩

/-! ### arm im- (dir 3), data WUD_P4wA_1247_im -/

noncomputable def im_R0_0 : TRec := ⟨WUD_P4wA_1247_im.T0_0, WUD_P4wA_1247_im.V0_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-33547314) (-33547314) (-41943040) (-33554432), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (33565562) (33565562) (-41943040) (-33554432), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-33547314) (33565562) (-41943040) (-41943040), WUD_P4wA_1247_im.F0, 1, 0, 0⟩,
    ⟨3, CBall.mk (123446755328) (123446755328) (0) (0), CBall.mk (-33547314) (33565562) (-41943040) (-33554432), WUD_P4wA_1247_im.T0_1, 0, 0, 1⟩]⟩

theorem im_R0_0_ok : chkRecN (445281771958) (449379210538) im_R0_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T0_0_all))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T0_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_im_00.T0_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_im_00.T0_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.T0_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.T0_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩)

noncomputable def im_R0_1 : TRec := ⟨WUD_P4wA_1247_im.T0_1, WUD_P4wA_1247_im.V0_1, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-33547314) (-33547314) (-41943040) (-33554432), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (33565562) (33565562) (-41943040) (-33554432), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-33547314) (33565562) (-41943040) (-41943040), WUD_P4wA_1247_im.F1, 1, 1, 0⟩,
    ⟨3, CBall.mk (123446755328) (123446755328) (0) (0), CBall.mk (-33547314) (33565562) (-41943040) (-33554432), WUD_P4wA_1247_im.T0_0, 0, 0, 0⟩]⟩

theorem im_R0_1_ok : chkRecN (445281771958) (449379210538) im_R0_1 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T0_1_all))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T0_1_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_im_00.T0_1_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_im_00.T0_1_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.T0_1_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.T0_1_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩)

noncomputable def im_row0 : List TRec := [im_R0_0, im_R0_1]

theorem im_row0_ok : ∀ r ∈ im_row0, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨im_R0_0_ok, List.forall_mem_cons.2 ⟨im_R0_1_ok, forall_nil'⟩⟩

noncomputable def im_R1_0 : TRec := ⟨WUD_P4wA_1247_im.T1_0, WUD_P4wA_1247_im.V1_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-41931918) (-41931918) (-52428800) (-41943040), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (41960431) (41960431) (-52428800) (-41943040), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-41931918) (-33547314) (-41943040) (-41943040), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (33565562) (41960431) (-41943040) (-41943040), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-33547314) (33565562) (-41943040) (-41943040), WUD_P4wA_1247_im.F0, 1, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-41931918) (41960431) (-52428800) (-52428800), WUD_P4wA_1247_im.F2, 1, 2, 0⟩,
    ⟨3, CBall.mk (123446755328) (123446755328) (0) (0), CBall.mk (-41931918) (41960431) (-52428800) (-41943040), WUD_P4wA_1247_im.T1_1, 0, 1, 1⟩]⟩

theorem im_R1_0_ok : chkRecN (445281771958) (449379210538) im_R1_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T1_0_all)))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T1_0_all)))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T1_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T1_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T1_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_im_00.T1_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_im_00.T1_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.T1_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.T1_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩⟩)

noncomputable def im_R1_1 : TRec := ⟨WUD_P4wA_1247_im.T1_1, WUD_P4wA_1247_im.V1_1, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-41931918) (-41931918) (-52428800) (-41943040), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (41960431) (41960431) (-52428800) (-41943040), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-41931918) (-33547314) (-41943040) (-41943040), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (33565562) (41960431) (-41943040) (-41943040), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-33547314) (33565562) (-41943040) (-41943040), WUD_P4wA_1247_im.F1, 1, 1, 0⟩,
    ⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-41931918) (41960431) (-52428800) (-52428800), WUD_P4wA_1247_im.F3, 1, 3, 0⟩,
    ⟨3, CBall.mk (123446755328) (123446755328) (0) (0), CBall.mk (-41931918) (41960431) (-52428800) (-41943040), WUD_P4wA_1247_im.T1_0, 0, 1, 0⟩]⟩

theorem im_R1_1_ok : chkRecN (445281771958) (449379210538) im_R1_1 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T1_1_all)))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T1_1_all)))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T1_1_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T1_1_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T1_1_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_im_00.T1_1_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_im_00.T1_1_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.T1_1_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.T1_1_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩⟩)

noncomputable def im_row1 : List TRec := [im_R1_0, im_R1_1]

theorem im_row1_ok : ∀ r ∈ im_row1, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨im_R1_0_ok, List.forall_mem_cons.2 ⟨im_R1_1_ok, forall_nil'⟩⟩

noncomputable def im_R2_0 : TRec := ⟨WUD_P4wA_1247_im.T2_0, WUD_P4wA_1247_im.V2_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-52411422) (-52411422) (-65536000) (-52428800), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (52455973) (52455973) (-65536000) (-52428800), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-52411422) (-41931918) (-52428800) (-52428800), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (41960431) (52455973) (-52428800) (-52428800), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-41931918) (41960431) (-52428800) (-52428800), WUD_P4wA_1247_im.F2, 1, 2, 0⟩,
    ⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-52411422) (52455973) (-65536000) (-65536000), WUD_P4wA_1247_im.F6, 1, 6, 0⟩,
    ⟨3, CBall.mk (123446755328) (123446755328) (0) (0), CBall.mk (-52411422) (52455973) (-65536000) (-52428800), WUD_P4wA_1247_im.T2_1, 0, 2, 1⟩]⟩

theorem im_R2_0_ok : chkRecN (445281771958) (449379210538) im_R2_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T2_0_all)))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T2_0_all)))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T2_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T2_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T2_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_im_00.T2_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_im_00.T2_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.T2_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.T2_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩⟩)

noncomputable def im_R2_1 : TRec := ⟨WUD_P4wA_1247_im.T2_1, WUD_P4wA_1247_im.V2_1, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-52411422) (-52411422) (-65536000) (-52428800), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (52455973) (52455973) (-65536000) (-52428800), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-52411422) (-41931918) (-52428800) (-52428800), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (41960431) (52455973) (-52428800) (-52428800), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-41931918) (41960431) (-52428800) (-52428800), WUD_P4wA_1247_im.F3, 1, 3, 0⟩,
    ⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-52411422) (52455973) (-65536000) (-65536000), WUD_P4wA_1247_im.F7, 1, 7, 0⟩,
    ⟨3, CBall.mk (123446755328) (123446755328) (0) (0), CBall.mk (-52411422) (52455973) (-65536000) (-52428800), WUD_P4wA_1247_im.T2_0, 0, 2, 0⟩]⟩

theorem im_R2_1_ok : chkRecN (445281771958) (449379210538) im_R2_1 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T2_1_all)))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T2_1_all)))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T2_1_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T2_1_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T2_1_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_im_00.T2_1_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_im_00.T2_1_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.T2_1_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.T2_1_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩⟩)

noncomputable def im_row2 : List TRec := [im_R2_0, im_R2_1]

theorem im_row2_ok : ∀ r ∈ im_row2, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨im_R2_0_ok, List.forall_mem_cons.2 ⟨im_R2_1_ok, forall_nil'⟩⟩

noncomputable def im_R3_0 : TRec := ⟨WUD_P4wA_1247_im.T3_0, WUD_P4wA_1247_im.V3_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-65508847) (-65508847) (-81920000) (-65536000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (65578457) (65578457) (-81920000) (-65536000), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-65508847) (-52411422) (-65536000) (-65536000), WUD_P4wA_1247_im.F4, 1, 4, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (52455973) (65578457) (-65536000) (-65536000), WUD_P4wA_1247_im.F5, 1, 5, 0⟩,
    ⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-52411422) (52455973) (-65536000) (-65536000), WUD_P4wA_1247_im.F6, 1, 6, 0⟩,
    ⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-52411422) (52455973) (-65536000) (-65536000), WUD_P4wA_1247_im.F7, 1, 7, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-65508847) (65578457) (-81920000) (-81920000), WUD_P4wA_1247_im.F8, 1, 8, 0⟩]⟩

theorem im_R3_0_ok : chkRecN (445281771958) (449379210538) im_R3_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T3_0_all)))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T3_0_all)))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T3_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T3_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T3_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_im_00.T3_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_im_00.T3_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.T3_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.T3_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩⟩)

noncomputable def im_row3 : List TRec := [im_R3_0]

theorem im_row3_ok : ∀ r ∈ im_row3, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨im_R3_0_ok, forall_nil'⟩

noncomputable def im_R4_0 : TRec := ⟨WUD_P4wA_1247_im.T4_0, WUD_P4wA_1247_im.V4_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-81877573) (-81877573) (-102400000) (-81920000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (81986339) (81986339) (-102400000) (-81920000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-81877573) (-65508847) (-81920000) (-81920000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (65578457) (81986339) (-81920000) (-81920000), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-65508847) (65578457) (-81920000) (-81920000), WUD_P4wA_1247_im.F8, 1, 8, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-81877573) (81986339) (-102400000) (-102400000), WUD_P4wA_1247_im.F9, 1, 9, 0⟩]⟩

theorem im_R4_0_ok : chkRecN (445281771958) (449379210538) im_R4_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T4_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T4_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T4_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T4_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_im_00.T4_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_im_00.T4_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.T4_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.T4_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def im_row4 : List TRec := [im_R4_0]

theorem im_row4_ok : ∀ r ∈ im_row4, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨im_R4_0_ok, forall_nil'⟩

noncomputable def im_R5_0 : TRec := ⟨WUD_P4wA_1247_im.T5_0, WUD_P4wA_1247_im.V5_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-102333707) (-102333707) (-128000000) (-102400000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (102503654) (102503654) (-128000000) (-102400000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-102333707) (-81877573) (-102400000) (-102400000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (81986339) (102503654) (-102400000) (-102400000), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-81877573) (81986339) (-102400000) (-102400000), WUD_P4wA_1247_im.F9, 1, 9, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-102333707) (102503654) (-128000000) (-128000000), WUD_P4wA_1247_im.F10, 1, 10, 0⟩]⟩

theorem im_R5_0_ok : chkRecN (445281771958) (449379210538) im_R5_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T5_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T5_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T5_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T5_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_im_00.T5_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_im_00.T5_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.T5_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.T5_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def im_row5 : List TRec := [im_R5_0]

theorem im_row5_ok : ∀ r ∈ im_row5, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨im_R5_0_ok, forall_nil'⟩

noncomputable def im_R6_0 : TRec := ⟨WUD_P4wA_1247_im.T6_0, WUD_P4wA_1247_im.V6_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-127896417) (-127896417) (-160000000) (-128000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (128161959) (128161959) (-160000000) (-128000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-127896417) (-102333707) (-128000000) (-128000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (102503654) (128161959) (-128000000) (-128000000), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-102333707) (102503654) (-128000000) (-128000000), WUD_P4wA_1247_im.F10, 1, 10, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-127896417) (128161959) (-160000000) (-160000000), WUD_P4wA_1247_im.F11, 1, 11, 0⟩]⟩

theorem im_R6_0_ok : chkRecN (445281771958) (449379210538) im_R6_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T6_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T6_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T6_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T6_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_im_00.T6_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_im_00.T6_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.T6_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.T6_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def im_row6 : List TRec := [im_R6_0]

theorem im_row6_ok : ∀ r ∈ im_row6, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨im_R6_0_ok, forall_nil'⟩

noncomputable def im_R7_0 : TRec := ⟨WUD_P4wA_1247_im.T7_0, WUD_P4wA_1247_im.V7_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-159838152) (-159838152) (-200000000) (-160000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (160253060) (160253060) (-200000000) (-160000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-159838152) (-127896417) (-160000000) (-160000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (128161959) (160253060) (-160000000) (-160000000), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-127896417) (128161959) (-160000000) (-160000000), WUD_P4wA_1247_im.F11, 1, 11, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-159838152) (160253060) (-200000000) (-200000000), WUD_P4wA_1247_im.F12, 1, 12, 0⟩]⟩

theorem im_R7_0_ok : chkRecN (445281771958) (449379210538) im_R7_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T7_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T7_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T7_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T7_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_im_00.T7_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_im_00.T7_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.T7_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.T7_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def im_row7 : List TRec := [im_R7_0]

theorem im_row7_ok : ∀ r ∈ im_row7, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨im_R7_0_ok, forall_nil'⟩

noncomputable def im_R8_0 : TRec := ⟨WUD_P4wA_1247_im.T8_0, WUD_P4wA_1247_im.V8_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-199747113) (-199747113) (-250000000) (-200000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (200395403) (200395403) (-250000000) (-200000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-199747113) (-159838152) (-200000000) (-200000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (160253060) (200395403) (-200000000) (-200000000), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-159838152) (160253060) (-200000000) (-200000000), WUD_P4wA_1247_im.F12, 1, 12, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-199747113) (200395403) (-250000000) (-250000000), WUD_P4wA_1247_im.F13, 1, 13, 0⟩]⟩

theorem im_R8_0_ok : chkRecN (445281771958) (449379210538) im_R8_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T8_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T8_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T8_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T8_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_im_00.T8_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_im_00.T8_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.T8_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.T8_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def im_row8 : List TRec := [im_R8_0]

theorem im_row8_ok : ∀ r ∈ im_row8, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨im_R8_0_ok, forall_nil'⟩

noncomputable def im_R9_0 : TRec := ⟨WUD_P4wA_1247_im.T9_0, WUD_P4wA_1247_im.V9_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-249604866) (-249604866) (-312500000) (-250000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (250617810) (250617810) (-312500000) (-250000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-249604866) (-199747113) (-250000000) (-250000000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (200395403) (250617810) (-250000000) (-250000000), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-199747113) (200395403) (-250000000) (-250000000), WUD_P4wA_1247_im.F13, 1, 13, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-249604866) (250617810) (-312500000) (-312500000), WUD_P4wA_1247_im.F14, 1, 14, 0⟩]⟩

theorem im_R9_0_ok : chkRecN (445281771958) (449379210538) im_R9_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T9_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T9_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T9_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T9_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_im_00.T9_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_im_00.T9_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.T9_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.T9_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def im_row9 : List TRec := [im_R9_0]

theorem im_row9_ok : ∀ r ∈ im_row9, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨im_R9_0_ok, forall_nil'⟩

noncomputable def im_R10_0 : TRec := ⟨WUD_P4wA_1247_im.T10_0, WUD_P4wA_1247_im.V10_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-311882610) (-311882610) (-390625000) (-312500000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (313465312) (313465312) (-390625000) (-312500000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-311882610) (-249604866) (-312500000) (-312500000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (250617810) (313465312) (-312500000) (-312500000), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-249604866) (250617810) (-312500000) (-312500000), WUD_P4wA_1247_im.F14, 1, 14, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-311882610) (313465312) (-390625000) (-390625000), WUD_P4wA_1247_im.F15, 1, 15, 0⟩]⟩

theorem im_R10_0_ok : chkRecN (445281771958) (449379210538) im_R10_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T10_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T10_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T10_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T10_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_im_00.T10_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_im_00.T10_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.T10_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.T10_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def im_row10 : List TRec := [im_R10_0]

theorem im_row10_ok : ∀ r ∈ im_row10, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨im_R10_0_ok, forall_nil'⟩

noncomputable def im_R11_0 : TRec := ⟨WUD_P4wA_1247_im.T11_0, WUD_P4wA_1247_im.V11_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-389660344) (-389660344) (-488281250) (-390625000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (392133260) (392133260) (-488281250) (-390625000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-389660344) (-311882610) (-390625000) (-390625000), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (313465312) (392133260) (-390625000) (-390625000), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-311882610) (313465312) (-390625000) (-390625000), WUD_P4wA_1247_im.F15, 1, 15, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-389660344) (392133260) (-488281250) (-488281250), WUD_P4wA_1247_im.F16, 1, 16, 0⟩]⟩

theorem im_R11_0_ok : chkRecN (445281771958) (449379210538) im_R11_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T11_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T11_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T11_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T11_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_im_00.T11_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_im_00.T11_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.T11_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.T11_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def im_row11 : List TRec := [im_R11_0]

theorem im_row11_ok : ∀ r ∈ im_row11, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨im_R11_0_ok, forall_nil'⟩

noncomputable def im_R12_0 : TRec := ⟨WUD_P4wA_1247_im.T12_0, WUD_P4wA_1247_im.V12_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-486774011) (-486774011) (-610351562) (-488281250), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (490637808) (490637808) (-610351562) (-488281250), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-486774011) (-389660344) (-488281250) (-488281250), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (392133260) (490637808) (-488281250) (-488281250), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-389660344) (392133260) (-488281250) (-488281250), WUD_P4wA_1247_im.F16, 1, 16, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-486774011) (490637808) (-610351562) (-610351562), WUD_P4wA_1247_im.F17, 1, 17, 0⟩]⟩

theorem im_R12_0_ok : chkRecN (445281771958) (449379210538) im_R12_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T12_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T12_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T12_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T12_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_im_00.T12_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_im_00.T12_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.T12_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.T12_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def im_row12 : List TRec := [im_R12_0]

theorem im_row12_ok : ∀ r ∈ im_row12, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨im_R12_0_ok, forall_nil'⟩

noncomputable def im_R13_0 : TRec := ⟨WUD_P4wA_1247_im.T13_0, WUD_P4wA_1247_im.V13_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-607996598) (-607996598) (-762939452) (-610351562), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (614033451) (614033451) (-762939452) (-610351562), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-607996598) (-486774011) (-610351562) (-610351562), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (490637808) (614033451) (-610351562) (-610351562), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-486774011) (490637808) (-610351562) (-610351562), WUD_P4wA_1247_im.F17, 1, 17, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-607996598) (614033451) (-762939452) (-762939452), WUD_P4wA_1247_im.F18, 1, 18, 0⟩]⟩

theorem im_R13_0_ok : chkRecN (445281771958) (449379210538) im_R13_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T13_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T13_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T13_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T13_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_im_00.T13_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_im_00.T13_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.T13_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.T13_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def im_row13 : List TRec := [im_R13_0]

theorem im_row13_ok : ∀ r ∈ im_row13, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨im_R13_0_ok, forall_nil'⟩

noncomputable def im_R14_0 : TRec := ⟨WUD_P4wA_1247_im.T14_0, WUD_P4wA_1247_im.V14_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-759260058) (-759260058) (-953674315) (-762939452), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (768691835) (768691835) (-953674315) (-762939452), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-759260058) (-607996598) (-762939452) (-762939452), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (614033451) (768691835) (-762939452) (-762939452), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-607996598) (614033451) (-762939452) (-762939452), WUD_P4wA_1247_im.F18, 1, 18, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-759260058) (768691835) (-953674315) (-953674315), WUD_P4wA_1247_im.F19, 1, 19, 0⟩]⟩

theorem im_R14_0_ok : chkRecN (445281771958) (449379210538) im_R14_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T14_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T14_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T14_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T14_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_im_00.T14_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_im_00.T14_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.T14_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.T14_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def im_row14 : List TRec := [im_R14_0]

theorem im_row14_ok : ∀ r ∈ im_row14, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨im_R14_0_ok, forall_nil'⟩

noncomputable def im_R15_0 : TRec := ⟨WUD_P4wA_1247_im.T15_0, WUD_P4wA_1247_im.V15_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-947925829) (-947925829) (-1192092893) (-953674315), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (962661016) (962661016) (-1192092893) (-953674315), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-947925829) (-759260058) (-953674315) (-953674315), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (768691835) (962661016) (-953674315) (-953674315), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-759260058) (768691835) (-953674315) (-953674315), WUD_P4wA_1247_im.F19, 1, 19, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-947925829) (962661016) (-1192092893) (-1192092893), WUD_P4wA_1247_im.F20, 1, 20, 0⟩]⟩

theorem im_R15_0_ok : chkRecN (445281771958) (449379210538) im_R15_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T15_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T15_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T15_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T15_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_im_00.T15_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_im_00.T15_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.T15_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.T15_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def im_row15 : List TRec := [im_R15_0]

theorem im_row15_ok : ∀ r ∈ im_row15, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨im_R15_0_ok, forall_nil'⟩

noncomputable def im_R16_0 : TRec := ⟨WUD_P4wA_1247_im.T16_0, WUD_P4wA_1247_im.V16_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1183112283) (-1183112283) (-1490116116) (-1192092893), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1206131209) (1206131209) (-1490116116) (-1192092893), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1183112283) (-947925829) (-1192092893) (-1192092893), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (962661016) (1206131209) (-1192092893) (-1192092893), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-947925829) (962661016) (-1192092893) (-1192092893), WUD_P4wA_1247_im.F20, 1, 20, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1183112283) (1206131209) (-1490116116) (-1490116116), WUD_P4wA_1247_im.F21, 1, 21, 0⟩]⟩

theorem im_R16_0_ok : chkRecN (445281771958) (449379210538) im_R16_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T16_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T16_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T16_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T16_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_im_00.T16_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_im_00.T16_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.T16_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.T16_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def im_row16 : List TRec := [im_R16_0]

theorem im_row16_ok : ∀ r ∈ im_row16, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨im_R16_0_ok, forall_nil'⟩

noncomputable def im_R17_0 : TRec := ⟨WUD_P4wA_1247_im.T17_0, WUD_P4wA_1247_im.V17_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1476087323) (-1476087323) (-1862645145) (-1490116116), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1512042659) (1512042659) (-1862645145) (-1490116116), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1476087323) (-1183112283) (-1490116116) (-1490116116), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1206131209) (1512042659) (-1490116116) (-1490116116), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1183112283) (1206131209) (-1490116116) (-1490116116), WUD_P4wA_1247_im.F21, 1, 21, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1476087323) (1512042659) (-1862645145) (-1862645145), WUD_P4wA_1247_im.F22, 1, 22, 0⟩]⟩

theorem im_R17_0_ok : chkRecN (445281771958) (449379210538) im_R17_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T17_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T17_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T17_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T17_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_im_00.T17_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_im_00.T17_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.T17_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.T17_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def im_row17 : List TRec := [im_R17_0]

theorem im_row17_ok : ∀ r ∈ im_row17, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨im_R17_0_ok, forall_nil'⟩

noncomputable def im_R18_0 : TRec := ⟨WUD_P4wA_1247_im.T18_0, WUD_P4wA_1247_im.V18_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1840733487) (-1840733487) (-2328306431) (-1862645145), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1896885003) (1896885003) (-2328306431) (-1862645145), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1840733487) (-1476087323) (-1862645145) (-1862645145), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1512042659) (1896885003) (-1862645145) (-1862645145), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1476087323) (1512042659) (-1862645145) (-1862645145), WUD_P4wA_1247_im.F22, 1, 22, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1840733487) (1896885003) (-2328306431) (-2328306431), WUD_P4wA_1247_im.F23, 1, 23, 0⟩]⟩

theorem im_R18_0_ok : chkRecN (445281771958) (449379210538) im_R18_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T18_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T18_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T18_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T18_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_im_00.T18_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_im_00.T18_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.T18_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.T18_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def im_row18 : List TRec := [im_R18_0]

theorem im_row18_ok : ∀ r ∈ im_row18, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨im_R18_0_ok, forall_nil'⟩

noncomputable def im_R19_0 : TRec := ⟨WUD_P4wA_1247_im.T19_0, WUD_P4wA_1247_im.V19_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-2294089839) (-2294089839) (-2910383038) (-2328306431), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (2381756357) (2381756357) (-2910383038) (-2328306431), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-2294089839) (-1840733487) (-2328306431) (-2328306431), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1896885003) (2381756357) (-2328306431) (-2328306431), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1840733487) (1896885003) (-2328306431) (-2328306431), WUD_P4wA_1247_im.F23, 1, 23, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-2294089839) (-1401777976) (-2910383038) (-2910383038), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1538584822) (2381756357) (-2910383038) (-2910383038), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1401777976) (1538584822) (-2910383038) (-2910383038), WUD_P4wA_1247_im.F24, 1, 24, 0⟩]⟩

theorem im_R19_0_ok : chkRecN (445281771958) (449379210538) im_R19_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T19_0_all))))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T19_0_all))))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T19_0_all)))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T19_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T19_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T19_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_im_00.T19_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_im_00.T19_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.T19_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.T19_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩)

noncomputable def im_row19 : List TRec := [im_R19_0]

theorem im_row19_ok : ∀ r ∈ im_row19, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨im_R19_0_ok, forall_nil'⟩

noncomputable def im_R20_0 : TRec := ⟨WUD_P4wA_1247_im.T20_0, WUD_P4wA_1247_im.V20_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1401777976) (-1401777976) (-3637978797) (-2910383038), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1538584822) (1538584822) (-3637978797) (-2910383038), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1401777976) (1538584822) (-2910383038) (-2910383038), WUD_P4wA_1247_im.F24, 1, 24, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1401777976) (-1230640619) (-3637978797) (-3637978797), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1430022981) (1538584822) (-3637978797) (-3637978797), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1230640619) (1430022981) (-3637978797) (-3637978797), WUD_P4wA_1247_im.T21_0, 0, 21, 0⟩]⟩

theorem im_R20_0_ok : chkRecN (445281771958) (449379210538) im_R20_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T20_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T20_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T20_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T20_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_im_00.T20_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_im_00.T20_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.T20_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.T20_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def im_row20 : List TRec := [im_R20_0]

theorem im_row20_ok : ∀ r ∈ im_row20, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨im_R20_0_ok, forall_nil'⟩

noncomputable def im_R21_0 : TRec := ⟨WUD_P4wA_1247_im.T21_0, WUD_P4wA_1247_im.V21_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1230640619) (-1230640619) (-4294967296) (-3637978797), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1430022981) (1430022981) (-4294967296) (-3637978797), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1230640619) (1430022981) (-3637978797) (-3637978797), WUD_P4wA_1247_im.T20_0, 0, 20, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1230640619) (-957775288) (-4294967296) (-4294967296), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1254476111) (1430022981) (-4294967296) (-4294967296), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-957775288) (1254476111) (-4294967296) (-4294967296), WUD_P4wA_1247_im.T22_0, 0, 22, 0⟩]⟩

theorem im_R21_0_ok : chkRecN (445281771958) (449379210538) im_R21_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T21_0_all))))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T21_0_all))))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T21_0_all)))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T21_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_im_00.T21_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_im_00.T21_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.T21_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.T21_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩⟩⟩)

noncomputable def im_row21 : List TRec := [im_R21_0]

theorem im_row21_ok : ∀ r ∈ im_row21, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨im_R21_0_ok, forall_nil'⟩

noncomputable def im_R22_0 : TRec := ⟨WUD_P4wA_1247_im.T22_0, WUD_P4wA_1247_im.V22_0, [⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-957775288) (-957775288) (-5368709120) (-4294967296), dTile, 0, 0, 0⟩,
    ⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (1254476111) (1254476111) (-5368709120) (-4294967296), dTile, 0, 0, 0⟩,
    ⟨2, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-957775288) (1254476111) (-5368709120) (-5368709120), dTile, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-957775288) (1254476111) (-4294967296) (-4294967296), WUD_P4wA_1247_im.T21_0, 0, 21, 0⟩]⟩

theorem im_R22_0_ok : chkRecN (445281771958) (449379210538) im_R22_0 = true :=
  chkRecN_mk (andL (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T22_0_all))))))
    (List.forall_mem_cons.2 ⟨andR (andL (andL (andL (andL (WUC_P4wA_1247_im_00.T22_0_all))))), List.forall_mem_cons.2 ⟨andR (andL (andL (andL (WUC_P4wA_1247_im_00.T22_0_all)))), List.forall_mem_cons.2 ⟨andR (andL (andL (WUC_P4wA_1247_im_00.T22_0_all))), List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.T22_0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.T22_0_all), fun _ h => absurd h (by simp)⟩⟩⟩⟩⟩)

noncomputable def im_row22 : List TRec := [im_R22_0]

theorem im_row22_ok : ∀ r ∈ im_row22, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨im_R22_0_ok, forall_nil'⟩

noncomputable def im_F0 : TRec := ⟨WUD_P4wA_1247_im.F0, WUD_P4wA_1247_im.VF0, [⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-33547314) (33565562) (-41943040) (-41943040), WUD_P4wA_1247_im.T0_0, 0, 0, 0⟩,
    ⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-33547314) (33565562) (-41943040) (-41943040), WUD_P4wA_1247_im.T1_0, 0, 1, 0⟩]⟩

theorem im_F0_ok : chkRecN (445281771958) (449379210538) im_F0 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_im_00.F0_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.F0_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.F0_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def im_F1 : TRec := ⟨WUD_P4wA_1247_im.F1, WUD_P4wA_1247_im.VF1, [⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-33547314) (33565562) (-41943040) (-41943040), WUD_P4wA_1247_im.T0_1, 0, 0, 1⟩,
    ⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-33547314) (33565562) (-41943040) (-41943040), WUD_P4wA_1247_im.T1_1, 0, 1, 1⟩]⟩

theorem im_F1_ok : chkRecN (445281771958) (449379210538) im_F1 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_im_00.F1_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.F1_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.F1_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def im_F2 : TRec := ⟨WUD_P4wA_1247_im.F2, WUD_P4wA_1247_im.VF2, [⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-41931918) (41960431) (-52428800) (-52428800), WUD_P4wA_1247_im.T1_0, 0, 1, 0⟩,
    ⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-41931918) (41960431) (-52428800) (-52428800), WUD_P4wA_1247_im.T2_0, 0, 2, 0⟩]⟩

theorem im_F2_ok : chkRecN (445281771958) (449379210538) im_F2 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_im_00.F2_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.F2_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.F2_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def im_F3 : TRec := ⟨WUD_P4wA_1247_im.F3, WUD_P4wA_1247_im.VF3, [⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-41931918) (41960431) (-52428800) (-52428800), WUD_P4wA_1247_im.T1_1, 0, 1, 1⟩,
    ⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-41931918) (41960431) (-52428800) (-52428800), WUD_P4wA_1247_im.T2_1, 0, 2, 1⟩]⟩

theorem im_F3_ok : chkRecN (445281771958) (449379210538) im_F3 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_im_00.F3_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.F3_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.F3_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def im_F4 : TRec := ⟨WUD_P4wA_1247_im.F4, WUD_P4wA_1247_im.VF4, [⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-65508847) (-52411422) (-65536000) (-65536000), dTile, 0, 0, 0⟩]⟩

theorem im_F4_ok : chkRecN (445281771958) (449379210538) im_F4 = true :=
  chkRecN_mk (andL (WUC_P4wA_1247_im_00.F4_all))
    (List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.F4_all), fun _ h => absurd h (by simp)⟩)

noncomputable def im_F5 : TRec := ⟨WUD_P4wA_1247_im.F5, WUD_P4wA_1247_im.VF5, [⟨1, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (52455973) (65578457) (-65536000) (-65536000), dTile, 0, 0, 0⟩]⟩

theorem im_F5_ok : chkRecN (445281771958) (449379210538) im_F5 = true :=
  chkRecN_mk (andL (WUC_P4wA_1247_im_00.F5_all))
    (List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.F5_all), fun _ h => absurd h (by simp)⟩)

noncomputable def im_F6 : TRec := ⟨WUD_P4wA_1247_im.F6, WUD_P4wA_1247_im.VF6, [⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-52411422) (52455973) (-65536000) (-65536000), WUD_P4wA_1247_im.T2_0, 0, 2, 0⟩,
    ⟨3, CBall.mk (123413200896) (123446755328) (0) (0), CBall.mk (-52411422) (52455973) (-65536000) (-65536000), WUD_P4wA_1247_im.T3_0, 0, 3, 0⟩]⟩

theorem im_F6_ok : chkRecN (445281771958) (449379210538) im_F6 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_im_00.F6_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.F6_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.F6_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def im_F7 : TRec := ⟨WUD_P4wA_1247_im.F7, WUD_P4wA_1247_im.VF7, [⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-52411422) (52455973) (-65536000) (-65536000), WUD_P4wA_1247_im.T2_1, 0, 2, 1⟩,
    ⟨3, CBall.mk (123446755328) (123480309760) (0) (0), CBall.mk (-52411422) (52455973) (-65536000) (-65536000), WUD_P4wA_1247_im.T3_0, 0, 3, 0⟩]⟩

theorem im_F7_ok : chkRecN (445281771958) (449379210538) im_F7 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_im_00.F7_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.F7_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.F7_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def im_F8 : TRec := ⟨WUD_P4wA_1247_im.F8, WUD_P4wA_1247_im.VF8, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-65508847) (65578457) (-81920000) (-81920000), WUD_P4wA_1247_im.T3_0, 0, 3, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-65508847) (65578457) (-81920000) (-81920000), WUD_P4wA_1247_im.T4_0, 0, 4, 0⟩]⟩

theorem im_F8_ok : chkRecN (445281771958) (449379210538) im_F8 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_im_00.F8_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.F8_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.F8_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def im_F9 : TRec := ⟨WUD_P4wA_1247_im.F9, WUD_P4wA_1247_im.VF9, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-81877573) (81986339) (-102400000) (-102400000), WUD_P4wA_1247_im.T4_0, 0, 4, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-81877573) (81986339) (-102400000) (-102400000), WUD_P4wA_1247_im.T5_0, 0, 5, 0⟩]⟩

theorem im_F9_ok : chkRecN (445281771958) (449379210538) im_F9 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_im_00.F9_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.F9_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.F9_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def im_F10 : TRec := ⟨WUD_P4wA_1247_im.F10, WUD_P4wA_1247_im.VF10, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-102333707) (102503654) (-128000000) (-128000000), WUD_P4wA_1247_im.T5_0, 0, 5, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-102333707) (102503654) (-128000000) (-128000000), WUD_P4wA_1247_im.T6_0, 0, 6, 0⟩]⟩

theorem im_F10_ok : chkRecN (445281771958) (449379210538) im_F10 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_im_00.F10_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.F10_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.F10_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def im_F11 : TRec := ⟨WUD_P4wA_1247_im.F11, WUD_P4wA_1247_im.VF11, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-127896417) (128161959) (-160000000) (-160000000), WUD_P4wA_1247_im.T6_0, 0, 6, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-127896417) (128161959) (-160000000) (-160000000), WUD_P4wA_1247_im.T7_0, 0, 7, 0⟩]⟩

theorem im_F11_ok : chkRecN (445281771958) (449379210538) im_F11 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_im_00.F11_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.F11_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.F11_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def im_F12 : TRec := ⟨WUD_P4wA_1247_im.F12, WUD_P4wA_1247_im.VF12, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-159838152) (160253060) (-200000000) (-200000000), WUD_P4wA_1247_im.T7_0, 0, 7, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-159838152) (160253060) (-200000000) (-200000000), WUD_P4wA_1247_im.T8_0, 0, 8, 0⟩]⟩

theorem im_F12_ok : chkRecN (445281771958) (449379210538) im_F12 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_im_00.F12_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.F12_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.F12_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def im_F13 : TRec := ⟨WUD_P4wA_1247_im.F13, WUD_P4wA_1247_im.VF13, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-199747113) (200395403) (-250000000) (-250000000), WUD_P4wA_1247_im.T8_0, 0, 8, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-199747113) (200395403) (-250000000) (-250000000), WUD_P4wA_1247_im.T9_0, 0, 9, 0⟩]⟩

theorem im_F13_ok : chkRecN (445281771958) (449379210538) im_F13 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_im_00.F13_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.F13_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.F13_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def im_F14 : TRec := ⟨WUD_P4wA_1247_im.F14, WUD_P4wA_1247_im.VF14, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-249604866) (250617810) (-312500000) (-312500000), WUD_P4wA_1247_im.T9_0, 0, 9, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-249604866) (250617810) (-312500000) (-312500000), WUD_P4wA_1247_im.T10_0, 0, 10, 0⟩]⟩

theorem im_F14_ok : chkRecN (445281771958) (449379210538) im_F14 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_im_00.F14_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.F14_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.F14_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def im_F15 : TRec := ⟨WUD_P4wA_1247_im.F15, WUD_P4wA_1247_im.VF15, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-311882610) (313465312) (-390625000) (-390625000), WUD_P4wA_1247_im.T10_0, 0, 10, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-311882610) (313465312) (-390625000) (-390625000), WUD_P4wA_1247_im.T11_0, 0, 11, 0⟩]⟩

theorem im_F15_ok : chkRecN (445281771958) (449379210538) im_F15 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_im_00.F15_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.F15_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.F15_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def im_F16 : TRec := ⟨WUD_P4wA_1247_im.F16, WUD_P4wA_1247_im.VF16, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-389660344) (392133260) (-488281250) (-488281250), WUD_P4wA_1247_im.T11_0, 0, 11, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-389660344) (392133260) (-488281250) (-488281250), WUD_P4wA_1247_im.T12_0, 0, 12, 0⟩]⟩

theorem im_F16_ok : chkRecN (445281771958) (449379210538) im_F16 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_im_00.F16_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.F16_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.F16_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def im_F17 : TRec := ⟨WUD_P4wA_1247_im.F17, WUD_P4wA_1247_im.VF17, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-486774011) (490637808) (-610351562) (-610351562), WUD_P4wA_1247_im.T12_0, 0, 12, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-486774011) (490637808) (-610351562) (-610351562), WUD_P4wA_1247_im.T13_0, 0, 13, 0⟩]⟩

theorem im_F17_ok : chkRecN (445281771958) (449379210538) im_F17 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_im_00.F17_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.F17_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.F17_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def im_F18 : TRec := ⟨WUD_P4wA_1247_im.F18, WUD_P4wA_1247_im.VF18, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-607996598) (614033451) (-762939452) (-762939452), WUD_P4wA_1247_im.T13_0, 0, 13, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-607996598) (614033451) (-762939452) (-762939452), WUD_P4wA_1247_im.T14_0, 0, 14, 0⟩]⟩

theorem im_F18_ok : chkRecN (445281771958) (449379210538) im_F18 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_im_00.F18_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.F18_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.F18_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def im_F19 : TRec := ⟨WUD_P4wA_1247_im.F19, WUD_P4wA_1247_im.VF19, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-759260058) (768691835) (-953674315) (-953674315), WUD_P4wA_1247_im.T14_0, 0, 14, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-759260058) (768691835) (-953674315) (-953674315), WUD_P4wA_1247_im.T15_0, 0, 15, 0⟩]⟩

theorem im_F19_ok : chkRecN (445281771958) (449379210538) im_F19 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_im_00.F19_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.F19_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.F19_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def im_F20 : TRec := ⟨WUD_P4wA_1247_im.F20, WUD_P4wA_1247_im.VF20, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-947925829) (962661016) (-1192092893) (-1192092893), WUD_P4wA_1247_im.T15_0, 0, 15, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-947925829) (962661016) (-1192092893) (-1192092893), WUD_P4wA_1247_im.T16_0, 0, 16, 0⟩]⟩

theorem im_F20_ok : chkRecN (445281771958) (449379210538) im_F20 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_im_00.F20_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.F20_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.F20_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def im_F21 : TRec := ⟨WUD_P4wA_1247_im.F21, WUD_P4wA_1247_im.VF21, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1183112283) (1206131209) (-1490116116) (-1490116116), WUD_P4wA_1247_im.T16_0, 0, 16, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1183112283) (1206131209) (-1490116116) (-1490116116), WUD_P4wA_1247_im.T17_0, 0, 17, 0⟩]⟩

theorem im_F21_ok : chkRecN (445281771958) (449379210538) im_F21 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_im_00.F21_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.F21_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.F21_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def im_F22 : TRec := ⟨WUD_P4wA_1247_im.F22, WUD_P4wA_1247_im.VF22, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1476087323) (1512042659) (-1862645145) (-1862645145), WUD_P4wA_1247_im.T17_0, 0, 17, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1476087323) (1512042659) (-1862645145) (-1862645145), WUD_P4wA_1247_im.T18_0, 0, 18, 0⟩]⟩

theorem im_F22_ok : chkRecN (445281771958) (449379210538) im_F22 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_im_00.F22_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.F22_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.F22_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def im_F23 : TRec := ⟨WUD_P4wA_1247_im.F23, WUD_P4wA_1247_im.VF23, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1840733487) (1896885003) (-2328306431) (-2328306431), WUD_P4wA_1247_im.T18_0, 0, 18, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1840733487) (1896885003) (-2328306431) (-2328306431), WUD_P4wA_1247_im.T19_0, 0, 19, 0⟩]⟩

theorem im_F23_ok : chkRecN (445281771958) (449379210538) im_F23 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_im_00.F23_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.F23_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.F23_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def im_F24 : TRec := ⟨WUD_P4wA_1247_im.F24, WUD_P4wA_1247_im.VF24, [⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1401777976) (1538584822) (-2910383038) (-2910383038), WUD_P4wA_1247_im.T19_0, 0, 19, 0⟩,
    ⟨3, CBall.mk (123413200896) (123480309760) (0) (0), CBall.mk (-1401777976) (1538584822) (-2910383038) (-2910383038), WUD_P4wA_1247_im.T20_0, 0, 20, 0⟩]⟩

theorem im_F24_ok : chkRecN (445281771958) (449379210538) im_F24 = true :=
  chkRecN_mk (andL (andL (WUC_P4wA_1247_im_00.F24_all)))
    (List.forall_mem_cons.2 ⟨andR (andL (WUC_P4wA_1247_im_00.F24_all)), List.forall_mem_cons.2 ⟨andR (WUC_P4wA_1247_im_00.F24_all), fun _ h => absurd h (by simp)⟩⟩)

noncomputable def im_rows : List (List TRec) := [im_row0, im_row1, im_row2, im_row3, im_row4, im_row5, im_row6, im_row7, im_row8, im_row9, im_row10, im_row11, im_row12, im_row13, im_row14, im_row15, im_row16, im_row17, im_row18, im_row19, im_row20, im_row21, im_row22]

theorem im_rows_ok : ∀ row ∈ im_rows, ∀ r ∈ row, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨im_row0_ok, List.forall_mem_cons.2 ⟨im_row1_ok, List.forall_mem_cons.2 ⟨im_row2_ok, List.forall_mem_cons.2 ⟨im_row3_ok, List.forall_mem_cons.2 ⟨im_row4_ok, List.forall_mem_cons.2 ⟨im_row5_ok, List.forall_mem_cons.2 ⟨im_row6_ok, List.forall_mem_cons.2 ⟨im_row7_ok, List.forall_mem_cons.2 ⟨im_row8_ok, List.forall_mem_cons.2 ⟨im_row9_ok, List.forall_mem_cons.2 ⟨im_row10_ok, List.forall_mem_cons.2 ⟨im_row11_ok, List.forall_mem_cons.2 ⟨im_row12_ok, List.forall_mem_cons.2 ⟨im_row13_ok, List.forall_mem_cons.2 ⟨im_row14_ok, List.forall_mem_cons.2 ⟨im_row15_ok, List.forall_mem_cons.2 ⟨im_row16_ok, List.forall_mem_cons.2 ⟨im_row17_ok, List.forall_mem_cons.2 ⟨im_row18_ok, List.forall_mem_cons.2 ⟨im_row19_ok, List.forall_mem_cons.2 ⟨im_row20_ok, List.forall_mem_cons.2 ⟨im_row21_ok, List.forall_mem_cons.2 ⟨im_row22_ok, forall_nil'⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

noncomputable def im_faces : List TRec := [im_F0, im_F1, im_F2, im_F3, im_F4, im_F5, im_F6, im_F7, im_F8, im_F9, im_F10, im_F11, im_F12, im_F13, im_F14, im_F15, im_F16, im_F17, im_F18, im_F19, im_F20, im_F21, im_F22, im_F23, im_F24]

theorem im_faces_ok : ∀ f ∈ im_faces, chkRecN (445281771958) (449379210538) f = true :=
  List.forall_mem_cons.2 ⟨im_F0_ok, List.forall_mem_cons.2 ⟨im_F1_ok, List.forall_mem_cons.2 ⟨im_F2_ok, List.forall_mem_cons.2 ⟨im_F3_ok, List.forall_mem_cons.2 ⟨im_F4_ok, List.forall_mem_cons.2 ⟨im_F5_ok, List.forall_mem_cons.2 ⟨im_F6_ok, List.forall_mem_cons.2 ⟨im_F7_ok, List.forall_mem_cons.2 ⟨im_F8_ok, List.forall_mem_cons.2 ⟨im_F9_ok, List.forall_mem_cons.2 ⟨im_F10_ok, List.forall_mem_cons.2 ⟨im_F11_ok, List.forall_mem_cons.2 ⟨im_F12_ok, List.forall_mem_cons.2 ⟨im_F13_ok, List.forall_mem_cons.2 ⟨im_F14_ok, List.forall_mem_cons.2 ⟨im_F15_ok, List.forall_mem_cons.2 ⟨im_F16_ok, List.forall_mem_cons.2 ⟨im_F17_ok, List.forall_mem_cons.2 ⟨im_F18_ok, List.forall_mem_cons.2 ⟨im_F19_ok, List.forall_mem_cons.2 ⟨im_F20_ok, List.forall_mem_cons.2 ⟨im_F21_ok, List.forall_mem_cons.2 ⟨im_F22_ok, List.forall_mem_cons.2 ⟨im_F23_ok, List.forall_mem_cons.2 ⟨im_F24_ok, forall_nil'⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

noncomputable def arm_im : ArmRec := ⟨3, im_rows, im_faces⟩

theorem chk_rp : chkArm arm_rp (123413200896) (123480309760) (33554432) = true := by decide +kernel

theorem chk_rm : chkArm arm_rm (123413200896) (123480309760) (33554432) = true := by decide +kernel

theorem chk_ip : chkArm arm_ip (123413200896) (123480309760) (33554432) = true := by decide +kernel

theorem chk_im : chkArm arm_im (123413200896) (123480309760) (33554432) = true := by decide +kernel

noncomputable def arms : List ArmRec := [arm_rp, arm_rm, arm_ip, arm_im]

theorem hchk : ∀ A ∈ arms, chkArm A (123413200896) (123480309760) (33554432) = true :=
  List.forall_mem_cons.2 ⟨chk_rp, List.forall_mem_cons.2 ⟨chk_rm, List.forall_mem_cons.2 ⟨chk_ip, List.forall_mem_cons.2 ⟨chk_im, forall_nil'⟩⟩⟩⟩

theorem hrows : ∀ A ∈ arms, ∀ row ∈ A.rows, ∀ r ∈ row, chkRecN (445281771958) (449379210538) r = true :=
  List.forall_mem_cons.2 ⟨rp_rows_ok, List.forall_mem_cons.2 ⟨rm_rows_ok, List.forall_mem_cons.2 ⟨ip_rows_ok, List.forall_mem_cons.2 ⟨im_rows_ok, forall_nil'⟩⟩⟩⟩

theorem hfaces : ∀ A ∈ arms, ∀ f ∈ A.faces, chkRecN (445281771958) (449379210538) f = true :=
  List.forall_mem_cons.2 ⟨rp_faces_ok, List.forall_mem_cons.2 ⟨rm_faces_ok, List.forall_mem_cons.2 ⟨ip_faces_ok, List.forall_mem_cons.2 ⟨im_faces_ok, forall_nil'⟩⟩⟩⟩

/-- **the column facts** (N) of e1c0_P4_wallA row 1247 (x2 in [123413200896, 123480309760], x3 D_near [445281771958, 449379210538], HMIN 33554432; scale 2^36) -/

theorem colFacts : ColFactsN arms (445281771958) (449379210538) (123413200896) (123480309760) :=
  colFactsN_of arms (123413200896) (123480309760) (33554432) (445281771958) (449379210538) (by decide) hchk (fun A hA => hrec_of_rows (hrows A hA)) hfaces

end WNP_P4wA_1247

#print axioms WNP_P4wA_1247.colFacts

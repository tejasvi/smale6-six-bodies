import WDL1.RootDV2
import WDL1.WinDV2
import WDL1.Leaf3DV3
import WDL1.PC.ChI.mix1_face_M0_k3_S_conj
import WDL1.F.CB.c325
import WDL1.F.RS.c325_k1_12_8cb3ecd1
import WDL1.F.LK.c325_k1_12_11033ed8
import WDL1.F.L.c325_k1_12_9e162548

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-! # WDL1.F.Rt.c325_k1_12_56f48afc (wcDiagL1 emit_D3_v1): root [325, 1, 12] over cell 325 (1 leaves, chart mix1_face_M0_k3_S_conj, instance chartPm, window WcDiagP ((12 : ℚ) : ℝ) ((60 : ℚ) : ℝ) ((12 : ℚ) : ℝ)). -/

namespace WDL1.F.Rt.c325_k1_12_56f48afc

open HA1.GK HA1.GK.TM2 L8B.F1.Iv RCLOC RCLOC.EdgeW C143L1 GBQ1E1C WCC1 WDL1

noncomputable def t : STree := (.cert 0)
noncomputable def cf : Nat → KDataT
  | 0 => DofP 3 6 (WDL1.F.LK.c325_k1_12_11033ed8.Ws.getD 0 0) WDL1.PC.Ch.mix1_face_M0_k3_S_conj.F (WDL1.F.LK.c325_k1_12_11033ed8.Ps.getD 0 0)
  | _ => DofP 3 6 0 WDL1.PC.Ch.mix1_face_M0_k3_S_conj.F 0
noncomputable def cb : Nat → LBoxK
  | 0 => ⟨WDL1.F.L.c325_k1_12_9e162548.loOf 0, WDL1.F.L.c325_k1_12_9e162548.hiOf 0⟩
  | _ => ⟨fun _ => 0, fun _ => 0⟩

theorem T : TreeOKD2 WDL1.PC.ChI.mix1_face_M0_k3_S_conj.chartPm WDL1.F.RS.c325_k1_12_8cb3ecd1.R cf cb (fun B => dropP (12 : ℚ) (60 : ℚ) (12 : ℚ) B = true) t WDL1.F.CB.c325.C :=
  ⟨leafOKD2_of_K3v4 WDL1.PC.ChI.mix1_face_M0_k3_S_conj.chartPm (cf 0) rfl rfl (fun _ => rfl) WDL1.F.LK.c325_k1_12_11033ed8.k0 (cb 0) WDL1.F.RS.c325_k1_12_8cb3ecd1.R (WDL1.F.L.c325_k1_12_9e162548.cAll 0 (by decide)), by decide +kernel⟩

theorem root : RootEx3W (WcDiagP ((12 : ℚ) : ℝ) ((60 : ℚ) : ℝ) ((12 : ℚ) : ℝ)) WDL1.PC.ChI.mix1_face_M0_k3_S_conj.chartPm.cls WDL1.PC.ChI.mix1_face_M0_k3_S_conj.chartPm.brb (cellD WDL1.F.CB.c325.C) (treeImgD2 WDL1.PC.ChI.mix1_face_M0_k3_S_conj.chartPm cf cb t WDL1.F.CB.c325.C)
    (RootSepD2 WDL1.PC.ChI.mix1_face_M0_k3_S_conj.chartPm.smask WDL1.F.RS.c325_k1_12_8cb3ecd1.R WDL1.PC.ChI.mix1_face_M0_k3_S_conj.chartPm.qs WDL1.PC.ChI.mix1_face_M0_k3_S_conj.chartPm.as) :=
  rootEx3W_of_treeD2 WDL1.PC.ChI.mix1_face_M0_k3_S_conj.chartPm WDL1.F.RS.c325_k1_12_8cb3ecd1.R cf cb (WcDiagP ((12 : ℚ) : ℝ) ((60 : ℚ) : ℝ) ((12 : ℚ) : ℝ)) (fun B => dropP (12 : ℚ) (60 : ℚ) (12 : ℚ) B = true)
    (hdropP (12 : ℚ) (60 : ℚ) (12 : ℚ) (by norm_num) (by norm_num) (by norm_num)) t WDL1.F.CB.c325.C T

end WDL1.F.Rt.c325_k1_12_56f48afc

#print axioms WDL1.F.Rt.c325_k1_12_56f48afc.root

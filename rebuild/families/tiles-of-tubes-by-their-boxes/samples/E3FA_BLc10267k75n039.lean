import E3FAP0_BLc10267k75n039
import E3FAP1_BLc10267k75n039
import E3FAP2_BLc10267k75n039
import E3FAP3_BLc10267k75n039
import E3FAP4_BLc10267k75n039
import E3FAP5_BLc10267k75n039
import E3FAP6_BLc10267k75n039
import E3FAP7_BLc10267k75n039

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 200000
set_option Elab.async false

/-! E3FA_BLc10267k75n039 (c25kp, e3fa_emit_v1.py): the Ku-side face check `chkKFacesU TE3 S FU = true` of `WE3PBLc10267k75n039.P0.S` (`hFU`), from the part decides.
Feeds WallE3UnionA.fa. -/

namespace E3FA_BLc10267k75n039
open HpureE3Zone2 Complex WallCE WallE1 WallGen WallGenP WallGenPInt WallGenPIntK WallTube WallTube2 WallTube1D WallTubeLoc WallTubeE3AL2 WallE3UnionA

theorem ux_0 : chkX2U TE3 WE3PBLc10267k75n039.P0.S E3FAD_BLc10267k75n039.FU 0 = true := by
  unfold chkX2U
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · have e1 : nOf (toKF E3FAD_BLc10267k75n039.FU).uim = 1 := rfl
    have hc2 : c < 1 := e1 ▸ List.mem_range.1 hc
    rw [List.all_eq_true]; intro a ha
    have e2 : nOf (toKF E3FAD_BLc10267k75n039.FU).hre = 4 := rfl
    have ha2 : a < 4 := e2 ▸ List.mem_range.1 ha
    rw [List.all_eq_true]; intro b hb
    have e3 : nOf (toKF E3FAD_BLc10267k75n039.FU).him = 4 := rfl
    have hb2 : b < 4 := e3 ▸ List.mem_range.1 hb
    match c, hc2 with
    | 0, _ =>
      match a, ha2 with
      | 0, _ =>
        match b, hb2 with
        | 0, _ => exact E3FAP0_BLc10267k75n039.pur_0_0_0_0
        | 1, _ => exact E3FAP0_BLc10267k75n039.pur_0_0_0_1
        | 2, _ => exact E3FAP0_BLc10267k75n039.pur_0_0_0_2
        | 3, _ => exact E3FAP0_BLc10267k75n039.pur_0_0_0_3
        | n + 4, h => exact absurd h (by omega)
      | 1, _ =>
        match b, hb2 with
        | 0, _ => exact E3FAP1_BLc10267k75n039.pur_0_0_1_0
        | 1, _ => exact E3FAP1_BLc10267k75n039.pur_0_0_1_1
        | 2, _ => exact E3FAP1_BLc10267k75n039.pur_0_0_1_2
        | 3, _ => exact E3FAP1_BLc10267k75n039.pur_0_0_1_3
        | n + 4, h => exact absurd h (by omega)
      | 2, _ =>
        match b, hb2 with
        | 0, _ => exact E3FAP2_BLc10267k75n039.pur_0_0_2_0
        | 1, _ => exact E3FAP2_BLc10267k75n039.pur_0_0_2_1
        | 2, _ => exact E3FAP2_BLc10267k75n039.pur_0_0_2_2
        | 3, _ => exact E3FAP2_BLc10267k75n039.pur_0_0_2_3
        | n + 4, h => exact absurd h (by omega)
      | 3, _ =>
        match b, hb2 with
        | 0, _ => exact E3FAP3_BLc10267k75n039.pur_0_0_3_0
        | 1, _ => exact E3FAP3_BLc10267k75n039.pur_0_0_3_1
        | 2, _ => exact E3FAP3_BLc10267k75n039.pur_0_0_3_2
        | 3, _ => exact E3FAP3_BLc10267k75n039.pur_0_0_3_3
        | n + 4, h => exact absurd h (by omega)
      | n + 4, h => exact absurd h (by omega)
    | n + 1, h => exact absurd h (by omega)
  · have e1 : nOf (toKF E3FAD_BLc10267k75n039.FU).ure = 1 := rfl
    have hc2 : c < 1 := e1 ▸ List.mem_range.1 hc
    rw [List.all_eq_true]; intro a ha
    have e2 : nOf (toKF E3FAD_BLc10267k75n039.FU).hre = 4 := rfl
    have ha2 : a < 4 := e2 ▸ List.mem_range.1 ha
    rw [List.all_eq_true]; intro b hb
    have e3 : nOf (toKF E3FAD_BLc10267k75n039.FU).him = 4 := rfl
    have hb2 : b < 4 := e3 ▸ List.mem_range.1 hb
    match c, hc2 with
    | 0, _ =>
      match a, ha2 with
      | 0, _ =>
        match b, hb2 with
        | 0, _ => exact E3FAP4_BLc10267k75n039.pui_0_0_0_0
        | 1, _ => exact E3FAP4_BLc10267k75n039.pui_0_0_0_1
        | 2, _ => exact E3FAP4_BLc10267k75n039.pui_0_0_0_2
        | 3, _ => exact E3FAP4_BLc10267k75n039.pui_0_0_0_3
        | n + 4, h => exact absurd h (by omega)
      | 1, _ =>
        match b, hb2 with
        | 0, _ => exact E3FAP5_BLc10267k75n039.pui_0_0_1_0
        | 1, _ => exact E3FAP5_BLc10267k75n039.pui_0_0_1_1
        | 2, _ => exact E3FAP5_BLc10267k75n039.pui_0_0_1_2
        | 3, _ => exact E3FAP5_BLc10267k75n039.pui_0_0_1_3
        | n + 4, h => exact absurd h (by omega)
      | 2, _ =>
        match b, hb2 with
        | 0, _ => exact E3FAP6_BLc10267k75n039.pui_0_0_2_0
        | 1, _ => exact E3FAP6_BLc10267k75n039.pui_0_0_2_1
        | 2, _ => exact E3FAP6_BLc10267k75n039.pui_0_0_2_2
        | 3, _ => exact E3FAP6_BLc10267k75n039.pui_0_0_2_3
        | n + 4, h => exact absurd h (by omega)
      | 3, _ =>
        match b, hb2 with
        | 0, _ => exact E3FAP7_BLc10267k75n039.pui_0_0_3_0
        | 1, _ => exact E3FAP7_BLc10267k75n039.pui_0_0_3_1
        | 2, _ => exact E3FAP7_BLc10267k75n039.pui_0_0_3_2
        | 3, _ => exact E3FAP7_BLc10267k75n039.pui_0_0_3_3
        | n + 4, h => exact absurd h (by omega)
      | n + 4, h => exact absurd h (by omega)
    | n + 1, h => exact absurd h (by omega)
theorem hFU : chkKFacesU TE3 WE3PBLc10267k75n039.P0.S E3FAD_BLc10267k75n039.FU = true :=
  chkKFacesU_of_parts TE3 WE3PBLc10267k75n039.P0.S E3FAD_BLc10267k75n039.FU 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun a2 ha2 => match a2, ha2 with
      | 0, _ => ux_0
      | n + 1, h => absurd h (by omega))

end E3FA_BLc10267k75n039

#print axioms E3FA_BLc10267k75n039.hFU


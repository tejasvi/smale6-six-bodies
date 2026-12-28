import E3F1P0_BLc10267k75n039
import E3F1P1_BLc10267k75n039
import E3F1P2_BLc10267k75n039
import E3F1P3_BLc10267k75n039
import E3F1P4_BLc10267k75n039
import E3F1P5_BLc10267k75n039

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 200000
set_option Elab.async false

/-! E3F1_BLc10267k75n039 (c25kp, e3f1_emit_v1.py): the (F1) face check `chkFFaces Ts S FF = true` of the E3 union `WE3PBLc10267k75n039.P0.S` + tube tiles (`hF`), from
the part decides (one per x2 cell and face pair). Feeds WallE3UnionF.f1. -/

namespace E3F1_BLc10267k75n039
open HpureE3Zone2 Complex WallCE WallE1 WallGen WallGenP WallGenPInt WallGenPIntK WallTube WallTube2 WallTube3 WallTube1D WallTubeLoc WallTubeE3AL2 WallE3UnionF

theorem fx_0 : chkFX E3F1D_BLc10267k75n039.Ts WE3PBLc10267k75n039.P0.S E3F1D_BLc10267k75n039.FF 0 = true := by
  unfold chkFX
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  refine ⟨fun b hb => ?_, fun a ha => ?_⟩
  · have e : nOf E3F1D_BLc10267k75n039.FF.him = 10 := rfl
    have hb2 : b < 10 := e ▸ List.mem_range.1 hb
    match b, hb2 with
    | 0, _ => exact E3F1P0_BLc10267k75n039.pre_0_0
    | 1, _ => exact E3F1P0_BLc10267k75n039.pre_0_1
    | 2, _ => exact E3F1P0_BLc10267k75n039.pre_0_2
    | 3, _ => exact E3F1P0_BLc10267k75n039.pre_0_3
    | 4, _ => exact E3F1P1_BLc10267k75n039.pre_0_4
    | 5, _ => exact E3F1P1_BLc10267k75n039.pre_0_5
    | 6, _ => exact E3F1P1_BLc10267k75n039.pre_0_6
    | 7, _ => exact E3F1P1_BLc10267k75n039.pre_0_7
    | 8, _ => exact E3F1P2_BLc10267k75n039.pre_0_8
    | 9, _ => exact E3F1P2_BLc10267k75n039.pre_0_9
    | n + 10, h => exact absurd h (by omega)
  · have e : nOf E3F1D_BLc10267k75n039.FF.hre = 12 := rfl
    have ha2 : a < 12 := e ▸ List.mem_range.1 ha
    match a, ha2 with
    | 0, _ => exact E3F1P2_BLc10267k75n039.pim_0_0
    | 1, _ => exact E3F1P2_BLc10267k75n039.pim_0_1
    | 2, _ => exact E3F1P3_BLc10267k75n039.pim_0_2
    | 3, _ => exact E3F1P3_BLc10267k75n039.pim_0_3
    | 4, _ => exact E3F1P3_BLc10267k75n039.pim_0_4
    | 5, _ => exact E3F1P3_BLc10267k75n039.pim_0_5
    | 6, _ => exact E3F1P4_BLc10267k75n039.pim_0_6
    | 7, _ => exact E3F1P4_BLc10267k75n039.pim_0_7
    | 8, _ => exact E3F1P4_BLc10267k75n039.pim_0_8
    | 9, _ => exact E3F1P4_BLc10267k75n039.pim_0_9
    | 10, _ => exact E3F1P5_BLc10267k75n039.pim_0_10
    | 11, _ => exact E3F1P5_BLc10267k75n039.pim_0_11
    | n + 12, h => exact absurd h (by omega)
theorem hF : chkFFaces E3F1D_BLc10267k75n039.Ts WE3PBLc10267k75n039.P0.S E3F1D_BLc10267k75n039.FF = true :=
  chkFFaces_of_parts E3F1D_BLc10267k75n039.Ts WE3PBLc10267k75n039.P0.S E3F1D_BLc10267k75n039.FF 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun a2 ha2 => match a2, ha2 with
      | 0, _ => fx_0
      | n + 1, h => absurd h (by omega))

end E3F1_BLc10267k75n039

#print axioms E3F1_BLc10267k75n039.hF


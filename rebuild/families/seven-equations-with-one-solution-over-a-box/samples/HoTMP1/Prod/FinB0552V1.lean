import HoTMP1.Prod.SlotB0552V1
import HoTMP1.FinSupV1
import HoTMP1.FinBoxV1
import ISO23B.HoBrCV3
import ISO23B.HoBrFamV3

set_option autoImplicit false
set_option maxRecDepth 100000

/-! # HoTMP1.Prod.FinB0552V1 (hoTMpilot1, py/prod_emit_v2.py): FINAL SingleCerts of HoTMP1.Prod.SlotB0552V1 + the M1LA.singleReal facts -/

namespace HoTMP1.Prod.FinB0552V1

open MixTM5 MixTMC6 MixTMS MixTMKits5 MixHoTM.V0 MixHoTM.Sem MixHoTM.Chk MixHoTM.KEval HoTMP1.F2RSingleV1 HoTMP1.F2RSingleV2 HoTMP1.FinSupV1

noncomputable def c0_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c0_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c0_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c0_hs K5.S)
noncomputable def c0_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c0_pc
noncomputable def c0_h : List ℤ := HoTMP1.Prod.CertB0552V1.c0_h
noncomputable def c0_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c0_hs
noncomputable def c0_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c0_hs
theorem c0_box : c0_final.box = boxc 64 c0_pc c0_h := rfl
theorem c0_boxOK : M1LA.boxOK c0_pc c0_h = true := by decide +kernel
theorem c0_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c0_pc c0_h).mem ρ2 ρ3 s → c0_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c0_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c0_pc c0_h c0_boxOK
theorem c0_hH : ∀ c, 1 ≤ c → c ≤ 5 → c0_final.H c = some (rectD 64 (c0_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c0_hA2 : c0_final.A2 = rectOf 64 c0_A2D.1 c0_A2D.2.1 c0_A2D.2.2.1 c0_A2D.2.2.2.1 c0_A2D.2.2.2.2 := rfl
theorem c0_htyp : c0_final.typ = .none := rfl
theorem c0_hok : M1LA.factRecOK c0_pc c0_h c0_HD c0_A2D = true := by decide +kernel

noncomputable def c1_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c1_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c1_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c1_hs K5.S)
noncomputable def c1_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c1_pc
noncomputable def c1_h : List ℤ := HoTMP1.Prod.CertB0552V1.c1_h
noncomputable def c1_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c1_hs
noncomputable def c1_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c1_hs
theorem c1_box : c1_final.box = boxc 64 c1_pc c1_h := rfl
theorem c1_boxOK : M1LA.boxOK c1_pc c1_h = true := by decide +kernel
theorem c1_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c1_pc c1_h).mem ρ2 ρ3 s → c1_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c1_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c1_pc c1_h c1_boxOK
theorem c1_hH : ∀ c, 1 ≤ c → c ≤ 5 → c1_final.H c = some (rectD 64 (c1_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c1_hA2 : c1_final.A2 = rectOf 64 c1_A2D.1 c1_A2D.2.1 c1_A2D.2.2.1 c1_A2D.2.2.2.1 c1_A2D.2.2.2.2 := rfl
theorem c1_htyp : c1_final.typ = .none := rfl
theorem c1_hok : M1LA.factRecOK c1_pc c1_h c1_HD c1_A2D = true := by decide +kernel

noncomputable def c2_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c2_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c2_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c2_hs K5.S)
noncomputable def c2_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c2_pc
noncomputable def c2_h : List ℤ := HoTMP1.Prod.CertB0552V1.c2_h
noncomputable def c2_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c2_hs
noncomputable def c2_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c2_hs
theorem c2_box : c2_final.box = boxc 64 c2_pc c2_h := rfl
theorem c2_boxOK : M1LA.boxOK c2_pc c2_h = true := by decide +kernel
theorem c2_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c2_pc c2_h).mem ρ2 ρ3 s → c2_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c2_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c2_pc c2_h c2_boxOK
theorem c2_hH : ∀ c, 1 ≤ c → c ≤ 5 → c2_final.H c = some (rectD 64 (c2_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c2_hA2 : c2_final.A2 = rectOf 64 c2_A2D.1 c2_A2D.2.1 c2_A2D.2.2.1 c2_A2D.2.2.2.1 c2_A2D.2.2.2.2 := rfl
theorem c2_htyp : c2_final.typ = .none := rfl
theorem c2_hok : M1LA.factRecOK c2_pc c2_h c2_HD c2_A2D = true := by decide +kernel

noncomputable def c3_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c3_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c3_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c3_hs K5.S)
noncomputable def c3_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c3_pc
noncomputable def c3_h : List ℤ := HoTMP1.Prod.CertB0552V1.c3_h
noncomputable def c3_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c3_hs
noncomputable def c3_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c3_hs
theorem c3_box : c3_final.box = boxc 64 c3_pc c3_h := rfl
theorem c3_boxOK : M1LA.boxOK c3_pc c3_h = true := by decide +kernel
theorem c3_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c3_pc c3_h).mem ρ2 ρ3 s → c3_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c3_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c3_pc c3_h c3_boxOK
theorem c3_hH : ∀ c, 1 ≤ c → c ≤ 5 → c3_final.H c = some (rectD 64 (c3_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c3_hA2 : c3_final.A2 = rectOf 64 c3_A2D.1 c3_A2D.2.1 c3_A2D.2.2.1 c3_A2D.2.2.2.1 c3_A2D.2.2.2.2 := rfl
theorem c3_htyp : c3_final.typ = .none := rfl
theorem c3_hok : M1LA.factRecOK c3_pc c3_h c3_HD c3_A2D = true := by decide +kernel

noncomputable def c4_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c4_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c4_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c4_hs K5.S)
noncomputable def c4_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c4_pc
noncomputable def c4_h : List ℤ := HoTMP1.Prod.CertB0552V1.c4_h
noncomputable def c4_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c4_hs
noncomputable def c4_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c4_hs
theorem c4_box : c4_final.box = boxc 64 c4_pc c4_h := rfl
theorem c4_boxOK : M1LA.boxOK c4_pc c4_h = true := by decide +kernel
theorem c4_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c4_pc c4_h).mem ρ2 ρ3 s → c4_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c4_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c4_pc c4_h c4_boxOK
theorem c4_hH : ∀ c, 1 ≤ c → c ≤ 5 → c4_final.H c = some (rectD 64 (c4_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c4_hA2 : c4_final.A2 = rectOf 64 c4_A2D.1 c4_A2D.2.1 c4_A2D.2.2.1 c4_A2D.2.2.2.1 c4_A2D.2.2.2.2 := rfl
theorem c4_htyp : c4_final.typ = .none := rfl
theorem c4_hok : M1LA.factRecOK c4_pc c4_h c4_HD c4_A2D = true := by decide +kernel

noncomputable def c5_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c5_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c5_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c5_hs K5.S)
noncomputable def c5_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c5_pc
noncomputable def c5_h : List ℤ := HoTMP1.Prod.CertB0552V1.c5_h
noncomputable def c5_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c5_hs
noncomputable def c5_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c5_hs
theorem c5_box : c5_final.box = boxc 64 c5_pc c5_h := rfl
theorem c5_boxOK : M1LA.boxOK c5_pc c5_h = true := by decide +kernel
theorem c5_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c5_pc c5_h).mem ρ2 ρ3 s → c5_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c5_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c5_pc c5_h c5_boxOK
theorem c5_hH : ∀ c, 1 ≤ c → c ≤ 5 → c5_final.H c = some (rectD 64 (c5_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c5_hA2 : c5_final.A2 = rectOf 64 c5_A2D.1 c5_A2D.2.1 c5_A2D.2.2.1 c5_A2D.2.2.2.1 c5_A2D.2.2.2.2 := rfl
theorem c5_htyp : c5_final.typ = .none := rfl
theorem c5_hok : M1LA.factRecOK c5_pc c5_h c5_HD c5_A2D = true := by decide +kernel

noncomputable def c6_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c6_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c6_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c6_hs K5.S)
noncomputable def c6_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c6_pc
noncomputable def c6_h : List ℤ := HoTMP1.Prod.CertB0552V1.c6_h
noncomputable def c6_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c6_hs
noncomputable def c6_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c6_hs
theorem c6_box : c6_final.box = boxc 64 c6_pc c6_h := rfl
theorem c6_boxOK : M1LA.boxOK c6_pc c6_h = true := by decide +kernel
theorem c6_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c6_pc c6_h).mem ρ2 ρ3 s → c6_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c6_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c6_pc c6_h c6_boxOK
theorem c6_hH : ∀ c, 1 ≤ c → c ≤ 5 → c6_final.H c = some (rectD 64 (c6_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c6_hA2 : c6_final.A2 = rectOf 64 c6_A2D.1 c6_A2D.2.1 c6_A2D.2.2.1 c6_A2D.2.2.2.1 c6_A2D.2.2.2.2 := rfl
theorem c6_htyp : c6_final.typ = .none := rfl
theorem c6_hok : M1LA.factRecOK c6_pc c6_h c6_HD c6_A2D = true := by decide +kernel

noncomputable def c7_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c7_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c7_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c7_hs K5.S)
noncomputable def c7_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c7_pc
noncomputable def c7_h : List ℤ := HoTMP1.Prod.CertB0552V1.c7_h
noncomputable def c7_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c7_hs
noncomputable def c7_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c7_hs
theorem c7_box : c7_final.box = boxc 64 c7_pc c7_h := rfl
theorem c7_boxOK : M1LA.boxOK c7_pc c7_h = true := by decide +kernel
theorem c7_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c7_pc c7_h).mem ρ2 ρ3 s → c7_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c7_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c7_pc c7_h c7_boxOK
theorem c7_hH : ∀ c, 1 ≤ c → c ≤ 5 → c7_final.H c = some (rectD 64 (c7_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c7_hA2 : c7_final.A2 = rectOf 64 c7_A2D.1 c7_A2D.2.1 c7_A2D.2.2.1 c7_A2D.2.2.2.1 c7_A2D.2.2.2.2 := rfl
theorem c7_htyp : c7_final.typ = .none := rfl
theorem c7_hok : M1LA.factRecOK c7_pc c7_h c7_HD c7_A2D = true := by decide +kernel

noncomputable def c8_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c8_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c8_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c8_hs K5.S)
noncomputable def c8_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c8_pc
noncomputable def c8_h : List ℤ := HoTMP1.Prod.CertB0552V1.c8_h
noncomputable def c8_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c8_hs
noncomputable def c8_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c8_hs
theorem c8_box : c8_final.box = boxc 64 c8_pc c8_h := rfl
theorem c8_boxOK : M1LA.boxOK c8_pc c8_h = true := by decide +kernel
theorem c8_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c8_pc c8_h).mem ρ2 ρ3 s → c8_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c8_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c8_pc c8_h c8_boxOK
theorem c8_hH : ∀ c, 1 ≤ c → c ≤ 5 → c8_final.H c = some (rectD 64 (c8_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c8_hA2 : c8_final.A2 = rectOf 64 c8_A2D.1 c8_A2D.2.1 c8_A2D.2.2.1 c8_A2D.2.2.2.1 c8_A2D.2.2.2.2 := rfl
theorem c8_htyp : c8_final.typ = .none := rfl
theorem c8_hok : M1LA.factRecOK c8_pc c8_h c8_HD c8_A2D = true := by decide +kernel

noncomputable def c9_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c9_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c9_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c9_hs K5.S)
noncomputable def c9_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c9_pc
noncomputable def c9_h : List ℤ := HoTMP1.Prod.CertB0552V1.c9_h
noncomputable def c9_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c9_hs
noncomputable def c9_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c9_hs
theorem c9_box : c9_final.box = boxc 64 c9_pc c9_h := rfl
theorem c9_boxOK : M1LA.boxOK c9_pc c9_h = true := by decide +kernel
theorem c9_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c9_pc c9_h).mem ρ2 ρ3 s → c9_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c9_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c9_pc c9_h c9_boxOK
theorem c9_hH : ∀ c, 1 ≤ c → c ≤ 5 → c9_final.H c = some (rectD 64 (c9_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c9_hA2 : c9_final.A2 = rectOf 64 c9_A2D.1 c9_A2D.2.1 c9_A2D.2.2.1 c9_A2D.2.2.2.1 c9_A2D.2.2.2.2 := rfl
theorem c9_htyp : c9_final.typ = .none := rfl
theorem c9_hok : M1LA.factRecOK c9_pc c9_h c9_HD c9_A2D = true := by decide +kernel

noncomputable def c10_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c10_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c10_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c10_hs K5.S)
noncomputable def c10_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c10_pc
noncomputable def c10_h : List ℤ := HoTMP1.Prod.CertB0552V1.c10_h
noncomputable def c10_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c10_hs
noncomputable def c10_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c10_hs
theorem c10_box : c10_final.box = boxc 64 c10_pc c10_h := rfl
theorem c10_boxOK : M1LA.boxOK c10_pc c10_h = true := by decide +kernel
theorem c10_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c10_pc c10_h).mem ρ2 ρ3 s → c10_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c10_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c10_pc c10_h c10_boxOK
theorem c10_hH : ∀ c, 1 ≤ c → c ≤ 5 → c10_final.H c = some (rectD 64 (c10_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c10_hA2 : c10_final.A2 = rectOf 64 c10_A2D.1 c10_A2D.2.1 c10_A2D.2.2.1 c10_A2D.2.2.2.1 c10_A2D.2.2.2.2 := rfl
theorem c10_htyp : c10_final.typ = .none := rfl
theorem c10_hok : M1LA.factRecOK c10_pc c10_h c10_HD c10_A2D = true := by decide +kernel

noncomputable def c11_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c11_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c11_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c11_hs K5.S)
noncomputable def c11_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c11_pc
noncomputable def c11_h : List ℤ := HoTMP1.Prod.CertB0552V1.c11_h
noncomputable def c11_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c11_hs
noncomputable def c11_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c11_hs
theorem c11_box : c11_final.box = boxc 64 c11_pc c11_h := rfl
theorem c11_boxOK : M1LA.boxOK c11_pc c11_h = true := by decide +kernel
theorem c11_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c11_pc c11_h).mem ρ2 ρ3 s → c11_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c11_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c11_pc c11_h c11_boxOK
theorem c11_hH : ∀ c, 1 ≤ c → c ≤ 5 → c11_final.H c = some (rectD 64 (c11_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c11_hA2 : c11_final.A2 = rectOf 64 c11_A2D.1 c11_A2D.2.1 c11_A2D.2.2.1 c11_A2D.2.2.2.1 c11_A2D.2.2.2.2 := rfl
theorem c11_htyp : c11_final.typ = .none := rfl
theorem c11_hok : M1LA.factRecOK c11_pc c11_h c11_HD c11_A2D = true := by decide +kernel

noncomputable def c12_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c12_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c12_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c12_hs K5.S)
noncomputable def c12_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c12_pc
noncomputable def c12_h : List ℤ := HoTMP1.Prod.CertB0552V1.c12_h
noncomputable def c12_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c12_hs
noncomputable def c12_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c12_hs
theorem c12_box : c12_final.box = boxc 64 c12_pc c12_h := rfl
theorem c12_boxOK : M1LA.boxOK c12_pc c12_h = true := by decide +kernel
theorem c12_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c12_pc c12_h).mem ρ2 ρ3 s → c12_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c12_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c12_pc c12_h c12_boxOK
theorem c12_hH : ∀ c, 1 ≤ c → c ≤ 5 → c12_final.H c = some (rectD 64 (c12_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c12_hA2 : c12_final.A2 = rectOf 64 c12_A2D.1 c12_A2D.2.1 c12_A2D.2.2.1 c12_A2D.2.2.2.1 c12_A2D.2.2.2.2 := rfl
theorem c12_htyp : c12_final.typ = .none := rfl
theorem c12_hok : M1LA.factRecOK c12_pc c12_h c12_HD c12_A2D = true := by decide +kernel

noncomputable def c13_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c13_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c13_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c13_hs K5.S)
noncomputable def c13_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c13_pc
noncomputable def c13_h : List ℤ := HoTMP1.Prod.CertB0552V1.c13_h
noncomputable def c13_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c13_hs
noncomputable def c13_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c13_hs
theorem c13_box : c13_final.box = boxc 64 c13_pc c13_h := rfl
theorem c13_boxOK : M1LA.boxOK c13_pc c13_h = true := by decide +kernel
theorem c13_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c13_pc c13_h).mem ρ2 ρ3 s → c13_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c13_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c13_pc c13_h c13_boxOK
theorem c13_hH : ∀ c, 1 ≤ c → c ≤ 5 → c13_final.H c = some (rectD 64 (c13_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c13_hA2 : c13_final.A2 = rectOf 64 c13_A2D.1 c13_A2D.2.1 c13_A2D.2.2.1 c13_A2D.2.2.2.1 c13_A2D.2.2.2.2 := rfl
theorem c13_htyp : c13_final.typ = .none := rfl
theorem c13_hok : M1LA.factRecOK c13_pc c13_h c13_HD c13_A2D = true := by decide +kernel

noncomputable def c14_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c14_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c14_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c14_hs K5.S)
noncomputable def c14_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c14_pc
noncomputable def c14_h : List ℤ := HoTMP1.Prod.CertB0552V1.c14_h
noncomputable def c14_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c14_hs
noncomputable def c14_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c14_hs
theorem c14_box : c14_final.box = boxc 64 c14_pc c14_h := rfl
theorem c14_boxOK : M1LA.boxOK c14_pc c14_h = true := by decide +kernel
theorem c14_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c14_pc c14_h).mem ρ2 ρ3 s → c14_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c14_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c14_pc c14_h c14_boxOK
theorem c14_hH : ∀ c, 1 ≤ c → c ≤ 5 → c14_final.H c = some (rectD 64 (c14_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c14_hA2 : c14_final.A2 = rectOf 64 c14_A2D.1 c14_A2D.2.1 c14_A2D.2.2.1 c14_A2D.2.2.2.1 c14_A2D.2.2.2.2 := rfl
theorem c14_htyp : c14_final.typ = .none := rfl
theorem c14_hok : M1LA.factRecOK c14_pc c14_h c14_HD c14_A2D = true := by decide +kernel

noncomputable def c15_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c15_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c15_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c15_hs K5.S)
noncomputable def c15_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c15_pc
noncomputable def c15_h : List ℤ := HoTMP1.Prod.CertB0552V1.c15_h
noncomputable def c15_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c15_hs
noncomputable def c15_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c15_hs
theorem c15_box : c15_final.box = boxc 64 c15_pc c15_h := rfl
theorem c15_boxOK : M1LA.boxOK c15_pc c15_h = true := by decide +kernel
theorem c15_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c15_pc c15_h).mem ρ2 ρ3 s → c15_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c15_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c15_pc c15_h c15_boxOK
theorem c15_hH : ∀ c, 1 ≤ c → c ≤ 5 → c15_final.H c = some (rectD 64 (c15_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c15_hA2 : c15_final.A2 = rectOf 64 c15_A2D.1 c15_A2D.2.1 c15_A2D.2.2.1 c15_A2D.2.2.2.1 c15_A2D.2.2.2.2 := rfl
theorem c15_htyp : c15_final.typ = .none := rfl
theorem c15_hok : M1LA.factRecOK c15_pc c15_h c15_HD c15_A2D = true := by decide +kernel

noncomputable def c16_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c16_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c16_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c16_hs K5.S)
noncomputable def c16_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c16_pc
noncomputable def c16_h : List ℤ := HoTMP1.Prod.CertB0552V1.c16_h
noncomputable def c16_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c16_hs
noncomputable def c16_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c16_hs
theorem c16_box : c16_final.box = boxc 64 c16_pc c16_h := rfl
theorem c16_boxOK : M1LA.boxOK c16_pc c16_h = true := by decide +kernel
theorem c16_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c16_pc c16_h).mem ρ2 ρ3 s → c16_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c16_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c16_pc c16_h c16_boxOK
theorem c16_hH : ∀ c, 1 ≤ c → c ≤ 5 → c16_final.H c = some (rectD 64 (c16_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c16_hA2 : c16_final.A2 = rectOf 64 c16_A2D.1 c16_A2D.2.1 c16_A2D.2.2.1 c16_A2D.2.2.2.1 c16_A2D.2.2.2.2 := rfl
theorem c16_htyp : c16_final.typ = .none := rfl
theorem c16_hok : M1LA.factRecOK c16_pc c16_h c16_HD c16_A2D = true := by decide +kernel

noncomputable def c17_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c17_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c17_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c17_hs K5.S)
noncomputable def c17_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c17_pc
noncomputable def c17_h : List ℤ := HoTMP1.Prod.CertB0552V1.c17_h
noncomputable def c17_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c17_hs
noncomputable def c17_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c17_hs
theorem c17_box : c17_final.box = boxc 64 c17_pc c17_h := rfl
theorem c17_boxOK : M1LA.boxOK c17_pc c17_h = true := by decide +kernel
theorem c17_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c17_pc c17_h).mem ρ2 ρ3 s → c17_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c17_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c17_pc c17_h c17_boxOK
theorem c17_hH : ∀ c, 1 ≤ c → c ≤ 5 → c17_final.H c = some (rectD 64 (c17_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c17_hA2 : c17_final.A2 = rectOf 64 c17_A2D.1 c17_A2D.2.1 c17_A2D.2.2.1 c17_A2D.2.2.2.1 c17_A2D.2.2.2.2 := rfl
theorem c17_htyp : c17_final.typ = .none := rfl
theorem c17_hok : M1LA.factRecOK c17_pc c17_h c17_HD c17_A2D = true := by decide +kernel

noncomputable def c18_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c18_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c18_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c18_hs K5.S)
noncomputable def c18_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c18_pc
noncomputable def c18_h : List ℤ := HoTMP1.Prod.CertB0552V1.c18_h
noncomputable def c18_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c18_hs
noncomputable def c18_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c18_hs
theorem c18_box : c18_final.box = boxc 64 c18_pc c18_h := rfl
theorem c18_boxOK : M1LA.boxOK c18_pc c18_h = true := by decide +kernel
theorem c18_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c18_pc c18_h).mem ρ2 ρ3 s → c18_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c18_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c18_pc c18_h c18_boxOK
theorem c18_hH : ∀ c, 1 ≤ c → c ≤ 5 → c18_final.H c = some (rectD 64 (c18_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c18_hA2 : c18_final.A2 = rectOf 64 c18_A2D.1 c18_A2D.2.1 c18_A2D.2.2.1 c18_A2D.2.2.2.1 c18_A2D.2.2.2.2 := rfl
theorem c18_htyp : c18_final.typ = .none := rfl
theorem c18_hok : M1LA.factRecOK c18_pc c18_h c18_HD c18_A2D = true := by decide +kernel

noncomputable def c19_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c19_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c19_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c19_hs K5.S)
noncomputable def c19_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c19_pc
noncomputable def c19_h : List ℤ := HoTMP1.Prod.CertB0552V1.c19_h
noncomputable def c19_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c19_hs
noncomputable def c19_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c19_hs
theorem c19_box : c19_final.box = boxc 64 c19_pc c19_h := rfl
theorem c19_boxOK : M1LA.boxOK c19_pc c19_h = true := by decide +kernel
theorem c19_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c19_pc c19_h).mem ρ2 ρ3 s → c19_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c19_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c19_pc c19_h c19_boxOK
theorem c19_hH : ∀ c, 1 ≤ c → c ≤ 5 → c19_final.H c = some (rectD 64 (c19_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c19_hA2 : c19_final.A2 = rectOf 64 c19_A2D.1 c19_A2D.2.1 c19_A2D.2.2.1 c19_A2D.2.2.2.1 c19_A2D.2.2.2.2 := rfl
theorem c19_htyp : c19_final.typ = .none := rfl
theorem c19_hok : M1LA.factRecOK c19_pc c19_h c19_HD c19_A2D = true := by decide +kernel

noncomputable def c20_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c20_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c20_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c20_hs K5.S)
noncomputable def c20_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c20_pc
noncomputable def c20_h : List ℤ := HoTMP1.Prod.CertB0552V1.c20_h
noncomputable def c20_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c20_hs
noncomputable def c20_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c20_hs
theorem c20_box : c20_final.box = boxc 64 c20_pc c20_h := rfl
theorem c20_boxOK : M1LA.boxOK c20_pc c20_h = true := by decide +kernel
theorem c20_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c20_pc c20_h).mem ρ2 ρ3 s → c20_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c20_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c20_pc c20_h c20_boxOK
theorem c20_hH : ∀ c, 1 ≤ c → c ≤ 5 → c20_final.H c = some (rectD 64 (c20_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c20_hA2 : c20_final.A2 = rectOf 64 c20_A2D.1 c20_A2D.2.1 c20_A2D.2.2.1 c20_A2D.2.2.2.1 c20_A2D.2.2.2.2 := rfl
theorem c20_htyp : c20_final.typ = .none := rfl
theorem c20_hok : M1LA.factRecOK c20_pc c20_h c20_HD c20_A2D = true := by decide +kernel

noncomputable def c21_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c21_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c21_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c21_hs K5.S)
noncomputable def c21_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c21_pc
noncomputable def c21_h : List ℤ := HoTMP1.Prod.CertB0552V1.c21_h
noncomputable def c21_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c21_hs
noncomputable def c21_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c21_hs
theorem c21_box : c21_final.box = boxc 64 c21_pc c21_h := rfl
theorem c21_boxOK : M1LA.boxOK c21_pc c21_h = true := by decide +kernel
theorem c21_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c21_pc c21_h).mem ρ2 ρ3 s → c21_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c21_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c21_pc c21_h c21_boxOK
theorem c21_hH : ∀ c, 1 ≤ c → c ≤ 5 → c21_final.H c = some (rectD 64 (c21_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c21_hA2 : c21_final.A2 = rectOf 64 c21_A2D.1 c21_A2D.2.1 c21_A2D.2.2.1 c21_A2D.2.2.2.1 c21_A2D.2.2.2.2 := rfl
theorem c21_htyp : c21_final.typ = .none := rfl
theorem c21_hok : M1LA.factRecOK c21_pc c21_h c21_HD c21_A2D = true := by decide +kernel

noncomputable def c22_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c22_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c22_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c22_hs K5.S)
noncomputable def c22_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c22_pc
noncomputable def c22_h : List ℤ := HoTMP1.Prod.CertB0552V1.c22_h
noncomputable def c22_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c22_hs
noncomputable def c22_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c22_hs
theorem c22_box : c22_final.box = boxc 64 c22_pc c22_h := rfl
theorem c22_boxOK : M1LA.boxOK c22_pc c22_h = true := by decide +kernel
theorem c22_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c22_pc c22_h).mem ρ2 ρ3 s → c22_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c22_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c22_pc c22_h c22_boxOK
theorem c22_hH : ∀ c, 1 ≤ c → c ≤ 5 → c22_final.H c = some (rectD 64 (c22_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c22_hA2 : c22_final.A2 = rectOf 64 c22_A2D.1 c22_A2D.2.1 c22_A2D.2.2.1 c22_A2D.2.2.2.1 c22_A2D.2.2.2.2 := rfl
theorem c22_htyp : c22_final.typ = .none := rfl
theorem c22_hok : M1LA.factRecOK c22_pc c22_h c22_HD c22_A2D = true := by decide +kernel

noncomputable def c23_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c23_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c23_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c23_hs K5.S)
noncomputable def c23_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c23_pc
noncomputable def c23_h : List ℤ := HoTMP1.Prod.CertB0552V1.c23_h
noncomputable def c23_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c23_hs
noncomputable def c23_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c23_hs
theorem c23_box : c23_final.box = boxc 64 c23_pc c23_h := rfl
theorem c23_boxOK : M1LA.boxOK c23_pc c23_h = true := by decide +kernel
theorem c23_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c23_pc c23_h).mem ρ2 ρ3 s → c23_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c23_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c23_pc c23_h c23_boxOK
theorem c23_hH : ∀ c, 1 ≤ c → c ≤ 5 → c23_final.H c = some (rectD 64 (c23_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c23_hA2 : c23_final.A2 = rectOf 64 c23_A2D.1 c23_A2D.2.1 c23_A2D.2.2.1 c23_A2D.2.2.2.1 c23_A2D.2.2.2.2 := rfl
theorem c23_htyp : c23_final.typ = .none := rfl
theorem c23_hok : M1LA.factRecOK c23_pc c23_h c23_HD c23_A2D = true := by decide +kernel

noncomputable def c24_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c24_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c24_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c24_hs K5.S)
noncomputable def c24_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c24_pc
noncomputable def c24_h : List ℤ := HoTMP1.Prod.CertB0552V1.c24_h
noncomputable def c24_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c24_hs
noncomputable def c24_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c24_hs
theorem c24_box : c24_final.box = boxc 64 c24_pc c24_h := rfl
theorem c24_boxOK : M1LA.boxOK c24_pc c24_h = true := by decide +kernel
theorem c24_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c24_pc c24_h).mem ρ2 ρ3 s → c24_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c24_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c24_pc c24_h c24_boxOK
theorem c24_hH : ∀ c, 1 ≤ c → c ≤ 5 → c24_final.H c = some (rectD 64 (c24_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c24_hA2 : c24_final.A2 = rectOf 64 c24_A2D.1 c24_A2D.2.1 c24_A2D.2.2.1 c24_A2D.2.2.2.1 c24_A2D.2.2.2.2 := rfl
theorem c24_htyp : c24_final.typ = .none := rfl
theorem c24_hok : M1LA.factRecOK c24_pc c24_h c24_HD c24_A2D = true := by decide +kernel

noncomputable def c25_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c25_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c25_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c25_hs K5.S)
noncomputable def c25_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c25_pc
noncomputable def c25_h : List ℤ := HoTMP1.Prod.CertB0552V1.c25_h
noncomputable def c25_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c25_hs
noncomputable def c25_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c25_hs
theorem c25_box : c25_final.box = boxc 64 c25_pc c25_h := rfl
theorem c25_boxOK : M1LA.boxOK c25_pc c25_h = true := by decide +kernel
theorem c25_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c25_pc c25_h).mem ρ2 ρ3 s → c25_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c25_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c25_pc c25_h c25_boxOK
theorem c25_hH : ∀ c, 1 ≤ c → c ≤ 5 → c25_final.H c = some (rectD 64 (c25_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c25_hA2 : c25_final.A2 = rectOf 64 c25_A2D.1 c25_A2D.2.1 c25_A2D.2.2.1 c25_A2D.2.2.2.1 c25_A2D.2.2.2.2 := rfl
theorem c25_htyp : c25_final.typ = .none := rfl
theorem c25_hok : M1LA.factRecOK c25_pc c25_h c25_HD c25_A2D = true := by decide +kernel

noncomputable def c26_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c26_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c26_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c26_hs K5.S)
noncomputable def c26_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c26_pc
noncomputable def c26_h : List ℤ := HoTMP1.Prod.CertB0552V1.c26_h
noncomputable def c26_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c26_hs
noncomputable def c26_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c26_hs
theorem c26_box : c26_final.box = boxc 64 c26_pc c26_h := rfl
theorem c26_boxOK : M1LA.boxOK c26_pc c26_h = true := by decide +kernel
theorem c26_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c26_pc c26_h).mem ρ2 ρ3 s → c26_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c26_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c26_pc c26_h c26_boxOK
theorem c26_hH : ∀ c, 1 ≤ c → c ≤ 5 → c26_final.H c = some (rectD 64 (c26_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c26_hA2 : c26_final.A2 = rectOf 64 c26_A2D.1 c26_A2D.2.1 c26_A2D.2.2.1 c26_A2D.2.2.2.1 c26_A2D.2.2.2.2 := rfl
theorem c26_htyp : c26_final.typ = .none := rfl
theorem c26_hok : M1LA.factRecOK c26_pc c26_h c26_HD c26_A2D = true := by decide +kernel

noncomputable def c27_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c27_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c27_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c27_hs K5.S)
noncomputable def c27_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c27_pc
noncomputable def c27_h : List ℤ := HoTMP1.Prod.CertB0552V1.c27_h
noncomputable def c27_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c27_hs
noncomputable def c27_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c27_hs
theorem c27_box : c27_final.box = boxc 64 c27_pc c27_h := rfl
theorem c27_boxOK : M1LA.boxOK c27_pc c27_h = true := by decide +kernel
theorem c27_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c27_pc c27_h).mem ρ2 ρ3 s → c27_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c27_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c27_pc c27_h c27_boxOK
theorem c27_hH : ∀ c, 1 ≤ c → c ≤ 5 → c27_final.H c = some (rectD 64 (c27_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c27_hA2 : c27_final.A2 = rectOf 64 c27_A2D.1 c27_A2D.2.1 c27_A2D.2.2.1 c27_A2D.2.2.2.1 c27_A2D.2.2.2.2 := rfl
theorem c27_htyp : c27_final.typ = .none := rfl
theorem c27_hok : M1LA.factRecOK c27_pc c27_h c27_HD c27_A2D = true := by decide +kernel

noncomputable def c28_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c28_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c28_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c28_hs K5.S)
noncomputable def c28_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c28_pc
noncomputable def c28_h : List ℤ := HoTMP1.Prod.CertB0552V1.c28_h
noncomputable def c28_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c28_hs
noncomputable def c28_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c28_hs
theorem c28_box : c28_final.box = boxc 64 c28_pc c28_h := rfl
theorem c28_boxOK : M1LA.boxOK c28_pc c28_h = true := by decide +kernel
theorem c28_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c28_pc c28_h).mem ρ2 ρ3 s → c28_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c28_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c28_pc c28_h c28_boxOK
theorem c28_hH : ∀ c, 1 ≤ c → c ≤ 5 → c28_final.H c = some (rectD 64 (c28_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c28_hA2 : c28_final.A2 = rectOf 64 c28_A2D.1 c28_A2D.2.1 c28_A2D.2.2.1 c28_A2D.2.2.2.1 c28_A2D.2.2.2.2 := rfl
theorem c28_htyp : c28_final.typ = .none := rfl
theorem c28_hok : M1LA.factRecOK c28_pc c28_h c28_HD c28_A2D = true := by decide +kernel

noncomputable def c29_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c29_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c29_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c29_hs K5.S)
noncomputable def c29_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c29_pc
noncomputable def c29_h : List ℤ := HoTMP1.Prod.CertB0552V1.c29_h
noncomputable def c29_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c29_hs
noncomputable def c29_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c29_hs
theorem c29_box : c29_final.box = boxc 64 c29_pc c29_h := rfl
theorem c29_boxOK : M1LA.boxOK c29_pc c29_h = true := by decide +kernel
theorem c29_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c29_pc c29_h).mem ρ2 ρ3 s → c29_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c29_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c29_pc c29_h c29_boxOK
theorem c29_hH : ∀ c, 1 ≤ c → c ≤ 5 → c29_final.H c = some (rectD 64 (c29_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c29_hA2 : c29_final.A2 = rectOf 64 c29_A2D.1 c29_A2D.2.1 c29_A2D.2.2.1 c29_A2D.2.2.2.1 c29_A2D.2.2.2.2 := rfl
theorem c29_htyp : c29_final.typ = .none := rfl
theorem c29_hok : M1LA.factRecOK c29_pc c29_h c29_HD c29_A2D = true := by decide +kernel

noncomputable def c30_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c30_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c30_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c30_hs K5.S)
noncomputable def c30_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c30_pc
noncomputable def c30_h : List ℤ := HoTMP1.Prod.CertB0552V1.c30_h
noncomputable def c30_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c30_hs
noncomputable def c30_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c30_hs
theorem c30_box : c30_final.box = boxc 64 c30_pc c30_h := rfl
theorem c30_boxOK : M1LA.boxOK c30_pc c30_h = true := by decide +kernel
theorem c30_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c30_pc c30_h).mem ρ2 ρ3 s → c30_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c30_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c30_pc c30_h c30_boxOK
theorem c30_hH : ∀ c, 1 ≤ c → c ≤ 5 → c30_final.H c = some (rectD 64 (c30_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c30_hA2 : c30_final.A2 = rectOf 64 c30_A2D.1 c30_A2D.2.1 c30_A2D.2.2.1 c30_A2D.2.2.2.1 c30_A2D.2.2.2.2 := rfl
theorem c30_htyp : c30_final.typ = .none := rfl
theorem c30_hok : M1LA.factRecOK c30_pc c30_h c30_HD c30_A2D = true := by decide +kernel

noncomputable def c31_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c31_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c31_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c31_hs K5.S)
noncomputable def c31_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c31_pc
noncomputable def c31_h : List ℤ := HoTMP1.Prod.CertB0552V1.c31_h
noncomputable def c31_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c31_hs
noncomputable def c31_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c31_hs
theorem c31_box : c31_final.box = boxc 64 c31_pc c31_h := rfl
theorem c31_boxOK : M1LA.boxOK c31_pc c31_h = true := by decide +kernel
theorem c31_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c31_pc c31_h).mem ρ2 ρ3 s → c31_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c31_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c31_pc c31_h c31_boxOK
theorem c31_hH : ∀ c, 1 ≤ c → c ≤ 5 → c31_final.H c = some (rectD 64 (c31_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c31_hA2 : c31_final.A2 = rectOf 64 c31_A2D.1 c31_A2D.2.1 c31_A2D.2.2.1 c31_A2D.2.2.2.1 c31_A2D.2.2.2.2 := rfl
theorem c31_htyp : c31_final.typ = .none := rfl
theorem c31_hok : M1LA.factRecOK c31_pc c31_h c31_HD c31_A2D = true := by decide +kernel

noncomputable def c32_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c32_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c32_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c32_hs K5.S)
noncomputable def c32_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c32_pc
noncomputable def c32_h : List ℤ := HoTMP1.Prod.CertB0552V1.c32_h
noncomputable def c32_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c32_hs
noncomputable def c32_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c32_hs
theorem c32_box : c32_final.box = boxc 64 c32_pc c32_h := rfl
theorem c32_boxOK : M1LA.boxOK c32_pc c32_h = true := by decide +kernel
theorem c32_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c32_pc c32_h).mem ρ2 ρ3 s → c32_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c32_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c32_pc c32_h c32_boxOK
theorem c32_hH : ∀ c, 1 ≤ c → c ≤ 5 → c32_final.H c = some (rectD 64 (c32_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c32_hA2 : c32_final.A2 = rectOf 64 c32_A2D.1 c32_A2D.2.1 c32_A2D.2.2.1 c32_A2D.2.2.2.1 c32_A2D.2.2.2.2 := rfl
theorem c32_htyp : c32_final.typ = .none := rfl
theorem c32_hok : M1LA.factRecOK c32_pc c32_h c32_HD c32_A2D = true := by decide +kernel

noncomputable def c33_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c33_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c33_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c33_hs K5.S)
noncomputable def c33_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c33_pc
noncomputable def c33_h : List ℤ := HoTMP1.Prod.CertB0552V1.c33_h
noncomputable def c33_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c33_hs
noncomputable def c33_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c33_hs
theorem c33_box : c33_final.box = boxc 64 c33_pc c33_h := rfl
theorem c33_boxOK : M1LA.boxOK c33_pc c33_h = true := by decide +kernel
theorem c33_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c33_pc c33_h).mem ρ2 ρ3 s → c33_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c33_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c33_pc c33_h c33_boxOK
theorem c33_hH : ∀ c, 1 ≤ c → c ≤ 5 → c33_final.H c = some (rectD 64 (c33_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c33_hA2 : c33_final.A2 = rectOf 64 c33_A2D.1 c33_A2D.2.1 c33_A2D.2.2.1 c33_A2D.2.2.2.1 c33_A2D.2.2.2.2 := rfl
theorem c33_htyp : c33_final.typ = .none := rfl
theorem c33_hok : M1LA.factRecOK c33_pc c33_h c33_HD c33_A2D = true := by decide +kernel

noncomputable def c34_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c34_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c34_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c34_hs K5.S)
noncomputable def c34_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c34_pc
noncomputable def c34_h : List ℤ := HoTMP1.Prod.CertB0552V1.c34_h
noncomputable def c34_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c34_hs
noncomputable def c34_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c34_hs
theorem c34_box : c34_final.box = boxc 64 c34_pc c34_h := rfl
theorem c34_boxOK : M1LA.boxOK c34_pc c34_h = true := by decide +kernel
theorem c34_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c34_pc c34_h).mem ρ2 ρ3 s → c34_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c34_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c34_pc c34_h c34_boxOK
theorem c34_hH : ∀ c, 1 ≤ c → c ≤ 5 → c34_final.H c = some (rectD 64 (c34_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c34_hA2 : c34_final.A2 = rectOf 64 c34_A2D.1 c34_A2D.2.1 c34_A2D.2.2.1 c34_A2D.2.2.2.1 c34_A2D.2.2.2.2 := rfl
theorem c34_htyp : c34_final.typ = .none := rfl
theorem c34_hok : M1LA.factRecOK c34_pc c34_h c34_HD c34_A2D = true := by decide +kernel

noncomputable def c35_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c35_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c35_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c35_hs K5.S)
noncomputable def c35_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c35_pc
noncomputable def c35_h : List ℤ := HoTMP1.Prod.CertB0552V1.c35_h
noncomputable def c35_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c35_hs
noncomputable def c35_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c35_hs
theorem c35_box : c35_final.box = boxc 64 c35_pc c35_h := rfl
theorem c35_boxOK : M1LA.boxOK c35_pc c35_h = true := by decide +kernel
theorem c35_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c35_pc c35_h).mem ρ2 ρ3 s → c35_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c35_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c35_pc c35_h c35_boxOK
theorem c35_hH : ∀ c, 1 ≤ c → c ≤ 5 → c35_final.H c = some (rectD 64 (c35_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c35_hA2 : c35_final.A2 = rectOf 64 c35_A2D.1 c35_A2D.2.1 c35_A2D.2.2.1 c35_A2D.2.2.2.1 c35_A2D.2.2.2.2 := rfl
theorem c35_htyp : c35_final.typ = .none := rfl
theorem c35_hok : M1LA.factRecOK c35_pc c35_h c35_HD c35_A2D = true := by decide +kernel

noncomputable def c36_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c36_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c36_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c36_hs K5.S)
noncomputable def c36_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c36_pc
noncomputable def c36_h : List ℤ := HoTMP1.Prod.CertB0552V1.c36_h
noncomputable def c36_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c36_hs
noncomputable def c36_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c36_hs
theorem c36_box : c36_final.box = boxc 64 c36_pc c36_h := rfl
theorem c36_boxOK : M1LA.boxOK c36_pc c36_h = true := by decide +kernel
theorem c36_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c36_pc c36_h).mem ρ2 ρ3 s → c36_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c36_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c36_pc c36_h c36_boxOK
theorem c36_hH : ∀ c, 1 ≤ c → c ≤ 5 → c36_final.H c = some (rectD 64 (c36_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c36_hA2 : c36_final.A2 = rectOf 64 c36_A2D.1 c36_A2D.2.1 c36_A2D.2.2.1 c36_A2D.2.2.2.1 c36_A2D.2.2.2.2 := rfl
theorem c36_htyp : c36_final.typ = .none := rfl
theorem c36_hok : M1LA.factRecOK c36_pc c36_h c36_HD c36_A2D = true := by decide +kernel

noncomputable def c37_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c37_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c37_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c37_hs K5.S)
noncomputable def c37_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c37_pc
noncomputable def c37_h : List ℤ := HoTMP1.Prod.CertB0552V1.c37_h
noncomputable def c37_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c37_hs
noncomputable def c37_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c37_hs
theorem c37_box : c37_final.box = boxc 64 c37_pc c37_h := rfl
theorem c37_boxOK : M1LA.boxOK c37_pc c37_h = true := by decide +kernel
theorem c37_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c37_pc c37_h).mem ρ2 ρ3 s → c37_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c37_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c37_pc c37_h c37_boxOK
theorem c37_hH : ∀ c, 1 ≤ c → c ≤ 5 → c37_final.H c = some (rectD 64 (c37_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c37_hA2 : c37_final.A2 = rectOf 64 c37_A2D.1 c37_A2D.2.1 c37_A2D.2.2.1 c37_A2D.2.2.2.1 c37_A2D.2.2.2.2 := rfl
theorem c37_htyp : c37_final.typ = .none := rfl
theorem c37_hok : M1LA.factRecOK c37_pc c37_h c37_HD c37_A2D = true := by decide +kernel

noncomputable def c38_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c38_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c38_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c38_hs K5.S)
noncomputable def c38_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c38_pc
noncomputable def c38_h : List ℤ := HoTMP1.Prod.CertB0552V1.c38_h
noncomputable def c38_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c38_hs
noncomputable def c38_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c38_hs
theorem c38_box : c38_final.box = boxc 64 c38_pc c38_h := rfl
theorem c38_boxOK : M1LA.boxOK c38_pc c38_h = true := by decide +kernel
theorem c38_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c38_pc c38_h).mem ρ2 ρ3 s → c38_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c38_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c38_pc c38_h c38_boxOK
theorem c38_hH : ∀ c, 1 ≤ c → c ≤ 5 → c38_final.H c = some (rectD 64 (c38_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c38_hA2 : c38_final.A2 = rectOf 64 c38_A2D.1 c38_A2D.2.1 c38_A2D.2.2.1 c38_A2D.2.2.2.1 c38_A2D.2.2.2.2 := rfl
theorem c38_htyp : c38_final.typ = .none := rfl
theorem c38_hok : M1LA.factRecOK c38_pc c38_h c38_HD c38_A2D = true := by decide +kernel

noncomputable def c39_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c39_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c39_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c39_hs K5.S)
noncomputable def c39_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c39_pc
noncomputable def c39_h : List ℤ := HoTMP1.Prod.CertB0552V1.c39_h
noncomputable def c39_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c39_hs
noncomputable def c39_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c39_hs
theorem c39_box : c39_final.box = boxc 64 c39_pc c39_h := rfl
theorem c39_boxOK : M1LA.boxOK c39_pc c39_h = true := by decide +kernel
theorem c39_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c39_pc c39_h).mem ρ2 ρ3 s → c39_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c39_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c39_pc c39_h c39_boxOK
theorem c39_hH : ∀ c, 1 ≤ c → c ≤ 5 → c39_final.H c = some (rectD 64 (c39_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c39_hA2 : c39_final.A2 = rectOf 64 c39_A2D.1 c39_A2D.2.1 c39_A2D.2.2.1 c39_A2D.2.2.2.1 c39_A2D.2.2.2.2 := rfl
theorem c39_htyp : c39_final.typ = .none := rfl
theorem c39_hok : M1LA.factRecOK c39_pc c39_h c39_HD c39_A2D = true := by decide +kernel

noncomputable def c40_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c40_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c40_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c40_hs K5.S)
noncomputable def c40_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c40_pc
noncomputable def c40_h : List ℤ := HoTMP1.Prod.CertB0552V1.c40_h
noncomputable def c40_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c40_hs
noncomputable def c40_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c40_hs
theorem c40_box : c40_final.box = boxc 64 c40_pc c40_h := rfl
theorem c40_boxOK : M1LA.boxOK c40_pc c40_h = true := by decide +kernel
theorem c40_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c40_pc c40_h).mem ρ2 ρ3 s → c40_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c40_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c40_pc c40_h c40_boxOK
theorem c40_hH : ∀ c, 1 ≤ c → c ≤ 5 → c40_final.H c = some (rectD 64 (c40_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c40_hA2 : c40_final.A2 = rectOf 64 c40_A2D.1 c40_A2D.2.1 c40_A2D.2.2.1 c40_A2D.2.2.2.1 c40_A2D.2.2.2.2 := rfl
theorem c40_htyp : c40_final.typ = .none := rfl
theorem c40_hok : M1LA.factRecOK c40_pc c40_h c40_HD c40_A2D = true := by decide +kernel

noncomputable def c41_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c41_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c41_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c41_hs K5.S)
noncomputable def c41_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c41_pc
noncomputable def c41_h : List ℤ := HoTMP1.Prod.CertB0552V1.c41_h
noncomputable def c41_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c41_hs
noncomputable def c41_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c41_hs
theorem c41_box : c41_final.box = boxc 64 c41_pc c41_h := rfl
theorem c41_boxOK : M1LA.boxOK c41_pc c41_h = true := by decide +kernel
theorem c41_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c41_pc c41_h).mem ρ2 ρ3 s → c41_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c41_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c41_pc c41_h c41_boxOK
theorem c41_hH : ∀ c, 1 ≤ c → c ≤ 5 → c41_final.H c = some (rectD 64 (c41_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c41_hA2 : c41_final.A2 = rectOf 64 c41_A2D.1 c41_A2D.2.1 c41_A2D.2.2.1 c41_A2D.2.2.2.1 c41_A2D.2.2.2.2 := rfl
theorem c41_htyp : c41_final.typ = .none := rfl
theorem c41_hok : M1LA.factRecOK c41_pc c41_h c41_HD c41_A2D = true := by decide +kernel

noncomputable def c42_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c42_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c42_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c42_hs K5.S)
noncomputable def c42_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c42_pc
noncomputable def c42_h : List ℤ := HoTMP1.Prod.CertB0552V1.c42_h
noncomputable def c42_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c42_hs
noncomputable def c42_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c42_hs
theorem c42_box : c42_final.box = boxc 64 c42_pc c42_h := rfl
theorem c42_boxOK : M1LA.boxOK c42_pc c42_h = true := by decide +kernel
theorem c42_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c42_pc c42_h).mem ρ2 ρ3 s → c42_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c42_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c42_pc c42_h c42_boxOK
theorem c42_hH : ∀ c, 1 ≤ c → c ≤ 5 → c42_final.H c = some (rectD 64 (c42_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c42_hA2 : c42_final.A2 = rectOf 64 c42_A2D.1 c42_A2D.2.1 c42_A2D.2.2.1 c42_A2D.2.2.2.1 c42_A2D.2.2.2.2 := rfl
theorem c42_htyp : c42_final.typ = .none := rfl
theorem c42_hok : M1LA.factRecOK c42_pc c42_h c42_HD c42_A2D = true := by decide +kernel

noncomputable def c43_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c43_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c43_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c43_hs K5.S)
noncomputable def c43_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c43_pc
noncomputable def c43_h : List ℤ := HoTMP1.Prod.CertB0552V1.c43_h
noncomputable def c43_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c43_hs
noncomputable def c43_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c43_hs
theorem c43_box : c43_final.box = boxc 64 c43_pc c43_h := rfl
theorem c43_boxOK : M1LA.boxOK c43_pc c43_h = true := by decide +kernel
theorem c43_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c43_pc c43_h).mem ρ2 ρ3 s → c43_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c43_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c43_pc c43_h c43_boxOK
theorem c43_hH : ∀ c, 1 ≤ c → c ≤ 5 → c43_final.H c = some (rectD 64 (c43_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c43_hA2 : c43_final.A2 = rectOf 64 c43_A2D.1 c43_A2D.2.1 c43_A2D.2.2.1 c43_A2D.2.2.2.1 c43_A2D.2.2.2.2 := rfl
theorem c43_htyp : c43_final.typ = .none := rfl
theorem c43_hok : M1LA.factRecOK c43_pc c43_h c43_HD c43_A2D = true := by decide +kernel

noncomputable def c44_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c44_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c44_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c44_hs K5.S)
noncomputable def c44_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c44_pc
noncomputable def c44_h : List ℤ := HoTMP1.Prod.CertB0552V1.c44_h
noncomputable def c44_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c44_hs
noncomputable def c44_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c44_hs
theorem c44_box : c44_final.box = boxc 64 c44_pc c44_h := rfl
theorem c44_boxOK : M1LA.boxOK c44_pc c44_h = true := by decide +kernel
theorem c44_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c44_pc c44_h).mem ρ2 ρ3 s → c44_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c44_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c44_pc c44_h c44_boxOK
theorem c44_hH : ∀ c, 1 ≤ c → c ≤ 5 → c44_final.H c = some (rectD 64 (c44_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c44_hA2 : c44_final.A2 = rectOf 64 c44_A2D.1 c44_A2D.2.1 c44_A2D.2.2.1 c44_A2D.2.2.2.1 c44_A2D.2.2.2.2 := rfl
theorem c44_htyp : c44_final.typ = .none := rfl
theorem c44_hok : M1LA.factRecOK c44_pc c44_h c44_HD c44_A2D = true := by decide +kernel

noncomputable def c45_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c45_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c45_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c45_hs K5.S)
noncomputable def c45_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c45_pc
noncomputable def c45_h : List ℤ := HoTMP1.Prod.CertB0552V1.c45_h
noncomputable def c45_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c45_hs
noncomputable def c45_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c45_hs
theorem c45_box : c45_final.box = boxc 64 c45_pc c45_h := rfl
theorem c45_boxOK : M1LA.boxOK c45_pc c45_h = true := by decide +kernel
theorem c45_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c45_pc c45_h).mem ρ2 ρ3 s → c45_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c45_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c45_pc c45_h c45_boxOK
theorem c45_hH : ∀ c, 1 ≤ c → c ≤ 5 → c45_final.H c = some (rectD 64 (c45_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c45_hA2 : c45_final.A2 = rectOf 64 c45_A2D.1 c45_A2D.2.1 c45_A2D.2.2.1 c45_A2D.2.2.2.1 c45_A2D.2.2.2.2 := rfl
theorem c45_htyp : c45_final.typ = .none := rfl
theorem c45_hok : M1LA.factRecOK c45_pc c45_h c45_HD c45_A2D = true := by decide +kernel

noncomputable def c46_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c46_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c46_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c46_hs K5.S)
noncomputable def c46_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c46_pc
noncomputable def c46_h : List ℤ := HoTMP1.Prod.CertB0552V1.c46_h
noncomputable def c46_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c46_hs
noncomputable def c46_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c46_hs
theorem c46_box : c46_final.box = boxc 64 c46_pc c46_h := rfl
theorem c46_boxOK : M1LA.boxOK c46_pc c46_h = true := by decide +kernel
theorem c46_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c46_pc c46_h).mem ρ2 ρ3 s → c46_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c46_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c46_pc c46_h c46_boxOK
theorem c46_hH : ∀ c, 1 ≤ c → c ≤ 5 → c46_final.H c = some (rectD 64 (c46_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c46_hA2 : c46_final.A2 = rectOf 64 c46_A2D.1 c46_A2D.2.1 c46_A2D.2.2.1 c46_A2D.2.2.2.1 c46_A2D.2.2.2.2 := rfl
theorem c46_htyp : c46_final.typ = .none := rfl
theorem c46_hok : M1LA.factRecOK c46_pc c46_h c46_HD c46_A2D = true := by decide +kernel

noncomputable def c47_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c47_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c47_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c47_hs K5.S)
noncomputable def c47_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c47_pc
noncomputable def c47_h : List ℤ := HoTMP1.Prod.CertB0552V1.c47_h
noncomputable def c47_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c47_hs
noncomputable def c47_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c47_hs
theorem c47_box : c47_final.box = boxc 64 c47_pc c47_h := rfl
theorem c47_boxOK : M1LA.boxOK c47_pc c47_h = true := by decide +kernel
theorem c47_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c47_pc c47_h).mem ρ2 ρ3 s → c47_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c47_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c47_pc c47_h c47_boxOK
theorem c47_hH : ∀ c, 1 ≤ c → c ≤ 5 → c47_final.H c = some (rectD 64 (c47_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c47_hA2 : c47_final.A2 = rectOf 64 c47_A2D.1 c47_A2D.2.1 c47_A2D.2.2.1 c47_A2D.2.2.2.1 c47_A2D.2.2.2.2 := rfl
theorem c47_htyp : c47_final.typ = .none := rfl
theorem c47_hok : M1LA.factRecOK c47_pc c47_h c47_HD c47_A2D = true := by decide +kernel

noncomputable def c48_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c48_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c48_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c48_hs K5.S)
noncomputable def c48_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c48_pc
noncomputable def c48_h : List ℤ := HoTMP1.Prod.CertB0552V1.c48_h
noncomputable def c48_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c48_hs
noncomputable def c48_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c48_hs
theorem c48_box : c48_final.box = boxc 64 c48_pc c48_h := rfl
theorem c48_boxOK : M1LA.boxOK c48_pc c48_h = true := by decide +kernel
theorem c48_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c48_pc c48_h).mem ρ2 ρ3 s → c48_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c48_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c48_pc c48_h c48_boxOK
theorem c48_hH : ∀ c, 1 ≤ c → c ≤ 5 → c48_final.H c = some (rectD 64 (c48_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c48_hA2 : c48_final.A2 = rectOf 64 c48_A2D.1 c48_A2D.2.1 c48_A2D.2.2.1 c48_A2D.2.2.2.1 c48_A2D.2.2.2.2 := rfl
theorem c48_htyp : c48_final.typ = .none := rfl
theorem c48_hok : M1LA.factRecOK c48_pc c48_h c48_HD c48_A2D = true := by decide +kernel

noncomputable def c49_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c49_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c49_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c49_hs K5.S)
noncomputable def c49_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c49_pc
noncomputable def c49_h : List ℤ := HoTMP1.Prod.CertB0552V1.c49_h
noncomputable def c49_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c49_hs
noncomputable def c49_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c49_hs
theorem c49_box : c49_final.box = boxc 64 c49_pc c49_h := rfl
theorem c49_boxOK : M1LA.boxOK c49_pc c49_h = true := by decide +kernel
theorem c49_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c49_pc c49_h).mem ρ2 ρ3 s → c49_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c49_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c49_pc c49_h c49_boxOK
theorem c49_hH : ∀ c, 1 ≤ c → c ≤ 5 → c49_final.H c = some (rectD 64 (c49_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c49_hA2 : c49_final.A2 = rectOf 64 c49_A2D.1 c49_A2D.2.1 c49_A2D.2.2.1 c49_A2D.2.2.2.1 c49_A2D.2.2.2.2 := rfl
theorem c49_htyp : c49_final.typ = .none := rfl
theorem c49_hok : M1LA.factRecOK c49_pc c49_h c49_HD c49_A2D = true := by decide +kernel

noncomputable def c50_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c50_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c50_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c50_hs K5.S)
noncomputable def c50_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c50_pc
noncomputable def c50_h : List ℤ := HoTMP1.Prod.CertB0552V1.c50_h
noncomputable def c50_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c50_hs
noncomputable def c50_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c50_hs
theorem c50_box : c50_final.box = boxc 64 c50_pc c50_h := rfl
theorem c50_boxOK : M1LA.boxOK c50_pc c50_h = true := by decide +kernel
theorem c50_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c50_pc c50_h).mem ρ2 ρ3 s → c50_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c50_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c50_pc c50_h c50_boxOK
theorem c50_hH : ∀ c, 1 ≤ c → c ≤ 5 → c50_final.H c = some (rectD 64 (c50_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c50_hA2 : c50_final.A2 = rectOf 64 c50_A2D.1 c50_A2D.2.1 c50_A2D.2.2.1 c50_A2D.2.2.2.1 c50_A2D.2.2.2.2 := rfl
theorem c50_htyp : c50_final.typ = .none := rfl
theorem c50_hok : M1LA.factRecOK c50_pc c50_h c50_HD c50_A2D = true := by decide +kernel

noncomputable def c51_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c51_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c51_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c51_hs K5.S)
noncomputable def c51_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c51_pc
noncomputable def c51_h : List ℤ := HoTMP1.Prod.CertB0552V1.c51_h
noncomputable def c51_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c51_hs
noncomputable def c51_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c51_hs
theorem c51_box : c51_final.box = boxc 64 c51_pc c51_h := rfl
theorem c51_boxOK : M1LA.boxOK c51_pc c51_h = true := by decide +kernel
theorem c51_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c51_pc c51_h).mem ρ2 ρ3 s → c51_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c51_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c51_pc c51_h c51_boxOK
theorem c51_hH : ∀ c, 1 ≤ c → c ≤ 5 → c51_final.H c = some (rectD 64 (c51_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c51_hA2 : c51_final.A2 = rectOf 64 c51_A2D.1 c51_A2D.2.1 c51_A2D.2.2.1 c51_A2D.2.2.2.1 c51_A2D.2.2.2.2 := rfl
theorem c51_htyp : c51_final.typ = .none := rfl
theorem c51_hok : M1LA.factRecOK c51_pc c51_h c51_HD c51_A2D = true := by decide +kernel

noncomputable def c52_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c52_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c52_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c52_hs K5.S)
noncomputable def c52_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c52_pc
noncomputable def c52_h : List ℤ := HoTMP1.Prod.CertB0552V1.c52_h
noncomputable def c52_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c52_hs
noncomputable def c52_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c52_hs
theorem c52_box : c52_final.box = boxc 64 c52_pc c52_h := rfl
theorem c52_boxOK : M1LA.boxOK c52_pc c52_h = true := by decide +kernel
theorem c52_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c52_pc c52_h).mem ρ2 ρ3 s → c52_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c52_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c52_pc c52_h c52_boxOK
theorem c52_hH : ∀ c, 1 ≤ c → c ≤ 5 → c52_final.H c = some (rectD 64 (c52_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c52_hA2 : c52_final.A2 = rectOf 64 c52_A2D.1 c52_A2D.2.1 c52_A2D.2.2.1 c52_A2D.2.2.2.1 c52_A2D.2.2.2.2 := rfl
theorem c52_htyp : c52_final.typ = .none := rfl
theorem c52_hok : M1LA.factRecOK c52_pc c52_h c52_HD c52_A2D = true := by decide +kernel

noncomputable def c53_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c53_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c53_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c53_hs K5.S)
noncomputable def c53_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c53_pc
noncomputable def c53_h : List ℤ := HoTMP1.Prod.CertB0552V1.c53_h
noncomputable def c53_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c53_hs
noncomputable def c53_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c53_hs
theorem c53_box : c53_final.box = boxc 64 c53_pc c53_h := rfl
theorem c53_boxOK : M1LA.boxOK c53_pc c53_h = true := by decide +kernel
theorem c53_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c53_pc c53_h).mem ρ2 ρ3 s → c53_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c53_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c53_pc c53_h c53_boxOK
theorem c53_hH : ∀ c, 1 ≤ c → c ≤ 5 → c53_final.H c = some (rectD 64 (c53_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c53_hA2 : c53_final.A2 = rectOf 64 c53_A2D.1 c53_A2D.2.1 c53_A2D.2.2.1 c53_A2D.2.2.2.1 c53_A2D.2.2.2.2 := rfl
theorem c53_htyp : c53_final.typ = .none := rfl
theorem c53_hok : M1LA.factRecOK c53_pc c53_h c53_HD c53_A2D = true := by decide +kernel

noncomputable def c54_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c54_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c54_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c54_hs K5.S)
noncomputable def c54_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c54_pc
noncomputable def c54_h : List ℤ := HoTMP1.Prod.CertB0552V1.c54_h
noncomputable def c54_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c54_hs
noncomputable def c54_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c54_hs
theorem c54_box : c54_final.box = boxc 64 c54_pc c54_h := rfl
theorem c54_boxOK : M1LA.boxOK c54_pc c54_h = true := by decide +kernel
theorem c54_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c54_pc c54_h).mem ρ2 ρ3 s → c54_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c54_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c54_pc c54_h c54_boxOK
theorem c54_hH : ∀ c, 1 ≤ c → c ≤ 5 → c54_final.H c = some (rectD 64 (c54_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c54_hA2 : c54_final.A2 = rectOf 64 c54_A2D.1 c54_A2D.2.1 c54_A2D.2.2.1 c54_A2D.2.2.2.1 c54_A2D.2.2.2.2 := rfl
theorem c54_htyp : c54_final.typ = .none := rfl
theorem c54_hok : M1LA.factRecOK c54_pc c54_h c54_HD c54_A2D = true := by decide +kernel

noncomputable def c55_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c55_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c55_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c55_hs K5.S)
noncomputable def c55_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c55_pc
noncomputable def c55_h : List ℤ := HoTMP1.Prod.CertB0552V1.c55_h
noncomputable def c55_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c55_hs
noncomputable def c55_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c55_hs
theorem c55_box : c55_final.box = boxc 64 c55_pc c55_h := rfl
theorem c55_boxOK : M1LA.boxOK c55_pc c55_h = true := by decide +kernel
theorem c55_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c55_pc c55_h).mem ρ2 ρ3 s → c55_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c55_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c55_pc c55_h c55_boxOK
theorem c55_hH : ∀ c, 1 ≤ c → c ≤ 5 → c55_final.H c = some (rectD 64 (c55_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c55_hA2 : c55_final.A2 = rectOf 64 c55_A2D.1 c55_A2D.2.1 c55_A2D.2.2.1 c55_A2D.2.2.2.1 c55_A2D.2.2.2.2 := rfl
theorem c55_htyp : c55_final.typ = .none := rfl
theorem c55_hok : M1LA.factRecOK c55_pc c55_h c55_HD c55_A2D = true := by decide +kernel

noncomputable def c56_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c56_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c56_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c56_hs K5.S)
noncomputable def c56_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c56_pc
noncomputable def c56_h : List ℤ := HoTMP1.Prod.CertB0552V1.c56_h
noncomputable def c56_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c56_hs
noncomputable def c56_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c56_hs
theorem c56_box : c56_final.box = boxc 64 c56_pc c56_h := rfl
theorem c56_boxOK : M1LA.boxOK c56_pc c56_h = true := by decide +kernel
theorem c56_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c56_pc c56_h).mem ρ2 ρ3 s → c56_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c56_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c56_pc c56_h c56_boxOK
theorem c56_hH : ∀ c, 1 ≤ c → c ≤ 5 → c56_final.H c = some (rectD 64 (c56_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c56_hA2 : c56_final.A2 = rectOf 64 c56_A2D.1 c56_A2D.2.1 c56_A2D.2.2.1 c56_A2D.2.2.2.1 c56_A2D.2.2.2.2 := rfl
theorem c56_htyp : c56_final.typ = .none := rfl
theorem c56_hok : M1LA.factRecOK c56_pc c56_h c56_HD c56_A2D = true := by decide +kernel

noncomputable def c57_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c57_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c57_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c57_hs K5.S)
noncomputable def c57_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c57_pc
noncomputable def c57_h : List ℤ := HoTMP1.Prod.CertB0552V1.c57_h
noncomputable def c57_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c57_hs
noncomputable def c57_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c57_hs
theorem c57_box : c57_final.box = boxc 64 c57_pc c57_h := rfl
theorem c57_boxOK : M1LA.boxOK c57_pc c57_h = true := by decide +kernel
theorem c57_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c57_pc c57_h).mem ρ2 ρ3 s → c57_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c57_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c57_pc c57_h c57_boxOK
theorem c57_hH : ∀ c, 1 ≤ c → c ≤ 5 → c57_final.H c = some (rectD 64 (c57_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c57_hA2 : c57_final.A2 = rectOf 64 c57_A2D.1 c57_A2D.2.1 c57_A2D.2.2.1 c57_A2D.2.2.2.1 c57_A2D.2.2.2.2 := rfl
theorem c57_htyp : c57_final.typ = .none := rfl
theorem c57_hok : M1LA.factRecOK c57_pc c57_h c57_HD c57_A2D = true := by decide +kernel

noncomputable def c58_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c58_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c58_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c58_hs K5.S)
noncomputable def c58_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c58_pc
noncomputable def c58_h : List ℤ := HoTMP1.Prod.CertB0552V1.c58_h
noncomputable def c58_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c58_hs
noncomputable def c58_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c58_hs
theorem c58_box : c58_final.box = boxc 64 c58_pc c58_h := rfl
theorem c58_boxOK : M1LA.boxOK c58_pc c58_h = true := by decide +kernel
theorem c58_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c58_pc c58_h).mem ρ2 ρ3 s → c58_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c58_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c58_pc c58_h c58_boxOK
theorem c58_hH : ∀ c, 1 ≤ c → c ≤ 5 → c58_final.H c = some (rectD 64 (c58_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c58_hA2 : c58_final.A2 = rectOf 64 c58_A2D.1 c58_A2D.2.1 c58_A2D.2.2.1 c58_A2D.2.2.2.1 c58_A2D.2.2.2.2 := rfl
theorem c58_htyp : c58_final.typ = .none := rfl
theorem c58_hok : M1LA.factRecOK c58_pc c58_h c58_HD c58_A2D = true := by decide +kernel

noncomputable def c59_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c59_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c59_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c59_hs K5.S)
noncomputable def c59_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c59_pc
noncomputable def c59_h : List ℤ := HoTMP1.Prod.CertB0552V1.c59_h
noncomputable def c59_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c59_hs
noncomputable def c59_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c59_hs
theorem c59_box : c59_final.box = boxc 64 c59_pc c59_h := rfl
theorem c59_boxOK : M1LA.boxOK c59_pc c59_h = true := by decide +kernel
theorem c59_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c59_pc c59_h).mem ρ2 ρ3 s → c59_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c59_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c59_pc c59_h c59_boxOK
theorem c59_hH : ∀ c, 1 ≤ c → c ≤ 5 → c59_final.H c = some (rectD 64 (c59_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c59_hA2 : c59_final.A2 = rectOf 64 c59_A2D.1 c59_A2D.2.1 c59_A2D.2.2.1 c59_A2D.2.2.2.1 c59_A2D.2.2.2.2 := rfl
theorem c59_htyp : c59_final.typ = .none := rfl
theorem c59_hok : M1LA.factRecOK c59_pc c59_h c59_HD c59_A2D = true := by decide +kernel

noncomputable def c60_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c60_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c60_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c60_hs K5.S)
noncomputable def c60_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c60_pc
noncomputable def c60_h : List ℤ := HoTMP1.Prod.CertB0552V1.c60_h
noncomputable def c60_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c60_hs
noncomputable def c60_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c60_hs
theorem c60_box : c60_final.box = boxc 64 c60_pc c60_h := rfl
theorem c60_boxOK : M1LA.boxOK c60_pc c60_h = true := by decide +kernel
theorem c60_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c60_pc c60_h).mem ρ2 ρ3 s → c60_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c60_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c60_pc c60_h c60_boxOK
theorem c60_hH : ∀ c, 1 ≤ c → c ≤ 5 → c60_final.H c = some (rectD 64 (c60_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c60_hA2 : c60_final.A2 = rectOf 64 c60_A2D.1 c60_A2D.2.1 c60_A2D.2.2.1 c60_A2D.2.2.2.1 c60_A2D.2.2.2.2 := rfl
theorem c60_htyp : c60_final.typ = .none := rfl
theorem c60_hok : M1LA.factRecOK c60_pc c60_h c60_HD c60_A2D = true := by decide +kernel

noncomputable def c61_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c61_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c61_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c61_hs K5.S)
noncomputable def c61_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c61_pc
noncomputable def c61_h : List ℤ := HoTMP1.Prod.CertB0552V1.c61_h
noncomputable def c61_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c61_hs
noncomputable def c61_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c61_hs
theorem c61_box : c61_final.box = boxc 64 c61_pc c61_h := rfl
theorem c61_boxOK : M1LA.boxOK c61_pc c61_h = true := by decide +kernel
theorem c61_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c61_pc c61_h).mem ρ2 ρ3 s → c61_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c61_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c61_pc c61_h c61_boxOK
theorem c61_hH : ∀ c, 1 ≤ c → c ≤ 5 → c61_final.H c = some (rectD 64 (c61_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c61_hA2 : c61_final.A2 = rectOf 64 c61_A2D.1 c61_A2D.2.1 c61_A2D.2.2.1 c61_A2D.2.2.2.1 c61_A2D.2.2.2.2 := rfl
theorem c61_htyp : c61_final.typ = .none := rfl
theorem c61_hok : M1LA.factRecOK c61_pc c61_h c61_HD c61_A2D = true := by decide +kernel

noncomputable def c62_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c62_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c62_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c62_hs K5.S)
noncomputable def c62_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c62_pc
noncomputable def c62_h : List ℤ := HoTMP1.Prod.CertB0552V1.c62_h
noncomputable def c62_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c62_hs
noncomputable def c62_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c62_hs
theorem c62_box : c62_final.box = boxc 64 c62_pc c62_h := rfl
theorem c62_boxOK : M1LA.boxOK c62_pc c62_h = true := by decide +kernel
theorem c62_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c62_pc c62_h).mem ρ2 ρ3 s → c62_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c62_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c62_pc c62_h c62_boxOK
theorem c62_hH : ∀ c, 1 ≤ c → c ≤ 5 → c62_final.H c = some (rectD 64 (c62_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c62_hA2 : c62_final.A2 = rectOf 64 c62_A2D.1 c62_A2D.2.1 c62_A2D.2.2.1 c62_A2D.2.2.2.1 c62_A2D.2.2.2.2 := rfl
theorem c62_htyp : c62_final.typ = .none := rfl
theorem c62_hok : M1LA.factRecOK c62_pc c62_h c62_HD c62_A2D = true := by decide +kernel

noncomputable def c63_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c63_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c63_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c63_hs K5.S)
noncomputable def c63_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c63_pc
noncomputable def c63_h : List ℤ := HoTMP1.Prod.CertB0552V1.c63_h
noncomputable def c63_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c63_hs
noncomputable def c63_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c63_hs
theorem c63_box : c63_final.box = boxc 64 c63_pc c63_h := rfl
theorem c63_boxOK : M1LA.boxOK c63_pc c63_h = true := by decide +kernel
theorem c63_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c63_pc c63_h).mem ρ2 ρ3 s → c63_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c63_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c63_pc c63_h c63_boxOK
theorem c63_hH : ∀ c, 1 ≤ c → c ≤ 5 → c63_final.H c = some (rectD 64 (c63_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c63_hA2 : c63_final.A2 = rectOf 64 c63_A2D.1 c63_A2D.2.1 c63_A2D.2.2.1 c63_A2D.2.2.2.1 c63_A2D.2.2.2.2 := rfl
theorem c63_htyp : c63_final.typ = .none := rfl
theorem c63_hok : M1LA.factRecOK c63_pc c63_h c63_HD c63_A2D = true := by decide +kernel

noncomputable def c64_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c64_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c64_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c64_hs K5.S)
noncomputable def c64_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c64_pc
noncomputable def c64_h : List ℤ := HoTMP1.Prod.CertB0552V1.c64_h
noncomputable def c64_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c64_hs
noncomputable def c64_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c64_hs
theorem c64_box : c64_final.box = boxc 64 c64_pc c64_h := rfl
theorem c64_boxOK : M1LA.boxOK c64_pc c64_h = true := by decide +kernel
theorem c64_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c64_pc c64_h).mem ρ2 ρ3 s → c64_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c64_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c64_pc c64_h c64_boxOK
theorem c64_hH : ∀ c, 1 ≤ c → c ≤ 5 → c64_final.H c = some (rectD 64 (c64_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c64_hA2 : c64_final.A2 = rectOf 64 c64_A2D.1 c64_A2D.2.1 c64_A2D.2.2.1 c64_A2D.2.2.2.1 c64_A2D.2.2.2.2 := rfl
theorem c64_htyp : c64_final.typ = .none := rfl
theorem c64_hok : M1LA.factRecOK c64_pc c64_h c64_HD c64_A2D = true := by decide +kernel

noncomputable def c65_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c65_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c65_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c65_hs K5.S)
noncomputable def c65_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c65_pc
noncomputable def c65_h : List ℤ := HoTMP1.Prod.CertB0552V1.c65_h
noncomputable def c65_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c65_hs
noncomputable def c65_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c65_hs
theorem c65_box : c65_final.box = boxc 64 c65_pc c65_h := rfl
theorem c65_boxOK : M1LA.boxOK c65_pc c65_h = true := by decide +kernel
theorem c65_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c65_pc c65_h).mem ρ2 ρ3 s → c65_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c65_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c65_pc c65_h c65_boxOK
theorem c65_hH : ∀ c, 1 ≤ c → c ≤ 5 → c65_final.H c = some (rectD 64 (c65_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c65_hA2 : c65_final.A2 = rectOf 64 c65_A2D.1 c65_A2D.2.1 c65_A2D.2.2.1 c65_A2D.2.2.2.1 c65_A2D.2.2.2.2 := rfl
theorem c65_htyp : c65_final.typ = .none := rfl
theorem c65_hok : M1LA.factRecOK c65_pc c65_h c65_HD c65_A2D = true := by decide +kernel

noncomputable def c66_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c66_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c66_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c66_hs K5.S)
noncomputable def c66_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c66_pc
noncomputable def c66_h : List ℤ := HoTMP1.Prod.CertB0552V1.c66_h
noncomputable def c66_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c66_hs
noncomputable def c66_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c66_hs
theorem c66_box : c66_final.box = boxc 64 c66_pc c66_h := rfl
theorem c66_boxOK : M1LA.boxOK c66_pc c66_h = true := by decide +kernel
theorem c66_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c66_pc c66_h).mem ρ2 ρ3 s → c66_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c66_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c66_pc c66_h c66_boxOK
theorem c66_hH : ∀ c, 1 ≤ c → c ≤ 5 → c66_final.H c = some (rectD 64 (c66_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c66_hA2 : c66_final.A2 = rectOf 64 c66_A2D.1 c66_A2D.2.1 c66_A2D.2.2.1 c66_A2D.2.2.2.1 c66_A2D.2.2.2.2 := rfl
theorem c66_htyp : c66_final.typ = .none := rfl
theorem c66_hok : M1LA.factRecOK c66_pc c66_h c66_HD c66_A2D = true := by decide +kernel

noncomputable def c67_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c67_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c67_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c67_hs K5.S)
noncomputable def c67_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c67_pc
noncomputable def c67_h : List ℤ := HoTMP1.Prod.CertB0552V1.c67_h
noncomputable def c67_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c67_hs
noncomputable def c67_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c67_hs
theorem c67_box : c67_final.box = boxc 64 c67_pc c67_h := rfl
theorem c67_boxOK : M1LA.boxOK c67_pc c67_h = true := by decide +kernel
theorem c67_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c67_pc c67_h).mem ρ2 ρ3 s → c67_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c67_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c67_pc c67_h c67_boxOK
theorem c67_hH : ∀ c, 1 ≤ c → c ≤ 5 → c67_final.H c = some (rectD 64 (c67_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c67_hA2 : c67_final.A2 = rectOf 64 c67_A2D.1 c67_A2D.2.1 c67_A2D.2.2.1 c67_A2D.2.2.2.1 c67_A2D.2.2.2.2 := rfl
theorem c67_htyp : c67_final.typ = .none := rfl
theorem c67_hok : M1LA.factRecOK c67_pc c67_h c67_HD c67_A2D = true := by decide +kernel

noncomputable def c68_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c68_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c68_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c68_hs K5.S)
noncomputable def c68_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c68_pc
noncomputable def c68_h : List ℤ := HoTMP1.Prod.CertB0552V1.c68_h
noncomputable def c68_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c68_hs
noncomputable def c68_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c68_hs
theorem c68_box : c68_final.box = boxc 64 c68_pc c68_h := rfl
theorem c68_boxOK : M1LA.boxOK c68_pc c68_h = true := by decide +kernel
theorem c68_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c68_pc c68_h).mem ρ2 ρ3 s → c68_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c68_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c68_pc c68_h c68_boxOK
theorem c68_hH : ∀ c, 1 ≤ c → c ≤ 5 → c68_final.H c = some (rectD 64 (c68_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c68_hA2 : c68_final.A2 = rectOf 64 c68_A2D.1 c68_A2D.2.1 c68_A2D.2.2.1 c68_A2D.2.2.2.1 c68_A2D.2.2.2.2 := rfl
theorem c68_htyp : c68_final.typ = .none := rfl
theorem c68_hok : M1LA.factRecOK c68_pc c68_h c68_HD c68_A2D = true := by decide +kernel

noncomputable def c69_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c69_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c69_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c69_hs K5.S)
noncomputable def c69_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c69_pc
noncomputable def c69_h : List ℤ := HoTMP1.Prod.CertB0552V1.c69_h
noncomputable def c69_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c69_hs
noncomputable def c69_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c69_hs
theorem c69_box : c69_final.box = boxc 64 c69_pc c69_h := rfl
theorem c69_boxOK : M1LA.boxOK c69_pc c69_h = true := by decide +kernel
theorem c69_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c69_pc c69_h).mem ρ2 ρ3 s → c69_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c69_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c69_pc c69_h c69_boxOK
theorem c69_hH : ∀ c, 1 ≤ c → c ≤ 5 → c69_final.H c = some (rectD 64 (c69_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c69_hA2 : c69_final.A2 = rectOf 64 c69_A2D.1 c69_A2D.2.1 c69_A2D.2.2.1 c69_A2D.2.2.2.1 c69_A2D.2.2.2.2 := rfl
theorem c69_htyp : c69_final.typ = .none := rfl
theorem c69_hok : M1LA.factRecOK c69_pc c69_h c69_HD c69_A2D = true := by decide +kernel

noncomputable def c70_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c70_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c70_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c70_hs K5.S)
noncomputable def c70_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c70_pc
noncomputable def c70_h : List ℤ := HoTMP1.Prod.CertB0552V1.c70_h
noncomputable def c70_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c70_hs
noncomputable def c70_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c70_hs
theorem c70_box : c70_final.box = boxc 64 c70_pc c70_h := rfl
theorem c70_boxOK : M1LA.boxOK c70_pc c70_h = true := by decide +kernel
theorem c70_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c70_pc c70_h).mem ρ2 ρ3 s → c70_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c70_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c70_pc c70_h c70_boxOK
theorem c70_hH : ∀ c, 1 ≤ c → c ≤ 5 → c70_final.H c = some (rectD 64 (c70_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c70_hA2 : c70_final.A2 = rectOf 64 c70_A2D.1 c70_A2D.2.1 c70_A2D.2.2.1 c70_A2D.2.2.2.1 c70_A2D.2.2.2.2 := rfl
theorem c70_htyp : c70_final.typ = .none := rfl
theorem c70_hok : M1LA.factRecOK c70_pc c70_h c70_HD c70_A2D = true := by decide +kernel

noncomputable def c71_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c71_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c71_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c71_hs K5.S)
noncomputable def c71_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c71_pc
noncomputable def c71_h : List ℤ := HoTMP1.Prod.CertB0552V1.c71_h
noncomputable def c71_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c71_hs
noncomputable def c71_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c71_hs
theorem c71_box : c71_final.box = boxc 64 c71_pc c71_h := rfl
theorem c71_boxOK : M1LA.boxOK c71_pc c71_h = true := by decide +kernel
theorem c71_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c71_pc c71_h).mem ρ2 ρ3 s → c71_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c71_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c71_pc c71_h c71_boxOK
theorem c71_hH : ∀ c, 1 ≤ c → c ≤ 5 → c71_final.H c = some (rectD 64 (c71_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c71_hA2 : c71_final.A2 = rectOf 64 c71_A2D.1 c71_A2D.2.1 c71_A2D.2.2.1 c71_A2D.2.2.2.1 c71_A2D.2.2.2.2 := rfl
theorem c71_htyp : c71_final.typ = .none := rfl
theorem c71_hok : M1LA.factRecOK c71_pc c71_h c71_HD c71_A2D = true := by decide +kernel

noncomputable def c72_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c72_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c72_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c72_hs K5.S)
noncomputable def c72_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c72_pc
noncomputable def c72_h : List ℤ := HoTMP1.Prod.CertB0552V1.c72_h
noncomputable def c72_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c72_hs
noncomputable def c72_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c72_hs
theorem c72_box : c72_final.box = boxc 64 c72_pc c72_h := rfl
theorem c72_boxOK : M1LA.boxOK c72_pc c72_h = true := by decide +kernel
theorem c72_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c72_pc c72_h).mem ρ2 ρ3 s → c72_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c72_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c72_pc c72_h c72_boxOK
theorem c72_hH : ∀ c, 1 ≤ c → c ≤ 5 → c72_final.H c = some (rectD 64 (c72_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c72_hA2 : c72_final.A2 = rectOf 64 c72_A2D.1 c72_A2D.2.1 c72_A2D.2.2.1 c72_A2D.2.2.2.1 c72_A2D.2.2.2.2 := rfl
theorem c72_htyp : c72_final.typ = .none := rfl
theorem c72_hok : M1LA.factRecOK c72_pc c72_h c72_HD c72_A2D = true := by decide +kernel

noncomputable def c73_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c73_single (ISO23B.rowsD113_v3 HoTMP1.Prod.SlotB0552V1.c73_hs K5.S) (ISO23B.quartD113_v3 HoTMP1.Prod.SlotB0552V1.c73_hs K5.S)
noncomputable def c73_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c73_pc
noncomputable def c73_h : List ℤ := HoTMP1.Prod.CertB0552V1.c73_h
noncomputable def c73_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c73_hs
noncomputable def c73_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c73_hs
theorem c73_box : c73_final.box = boxc 64 c73_pc c73_h := rfl
theorem c73_boxOK : M1LA.boxOK c73_pc c73_h = true := by decide +kernel
theorem c73_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c73_pc c73_h).mem ρ2 ρ3 s → c73_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c73_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c73_pc c73_h c73_boxOK
theorem c73_hH : ∀ c, 1 ≤ c → c ≤ 5 → c73_final.H c = some (rectD 64 (c73_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c73_hA2 : c73_final.A2 = rectOf 64 c73_A2D.1 c73_A2D.2.1 c73_A2D.2.2.1 c73_A2D.2.2.2.1 c73_A2D.2.2.2.2 := rfl
theorem c73_htyp : c73_final.typ = .none := rfl
theorem c73_hok : M1LA.factRecOK c73_pc c73_h c73_HD c73_A2D = true := by decide +kernel

noncomputable def c74_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c74_single (ISO23B.rowsC_v3 HoTMP1.Prod.SlotB0552V1.c74_hs K5.S) (ISO23B.quartC_v3 HoTMP1.Prod.SlotB0552V1.c74_hs K5.S)
noncomputable def c74_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c74_pc
noncomputable def c74_h : List ℤ := HoTMP1.Prod.CertB0552V1.c74_h
noncomputable def c74_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c74_hs
noncomputable def c74_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c74_hs
theorem c74_box : c74_final.box = boxc 64 c74_pc c74_h := rfl
theorem c74_boxOK : M1LA.boxOK c74_pc c74_h = true := by decide +kernel
theorem c74_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c74_pc c74_h).mem ρ2 ρ3 s → c74_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c74_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c74_pc c74_h c74_boxOK
theorem c74_hH : ∀ c, 1 ≤ c → c ≤ 5 → c74_final.H c = some (rectD 64 (c74_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c74_hA2 : c74_final.A2 = rectOf 64 c74_A2D.1 c74_A2D.2.1 c74_A2D.2.2.1 c74_A2D.2.2.2.1 c74_A2D.2.2.2.2 := rfl
theorem c74_htyp : c74_final.typ = .none := rfl
theorem c74_hok : M1LA.factRecOK c74_pc c74_h c74_HD c74_A2D = true := by decide +kernel

noncomputable def c75_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c75_single (ISO23B.rowsC_v3 HoTMP1.Prod.SlotB0552V1.c75_hs K5.S) (ISO23B.quartC_v3 HoTMP1.Prod.SlotB0552V1.c75_hs K5.S)
noncomputable def c75_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c75_pc
noncomputable def c75_h : List ℤ := HoTMP1.Prod.CertB0552V1.c75_h
noncomputable def c75_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c75_hs
noncomputable def c75_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c75_hs
theorem c75_box : c75_final.box = boxc 64 c75_pc c75_h := rfl
theorem c75_boxOK : M1LA.boxOK c75_pc c75_h = true := by decide +kernel
theorem c75_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c75_pc c75_h).mem ρ2 ρ3 s → c75_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c75_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c75_pc c75_h c75_boxOK
theorem c75_hH : ∀ c, 1 ≤ c → c ≤ 5 → c75_final.H c = some (rectD 64 (c75_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c75_hA2 : c75_final.A2 = rectOf 64 c75_A2D.1 c75_A2D.2.1 c75_A2D.2.2.1 c75_A2D.2.2.2.1 c75_A2D.2.2.2.2 := rfl
theorem c75_htyp : c75_final.typ = .none := rfl
theorem c75_hok : M1LA.factRecOK c75_pc c75_h c75_HD c75_A2D = true := by decide +kernel

noncomputable def c76_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c76_single (ISO23B.rowsC_v3 HoTMP1.Prod.SlotB0552V1.c76_hs K5.S) (ISO23B.quartC_v3 HoTMP1.Prod.SlotB0552V1.c76_hs K5.S)
noncomputable def c76_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c76_pc
noncomputable def c76_h : List ℤ := HoTMP1.Prod.CertB0552V1.c76_h
noncomputable def c76_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c76_hs
noncomputable def c76_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c76_hs
theorem c76_box : c76_final.box = boxc 64 c76_pc c76_h := rfl
theorem c76_boxOK : M1LA.boxOK c76_pc c76_h = true := by decide +kernel
theorem c76_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c76_pc c76_h).mem ρ2 ρ3 s → c76_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c76_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c76_pc c76_h c76_boxOK
theorem c76_hH : ∀ c, 1 ≤ c → c ≤ 5 → c76_final.H c = some (rectD 64 (c76_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c76_hA2 : c76_final.A2 = rectOf 64 c76_A2D.1 c76_A2D.2.1 c76_A2D.2.2.1 c76_A2D.2.2.2.1 c76_A2D.2.2.2.2 := rfl
theorem c76_htyp : c76_final.typ = .none := rfl
theorem c76_hok : M1LA.factRecOK c76_pc c76_h c76_HD c76_A2D = true := by decide +kernel

noncomputable def c77_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c77_single (ISO23B.rowsC_v3 HoTMP1.Prod.SlotB0552V1.c77_hs K5.S) (ISO23B.quartC_v3 HoTMP1.Prod.SlotB0552V1.c77_hs K5.S)
noncomputable def c77_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c77_pc
noncomputable def c77_h : List ℤ := HoTMP1.Prod.CertB0552V1.c77_h
noncomputable def c77_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c77_hs
noncomputable def c77_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c77_hs
theorem c77_box : c77_final.box = boxc 64 c77_pc c77_h := rfl
theorem c77_boxOK : M1LA.boxOK c77_pc c77_h = true := by decide +kernel
theorem c77_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c77_pc c77_h).mem ρ2 ρ3 s → c77_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c77_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c77_pc c77_h c77_boxOK
theorem c77_hH : ∀ c, 1 ≤ c → c ≤ 5 → c77_final.H c = some (rectD 64 (c77_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c77_hA2 : c77_final.A2 = rectOf 64 c77_A2D.1 c77_A2D.2.1 c77_A2D.2.2.1 c77_A2D.2.2.2.1 c77_A2D.2.2.2.2 := rfl
theorem c77_htyp : c77_final.typ = .none := rfl
theorem c77_hok : M1LA.factRecOK c77_pc c77_h c77_HD c77_A2D = true := by decide +kernel

noncomputable def c78_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c78_single (ISO23B.rowsC_v3 HoTMP1.Prod.SlotB0552V1.c78_hs K5.S) (ISO23B.quartC_v3 HoTMP1.Prod.SlotB0552V1.c78_hs K5.S)
noncomputable def c78_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c78_pc
noncomputable def c78_h : List ℤ := HoTMP1.Prod.CertB0552V1.c78_h
noncomputable def c78_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c78_hs
noncomputable def c78_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c78_hs
theorem c78_box : c78_final.box = boxc 64 c78_pc c78_h := rfl
theorem c78_boxOK : M1LA.boxOK c78_pc c78_h = true := by decide +kernel
theorem c78_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c78_pc c78_h).mem ρ2 ρ3 s → c78_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c78_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c78_pc c78_h c78_boxOK
theorem c78_hH : ∀ c, 1 ≤ c → c ≤ 5 → c78_final.H c = some (rectD 64 (c78_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c78_hA2 : c78_final.A2 = rectOf 64 c78_A2D.1 c78_A2D.2.1 c78_A2D.2.2.1 c78_A2D.2.2.2.1 c78_A2D.2.2.2.2 := rfl
theorem c78_htyp : c78_final.typ = .none := rfl
theorem c78_hok : M1LA.factRecOK c78_pc c78_h c78_HD c78_A2D = true := by decide +kernel

noncomputable def c79_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c79_single (ISO23B.rowsC_v3 HoTMP1.Prod.SlotB0552V1.c79_hs K5.S) (ISO23B.quartC_v3 HoTMP1.Prod.SlotB0552V1.c79_hs K5.S)
noncomputable def c79_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c79_pc
noncomputable def c79_h : List ℤ := HoTMP1.Prod.CertB0552V1.c79_h
noncomputable def c79_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c79_hs
noncomputable def c79_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c79_hs
theorem c79_box : c79_final.box = boxc 64 c79_pc c79_h := rfl
theorem c79_boxOK : M1LA.boxOK c79_pc c79_h = true := by decide +kernel
theorem c79_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c79_pc c79_h).mem ρ2 ρ3 s → c79_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c79_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c79_pc c79_h c79_boxOK
theorem c79_hH : ∀ c, 1 ≤ c → c ≤ 5 → c79_final.H c = some (rectD 64 (c79_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c79_hA2 : c79_final.A2 = rectOf 64 c79_A2D.1 c79_A2D.2.1 c79_A2D.2.2.1 c79_A2D.2.2.2.1 c79_A2D.2.2.2.2 := rfl
theorem c79_htyp : c79_final.typ = .none := rfl
theorem c79_hok : M1LA.factRecOK c79_pc c79_h c79_HD c79_A2D = true := by decide +kernel

noncomputable def c80_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c80_single (ISO23B.rowsC_v3 HoTMP1.Prod.SlotB0552V1.c80_hs K5.S) (ISO23B.quartC_v3 HoTMP1.Prod.SlotB0552V1.c80_hs K5.S)
noncomputable def c80_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c80_pc
noncomputable def c80_h : List ℤ := HoTMP1.Prod.CertB0552V1.c80_h
noncomputable def c80_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c80_hs
noncomputable def c80_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c80_hs
theorem c80_box : c80_final.box = boxc 64 c80_pc c80_h := rfl
theorem c80_boxOK : M1LA.boxOK c80_pc c80_h = true := by decide +kernel
theorem c80_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c80_pc c80_h).mem ρ2 ρ3 s → c80_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c80_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c80_pc c80_h c80_boxOK
theorem c80_hH : ∀ c, 1 ≤ c → c ≤ 5 → c80_final.H c = some (rectD 64 (c80_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c80_hA2 : c80_final.A2 = rectOf 64 c80_A2D.1 c80_A2D.2.1 c80_A2D.2.2.1 c80_A2D.2.2.2.1 c80_A2D.2.2.2.2 := rfl
theorem c80_htyp : c80_final.typ = .none := rfl
theorem c80_hok : M1LA.factRecOK c80_pc c80_h c80_HD c80_A2D = true := by decide +kernel

noncomputable def c81_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c81_single (ISO23B.rowsC_v3 HoTMP1.Prod.SlotB0552V1.c81_hs K5.S) (ISO23B.quartC_v3 HoTMP1.Prod.SlotB0552V1.c81_hs K5.S)
noncomputable def c81_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c81_pc
noncomputable def c81_h : List ℤ := HoTMP1.Prod.CertB0552V1.c81_h
noncomputable def c81_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c81_hs
noncomputable def c81_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c81_hs
theorem c81_box : c81_final.box = boxc 64 c81_pc c81_h := rfl
theorem c81_boxOK : M1LA.boxOK c81_pc c81_h = true := by decide +kernel
theorem c81_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c81_pc c81_h).mem ρ2 ρ3 s → c81_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c81_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c81_pc c81_h c81_boxOK
theorem c81_hH : ∀ c, 1 ≤ c → c ≤ 5 → c81_final.H c = some (rectD 64 (c81_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c81_hA2 : c81_final.A2 = rectOf 64 c81_A2D.1 c81_A2D.2.1 c81_A2D.2.2.1 c81_A2D.2.2.2.1 c81_A2D.2.2.2.2 := rfl
theorem c81_htyp : c81_final.typ = .none := rfl
theorem c81_hok : M1LA.factRecOK c81_pc c81_h c81_HD c81_A2D = true := by decide +kernel

noncomputable def c82_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c82_single (ISO23B.rowsC_v3 HoTMP1.Prod.SlotB0552V1.c82_hs K5.S) (ISO23B.quartC_v3 HoTMP1.Prod.SlotB0552V1.c82_hs K5.S)
noncomputable def c82_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c82_pc
noncomputable def c82_h : List ℤ := HoTMP1.Prod.CertB0552V1.c82_h
noncomputable def c82_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c82_hs
noncomputable def c82_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c82_hs
theorem c82_box : c82_final.box = boxc 64 c82_pc c82_h := rfl
theorem c82_boxOK : M1LA.boxOK c82_pc c82_h = true := by decide +kernel
theorem c82_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c82_pc c82_h).mem ρ2 ρ3 s → c82_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c82_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c82_pc c82_h c82_boxOK
theorem c82_hH : ∀ c, 1 ≤ c → c ≤ 5 → c82_final.H c = some (rectD 64 (c82_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c82_hA2 : c82_final.A2 = rectOf 64 c82_A2D.1 c82_A2D.2.1 c82_A2D.2.2.1 c82_A2D.2.2.2.1 c82_A2D.2.2.2.2 := rfl
theorem c82_htyp : c82_final.typ = .none := rfl
theorem c82_hok : M1LA.factRecOK c82_pc c82_h c82_HD c82_A2D = true := by decide +kernel

noncomputable def c83_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c83_single (ISO23B.rowsC_v3 HoTMP1.Prod.SlotB0552V1.c83_hs K5.S) (ISO23B.quartC_v3 HoTMP1.Prod.SlotB0552V1.c83_hs K5.S)
noncomputable def c83_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c83_pc
noncomputable def c83_h : List ℤ := HoTMP1.Prod.CertB0552V1.c83_h
noncomputable def c83_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c83_hs
noncomputable def c83_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c83_hs
theorem c83_box : c83_final.box = boxc 64 c83_pc c83_h := rfl
theorem c83_boxOK : M1LA.boxOK c83_pc c83_h = true := by decide +kernel
theorem c83_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c83_pc c83_h).mem ρ2 ρ3 s → c83_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c83_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c83_pc c83_h c83_boxOK
theorem c83_hH : ∀ c, 1 ≤ c → c ≤ 5 → c83_final.H c = some (rectD 64 (c83_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c83_hA2 : c83_final.A2 = rectOf 64 c83_A2D.1 c83_A2D.2.1 c83_A2D.2.2.1 c83_A2D.2.2.2.1 c83_A2D.2.2.2.2 := rfl
theorem c83_htyp : c83_final.typ = .none := rfl
theorem c83_hok : M1LA.factRecOK c83_pc c83_h c83_HD c83_A2D = true := by decide +kernel

noncomputable def c84_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c84_single (ISO23B.rowsC_v3 HoTMP1.Prod.SlotB0552V1.c84_hs K5.S) (ISO23B.quartC_v3 HoTMP1.Prod.SlotB0552V1.c84_hs K5.S)
noncomputable def c84_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c84_pc
noncomputable def c84_h : List ℤ := HoTMP1.Prod.CertB0552V1.c84_h
noncomputable def c84_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c84_hs
noncomputable def c84_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c84_hs
theorem c84_box : c84_final.box = boxc 64 c84_pc c84_h := rfl
theorem c84_boxOK : M1LA.boxOK c84_pc c84_h = true := by decide +kernel
theorem c84_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c84_pc c84_h).mem ρ2 ρ3 s → c84_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c84_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c84_pc c84_h c84_boxOK
theorem c84_hH : ∀ c, 1 ≤ c → c ≤ 5 → c84_final.H c = some (rectD 64 (c84_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c84_hA2 : c84_final.A2 = rectOf 64 c84_A2D.1 c84_A2D.2.1 c84_A2D.2.2.1 c84_A2D.2.2.2.1 c84_A2D.2.2.2.2 := rfl
theorem c84_htyp : c84_final.typ = .none := rfl
theorem c84_hok : M1LA.factRecOK c84_pc c84_h c84_HD c84_A2D = true := by decide +kernel

noncomputable def c85_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c85_single (ISO23B.rowsC_v3 HoTMP1.Prod.SlotB0552V1.c85_hs K5.S) (ISO23B.quartC_v3 HoTMP1.Prod.SlotB0552V1.c85_hs K5.S)
noncomputable def c85_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c85_pc
noncomputable def c85_h : List ℤ := HoTMP1.Prod.CertB0552V1.c85_h
noncomputable def c85_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c85_hs
noncomputable def c85_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c85_hs
theorem c85_box : c85_final.box = boxc 64 c85_pc c85_h := rfl
theorem c85_boxOK : M1LA.boxOK c85_pc c85_h = true := by decide +kernel
theorem c85_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c85_pc c85_h).mem ρ2 ρ3 s → c85_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c85_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c85_pc c85_h c85_boxOK
theorem c85_hH : ∀ c, 1 ≤ c → c ≤ 5 → c85_final.H c = some (rectD 64 (c85_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c85_hA2 : c85_final.A2 = rectOf 64 c85_A2D.1 c85_A2D.2.1 c85_A2D.2.2.1 c85_A2D.2.2.2.1 c85_A2D.2.2.2.2 := rfl
theorem c85_htyp : c85_final.typ = .none := rfl
theorem c85_hok : M1LA.factRecOK c85_pc c85_h c85_HD c85_A2D = true := by decide +kernel

noncomputable def c86_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c86_single (ISO23B.rowsC_v3 HoTMP1.Prod.SlotB0552V1.c86_hs K5.S) (ISO23B.quartC_v3 HoTMP1.Prod.SlotB0552V1.c86_hs K5.S)
noncomputable def c86_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c86_pc
noncomputable def c86_h : List ℤ := HoTMP1.Prod.CertB0552V1.c86_h
noncomputable def c86_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c86_hs
noncomputable def c86_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c86_hs
theorem c86_box : c86_final.box = boxc 64 c86_pc c86_h := rfl
theorem c86_boxOK : M1LA.boxOK c86_pc c86_h = true := by decide +kernel
theorem c86_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c86_pc c86_h).mem ρ2 ρ3 s → c86_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c86_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c86_pc c86_h c86_boxOK
theorem c86_hH : ∀ c, 1 ≤ c → c ≤ 5 → c86_final.H c = some (rectD 64 (c86_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c86_hA2 : c86_final.A2 = rectOf 64 c86_A2D.1 c86_A2D.2.1 c86_A2D.2.2.1 c86_A2D.2.2.2.1 c86_A2D.2.2.2.2 := rfl
theorem c86_htyp : c86_final.typ = .none := rfl
theorem c86_hok : M1LA.factRecOK c86_pc c86_h c86_HD c86_A2D = true := by decide +kernel

noncomputable def c87_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c87_single (ISO23B.rowsC_v3 HoTMP1.Prod.SlotB0552V1.c87_hs K5.S) (ISO23B.quartC_v3 HoTMP1.Prod.SlotB0552V1.c87_hs K5.S)
noncomputable def c87_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c87_pc
noncomputable def c87_h : List ℤ := HoTMP1.Prod.CertB0552V1.c87_h
noncomputable def c87_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c87_hs
noncomputable def c87_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c87_hs
theorem c87_box : c87_final.box = boxc 64 c87_pc c87_h := rfl
theorem c87_boxOK : M1LA.boxOK c87_pc c87_h = true := by decide +kernel
theorem c87_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c87_pc c87_h).mem ρ2 ρ3 s → c87_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c87_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c87_pc c87_h c87_boxOK
theorem c87_hH : ∀ c, 1 ≤ c → c ≤ 5 → c87_final.H c = some (rectD 64 (c87_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c87_hA2 : c87_final.A2 = rectOf 64 c87_A2D.1 c87_A2D.2.1 c87_A2D.2.2.1 c87_A2D.2.2.2.1 c87_A2D.2.2.2.2 := rfl
theorem c87_htyp : c87_final.typ = .none := rfl
theorem c87_hok : M1LA.factRecOK c87_pc c87_h c87_HD c87_A2D = true := by decide +kernel

noncomputable def c88_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c88_single (ISO23B.rowsC_v3 HoTMP1.Prod.SlotB0552V1.c88_hs K5.S) (ISO23B.quartC_v3 HoTMP1.Prod.SlotB0552V1.c88_hs K5.S)
noncomputable def c88_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c88_pc
noncomputable def c88_h : List ℤ := HoTMP1.Prod.CertB0552V1.c88_h
noncomputable def c88_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c88_hs
noncomputable def c88_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c88_hs
theorem c88_box : c88_final.box = boxc 64 c88_pc c88_h := rfl
theorem c88_boxOK : M1LA.boxOK c88_pc c88_h = true := by decide +kernel
theorem c88_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c88_pc c88_h).mem ρ2 ρ3 s → c88_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c88_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c88_pc c88_h c88_boxOK
theorem c88_hH : ∀ c, 1 ≤ c → c ≤ 5 → c88_final.H c = some (rectD 64 (c88_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c88_hA2 : c88_final.A2 = rectOf 64 c88_A2D.1 c88_A2D.2.1 c88_A2D.2.2.1 c88_A2D.2.2.2.1 c88_A2D.2.2.2.2 := rfl
theorem c88_htyp : c88_final.typ = .none := rfl
theorem c88_hok : M1LA.factRecOK c88_pc c88_h c88_HD c88_A2D = true := by decide +kernel

noncomputable def c89_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c89_single (ISO23B.rowsC_v3 HoTMP1.Prod.SlotB0552V1.c89_hs K5.S) (ISO23B.quartC_v3 HoTMP1.Prod.SlotB0552V1.c89_hs K5.S)
noncomputable def c89_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c89_pc
noncomputable def c89_h : List ℤ := HoTMP1.Prod.CertB0552V1.c89_h
noncomputable def c89_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c89_hs
noncomputable def c89_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c89_hs
theorem c89_box : c89_final.box = boxc 64 c89_pc c89_h := rfl
theorem c89_boxOK : M1LA.boxOK c89_pc c89_h = true := by decide +kernel
theorem c89_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c89_pc c89_h).mem ρ2 ρ3 s → c89_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c89_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c89_pc c89_h c89_boxOK
theorem c89_hH : ∀ c, 1 ≤ c → c ≤ 5 → c89_final.H c = some (rectD 64 (c89_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c89_hA2 : c89_final.A2 = rectOf 64 c89_A2D.1 c89_A2D.2.1 c89_A2D.2.2.1 c89_A2D.2.2.2.1 c89_A2D.2.2.2.2 := rfl
theorem c89_htyp : c89_final.typ = .none := rfl
theorem c89_hok : M1LA.factRecOK c89_pc c89_h c89_HD c89_A2D = true := by decide +kernel

noncomputable def c90_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c90_single (ISO23B.rowsC_v3 HoTMP1.Prod.SlotB0552V1.c90_hs K5.S) (ISO23B.quartC_v3 HoTMP1.Prod.SlotB0552V1.c90_hs K5.S)
noncomputable def c90_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c90_pc
noncomputable def c90_h : List ℤ := HoTMP1.Prod.CertB0552V1.c90_h
noncomputable def c90_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c90_hs
noncomputable def c90_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c90_hs
theorem c90_box : c90_final.box = boxc 64 c90_pc c90_h := rfl
theorem c90_boxOK : M1LA.boxOK c90_pc c90_h = true := by decide +kernel
theorem c90_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c90_pc c90_h).mem ρ2 ρ3 s → c90_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c90_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c90_pc c90_h c90_boxOK
theorem c90_hH : ∀ c, 1 ≤ c → c ≤ 5 → c90_final.H c = some (rectD 64 (c90_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c90_hA2 : c90_final.A2 = rectOf 64 c90_A2D.1 c90_A2D.2.1 c90_A2D.2.2.1 c90_A2D.2.2.2.1 c90_A2D.2.2.2.2 := rfl
theorem c90_htyp : c90_final.typ = .none := rfl
theorem c90_hok : M1LA.factRecOK c90_pc c90_h c90_HD c90_A2D = true := by decide +kernel

noncomputable def c91_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c91_single (ISO23B.rowsC_v3 HoTMP1.Prod.SlotB0552V1.c91_hs K5.S) (ISO23B.quartC_v3 HoTMP1.Prod.SlotB0552V1.c91_hs K5.S)
noncomputable def c91_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c91_pc
noncomputable def c91_h : List ℤ := HoTMP1.Prod.CertB0552V1.c91_h
noncomputable def c91_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c91_hs
noncomputable def c91_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c91_hs
theorem c91_box : c91_final.box = boxc 64 c91_pc c91_h := rfl
theorem c91_boxOK : M1LA.boxOK c91_pc c91_h = true := by decide +kernel
theorem c91_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c91_pc c91_h).mem ρ2 ρ3 s → c91_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c91_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c91_pc c91_h c91_boxOK
theorem c91_hH : ∀ c, 1 ≤ c → c ≤ 5 → c91_final.H c = some (rectD 64 (c91_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c91_hA2 : c91_final.A2 = rectOf 64 c91_A2D.1 c91_A2D.2.1 c91_A2D.2.2.1 c91_A2D.2.2.2.1 c91_A2D.2.2.2.2 := rfl
theorem c91_htyp : c91_final.typ = .none := rfl
theorem c91_hok : M1LA.factRecOK c91_pc c91_h c91_HD c91_A2D = true := by decide +kernel

noncomputable def c92_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c92_single (ISO23B.rowsC_v3 HoTMP1.Prod.SlotB0552V1.c92_hs K5.S) (ISO23B.quartC_v3 HoTMP1.Prod.SlotB0552V1.c92_hs K5.S)
noncomputable def c92_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c92_pc
noncomputable def c92_h : List ℤ := HoTMP1.Prod.CertB0552V1.c92_h
noncomputable def c92_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c92_hs
noncomputable def c92_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c92_hs
theorem c92_box : c92_final.box = boxc 64 c92_pc c92_h := rfl
theorem c92_boxOK : M1LA.boxOK c92_pc c92_h = true := by decide +kernel
theorem c92_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c92_pc c92_h).mem ρ2 ρ3 s → c92_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c92_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c92_pc c92_h c92_boxOK
theorem c92_hH : ∀ c, 1 ≤ c → c ≤ 5 → c92_final.H c = some (rectD 64 (c92_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c92_hA2 : c92_final.A2 = rectOf 64 c92_A2D.1 c92_A2D.2.1 c92_A2D.2.2.1 c92_A2D.2.2.2.1 c92_A2D.2.2.2.2 := rfl
theorem c92_htyp : c92_final.typ = .none := rfl
theorem c92_hok : M1LA.factRecOK c92_pc c92_h c92_HD c92_A2D = true := by decide +kernel

noncomputable def c93_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c93_single (ISO23B.rowsC_v3 HoTMP1.Prod.SlotB0552V1.c93_hs K5.S) (ISO23B.quartC_v3 HoTMP1.Prod.SlotB0552V1.c93_hs K5.S)
noncomputable def c93_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c93_pc
noncomputable def c93_h : List ℤ := HoTMP1.Prod.CertB0552V1.c93_h
noncomputable def c93_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c93_hs
noncomputable def c93_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c93_hs
theorem c93_box : c93_final.box = boxc 64 c93_pc c93_h := rfl
theorem c93_boxOK : M1LA.boxOK c93_pc c93_h = true := by decide +kernel
theorem c93_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c93_pc c93_h).mem ρ2 ρ3 s → c93_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c93_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c93_pc c93_h c93_boxOK
theorem c93_hH : ∀ c, 1 ≤ c → c ≤ 5 → c93_final.H c = some (rectD 64 (c93_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c93_hA2 : c93_final.A2 = rectOf 64 c93_A2D.1 c93_A2D.2.1 c93_A2D.2.2.1 c93_A2D.2.2.2.1 c93_A2D.2.2.2.2 := rfl
theorem c93_htyp : c93_final.typ = .none := rfl
theorem c93_hok : M1LA.factRecOK c93_pc c93_h c93_HD c93_A2D = true := by decide +kernel

noncomputable def c94_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c94_single (ISO23B.rowsC_v3 HoTMP1.Prod.SlotB0552V1.c94_hs K5.S) (ISO23B.quartC_v3 HoTMP1.Prod.SlotB0552V1.c94_hs K5.S)
noncomputable def c94_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c94_pc
noncomputable def c94_h : List ℤ := HoTMP1.Prod.CertB0552V1.c94_h
noncomputable def c94_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c94_hs
noncomputable def c94_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c94_hs
theorem c94_box : c94_final.box = boxc 64 c94_pc c94_h := rfl
theorem c94_boxOK : M1LA.boxOK c94_pc c94_h = true := by decide +kernel
theorem c94_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c94_pc c94_h).mem ρ2 ρ3 s → c94_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c94_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c94_pc c94_h c94_boxOK
theorem c94_hH : ∀ c, 1 ≤ c → c ≤ 5 → c94_final.H c = some (rectD 64 (c94_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c94_hA2 : c94_final.A2 = rectOf 64 c94_A2D.1 c94_A2D.2.1 c94_A2D.2.2.1 c94_A2D.2.2.2.1 c94_A2D.2.2.2.2 := rfl
theorem c94_htyp : c94_final.typ = .none := rfl
theorem c94_hok : M1LA.factRecOK c94_pc c94_h c94_HD c94_A2D = true := by decide +kernel

noncomputable def c95_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c95_single (ISO23B.rowsC_v3 HoTMP1.Prod.SlotB0552V1.c95_hs K5.S) (ISO23B.quartC_v3 HoTMP1.Prod.SlotB0552V1.c95_hs K5.S)
noncomputable def c95_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c95_pc
noncomputable def c95_h : List ℤ := HoTMP1.Prod.CertB0552V1.c95_h
noncomputable def c95_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c95_hs
noncomputable def c95_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c95_hs
theorem c95_box : c95_final.box = boxc 64 c95_pc c95_h := rfl
theorem c95_boxOK : M1LA.boxOK c95_pc c95_h = true := by decide +kernel
theorem c95_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c95_pc c95_h).mem ρ2 ρ3 s → c95_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c95_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c95_pc c95_h c95_boxOK
theorem c95_hH : ∀ c, 1 ≤ c → c ≤ 5 → c95_final.H c = some (rectD 64 (c95_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c95_hA2 : c95_final.A2 = rectOf 64 c95_A2D.1 c95_A2D.2.1 c95_A2D.2.2.1 c95_A2D.2.2.2.1 c95_A2D.2.2.2.2 := rfl
theorem c95_htyp : c95_final.typ = .none := rfl
theorem c95_hok : M1LA.factRecOK c95_pc c95_h c95_HD c95_A2D = true := by decide +kernel

noncomputable def c96_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c96_single (ISO23B.rowsC_v3 HoTMP1.Prod.SlotB0552V1.c96_hs K5.S) (ISO23B.quartC_v3 HoTMP1.Prod.SlotB0552V1.c96_hs K5.S)
noncomputable def c96_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c96_pc
noncomputable def c96_h : List ℤ := HoTMP1.Prod.CertB0552V1.c96_h
noncomputable def c96_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c96_hs
noncomputable def c96_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c96_hs
theorem c96_box : c96_final.box = boxc 64 c96_pc c96_h := rfl
theorem c96_boxOK : M1LA.boxOK c96_pc c96_h = true := by decide +kernel
theorem c96_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c96_pc c96_h).mem ρ2 ρ3 s → c96_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c96_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c96_pc c96_h c96_boxOK
theorem c96_hH : ∀ c, 1 ≤ c → c ≤ 5 → c96_final.H c = some (rectD 64 (c96_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c96_hA2 : c96_final.A2 = rectOf 64 c96_A2D.1 c96_A2D.2.1 c96_A2D.2.2.1 c96_A2D.2.2.2.1 c96_A2D.2.2.2.2 := rfl
theorem c96_htyp : c96_final.typ = .none := rfl
theorem c96_hok : M1LA.factRecOK c96_pc c96_h c96_HD c96_A2D = true := by decide +kernel

noncomputable def c97_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c97_single (ISO23B.rowsC_v3 HoTMP1.Prod.SlotB0552V1.c97_hs K5.S) (ISO23B.quartC_v3 HoTMP1.Prod.SlotB0552V1.c97_hs K5.S)
noncomputable def c97_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c97_pc
noncomputable def c97_h : List ℤ := HoTMP1.Prod.CertB0552V1.c97_h
noncomputable def c97_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c97_hs
noncomputable def c97_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c97_hs
theorem c97_box : c97_final.box = boxc 64 c97_pc c97_h := rfl
theorem c97_boxOK : M1LA.boxOK c97_pc c97_h = true := by decide +kernel
theorem c97_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c97_pc c97_h).mem ρ2 ρ3 s → c97_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c97_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c97_pc c97_h c97_boxOK
theorem c97_hH : ∀ c, 1 ≤ c → c ≤ 5 → c97_final.H c = some (rectD 64 (c97_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c97_hA2 : c97_final.A2 = rectOf 64 c97_A2D.1 c97_A2D.2.1 c97_A2D.2.2.1 c97_A2D.2.2.2.1 c97_A2D.2.2.2.2 := rfl
theorem c97_htyp : c97_final.typ = .none := rfl
theorem c97_hok : M1LA.factRecOK c97_pc c97_h c97_HD c97_A2D = true := by decide +kernel

noncomputable def c98_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c98_single (ISO23B.rowsC_v3 HoTMP1.Prod.SlotB0552V1.c98_hs K5.S) (ISO23B.quartC_v3 HoTMP1.Prod.SlotB0552V1.c98_hs K5.S)
noncomputable def c98_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c98_pc
noncomputable def c98_h : List ℤ := HoTMP1.Prod.CertB0552V1.c98_h
noncomputable def c98_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c98_hs
noncomputable def c98_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c98_hs
theorem c98_box : c98_final.box = boxc 64 c98_pc c98_h := rfl
theorem c98_boxOK : M1LA.boxOK c98_pc c98_h = true := by decide +kernel
theorem c98_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c98_pc c98_h).mem ρ2 ρ3 s → c98_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c98_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c98_pc c98_h c98_boxOK
theorem c98_hH : ∀ c, 1 ≤ c → c ≤ 5 → c98_final.H c = some (rectD 64 (c98_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c98_hA2 : c98_final.A2 = rectOf 64 c98_A2D.1 c98_A2D.2.1 c98_A2D.2.2.1 c98_A2D.2.2.2.1 c98_A2D.2.2.2.2 := rfl
theorem c98_htyp : c98_final.typ = .none := rfl
theorem c98_hok : M1LA.factRecOK c98_pc c98_h c98_HD c98_A2D = true := by decide +kernel

noncomputable def c99_final : MixHoTM.Cell.SingleCert C1PL.Cls.mix1 :=
  HoTMP1.Prod.SlotB0552V1.c99_single (ISO23B.rowsC_v3 HoTMP1.Prod.SlotB0552V1.c99_hs K5.S) (ISO23B.quartC_v3 HoTMP1.Prod.SlotB0552V1.c99_hs K5.S)
noncomputable def c99_pc : List ℤ := HoTMP1.Prod.CertB0552V1.c99_pc
noncomputable def c99_h : List ℤ := HoTMP1.Prod.CertB0552V1.c99_h
noncomputable def c99_HD : List HullD := hdOf HoTMP1.Prod.SlotB0552V1.c99_hs
noncomputable def c99_A2D : ℤ × ℤ × ℕ × ℕ × ℕ := a2dOf HoTMP1.Prod.SlotB0552V1.c99_hs
theorem c99_box : c99_final.box = boxc 64 c99_pc c99_h := rfl
theorem c99_boxOK : M1LA.boxOK c99_pc c99_h = true := by decide +kernel
theorem c99_hbox : ∀ ρ2 ρ3 s : ℝ, 0 < s → (M1LA.boxOfPH c99_pc c99_h).mem ρ2 ρ3 s → c99_final.box ρ2 ρ3 (s ^ 3) := by
  rw [c99_box]
  exact HoTMP1.FinBoxV1.hbox_boxc c99_pc c99_h c99_boxOK
theorem c99_hH : ∀ c, 1 ≤ c → c ≤ 5 → c99_final.H c = some (rectD 64 (c99_HD.getD (c - 1) (0, 0, 0, 0, 0, 0))) := by
  intro c h1 h5
  match c, h1, h5 with
  | 0, h1, _ => exact absurd h1 (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | n + 6, _, h5 => exact absurd h5 (by omega)
theorem c99_hA2 : c99_final.A2 = rectOf 64 c99_A2D.1 c99_A2D.2.1 c99_A2D.2.2.1 c99_A2D.2.2.2.1 c99_A2D.2.2.2.2 := rfl
theorem c99_htyp : c99_final.typ = .none := rfl
theorem c99_hok : M1LA.factRecOK c99_pc c99_h c99_HD c99_A2D = true := by decide +kernel

end HoTMP1.Prod.FinB0552V1

#print axioms HoTMP1.Prod.FinB0552V1.c0_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c1_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c2_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c3_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c4_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c5_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c6_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c7_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c8_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c9_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c10_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c11_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c12_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c13_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c14_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c15_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c16_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c17_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c18_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c19_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c20_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c21_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c22_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c23_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c24_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c25_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c26_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c27_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c28_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c29_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c30_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c31_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c32_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c33_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c34_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c35_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c36_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c37_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c38_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c39_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c40_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c41_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c42_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c43_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c44_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c45_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c46_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c47_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c48_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c49_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c50_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c51_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c52_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c53_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c54_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c55_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c56_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c57_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c58_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c59_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c60_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c61_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c62_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c63_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c64_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c65_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c66_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c67_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c68_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c69_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c70_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c71_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c72_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c73_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c74_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c75_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c76_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c77_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c78_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c79_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c80_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c81_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c82_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c83_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c84_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c85_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c86_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c87_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c88_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c89_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c90_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c91_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c92_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c93_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c94_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c95_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c96_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c97_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c98_hbox
#print axioms HoTMP1.Prod.FinB0552V1.c99_hbox

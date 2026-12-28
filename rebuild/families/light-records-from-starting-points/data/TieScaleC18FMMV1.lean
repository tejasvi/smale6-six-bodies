import NPRL1.ScaleFamV1
import GBC146C1.NPAK.Kinds3C18F

set_option autoImplicit false
set_option maxHeartbeats 4000000


namespace NPRLC8.PSC.C18FMMF

open HA1.GK L8B.F1.Iv CHTail.LC D3Mult.D3Inst CHTail.URoot D3TH2.Fibre2 CHTail.GK HRA1.RA NPAL1.RA NPAL1.RAS NPAL1.SM NPAL1.RAG CHTail.Twin HAL1.LP1 HAL1.LP1.CECOR
open GBC146C1.NPAK (cpI_ne cmI_ne gC18K1J4_0 gC18K1J4_1 gC18K1J4_2 gC18K2J4_0 gC18K2J4_1 gC18K2J4_2 gC18K3J4_0 gC18K3J4_1 gC18K3J4_2 gC18K6J4_0 gC18K6J4_1 gC18K6J4_2)
open NPRL1.PSC

noncomputable section

def zF (d2 d3 : ℝ) (a : Fin 10) (P : Nat → ℝ) : ℂ → ℂ → D3Sol → Nat → ℂ :=
  match a.val with
  | 0 => fun u2 u3 X => GBC146C1.NPAKC18F.fromPFcP d2 d3 (iot 6 3 P) u2 u3 X
  | 1 => fun u2 u3 X => GBC146C1.NPAKC18F.fromPFcM d2 d3 (iot 6 3 P) u2 u3 X
  | 2 => fun u2 u3 X => GBC146C1.NPAKC18F.fromPFf d2 d3 (iot 6 3 P) u2 u3 X
  | 3 => fun u2 u3 X => GBC146C1.NPAKC18F.fromPFaPP d2 d3 (iot 3 3 P) u2 u3 X
  | 4 => fun u2 u3 X => GBC146C1.NPAKC18F.fromPFaTMM d2 d3 (iot 3 3 P) u2 u3 X
  | 5 => fun u2 u3 X => GBC146C1.NPAKC18F.fromPFdP d2 d3 (iot 2 3 P) u2 u3 X
  | 6 => fun u2 u3 X => GBC146C1.NPAKC18F.fromPFdM d2 d3 (iot 2 3 P) u2 u3 X
  | 7 => fun u2 u3 X => GBC146C1.NPAKC18F.fromPFbPP d2 d3 (iot 1 3 P) u2 u3 X
  | 8 => fun u2 u3 X => GBC146C1.NPAKC18F.fromPFbTMM d2 d3 (iot 1 3 P) u2 u3 X
  | _ => fun u2 u3 X => GBC146C1.NPAKC18F.fromPFe d2 d3 (iot 6 3 P) u2 u3 X

theorem sl_0_2 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFcP d2 d3 (iot 6 3 P) u2 u3 X 2 = ((mono 18 18 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFaPP d2 d3 (iot 3 3 P) u2 u3 X 2 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFcP, GBC146C1.NPAKC18F.fromPFaPP, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

theorem sl_0_3 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFcP d2 d3 (iot 6 3 P) u2 u3 X 3 = ((mono 0 0 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFcP d2 d3 (iot 6 3 P) u2 u3 X 3 := by
  simp only [mono, pow_zero, mul_one, Complex.ofReal_one, one_mul]

theorem sl_0_4 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFcP d2 d3 (iot 6 3 P) u2 u3 X 4 = ((mono 54 30 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFf d2 d3 (iot 6 3 P) u2 u3 X 4 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFcP, GBC146C1.NPAKC18F.fromPFf, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

theorem sl_0_5 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFcP d2 d3 (iot 6 3 P) u2 u3 X 5 = ((mono 12 12 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFe d2 d3 (iot 6 3 P) u2 u3 X 5 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFcP, GBC146C1.NPAKC18F.fromPFe, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

theorem sl_0_6 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFcP d2 d3 (iot 6 3 P) u2 u3 X 6 = ((mono 48 24 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFf d2 d3 (iot 6 3 P) u2 u3 X 6 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFcP, GBC146C1.NPAKC18F.fromPFf, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

theorem sl_1_2 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFcM d2 d3 (iot 6 3 P) u2 u3 X 2 = ((mono 36 18 6 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFaTMM d2 d3 (iot 3 3 P) u2 u3 X 2 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFcM, GBC146C1.NPAKC18F.fromPFaTMM, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

theorem sl_1_3 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFcM d2 d3 (iot 6 3 P) u2 u3 X 3 = ((mono 0 0 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFcP d2 d3 (iot 6 3 P) u2 u3 X 3 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFcM, GBC146C1.NPAKC18F.fromPFcP, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

theorem sl_1_4 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFcM d2 d3 (iot 6 3 P) u2 u3 X 4 = ((mono 54 30 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFf d2 d3 (iot 6 3 P) u2 u3 X 4 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFcM, GBC146C1.NPAKC18F.fromPFf, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

theorem sl_1_5 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFcM d2 d3 (iot 6 3 P) u2 u3 X 5 = ((mono 12 12 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFe d2 d3 (iot 6 3 P) u2 u3 X 5 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFcM, GBC146C1.NPAKC18F.fromPFe, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

theorem sl_1_6 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFcM d2 d3 (iot 6 3 P) u2 u3 X 6 = ((mono 48 24 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFf d2 d3 (iot 6 3 P) u2 u3 X 6 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFcM, GBC146C1.NPAKC18F.fromPFf, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

theorem sl_2_2 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFf d2 d3 (iot 6 3 P) u2 u3 X 2 = ((mono 0 0 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFf d2 d3 (iot 6 3 P) u2 u3 X 2 := by
  simp only [mono, pow_zero, mul_one, Complex.ofReal_one, one_mul]

theorem sl_2_3 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFf d2 d3 (iot 6 3 P) u2 u3 X 3 = ((mono 6 6 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFe d2 d3 (iot 6 3 P) u2 u3 X 3 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFf, GBC146C1.NPAKC18F.fromPFe, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

theorem sl_2_4 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFf d2 d3 (iot 6 3 P) u2 u3 X 4 = ((mono 0 0 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFf d2 d3 (iot 6 3 P) u2 u3 X 4 := by
  simp only [mono, pow_zero, mul_one, Complex.ofReal_one, one_mul]

theorem sl_2_5 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFf d2 d3 (iot 6 3 P) u2 u3 X 5 = ((mono 6 6 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFe d2 d3 (iot 6 3 P) u2 u3 X 5 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFf, GBC146C1.NPAKC18F.fromPFe, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

theorem sl_2_6 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFf d2 d3 (iot 6 3 P) u2 u3 X 6 = ((mono 0 0 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFf d2 d3 (iot 6 3 P) u2 u3 X 6 := by
  simp only [mono, pow_zero, mul_one, Complex.ofReal_one, one_mul]

theorem sl_3_2 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFaPP d2 d3 (iot 3 3 P) u2 u3 X 2 = ((mono 0 0 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFaPP d2 d3 (iot 3 3 P) u2 u3 X 2 := by
  simp only [mono, pow_zero, mul_one, Complex.ofReal_one, one_mul]

theorem sl_3_3 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFaPP d2 d3 (iot 3 3 P) u2 u3 X 3 = ((mono 28 12 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFbPP d2 d3 (iot 1 3 P) u2 u3 X 3 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFaPP, GBC146C1.NPAKC18F.fromPFbPP, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

theorem sl_3_4 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFaPP d2 d3 (iot 3 3 P) u2 u3 X 4 = ((mono 63 39 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFf d2 d3 (iot 6 3 P) u2 u3 X 4 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFaPP, GBC146C1.NPAKC18F.fromPFf, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

theorem sl_3_5 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFaPP d2 d3 (iot 3 3 P) u2 u3 X 5 = ((mono 21 21 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFe d2 d3 (iot 6 3 P) u2 u3 X 5 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFaPP, GBC146C1.NPAKC18F.fromPFe, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

theorem sl_3_6 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFaPP d2 d3 (iot 3 3 P) u2 u3 X 6 = ((mono 57 33 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFf d2 d3 (iot 6 3 P) u2 u3 X 6 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFaPP, GBC146C1.NPAKC18F.fromPFf, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

theorem sl_4_2 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFaTMM d2 d3 (iot 3 3 P) u2 u3 X 2 = ((mono 0 0 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFaTMM d2 d3 (iot 3 3 P) u2 u3 X 2 := by
  simp only [mono, pow_zero, mul_one, Complex.ofReal_one, one_mul]

theorem sl_4_3 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFaTMM d2 d3 (iot 3 3 P) u2 u3 X 3 = ((mono 28 12 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFbTMM d2 d3 (iot 1 3 P) u2 u3 X 3 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFaTMM, GBC146C1.NPAKC18F.fromPFbTMM, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

theorem sl_4_4 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFaTMM d2 d3 (iot 3 3 P) u2 u3 X 4 = ((mono 72 39 3 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFf d2 d3 (iot 6 3 P) u2 u3 X 4 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFaTMM, GBC146C1.NPAKC18F.fromPFf, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

theorem sl_4_5 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFaTMM d2 d3 (iot 3 3 P) u2 u3 X 5 = ((mono 30 21 3 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFe d2 d3 (iot 6 3 P) u2 u3 X 5 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFaTMM, GBC146C1.NPAKC18F.fromPFe, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

theorem sl_4_6 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFaTMM d2 d3 (iot 3 3 P) u2 u3 X 6 = ((mono 66 33 3 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFf d2 d3 (iot 6 3 P) u2 u3 X 6 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFaTMM, GBC146C1.NPAKC18F.fromPFf, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

theorem sl_5_2 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFdP d2 d3 (iot 2 3 P) u2 u3 X 2 = ((mono 0 0 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFdP d2 d3 (iot 2 3 P) u2 u3 X 2 := by
  simp only [mono, pow_zero, mul_one, Complex.ofReal_one, one_mul]

theorem sl_5_3 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFdP d2 d3 (iot 2 3 P) u2 u3 X 3 = ((mono 18 18 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFbPP d2 d3 (iot 1 3 P) u2 u3 X 3 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFdP, GBC146C1.NPAKC18F.fromPFbPP, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

theorem sl_5_4 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFdP d2 d3 (iot 2 3 P) u2 u3 X 4 = ((mono 48 24 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFf d2 d3 (iot 6 3 P) u2 u3 X 4 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFdP, GBC146C1.NPAKC18F.fromPFf, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

theorem sl_5_5 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFdP d2 d3 (iot 2 3 P) u2 u3 X 5 = ((mono 26 18 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFe d2 d3 (iot 6 3 P) u2 u3 X 5 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFdP, GBC146C1.NPAKC18F.fromPFe, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

theorem sl_5_6 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFdP d2 d3 (iot 2 3 P) u2 u3 X 6 = ((mono 48 24 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFf d2 d3 (iot 6 3 P) u2 u3 X 6 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFdP, GBC146C1.NPAKC18F.fromPFf, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

theorem sl_6_2 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFdM d2 d3 (iot 2 3 P) u2 u3 X 2 = ((mono 0 0 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFdP d2 d3 (iot 2 3 P) u2 u3 X 2 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFdM, GBC146C1.NPAKC18F.fromPFdP, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

theorem sl_6_3 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFdM d2 d3 (iot 2 3 P) u2 u3 X 3 = ((mono 36 18 6 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFbTMM d2 d3 (iot 1 3 P) u2 u3 X 3 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFdM, GBC146C1.NPAKC18F.fromPFbTMM, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

theorem sl_6_4 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFdM d2 d3 (iot 2 3 P) u2 u3 X 4 = ((mono 48 24 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFf d2 d3 (iot 6 3 P) u2 u3 X 4 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFdM, GBC146C1.NPAKC18F.fromPFf, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

theorem sl_6_5 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFdM d2 d3 (iot 2 3 P) u2 u3 X 5 = ((mono 26 18 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFe d2 d3 (iot 6 3 P) u2 u3 X 5 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFdM, GBC146C1.NPAKC18F.fromPFe, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

theorem sl_6_6 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFdM d2 d3 (iot 2 3 P) u2 u3 X 6 = ((mono 48 24 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFf d2 d3 (iot 6 3 P) u2 u3 X 6 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFdM, GBC146C1.NPAKC18F.fromPFf, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

theorem sl_7_2 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFbPP d2 d3 (iot 1 3 P) u2 u3 X 2 = ((mono 12 12 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFaPP d2 d3 (iot 3 3 P) u2 u3 X 2 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFbPP, GBC146C1.NPAKC18F.fromPFaPP, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

theorem sl_7_3 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFbPP d2 d3 (iot 1 3 P) u2 u3 X 3 = ((mono 0 0 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFbPP d2 d3 (iot 1 3 P) u2 u3 X 3 := by
  simp only [mono, pow_zero, mul_one, Complex.ofReal_one, one_mul]

theorem sl_7_4 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFbPP d2 d3 (iot 1 3 P) u2 u3 X 4 = ((mono 57 33 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFf d2 d3 (iot 6 3 P) u2 u3 X 4 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFbPP, GBC146C1.NPAKC18F.fromPFf, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

theorem sl_7_5 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFbPP d2 d3 (iot 1 3 P) u2 u3 X 5 = ((mono 35 27 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFe d2 d3 (iot 6 3 P) u2 u3 X 5 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFbPP, GBC146C1.NPAKC18F.fromPFe, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

theorem sl_7_6 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFbPP d2 d3 (iot 1 3 P) u2 u3 X 6 = ((mono 57 33 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFf d2 d3 (iot 6 3 P) u2 u3 X 6 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFbPP, GBC146C1.NPAKC18F.fromPFf, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

theorem sl_8_2 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFbTMM d2 d3 (iot 1 3 P) u2 u3 X 2 = ((mono 12 12 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFaTMM d2 d3 (iot 3 3 P) u2 u3 X 2 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFbTMM, GBC146C1.NPAKC18F.fromPFaTMM, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

theorem sl_8_3 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFbTMM d2 d3 (iot 1 3 P) u2 u3 X 3 = ((mono 0 0 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFbTMM d2 d3 (iot 1 3 P) u2 u3 X 3 := by
  simp only [mono, pow_zero, mul_one, Complex.ofReal_one, one_mul]

theorem sl_8_4 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFbTMM d2 d3 (iot 1 3 P) u2 u3 X 4 = ((mono 66 33 3 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFf d2 d3 (iot 6 3 P) u2 u3 X 4 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFbTMM, GBC146C1.NPAKC18F.fromPFf, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

theorem sl_8_5 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFbTMM d2 d3 (iot 1 3 P) u2 u3 X 5 = ((mono 44 27 3 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFe d2 d3 (iot 6 3 P) u2 u3 X 5 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFbTMM, GBC146C1.NPAKC18F.fromPFe, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

theorem sl_8_6 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFbTMM d2 d3 (iot 1 3 P) u2 u3 X 6 = ((mono 66 33 3 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFf d2 d3 (iot 6 3 P) u2 u3 X 6 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFbTMM, GBC146C1.NPAKC18F.fromPFf, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

theorem sl_9_2 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFe d2 d3 (iot 6 3 P) u2 u3 X 2 = ((mono 42 18 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFf d2 d3 (iot 6 3 P) u2 u3 X 2 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFe, GBC146C1.NPAKC18F.fromPFf, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

theorem sl_9_3 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFe d2 d3 (iot 6 3 P) u2 u3 X 3 = ((mono 0 0 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFe d2 d3 (iot 6 3 P) u2 u3 X 3 := by
  simp only [mono, pow_zero, mul_one, Complex.ofReal_one, one_mul]

theorem sl_9_4 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFe d2 d3 (iot 6 3 P) u2 u3 X 4 = ((mono 42 18 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFf d2 d3 (iot 6 3 P) u2 u3 X 4 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFe, GBC146C1.NPAKC18F.fromPFf, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

theorem sl_9_5 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFe d2 d3 (iot 6 3 P) u2 u3 X 5 = ((mono 0 0 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFe d2 d3 (iot 6 3 P) u2 u3 X 5 := by
  simp only [mono, pow_zero, mul_one, Complex.ofReal_one, one_mul]

theorem sl_9_6 (d2 d3 : ℝ) (P : Nat → ℝ) (h0 : 0 < P 0) (h1 : 0 < P 1) (h2 : 0 < P 2) (u2 u3 : ℂ) (X : D3Sol) :
    GBC146C1.NPAKC18F.fromPFe d2 d3 (iot 6 3 P) u2 u3 X 6 = ((mono 36 12 0 P : ℝ) : ℂ) * GBC146C1.NPAKC18F.fromPFf d2 d3 (iot 6 3 P) u2 u3 X 6 := by
  have hp0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hp1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
  have hp2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
  have hAp : ((P 2 : ℂ) ^ 3 + Complex.I) ≠ 0 := by
    have h := cpI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  have hAm : ((P 2 : ℂ) ^ 3 - Complex.I) ≠ 0 := by
    have h := cmI_ne (P 2 ^ 3)
    push_cast at h
    exact h
  simp only [mono, GBC146C1.NPAKC18F.fromPFe, GBC146C1.NPAKC18F.fromPFf, v7, projCL_0, gC18K1J4_0, gC18K1J4_1, gC18K1J4_2, gC18K2J4_0, gC18K2J4_1, gC18K2J4_2, gC18K3J4_0, gC18K3J4_1, gC18K3J4_2, gC18K6J4_0, gC18K6J4_1, gC18K6J4_2, iot_0, iot_1, iot_2]
  all_goals (try push_cast)
  all_goals (try field_simp)
  all_goals (try ring_nf)

def exF : List (Nat × Nat × Nat) := [(0, 0, 0), (54, 30, 0), (6, 6, 0), (48, 24, 0), (18, 18, 0), (9, 9, 0), (18, 9, 3), (14, 6, 0), (3, 3, 0), (23, 15, 0), (12, 3, 3), (32, 15, 3), (12, 12, 0), (36, 18, 6), (24, 6, 6), (63, 39, 0), (15, 15, 0), (57, 33, 0), (72, 39, 3), (24, 15, 3), (66, 33, 3), (20, 12, 0), (29, 21, 0), (38, 21, 3), (42, 18, 0), (36, 12, 0), (9, 0, 3), (28, 12, 0), (23, 6, 3), (21, 21, 0), (4, 3, 3), (8, 6, 6), (15, 6, 3), (30, 21, 3), (26, 18, 0), (35, 27, 0), (44, 27, 3)]

def tieSF (M0 M1 : Nat → Int) : Fin 10 → Fin 10 → List TieS := fun a b =>
  match a.val, b.val with
  | 0, 1 => [⟨3, 3, M0 0, M1 0, false⟩, ⟨4, 4, M0 0, M1 0, false⟩, ⟨5, 5, M0 0, M1 0, false⟩, ⟨6, 6, M0 0, M1 0, false⟩]
  | 0, 2 => [⟨4, 4, M0 1, M1 1, false⟩, ⟨5, 5, M0 2, M1 2, false⟩, ⟨6, 6, M0 3, M1 3, false⟩]
  | 0, 3 => [⟨2, 2, M0 4, M1 4, false⟩, ⟨4, 4, M0 5, M1 5, true⟩, ⟨5, 5, M0 5, M1 5, true⟩, ⟨6, 6, M0 5, M1 5, true⟩]
  | 0, 4 => [⟨4, 4, M0 6, M1 6, true⟩, ⟨5, 5, M0 6, M1 6, true⟩, ⟨6, 6, M0 6, M1 6, true⟩]
  | 0, 5 => [⟨4, 4, M0 2, M1 2, false⟩, ⟨5, 5, M0 7, M1 7, true⟩, ⟨6, 6, M0 0, M1 0, false⟩]
  | 0, 6 => [⟨4, 4, M0 2, M1 2, false⟩, ⟨5, 5, M0 7, M1 7, true⟩, ⟨6, 6, M0 0, M1 0, false⟩]
  | 0, 7 => [⟨2, 2, M0 2, M1 2, false⟩, ⟨4, 4, M0 8, M1 8, true⟩, ⟨5, 5, M0 9, M1 9, true⟩, ⟨6, 6, M0 5, M1 5, true⟩]
  | 0, 8 => [⟨4, 4, M0 10, M1 10, true⟩, ⟨5, 5, M0 11, M1 11, true⟩, ⟨6, 6, M0 6, M1 6, true⟩]
  | 0, 9 => [⟨4, 4, M0 12, M1 12, false⟩, ⟨5, 5, M0 12, M1 12, false⟩, ⟨6, 6, M0 12, M1 12, false⟩]
  | 1, 0 => [⟨3, 3, M0 0, M1 0, false⟩, ⟨4, 4, M0 0, M1 0, false⟩, ⟨5, 5, M0 0, M1 0, false⟩, ⟨6, 6, M0 0, M1 0, false⟩]
  | 1, 2 => [⟨4, 4, M0 1, M1 1, false⟩, ⟨5, 5, M0 2, M1 2, false⟩, ⟨6, 6, M0 3, M1 3, false⟩]
  | 1, 3 => [⟨4, 4, M0 5, M1 5, true⟩, ⟨5, 5, M0 5, M1 5, true⟩, ⟨6, 6, M0 5, M1 5, true⟩]
  | 1, 4 => [⟨2, 2, M0 13, M1 13, false⟩, ⟨4, 4, M0 6, M1 6, true⟩, ⟨5, 5, M0 6, M1 6, true⟩, ⟨6, 6, M0 6, M1 6, true⟩]
  | 1, 5 => [⟨4, 4, M0 2, M1 2, false⟩, ⟨5, 5, M0 7, M1 7, true⟩, ⟨6, 6, M0 0, M1 0, false⟩]
  | 1, 6 => [⟨4, 4, M0 2, M1 2, false⟩, ⟨5, 5, M0 7, M1 7, true⟩, ⟨6, 6, M0 0, M1 0, false⟩]
  | 1, 7 => [⟨4, 4, M0 8, M1 8, true⟩, ⟨5, 5, M0 9, M1 9, true⟩, ⟨6, 6, M0 5, M1 5, true⟩]
  | 1, 8 => [⟨2, 2, M0 14, M1 14, false⟩, ⟨4, 4, M0 10, M1 10, true⟩, ⟨5, 5, M0 11, M1 11, true⟩, ⟨6, 6, M0 6, M1 6, true⟩]
  | 1, 9 => [⟨4, 4, M0 12, M1 12, false⟩, ⟨5, 5, M0 12, M1 12, false⟩, ⟨6, 6, M0 12, M1 12, false⟩]
  | 2, 0 => [⟨4, 4, M0 1, M1 1, true⟩, ⟨5, 5, M0 2, M1 2, true⟩, ⟨6, 6, M0 3, M1 3, true⟩]
  | 2, 1 => [⟨4, 4, M0 1, M1 1, true⟩, ⟨5, 5, M0 2, M1 2, true⟩, ⟨6, 6, M0 3, M1 3, true⟩]
  | 2, 3 => [⟨4, 4, M0 15, M1 15, true⟩, ⟨5, 5, M0 16, M1 16, true⟩, ⟨6, 6, M0 17, M1 17, true⟩]
  | 2, 4 => [⟨4, 4, M0 18, M1 18, true⟩, ⟨5, 5, M0 19, M1 19, true⟩, ⟨6, 6, M0 20, M1 20, true⟩]
  | 2, 5 => [⟨4, 4, M0 3, M1 3, true⟩, ⟨5, 5, M0 21, M1 21, true⟩, ⟨6, 6, M0 3, M1 3, true⟩]
  | 2, 6 => [⟨4, 4, M0 3, M1 3, true⟩, ⟨5, 5, M0 21, M1 21, true⟩, ⟨6, 6, M0 3, M1 3, true⟩]
  | 2, 7 => [⟨4, 4, M0 17, M1 17, true⟩, ⟨5, 5, M0 22, M1 22, true⟩, ⟨6, 6, M0 17, M1 17, true⟩]
  | 2, 8 => [⟨4, 4, M0 20, M1 20, true⟩, ⟨5, 5, M0 23, M1 23, true⟩, ⟨6, 6, M0 20, M1 20, true⟩]
  | 2, 9 => [⟨2, 2, M0 24, M1 24, true⟩, ⟨3, 3, M0 2, M1 2, false⟩, ⟨4, 4, M0 24, M1 24, true⟩, ⟨5, 5, M0 2, M1 2, false⟩, ⟨6, 6, M0 25, M1 25, true⟩]
  | 3, 0 => [⟨2, 2, M0 4, M1 4, true⟩, ⟨4, 4, M0 5, M1 5, false⟩, ⟨5, 5, M0 5, M1 5, false⟩, ⟨6, 6, M0 5, M1 5, false⟩]
  | 3, 1 => [⟨4, 4, M0 5, M1 5, false⟩, ⟨5, 5, M0 5, M1 5, false⟩, ⟨6, 6, M0 5, M1 5, false⟩]
  | 3, 2 => [⟨4, 4, M0 15, M1 15, false⟩, ⟨5, 5, M0 16, M1 16, false⟩, ⟨6, 6, M0 17, M1 17, false⟩]
  | 3, 4 => [⟨4, 4, M0 26, M1 26, true⟩, ⟨5, 5, M0 26, M1 26, true⟩, ⟨6, 6, M0 26, M1 26, true⟩]
  | 3, 5 => [⟨4, 4, M0 16, M1 16, false⟩, ⟨6, 6, M0 5, M1 5, false⟩]
  | 3, 6 => [⟨4, 4, M0 16, M1 16, false⟩, ⟨6, 6, M0 5, M1 5, false⟩]
  | 3, 7 => [⟨2, 2, M0 12, M1 12, true⟩, ⟨3, 3, M0 27, M1 27, false⟩, ⟨4, 4, M0 2, M1 2, false⟩, ⟨5, 5, M0 7, M1 7, true⟩, ⟨6, 6, M0 0, M1 0, false⟩]
  | 3, 8 => [⟨5, 5, M0 28, M1 28, true⟩, ⟨6, 6, M0 26, M1 26, true⟩]
  | 3, 9 => [⟨4, 4, M0 29, M1 29, false⟩, ⟨5, 5, M0 29, M1 29, false⟩, ⟨6, 6, M0 29, M1 29, false⟩]
  | 4, 0 => [⟨4, 4, M0 6, M1 6, false⟩, ⟨5, 5, M0 6, M1 6, false⟩, ⟨6, 6, M0 6, M1 6, false⟩]
  | 4, 1 => [⟨2, 2, M0 13, M1 13, true⟩, ⟨4, 4, M0 6, M1 6, false⟩, ⟨5, 5, M0 6, M1 6, false⟩, ⟨6, 6, M0 6, M1 6, false⟩]
  | 4, 2 => [⟨4, 4, M0 18, M1 18, false⟩, ⟨5, 5, M0 19, M1 19, false⟩, ⟨6, 6, M0 20, M1 20, false⟩]
  | 4, 3 => [⟨4, 4, M0 26, M1 26, false⟩, ⟨5, 5, M0 26, M1 26, false⟩, ⟨6, 6, M0 26, M1 26, false⟩]
  | 4, 5 => [⟨4, 4, M0 19, M1 19, false⟩, ⟨5, 5, M0 30, M1 30, false⟩, ⟨6, 6, M0 6, M1 6, false⟩]
  | 4, 6 => [⟨3, 3, M0 31, M1 31, true⟩, ⟨4, 4, M0 19, M1 19, false⟩, ⟨5, 5, M0 30, M1 30, false⟩, ⟨6, 6, M0 6, M1 6, false⟩]
  | 4, 7 => [⟨4, 4, M0 32, M1 32, false⟩, ⟨6, 6, M0 26, M1 26, false⟩]
  | 4, 8 => [⟨2, 2, M0 12, M1 12, true⟩, ⟨3, 3, M0 27, M1 27, false⟩, ⟨4, 4, M0 2, M1 2, false⟩, ⟨5, 5, M0 7, M1 7, true⟩, ⟨6, 6, M0 0, M1 0, false⟩]
  | 4, 9 => [⟨4, 4, M0 33, M1 33, false⟩, ⟨5, 5, M0 33, M1 33, false⟩, ⟨6, 6, M0 33, M1 33, false⟩]
  | 5, 0 => [⟨4, 4, M0 2, M1 2, true⟩, ⟨5, 5, M0 7, M1 7, false⟩, ⟨6, 6, M0 0, M1 0, false⟩]
  | 5, 1 => [⟨4, 4, M0 2, M1 2, true⟩, ⟨5, 5, M0 7, M1 7, false⟩, ⟨6, 6, M0 0, M1 0, false⟩]
  | 5, 2 => [⟨4, 4, M0 3, M1 3, false⟩, ⟨5, 5, M0 21, M1 21, false⟩, ⟨6, 6, M0 3, M1 3, false⟩]
  | 5, 3 => [⟨4, 4, M0 16, M1 16, true⟩, ⟨6, 6, M0 5, M1 5, true⟩]
  | 5, 4 => [⟨4, 4, M0 19, M1 19, true⟩, ⟨5, 5, M0 30, M1 30, true⟩, ⟨6, 6, M0 6, M1 6, true⟩]
  | 5, 6 => [⟨2, 2, M0 0, M1 0, false⟩, ⟨4, 4, M0 0, M1 0, false⟩, ⟨5, 5, M0 0, M1 0, false⟩, ⟨6, 6, M0 0, M1 0, false⟩]
  | 5, 7 => [⟨3, 3, M0 4, M1 4, false⟩, ⟨4, 4, M0 5, M1 5, true⟩, ⟨5, 5, M0 5, M1 5, true⟩, ⟨6, 6, M0 5, M1 5, true⟩]
  | 5, 8 => [⟨4, 4, M0 6, M1 6, true⟩, ⟨5, 5, M0 6, M1 6, true⟩, ⟨6, 6, M0 6, M1 6, true⟩]
  | 5, 9 => [⟨4, 4, M0 2, M1 2, false⟩, ⟨5, 5, M0 34, M1 34, false⟩, ⟨6, 6, M0 12, M1 12, false⟩]
  | 6, 0 => [⟨4, 4, M0 2, M1 2, true⟩, ⟨5, 5, M0 7, M1 7, false⟩, ⟨6, 6, M0 0, M1 0, false⟩]
  | 6, 1 => [⟨4, 4, M0 2, M1 2, true⟩, ⟨5, 5, M0 7, M1 7, false⟩, ⟨6, 6, M0 0, M1 0, false⟩]
  | 6, 2 => [⟨4, 4, M0 3, M1 3, false⟩, ⟨5, 5, M0 21, M1 21, false⟩, ⟨6, 6, M0 3, M1 3, false⟩]
  | 6, 3 => [⟨4, 4, M0 16, M1 16, true⟩, ⟨6, 6, M0 5, M1 5, true⟩]
  | 6, 4 => [⟨3, 3, M0 31, M1 31, false⟩, ⟨4, 4, M0 19, M1 19, true⟩, ⟨5, 5, M0 30, M1 30, true⟩, ⟨6, 6, M0 6, M1 6, true⟩]
  | 6, 5 => [⟨2, 2, M0 0, M1 0, false⟩, ⟨4, 4, M0 0, M1 0, false⟩, ⟨5, 5, M0 0, M1 0, false⟩, ⟨6, 6, M0 0, M1 0, false⟩]
  | 6, 7 => [⟨4, 4, M0 5, M1 5, true⟩, ⟨5, 5, M0 5, M1 5, true⟩, ⟨6, 6, M0 5, M1 5, true⟩]
  | 6, 8 => [⟨3, 3, M0 13, M1 13, false⟩, ⟨4, 4, M0 6, M1 6, true⟩, ⟨5, 5, M0 6, M1 6, true⟩, ⟨6, 6, M0 6, M1 6, true⟩]
  | 6, 9 => [⟨4, 4, M0 2, M1 2, false⟩, ⟨5, 5, M0 34, M1 34, false⟩, ⟨6, 6, M0 12, M1 12, false⟩]
  | 7, 0 => [⟨2, 2, M0 2, M1 2, true⟩, ⟨4, 4, M0 8, M1 8, false⟩, ⟨5, 5, M0 9, M1 9, false⟩, ⟨6, 6, M0 5, M1 5, false⟩]
  | 7, 1 => [⟨4, 4, M0 8, M1 8, false⟩, ⟨5, 5, M0 9, M1 9, false⟩, ⟨6, 6, M0 5, M1 5, false⟩]
  | 7, 2 => [⟨4, 4, M0 17, M1 17, false⟩, ⟨5, 5, M0 22, M1 22, false⟩, ⟨6, 6, M0 17, M1 17, false⟩]
  | 7, 3 => [⟨2, 2, M0 12, M1 12, false⟩, ⟨3, 3, M0 27, M1 27, true⟩, ⟨4, 4, M0 2, M1 2, true⟩, ⟨5, 5, M0 7, M1 7, false⟩, ⟨6, 6, M0 0, M1 0, false⟩]
  | 7, 4 => [⟨4, 4, M0 32, M1 32, true⟩, ⟨6, 6, M0 26, M1 26, true⟩]
  | 7, 5 => [⟨3, 3, M0 4, M1 4, true⟩, ⟨4, 4, M0 5, M1 5, false⟩, ⟨5, 5, M0 5, M1 5, false⟩, ⟨6, 6, M0 5, M1 5, false⟩]
  | 7, 6 => [⟨4, 4, M0 5, M1 5, false⟩, ⟨5, 5, M0 5, M1 5, false⟩, ⟨6, 6, M0 5, M1 5, false⟩]
  | 7, 8 => [⟨4, 4, M0 26, M1 26, true⟩, ⟨5, 5, M0 26, M1 26, true⟩, ⟨6, 6, M0 26, M1 26, true⟩]
  | 7, 9 => [⟨4, 4, M0 16, M1 16, false⟩, ⟨5, 5, M0 35, M1 35, false⟩, ⟨6, 6, M0 29, M1 29, false⟩]
  | 8, 0 => [⟨4, 4, M0 10, M1 10, false⟩, ⟨5, 5, M0 11, M1 11, false⟩, ⟨6, 6, M0 6, M1 6, false⟩]
  | 8, 1 => [⟨2, 2, M0 14, M1 14, true⟩, ⟨4, 4, M0 10, M1 10, false⟩, ⟨5, 5, M0 11, M1 11, false⟩, ⟨6, 6, M0 6, M1 6, false⟩]
  | 8, 2 => [⟨4, 4, M0 20, M1 20, false⟩, ⟨5, 5, M0 23, M1 23, false⟩, ⟨6, 6, M0 20, M1 20, false⟩]
  | 8, 3 => [⟨5, 5, M0 28, M1 28, false⟩, ⟨6, 6, M0 26, M1 26, false⟩]
  | 8, 4 => [⟨2, 2, M0 12, M1 12, false⟩, ⟨3, 3, M0 27, M1 27, true⟩, ⟨4, 4, M0 2, M1 2, true⟩, ⟨5, 5, M0 7, M1 7, false⟩, ⟨6, 6, M0 0, M1 0, false⟩]
  | 8, 5 => [⟨4, 4, M0 6, M1 6, false⟩, ⟨5, 5, M0 6, M1 6, false⟩, ⟨6, 6, M0 6, M1 6, false⟩]
  | 8, 6 => [⟨3, 3, M0 13, M1 13, true⟩, ⟨4, 4, M0 6, M1 6, false⟩, ⟨5, 5, M0 6, M1 6, false⟩, ⟨6, 6, M0 6, M1 6, false⟩]
  | 8, 7 => [⟨4, 4, M0 26, M1 26, false⟩, ⟨5, 5, M0 26, M1 26, false⟩, ⟨6, 6, M0 26, M1 26, false⟩]
  | 8, 9 => [⟨4, 4, M0 19, M1 19, false⟩, ⟨5, 5, M0 36, M1 36, false⟩, ⟨6, 6, M0 33, M1 33, false⟩]
  | 9, 0 => [⟨4, 4, M0 12, M1 12, true⟩, ⟨5, 5, M0 12, M1 12, true⟩, ⟨6, 6, M0 12, M1 12, true⟩]
  | 9, 1 => [⟨4, 4, M0 12, M1 12, true⟩, ⟨5, 5, M0 12, M1 12, true⟩, ⟨6, 6, M0 12, M1 12, true⟩]
  | 9, 2 => [⟨2, 2, M0 24, M1 24, false⟩, ⟨3, 3, M0 2, M1 2, true⟩, ⟨4, 4, M0 24, M1 24, false⟩, ⟨5, 5, M0 2, M1 2, true⟩, ⟨6, 6, M0 25, M1 25, false⟩]
  | 9, 3 => [⟨4, 4, M0 29, M1 29, true⟩, ⟨5, 5, M0 29, M1 29, true⟩, ⟨6, 6, M0 29, M1 29, true⟩]
  | 9, 4 => [⟨4, 4, M0 33, M1 33, true⟩, ⟨5, 5, M0 33, M1 33, true⟩, ⟨6, 6, M0 33, M1 33, true⟩]
  | 9, 5 => [⟨4, 4, M0 2, M1 2, true⟩, ⟨5, 5, M0 34, M1 34, true⟩, ⟨6, 6, M0 12, M1 12, true⟩]
  | 9, 6 => [⟨4, 4, M0 2, M1 2, true⟩, ⟨5, 5, M0 34, M1 34, true⟩, ⟨6, 6, M0 12, M1 12, true⟩]
  | 9, 7 => [⟨4, 4, M0 16, M1 16, true⟩, ⟨5, 5, M0 35, M1 35, true⟩, ⟨6, 6, M0 29, M1 29, true⟩]
  | 9, 8 => [⟨4, 4, M0 19, M1 19, true⟩, ⟨5, 5, M0 36, M1 36, true⟩, ⟨6, 6, M0 33, M1 33, true⟩]
  | _, _ => []

theorem htieSF (d2 d3 : ℝ) {inBase : (Nat → ℝ) → Prop} (hb : ∀ P, inBase P → 0 < P 0 ∧ 0 < P 1 ∧ 0 < P 2) {w0 w1 q0 q1 s0 s1 : ℚ}
    (hbox : ∀ P, inBase P → ((w0 : ℝ) ≤ P 0 ∧ P 0 ≤ (w1 : ℝ)) ∧ ((q0 : ℝ) ≤ P 1 ∧ P 1 ≤ (q1 : ℝ)) ∧ ((s0 : ℝ) ≤ P 2 ∧ P 2 ≤ (s1 : ℝ))) {M0 M1 : Nat → Int}
    (hM : monoOK exF M0 M1 w0 w1 q0 q1 s0 s1 = true) :
    ∀ (a b : Fin 10), ∀ t ∈ tieSF M0 M1 a b, t.c < 7 ∧ t.c' < 7 ∧ ∀ P, inBase P → TieSZ t (zF d2 d3 a P) (zF d2 d3 b P) := by
  have B : ∀ k, k < 37 → ∀ P, inBase P → ((M0 k : Int) : ℝ) ≤ 1048576 * mono (exF.getD k (0, 0, 0)).1 (exF.getD k (0, 0, 0)).2.1 (exF.getD k (0, 0, 0)).2.2 P ∧
      1048576 * mono (exF.getD k (0, 0, 0)).1 (exF.getD k (0, 0, 0)).2.1 (exF.getD k (0, 0, 0)).2.2 P ≤ ((M1 k : Int) : ℝ) :=
    fun k hk P hP => mono_bounds hM k (by simpa [exF] using hk) P (hbox P hP).1 (hbox P hP).2.1 (hbox P hP).2.2
  intro a b t ht
  fin_cases a <;> fin_cases b
  · simp [tieSF] at ht
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 3 3 _ _ (mono 0 0 0 P) (mono 0 0 0 P) (mono 0 0 0 P) _ (sl_0_3 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_1_3 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 0 (by norm_num) P hP).1 (B 0 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 54 30 0 P) (mono 54 30 0 P) (mono 0 0 0 P) _ (sl_0_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_1_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 0 (by norm_num) P hP).1 (B 0 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 12 12 0 P) (mono 12 12 0 P) (mono 0 0 0 P) _ (sl_0_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_1_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 0 (by norm_num) P hP).1 (B 0 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 48 24 0 P) (mono 48 24 0 P) (mono 0 0 0 P) _ (sl_0_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_1_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 0 (by norm_num) P hP).1 (B 0 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 54 30 0 P) (mono 0 0 0 P) (mono 54 30 0 P) _ (sl_0_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_2_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 1 (by norm_num) P hP).1 (B 1 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 12 12 0 P) (mono 6 6 0 P) (mono 6 6 0 P) _ (sl_0_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_2_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 2 (by norm_num) P hP).1 (B 2 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 48 24 0 P) (mono 0 0 0 P) (mono 48 24 0 P) _ (sl_0_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_2_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 3 (by norm_num) P hP).1 (B 3 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 2 2 _ _ (mono 18 18 0 P) (mono 0 0 0 P) (mono 18 18 0 P) _ (sl_0_2 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_3_2 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 4 (by norm_num) P hP).1 (B 4 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 54 30 0 P) (mono 63 39 0 P) (mono 9 9 0 P) _ (sl_0_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_3_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 5 (by norm_num) P hP).1 (B 5 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 12 12 0 P) (mono 21 21 0 P) (mono 9 9 0 P) _ (sl_0_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_3_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 5 (by norm_num) P hP).1 (B 5 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 6 6 _ _ (mono 48 24 0 P) (mono 57 33 0 P) (mono 9 9 0 P) _ (sl_0_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_3_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 5 (by norm_num) P hP).1 (B 5 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 54 30 0 P) (mono 72 39 3 P) (mono 18 9 3 P) _ (sl_0_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_4_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 6 (by norm_num) P hP).1 (B 6 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 12 12 0 P) (mono 30 21 3 P) (mono 18 9 3 P) _ (sl_0_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_4_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 6 (by norm_num) P hP).1 (B 6 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 6 6 _ _ (mono 48 24 0 P) (mono 66 33 3 P) (mono 18 9 3 P) _ (sl_0_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_4_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 6 (by norm_num) P hP).1 (B 6 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 54 30 0 P) (mono 48 24 0 P) (mono 6 6 0 P) _ (sl_0_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_5_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 2 (by norm_num) P hP).1 (B 2 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 12 12 0 P) (mono 26 18 0 P) (mono 14 6 0 P) _ (sl_0_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_5_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 7 (by norm_num) P hP).1 (B 7 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 48 24 0 P) (mono 48 24 0 P) (mono 0 0 0 P) _ (sl_0_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_5_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 0 (by norm_num) P hP).1 (B 0 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 54 30 0 P) (mono 48 24 0 P) (mono 6 6 0 P) _ (sl_0_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_6_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 2 (by norm_num) P hP).1 (B 2 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 12 12 0 P) (mono 26 18 0 P) (mono 14 6 0 P) _ (sl_0_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_6_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 7 (by norm_num) P hP).1 (B 7 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 48 24 0 P) (mono 48 24 0 P) (mono 0 0 0 P) _ (sl_0_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_6_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 0 (by norm_num) P hP).1 (B 0 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 2 2 _ _ (mono 18 18 0 P) (mono 12 12 0 P) (mono 6 6 0 P) _ (sl_0_2 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_7_2 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 2 (by norm_num) P hP).1 (B 2 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 54 30 0 P) (mono 57 33 0 P) (mono 3 3 0 P) _ (sl_0_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_7_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 8 (by norm_num) P hP).1 (B 8 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 12 12 0 P) (mono 35 27 0 P) (mono 23 15 0 P) _ (sl_0_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_7_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 9 (by norm_num) P hP).1 (B 9 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 6 6 _ _ (mono 48 24 0 P) (mono 57 33 0 P) (mono 9 9 0 P) _ (sl_0_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_7_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 5 (by norm_num) P hP).1 (B 5 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 54 30 0 P) (mono 66 33 3 P) (mono 12 3 3 P) _ (sl_0_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_8_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 10 (by norm_num) P hP).1 (B 10 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 12 12 0 P) (mono 44 27 3 P) (mono 32 15 3 P) _ (sl_0_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_8_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 11 (by norm_num) P hP).1 (B 11 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 6 6 _ _ (mono 48 24 0 P) (mono 66 33 3 P) (mono 18 9 3 P) _ (sl_0_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_8_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 6 (by norm_num) P hP).1 (B 6 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 54 30 0 P) (mono 42 18 0 P) (mono 12 12 0 P) _ (sl_0_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_9_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 12 (by norm_num) P hP).1 (B 12 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 12 12 0 P) (mono 0 0 0 P) (mono 12 12 0 P) _ (sl_0_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_9_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 12 (by norm_num) P hP).1 (B 12 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 48 24 0 P) (mono 36 12 0 P) (mono 12 12 0 P) _ (sl_0_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_9_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 12 (by norm_num) P hP).1 (B 12 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 3 3 _ _ (mono 0 0 0 P) (mono 0 0 0 P) (mono 0 0 0 P) _ (sl_1_3 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_0_3 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 0 (by norm_num) P hP).1 (B 0 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 54 30 0 P) (mono 54 30 0 P) (mono 0 0 0 P) _ (sl_1_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_0_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 0 (by norm_num) P hP).1 (B 0 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 12 12 0 P) (mono 12 12 0 P) (mono 0 0 0 P) _ (sl_1_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_0_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 0 (by norm_num) P hP).1 (B 0 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 48 24 0 P) (mono 48 24 0 P) (mono 0 0 0 P) _ (sl_1_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_0_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 0 (by norm_num) P hP).1 (B 0 (by norm_num) P hP).2⟩
  · simp [tieSF] at ht
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 54 30 0 P) (mono 0 0 0 P) (mono 54 30 0 P) _ (sl_1_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_2_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 1 (by norm_num) P hP).1 (B 1 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 12 12 0 P) (mono 6 6 0 P) (mono 6 6 0 P) _ (sl_1_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_2_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 2 (by norm_num) P hP).1 (B 2 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 48 24 0 P) (mono 0 0 0 P) (mono 48 24 0 P) _ (sl_1_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_2_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 3 (by norm_num) P hP).1 (B 3 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 54 30 0 P) (mono 63 39 0 P) (mono 9 9 0 P) _ (sl_1_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_3_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 5 (by norm_num) P hP).1 (B 5 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 12 12 0 P) (mono 21 21 0 P) (mono 9 9 0 P) _ (sl_1_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_3_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 5 (by norm_num) P hP).1 (B 5 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 6 6 _ _ (mono 48 24 0 P) (mono 57 33 0 P) (mono 9 9 0 P) _ (sl_1_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_3_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 5 (by norm_num) P hP).1 (B 5 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 2 2 _ _ (mono 36 18 6 P) (mono 0 0 0 P) (mono 36 18 6 P) _ (sl_1_2 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_4_2 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 13 (by norm_num) P hP).1 (B 13 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 54 30 0 P) (mono 72 39 3 P) (mono 18 9 3 P) _ (sl_1_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_4_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 6 (by norm_num) P hP).1 (B 6 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 12 12 0 P) (mono 30 21 3 P) (mono 18 9 3 P) _ (sl_1_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_4_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 6 (by norm_num) P hP).1 (B 6 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 6 6 _ _ (mono 48 24 0 P) (mono 66 33 3 P) (mono 18 9 3 P) _ (sl_1_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_4_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 6 (by norm_num) P hP).1 (B 6 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 54 30 0 P) (mono 48 24 0 P) (mono 6 6 0 P) _ (sl_1_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_5_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 2 (by norm_num) P hP).1 (B 2 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 12 12 0 P) (mono 26 18 0 P) (mono 14 6 0 P) _ (sl_1_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_5_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 7 (by norm_num) P hP).1 (B 7 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 48 24 0 P) (mono 48 24 0 P) (mono 0 0 0 P) _ (sl_1_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_5_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 0 (by norm_num) P hP).1 (B 0 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 54 30 0 P) (mono 48 24 0 P) (mono 6 6 0 P) _ (sl_1_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_6_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 2 (by norm_num) P hP).1 (B 2 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 12 12 0 P) (mono 26 18 0 P) (mono 14 6 0 P) _ (sl_1_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_6_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 7 (by norm_num) P hP).1 (B 7 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 48 24 0 P) (mono 48 24 0 P) (mono 0 0 0 P) _ (sl_1_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_6_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 0 (by norm_num) P hP).1 (B 0 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 54 30 0 P) (mono 57 33 0 P) (mono 3 3 0 P) _ (sl_1_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_7_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 8 (by norm_num) P hP).1 (B 8 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 12 12 0 P) (mono 35 27 0 P) (mono 23 15 0 P) _ (sl_1_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_7_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 9 (by norm_num) P hP).1 (B 9 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 6 6 _ _ (mono 48 24 0 P) (mono 57 33 0 P) (mono 9 9 0 P) _ (sl_1_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_7_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 5 (by norm_num) P hP).1 (B 5 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 2 2 _ _ (mono 36 18 6 P) (mono 12 12 0 P) (mono 24 6 6 P) _ (sl_1_2 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_8_2 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 14 (by norm_num) P hP).1 (B 14 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 54 30 0 P) (mono 66 33 3 P) (mono 12 3 3 P) _ (sl_1_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_8_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 10 (by norm_num) P hP).1 (B 10 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 12 12 0 P) (mono 44 27 3 P) (mono 32 15 3 P) _ (sl_1_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_8_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 11 (by norm_num) P hP).1 (B 11 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 6 6 _ _ (mono 48 24 0 P) (mono 66 33 3 P) (mono 18 9 3 P) _ (sl_1_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_8_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 6 (by norm_num) P hP).1 (B 6 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 54 30 0 P) (mono 42 18 0 P) (mono 12 12 0 P) _ (sl_1_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_9_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 12 (by norm_num) P hP).1 (B 12 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 12 12 0 P) (mono 0 0 0 P) (mono 12 12 0 P) _ (sl_1_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_9_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 12 (by norm_num) P hP).1 (B 12 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 48 24 0 P) (mono 36 12 0 P) (mono 12 12 0 P) _ (sl_1_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_9_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 12 (by norm_num) P hP).1 (B 12 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 0 0 0 P) (mono 54 30 0 P) (mono 54 30 0 P) _ (sl_2_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_0_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 1 (by norm_num) P hP).1 (B 1 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 6 6 0 P) (mono 12 12 0 P) (mono 6 6 0 P) _ (sl_2_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_0_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 2 (by norm_num) P hP).1 (B 2 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 6 6 _ _ (mono 0 0 0 P) (mono 48 24 0 P) (mono 48 24 0 P) _ (sl_2_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_0_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 3 (by norm_num) P hP).1 (B 3 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 0 0 0 P) (mono 54 30 0 P) (mono 54 30 0 P) _ (sl_2_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_1_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 1 (by norm_num) P hP).1 (B 1 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 6 6 0 P) (mono 12 12 0 P) (mono 6 6 0 P) _ (sl_2_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_1_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 2 (by norm_num) P hP).1 (B 2 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 6 6 _ _ (mono 0 0 0 P) (mono 48 24 0 P) (mono 48 24 0 P) _ (sl_2_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_1_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 3 (by norm_num) P hP).1 (B 3 (by norm_num) P hP).2⟩
  · simp [tieSF] at ht
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 0 0 0 P) (mono 63 39 0 P) (mono 63 39 0 P) _ (sl_2_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_3_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 15 (by norm_num) P hP).1 (B 15 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 6 6 0 P) (mono 21 21 0 P) (mono 15 15 0 P) _ (sl_2_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_3_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 16 (by norm_num) P hP).1 (B 16 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 6 6 _ _ (mono 0 0 0 P) (mono 57 33 0 P) (mono 57 33 0 P) _ (sl_2_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_3_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 17 (by norm_num) P hP).1 (B 17 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 0 0 0 P) (mono 72 39 3 P) (mono 72 39 3 P) _ (sl_2_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_4_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 18 (by norm_num) P hP).1 (B 18 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 6 6 0 P) (mono 30 21 3 P) (mono 24 15 3 P) _ (sl_2_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_4_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 19 (by norm_num) P hP).1 (B 19 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 6 6 _ _ (mono 0 0 0 P) (mono 66 33 3 P) (mono 66 33 3 P) _ (sl_2_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_4_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 20 (by norm_num) P hP).1 (B 20 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 0 0 0 P) (mono 48 24 0 P) (mono 48 24 0 P) _ (sl_2_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_5_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 3 (by norm_num) P hP).1 (B 3 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 6 6 0 P) (mono 26 18 0 P) (mono 20 12 0 P) _ (sl_2_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_5_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 21 (by norm_num) P hP).1 (B 21 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 6 6 _ _ (mono 0 0 0 P) (mono 48 24 0 P) (mono 48 24 0 P) _ (sl_2_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_5_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 3 (by norm_num) P hP).1 (B 3 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 0 0 0 P) (mono 48 24 0 P) (mono 48 24 0 P) _ (sl_2_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_6_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 3 (by norm_num) P hP).1 (B 3 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 6 6 0 P) (mono 26 18 0 P) (mono 20 12 0 P) _ (sl_2_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_6_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 21 (by norm_num) P hP).1 (B 21 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 6 6 _ _ (mono 0 0 0 P) (mono 48 24 0 P) (mono 48 24 0 P) _ (sl_2_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_6_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 3 (by norm_num) P hP).1 (B 3 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 0 0 0 P) (mono 57 33 0 P) (mono 57 33 0 P) _ (sl_2_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_7_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 17 (by norm_num) P hP).1 (B 17 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 6 6 0 P) (mono 35 27 0 P) (mono 29 21 0 P) _ (sl_2_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_7_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 22 (by norm_num) P hP).1 (B 22 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 6 6 _ _ (mono 0 0 0 P) (mono 57 33 0 P) (mono 57 33 0 P) _ (sl_2_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_7_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 17 (by norm_num) P hP).1 (B 17 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 0 0 0 P) (mono 66 33 3 P) (mono 66 33 3 P) _ (sl_2_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_8_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 20 (by norm_num) P hP).1 (B 20 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 6 6 0 P) (mono 44 27 3 P) (mono 38 21 3 P) _ (sl_2_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_8_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 23 (by norm_num) P hP).1 (B 23 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 6 6 _ _ (mono 0 0 0 P) (mono 66 33 3 P) (mono 66 33 3 P) _ (sl_2_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_8_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 20 (by norm_num) P hP).1 (B 20 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 2 2 _ _ (mono 0 0 0 P) (mono 42 18 0 P) (mono 42 18 0 P) _ (sl_2_2 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_9_2 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 24 (by norm_num) P hP).1 (B 24 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 3 3 _ _ (mono 6 6 0 P) (mono 0 0 0 P) (mono 6 6 0 P) _ (sl_2_3 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_9_3 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 2 (by norm_num) P hP).1 (B 2 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 0 0 0 P) (mono 42 18 0 P) (mono 42 18 0 P) _ (sl_2_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_9_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 24 (by norm_num) P hP).1 (B 24 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 6 6 0 P) (mono 0 0 0 P) (mono 6 6 0 P) _ (sl_2_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_9_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 2 (by norm_num) P hP).1 (B 2 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 6 6 _ _ (mono 0 0 0 P) (mono 36 12 0 P) (mono 36 12 0 P) _ (sl_2_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_9_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 25 (by norm_num) P hP).1 (B 25 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 2 2 _ _ (mono 0 0 0 P) (mono 18 18 0 P) (mono 18 18 0 P) _ (sl_3_2 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_0_2 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 4 (by norm_num) P hP).1 (B 4 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 63 39 0 P) (mono 54 30 0 P) (mono 9 9 0 P) _ (sl_3_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_0_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 5 (by norm_num) P hP).1 (B 5 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 21 21 0 P) (mono 12 12 0 P) (mono 9 9 0 P) _ (sl_3_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_0_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 5 (by norm_num) P hP).1 (B 5 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 57 33 0 P) (mono 48 24 0 P) (mono 9 9 0 P) _ (sl_3_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_0_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 5 (by norm_num) P hP).1 (B 5 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 63 39 0 P) (mono 54 30 0 P) (mono 9 9 0 P) _ (sl_3_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_1_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 5 (by norm_num) P hP).1 (B 5 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 21 21 0 P) (mono 12 12 0 P) (mono 9 9 0 P) _ (sl_3_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_1_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 5 (by norm_num) P hP).1 (B 5 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 57 33 0 P) (mono 48 24 0 P) (mono 9 9 0 P) _ (sl_3_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_1_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 5 (by norm_num) P hP).1 (B 5 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 63 39 0 P) (mono 0 0 0 P) (mono 63 39 0 P) _ (sl_3_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_2_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 15 (by norm_num) P hP).1 (B 15 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 21 21 0 P) (mono 6 6 0 P) (mono 15 15 0 P) _ (sl_3_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_2_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 16 (by norm_num) P hP).1 (B 16 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 57 33 0 P) (mono 0 0 0 P) (mono 57 33 0 P) _ (sl_3_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_2_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 17 (by norm_num) P hP).1 (B 17 (by norm_num) P hP).2⟩
  · simp [tieSF] at ht
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 63 39 0 P) (mono 72 39 3 P) (mono 9 0 3 P) _ (sl_3_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_4_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 26 (by norm_num) P hP).1 (B 26 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 21 21 0 P) (mono 30 21 3 P) (mono 9 0 3 P) _ (sl_3_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_4_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 26 (by norm_num) P hP).1 (B 26 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 6 6 _ _ (mono 57 33 0 P) (mono 66 33 3 P) (mono 9 0 3 P) _ (sl_3_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_4_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 26 (by norm_num) P hP).1 (B 26 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 63 39 0 P) (mono 48 24 0 P) (mono 15 15 0 P) _ (sl_3_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_5_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 16 (by norm_num) P hP).1 (B 16 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 57 33 0 P) (mono 48 24 0 P) (mono 9 9 0 P) _ (sl_3_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_5_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 5 (by norm_num) P hP).1 (B 5 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 63 39 0 P) (mono 48 24 0 P) (mono 15 15 0 P) _ (sl_3_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_6_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 16 (by norm_num) P hP).1 (B 16 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 57 33 0 P) (mono 48 24 0 P) (mono 9 9 0 P) _ (sl_3_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_6_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 5 (by norm_num) P hP).1 (B 5 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 2 2 _ _ (mono 0 0 0 P) (mono 12 12 0 P) (mono 12 12 0 P) _ (sl_3_2 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_7_2 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 12 (by norm_num) P hP).1 (B 12 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 3 3 _ _ (mono 28 12 0 P) (mono 0 0 0 P) (mono 28 12 0 P) _ (sl_3_3 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_7_3 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 27 (by norm_num) P hP).1 (B 27 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 63 39 0 P) (mono 57 33 0 P) (mono 6 6 0 P) _ (sl_3_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_7_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 2 (by norm_num) P hP).1 (B 2 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 21 21 0 P) (mono 35 27 0 P) (mono 14 6 0 P) _ (sl_3_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_7_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 7 (by norm_num) P hP).1 (B 7 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 57 33 0 P) (mono 57 33 0 P) (mono 0 0 0 P) _ (sl_3_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_7_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 0 (by norm_num) P hP).1 (B 0 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 21 21 0 P) (mono 44 27 3 P) (mono 23 6 3 P) _ (sl_3_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_8_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 28 (by norm_num) P hP).1 (B 28 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 6 6 _ _ (mono 57 33 0 P) (mono 66 33 3 P) (mono 9 0 3 P) _ (sl_3_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_8_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 26 (by norm_num) P hP).1 (B 26 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 63 39 0 P) (mono 42 18 0 P) (mono 21 21 0 P) _ (sl_3_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_9_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 29 (by norm_num) P hP).1 (B 29 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 21 21 0 P) (mono 0 0 0 P) (mono 21 21 0 P) _ (sl_3_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_9_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 29 (by norm_num) P hP).1 (B 29 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 57 33 0 P) (mono 36 12 0 P) (mono 21 21 0 P) _ (sl_3_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_9_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 29 (by norm_num) P hP).1 (B 29 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 72 39 3 P) (mono 54 30 0 P) (mono 18 9 3 P) _ (sl_4_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_0_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 6 (by norm_num) P hP).1 (B 6 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 30 21 3 P) (mono 12 12 0 P) (mono 18 9 3 P) _ (sl_4_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_0_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 6 (by norm_num) P hP).1 (B 6 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 66 33 3 P) (mono 48 24 0 P) (mono 18 9 3 P) _ (sl_4_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_0_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 6 (by norm_num) P hP).1 (B 6 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 2 2 _ _ (mono 0 0 0 P) (mono 36 18 6 P) (mono 36 18 6 P) _ (sl_4_2 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_1_2 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 13 (by norm_num) P hP).1 (B 13 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 72 39 3 P) (mono 54 30 0 P) (mono 18 9 3 P) _ (sl_4_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_1_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 6 (by norm_num) P hP).1 (B 6 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 30 21 3 P) (mono 12 12 0 P) (mono 18 9 3 P) _ (sl_4_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_1_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 6 (by norm_num) P hP).1 (B 6 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 66 33 3 P) (mono 48 24 0 P) (mono 18 9 3 P) _ (sl_4_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_1_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 6 (by norm_num) P hP).1 (B 6 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 72 39 3 P) (mono 0 0 0 P) (mono 72 39 3 P) _ (sl_4_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_2_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 18 (by norm_num) P hP).1 (B 18 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 30 21 3 P) (mono 6 6 0 P) (mono 24 15 3 P) _ (sl_4_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_2_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 19 (by norm_num) P hP).1 (B 19 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 66 33 3 P) (mono 0 0 0 P) (mono 66 33 3 P) _ (sl_4_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_2_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 20 (by norm_num) P hP).1 (B 20 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 72 39 3 P) (mono 63 39 0 P) (mono 9 0 3 P) _ (sl_4_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_3_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 26 (by norm_num) P hP).1 (B 26 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 30 21 3 P) (mono 21 21 0 P) (mono 9 0 3 P) _ (sl_4_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_3_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 26 (by norm_num) P hP).1 (B 26 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 66 33 3 P) (mono 57 33 0 P) (mono 9 0 3 P) _ (sl_4_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_3_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 26 (by norm_num) P hP).1 (B 26 (by norm_num) P hP).2⟩
  · simp [tieSF] at ht
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 72 39 3 P) (mono 48 24 0 P) (mono 24 15 3 P) _ (sl_4_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_5_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 19 (by norm_num) P hP).1 (B 19 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 30 21 3 P) (mono 26 18 0 P) (mono 4 3 3 P) _ (sl_4_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_5_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 30 (by norm_num) P hP).1 (B 30 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 66 33 3 P) (mono 48 24 0 P) (mono 18 9 3 P) _ (sl_4_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_5_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 6 (by norm_num) P hP).1 (B 6 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 3 3 _ _ (mono 28 12 0 P) (mono 36 18 6 P) (mono 8 6 6 P) _ (sl_4_3 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_6_3 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 31 (by norm_num) P hP).1 (B 31 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 72 39 3 P) (mono 48 24 0 P) (mono 24 15 3 P) _ (sl_4_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_6_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 19 (by norm_num) P hP).1 (B 19 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 30 21 3 P) (mono 26 18 0 P) (mono 4 3 3 P) _ (sl_4_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_6_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 30 (by norm_num) P hP).1 (B 30 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 66 33 3 P) (mono 48 24 0 P) (mono 18 9 3 P) _ (sl_4_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_6_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 6 (by norm_num) P hP).1 (B 6 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 72 39 3 P) (mono 57 33 0 P) (mono 15 6 3 P) _ (sl_4_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_7_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 32 (by norm_num) P hP).1 (B 32 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 66 33 3 P) (mono 57 33 0 P) (mono 9 0 3 P) _ (sl_4_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_7_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 26 (by norm_num) P hP).1 (B 26 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 2 2 _ _ (mono 0 0 0 P) (mono 12 12 0 P) (mono 12 12 0 P) _ (sl_4_2 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_8_2 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 12 (by norm_num) P hP).1 (B 12 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 3 3 _ _ (mono 28 12 0 P) (mono 0 0 0 P) (mono 28 12 0 P) _ (sl_4_3 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_8_3 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 27 (by norm_num) P hP).1 (B 27 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 72 39 3 P) (mono 66 33 3 P) (mono 6 6 0 P) _ (sl_4_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_8_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 2 (by norm_num) P hP).1 (B 2 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 30 21 3 P) (mono 44 27 3 P) (mono 14 6 0 P) _ (sl_4_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_8_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 7 (by norm_num) P hP).1 (B 7 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 66 33 3 P) (mono 66 33 3 P) (mono 0 0 0 P) _ (sl_4_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_8_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 0 (by norm_num) P hP).1 (B 0 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 72 39 3 P) (mono 42 18 0 P) (mono 30 21 3 P) _ (sl_4_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_9_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 33 (by norm_num) P hP).1 (B 33 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 30 21 3 P) (mono 0 0 0 P) (mono 30 21 3 P) _ (sl_4_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_9_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 33 (by norm_num) P hP).1 (B 33 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 66 33 3 P) (mono 36 12 0 P) (mono 30 21 3 P) _ (sl_4_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_9_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 33 (by norm_num) P hP).1 (B 33 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 48 24 0 P) (mono 54 30 0 P) (mono 6 6 0 P) _ (sl_5_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_0_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 2 (by norm_num) P hP).1 (B 2 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 26 18 0 P) (mono 12 12 0 P) (mono 14 6 0 P) _ (sl_5_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_0_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 7 (by norm_num) P hP).1 (B 7 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 48 24 0 P) (mono 48 24 0 P) (mono 0 0 0 P) _ (sl_5_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_0_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 0 (by norm_num) P hP).1 (B 0 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 48 24 0 P) (mono 54 30 0 P) (mono 6 6 0 P) _ (sl_5_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_1_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 2 (by norm_num) P hP).1 (B 2 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 26 18 0 P) (mono 12 12 0 P) (mono 14 6 0 P) _ (sl_5_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_1_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 7 (by norm_num) P hP).1 (B 7 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 48 24 0 P) (mono 48 24 0 P) (mono 0 0 0 P) _ (sl_5_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_1_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 0 (by norm_num) P hP).1 (B 0 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 48 24 0 P) (mono 0 0 0 P) (mono 48 24 0 P) _ (sl_5_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_2_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 3 (by norm_num) P hP).1 (B 3 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 26 18 0 P) (mono 6 6 0 P) (mono 20 12 0 P) _ (sl_5_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_2_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 21 (by norm_num) P hP).1 (B 21 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 48 24 0 P) (mono 0 0 0 P) (mono 48 24 0 P) _ (sl_5_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_2_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 3 (by norm_num) P hP).1 (B 3 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 48 24 0 P) (mono 63 39 0 P) (mono 15 15 0 P) _ (sl_5_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_3_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 16 (by norm_num) P hP).1 (B 16 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 6 6 _ _ (mono 48 24 0 P) (mono 57 33 0 P) (mono 9 9 0 P) _ (sl_5_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_3_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 5 (by norm_num) P hP).1 (B 5 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 48 24 0 P) (mono 72 39 3 P) (mono 24 15 3 P) _ (sl_5_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_4_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 19 (by norm_num) P hP).1 (B 19 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 26 18 0 P) (mono 30 21 3 P) (mono 4 3 3 P) _ (sl_5_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_4_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 30 (by norm_num) P hP).1 (B 30 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 6 6 _ _ (mono 48 24 0 P) (mono 66 33 3 P) (mono 18 9 3 P) _ (sl_5_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_4_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 6 (by norm_num) P hP).1 (B 6 (by norm_num) P hP).2⟩
  · simp [tieSF] at ht
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 2 2 _ _ (mono 0 0 0 P) (mono 0 0 0 P) (mono 0 0 0 P) _ (sl_5_2 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_6_2 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 0 (by norm_num) P hP).1 (B 0 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 48 24 0 P) (mono 48 24 0 P) (mono 0 0 0 P) _ (sl_5_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_6_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 0 (by norm_num) P hP).1 (B 0 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 26 18 0 P) (mono 26 18 0 P) (mono 0 0 0 P) _ (sl_5_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_6_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 0 (by norm_num) P hP).1 (B 0 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 48 24 0 P) (mono 48 24 0 P) (mono 0 0 0 P) _ (sl_5_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_6_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 0 (by norm_num) P hP).1 (B 0 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 3 3 _ _ (mono 18 18 0 P) (mono 0 0 0 P) (mono 18 18 0 P) _ (sl_5_3 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_7_3 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 4 (by norm_num) P hP).1 (B 4 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 48 24 0 P) (mono 57 33 0 P) (mono 9 9 0 P) _ (sl_5_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_7_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 5 (by norm_num) P hP).1 (B 5 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 26 18 0 P) (mono 35 27 0 P) (mono 9 9 0 P) _ (sl_5_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_7_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 5 (by norm_num) P hP).1 (B 5 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 6 6 _ _ (mono 48 24 0 P) (mono 57 33 0 P) (mono 9 9 0 P) _ (sl_5_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_7_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 5 (by norm_num) P hP).1 (B 5 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 48 24 0 P) (mono 66 33 3 P) (mono 18 9 3 P) _ (sl_5_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_8_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 6 (by norm_num) P hP).1 (B 6 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 26 18 0 P) (mono 44 27 3 P) (mono 18 9 3 P) _ (sl_5_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_8_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 6 (by norm_num) P hP).1 (B 6 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 6 6 _ _ (mono 48 24 0 P) (mono 66 33 3 P) (mono 18 9 3 P) _ (sl_5_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_8_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 6 (by norm_num) P hP).1 (B 6 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 48 24 0 P) (mono 42 18 0 P) (mono 6 6 0 P) _ (sl_5_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_9_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 2 (by norm_num) P hP).1 (B 2 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 26 18 0 P) (mono 0 0 0 P) (mono 26 18 0 P) _ (sl_5_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_9_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 34 (by norm_num) P hP).1 (B 34 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 48 24 0 P) (mono 36 12 0 P) (mono 12 12 0 P) _ (sl_5_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_9_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 12 (by norm_num) P hP).1 (B 12 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 48 24 0 P) (mono 54 30 0 P) (mono 6 6 0 P) _ (sl_6_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_0_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 2 (by norm_num) P hP).1 (B 2 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 26 18 0 P) (mono 12 12 0 P) (mono 14 6 0 P) _ (sl_6_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_0_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 7 (by norm_num) P hP).1 (B 7 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 48 24 0 P) (mono 48 24 0 P) (mono 0 0 0 P) _ (sl_6_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_0_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 0 (by norm_num) P hP).1 (B 0 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 48 24 0 P) (mono 54 30 0 P) (mono 6 6 0 P) _ (sl_6_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_1_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 2 (by norm_num) P hP).1 (B 2 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 26 18 0 P) (mono 12 12 0 P) (mono 14 6 0 P) _ (sl_6_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_1_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 7 (by norm_num) P hP).1 (B 7 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 48 24 0 P) (mono 48 24 0 P) (mono 0 0 0 P) _ (sl_6_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_1_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 0 (by norm_num) P hP).1 (B 0 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 48 24 0 P) (mono 0 0 0 P) (mono 48 24 0 P) _ (sl_6_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_2_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 3 (by norm_num) P hP).1 (B 3 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 26 18 0 P) (mono 6 6 0 P) (mono 20 12 0 P) _ (sl_6_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_2_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 21 (by norm_num) P hP).1 (B 21 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 48 24 0 P) (mono 0 0 0 P) (mono 48 24 0 P) _ (sl_6_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_2_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 3 (by norm_num) P hP).1 (B 3 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 48 24 0 P) (mono 63 39 0 P) (mono 15 15 0 P) _ (sl_6_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_3_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 16 (by norm_num) P hP).1 (B 16 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 6 6 _ _ (mono 48 24 0 P) (mono 57 33 0 P) (mono 9 9 0 P) _ (sl_6_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_3_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 5 (by norm_num) P hP).1 (B 5 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 3 3 _ _ (mono 36 18 6 P) (mono 28 12 0 P) (mono 8 6 6 P) _ (sl_6_3 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_4_3 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 31 (by norm_num) P hP).1 (B 31 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 48 24 0 P) (mono 72 39 3 P) (mono 24 15 3 P) _ (sl_6_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_4_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 19 (by norm_num) P hP).1 (B 19 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 26 18 0 P) (mono 30 21 3 P) (mono 4 3 3 P) _ (sl_6_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_4_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 30 (by norm_num) P hP).1 (B 30 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 6 6 _ _ (mono 48 24 0 P) (mono 66 33 3 P) (mono 18 9 3 P) _ (sl_6_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_4_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 6 (by norm_num) P hP).1 (B 6 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 2 2 _ _ (mono 0 0 0 P) (mono 0 0 0 P) (mono 0 0 0 P) _ (sl_6_2 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_5_2 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 0 (by norm_num) P hP).1 (B 0 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 48 24 0 P) (mono 48 24 0 P) (mono 0 0 0 P) _ (sl_6_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_5_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 0 (by norm_num) P hP).1 (B 0 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 26 18 0 P) (mono 26 18 0 P) (mono 0 0 0 P) _ (sl_6_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_5_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 0 (by norm_num) P hP).1 (B 0 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 48 24 0 P) (mono 48 24 0 P) (mono 0 0 0 P) _ (sl_6_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_5_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 0 (by norm_num) P hP).1 (B 0 (by norm_num) P hP).2⟩
  · simp [tieSF] at ht
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 48 24 0 P) (mono 57 33 0 P) (mono 9 9 0 P) _ (sl_6_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_7_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 5 (by norm_num) P hP).1 (B 5 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 26 18 0 P) (mono 35 27 0 P) (mono 9 9 0 P) _ (sl_6_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_7_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 5 (by norm_num) P hP).1 (B 5 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 6 6 _ _ (mono 48 24 0 P) (mono 57 33 0 P) (mono 9 9 0 P) _ (sl_6_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_7_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 5 (by norm_num) P hP).1 (B 5 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 3 3 _ _ (mono 36 18 6 P) (mono 0 0 0 P) (mono 36 18 6 P) _ (sl_6_3 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_8_3 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 13 (by norm_num) P hP).1 (B 13 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 48 24 0 P) (mono 66 33 3 P) (mono 18 9 3 P) _ (sl_6_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_8_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 6 (by norm_num) P hP).1 (B 6 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 26 18 0 P) (mono 44 27 3 P) (mono 18 9 3 P) _ (sl_6_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_8_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 6 (by norm_num) P hP).1 (B 6 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 6 6 _ _ (mono 48 24 0 P) (mono 66 33 3 P) (mono 18 9 3 P) _ (sl_6_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_8_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 6 (by norm_num) P hP).1 (B 6 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 48 24 0 P) (mono 42 18 0 P) (mono 6 6 0 P) _ (sl_6_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_9_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 2 (by norm_num) P hP).1 (B 2 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 26 18 0 P) (mono 0 0 0 P) (mono 26 18 0 P) _ (sl_6_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_9_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 34 (by norm_num) P hP).1 (B 34 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 48 24 0 P) (mono 36 12 0 P) (mono 12 12 0 P) _ (sl_6_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_9_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 12 (by norm_num) P hP).1 (B 12 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 2 2 _ _ (mono 12 12 0 P) (mono 18 18 0 P) (mono 6 6 0 P) _ (sl_7_2 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_0_2 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 2 (by norm_num) P hP).1 (B 2 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 57 33 0 P) (mono 54 30 0 P) (mono 3 3 0 P) _ (sl_7_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_0_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 8 (by norm_num) P hP).1 (B 8 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 35 27 0 P) (mono 12 12 0 P) (mono 23 15 0 P) _ (sl_7_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_0_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 9 (by norm_num) P hP).1 (B 9 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 57 33 0 P) (mono 48 24 0 P) (mono 9 9 0 P) _ (sl_7_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_0_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 5 (by norm_num) P hP).1 (B 5 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 57 33 0 P) (mono 54 30 0 P) (mono 3 3 0 P) _ (sl_7_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_1_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 8 (by norm_num) P hP).1 (B 8 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 35 27 0 P) (mono 12 12 0 P) (mono 23 15 0 P) _ (sl_7_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_1_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 9 (by norm_num) P hP).1 (B 9 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 57 33 0 P) (mono 48 24 0 P) (mono 9 9 0 P) _ (sl_7_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_1_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 5 (by norm_num) P hP).1 (B 5 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 57 33 0 P) (mono 0 0 0 P) (mono 57 33 0 P) _ (sl_7_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_2_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 17 (by norm_num) P hP).1 (B 17 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 35 27 0 P) (mono 6 6 0 P) (mono 29 21 0 P) _ (sl_7_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_2_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 22 (by norm_num) P hP).1 (B 22 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 57 33 0 P) (mono 0 0 0 P) (mono 57 33 0 P) _ (sl_7_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_2_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 17 (by norm_num) P hP).1 (B 17 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 2 2 _ _ (mono 12 12 0 P) (mono 0 0 0 P) (mono 12 12 0 P) _ (sl_7_2 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_3_2 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 12 (by norm_num) P hP).1 (B 12 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 3 3 _ _ (mono 0 0 0 P) (mono 28 12 0 P) (mono 28 12 0 P) _ (sl_7_3 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_3_3 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 27 (by norm_num) P hP).1 (B 27 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 57 33 0 P) (mono 63 39 0 P) (mono 6 6 0 P) _ (sl_7_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_3_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 2 (by norm_num) P hP).1 (B 2 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 35 27 0 P) (mono 21 21 0 P) (mono 14 6 0 P) _ (sl_7_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_3_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 7 (by norm_num) P hP).1 (B 7 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 57 33 0 P) (mono 57 33 0 P) (mono 0 0 0 P) _ (sl_7_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_3_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 0 (by norm_num) P hP).1 (B 0 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 57 33 0 P) (mono 72 39 3 P) (mono 15 6 3 P) _ (sl_7_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_4_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 32 (by norm_num) P hP).1 (B 32 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 6 6 _ _ (mono 57 33 0 P) (mono 66 33 3 P) (mono 9 0 3 P) _ (sl_7_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_4_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 26 (by norm_num) P hP).1 (B 26 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 3 3 _ _ (mono 0 0 0 P) (mono 18 18 0 P) (mono 18 18 0 P) _ (sl_7_3 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_5_3 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 4 (by norm_num) P hP).1 (B 4 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 57 33 0 P) (mono 48 24 0 P) (mono 9 9 0 P) _ (sl_7_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_5_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 5 (by norm_num) P hP).1 (B 5 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 35 27 0 P) (mono 26 18 0 P) (mono 9 9 0 P) _ (sl_7_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_5_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 5 (by norm_num) P hP).1 (B 5 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 57 33 0 P) (mono 48 24 0 P) (mono 9 9 0 P) _ (sl_7_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_5_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 5 (by norm_num) P hP).1 (B 5 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 57 33 0 P) (mono 48 24 0 P) (mono 9 9 0 P) _ (sl_7_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_6_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 5 (by norm_num) P hP).1 (B 5 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 35 27 0 P) (mono 26 18 0 P) (mono 9 9 0 P) _ (sl_7_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_6_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 5 (by norm_num) P hP).1 (B 5 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 57 33 0 P) (mono 48 24 0 P) (mono 9 9 0 P) _ (sl_7_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_6_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 5 (by norm_num) P hP).1 (B 5 (by norm_num) P hP).2⟩
  · simp [tieSF] at ht
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 57 33 0 P) (mono 66 33 3 P) (mono 9 0 3 P) _ (sl_7_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_8_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 26 (by norm_num) P hP).1 (B 26 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 35 27 0 P) (mono 44 27 3 P) (mono 9 0 3 P) _ (sl_7_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_8_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 26 (by norm_num) P hP).1 (B 26 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 6 6 _ _ (mono 57 33 0 P) (mono 66 33 3 P) (mono 9 0 3 P) _ (sl_7_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_8_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 26 (by norm_num) P hP).1 (B 26 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 57 33 0 P) (mono 42 18 0 P) (mono 15 15 0 P) _ (sl_7_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_9_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 16 (by norm_num) P hP).1 (B 16 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 35 27 0 P) (mono 0 0 0 P) (mono 35 27 0 P) _ (sl_7_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_9_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 35 (by norm_num) P hP).1 (B 35 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 57 33 0 P) (mono 36 12 0 P) (mono 21 21 0 P) _ (sl_7_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_9_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 29 (by norm_num) P hP).1 (B 29 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 66 33 3 P) (mono 54 30 0 P) (mono 12 3 3 P) _ (sl_8_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_0_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 10 (by norm_num) P hP).1 (B 10 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 44 27 3 P) (mono 12 12 0 P) (mono 32 15 3 P) _ (sl_8_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_0_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 11 (by norm_num) P hP).1 (B 11 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 66 33 3 P) (mono 48 24 0 P) (mono 18 9 3 P) _ (sl_8_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_0_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 6 (by norm_num) P hP).1 (B 6 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 2 2 _ _ (mono 12 12 0 P) (mono 36 18 6 P) (mono 24 6 6 P) _ (sl_8_2 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_1_2 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 14 (by norm_num) P hP).1 (B 14 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 66 33 3 P) (mono 54 30 0 P) (mono 12 3 3 P) _ (sl_8_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_1_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 10 (by norm_num) P hP).1 (B 10 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 44 27 3 P) (mono 12 12 0 P) (mono 32 15 3 P) _ (sl_8_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_1_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 11 (by norm_num) P hP).1 (B 11 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 66 33 3 P) (mono 48 24 0 P) (mono 18 9 3 P) _ (sl_8_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_1_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 6 (by norm_num) P hP).1 (B 6 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 66 33 3 P) (mono 0 0 0 P) (mono 66 33 3 P) _ (sl_8_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_2_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 20 (by norm_num) P hP).1 (B 20 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 44 27 3 P) (mono 6 6 0 P) (mono 38 21 3 P) _ (sl_8_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_2_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 23 (by norm_num) P hP).1 (B 23 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 66 33 3 P) (mono 0 0 0 P) (mono 66 33 3 P) _ (sl_8_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_2_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 20 (by norm_num) P hP).1 (B 20 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 44 27 3 P) (mono 21 21 0 P) (mono 23 6 3 P) _ (sl_8_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_3_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 28 (by norm_num) P hP).1 (B 28 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 66 33 3 P) (mono 57 33 0 P) (mono 9 0 3 P) _ (sl_8_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_3_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 26 (by norm_num) P hP).1 (B 26 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 2 2 _ _ (mono 12 12 0 P) (mono 0 0 0 P) (mono 12 12 0 P) _ (sl_8_2 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_4_2 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 12 (by norm_num) P hP).1 (B 12 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 3 3 _ _ (mono 0 0 0 P) (mono 28 12 0 P) (mono 28 12 0 P) _ (sl_8_3 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_4_3 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 27 (by norm_num) P hP).1 (B 27 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 66 33 3 P) (mono 72 39 3 P) (mono 6 6 0 P) _ (sl_8_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_4_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 2 (by norm_num) P hP).1 (B 2 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 44 27 3 P) (mono 30 21 3 P) (mono 14 6 0 P) _ (sl_8_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_4_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 7 (by norm_num) P hP).1 (B 7 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 66 33 3 P) (mono 66 33 3 P) (mono 0 0 0 P) _ (sl_8_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_4_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 0 (by norm_num) P hP).1 (B 0 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 66 33 3 P) (mono 48 24 0 P) (mono 18 9 3 P) _ (sl_8_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_5_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 6 (by norm_num) P hP).1 (B 6 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 44 27 3 P) (mono 26 18 0 P) (mono 18 9 3 P) _ (sl_8_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_5_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 6 (by norm_num) P hP).1 (B 6 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 66 33 3 P) (mono 48 24 0 P) (mono 18 9 3 P) _ (sl_8_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_5_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 6 (by norm_num) P hP).1 (B 6 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 3 3 _ _ (mono 0 0 0 P) (mono 36 18 6 P) (mono 36 18 6 P) _ (sl_8_3 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_6_3 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 13 (by norm_num) P hP).1 (B 13 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 66 33 3 P) (mono 48 24 0 P) (mono 18 9 3 P) _ (sl_8_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_6_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 6 (by norm_num) P hP).1 (B 6 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 44 27 3 P) (mono 26 18 0 P) (mono 18 9 3 P) _ (sl_8_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_6_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 6 (by norm_num) P hP).1 (B 6 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 66 33 3 P) (mono 48 24 0 P) (mono 18 9 3 P) _ (sl_8_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_6_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 6 (by norm_num) P hP).1 (B 6 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 66 33 3 P) (mono 57 33 0 P) (mono 9 0 3 P) _ (sl_8_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_7_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 26 (by norm_num) P hP).1 (B 26 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 44 27 3 P) (mono 35 27 0 P) (mono 9 0 3 P) _ (sl_8_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_7_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 26 (by norm_num) P hP).1 (B 26 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 66 33 3 P) (mono 57 33 0 P) (mono 9 0 3 P) _ (sl_8_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_7_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 26 (by norm_num) P hP).1 (B 26 (by norm_num) P hP).2⟩
  · simp [tieSF] at ht
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 66 33 3 P) (mono 42 18 0 P) (mono 24 15 3 P) _ (sl_8_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_9_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 19 (by norm_num) P hP).1 (B 19 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 5 5 _ _ (mono 44 27 3 P) (mono 0 0 0 P) (mono 44 27 3 P) _ (sl_8_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_9_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 36 (by norm_num) P hP).1 (B 36 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 66 33 3 P) (mono 36 12 0 P) (mono 30 21 3 P) _ (sl_8_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_9_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 33 (by norm_num) P hP).1 (B 33 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 42 18 0 P) (mono 54 30 0 P) (mono 12 12 0 P) _ (sl_9_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_0_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 12 (by norm_num) P hP).1 (B 12 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 0 0 0 P) (mono 12 12 0 P) (mono 12 12 0 P) _ (sl_9_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_0_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 12 (by norm_num) P hP).1 (B 12 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 6 6 _ _ (mono 36 12 0 P) (mono 48 24 0 P) (mono 12 12 0 P) _ (sl_9_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_0_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 12 (by norm_num) P hP).1 (B 12 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 42 18 0 P) (mono 54 30 0 P) (mono 12 12 0 P) _ (sl_9_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_1_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 12 (by norm_num) P hP).1 (B 12 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 0 0 0 P) (mono 12 12 0 P) (mono 12 12 0 P) _ (sl_9_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_1_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 12 (by norm_num) P hP).1 (B 12 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 6 6 _ _ (mono 36 12 0 P) (mono 48 24 0 P) (mono 12 12 0 P) _ (sl_9_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_1_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 12 (by norm_num) P hP).1 (B 12 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 2 2 _ _ (mono 42 18 0 P) (mono 0 0 0 P) (mono 42 18 0 P) _ (sl_9_2 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_2_2 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 24 (by norm_num) P hP).1 (B 24 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 3 3 _ _ (mono 0 0 0 P) (mono 6 6 0 P) (mono 6 6 0 P) _ (sl_9_3 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_2_3 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 2 (by norm_num) P hP).1 (B 2 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 4 4 _ _ (mono 42 18 0 P) (mono 0 0 0 P) (mono 42 18 0 P) _ (sl_9_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_2_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 24 (by norm_num) P hP).1 (B 24 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 0 0 0 P) (mono 6 6 0 P) (mono 6 6 0 P) _ (sl_9_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_2_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 2 (by norm_num) P hP).1 (B 2 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_fwd _ _ 6 6 _ _ (mono 36 12 0 P) (mono 0 0 0 P) (mono 36 12 0 P) _ (sl_9_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_2_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 25 (by norm_num) P hP).1 (B 25 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 42 18 0 P) (mono 63 39 0 P) (mono 21 21 0 P) _ (sl_9_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_3_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 29 (by norm_num) P hP).1 (B 29 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 0 0 0 P) (mono 21 21 0 P) (mono 21 21 0 P) _ (sl_9_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_3_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 29 (by norm_num) P hP).1 (B 29 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 6 6 _ _ (mono 36 12 0 P) (mono 57 33 0 P) (mono 21 21 0 P) _ (sl_9_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_3_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 29 (by norm_num) P hP).1 (B 29 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 42 18 0 P) (mono 72 39 3 P) (mono 30 21 3 P) _ (sl_9_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_4_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 33 (by norm_num) P hP).1 (B 33 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 0 0 0 P) (mono 30 21 3 P) (mono 30 21 3 P) _ (sl_9_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_4_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 33 (by norm_num) P hP).1 (B 33 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 6 6 _ _ (mono 36 12 0 P) (mono 66 33 3 P) (mono 30 21 3 P) _ (sl_9_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_4_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 33 (by norm_num) P hP).1 (B 33 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 42 18 0 P) (mono 48 24 0 P) (mono 6 6 0 P) _ (sl_9_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_5_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 2 (by norm_num) P hP).1 (B 2 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 0 0 0 P) (mono 26 18 0 P) (mono 26 18 0 P) _ (sl_9_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_5_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 34 (by norm_num) P hP).1 (B 34 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 6 6 _ _ (mono 36 12 0 P) (mono 48 24 0 P) (mono 12 12 0 P) _ (sl_9_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_5_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 12 (by norm_num) P hP).1 (B 12 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 42 18 0 P) (mono 48 24 0 P) (mono 6 6 0 P) _ (sl_9_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_6_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 2 (by norm_num) P hP).1 (B 2 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 0 0 0 P) (mono 26 18 0 P) (mono 26 18 0 P) _ (sl_9_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_6_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 34 (by norm_num) P hP).1 (B 34 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 6 6 _ _ (mono 36 12 0 P) (mono 48 24 0 P) (mono 12 12 0 P) _ (sl_9_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_6_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 12 (by norm_num) P hP).1 (B 12 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 42 18 0 P) (mono 57 33 0 P) (mono 15 15 0 P) _ (sl_9_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_7_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 16 (by norm_num) P hP).1 (B 16 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 0 0 0 P) (mono 35 27 0 P) (mono 35 27 0 P) _ (sl_9_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_7_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 35 (by norm_num) P hP).1 (B 35 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 6 6 _ _ (mono 36 12 0 P) (mono 57 33 0 P) (mono 21 21 0 P) _ (sl_9_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_7_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 29 (by norm_num) P hP).1 (B 29 (by norm_num) P hP).2⟩
  · simp only [tieSF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 4 4 _ _ (mono 42 18 0 P) (mono 66 33 3 P) (mono 24 15 3 P) _ (sl_9_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_8_4 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 19 (by norm_num) P hP).1 (B 19 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 5 5 _ _ (mono 0 0 0 P) (mono 44 27 3 P) (mono 44 27 3 P) _ (sl_9_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_8_5 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 36 (by norm_num) P hP).1 (B 36 (by norm_num) P hP).2⟩
    · exact ⟨by norm_num, by norm_num, fun P hP => tz_rev _ _ 6 6 _ _ (mono 36 12 0 P) (mono 66 33 3 P) (mono 30 21 3 P) _ (sl_9_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (sl_8_6 d2 d3 P (hb P hP).1 (hb P hP).2.1 (hb P hP).2.2) (by simp only [mono]; ring) (B 33 (by norm_num) P hP).1 (B 33 (by norm_num) P hP).2⟩
  · simp [tieSF] at ht

theorem htieS_of (d2 d3 : ℝ) {inBase : (Nat → ℝ) → Prop} (hb : ∀ P, inBase P → 0 < P 0 ∧ 0 < P 1 ∧ 0 < P 2) {w0 w1 q0 q1 s0 s1 : ℚ}
    (hbox : ∀ P, inBase P → ((w0 : ℝ) ≤ P 0 ∧ P 0 ≤ (w1 : ℝ)) ∧ ((q0 : ℝ) ≤ P 1 ∧ P 1 ≤ (q1 : ℝ)) ∧ ((s0 : ℝ) ≤ P 2 ∧ P 2 ≤ (s1 : ℝ))) {M0 M1 : Nat → Int}
    (hM : monoOK exF M0 M1 w0 w1 q0 q1 s0 s1 = true) (kd : Fin 10 → ChartKindB) (hn : ∀ a, (kd a).n = 7) (hz : ∀ a P, (kd a).zOf P = zF d2 d3 a P) :
    ∀ (a b : Fin 10), ∀ t ∈ tieSF M0 M1 a b, t.c < (kd a).n ∧ t.c' < (kd b).n ∧ ∀ P, inBase P → TieSHolds t (kd a) (kd b) P := by
  intro a b t ht
  obtain ⟨h1, h2, h3⟩ := htieSF d2 d3 hb hbox hM a b t ht
  rw [hn a, hn b]
  exact ⟨h1, h2, fun P hP => tieSHolds_of_z (hz a P) (hz b P) (h3 P hP)⟩

end

end NPRLC8.PSC.C18FMMF

#print axioms NPRLC8.PSC.C18FMMF.htieSF
#print axioms NPRLC8.PSC.C18FMMF.htieS_of

import T0Box.BN1008w16T640h128pBaseV1
import T0Box.BN1008w16T640h128pP00V1
import T0Box.BN1008w16T640h128pP01V1
import T0Box.BN1008w16T640h128pP02V1
import T0Box.BN1008w16T640h128pP03V1
import T0Box.BN1008w16T640h128pP04V1
import T0Box.BN1008w16T640h128pP05V1
import T0Box.BN1008w16T640h128pP06V1
import T0Box.BN1008w16T640h128pP07V1
import T0Box.BN1008w16T640h128pP08V1
import T0Box.BN1008w16T640h128pP09V1
import T0Box.BN1008w16T640h128pP10V1
import T0Box.BN1008w16T640h128pP11V1
import T0Box.BN1008w16T640h128pPairsV1

/-! T0Box.BN1008w16T640h128pFinalV1 (ttrT0Lean3 py/t0lean_v3.py, 2026-12-23): Case-1 XT t = 0 end-kit box x = -63/512 +- 1/512, t = 1 * (5/64 +- 1/64); P 128, K 6 -/

namespace TTRT0L3.Box_N1008w16T640h128p

open TTR41CX.T1 TTREnd1 TTRGlue1.T0F TTRT0L3
open R147KTTRW.C1NKB

theorem all_ok : ∀ c ∈ classes, ∃ K Kd, checkCC2 128 K Kd (devT bp) bT false c = true :=
  (List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨(List.forall_mem_append.mpr ⟨cl00_ok, cl01_ok⟩), cl02_ok⟩), cl03_ok⟩), cl04_ok⟩), cl05_ok⟩), cl06_ok⟩), cl07_ok⟩), cl08_ok⟩), cl09_ok⟩), cl10_ok⟩), cl11_ok⟩)

/-- the box is covered -/
theorem box_ok : BoxCovered1 C1Chart.XT (-63 / 512 : ℝ) (5 / 64 : ℝ) (1 / 512 : ℝ) (1 / 64 : ℝ) := by
  have h := boxCovered1_t0b base_ok one_ok len_ok all_ok pairs_ok
  have e1 : (Pt.val 128 bp.x0).re = (-63 / 512 : ℝ) := by simp only [bp, Pt.val_re, dv]; norm_num
  have e2 : (Pt.val 128 bp.t0).re = (5 / 64 : ℝ) := by simp only [bp, Pt.val_re, dv]; norm_num
  have e3 : (bp.h : ℝ) / 2 ^ 128 = (1 / 512 : ℝ) := by simp only [bp]; norm_num
  have e4 : (bp.h : ℝ) * 2 ^ bp.k / 2 ^ 128 = (1 / 64 : ℝ) := by simp only [bp]; norm_num
  rw [e1, e2, e3, e4] at h
  exact h

end TTRT0L3.Box_N1008w16T640h128p

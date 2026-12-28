import TTRG2.FarX.Q10r428l950nBaseV1
import TTRG2.FarX.Q10r428l950nP0V1
import TTRG2.FarX.Q10r428l950nP1V1

/-! ttrGlue1 emit_far_box_x1.py = ttrInf1 emit_far_box_v2.py with the package name TTRG2.FarX: 12 roots at infinity on the box p = 0.41845703125 +- 0.00048828125, la = 0.92822265625 +- 0.00048828125 (P 128, K 6) -/

namespace TTRG2.FarX.Q10r428l950n

open TTR41CX TTR41CX.T1 R147KTTR TTREnd1 TTRInf1

theorem all_ok : ∀ c ∈ classes, farCheck 128 6 (boxDev bp) (farBaseT 128 6 294693174213430241384087455685767077316 bp bc) c = true := by
  intro c hc
  simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c00_ok
  · exact c01_ok
  · exact c02_ok
  · exact c03_ok
  · exact c04_ok
  · exact c05_ok
  · exact c06_ok
  · exact c07_ok
  · exact c08_ok
  · exact c09_ok
  · exact c10_ok
  · exact c11_ok

/-- twelve roots at infinity at every corner point with `(p, la)` in this box -/
theorem box_ok {p : TTRPt} {a2 a3 : ℂ} {t g : ℝ} (hc : CornerPt p a2 a3 t g) {r la : ℝ} (hr : 0 < r)
    (htr : t ^ 2 = la * r ^ 3) (hgr : g ^ 2 = 2 - (1 - la) * r ^ 3)
    (hbt : |r - (Pt.val 128 bp.tc).re| ≤ (bp.h : ℝ) / 2 ^ 128)
    (hbg : |(la - (Pt.val 128 bp.gc).re) * 2 ^ bp.k| ≤ (bp.h : ℝ) / 2 ^ 128) : FarAt p a2 a3 t (3 / 2) :=
  farBox_twelve base_ok len_ok all_ok pairs_ok hc hr htr hgr hbt hbg

theorem rect_ok {p : TTRPt} {a2 a3 : ℂ} {t g : ℝ} (hc : CornerPt p a2 a3 t g) {r la : ℝ} (hr : 0 < r)
    (htr : t ^ 2 = la * r ^ 3) (hgr : g ^ 2 = 2 - (1 - la) * r ^ 3)
    (h1 : (107 / 256 : ℝ) ≤ r) (h2 : r ≤ 429 / 1024) (h3 : (475 / 512 : ℝ) ≤ la) (h4 : la ≤ 951 / 1024) : FarAt p a2 a3 t (3 / 2) := by
  refine box_ok hc hr htr hgr ?_ ?_
  · have e1 : (Pt.val 128 bp.tc).re = 857 / 2048 := by simp only [bp, Pt.val_re, dv]; norm_num
    have e2 : ((bp.h : ℕ) : ℝ) / 2 ^ 128 = 1 / 2048 := by simp only [bp]; norm_num
    rw [e1, e2, abs_le]; constructor <;> linarith
  · have e1 : (Pt.val 128 bp.gc).re = 1901 / 2048 := by simp only [bp, Pt.val_re, dv]; norm_num
    have e2 : ((bp.h : ℕ) : ℝ) / 2 ^ 128 = 1 / 2048 := by simp only [bp]; norm_num
    have e3 : (2 : ℝ) ^ bp.k = 1 := by simp only [bp]; norm_num
    rw [e1, e2, e3, abs_le]; constructor <;> linarith

end TTRG2.FarX.Q10r428l950n

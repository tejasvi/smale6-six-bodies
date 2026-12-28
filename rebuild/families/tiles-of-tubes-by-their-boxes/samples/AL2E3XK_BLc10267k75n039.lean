import E3UKBLc10267k75n039
import WE3PBLc10267k75n039
import H2E3HSoundV1
import H2E2CrossV1

set_option maxRecDepth 100000

/-! AL2E3XK_BLc10267k75n039 (hpH2, gen_e3xkill_v2): E3 scope kill (H2E3HKernelV1) on hpAL2's E3 piece E3UKBLc10267k75n039.K3R over `AL2E3Glue.DBox (295/4096 : ℝ) (37/512 : ℝ) (7913/32768 : ℝ) (4005/16384 : ℝ)`: no in-scope KiteSol
with (x2, x3) in that set is an E3 chart point `e3chartMap h Y` with `h != 0`, `h in [-hb, hb]^2 (hb = 4294967296 / 2^36)`, `Y in E3UKBLc10267k75n039.K3R`.
Strips WE3PBLc10267k75n039.P0; kill leaves 1. -/

noncomputable section

namespace AL2E3XK_BLc10267k75n039

open Complex HpureE3Zone2 HpureVirialExterior WallE1 H2E3HK H2E3HSound

noncomputable def x3B : CBall := ⟨16594763776, 16798187520, 0, 0⟩

noncomputable def k_WE3PBLc10267k75n039_P0 : E3HTree := E3HTree.leaf
theorem k_WE3PBLc10267k75n039_P0_ok : checkE3HTree (WE3PBLc10267k75n039.P0.S.Kci 0) (WE3PBLc10267k75n039.P0.S.Kci 1) (WE3PBLc10267k75n039.P0.S.Kci 2) 4949278720 4966055936 WE3PBLc10267k75n039.P0.S.hB WE3PBLc10267k75n039.P0.S.Ku x3B k_WE3PBLc10267k75n039_P0 = true := by decide +kernel

theorem iota_chart (h : ℂ) (Y : Fin 6 → ℂ) :
    H2E3ChartV1.e3chartMap (-h) (AL2E3ZPSound.iotaY Y) = H2E3ChartV1.e3chartMap h Y := by
  funext i; fin_cases i <;> simp [H2E3ChartV1.e3chartMap, AL2E3ZPSound.iotaY]

theorem hB_mem {hB : CBall} (e : hB = CBall.mk (-4294967296) 4294967296 (-4294967296) 4294967296) {h : ℂ}
    (hh1 : ‖h‖ ≤ ((4294967296 : Int) : ℝ) / scR) : CBMem hB h := by
  subst e
  have a := Complex.abs_re_le_norm h
  have b := Complex.abs_im_le_norm h
  have e : ((-4294967296 : Int) : ℝ) / scR = -(((4294967296 : Int) : ℝ) / scR) := by push_cast; ring
  show ((-4294967296 : Int) : ℝ) / scR ≤ h.re ∧ h.re ≤ ((4294967296 : Int) : ℝ) / scR ∧ ((-4294967296 : Int) : ℝ) / scR ≤ h.im ∧
    h.im ≤ ((4294967296 : Int) : ℝ) / scR
  rw [e]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [neg_abs_le h.re]
  · linarith [le_abs_self h.re]
  · linarith [neg_abs_le h.im]
  · linarith [le_abs_self h.im]

theorem kill_one (S : WStrip) (kt : E3HTree)
    (hok : checkE3HTree (S.Kci 0) (S.Kci 1) (S.Kci 2) 4949278720 4966055936 S.hB S.Ku x3B kt = true)
    (eB : S.hB = CBall.mk (-4294967296) 4294967296 (-4294967296) 4294967296)
    (s : KiteSol) (hin : s.InScope) (hx2l : ((4949278720 : Int) : ℝ) / scR ≤ s.x2) (hx2h : s.x2 ≤ ((4966055936 : Int) : ℝ) / scR)
    (hx3 : CBMem x3B (s.x3 : ℂ)) (h : ℂ) (Y : Fin 6 → ℂ) (hh : h ≠ 0) (hh1 : ‖h‖ ≤ ((4294967296 : Int) : ℝ) / scR)
    (hY : Y ∈ AL2E3Glue.K3 S.Kset) (hz : HpureF7PersistBridge.kiteToVec s = H2E3ChartV1.e3chartMap h Y) : False := by
  rcases hY with hA | hA
  · obtain ⟨h0, hs⟩ := hA
    exact e3h_kill_of_chart hok s hin hx2l hx2h hx3 h Y hh (hB_mem eB hh1) h0 (hs 0) (hs 1) (hs 2) hz
  · obtain ⟨h0, hs⟩ := hA
    have hz' : HpureF7PersistBridge.kiteToVec s = H2E3ChartV1.e3chartMap (-h) (AL2E3ZPSound.iotaY Y) := by
      rw [iota_chart]; exact hz
    have hn : ‖-h‖ ≤ ((4294967296 : Int) : ℝ) / scR := by rw [norm_neg]; exact hh1
    exact e3h_kill_of_chart hok s hin hx2l hx2h hx3 (-h) (AL2E3ZPSound.iotaY Y) (neg_ne_zero.mpr hh) (hB_mem eB hn)
      h0 (hs 0) (hs 1) (hs 2) hz'

/-- **E3 kill on the piece over D** -/
theorem kill (s : KiteSol) (hin : s.InScope) (hD : (s.x2, s.x3) ∈ AL2E3Glue.DBox (295/4096 : ℝ) (37/512 : ℝ) (7913/32768 : ℝ) (4005/16384 : ℝ)) (h : ℂ) (Y : Fin 6 → ℂ)
    (hh : h ≠ 0) (hh1 : ‖h‖ ≤ ((4294967296 : Int) : ℝ) / scR) (hY : Y ∈ E3UKBLc10267k75n039.K3R)
    (hz : HpureF7PersistBridge.kiteToVec s = H2E3ChartV1.e3chartMap h Y) : False := by
  simp only [AL2E3Glue.DBox, Set.mem_setOf_eq] at hD
  obtain ⟨d1, d2, d3, d4⟩ := hD
  have e0 : ((4949278720 : Int) : ℝ) / scR = 295/4096 := (by rw [H2E2Cross.scR_val]; norm_num)
  have e1 : ((4966055936 : Int) : ℝ) / scR = 37/512 := (by rw [H2E2Cross.scR_val]; norm_num)
  have e2 : ((16594763776 : Int) : ℝ) / scR = 7913/32768 := (by rw [H2E2Cross.scR_val]; norm_num)
  have e3 : ((16798187520 : Int) : ℝ) / scR = 4005/16384 := (by rw [H2E2Cross.scR_val]; norm_num)
  have hx2l : ((4949278720 : Int) : ℝ) / scR ≤ s.x2 := by rw [e0]; linarith
  have hx2h : s.x2 ≤ ((4966055936 : Int) : ℝ) / scR := by rw [e1]; linarith
  have hx3 : CBMem x3B (s.x3 : ℂ) := by
    show ((16594763776 : Int) : ℝ) / scR ≤ (s.x3 : ℂ).re ∧ (s.x3 : ℂ).re ≤ ((16798187520 : Int) : ℝ) / scR ∧
      ((0 : Int) : ℝ) / scR ≤ (s.x3 : ℂ).im ∧ (s.x3 : ℂ).im ≤ ((0 : Int) : ℝ) / scR
    simp only [Complex.ofReal_re, Complex.ofReal_im, Int.cast_zero, zero_div]
    rw [e2, e3]
    exact ⟨by linarith, by linarith, le_rfl, le_rfl⟩
  simp only [E3UKBLc10267k75n039.K3R] at hY
  exact kill_one WE3PBLc10267k75n039.P0.S k_WE3PBLc10267k75n039_P0 k_WE3PBLc10267k75n039_P0_ok rfl s hin hx2l hx2h hx3 h Y hh hh1 hY hz

theorem negB {h : ℂ} (hb : CBMem (CBall.mk (-4294967296) 4294967296 (-4294967296) 4294967296) h) : CBMem (CBall.mk (-4294967296) 4294967296 (-4294967296) 4294967296) (-h) := by
  have hb' : ((-4294967296 : Int) : ℝ) / scR ≤ h.re ∧ h.re ≤ ((4294967296 : Int) : ℝ) / scR ∧ ((-4294967296 : Int) : ℝ) / scR ≤ h.im ∧
      h.im ≤ ((4294967296 : Int) : ℝ) / scR := hb
  have e : ((-4294967296 : Int) : ℝ) / scR = -(((4294967296 : Int) : ℝ) / scR) := by push_cast; ring
  obtain ⟨a1, a2, a3, a4⟩ := hb'
  show ((-4294967296 : Int) : ℝ) / scR ≤ (-h).re ∧ (-h).re ≤ ((4294967296 : Int) : ℝ) / scR ∧ ((-4294967296 : Int) : ℝ) / scR ≤ (-h).im ∧
    (-h).im ≤ ((4294967296 : Int) : ℝ) / scR
  rw [e] at a1 a3 ⊢
  simp only [Complex.neg_re, Complex.neg_im]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem kill_oneB (S : WStrip) (kt : E3HTree)
    (hok : checkE3HTree (S.Kci 0) (S.Kci 1) (S.Kci 2) 4949278720 4966055936 S.hB S.Ku x3B kt = true)
    (eB : S.hB = CBall.mk (-4294967296) 4294967296 (-4294967296) 4294967296)
    (s : KiteSol) (hin : s.InScope) (hx2l : ((4949278720 : Int) : ℝ) / scR ≤ s.x2) (hx2h : s.x2 ≤ ((4966055936 : Int) : ℝ) / scR)
    (hx3 : CBMem x3B (s.x3 : ℂ)) (h : ℂ) (Y : Fin 6 → ℂ) (hh : h ≠ 0) (hhB : CBMem S.hB h)
    (hY : Y ∈ AL2E3Glue.K3 S.Kset) (hz : HpureF7PersistBridge.kiteToVec s = H2E3ChartV1.e3chartMap h Y) : False := by
  rcases hY with hA | hA
  · obtain ⟨h0, hs⟩ := hA
    exact e3h_kill_of_chart hok s hin hx2l hx2h hx3 h Y hh hhB h0 (hs 0) (hs 1) (hs 2) hz
  · obtain ⟨h0, hs⟩ := hA
    have hz' : HpureF7PersistBridge.kiteToVec s = H2E3ChartV1.e3chartMap (-h) (AL2E3ZPSound.iotaY Y) := by
      rw [iota_chart]; exact hz
    have hnB : CBMem S.hB (-h) := by rw [eB] at hhB ⊢; exact negB hhB
    exact e3h_kill_of_chart hok s hin hx2l hx2h hx3 (-h) (AL2E3ZPSound.iotaY Y) (neg_ne_zero.mpr hh) hnB
      h0 (hs 0) (hs 1) (hs 2) hz'

/-- **E3 kill on the piece over D, h in the strip box (CBMem form, for PieceFacts.kill)** -/
theorem killB (s : KiteSol) (hin : s.InScope) (hD : (s.x2, s.x3) ∈ AL2E3Glue.DBox (295/4096 : ℝ) (37/512 : ℝ) (7913/32768 : ℝ) (4005/16384 : ℝ)) (h : ℂ) (Y : Fin 6 → ℂ)
    (hh : h ≠ 0) (hhB : CBMem WE3PBLc10267k75n039.P0.S.hB h) (hY : Y ∈ E3UKBLc10267k75n039.K3R)
    (hz : HpureF7PersistBridge.kiteToVec s = H2E3ChartV1.e3chartMap h Y) : False := by
  simp only [AL2E3Glue.DBox, Set.mem_setOf_eq] at hD
  obtain ⟨d1, d2, d3, d4⟩ := hD
  have e0 : ((4949278720 : Int) : ℝ) / scR = 295/4096 := (by rw [H2E2Cross.scR_val]; norm_num)
  have e1 : ((4966055936 : Int) : ℝ) / scR = 37/512 := (by rw [H2E2Cross.scR_val]; norm_num)
  have e2 : ((16594763776 : Int) : ℝ) / scR = 7913/32768 := (by rw [H2E2Cross.scR_val]; norm_num)
  have e3 : ((16798187520 : Int) : ℝ) / scR = 4005/16384 := (by rw [H2E2Cross.scR_val]; norm_num)
  have hx2l : ((4949278720 : Int) : ℝ) / scR ≤ s.x2 := by rw [e0]; linarith
  have hx2h : s.x2 ≤ ((4966055936 : Int) : ℝ) / scR := by rw [e1]; linarith
  have hx3 : CBMem x3B (s.x3 : ℂ) := by
    show ((16594763776 : Int) : ℝ) / scR ≤ (s.x3 : ℂ).re ∧ (s.x3 : ℂ).re ≤ ((16798187520 : Int) : ℝ) / scR ∧
      ((0 : Int) : ℝ) / scR ≤ (s.x3 : ℂ).im ∧ (s.x3 : ℂ).im ≤ ((0 : Int) : ℝ) / scR
    simp only [Complex.ofReal_re, Complex.ofReal_im, Int.cast_zero, zero_div]
    rw [e2, e3]
    exact ⟨by linarith, by linarith, le_rfl, le_rfl⟩
  simp only [E3UKBLc10267k75n039.K3R] at hY
  exact kill_oneB WE3PBLc10267k75n039.P0.S k_WE3PBLc10267k75n039_P0 k_WE3PBLc10267k75n039_P0_ok rfl s hin hx2l hx2h hx3 h Y hh hhB hY hz

end AL2E3XK_BLc10267k75n039

#print axioms AL2E3XK_BLc10267k75n039.kill
#print axioms AL2E3XK_BLc10267k75n039.killB

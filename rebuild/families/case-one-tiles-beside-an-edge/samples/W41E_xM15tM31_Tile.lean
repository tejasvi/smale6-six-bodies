import W41E_xM15tM31_Degen
import W41E_tm75h_Root
import W41E_tm8h_Root
import W41E_BridgeSwap

namespace W41E.W41E_xM15tM31_Tile
open TTR41CX.T1 R147KTTR R147KTTRW.C1NKB W41E.W41E_xM15tM31_Degen

theorem x0_re : (Pt.val 128 x0).re = -15 / 32 := by
  simp [x0, p10, Pt.val, dv]; norm_num
theorem t0_re : (Pt.val 128 t0).re = -31 / 32 := by
  simp [t0, p10, Pt.val, dv]; norm_num
theorem dx_val : ((dx : Real) / (2 : Real) ^ 128) = 1 / 32 := by
  simp [dx]; norm_num
theorem dt_val : ((dt : Real) / (2 : Real) ^ 128) = 1 / 32 := by
  simp [dt]; norm_num

theorem tile : BoxCovered1 C1Chart.XT (-15 / 32) (-31 / 32) (1 / 32) (1 / 32) := by
  intro p x y hp hin
  have hxb : |x - (-15 / 32)| <= 1 / 32 := hin.1
  have htb : |1 / y - (-31 / 32)| <= 1 / 32 := hin.2
  rcases abs_le.mp hxb with ⟨hx1, hx2⟩
  rcases abs_le.mp htb with ⟨ht1, ht2⟩
  have hy_neg : y < 0 := by
    by_contra hge; push Not at hge
    have : 0 <= 1 / y := one_div_nonneg.mpr hge; linarith
  have hy_le : y <= -1 := by
    have h1 : -1 <= 1 / y := by linarith
    have := (le_div_iff_of_neg hy_neg).mp h1; linarith
  have hy_ne : y ≠ -1 := by rcases hp.2.2.2.1.2.2.1 with h | h <;> linarith
  have hy_lt : y < -1 := lt_of_le_of_ne hy_le hy_ne
  have hy_lo : -(16 / 15) <= y := by
    have h1 : 1 / y <= -(15 / 16) := by linarith
    have := (div_le_iff_of_neg hy_neg).mp h1; linarith
  have hs3 : Not ((p.P25 / p.P35) ^ 3 = 1) := by
    exact W41E.tileDegenOK_T_sound (by decide) (by decide) ok hp hy_lt (by
      show |x - (Pt.val 128 x0).re| <= (dx : Real) / (2 : Real) ^ 128 /\ |1 / y - (Pt.val 128 t0).re| <= (dt : Real) / (2 : Real) ^ 128
      rw [x0_re, t0_re, dx_val, dt_val]
      exact And.intro (abs_le.mpr (And.intro (by linarith) (by linarith))) (abs_le.mpr (And.intro (by linarith) (by linarith))))
  have hx_neg : x < 0 := by linarith
  have hinv_lo : (-16 / 7) <= 1 / x := by
    rw [le_div_iff_of_neg hx_neg]; linarith
  have hinv_hi : 1 / x <= (-2) := by
    rw [div_le_iff_of_neg hx_neg]; linarith
  have hT := W41E.case1Pt_swap_tupR hp hy_lt hs3
  rcases le_total (1 / x) (-32 / 15) with hm0 | hm0
  · exact absurd hT (C41Edge.W41E_tm75h_tile hy_lt hy_lo (by linarith) (by linarith))
  · exact absurd hT (C41Edge.W41E_tm8h_tile hy_lt hy_lo (by linarith) (by linarith))

end W41E.W41E_xM15tM31_Tile

import RC.HOChainC4
import RCC147.Q2p_r99.Box0
import RCC147.Q2p_r99.Box1
import RCC147.Q2p_r99.Box2

/-! partc4 high-order window (version 4, caseII_E2w_pos_v1.py, no saturation layer): branch Q2p_r99, c from -1/4 down to -31/64, 3 boxes (m 10, q 5) -/

namespace RouteC.RCC147_Q2p_r99

open RouteC RouteC.RCC147_Prog_E2wPos

noncomputable def bs : List HBox := [B0.b, B1.b, B2.b]

theorem pairs_ok : chkPairsHb bs = true := by decide +kernel

theorem all_ok : ∀ x ∈ bs, chkHB 24 10 5 prog outs x = true := by
  intro x hx
  simp only [bs, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact B0.box_ok
  · exact B1.box_ok
  · exact B2.box_ok

/-- Every `c` of the window has a zero of the (realified) system in the `K`-region of a covering box, unique in its
`r`-region. -/
theorem window (c : ℝ) (h1 : cLoH B2.b ≤ c) (h2 : c ≤ cHiH B0.b) :
    ∃ x ∈ bs, cLoH x ≤ c ∧ c ≤ cHiH x ∧
      ∃ z : Fin 24 → ℝ, InRegion 24 x x.K c z ∧ (∀ j : Fin 24, sysF (24 + 1) prog outs j (ext 24 z c) = 0) ∧
        ∀ z' : Fin 24 → ℝ, InRegion 24 x x.r c z' → (∀ j : Fin 24, sysF (24 + 1) prog outs j (ext 24 z' c) = 0) → z' = z :=
  windowHb (by norm_num) (by norm_num) B0.b [B1.b, B2.b] all_ok (chkPairsHb_chn _ _ pairs_ok) c
    (by simpa using h1) h2

#print axioms window

end RouteC.RCC147_Q2p_r99

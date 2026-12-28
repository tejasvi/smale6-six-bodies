import C143BII.PZII.S219.G
import C143BII.ProdII.S219.L2

set_option Elab.async false
set_option maxRecDepth 100000

namespace C143BII.PZII.S219

open Set C143ESC.TM C143ESC.Pack C143ONRA.EscTube C143TM2H.PZ C143PZH.Prod

theorem ns_eq : C143ESC.ProdII.S219.nsII = C143BII.PZII.S219.ns := by decide +kernel

theorem hax : (0 : ℝ) < ((C143ESC.ProdII.S219.S0 - C143ESC.ProdII.S219.HS : ℤ) : ℝ) / (C143ESC.TM.SC : ℝ) := by
  norm_num [C143ESC.ProdII.S219.S0, C143ESC.ProdII.S219.HS, C143ESC.TM.SC]

theorem hay : (0 : ℝ) < ((C143ESC.ProdII.S219.ayQ : ℚ) : ℝ) := by
  norm_num [C143ESC.ProdII.S219.ayQ]

/-- the `hpz` of C143ESC.ProdII.S219.fam_of_hpz (c143kit1 SlabAsm PZfacts), exactly its hypothesis type -/
theorem hpz : ∀ n ∈ C143ESC.ProdII.S219.nsII, C143ESC.SlabAsm.PZfacts chartII C143ESC.ProdII.S219.axR C143ESC.ProdII.S219.bxR (C143ESC.ProdII.S219.ayQ : ℝ) (C143ESC.ProdII.S219.byQ : ℝ) (C143ESC.Pack3.toPG3 (decode n)) := by
  rw [ns_eq]
  exact hpzG _ _ _ _ hax hay (fun x hx => hx)

end C143BII.PZII.S219

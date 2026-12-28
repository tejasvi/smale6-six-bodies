import HRA2N.G1__201.Cells0

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 200000
set_option Elab.async false

/-! # HRA2N.G1__201.Cov: the 2 cell pieces of box G1:201 and their cover of the piece box (hpAL1RA2 emit_np_v2; d3asm1 option (a)) -/

namespace HRA2N.G1__201

open HA1.GK L8B.F1.Iv CHTail.LC D3Mult.D3Inst CHTail.URoot D3TH2.Fibre2 CHTail.GK CHTail.Twin HAL1.LP1
  HAL1.LP1.CERQ HRA1.RA HRA1.LP1C HRA2.CS HRA2.PPM HRA2.NP

noncomputable section

/-- the cell pieces, in the manifest's (npcCore1's) cell order -/
def pieces : Fin 2 → RGK1.D3G.PieceC (D3ASM1.Core.LeadCoreSU 1) := fun x =>
  if x.val = 0 then HRA2N.G1__201.C0L.piece else
  HRA2N.G1__201.C0R.piece

theorem pieces_eq0 : pieces ⟨0, by decide⟩ = HRA2N.G1__201.C0L.piece := by
  simp [pieces]
theorem pieces_eq1 : pieces ⟨1, by decide⟩ = HRA2N.G1__201.C0R.piece := by
  simp [pieces]

/-- **the cover**: every base point of the piece box lies in the base of one cell piece -/
theorem cover (P : Nat → ℝ) (hb : basePMA true P)
    (l0 : ((Int.ofNat (nat_lit 0) : Int) : ℝ) / ((SC : Int) : ℝ) ≤ P 0) (u0 : P 0 ≤ ((Int.ofNat (nat_lit 75557863725914323419136) : Int) : ℝ) / ((SC : Int) : ℝ)) (l1 : ((Int.negSucc (nat_lit 100743866339615123177471) : Int) : ℝ) / ((SC : Int) : ℝ) ≤ P 1) (u1 : P 1 ≤ ((Int.ofNat (nat_lit 0) : Int) : ℝ) / ((SC : Int) : ℝ)) (l2 : ((Int.negSucc (nat_lit 18889465931478580854783) : Int) : ℝ) / ((SC : Int) : ℝ) ≤ P 2) (u2 : P 2 ≤ ((Int.ofNat (nat_lit 283341988972178712821760) : Int) : ℝ) / ((SC : Int) : ℝ)) :
    ∃ x : Fin 2, (pieces x).inBase P := by
  by_cases s0 : P 0 ≤ ((Int.ofNat (nat_lit 37778931862957161709568) : Int) : ℝ) / ((SC : Int) : ℝ)
  · refine ⟨⟨0, by decide⟩, ?_⟩
    rw [pieces_eq0]
    exact HRA2N.G1__201.C0L.cellIn P hb l0 s0 l1 u1 l2 u2
  · have r0 : ((Int.ofNat (nat_lit 37778931862957161709568) : Int) : ℝ) / ((SC : Int) : ℝ) ≤ P 0 := le_of_lt (not_le.mp s0)
    refine ⟨⟨1, by decide⟩, ?_⟩
    rw [pieces_eq1]
    exact HRA2N.G1__201.C0R.cellIn P hb r0 u0 l1 u1 l2 u2

end

end HRA2N.G1__201

#print axioms HRA2N.G1__201.cover


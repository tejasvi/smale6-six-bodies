import NPAMMF1.RouteFMV1
import NPAMM1.RouteCellMV2
import NPAMM1.RouteLvlMV3
import NPA1.M4.K01.B0001
import NPAMMF1.CFmW0.P300.Piece
import NPAMMF1.CFmW0.P301.Piece
import NPAMMF1.CFmW0.P302.Piece
import NPAMMF1.CFmW0.P400.Piece
import NPAMMF1.CFmW0.P401.Piece
import NPAMMF1.CFmW0.P402.Piece

set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false

/-! # NPAMMF1.RRaM.B0001L000001_aba (npaMMF1 npamm_route_emit_fm_v1): Fm-slot owner of npAkit1 MM CORNER leaf NPA1.M4.K01.B0001.L000001_aba.leaf over the w-split v5 grid NPAMMF1.CFmW* -/

namespace NPAMMF1.RRaM.B0001L000001_aba

open CHTail.LC NPAMM1.FNR NPAMMF1.FFM

/-- the Fm pieces of the non-empty cells meeting the leaf, read at the router parameter -/
noncomputable def pcFm : Fin 6 → RGK1.D3G.PieceC (LeadCoreS 1)
  | ⟨0, _⟩ => pieceR NPAMMF1.CFmW0.P300.piece
  | ⟨1, _⟩ => pieceR NPAMMF1.CFmW0.P301.piece
  | ⟨2, _⟩ => pieceR NPAMMF1.CFmW0.P302.piece
  | ⟨3, _⟩ => pieceR NPAMMF1.CFmW0.P400.piece
  | ⟨4, _⟩ => pieceR NPAMMF1.CFmW0.P401.piece
  | ⟨5, _⟩ => pieceR NPAMMF1.CFmW0.P402.piece
  | ⟨_ + 6, h⟩ => absurd h (by omega)

/-- **Fm owner**: every base of the leaf whose u-pair passes the Fm router test is owned by one of the cell pieces -/
theorem ownFm (b : LBase) (hReg : NPA1.M4.K01.B0001.L000001_aba.leaf.Reg (RGK1.D3E2.ofBase b))
    (hT : NPA1.M4.K01.B0001.L000001_aba.leaf.T 3 (NPA1.M4.K01.B0001.L000001_aba.leaf.Pof b) (b.u2, b.u3)) :
    ∃ P, (D3ASM1.Union.PieceC.unionF pcFm).inBase P ∧ (D3ASM1.Union.PieceC.unionF pcFm).Rel P b ∧
      (D3ASM1.Union.PieceC.unionF pcFm).memU P (b.u2, b.u3) := by
  have hR : NPA1.CornerLeaf.RegC false false (0 : ℚ) (1 / 1024 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (3 / 8 : ℚ) (RGK1.D3E2.ofBase b) := hReg
  have hT' : NPA1.CornerLeaf.TF NPA1.M4.K01.B0001.L000001_aba.DFm (NPA1.CornerLeaf.PofC b) (b.u2, b.u3) := hT
  apply D3ASM1.Union.own_unionF
  obtain ⟨hC, hs0', hs1', hr0', hr1', hT0', hT1'⟩ := id hR
  have hm1 : 0 < b.m1 := hC.hm1
  have hs0l : ((0 : ℚ) : ℝ) ^ 2 ≤ b.m1 := hs0'
  have hs1u : b.m1 ≤ ((1 / 1024 : ℚ) : ℝ) ^ 2 := hs1'
  have hr0l : ((1 : ℚ) : ℝ) * b.m1 ≤ b.m2 := hr0'
  have hr1u : b.m2 ≤ ((2 : ℚ) : ℝ) * b.m1 := hr1'
  have hT3l : ((1 / 4 : ℚ) : ℝ) ≤ b.t ^ 3 := hT0'
  have hT3u : b.t ^ 3 ≤ ((3 / 8 : ℚ) : ℝ) := hT1'
  have ht : 0 < b.t := t_pos_of_cube (by norm_num) hT3l
  have tlo : ((31 / 50 : ℚ) : ℝ) ≤ b.t := tlo_of b.t _ _ ht (by norm_num) hT3l (by norm_num)
  have thi : b.t ≤ ((37 / 50 : ℚ) : ℝ) := thi_of b.t _ _ ht (by norm_num) hT3u (by norm_num)
  have cwA : ((0 : ℚ) : ℝ) ^ 12 ≤ b.m2 := cw0_of b.m1 b.m2 _ _ _ hs0l hr0l (by norm_num) (by norm_num)
  have cwB : b.m2 ≤ ((3 / 8 : ℚ) : ℝ) ^ 12 := cw_of b.m1 b.m2 _ _ _ hs1u hr1u (by norm_num) (by norm_num)
  have qlo0 : ((117 / 125 : ℚ) : ℝ) ^ 12 * b.m2 ≤ b.m1 := qlo_of b.m1 b.m2 _ _ hm1.le (by positivity) hr1u (by norm_num)
  have qhi0 : b.m1 ≤ ((1 : ℚ) : ℝ) ^ 12 * b.m2 := qhi_of b.m1 b.m2 _ _ hm1.le (by positivity) hr0l (by norm_num)
  by_cases hq0_0 : b.m1 ≤ ((121 / 125 : ℚ) : ℝ) ^ 12 * b.m2
  · by_cases ht0_3_0 : b.t ≤ ((33 / 50 : ℚ) : ℝ)
    · have hB : NPAMM1.FNR.boxOK2 (0 : ℚ) (3 / 8 : ℚ) (117 / 125 : ℚ) (121 / 125 : ℚ) (31 / 50 : ℚ) (33 / 50 : ℚ) = true := by decide +kernel
      have hO := hown_NR3 NPAMMF1.CFmW0.P300.piece hB rfl rfl (0 : ℚ) (1 / 1024 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (3 / 8 : ℚ) (by norm_num) b hR cwA cwB qlo0 hq0_0 tlo ht0_3_0
      exact ⟨⟨0, by norm_num⟩, NPA1.CornerLeaf.PofC b, hO.1, hO.2,
        hmemI_FM3 NPAMMF1.CFmW0.P300.piece hB NPAMMF1.CFmW0.P300.U NPAMMF1.CFmW0.P300.U.pc rfl rfl rfl NPA1.M4.K01.B0001.L000001_aba.DFm rfl false (0 : ℚ) (1 / 1024 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (3 / 8 : ℚ) (1 : ℚ) (388736063997 / 274877906944 : ℚ)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPA1.M4.K01.B0001.L000001_aba.bFm
          (fun t : Nat => if t = 0 then (0 : ℚ) else if t = 1 then (3814697265625 / 3138428376721 : ℚ) else (1 / 4 : ℚ))
          (fun t : Nat => if t = 0 then (1 / 1024 : ℚ) else if t = 1 then (388736063997 / 274877906944 : ℚ) else (35937 / 125000 : ℚ))
          (by decide +kernel) (by decide +kernel) (by decide +kernel) b hR hO.1 hO.2 hT'⟩
    · have ht0_3_0' := le_of_not_le' ht0_3_0
      by_cases ht0_3_1 : b.t ≤ ((7 / 10 : ℚ) : ℝ)
      · have hB : NPAMM1.FNR.boxOK2 (0 : ℚ) (3 / 8 : ℚ) (117 / 125 : ℚ) (121 / 125 : ℚ) (33 / 50 : ℚ) (7 / 10 : ℚ) = true := by decide +kernel
        have hO := hown_NR3 NPAMMF1.CFmW0.P301.piece hB rfl rfl (0 : ℚ) (1 / 1024 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (3 / 8 : ℚ) (by norm_num) b hR cwA cwB qlo0 hq0_0 ht0_3_0' ht0_3_1
        exact ⟨⟨1, by norm_num⟩, NPA1.CornerLeaf.PofC b, hO.1, hO.2,
          hmemI_FM3 NPAMMF1.CFmW0.P301.piece hB NPAMMF1.CFmW0.P301.U NPAMMF1.CFmW0.P301.U.pc rfl rfl rfl NPA1.M4.K01.B0001.L000001_aba.DFm rfl false (0 : ℚ) (1 / 1024 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (3 / 8 : ℚ) (1 : ℚ) (388736063997 / 274877906944 : ℚ)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPA1.M4.K01.B0001.L000001_aba.bFm
            (fun t : Nat => if t = 0 then (0 : ℚ) else if t = 1 then (3814697265625 / 3138428376721 : ℚ) else (35937 / 125000 : ℚ))
            (fun t : Nat => if t = 0 then (1 / 1024 : ℚ) else if t = 1 then (388736063997 / 274877906944 : ℚ) else (343 / 1000 : ℚ))
            (by decide +kernel) (by decide +kernel) (by decide +kernel) b hR hO.1 hO.2 hT'⟩
      · have ht0_3_1' := le_of_not_le' ht0_3_1
        have hB : NPAMM1.FNR.boxOK2 (0 : ℚ) (3 / 8 : ℚ) (117 / 125 : ℚ) (121 / 125 : ℚ) (7 / 10 : ℚ) (37 / 50 : ℚ) = true := by decide +kernel
        have hO := hown_NR3 NPAMMF1.CFmW0.P302.piece hB rfl rfl (0 : ℚ) (1 / 1024 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (3 / 8 : ℚ) (by norm_num) b hR cwA cwB qlo0 hq0_0 ht0_3_1' thi
        exact ⟨⟨2, by norm_num⟩, NPA1.CornerLeaf.PofC b, hO.1, hO.2,
          hmemI_FM3 NPAMMF1.CFmW0.P302.piece hB NPAMMF1.CFmW0.P302.U NPAMMF1.CFmW0.P302.U.pc rfl rfl rfl NPA1.M4.K01.B0001.L000001_aba.DFm rfl false (0 : ℚ) (1 / 1024 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (3 / 8 : ℚ) (1 : ℚ) (388736063997 / 274877906944 : ℚ)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPA1.M4.K01.B0001.L000001_aba.bFm
            (fun t : Nat => if t = 0 then (0 : ℚ) else if t = 1 then (3814697265625 / 3138428376721 : ℚ) else (343 / 1000 : ℚ))
            (fun t : Nat => if t = 0 then (1 / 1024 : ℚ) else if t = 1 then (388736063997 / 274877906944 : ℚ) else (3 / 8 : ℚ))
            (by decide +kernel) (by decide +kernel) (by decide +kernel) b hR hO.1 hO.2 hT'⟩
  · have hq0_0' := le_of_not_le' hq0_0
    by_cases ht0_4_0 : b.t ≤ ((33 / 50 : ℚ) : ℝ)
    · have hB : NPAMM1.FNR.boxOK2 (0 : ℚ) (3 / 8 : ℚ) (121 / 125 : ℚ) (1 : ℚ) (31 / 50 : ℚ) (33 / 50 : ℚ) = true := by decide +kernel
      have hO := hown_NR3 NPAMMF1.CFmW0.P400.piece hB rfl rfl (0 : ℚ) (1 / 1024 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (3 / 8 : ℚ) (by norm_num) b hR cwA cwB hq0_0' qhi0 tlo ht0_4_0
      exact ⟨⟨3, by norm_num⟩, NPA1.CornerLeaf.PofC b, hO.1, hO.2,
        hmemI_FM3 NPAMMF1.CFmW0.P400.piece hB NPAMMF1.CFmW0.P400.U NPAMMF1.CFmW0.P400.U.pc rfl rfl rfl NPA1.M4.K01.B0001.L000001_aba.DFm rfl false (0 : ℚ) (1 / 1024 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (3 / 8 : ℚ) (1 : ℚ) (388736063997 / 274877906944 : ℚ)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPA1.M4.K01.B0001.L000001_aba.bFm
          (fun t : Nat => if t = 0 then (0 : ℚ) else if t = 1 then (1 : ℚ) else (1 / 4 : ℚ))
          (fun t : Nat => if t = 0 then (1 / 1024 : ℚ) else if t = 1 then (3814697265625 / 3138428376721 : ℚ) else (35937 / 125000 : ℚ))
          (by decide +kernel) (by decide +kernel) (by decide +kernel) b hR hO.1 hO.2 hT'⟩
    · have ht0_4_0' := le_of_not_le' ht0_4_0
      by_cases ht0_4_1 : b.t ≤ ((7 / 10 : ℚ) : ℝ)
      · have hB : NPAMM1.FNR.boxOK2 (0 : ℚ) (3 / 8 : ℚ) (121 / 125 : ℚ) (1 : ℚ) (33 / 50 : ℚ) (7 / 10 : ℚ) = true := by decide +kernel
        have hO := hown_NR3 NPAMMF1.CFmW0.P401.piece hB rfl rfl (0 : ℚ) (1 / 1024 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (3 / 8 : ℚ) (by norm_num) b hR cwA cwB hq0_0' qhi0 ht0_4_0' ht0_4_1
        exact ⟨⟨4, by norm_num⟩, NPA1.CornerLeaf.PofC b, hO.1, hO.2,
          hmemI_FM3 NPAMMF1.CFmW0.P401.piece hB NPAMMF1.CFmW0.P401.U NPAMMF1.CFmW0.P401.U.pc rfl rfl rfl NPA1.M4.K01.B0001.L000001_aba.DFm rfl false (0 : ℚ) (1 / 1024 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (3 / 8 : ℚ) (1 : ℚ) (388736063997 / 274877906944 : ℚ)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPA1.M4.K01.B0001.L000001_aba.bFm
            (fun t : Nat => if t = 0 then (0 : ℚ) else if t = 1 then (1 : ℚ) else (35937 / 125000 : ℚ))
            (fun t : Nat => if t = 0 then (1 / 1024 : ℚ) else if t = 1 then (3814697265625 / 3138428376721 : ℚ) else (343 / 1000 : ℚ))
            (by decide +kernel) (by decide +kernel) (by decide +kernel) b hR hO.1 hO.2 hT'⟩
      · have ht0_4_1' := le_of_not_le' ht0_4_1
        have hB : NPAMM1.FNR.boxOK2 (0 : ℚ) (3 / 8 : ℚ) (121 / 125 : ℚ) (1 : ℚ) (7 / 10 : ℚ) (37 / 50 : ℚ) = true := by decide +kernel
        have hO := hown_NR3 NPAMMF1.CFmW0.P402.piece hB rfl rfl (0 : ℚ) (1 / 1024 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (3 / 8 : ℚ) (by norm_num) b hR cwA cwB hq0_0' qhi0 ht0_4_1' thi
        exact ⟨⟨5, by norm_num⟩, NPA1.CornerLeaf.PofC b, hO.1, hO.2,
          hmemI_FM3 NPAMMF1.CFmW0.P402.piece hB NPAMMF1.CFmW0.P402.U NPAMMF1.CFmW0.P402.U.pc rfl rfl rfl NPA1.M4.K01.B0001.L000001_aba.DFm rfl false (0 : ℚ) (1 / 1024 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (3 / 8 : ℚ) (1 : ℚ) (388736063997 / 274877906944 : ℚ)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPA1.M4.K01.B0001.L000001_aba.bFm
            (fun t : Nat => if t = 0 then (0 : ℚ) else if t = 1 then (1 : ℚ) else (343 / 1000 : ℚ))
            (fun t : Nat => if t = 0 then (1 / 1024 : ℚ) else if t = 1 then (3814697265625 / 3138428376721 : ℚ) else (3 / 8 : ℚ))
            (by decide +kernel) (by decide +kernel) (by decide +kernel) b hR hO.1 hO.2 hT'⟩

end NPAMMF1.RRaM.B0001L000001_aba

#print axioms NPAMMF1.RRaM.B0001L000001_aba.ownFm

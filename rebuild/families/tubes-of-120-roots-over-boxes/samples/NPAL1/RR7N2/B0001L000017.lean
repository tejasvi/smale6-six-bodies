import NPAL1.RouteCellV2
import NPAL1.RouteLvlV3
import NPA1.V.PM5.B0001
import NPAL1.PR5CN2W1022.P300.Piece
import NPAL1.PR5CN2W1022.P301.Piece
import NPAL1.PR6SN2W46.P300.Piece
import NPAL1.PR6SN2W46.P301.Piece
import NPAL1.PR6SN2W47.P300.Piece
import NPAL1.PR6SN2W47.P301.Piece

set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false

/-! # NPAL1.RR7N2.B0001L000017 (npaTailSlab3 npa_route_emit_s3_v1 = npaLean1 npa_route_emit_v14 over an irregular piece set): N2-slot owner of npAkit1's CORNER leaf NPA1.V.PM5.B0001.L000017.leaf -/

namespace NPAL1.RR7N2.B0001L000017

open CHTail.LC NPAL1.FNR

/-- the N2 pieces meeting the leaf, read at the router parameter -/
noncomputable def pcN2 : Fin 6 → RGK1.D3G.PieceC (D3ASM1.Core.LeadCoreSU 1)
  | ⟨0, _⟩ => pieceR NPAL1.PR5CN2W1022.P300.piece
  | ⟨1, _⟩ => pieceR NPAL1.PR5CN2W1022.P301.piece
  | ⟨2, _⟩ => pieceR NPAL1.PR6SN2W46.P300.piece
  | ⟨3, _⟩ => pieceR NPAL1.PR6SN2W46.P301.piece
  | ⟨4, _⟩ => pieceR NPAL1.PR6SN2W47.P300.piece
  | ⟨5, _⟩ => pieceR NPAL1.PR6SN2W47.P301.piece
  | ⟨_ + 6, h⟩ => absurd h (by omega)

/-- **N2 owner**: every base of the leaf whose u-pair passes the N2 router test is owned by one of the pieces -/
theorem ownN2 (b : LBase) (hReg : NPA1.V.PM5.B0001.L000017.leaf.Reg (RGK1.D3E2.ofBase b))
    (hT : NPA1.V.PM5.B0001.L000017.leaf.T 1 (NPA1.V.PM5.B0001.L000017.leaf.Pof b) (b.u2, b.u3)) :
    ∃ P, (D3ASM1.Union.PieceC.unionF pcN2).inBase P ∧ (D3ASM1.Union.PieceC.unionF pcN2).Rel P b ∧
      (D3ASM1.Union.PieceC.unionF pcN2).memU P (b.u2, b.u3) := by
  have hR : NPA1.CornerLeaf.RegC true false (1 / 8 : ℚ) (5 / 32 : ℚ) (1 : ℚ) (5 / 4 : ℚ) (1 / 4 : ℚ) (17 / 64 : ℚ) (RGK1.D3E2.ofBase b) := hReg
  have hT' : NPA1.CornerLeaf.TN NPA1.V.PM5.B0001.L000017.DN2 true (NPA1.CornerLeaf.PofC b) (b.u2, b.u3) := hT
  apply D3ASM1.Union.own_unionF
  obtain ⟨hC, hs0', hs1', hr0', hr1', hT0', hT1'⟩ := id hR
  have hm1 : 0 < b.m1 := hC.hm1
  have hs0l : ((1 / 8 : ℚ) : ℝ) ^ 2 ≤ b.m1 := hs0'
  have hs1u : b.m1 ≤ ((5 / 32 : ℚ) : ℝ) ^ 2 := hs1'
  have hr0l : ((1 : ℚ) : ℝ) * b.m1 ≤ b.m2 := hr0'
  have hr1u : b.m2 ≤ ((5 / 4 : ℚ) : ℝ) * b.m1 := hr1'
  have hm2 : (0 : ℝ) ≤ b.m2 := le_trans (mul_nonneg (by norm_num) hm1.le) hr0l
  have hT3l : ((1 / 4 : ℚ) : ℝ) ≤ b.t ^ 3 := hT0'
  have hT3u : b.t ^ 3 ≤ ((17 / 64 : ℚ) : ℝ) := hT1'
  have ht : 0 < b.t := t_pos_of_cube (by norm_num) hT3l
  have cwA : ((11 / 16 : ℚ) : ℝ) ^ 12 ≤ b.m2 := cw0_of b.m1 b.m2 _ _ _ hs0l hr0l (by norm_num) (by norm_num)
  have cwB : b.m2 ≤ ((3 / 4 : ℚ) : ℝ) ^ 12 := cw_of b.m1 b.m2 _ _ _ hs1u hr1u (by norm_num) (by norm_num)
  by_cases hc1 : b.m2 ≤ ((23 / 32 : ℚ) : ℝ) ^ 12
  · have qlo2 : ((24 / 25 : ℚ) : ℝ) ^ 12 * b.m2 ≤ b.m1 := qlo_of b.m1 b.m2 _ _ hm1.le (by positivity) hr1u (by norm_num)
    have qhi3 : b.m1 ≤ ((1 : ℚ) : ℝ) ^ 12 * b.m2 := qhi_of b.m1 b.m2 _ _ hm1.le (by positivity) hr0l (by norm_num)
    have tlo4 : ((629 / 1000 : ℚ) : ℝ) ≤ b.t := tlo_of b.t _ _ ht (by norm_num) hT3l (by norm_num)
    have thi5 : b.t ≤ ((13 / 20 : ℚ) : ℝ) := thi_of b.t _ _ ht (by norm_num) hT3u (by norm_num)
    by_cases hc6 : b.t ≤ ((16 / 25 : ℚ) : ℝ)
    · have hB : NPAL1.FNR.boxOK2 (11 / 16 : ℚ) (23 / 32 : ℚ) (24 / 25 : ℚ) (1 : ℚ) (629 / 1000 : ℚ) (16 / 25 : ℚ) = true := by decide +kernel
      have hO := hown_NR3 NPAL1.PR5CN2W1022.P300.piece hB rfl rfl (1 / 8 : ℚ) (5 / 32 : ℚ) (1 : ℚ) (5 / 4 : ℚ) (1 / 4 : ℚ) (17 / 64 : ℚ) (by norm_num) b hR cwA hc1 qlo2 qhi3 tlo4 hc6
      exact ⟨⟨0, by norm_num⟩, NPA1.CornerLeaf.PofC b, hO.1, hO.2,
        hmemI_NR3 NPAL1.PR5CN2W1022.P300.piece hB NPAL1.PR5CN2W1022.P300.U NPAL1.PR5CN2W1022.P300.U.pc rfl rfl rfl NPA1.V.PM5.B0001.L000017.DN2 rfl false (1 / 8 : ℚ) (5 / 32 : ℚ) (1 : ℚ) (5 / 4 : ℚ) (1 / 4 : ℚ) (17 / 64 : ℚ) (1 : ℚ) (9603838835 / 8589934592 : ℚ)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPA1.V.PM5.B0001.L000017.bN2
          (fun t : Nat => if t = 0 then (1 / 8 : ℚ) else if t = 1 then (1 : ℚ) else (1 / 4 : ℚ))
          (fun t : Nat => if t = 0 then (148035889 / 1073741824 : ℚ) else if t = 1 then (9603838835 / 8589934592 : ℚ) else (4096 / 15625 : ℚ))
          (by decide +kernel) (by decide +kernel) (by decide +kernel) b hR hO.1 hO.2 hT'⟩
    · have hc6' := le_of_not_le' hc6
      have hB : NPAL1.FNR.boxOK2 (11 / 16 : ℚ) (23 / 32 : ℚ) (24 / 25 : ℚ) (1 : ℚ) (16 / 25 : ℚ) (13 / 20 : ℚ) = true := by decide +kernel
      have hO := hown_NR3 NPAL1.PR5CN2W1022.P301.piece hB rfl rfl (1 / 8 : ℚ) (5 / 32 : ℚ) (1 : ℚ) (5 / 4 : ℚ) (1 / 4 : ℚ) (17 / 64 : ℚ) (by norm_num) b hR cwA hc1 qlo2 qhi3 hc6' thi5
      exact ⟨⟨1, by norm_num⟩, NPA1.CornerLeaf.PofC b, hO.1, hO.2,
        hmemI_NR3 NPAL1.PR5CN2W1022.P301.piece hB NPAL1.PR5CN2W1022.P301.U NPAL1.PR5CN2W1022.P301.U.pc rfl rfl rfl NPA1.V.PM5.B0001.L000017.DN2 rfl false (1 / 8 : ℚ) (5 / 32 : ℚ) (1 : ℚ) (5 / 4 : ℚ) (1 / 4 : ℚ) (17 / 64 : ℚ) (1 : ℚ) (9603838835 / 8589934592 : ℚ)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPA1.V.PM5.B0001.L000017.bN2
          (fun t : Nat => if t = 0 then (1 / 8 : ℚ) else if t = 1 then (1 : ℚ) else (4096 / 15625 : ℚ))
          (fun t : Nat => if t = 0 then (148035889 / 1073741824 : ℚ) else if t = 1 then (9603838835 / 8589934592 : ℚ) else (17 / 64 : ℚ))
          (by decide +kernel) (by decide +kernel) (by decide +kernel) b hR hO.1 hO.2 hT'⟩
  · have hc1' := le_of_not_le' hc1
    by_cases hc7 : b.m2 ≤ ((47 / 64 : ℚ) : ℝ) ^ 12
    · have qlo8 : ((24 / 25 : ℚ) : ℝ) ^ 12 * b.m2 ≤ b.m1 := qlo_of b.m1 b.m2 _ _ hm1.le (by positivity) hr1u (by norm_num)
      have qhi9 : b.m1 ≤ ((1 : ℚ) : ℝ) ^ 12 * b.m2 := qhi_of b.m1 b.m2 _ _ hm1.le (by positivity) hr0l (by norm_num)
      have tlo10 : ((629 / 1000 : ℚ) : ℝ) ≤ b.t := tlo_of b.t _ _ ht (by norm_num) hT3l (by norm_num)
      have thi11 : b.t ≤ ((13 / 20 : ℚ) : ℝ) := thi_of b.t _ _ ht (by norm_num) hT3u (by norm_num)
      by_cases hc12 : b.t ≤ ((16 / 25 : ℚ) : ℝ)
      · have hB : NPAL1.FNR.boxOK2 (23 / 32 : ℚ) (47 / 64 : ℚ) (24 / 25 : ℚ) (1 : ℚ) (629 / 1000 : ℚ) (16 / 25 : ℚ) = true := by decide +kernel
        have hO := hown_NR3 NPAL1.PR6SN2W46.P300.piece hB rfl rfl (1 / 8 : ℚ) (5 / 32 : ℚ) (1 : ℚ) (5 / 4 : ℚ) (1 / 4 : ℚ) (17 / 64 : ℚ) (by norm_num) b hR hc1' hc7 qlo8 qhi9 tlo10 hc12
        exact ⟨⟨2, by norm_num⟩, NPA1.CornerLeaf.PofC b, hO.1, hO.2,
          hmemI_NR3 NPAL1.PR6SN2W46.P300.piece hB NPAL1.PR6SN2W46.P300.U NPAL1.PR6SN2W46.P300.U.pc rfl rfl rfl NPA1.V.PM5.B0001.L000017.DN2 rfl false (1 / 8 : ℚ) (5 / 32 : ℚ) (1 : ℚ) (5 / 4 : ℚ) (1 / 4 : ℚ) (17 / 64 : ℚ) (1 : ℚ) (9603838835 / 8589934592 : ℚ)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPA1.V.PM5.B0001.L000017.bN2
            (fun t : Nat => if t = 0 then (1 / 8 : ℚ) else if t = 1 then (1 : ℚ) else (1 / 4 : ℚ))
            (fun t : Nat => if t = 0 then (5 / 32 : ℚ) else if t = 1 then (9603838835 / 8589934592 : ℚ) else (4096 / 15625 : ℚ))
            (by decide +kernel) (by decide +kernel) (by decide +kernel) b hR hO.1 hO.2 hT'⟩
      · have hc12' := le_of_not_le' hc12
        have hB : NPAL1.FNR.boxOK2 (23 / 32 : ℚ) (47 / 64 : ℚ) (24 / 25 : ℚ) (1 : ℚ) (16 / 25 : ℚ) (13 / 20 : ℚ) = true := by decide +kernel
        have hO := hown_NR3 NPAL1.PR6SN2W46.P301.piece hB rfl rfl (1 / 8 : ℚ) (5 / 32 : ℚ) (1 : ℚ) (5 / 4 : ℚ) (1 / 4 : ℚ) (17 / 64 : ℚ) (by norm_num) b hR hc1' hc7 qlo8 qhi9 hc12' thi11
        exact ⟨⟨3, by norm_num⟩, NPA1.CornerLeaf.PofC b, hO.1, hO.2,
          hmemI_NR3 NPAL1.PR6SN2W46.P301.piece hB NPAL1.PR6SN2W46.P301.U NPAL1.PR6SN2W46.P301.U.pc rfl rfl rfl NPA1.V.PM5.B0001.L000017.DN2 rfl false (1 / 8 : ℚ) (5 / 32 : ℚ) (1 : ℚ) (5 / 4 : ℚ) (1 / 4 : ℚ) (17 / 64 : ℚ) (1 : ℚ) (9603838835 / 8589934592 : ℚ)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPA1.V.PM5.B0001.L000017.bN2
            (fun t : Nat => if t = 0 then (1 / 8 : ℚ) else if t = 1 then (1 : ℚ) else (4096 / 15625 : ℚ))
            (fun t : Nat => if t = 0 then (5 / 32 : ℚ) else if t = 1 then (9603838835 / 8589934592 : ℚ) else (17 / 64 : ℚ))
            (by decide +kernel) (by decide +kernel) (by decide +kernel) b hR hO.1 hO.2 hT'⟩
    · have hc7' := le_of_not_le' hc7
      have qlo13 : ((24 / 25 : ℚ) : ℝ) ^ 12 * b.m2 ≤ b.m1 := qlo_of b.m1 b.m2 _ _ hm1.le (by positivity) hr1u (by norm_num)
      have qhi14 : b.m1 ≤ ((1 : ℚ) : ℝ) ^ 12 * b.m2 := qhi_of b.m1 b.m2 _ _ hm1.le (by positivity) hr0l (by norm_num)
      have tlo15 : ((629 / 1000 : ℚ) : ℝ) ≤ b.t := tlo_of b.t _ _ ht (by norm_num) hT3l (by norm_num)
      have thi16 : b.t ≤ ((13 / 20 : ℚ) : ℝ) := thi_of b.t _ _ ht (by norm_num) hT3u (by norm_num)
      by_cases hc17 : b.t ≤ ((16 / 25 : ℚ) : ℝ)
      · have hB : NPAL1.FNR.boxOK2 (47 / 64 : ℚ) (3 / 4 : ℚ) (24 / 25 : ℚ) (1 : ℚ) (629 / 1000 : ℚ) (16 / 25 : ℚ) = true := by decide +kernel
        have hO := hown_NR3 NPAL1.PR6SN2W47.P300.piece hB rfl rfl (1 / 8 : ℚ) (5 / 32 : ℚ) (1 : ℚ) (5 / 4 : ℚ) (1 / 4 : ℚ) (17 / 64 : ℚ) (by norm_num) b hR hc7' cwB qlo13 qhi14 tlo15 hc17
        exact ⟨⟨4, by norm_num⟩, NPA1.CornerLeaf.PofC b, hO.1, hO.2,
          hmemI_NR3 NPAL1.PR6SN2W47.P300.piece hB NPAL1.PR6SN2W47.P300.U NPAL1.PR6SN2W47.P300.U.pc rfl rfl rfl NPA1.V.PM5.B0001.L000017.DN2 rfl false (1 / 8 : ℚ) (5 / 32 : ℚ) (1 : ℚ) (5 / 4 : ℚ) (1 / 4 : ℚ) (17 / 64 : ℚ) (1 : ℚ) (9603838835 / 8589934592 : ℚ)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPA1.V.PM5.B0001.L000017.bN2
            (fun t : Nat => if t = 0 then (1 / 8 : ℚ) else if t = 1 then (1 : ℚ) else (1 / 4 : ℚ))
            (fun t : Nat => if t = 0 then (5 / 32 : ℚ) else if t = 1 then (9603838835 / 8589934592 : ℚ) else (4096 / 15625 : ℚ))
            (by decide +kernel) (by decide +kernel) (by decide +kernel) b hR hO.1 hO.2 hT'⟩
      · have hc17' := le_of_not_le' hc17
        have hB : NPAL1.FNR.boxOK2 (47 / 64 : ℚ) (3 / 4 : ℚ) (24 / 25 : ℚ) (1 : ℚ) (16 / 25 : ℚ) (13 / 20 : ℚ) = true := by decide +kernel
        have hO := hown_NR3 NPAL1.PR6SN2W47.P301.piece hB rfl rfl (1 / 8 : ℚ) (5 / 32 : ℚ) (1 : ℚ) (5 / 4 : ℚ) (1 / 4 : ℚ) (17 / 64 : ℚ) (by norm_num) b hR hc7' cwB qlo13 qhi14 hc17' thi16
        exact ⟨⟨5, by norm_num⟩, NPA1.CornerLeaf.PofC b, hO.1, hO.2,
          hmemI_NR3 NPAL1.PR6SN2W47.P301.piece hB NPAL1.PR6SN2W47.P301.U NPAL1.PR6SN2W47.P301.U.pc rfl rfl rfl NPA1.V.PM5.B0001.L000017.DN2 rfl false (1 / 8 : ℚ) (5 / 32 : ℚ) (1 : ℚ) (5 / 4 : ℚ) (1 / 4 : ℚ) (17 / 64 : ℚ) (1 : ℚ) (9603838835 / 8589934592 : ℚ)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPA1.V.PM5.B0001.L000017.bN2
            (fun t : Nat => if t = 0 then (1 / 8 : ℚ) else if t = 1 then (1 : ℚ) else (4096 / 15625 : ℚ))
            (fun t : Nat => if t = 0 then (5 / 32 : ℚ) else if t = 1 then (9603838835 / 8589934592 : ℚ) else (17 / 64 : ℚ))
            (by decide +kernel) (by decide +kernel) (by decide +kernel) b hR hO.1 hO.2 hT'⟩

end NPAL1.RR7N2.B0001L000017

#print axioms NPAL1.RR7N2.B0001L000017.ownN2

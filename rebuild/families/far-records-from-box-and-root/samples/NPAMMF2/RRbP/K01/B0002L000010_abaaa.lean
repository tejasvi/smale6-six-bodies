import NPAMMF1.RouteFMV1
import NPAMM1.RouteCellMV2
import NPAMM1.RouteLvlMV3
import NPA1.M4.K01.B0002
import NPAMMF2.MGpW43.P800.Piece
import NPAMMF2.MGpW43.P900.Piece
import NPAMMF2.MGpW44.P700.Piece
import NPAMMF2.MGpW44.P800.Piece
import NPAMMF2.MGpW44.P900.Piece
import NPAMMF2.MGpW45.P600.Piece
import NPAMMF2.MGpW45.P700.Piece
import NPAMMF2.MGpW45.P800.Piece
import NPAMMF2.MGpW45.P900.Piece
import NPAMMF2.MGpW47.P1200.Piece
import NPAMMF2.MGpW47.P1300.Piece
import NPAMMF2.MGpW47.P1400.Piece
import NPAMMF2.MGpW47.P1500.Piece
import NPAMMF2.MGpW92.P1200.Piece
import NPAMMF2.MGpW92.P1300.Piece
import NPAMMF2.MGpW92.P1400.Piece
import NPAMMF2.MGpW92.P1500.Piece
import NPAMMF2.MGpW92.P1600.Piece
import NPAMMF2.MGpW92.P1700.Piece
import NPAMMF2.MGpW93.P1200.Piece
import NPAMMF2.MGpW93.P1300.Piece
import NPAMMF2.MGpW93.P1400.Piece
import NPAMMF2.MGpW93.P1500.Piece
import NPAMMF2.MGpW93.P1600.Piece

set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false

/-! # NPAMMF2.RRbP.K01.B0002L000010_abaaa (npaMMF1 npamm_route_emit_fm_v1): Fp-slot owner of npAkit1 MM CORNER leaf NPA1.M4.K01.B0002.L000010_abaaa.leaf over the w-split v5 grid NPAMMF1.CFpW* -/

namespace NPAMMF2.RRbP.K01.B0002L000010_abaaa

open CHTail.LC NPAMM1.FNR NPAMMF1.FFM

/-- the Fp pieces of the non-empty cells meeting the leaf, read at the router parameter -/
noncomputable def pcFp : Fin 24 → RGK1.D3G.PieceC (LeadCoreS 1)
  | ⟨0, _⟩ => pieceR NPAMMF2.MGpW43.P800.piece
  | ⟨1, _⟩ => pieceR NPAMMF2.MGpW43.P900.piece
  | ⟨2, _⟩ => pieceR NPAMMF2.MGpW44.P700.piece
  | ⟨3, _⟩ => pieceR NPAMMF2.MGpW44.P800.piece
  | ⟨4, _⟩ => pieceR NPAMMF2.MGpW44.P900.piece
  | ⟨5, _⟩ => pieceR NPAMMF2.MGpW45.P600.piece
  | ⟨6, _⟩ => pieceR NPAMMF2.MGpW45.P700.piece
  | ⟨7, _⟩ => pieceR NPAMMF2.MGpW45.P800.piece
  | ⟨8, _⟩ => pieceR NPAMMF2.MGpW45.P900.piece
  | ⟨9, _⟩ => pieceR NPAMMF2.MGpW92.P1200.piece
  | ⟨10, _⟩ => pieceR NPAMMF2.MGpW92.P1300.piece
  | ⟨11, _⟩ => pieceR NPAMMF2.MGpW92.P1400.piece
  | ⟨12, _⟩ => pieceR NPAMMF2.MGpW92.P1500.piece
  | ⟨13, _⟩ => pieceR NPAMMF2.MGpW92.P1600.piece
  | ⟨14, _⟩ => pieceR NPAMMF2.MGpW92.P1700.piece
  | ⟨15, _⟩ => pieceR NPAMMF2.MGpW93.P1200.piece
  | ⟨16, _⟩ => pieceR NPAMMF2.MGpW93.P1300.piece
  | ⟨17, _⟩ => pieceR NPAMMF2.MGpW93.P1400.piece
  | ⟨18, _⟩ => pieceR NPAMMF2.MGpW93.P1500.piece
  | ⟨19, _⟩ => pieceR NPAMMF2.MGpW93.P1600.piece
  | ⟨20, _⟩ => pieceR NPAMMF2.MGpW47.P1200.piece
  | ⟨21, _⟩ => pieceR NPAMMF2.MGpW47.P1300.piece
  | ⟨22, _⟩ => pieceR NPAMMF2.MGpW47.P1400.piece
  | ⟨23, _⟩ => pieceR NPAMMF2.MGpW47.P1500.piece
  | ⟨_ + 24, h⟩ => absurd h (by omega)

/-- **Fp owner**: every base of the leaf whose u-pair passes the Fp router test is owned by one of the cell pieces -/
theorem ownFp (b : LBase) (hReg : NPA1.M4.K01.B0002.L000010_abaaa.leaf.Reg (RGK1.D3E2.ofBase b))
    (hT : NPA1.M4.K01.B0002.L000010_abaaa.leaf.T 2 (NPA1.M4.K01.B0002.L000010_abaaa.leaf.Pof b) (b.u2, b.u3)) :
    ∃ P, (D3ASM1.Union.PieceC.unionF pcFp).inBase P ∧ (D3ASM1.Union.PieceC.unionF pcFp).Rel P b ∧
      (D3ASM1.Union.PieceC.unionF pcFp).memU P (b.u2, b.u3) := by
  have hR : NPA1.CornerLeaf.RegC false false (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (RGK1.D3E2.ofBase b) := hReg
  have hT' : NPA1.CornerLeaf.TF NPA1.M4.K01.B0002.L000010_abaaa.DFp (NPA1.CornerLeaf.PofC b) (b.u2, b.u3) := hT
  apply D3ASM1.Union.own_unionF
  obtain ⟨hC, hs0', hs1', hr0', hr1', hT0', hT1'⟩ := id hR
  have hm1 : 0 < b.m1 := hC.hm1
  have hs0l : ((385 / 4096 : ℚ) : ℝ) ^ 2 ≤ b.m1 := hs0'
  have hs1u : b.m1 ≤ ((1 / 8 : ℚ) : ℝ) ^ 2 := hs1'
  have hr0l : ((1 : ℚ) : ℝ) * b.m1 ≤ b.m2 := hr0'
  have hr1u : b.m2 ≤ ((2 : ℚ) : ℝ) * b.m1 := hr1'
  have hT3l : ((1 / 4 : ℚ) : ℝ) ≤ b.t ^ 3 := hT0'
  have hT3u : b.t ^ 3 ≤ ((9 / 32 : ℚ) : ℝ) := hT1'
  have ht : 0 < b.t := t_pos_of_cube (by norm_num) hT3l
  have tlo : ((31 / 50 : ℚ) : ℝ) ≤ b.t := tlo_of b.t _ _ ht (by norm_num) hT3l (by norm_num)
  have thi : b.t ≤ ((33 / 50 : ℚ) : ℝ) := thi_of b.t _ _ ht (by norm_num) hT3u (by norm_num)
  have cwA : ((43 / 64 : ℚ) : ℝ) ^ 12 ≤ b.m2 := cw0_of b.m1 b.m2 _ _ _ hs0l hr0l (by norm_num) (by norm_num)
  have cwB : b.m2 ≤ ((3 / 4 : ℚ) : ℝ) ^ 12 := cw_of b.m1 b.m2 _ _ _ hs1u hr1u (by norm_num) (by norm_num)
  by_cases hw143 : b.m2 ≤ ((11 / 16 : ℚ) : ℝ) ^ 12
  · have qlo143 : ((117 / 125 : ℚ) : ℝ) ^ 12 * b.m2 ≤ b.m1 := qlo_of b.m1 b.m2 _ _ hm1.le (by positivity) hr1u (by norm_num)
    have qhi143 : b.m1 ≤ ((1 : ℚ) : ℝ) ^ 12 * b.m2 := qhi_of b.m1 b.m2 _ _ hm1.le (by positivity) hr0l (by norm_num)
    by_cases hq143_0 : b.m1 ≤ ((119 / 125 : ℚ) : ℝ) ^ 12 * b.m2
    · exact (empty_lo b.m1 b.m2 _ _ _ hq143_0 hw143 hs0l (by positivity) (by norm_num)).elim
    · have hq143_0' := le_of_not_le' hq143_0
      by_cases hq143_1 : b.m1 ≤ ((121 / 125 : ℚ) : ℝ) ^ 12 * b.m2
      · exact (empty_lo b.m1 b.m2 _ _ _ hq143_1 hw143 hs0l (by positivity) (by norm_num)).elim
      · have hq143_1' := le_of_not_le' hq143_1
        by_cases hq143_2 : b.m1 ≤ ((123 / 125 : ℚ) : ℝ) ^ 12 * b.m2
        · have hB : NPAMM1.FNR.boxOK2 (43 / 64 : ℚ) (11 / 16 : ℚ) (121 / 125 : ℚ) (123 / 125 : ℚ) (31 / 50 : ℚ) (33 / 50 : ℚ) = true := by decide +kernel
          have hO := hown_NR3 NPAMMF2.MGpW43.P800.piece hB rfl rfl (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (by norm_num) b hR cwA hw143 hq143_1' hq143_2 tlo thi
          exact ⟨⟨0, by norm_num⟩, NPA1.CornerLeaf.PofC b, hO.1, hO.2,
            hmemI_FM3 NPAMMF2.MGpW43.P800.piece hB NPAMMF2.MGpW43.P800.U NPAMMF2.MGpW43.P800.U.pc rfl rfl rfl NPA1.M4.K01.B0002.L000010_abaaa.DFp rfl false (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (1 : ℚ) (388736063997 / 274877906944 : ℚ)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPA1.M4.K01.B0002.L000010_abaaa.bFp
              (fun t : Nat => if t = 0 then (385 / 4096 : ℚ) else if t = 1 then (3814697265625 / 3462825991689 : ℚ) else (1 / 4 : ℚ))
              (fun t : Nat => if t = 0 then (6134607476662556529 / 64000000000000000000 : ℚ) else if t = 1 then (3814697265625 / 3138428376721 : ℚ) else (9 / 32 : ℚ))
              (by decide +kernel) (by decide +kernel) (by decide +kernel) b hR hO.1 hO.2 hT'⟩
        · have hq143_2' := le_of_not_le' hq143_2
          have hB : NPAMM1.FNR.boxOK2 (43 / 64 : ℚ) (11 / 16 : ℚ) (123 / 125 : ℚ) (1 : ℚ) (31 / 50 : ℚ) (33 / 50 : ℚ) = true := by decide +kernel
          have hO := hown_NR3 NPAMMF2.MGpW43.P900.piece hB rfl rfl (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (by norm_num) b hR cwA hw143 hq143_2' qhi143 tlo thi
          exact ⟨⟨1, by norm_num⟩, NPA1.CornerLeaf.PofC b, hO.1, hO.2,
            hmemI_FM3 NPAMMF2.MGpW43.P900.piece hB NPAMMF2.MGpW43.P900.U NPAMMF2.MGpW43.P900.U.pc rfl rfl rfl NPA1.M4.K01.B0002.L000010_abaaa.DFp rfl false (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (1 : ℚ) (388736063997 / 274877906944 : ℚ)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPA1.M4.K01.B0002.L000010_abaaa.bFp
              (fun t : Nat => if t = 0 then (385 / 4096 : ℚ) else if t = 1 then (1 : ℚ) else (1 / 4 : ℚ))
              (fun t : Nat => if t = 0 then (1771561 / 16777216 : ℚ) else if t = 1 then (3814697265625 / 3462825991689 : ℚ) else (9 / 32 : ℚ))
              (by decide +kernel) (by decide +kernel) (by decide +kernel) b hR hO.1 hO.2 hT'⟩
  · have hw143' := le_of_not_le' hw143
    by_cases hw144 : b.m2 ≤ ((45 / 64 : ℚ) : ℝ) ^ 12
    · have qlo144 : ((117 / 125 : ℚ) : ℝ) ^ 12 * b.m2 ≤ b.m1 := qlo_of b.m1 b.m2 _ _ hm1.le (by positivity) hr1u (by norm_num)
      have qhi144 : b.m1 ≤ ((1 : ℚ) : ℝ) ^ 12 * b.m2 := qhi_of b.m1 b.m2 _ _ hm1.le (by positivity) hr0l (by norm_num)
      by_cases hq144_0 : b.m1 ≤ ((119 / 125 : ℚ) : ℝ) ^ 12 * b.m2
      · exact (empty_lo b.m1 b.m2 _ _ _ hq144_0 hw144 hs0l (by positivity) (by norm_num)).elim
      · have hq144_0' := le_of_not_le' hq144_0
        by_cases hq144_1 : b.m1 ≤ ((121 / 125 : ℚ) : ℝ) ^ 12 * b.m2
        · have hB : NPAMM1.FNR.boxOK2 (11 / 16 : ℚ) (45 / 64 : ℚ) (119 / 125 : ℚ) (121 / 125 : ℚ) (31 / 50 : ℚ) (33 / 50 : ℚ) = true := by decide +kernel
          have hO := hown_NR3 NPAMMF2.MGpW44.P700.piece hB rfl rfl (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (by norm_num) b hR hw143' hw144 hq144_0' hq144_1 tlo thi
          exact ⟨⟨2, by norm_num⟩, NPA1.CornerLeaf.PofC b, hO.1, hO.2,
            hmemI_FM3 NPAMMF2.MGpW44.P700.piece hB NPAMMF2.MGpW44.P700.U NPAMMF2.MGpW44.P700.U.pc rfl rfl rfl NPA1.M4.K01.B0002.L000010_abaaa.DFp rfl false (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (1 : ℚ) (388736063997 / 274877906944 : ℚ)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPA1.M4.K01.B0002.L000010_abaaa.bFp
              (fun t : Nat => if t = 0 then (385 / 4096 : ℚ) else if t = 1 then (3814697265625 / 3138428376721 : ℚ) else (1 / 4 : ℚ))
              (fun t : Nat => if t = 0 then (1667889514952984961 / 16777216000000000000 : ℚ) else if t = 1 then (3814697265625 / 2839760855281 : ℚ) else (9 / 32 : ℚ))
              (by decide +kernel) (by decide +kernel) (by decide +kernel) b hR hO.1 hO.2 hT'⟩
        · have hq144_1' := le_of_not_le' hq144_1
          by_cases hq144_2 : b.m1 ≤ ((123 / 125 : ℚ) : ℝ) ^ 12 * b.m2
          · have hB : NPAMM1.FNR.boxOK2 (11 / 16 : ℚ) (45 / 64 : ℚ) (121 / 125 : ℚ) (123 / 125 : ℚ) (31 / 50 : ℚ) (33 / 50 : ℚ) = true := by decide +kernel
            have hO := hown_NR3 NPAMMF2.MGpW44.P800.piece hB rfl rfl (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (by norm_num) b hR hw143' hw144 hq144_1' hq144_2 tlo thi
            exact ⟨⟨3, by norm_num⟩, NPA1.CornerLeaf.PofC b, hO.1, hO.2,
              hmemI_FM3 NPAMMF2.MGpW44.P800.piece hB NPAMMF2.MGpW44.P800.U NPAMMF2.MGpW44.P800.U.pc rfl rfl rfl NPA1.M4.K01.B0002.L000010_abaaa.DFp rfl false (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (1 : ℚ) (388736063997 / 274877906944 : ℚ)
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPA1.M4.K01.B0002.L000010_abaaa.bFp
                (fun t : Nat => if t = 0 then (385 / 4096 : ℚ) else if t = 1 then (3814697265625 / 3462825991689 : ℚ) else (1 / 4 : ℚ))
                (fun t : Nat => if t = 0 then (1840287707849193849 / 16777216000000000000 : ℚ) else if t = 1 then (3814697265625 / 3138428376721 : ℚ) else (9 / 32 : ℚ))
                (by decide +kernel) (by decide +kernel) (by decide +kernel) b hR hO.1 hO.2 hT'⟩
          · have hq144_2' := le_of_not_le' hq144_2
            have hB : NPAMM1.FNR.boxOK2 (11 / 16 : ℚ) (45 / 64 : ℚ) (123 / 125 : ℚ) (1 : ℚ) (31 / 50 : ℚ) (33 / 50 : ℚ) = true := by decide +kernel
            have hO := hown_NR3 NPAMMF2.MGpW44.P900.piece hB rfl rfl (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (by norm_num) b hR hw143' hw144 hq144_2' qhi144 tlo thi
            exact ⟨⟨4, by norm_num⟩, NPA1.CornerLeaf.PofC b, hO.1, hO.2,
              hmemI_FM3 NPAMMF2.MGpW44.P900.piece hB NPAMMF2.MGpW44.P900.U NPAMMF2.MGpW44.P900.U.pc rfl rfl rfl NPA1.M4.K01.B0002.L000010_abaaa.DFp rfl false (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (1 : ℚ) (388736063997 / 274877906944 : ℚ)
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPA1.M4.K01.B0002.L000010_abaaa.bFp
                (fun t : Nat => if t = 0 then (6134607476662556529 / 64000000000000000000 : ℚ) else if t = 1 then (1 : ℚ) else (1 / 4 : ℚ))
                (fun t : Nat => if t = 0 then (8303765625 / 68719476736 : ℚ) else if t = 1 then (3814697265625 / 3462825991689 : ℚ) else (9 / 32 : ℚ))
                (by decide +kernel) (by decide +kernel) (by decide +kernel) b hR hO.1 hO.2 hT'⟩
    · have hw144' := le_of_not_le' hw144
      by_cases hw145 : b.m2 ≤ ((23 / 32 : ℚ) : ℝ) ^ 12
      · have qlo145 : ((117 / 125 : ℚ) : ℝ) ^ 12 * b.m2 ≤ b.m1 := qlo_of b.m1 b.m2 _ _ hm1.le (by positivity) hr1u (by norm_num)
        have qhi145 : b.m1 ≤ ((1 : ℚ) : ℝ) ^ 12 * b.m2 := qhi_of b.m1 b.m2 _ _ hm1.le (by positivity) hr0l (by norm_num)
        by_cases hq145_0 : b.m1 ≤ ((119 / 125 : ℚ) : ℝ) ^ 12 * b.m2
        · have hB : NPAMM1.FNR.boxOK2 (45 / 64 : ℚ) (23 / 32 : ℚ) (117 / 125 : ℚ) (119 / 125 : ℚ) (31 / 50 : ℚ) (33 / 50 : ℚ) = true := by decide +kernel
          have hO := hown_NR3 NPAMMF2.MGpW45.P600.piece hB rfl rfl (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (by norm_num) b hR hw144' hw145 qlo145 hq145_0 tlo thi
          exact ⟨⟨5, by norm_num⟩, NPA1.CornerLeaf.PofC b, hO.1, hO.2,
            hmemI_FM3 NPAMMF2.MGpW45.P600.piece hB NPAMMF2.MGpW45.P600.U NPAMMF2.MGpW45.P600.U.pc rfl rfl rfl NPA1.M4.K01.B0002.L000010_abaaa.DFp rfl false (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (1 : ℚ) (388736063997 / 274877906944 : ℚ)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPA1.M4.K01.B0002.L000010_abaaa.bFp
              (fun t : Nat => if t = 0 then (385 / 4096 : ℚ) else if t = 1 then (3814697265625 / 2839760855281 : ℚ) else (1 / 4 : ℚ))
              (fun t : Nat => if t = 0 then (420386522758923179809 / 4096000000000000000000 : ℚ) else if t = 1 then (388736063997 / 274877906944 : ℚ) else (9 / 32 : ℚ))
              (by decide +kernel) (by decide +kernel) (by decide +kernel) b hR hO.1 hO.2 hT'⟩
        · have hq145_0' := le_of_not_le' hq145_0
          by_cases hq145_1 : b.m1 ≤ ((121 / 125 : ℚ) : ℝ) ^ 12 * b.m2
          · have hB : NPAMM1.FNR.boxOK2 (45 / 64 : ℚ) (23 / 32 : ℚ) (119 / 125 : ℚ) (121 / 125 : ℚ) (31 / 50 : ℚ) (33 / 50 : ℚ) = true := by decide +kernel
            have hO := hown_NR3 NPAMMF2.MGpW45.P700.piece hB rfl rfl (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (by norm_num) b hR hw144' hw145 hq145_0' hq145_1 tlo thi
            exact ⟨⟨6, by norm_num⟩, NPA1.CornerLeaf.PofC b, hO.1, hO.2,
              hmemI_FM3 NPAMMF2.MGpW45.P700.piece hB NPAMMF2.MGpW45.P700.U NPAMMF2.MGpW45.P700.U.pc rfl rfl rfl NPA1.M4.K01.B0002.L000010_abaaa.DFp rfl false (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (1 : ℚ) (388736063997 / 274877906944 : ℚ)
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPA1.M4.K01.B0002.L000010_abaaa.bFp
                (fun t : Nat => if t = 0 then (385 / 4096 : ℚ) else if t = 1 then (3814697265625 / 3138428376721 : ℚ) else (1 / 4 : ℚ))
                (fun t : Nat => if t = 0 then (464600034810720139969 / 4096000000000000000000 : ℚ) else if t = 1 then (3814697265625 / 2839760855281 : ℚ) else (9 / 32 : ℚ))
                (by decide +kernel) (by decide +kernel) (by decide +kernel) b hR hO.1 hO.2 hT'⟩
          · have hq145_1' := le_of_not_le' hq145_1
            by_cases hq145_2 : b.m1 ≤ ((123 / 125 : ℚ) : ℝ) ^ 12 * b.m2
            · have hB : NPAMM1.FNR.boxOK2 (45 / 64 : ℚ) (23 / 32 : ℚ) (121 / 125 : ℚ) (123 / 125 : ℚ) (31 / 50 : ℚ) (33 / 50 : ℚ) = true := by decide +kernel
              have hO := hown_NR3 NPAMMF2.MGpW45.P800.piece hB rfl rfl (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (by norm_num) b hR hw144' hw145 hq145_1' hq145_2 tlo thi
              exact ⟨⟨7, by norm_num⟩, NPA1.CornerLeaf.PofC b, hO.1, hO.2,
                hmemI_FM3 NPAMMF2.MGpW45.P800.piece hB NPAMMF2.MGpW45.P800.U NPAMMF2.MGpW45.P800.U.pc rfl rfl rfl NPA1.M4.K01.B0002.L000010_abaaa.DFp rfl false (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (1 : ℚ) (388736063997 / 274877906944 : ℚ)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPA1.M4.K01.B0002.L000010_abaaa.bFp
                  (fun t : Nat => if t = 0 then (1667889514952984961 / 16777216000000000000 : ℚ) else if t = 1 then (3814697265625 / 3462825991689 : ℚ) else (1 / 4 : ℚ))
                  (fun t : Nat => if t = 0 then (1 / 8 : ℚ) else if t = 1 then (3814697265625 / 3138428376721 : ℚ) else (9 / 32 : ℚ))
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) b hR hO.1 hO.2 hT'⟩
            · have hq145_2' := le_of_not_le' hq145_2
              have hB : NPAMM1.FNR.boxOK2 (45 / 64 : ℚ) (23 / 32 : ℚ) (123 / 125 : ℚ) (1 : ℚ) (31 / 50 : ℚ) (33 / 50 : ℚ) = true := by decide +kernel
              have hO := hown_NR3 NPAMMF2.MGpW45.P900.piece hB rfl rfl (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (by norm_num) b hR hw144' hw145 hq145_2' qhi145 tlo thi
              exact ⟨⟨8, by norm_num⟩, NPA1.CornerLeaf.PofC b, hO.1, hO.2,
                hmemI_FM3 NPAMMF2.MGpW45.P900.piece hB NPAMMF2.MGpW45.P900.U NPAMMF2.MGpW45.P900.U.pc rfl rfl rfl NPA1.M4.K01.B0002.L000010_abaaa.DFp rfl false (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (1 : ℚ) (388736063997 / 274877906944 : ℚ)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPA1.M4.K01.B0002.L000010_abaaa.bFp
                  (fun t : Nat => if t = 0 then (1840287707849193849 / 16777216000000000000 : ℚ) else if t = 1 then (1 : ℚ) else (1 / 4 : ℚ))
                  (fun t : Nat => if t = 0 then (1 / 8 : ℚ) else if t = 1 then (3814697265625 / 3462825991689 : ℚ) else (9 / 32 : ℚ))
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) b hR hO.1 hO.2 hT'⟩
      · have hw145' := le_of_not_le' hw145
        by_cases hw192 : b.m2 ≤ ((93 / 128 : ℚ) : ℝ) ^ 12
        · have qlo192 : ((117 / 125 : ℚ) : ℝ) ^ 12 * b.m2 ≤ b.m1 := qlo_of b.m1 b.m2 _ _ hm1.le (by positivity) hr1u (by norm_num)
          have qhi192 : b.m1 ≤ ((1 : ℚ) : ℝ) ^ 12 * b.m2 := qhi_of b.m1 b.m2 _ _ hm1.le (by positivity) hr0l (by norm_num)
          by_cases hq192_0 : b.m1 ≤ ((118 / 125 : ℚ) : ℝ) ^ 12 * b.m2
          · have hB : NPAMM1.FNR.boxOK2 (23 / 32 : ℚ) (93 / 128 : ℚ) (117 / 125 : ℚ) (118 / 125 : ℚ) (31 / 50 : ℚ) (33 / 50 : ℚ) = true := by decide +kernel
            have hO := hown_NR3 NPAMMF2.MGpW92.P1200.piece hB rfl rfl (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (by norm_num) b hR hw145' hw192 qlo192 hq192_0 tlo thi
            exact ⟨⟨9, by norm_num⟩, NPA1.CornerLeaf.PofC b, hO.1, hO.2,
              hmemI_FM3 NPAMMF2.MGpW92.P1200.piece hB NPAMMF2.MGpW92.P1200.U NPAMMF2.MGpW92.P1200.U.pc rfl rfl rfl NPA1.M4.K01.B0002.L000010_abaaa.DFp rfl false (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (1 : ℚ) (388736063997 / 274877906944 : ℚ)
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPA1.M4.K01.B0002.L000010_abaaa.bFp
                (fun t : Nat => if t = 0 then (385 / 4096 : ℚ) else if t = 1 then (3814697265625 / 2699554153024 : ℚ) else (1 / 4 : ℚ))
                (fun t : Nat => if t = 0 then (27290391198367305907809 / 262144000000000000000000 : ℚ) else if t = 1 then (388736063997 / 274877906944 : ℚ) else (9 / 32 : ℚ))
                (by decide +kernel) (by decide +kernel) (by decide +kernel) b hR hO.1 hO.2 hT'⟩
          · have hq192_0' := le_of_not_le' hq192_0
            by_cases hq192_1 : b.m1 ≤ ((119 / 125 : ℚ) : ℝ) ^ 12 * b.m2
            · have hB : NPAMM1.FNR.boxOK2 (23 / 32 : ℚ) (93 / 128 : ℚ) (118 / 125 : ℚ) (119 / 125 : ℚ) (31 / 50 : ℚ) (33 / 50 : ℚ) = true := by decide +kernel
              have hO := hown_NR3 NPAMMF2.MGpW92.P1300.piece hB rfl rfl (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (by norm_num) b hR hw145' hw192 hq192_0' hq192_1 tlo thi
              exact ⟨⟨10, by norm_num⟩, NPA1.CornerLeaf.PofC b, hO.1, hO.2,
                hmemI_FM3 NPAMMF2.MGpW92.P1300.piece hB NPAMMF2.MGpW92.P1300.U NPAMMF2.MGpW92.P1300.U.pc rfl rfl rfl NPA1.M4.K01.B0002.L000010_abaaa.DFp rfl false (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (1 : ℚ) (388736063997 / 274877906944 : ℚ)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPA1.M4.K01.B0002.L000010_abaaa.bFp
                  (fun t : Nat => if t = 0 then (6244232796039841849 / 64000000000000000000 : ℚ) else if t = 1 then (3814697265625 / 2839760855281 : ℚ) else (1 / 4 : ℚ))
                  (fun t : Nat => if t = 0 then (1837297396709543330444169 / 16777216000000000000000000 : ℚ) else if t = 1 then (3814697265625 / 2699554153024 : ℚ) else (9 / 32 : ℚ))
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) b hR hO.1 hO.2 hT'⟩
            · have hq192_1' := le_of_not_le' hq192_1
              by_cases hq192_2 : b.m1 ≤ ((24 / 25 : ℚ) : ℝ) ^ 12 * b.m2
              · have hB : NPAMM1.FNR.boxOK2 (23 / 32 : ℚ) (93 / 128 : ℚ) (119 / 125 : ℚ) (24 / 25 : ℚ) (31 / 50 : ℚ) (33 / 50 : ℚ) = true := by decide +kernel
                have hO := hown_NR3 NPAMMF2.MGpW92.P1400.piece hB rfl rfl (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (by norm_num) b hR hw145' hw192 hq192_1' hq192_2 tlo thi
                exact ⟨⟨11, by norm_num⟩, NPA1.CornerLeaf.PofC b, hO.1, hO.2,
                  hmemI_FM3 NPAMMF2.MGpW92.P1400.piece hB NPAMMF2.MGpW92.P1400.U NPAMMF2.MGpW92.P1400.U.pc rfl rfl rfl NPA1.M4.K01.B0002.L000010_abaaa.DFp rfl false (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (1 : ℚ) (388736063997 / 274877906944 : ℚ)
                    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPA1.M4.K01.B0002.L000010_abaaa.bFp
                    (fun t : Nat => if t = 0 then (420386522758923179809 / 4096000000000000000000 : ℚ) else if t = 1 then (244140625 / 191102976 : ℚ) else (1 / 4 : ℚ))
                    (fun t : Nat => if t = 0 then (471655843734321 / 4096000000000000 : ℚ) else if t = 1 then (3814697265625 / 2839760855281 : ℚ) else (9 / 32 : ℚ))
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) b hR hO.1 hO.2 hT'⟩
              · have hq192_2' := le_of_not_le' hq192_2
                by_cases hq192_3 : b.m1 ≤ ((121 / 125 : ℚ) : ℝ) ^ 12 * b.m2
                · have hB : NPAMM1.FNR.boxOK2 (23 / 32 : ℚ) (93 / 128 : ℚ) (24 / 25 : ℚ) (121 / 125 : ℚ) (31 / 50 : ℚ) (33 / 50 : ℚ) = true := by decide +kernel
                  have hO := hown_NR3 NPAMMF2.MGpW92.P1500.piece hB rfl rfl (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (by norm_num) b hR hw145' hw192 hq192_2' hq192_3 tlo thi
                  exact ⟨⟨12, by norm_num⟩, NPA1.CornerLeaf.PofC b, hO.1, hO.2,
                    hmemI_FM3 NPAMMF2.MGpW92.P1500.piece hB NPAMMF2.MGpW92.P1500.U NPAMMF2.MGpW92.P1500.U.pc rfl rfl rfl NPA1.M4.K01.B0002.L000010_abaaa.DFp rfl false (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (1 : ℚ) (388736063997 / 274877906944 : ℚ)
                      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPA1.M4.K01.B0002.L000010_abaaa.bFp
                      (fun t : Nat => if t = 0 then (107918163081 / 1000000000000 : ℚ) else if t = 1 then (3814697265625 / 3138428376721 : ℚ) else (1 / 4 : ℚ))
                      (fun t : Nat => if t = 0 then (2030532351196267071090729 / 16777216000000000000000000 : ℚ) else if t = 1 then (244140625 / 191102976 : ℚ) else (9 / 32 : ℚ))
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) b hR hO.1 hO.2 hT'⟩
                · have hq192_3' := le_of_not_le' hq192_3
                  by_cases hq192_4 : b.m1 ≤ ((122 / 125 : ℚ) : ℝ) ^ 12 * b.m2
                  · have hB : NPAMM1.FNR.boxOK2 (23 / 32 : ℚ) (93 / 128 : ℚ) (121 / 125 : ℚ) (122 / 125 : ℚ) (31 / 50 : ℚ) (33 / 50 : ℚ) = true := by decide +kernel
                    have hO := hown_NR3 NPAMMF2.MGpW92.P1600.piece hB rfl rfl (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (by norm_num) b hR hw145' hw192 hq192_3' hq192_4 tlo thi
                    exact ⟨⟨13, by norm_num⟩, NPA1.CornerLeaf.PofC b, hO.1, hO.2,
                      hmemI_FM3 NPAMMF2.MGpW92.P1600.piece hB NPAMMF2.MGpW92.P1600.U NPAMMF2.MGpW92.P1600.U.pc rfl rfl rfl NPA1.M4.K01.B0002.L000010_abaaa.DFp rfl false (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (1 : ℚ) (388736063997 / 274877906944 : ℚ)
                        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPA1.M4.K01.B0002.L000010_abaaa.bFp
                        (fun t : Nat => if t = 0 then (464600034810720139969 / 4096000000000000000000 : ℚ) else if t = 1 then (3814697265625 / 3297303959104 : ℚ) else (1 / 4 : ℚ))
                        (fun t : Nat => if t = 0 then (1 / 8 : ℚ) else if t = 1 then (3814697265625 / 3138428376721 : ℚ) else (9 / 32 : ℚ))
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) b hR hO.1 hO.2 hT'⟩
                  · have hq192_4' := le_of_not_le' hq192_4
                    by_cases hq192_5 : b.m1 ≤ ((123 / 125 : ℚ) : ℝ) ^ 12 * b.m2
                    · have hB : NPAMM1.FNR.boxOK2 (23 / 32 : ℚ) (93 / 128 : ℚ) (122 / 125 : ℚ) (123 / 125 : ℚ) (31 / 50 : ℚ) (33 / 50 : ℚ) = true := by decide +kernel
                      have hO := hown_NR3 NPAMMF2.MGpW92.P1700.piece hB rfl rfl (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (by norm_num) b hR hw145' hw192 hq192_4' hq192_5 tlo thi
                      exact ⟨⟨14, by norm_num⟩, NPA1.CornerLeaf.PofC b, hO.1, hO.2,
                        hmemI_FM3 NPAMMF2.MGpW92.P1700.piece hB NPAMMF2.MGpW92.P1700.U NPAMMF2.MGpW92.P1700.U.pc rfl rfl rfl NPA1.M4.K01.B0002.L000010_abaaa.DFp rfl false (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (1 : ℚ) (388736063997 / 274877906944 : ℚ)
                          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPA1.M4.K01.B0002.L000010_abaaa.bFp
                          (fun t : Nat => if t = 0 then (7626864420143441929 / 64000000000000000000 : ℚ) else if t = 1 then (3814697265625 / 3462825991689 : ℚ) else (1 / 4 : ℚ))
                          (fun t : Nat => if t = 0 then (1 / 8 : ℚ) else if t = 1 then (3814697265625 / 3297303959104 : ℚ) else (9 / 32 : ℚ))
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) b hR hO.1 hO.2 hT'⟩
                    · have hq192_5' := le_of_not_le' hq192_5
                      by_cases hq192_6 : b.m1 ≤ ((124 / 125 : ℚ) : ℝ) ^ 12 * b.m2
                      · exact (empty_hi b.m1 b.m2 _ _ _ hq192_5' hw145' hs1u (by positivity) (by norm_num)).elim
                      · have hq192_6' := le_of_not_le' hq192_6
                        exact (empty_hi b.m1 b.m2 _ _ _ hq192_6' hw145' hs1u (by positivity) (by norm_num)).elim
        · have hw192' := le_of_not_le' hw192
          by_cases hw193 : b.m2 ≤ ((47 / 64 : ℚ) : ℝ) ^ 12
          · have qlo193 : ((117 / 125 : ℚ) : ℝ) ^ 12 * b.m2 ≤ b.m1 := qlo_of b.m1 b.m2 _ _ hm1.le (by positivity) hr1u (by norm_num)
            have qhi193 : b.m1 ≤ ((1 : ℚ) : ℝ) ^ 12 * b.m2 := qhi_of b.m1 b.m2 _ _ hm1.le (by positivity) hr0l (by norm_num)
            by_cases hq193_0 : b.m1 ≤ ((118 / 125 : ℚ) : ℝ) ^ 12 * b.m2
            · have hB : NPAMM1.FNR.boxOK2 (93 / 128 : ℚ) (47 / 64 : ℚ) (117 / 125 : ℚ) (118 / 125 : ℚ) (31 / 50 : ℚ) (33 / 50 : ℚ) = true := by decide +kernel
              have hO := hown_NR3 NPAMMF2.MGpW93.P1200.piece hB rfl rfl (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (by norm_num) b hR hw192' hw193 qlo193 hq193_0 tlo thi
              exact ⟨⟨15, by norm_num⟩, NPA1.CornerLeaf.PofC b, hO.1, hO.2,
                hmemI_FM3 NPAMMF2.MGpW93.P1200.piece hB NPAMMF2.MGpW93.P1200.U NPAMMF2.MGpW93.P1200.U.pc rfl rfl rfl NPA1.M4.K01.B0002.L000010_abaaa.DFp rfl false (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (1 : ℚ) (388736063997 / 274877906944 : ℚ)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPA1.M4.K01.B0002.L000010_abaaa.bFp
                  (fun t : Nat => if t = 0 then (1659636057479332960321281 / 16777216000000000000000000 : ℚ) else if t = 1 then (3814697265625 / 2699554153024 : ℚ) else (1 / 4 : ℚ))
                  (fun t : Nat => if t = 0 then (454673054808467382889 / 4096000000000000000000 : ℚ) else if t = 1 then (388736063997 / 274877906944 : ℚ) else (9 / 32 : ℚ))
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) b hR hO.1 hO.2 hT'⟩
            · have hq193_0' := le_of_not_le' hq193_0
              by_cases hq193_1 : b.m1 ≤ ((119 / 125 : ℚ) : ℝ) ^ 12 * b.m2
              · have hB : NPAMM1.FNR.boxOK2 (93 / 128 : ℚ) (47 / 64 : ℚ) (118 / 125 : ℚ) (119 / 125 : ℚ) (31 / 50 : ℚ) (33 / 50 : ℚ) = true := by decide +kernel
                have hO := hown_NR3 NPAMMF2.MGpW93.P1300.piece hB rfl rfl (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (by norm_num) b hR hw192' hw193 hq193_0' hq193_1 tlo thi
                exact ⟨⟨16, by norm_num⟩, NPA1.CornerLeaf.PofC b, hO.1, hO.2,
                  hmemI_FM3 NPAMMF2.MGpW93.P1300.piece hB NPAMMF2.MGpW93.P1300.U NPAMMF2.MGpW93.P1300.U.pc rfl rfl rfl NPA1.M4.K01.B0002.L000010_abaaa.DFp rfl false (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (1 : ℚ) (388736063997 / 274877906944 : ℚ)
                    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPA1.M4.K01.B0002.L000010_abaaa.bFp
                    (fun t : Nat => if t = 0 then (27290391198367305907809 / 262144000000000000000000 : ℚ) else if t = 1 then (3814697265625 / 2839760855281 : ℚ) else (1 / 4 : ℚ))
                    (fun t : Nat => if t = 0 then (30610393741939105802449 / 262144000000000000000000 : ℚ) else if t = 1 then (3814697265625 / 2699554153024 : ℚ) else (9 / 32 : ℚ))
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) b hR hO.1 hO.2 hT'⟩
              · have hq193_1' := le_of_not_le' hq193_1
                by_cases hq193_2 : b.m1 ≤ ((24 / 25 : ℚ) : ℝ) ^ 12 * b.m2
                · have hB : NPAMM1.FNR.boxOK2 (93 / 128 : ℚ) (47 / 64 : ℚ) (119 / 125 : ℚ) (24 / 25 : ℚ) (31 / 50 : ℚ) (33 / 50 : ℚ) = true := by decide +kernel
                  have hO := hown_NR3 NPAMMF2.MGpW93.P1400.piece hB rfl rfl (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (by norm_num) b hR hw192' hw193 hq193_1' hq193_2 tlo thi
                  exact ⟨⟨17, by norm_num⟩, NPA1.CornerLeaf.PofC b, hO.1, hO.2,
                    hmemI_FM3 NPAMMF2.MGpW93.P1400.piece hB NPAMMF2.MGpW93.P1400.U NPAMMF2.MGpW93.P1400.U.pc rfl rfl rfl NPA1.M4.K01.B0002.L000010_abaaa.DFp rfl false (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (1 : ℚ) (388736063997 / 274877906944 : ℚ)
                      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPA1.M4.K01.B0002.L000010_abaaa.bFp
                      (fun t : Nat => if t = 0 then (1837297396709543330444169 / 16777216000000000000000000 : ℚ) else if t = 1 then (244140625 / 191102976 : ℚ) else (1 / 4 : ℚ))
                      (fun t : Nat => if t = 0 then (7858047974841 / 64000000000000 : ℚ) else if t = 1 then (3814697265625 / 2839760855281 : ℚ) else (9 / 32 : ℚ))
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) b hR hO.1 hO.2 hT'⟩
                · have hq193_2' := le_of_not_le' hq193_2
                  by_cases hq193_3 : b.m1 ≤ ((121 / 125 : ℚ) : ℝ) ^ 12 * b.m2
                  · have hB : NPAMM1.FNR.boxOK2 (93 / 128 : ℚ) (47 / 64 : ℚ) (24 / 25 : ℚ) (121 / 125 : ℚ) (31 / 50 : ℚ) (33 / 50 : ℚ) = true := by decide +kernel
                    have hO := hown_NR3 NPAMMF2.MGpW93.P1500.piece hB rfl rfl (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (by norm_num) b hR hw192' hw193 hq193_2' hq193_3 tlo thi
                    exact ⟨⟨18, by norm_num⟩, NPA1.CornerLeaf.PofC b, hO.1, hO.2,
                      hmemI_FM3 NPAMMF2.MGpW93.P1500.piece hB NPAMMF2.MGpW93.P1500.U NPAMMF2.MGpW93.P1500.U.pc rfl rfl rfl NPA1.M4.K01.B0002.L000010_abaaa.DFp rfl false (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (1 : ℚ) (388736063997 / 274877906944 : ℚ)
                        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPA1.M4.K01.B0002.L000010_abaaa.bFp
                        (fun t : Nat => if t = 0 then (471655843734321 / 4096000000000000 : ℚ) else if t = 1 then (3814697265625 / 3138428376721 : ℚ) else (1 / 4 : ℚ))
                        (fun t : Nat => if t = 0 then (1 / 8 : ℚ) else if t = 1 then (244140625 / 191102976 : ℚ) else (9 / 32 : ℚ))
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) b hR hO.1 hO.2 hT'⟩
                  · have hq193_3' := le_of_not_le' hq193_3
                    by_cases hq193_4 : b.m1 ≤ ((122 / 125 : ℚ) : ℝ) ^ 12 * b.m2
                    · have hB : NPAMM1.FNR.boxOK2 (93 / 128 : ℚ) (47 / 64 : ℚ) (121 / 125 : ℚ) (122 / 125 : ℚ) (31 / 50 : ℚ) (33 / 50 : ℚ) = true := by decide +kernel
                      have hO := hown_NR3 NPAMMF2.MGpW93.P1600.piece hB rfl rfl (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (by norm_num) b hR hw192' hw193 hq193_3' hq193_4 tlo thi
                      exact ⟨⟨19, by norm_num⟩, NPA1.CornerLeaf.PofC b, hO.1, hO.2,
                        hmemI_FM3 NPAMMF2.MGpW93.P1600.piece hB NPAMMF2.MGpW93.P1600.U NPAMMF2.MGpW93.P1600.U.pc rfl rfl rfl NPA1.M4.K01.B0002.L000010_abaaa.DFp rfl false (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (1 : ℚ) (388736063997 / 274877906944 : ℚ)
                          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPA1.M4.K01.B0002.L000010_abaaa.bFp
                          (fun t : Nat => if t = 0 then (2030532351196267071090729 / 16777216000000000000000000 : ℚ) else if t = 1 then (3814697265625 / 3297303959104 : ℚ) else (1 / 4 : ℚ))
                          (fun t : Nat => if t = 0 then (1 / 8 : ℚ) else if t = 1 then (3814697265625 / 3138428376721 : ℚ) else (9 / 32 : ℚ))
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) b hR hO.1 hO.2 hT'⟩
                    · have hq193_4' := le_of_not_le' hq193_4
                      by_cases hq193_5 : b.m1 ≤ ((123 / 125 : ℚ) : ℝ) ^ 12 * b.m2
                      · exact (empty_hi b.m1 b.m2 _ _ _ hq193_4' hw192' hs1u (by positivity) (by norm_num)).elim
                      · have hq193_5' := le_of_not_le' hq193_5
                        by_cases hq193_6 : b.m1 ≤ ((124 / 125 : ℚ) : ℝ) ^ 12 * b.m2
                        · exact (empty_hi b.m1 b.m2 _ _ _ hq193_5' hw192' hs1u (by positivity) (by norm_num)).elim
                        · have hq193_6' := le_of_not_le' hq193_6
                          exact (empty_hi b.m1 b.m2 _ _ _ hq193_6' hw192' hs1u (by positivity) (by norm_num)).elim
          · have hw193' := le_of_not_le' hw193
            have qlo147 : ((117 / 125 : ℚ) : ℝ) ^ 12 * b.m2 ≤ b.m1 := qlo_of b.m1 b.m2 _ _ hm1.le (by positivity) hr1u (by norm_num)
            have qhi147 : b.m1 ≤ ((1 : ℚ) : ℝ) ^ 12 * b.m2 := qhi_of b.m1 b.m2 _ _ hm1.le (by positivity) hr0l (by norm_num)
            by_cases hq147_0 : b.m1 ≤ ((118 / 125 : ℚ) : ℝ) ^ 12 * b.m2
            · have hB : NPAMM1.FNR.boxOK2 (47 / 64 : ℚ) (3 / 4 : ℚ) (117 / 125 : ℚ) (118 / 125 : ℚ) (31 / 50 : ℚ) (33 / 50 : ℚ) = true := by decide +kernel
              have hO := hown_NR3 NPAMMF2.MGpW47.P1200.piece hB rfl rfl (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (by norm_num) b hR hw193' cwB qlo147 hq147_0 tlo thi
              exact ⟨⟨20, by norm_num⟩, NPA1.CornerLeaf.PofC b, hO.1, hO.2,
                hmemI_FM3 NPAMMF2.MGpW47.P1200.piece hB NPAMMF2.MGpW47.P1200.U NPAMMF2.MGpW47.P1200.U.pc rfl rfl rfl NPA1.M4.K01.B0002.L000010_abaaa.DFp rfl false (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (1 : ℚ) (388736063997 / 274877906944 : ℚ)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPA1.M4.K01.B0002.L000010_abaaa.bFp
                  (fun t : Nat => if t = 0 then (27650457285110453717001 / 262144000000000000000000 : ℚ) else if t = 1 then (3814697265625 / 2699554153024 : ℚ) else (1 / 4 : ℚ))
                  (fun t : Nat => if t = 0 then (1 / 8 : ℚ) else if t = 1 then (388736063997 / 274877906944 : ℚ) else (9 / 32 : ℚ))
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) b hR hO.1 hO.2 hT'⟩
            · have hq147_0' := le_of_not_le' hq147_0
              by_cases hq147_1 : b.m1 ≤ ((119 / 125 : ℚ) : ℝ) ^ 12 * b.m2
              · have hB : NPAMM1.FNR.boxOK2 (47 / 64 : ℚ) (3 / 4 : ℚ) (118 / 125 : ℚ) (119 / 125 : ℚ) (31 / 50 : ℚ) (33 / 50 : ℚ) = true := by decide +kernel
                have hO := hown_NR3 NPAMMF2.MGpW47.P1300.piece hB rfl rfl (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (by norm_num) b hR hw193' cwB hq147_0' hq147_1 tlo thi
                exact ⟨⟨21, by norm_num⟩, NPA1.CornerLeaf.PofC b, hO.1, hO.2,
                  hmemI_FM3 NPAMMF2.MGpW47.P1300.piece hB NPAMMF2.MGpW47.P1300.U NPAMMF2.MGpW47.P1300.U.pc rfl rfl rfl NPA1.M4.K01.B0002.L000010_abaaa.DFp rfl false (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (1 : ℚ) (388736063997 / 274877906944 : ℚ)
                    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPA1.M4.K01.B0002.L000010_abaaa.bFp
                    (fun t : Nat => if t = 0 then (454673054808467382889 / 4096000000000000000000 : ℚ) else if t = 1 then (3814697265625 / 2839760855281 : ℚ) else (1 / 4 : ℚ))
                    (fun t : Nat => if t = 0 then (1 / 8 : ℚ) else if t = 1 then (3814697265625 / 2699554153024 : ℚ) else (9 / 32 : ℚ))
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) b hR hO.1 hO.2 hT'⟩
              · have hq147_1' := le_of_not_le' hq147_1
                by_cases hq147_2 : b.m1 ≤ ((24 / 25 : ℚ) : ℝ) ^ 12 * b.m2
                · have hB : NPAMM1.FNR.boxOK2 (47 / 64 : ℚ) (3 / 4 : ℚ) (119 / 125 : ℚ) (24 / 25 : ℚ) (31 / 50 : ℚ) (33 / 50 : ℚ) = true := by decide +kernel
                  have hO := hown_NR3 NPAMMF2.MGpW47.P1400.piece hB rfl rfl (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (by norm_num) b hR hw193' cwB hq147_1' hq147_2 tlo thi
                  exact ⟨⟨22, by norm_num⟩, NPA1.CornerLeaf.PofC b, hO.1, hO.2,
                    hmemI_FM3 NPAMMF2.MGpW47.P1400.piece hB NPAMMF2.MGpW47.P1400.U NPAMMF2.MGpW47.P1400.U.pc rfl rfl rfl NPA1.M4.K01.B0002.L000010_abaaa.DFp rfl false (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (1 : ℚ) (388736063997 / 274877906944 : ℚ)
                      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPA1.M4.K01.B0002.L000010_abaaa.bFp
                      (fun t : Nat => if t = 0 then (30610393741939105802449 / 262144000000000000000000 : ℚ) else if t = 1 then (244140625 / 191102976 : ℚ) else (1 / 4 : ℚ))
                      (fun t : Nat => if t = 0 then (1 / 8 : ℚ) else if t = 1 then (3814697265625 / 2839760855281 : ℚ) else (9 / 32 : ℚ))
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) b hR hO.1 hO.2 hT'⟩
                · have hq147_2' := le_of_not_le' hq147_2
                  by_cases hq147_3 : b.m1 ≤ ((121 / 125 : ℚ) : ℝ) ^ 12 * b.m2
                  · have hB : NPAMM1.FNR.boxOK2 (47 / 64 : ℚ) (3 / 4 : ℚ) (24 / 25 : ℚ) (121 / 125 : ℚ) (31 / 50 : ℚ) (33 / 50 : ℚ) = true := by decide +kernel
                    have hO := hown_NR3 NPAMMF2.MGpW47.P1500.piece hB rfl rfl (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (by norm_num) b hR hw193' cwB hq147_2' hq147_3 tlo thi
                    exact ⟨⟨23, by norm_num⟩, NPA1.CornerLeaf.PofC b, hO.1, hO.2,
                      hmemI_FM3 NPAMMF2.MGpW47.P1500.piece hB NPAMMF2.MGpW47.P1500.U NPAMMF2.MGpW47.P1500.U.pc rfl rfl rfl NPA1.M4.K01.B0002.L000010_abaaa.DFp rfl false (385 / 4096 : ℚ) (1 / 8 : ℚ) (1 : ℚ) (2 : ℚ) (1 / 4 : ℚ) (9 / 32 : ℚ) (1 : ℚ) (388736063997 / 274877906944 : ℚ)
                        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) NPA1.M4.K01.B0002.L000010_abaaa.bFp
                        (fun t : Nat => if t = 0 then (7858047974841 / 64000000000000 : ℚ) else if t = 1 then (3814697265625 / 3138428376721 : ℚ) else (1 / 4 : ℚ))
                        (fun t : Nat => if t = 0 then (1 / 8 : ℚ) else if t = 1 then (244140625 / 191102976 : ℚ) else (9 / 32 : ℚ))
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) b hR hO.1 hO.2 hT'⟩
                  · have hq147_3' := le_of_not_le' hq147_3
                    by_cases hq147_4 : b.m1 ≤ ((122 / 125 : ℚ) : ℝ) ^ 12 * b.m2
                    · exact (empty_hi b.m1 b.m2 _ _ _ hq147_3' hw193' hs1u (by positivity) (by norm_num)).elim
                    · have hq147_4' := le_of_not_le' hq147_4
                      by_cases hq147_5 : b.m1 ≤ ((123 / 125 : ℚ) : ℝ) ^ 12 * b.m2
                      · exact (empty_hi b.m1 b.m2 _ _ _ hq147_4' hw193' hs1u (by positivity) (by norm_num)).elim
                      · have hq147_5' := le_of_not_le' hq147_5
                        by_cases hq147_6 : b.m1 ≤ ((124 / 125 : ℚ) : ℝ) ^ 12 * b.m2
                        · exact (empty_hi b.m1 b.m2 _ _ _ hq147_5' hw193' hs1u (by positivity) (by norm_num)).elim
                        · have hq147_6' := le_of_not_le' hq147_6
                          exact (empty_hi b.m1 b.m2 _ _ _ hq147_6' hw193' hs1u (by positivity) (by norm_num)).elim

end NPAMMF2.RRbP.K01.B0002L000010_abaaa

#print axioms NPAMMF2.RRbP.K01.B0002L000010_abaaa.ownFp

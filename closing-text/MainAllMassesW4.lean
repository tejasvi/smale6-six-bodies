import N6Final.TopV1J
import N6Final.RouteKV1
import P10J.L8JoinFinalP10_l6e8_v1
import H147RedV_l6e8_v1
import CaseIpS4EnergyLocks_v1
import CaseIpB8_l6e8g_v1
import H147M04S_l6e8_v1
import CaseIIY1w_r147f_v1
import L8JoinOpenV18_l6e8_v18
import H147Cap_l6e8_v1
import H147RedZ_l6e8_v2
import H147Region_l6e8_v1
import J13.LockBridge_l6e8_v1
import J13.P77ShortBridgeV1
import ZariskiLockP103ClosedJ13_v1
import L8H.CaseIRoutesV6
import N6Fam.C57V1
import GBC146K40NDRbV1
import GBC146K40EqR4V1
import GBC146B1.D3BridgeV1
import H1HEUnscaleBranchClosed_v3
import N6Final.AdaptersV1
import N6Fam.RedCaseIpV1
import CaseIpB2SheetWFinal_v1
import N6Fam.RedY1wV1
import P1S.E2T0.E2TargetFinalV1
import N6Final.AdaptersV3a
import Rc0cR1EqCubesMain_v1
import P1S6Collar.TopTV1
import N6Fam.RedTriKillEV1
import N6Fam.RedTTRV1
import L6E14.TTRTypePPV1
import C167FN.TTR.TTRTopJoinV6Gt17V1
import C167FN.TTR.TTRUnionE4V6V1
import C167FN.TTR.TTRUnionCore5WithHoleV3
import C116SDG.TTRCore5Open3V1
import N6Fam.RedTriKillV1
import P1G1.FinalV12
import N6Final.AdaptersV2a
import C143P99PatFlip99_v4
import GBC143.C143SJV1
import N6Fam.RedJoinV1
import P1S6D2.ResAxV2
import N6Fam.RedNR44V1
import NR44Canon.CloseRERE
import KKC1.C0014HInV1
import N6Fam.RedC146OpenV1
import N6Final.AdaptersV3c
import N6Final.AdaptersV2e
import N6Final.AdaptersV2d
import GBR9AllGlueN6_v1
import CBR1MatchResR3NormL_v2
import RGK1.D3R4CertsRNXV1
import NSTopFinalCanMixed_v1
import N6Fam.C25PhiV1
import NR44Canon.CloseREuNC
import L77K.P77ShortMix3E12345V1
import P6WD.HDW15V35B
import SPSK0.R0.c0014.HnQ
import RBS019.TwFinal
import FCC2A0B.EKS.FieldEV1
import K35OWNB.DownFinalV7fV17
import GBSPS1.TopX5V16
import GBSPS1.HEBC15.BandR15V2
import GBSPS1.Win13RectV1
import SPSROW0.R0X.RowR5V1
import P3A1R1.Row1V8Full
import C127R5FRowG_sps5_v2
import MatchR5Gaps63V1
import GBSPS1.PlaneR1V7
import GBSPS1.PlaneR2V15
import GBSPS1.PlaneR5V5
import GBSPS1.PlaneR6V10
import GBSPS1.X5UnionCV1
import SPSKITE1.Carry.C0014MirV1
import SPSKITE1.Carry.C0014PlainV1
import R05X5HoleRegW5V1
import GBSPS1.X5FaceV3
import GBSPS1.R0G16V1
import GBC146B1.D3LightBridgeV1
import D3Cure1.UsesEV1
import N6Final.JoinV18S
import QSqGermV1
import STRIPTK3.HMonoAV4
import P3A1BPart3.FinalV1
import KiteJoinV1
import KitesJoin
import N6Final.C1KitesNewV1
import C127C6ResidV2
import GBSPS1B.R0FinalV1
import NSTopFinalHMain_v1
import TR1I6.Final
import I6X.FinalV1
import R64.C41B.HoldsV1
import GBC127B1.HpureK4FinalV1
import P3BHI1B.D3Final.V1
import C143NRTOP.Final
import K40Asm.Fields
import N6Final.K64NoLeadV1
import B4S2.EndFinal
import HREST.RestCellAllFinalV1

set_option autoImplicit false

/-!
# N6Final.MainAllMassesW4: the closing text of the proof

`mainTheorem6_all_masses : C133N6.MainTheorem6`, without hypothesis: for every choice of six positive masses the planar Newtonian six-body problem has only
finitely many central configurations up to translation, rotation, scaling and reflection (`C133N6.StatementV1`).

How the text is built:
1. `fused_tables`: the tables of the cells of the 191 classes of diagrams, checked by Lean's kernel. They exclude all cells but a list of residual ones.
2. `ResidualFamilies`, `ResidualAllMassesV18N`: the residual list. A field is one statement about the ends of curves of central configurations that is
   needed for the cells that the tables leave open.
3. `residual_closed`: every field is closed by a theorem. Most fields rest on 23 of the 39 inputs (1 to 6, 20, 22 to 27 and 30 to 39): statements with long computations, printed by Lean in the folder
   `inputs` of this repository. The other fields have proofs of their own; their statements are printed in the folder `other-fields`.

This file shows how the theorem is put together. It imports modules of the full proof and cannot be compiled without them. The code is that of the compiled
file, letter by letter; the comments were written for this release.

The comments use the words of the paper: the diagram numbers of Chang and Chen, Q for the cluster of four bodies, and t (lambda in the paper), S, p for
the triangle of diagram 29 as in Section 7 there. A cell is named by the number that it has in the table of its class; `dictionary/CELLS.tsv` lists these cells. The names of modules
and of theorems are arbitrary labels.
-/

namespace N6Final.W4R

open CC6Full CC6Compose CC6Compose.V3 CC6Compose.PerMass CC6Compose.PerCellK CC6Compose.CellOrd L8.Final L8.Join
open Smale6AllMasses.Open34Closures Smale6AllMasses.GermBridge Smale6AllMasses.CurveEndToSeriesBridge
open Smale6AllMasses.Cell147PsubDeduction

/-! ## The tables -/

/-- the tables of all cells with their certificates, checked by the kernel -/
theorem fused_tables : FusedExclusionAt N6Final.KL L6CheckF.classTableOf L6CheckF.classCertsOf := L6CheckF.fusedK_at

/-- **The main theorem, if the cells that the tables leave open are excluded at positive masses** -/
theorem mainTheorem6_of_tables (hres : N6Final.ResidualAllMasses L6CheckF.classTableOf L6CheckF.classCertsOf) :
    C133N6.MainTheorem6 :=
  N6Final.mainTheorem6_of_residual fused_tables hres

/-! ## What the tables leave open -/

/-- What the tables leave open: the diagrams 7 and 11 (classes 3 and 128), of which type (A) of the paper is excluded inside `hcells_all_p10`,
the ends of diagram 94 (class 147), and the other open cells. -/
structure ResidualFamilies : Prop where
  /-- diagrams 7 and 11 (classes 3 and 128): type (B) of the paper is impossible -/
  hL77 : LockClosed R31.c3Pat77
  /-- diagrams 7 and 11 (classes 3 and 128): type (C) of the paper is impossible -/
  hL103 : LockClosed R31.c3Pat103
  /-- diagram 94 (class 147): no end of this kind at positive masses, under the energy inequality -/
  h147E : L8.H147.H147E
  /-- the other open cells of the tables -/
  hO : OpenClosed L6CheckF.classCertsOf

/-- the families give the exclusion of every residual cell -/
theorem residual_of_families (h : ResidualFamilies) :
    N6Final.ResidualAllMasses L6CheckF.classTableOf L6CheckF.classCertsOf :=
  fun k hk e he _ => hcells_all_p10 h.hL77 h.hL103 (fun {_} hm Eend hE => h.h147E hm Eend hE) h.hO k hk e he

/-- **The main theorem from the families** -/
theorem mainTheorem6_of_families (h : ResidualFamilies) : C133N6.MainTheorem6 :=
  mainTheorem6_of_tables (residual_of_families h)

end N6Final.W4R

namespace N6Final.W4NR

open CC6Full CC6Compose CC6Compose.V3 CC6Compose.PerMass CC6Compose.PerCellK CC6Compose.CellOrd L8.Final L8.Join
open Smale6AllMasses.Open34Closures Smale6AllMasses.GermBridge Smale6AllMasses.CurveEndToSeriesBridge
open Smale6AllMasses.Cell147PsubDeduction

/-- diagram 94 (class 147), both sides of the relation of order two different from 0: the two parts give the whole -/
theorem hB9_of_split (hBM04S : L8.H147.CaseBEndM04SE) (hBNe04 : L8.H147.CaseBEndNe04E9) : L8.H147.CaseBEndRed9E :=
  L8.H147.caseBEndRed9E_of_split (L8.H147.caseBEndM04E_of_slice hBM04S) hBNe04

/-- **The residual list**: one field for each statement that is left when everything else is plugged in -/
structure ResidualAllMassesV18N : Prop where
  /-- diagrams 7 and 11 (classes 3 and 128): the equations of type (B) of the paper, in four real numbers and one complex number, have no solution -/
  hP77Short : Smale6AllMasses.Open34Closures.U9P77.P77ShortClosed
  /-- diagrams 102 and 117 (classes 172 and 173): five cells, with the energy inequality -/
  hUnscaleHE : L6E8G.Join.Orb5i.H1HEUnscaleBranch
  /-- diagram 94 (class 147): degenerate solutions, in which the matrix of the linearized equations of Q is singular -/
  hCR : L8.H147.ColRow.CaseIRoutes6
  /-- diagram 94 (class 147): both sides of the relation of order two are 0 (input 1) -/
  hcIpOff : Smale6AllMasses.CaseIpS4.CaseIpOffDiagPairE
  /-- diagram 94 (class 147): the force of the pair of bodies on Q is proportional to the masses -/
  hcoreY1w : R147F.H147.CaseIICoreC_Y1w
  /-- diagram 94 (class 147): both sides of the relation of order two are different from 0, for all masses (inputs 2 and 3) -/
  hB9 : L8.H147.CaseBEndRed9E
  /-- diagram 29 (class 146), cell 41, S = 0 (inputs 4 and 5) -/
  c146_top41 : L6E14.TriKill.C146TopKill41
  /-- diagram 29 (class 146), cell 41, S different from 0 (input 6 for the solutions that are not real) -/
  c146_ttr41 : L6E14.TriKill.C146TieTopR41
  /-- diagram 29 (class 146), cell 49, S = 0 (inputs 4 and 5) -/
  c146_top49 : L6E14.TriKill.C146TopKill49
  /-- diagram 29 (class 146), cell 49, S different from 0 (from the proof of input 6, which does not use that S and the Y_k are different from 0, and from covers of the real solutions) -/
  c146_ttr49 : L6E14.TriKill.C146TieTopR49
  /-- diagram 29 (class 146), cell 65, S different from 0 (from the same proof and covers) -/
  c146_ttr65 : L6E14.TriKill.C146TieTopR65
  /-- diagram 66 (class 143), cells 13, 15, 17 and 19: a solution of the equations of Q whose moment of inertia is 0 does not satisfy the relation of order one -/
  c143_IC0SFree : E1C143.C143IC0SFree
  /-- diagram 66 (class 143), cells 13, 15 and 17 (input 20) -/
  c143_A0 : E1C143.R59A0IC0SHE
  /-- diagram 66 (class 143), cell 19: a solution that no symmetry makes real is not degenerate if it satisfies the relation of order one with m5 = m6 and 11 (m1 + m2 + m3) < 5 m4 -/
  c143_SJSNRC : E1C143.C143P1SJSharpNRC
  /-- diagram 66 (class 143), cell 19: for a solution that no symmetry makes real, with the relation of order one for m5 = m6, with 11 (m1 + m2 + m3) < 5 m4 and with m1 q1 + m2 q2 + m3 q3 not 0 in this relation, a further relation between the moment of inertia of Q, this sum and the masses does not hold -/
  c143_P25SNRC : E1C143.C143P25LockSharpNRC
  /-- diagram 47 (class 25), cells 0, 22 and 63: the number Phi4 is not 0 at one of the solutions that the symmetries make out of a given one, for m5 = 1 and 0 < m4 < 1 -/
  c25_certPhi4ClOrbM5 : L6E8G.Join.C25n.CertPhi4ClOrbM5
  /-- diagram 98 (class 133): one triangle has a complex shape, the cases that no general argument excludes -/
  c133_D2ResAx : C133D2.D2ResA_GIx
  /-- diagram 98 (class 133): both triangles real and collinear, not both with three equal masses -/
  c133_NR44c1_RERE : L6E8G.C133Ctx.NR44C1Goal_RERE @L6E8G.C133Ctx.C133PSHolderE
  /-- diagram 98 (class 133): one triangle real and collinear, the other equilateral with masses that are not all equal -/
  c133_NR44c1_REuNC : L6E8G.C133Ctx.NR44C1Goal_REuNC @L6E8G.C133Ctx.C133PSHolderE
  /-- diagram 88 (class 127), cell 1 (from the inputs 33 and 35 and the kites) -/
  c127c1 : Smale6AllMasses.Class127Cell1NonMink.Open127c1_NonMink
  /-- diagram 88 (class 127), cell 6: Q a planar central configuration with positive distances outside a small cube round the square with equal masses (input 22) -/
  c127c6_Part3Q : C127Asm.Partition127_c6_v3Q
  /-- diagram 88 (class 127), cell 6: Q the square with four equal masses, (1/2, 1/2, 1/2, -1/2) in the coordinates of the cube (input 22b) -/
  c127c6_realQ : C127Asm.RealQNoGerm127
  /-- diagram 88 (class 127), cell 6: Q real and planar with negative inverse distances (input 23) -/
  c127c6_SignedPS : C127Asm.Open127c6_SignedPS
  /-- diagram 29 (class 146), cell 40, S = 0, degenerate solutions (inputs 24 to 27) -/
  c146_k40nd : L6E8G.Join.C146On3.C146K40ND
  /-- diagram 29 (class 146), cell 40, S different from 0, p = 2/3 (input 30) -/
  c146_k40b : L6E8G.Join.C146On3.C146K40B
  /-- diagram 29 (class 146), cell 40, S = 0, p = 4/5 (inputs 24 to 27) -/
  c146_k40eq : L6E8G.Join.C146On4.C146K40Eq
  /-- diagram 29 (class 146), cell 40, S = 0, p > 4/5, where the step of the next order does not apply (inputs 24 to 27) -/
  c146_k40gtnd : L6E8G.Join.C146On4.C146K40GtND
  /-- diagram 29 (class 146), cell 48, S different from 0, p = 2/3 (input 31) -/
  c146_gapEQ3 : L6E8G.Join.C146On.C146GapEQ3
  /-- diagram 88 (class 127), cell 6: Q on two real null axes (input 32) -/
  c127c6_resid : GBC127A1.MinkB.F.ResidPiecesC2F
  /-- diagram 88 (class 127), cell 6: Q complex, neither a kite nor real up to a factor (input 33) -/
  c127c6_nkCore : GBC127A1.TH3.NonkiteCoreTH3
  /-- diagram 88 (class 127), cell 6: the linearized equations of Q have no further solution that is orthogonal to the first order force (from the inputs 33, 34 and 35) -/
  c127c6_degCoreB : C127Asm.DegCoreCx127c6B
  /-- diagram 88 (class 127), cell 6: X a kite and Y not symmetric, class EE (input 35) -/
  c127c6_kEE_RWT : C127Asm.OpenKite127L_EE_RWT
  /-- diagram 88 (class 127), cell 6: symmetric kites, class EE (input 36) -/
  c127c6_kEE_R3W5 : C127Asm.OpenKite127L_EE_R3W5
  /-- diagram 88 (class 127), cell 6: X a kite and Y not symmetric, class Mixed (input 35) -/
  c127c6_kMx_RWT : C127Asm.OpenKite127L_Mx_RWT
  /-- diagram 88 (class 127), cell 6: symmetric kites, class Mixed, first branch (input 37) -/
  c127c6_kMx_R3B1 : C127Asm.OpenKite127L_Mx_R3B1
  /-- diagram 88 (class 127), cell 6: symmetric kites, class Mixed, second branch (input 37) -/
  c127c6_kMx_R3B2 : C127Asm.OpenKite127L_Mx_R3B2
  /-- diagram 88 (class 127), cell 6: X a kite and Y not symmetric, class OO (input 35) -/
  c127c6_kOO_RWT : C127Asm.OpenKite127L_OO_RWT
  /-- diagram 88 (class 127), cell 6: symmetric kites, antiphase class (input 39) -/
  c127c6_kOO_R3A3 : C127Asm.OpenKite127L_OO_R3A3
  /-- diagram 88 (class 127), cell 6: symmetric kites, class OO (input 38) -/
  c127c6_kOO_R3N : C127Asm.OpenKite127L_OO_R3N
  /-- diagram 29 (class 146), cell 48 (cells 56 and 72 by renaming the bodies), S = 0, p > 2/3, leading ratios not both real (inputs 24 to 27) -/
  c146_gapLT3n3 : L6E8G.Join.C146On5.C146GapLT3N3
  /-- diagram 29 (class 146), cell 64, S different from 0, p = 2/3, Q not on a line (from parts of the proofs of the inputs 30 and 31) -/
  c146_k64lteqnc2 : L6E8G.Join.C146K64f.C146K64LtEqNC2

/-- the exclusion of diagram 94 from its pieces -/
theorem h147E_of_N (h : ResidualAllMassesV18N) : L8.H147.H147E :=
  L8.H147.H147E_of_noEq_open5 L8.H147.noEqMass123End_proved (L8.H147.ColRow.colE_of_routes6 h.hCR)
    (L8.H147.ColRow.rowE_of_routes6 h.hCR)
    (L8.H147.caseIpEndE_of_red (L8.H147.caseIpEndRedE_of_red2 (L8.H147.caseIpEndRed2E_of_split
      Smale6AllMasses.CaseIpS4.caseIpSliceE_proved (L6E8G.Join.CaseIpB8.hipB_of_offDiag h.hcIpOff))))
    (L8.H147.caseIIEndE_of_caseIIEnd (R147F.H147.CaseIIEnd_of_Y1w h.hcoreY1w))
    (L8.H147.caseBEndE_of_red (L8.H147.caseBEndRedE_of_red2 (L8.H147.caseBEndRed2E_of_red3
      (L8.H147.caseBEndRed3E_of_red4 (L8.H147.caseBEndRed4E_of_red5 (L8.H147.caseBEndRed5E_of_red6
        (L8.H147.caseBEndRed6E_of_red7 (L8.H147.caseBEndRed7E_of_red8 (L8.H147.caseBEndRed8E_of_red9 h.hB9)))))))))

/-- the open cells from their fields -/
theorem openV18s_of_N (h : ResidualAllMassesV18N) : OpenClosedV18s L6CheckF.classCertsOf :=
  ⟨h.c146_top41, h.c146_ttr41, h.c146_top49, h.c146_ttr49, h.c146_ttr65, N6Fam.fam_c25_57_noZeroOverZeroA, N6Fam.fam_c25_57_simpleRootsB, N6Fam.fam_c25_57_claimA, N6Fam.fam_c25_57_claimB, h.c143_IC0SFree, h.c143_A0, h.c143_SJSNRC, h.c143_P25SNRC, h.c25_certPhi4ClOrbM5, h.c133_D2ResAx, h.c133_NR44c1_RERE, h.c133_NR44c1_REuNC, h.c127c1, h.c127c6_Part3Q, h.c127c6_realQ, h.c127c6_SignedPS, h.c146_k40nd, h.c146_k40b, h.c146_k40eq, h.c146_k40gtnd, h.c146_gapEQ3, h.c127c6_resid, h.c127c6_nkCore, h.c127c6_degCoreB, h.c127c6_kEE_RWT, h.c127c6_kEE_R3W5, h.c127c6_kMx_RWT, h.c127c6_kMx_R3B1, h.c127c6_kMx_R3B2, h.c127c6_kOO_RWT, h.c127c6_kOO_R3A3, h.c127c6_kOO_R3N, h.c146_gapLT3n3, h.c146_k64lteqnc2⟩

/-- the residual families from the residual list -/
theorem families_of_N (h : ResidualAllMassesV18N) : N6Final.W4R.ResidualFamilies where
  hL77 := Smale6AllMasses.Open34Closures.U9P77.p77_lockClosed_c3Pat77_of_shortClosed h.hP77Short
  hL103 := Smale6AllMasses.Open34Closures.R48.P103Ival.r48_p103_lockClosed
  h147E := h147E_of_N h
  hO := openClosed_of_openClosedV18s h.hUnscaleHE (openV18s_of_N h)

/-- **The main theorem from the residual list** -/
theorem mainTheorem6_of_N (h : ResidualAllMassesV18N) : C133N6.MainTheorem6 :=
  N6Final.W4R.mainTheorem6_of_families (families_of_N h)

end N6Final.W4NR

namespace N6Final.W4Adapt

/-- diagram 29 (class 146), cell 40, S = 0, degenerate solutions, from the statement that the inputs 24 to 27 prove -/
theorem c146_k40nd_of_Rb (h : GBC146.K40ND.C146K40NDRb) : L6E8G.Join.C146On3.C146K40ND :=
  GBC146.K40ND.k40nd_of_Rb h

/-- diagram 29 (class 146), cell 40, S = 0, p = 4/5, from the statement that the inputs 24 to 27 prove -/
theorem c146_k40eq_of_R4 (h : GBC146.K40Eq.C146K40EqR4) : L6E8G.Join.C146On4.C146K40Eq :=
  GBC146.K40Eq.k40eq_of_R4 h

/-- diagram 29 (class 146), cell 40, S = 0, p > 4/5, from the system of equations of the inputs 24 to 27 -/
theorem c146_k40gtnd_of_D3 (h : ∀ R : GBC146B1.D3BridgeV1.D3RawSys, False) : L6E8G.Join.C146On4.C146K40GtND :=
  GBC146B1.D3BridgeV1.k40gtnd_of_raw h

/-- diagram 29 (class 146), cell 48, S = 0, from the three parts that the inputs 24 to 27 prove -/
theorem c146_gapLT3n3_of_parts (h : ∀ R : GBC146B1.D3BridgeV1.D3RawSys, False)
    (h4 : GBC146B1.ResRedV1.C146GapLT3D4a) (hE : GBC146B1.ResRedV1.C146GapLT3EqE) :
    L6E8G.Join.C146On5.C146GapLT3N3 :=
  GBC146B1.ResRedV1.gapN3_of_parts (GBC146B1.D3BridgeV1.gapLT3D3_of_raw h) h4 hE

end N6Final.W4Adapt

/-! ## Diagram 88 (class 127), cell 6: negative inverse distances -/

namespace N6Final.W4Sps

open GBSPS1

open C127T3 C127T3.X4P

/-- negative inverse distances, the second pattern of signs -/
theorem hBoxRowR5_1v26 : HBoxRowR5 1 :=
  fun i j k l hi hj hk hl =>
    boxKillR5_of_boxKill (P3A1R1.Row1V8Full.boxAll1 W13 W34 win13Rect_W13 i j k l hi hj hk hl)

/-- **Negative inverse distances**: from the first pattern of signs; all other patterns are closed -/
theorem signedPS_C_of_open_x5_v26 {K : ℝ → ℝ → ℝ → ℝ → (Fin 4 → Fin 4 → ℝ) → Prop}
    (hb0 : HBoxRowR5U K 0) :
    C127Asm.X5P.GBU.Open127c6_SignedPS_C K :=
  signedPS_C_of_open_x5_v3U0 hb0 hBoxRowR5_1v26 hBoxRowR5_2v16
    (SPSR5.RowG2.hBoxRowR5_5 WSPSR5Gaps63.MatchV1.hG5_exact)
    hBoxRowR5_13v16 hBoxRowR5_15v16
    PLB.hR4RowX5_1_v7
    PLB.hR4RowX5_2_v15
    (PLB.hR4RowX5_5_v5 C127T3.CT.R05X5HoleRegW5.hRem13 C127T3.CT.R05X5HoleRegW5.hRem23)
    PLB.hR4RowX5_6_v10
    PL.hR4RowX5_13 (PL.hR4RowX5_15_v2 SPSP1.GBC15.bandKill_C14_r15)

/-- **Negative inverse distances**, the field itself, from the parts of the first pattern of signs (input 23) -/
theorem signedPS_of_open_x5_v26
    (h4 : ∀ i k : ℕ, (i = 15 ∨ i = 16) → (k = 15 ∨ k = 16) → SPSKITE1.Carry.C0014Q.HnQ i 0 k 14)
    (hin4 : ∀ i k : ℕ, (i = 15 ∨ i = 16) → (k = 15 ∨ k = 16) → SPSKITE1.Carry.C0014Plain.HIn i 0 k 14)
    (hG0X : SPSROW0.R0X.Gaps0R5X) :
    C127Asm.Open127c6_SignedPS :=
  signedPS_of_C_faceQ (signedPS_C_of_open_x5_v26 (hBoxRowR5U_faceQ_of_Q
    (SPSKITE1.Carry.C0014Q.hBoxRowR5Q_c0014_of_strong h4 hin4 (SPSROW0.R0X.hRestR5_0 hG0X))))

end N6Final.W4Sps

namespace N6Final.AllMassesW4

/-- **Every field of the residual list is a closed theorem** -/
theorem residual_closed : N6Final.W4NR.ResidualAllMassesV18N :=
  ⟨(Smale6AllMasses.Open34Closures.L77A.l77j_shortClosed_of_hD P6WD.HD.hD_closed),
    Smale6AllMasses.Open34Closures.C128.hUnscaleHE_holds,
    RK909OWN.DownFinal7fTopV17.caseIRoutes6_downFinal7fV17,
    (Smale6AllMasses.CaseIpB2.NSTop.FinalI6i.CanMixed.hcIpOff_of_mainV4 Smale6AllMasses.CaseIpB2.NSTop.FinalI6i.HMain_v1.hMain),
    (N6Fam.fam_hcoreY1w RouteC.P1SE2T0.Final.e2target),
    (GBR9.caseBEndRed9E_of_all L8.H147.noEqMass123End_proved (L8.H147.ColRow.colE_of_routes6 RK909OWN.DownFinal7fTopV17.caseIRoutes6_downFinal7fV17) (L8.H147.ColRow.rowE_of_routes6 RK909OWN.DownFinal7fTopV17.caseIRoutes6_downFinal7fV17) (L8.H147.caseIpEndE_of_red (L8.H147.caseIpEndRedE_of_red2 (L8.H147.caseIpEndRed2E_of_split Smale6AllMasses.CaseIpS4.caseIpSliceE_proved (L6E8G.Join.CaseIpB8.hipB_of_offDiag (Smale6AllMasses.CaseIpB2.NSTop.FinalI6i.CanMixed.hcIpOff_of_mainV4 Smale6AllMasses.CaseIpB2.NSTop.FinalI6i.HMain_v1.hMain))))) (L8.H147.caseIIEndE_of_caseIIEnd (R147F.H147.CaseIIEnd_of_Y1w (N6Fam.fam_hcoreY1w RouteC.P1SE2T0.Final.e2target)))
      (FCC2A0B.MonoAFE.resGenAll_of_fieldE STRIPTK3.V4.hMonoA HREST.restCellAll_final) _root_.resTw12only
      (CaseBRest1.resR3NormL_of_collarU100 P1S6Collar.resR3CollarU100_holds)),
    (N6Fam.fam_c146_top41E I6X.hZ41Emm I6X.hZ41Epp),
    (C167FN.TTRTopJoinV6Gt17.tieTopR41_of_unions6_gt17 C167FN.TTRUnion.e4v6
      (C167FN.TTRUnion.core5_gt17_of_withHole C116SDG.TTRCore5Open3.core5Open3WithHole) L6E14.TriKill.ttrTypePP TR1I6.Final.input_6),
    (N6Fam.fam_c146_top49E I6X.hZ41Emm I6X.hZ41Epp),
    R64.C41B.c146_ttr49,
    R64.C41B.c146_ttr65,
    (N6Final.Adapt.c143_IC0SFree_of_P1Gen P1G1.Inst.p1Gen_closed),
    (N6Final.Adapt2.c143_A0_of_parts C143P99Final.patFlip_pat9_9 C143NRTOP.hNR_final),
    GBC143.c143_SJSNRC,
    N6Final.Adapt.c143_P25SNRC_closed,
    N6Fam.fam_c25_certPhi4ClOrbM5,
    (N6Fam.fam_c133_D2ResAx P1S6D2.d2ChartKA_Master_holds),
    (N6Fam.fam_c133_NR44c1_RERE NR44Canon.CloseRERE.nr44C1_RERE_Canon_proved),
    (N6Fam.fam_c133_NR44c1_REuNC NR44Canon.CloseREuNC.nr44C1_REuNC_Canon_proved),
    (N6Final.C1KitesNew.open127c1_NonMink_of_newCover B4S2.nonkiteCoreTH3_final GBC127B1.HpureK4FinalV1.hpureK4_final KitesV1.cover),
    P3A1BPart3.FinalV1.partition127_c6_v3Q, DC66Q.realQNoGerm127,
    (N6Final.W4Sps.signedPS_of_open_x5_v26 SPSK0.R0.hnQc0014_h4 KKC1.C0014HIn.hin4 (GBSPS1.R0G16.gaps0R5X_of_X16 GBSPS1B.R0Final.sps_hG16)),
    (N6Final.W4Adapt.c146_k40nd_of_Rb (D3Cure1.hRb_of_certsRNXE P3BHI1B.D3Final.hD3R4E)),
    (N6Fam.fam_c146_k40b K40Asm.Fields.hK40BNC2),
    (N6Final.W4Adapt.c146_k40eq_of_R4 (D3Cure1.hR4_of_certsRNXE P3BHI1B.D3Final.hD3R4E)),
    (N6Final.W4Adapt.c146_k40gtnd_of_D3 (fun R => D3Cure1.hD3L_of_certsRNXE P3BHI1B.D3Final.hD3R4E (GBC146B1.D3LightBridgeV1.toLight R))),
    (N6Fam.fam_c146_gapEQ3 K40Asm.Fields.hGapEQ3NC2),
    C127C6ResidV2.c127c6_resid,
    B4S2.nonkiteCoreTH3_final,
    (N6Final.Adapt3.degCoreB_of_coreN (GBC127A1.TH3.nonkiteMR_of_coreTH3 Smale6AllMasses.Class127Dziobek.t4GermAllP_proved B4S2.nonkiteCoreTH3_final) GBC127B1.HpureK4FinalV1.hpureK4_final KitesV1.input34),
    (N6Final.Adapt2e.kEE_RWT_of_hpure GBC127B1.HpureK4FinalV1.hpureK4_final),
    KitesV1.input36,
    (N6Final.Adapt2e.kMx_RWT_of_hpure GBC127B1.HpureK4FinalV1.hpureK4_final),
    (N6Final.Adapt2.kMx_R3B1_of_kite KitesV1.input37),
    (N6Final.Adapt2.kMx_R3B2_of_kite KitesV1.input37),
    (N6Final.Adapt2e.kOO_RWT_of_hpure GBC127B1.HpureK4FinalV1.hpureK4_final),
    KitesV1.input39,
    (N6Final.Adapt2.kOO_R3N_of_kite KitesV1.input38),
    (N6Final.W4Adapt.c146_gapLT3n3_of_parts (fun R => D3Cure1.hD3L_of_certsRNXE P3BHI1B.D3Final.hD3R4E (GBC146B1.D3LightBridgeV1.toLight R)) (D3Cure1.hGap4_of_certsRNXE P3BHI1B.D3Final.hD3R4E) (D3Cure1.hGapE_of_certsRNXE P3BHI1B.D3Final.hD3R4E)),
    N6Final.K64NoLead.c146_k64lteqnc2⟩

/-- **Smale's sixth problem for six bodies in the plane, all positive masses.** No hypothesis. -/
theorem mainTheorem6_all_masses : C133N6.MainTheorem6 :=
  N6Final.W4NR.mainTheorem6_of_N residual_closed

end N6Final.AllMassesW4

#print axioms N6Final.AllMassesW4.mainTheorem6_all_masses

example : C133N6.MainTheorem6 := N6Final.AllMassesW4.mainTheorem6_all_masses

import NPBS3C.CKRK1_b0_r15o16R2RecV1
import NPBS3C.CKRK1_b0_r15o16R2V1
import LGB.BUExV1
import PPBFace1.NPB.OwnBandGV1
import PPBFace1.NPB.BHGlueV2
import MPCORN1.RestrictMPV1
import SPSP3.D3PTMNbPieceV1
import SPSP3.D3PTMGlueNbV4
import SPSP3.D3PTMBandCoreV1
import PPBN1.HkDigV1
import PPBN1M.ZzcV1
import PTMCore1.RBoxV2
import PTMCore1.CanonV2

set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 100000

/-! MPCORN1.BHM.CKRK1_b0_r15o16R2 (chart MPT, band pins Q2PK.Corn.gRK1b P): the half-plane lemma of NP-B MP near band piece CKRK1_b0_r15o16R2
(manifest group g0, root 2) for the owner by group avoidance: every point of the piece's u-group has Im ah <= 0
and |ah| <= 2 (ah = q.1 / (eps mu^6)); `halfN`: the record-free owner package `PPBFace1.NPB.OwnBandG.HalfMP0` of the piece.
Standard axioms only. -/

namespace MPCORN1.BHM.CKRK1_b0_r15o16R2

open PTM PTMCore1

theorem hk_hL : LayOK LAY_n3d8s184 := ⟨LAY_n3d8s184_ok, by decide, by decide⟩
theorem hk_len : (decTube LAY_n3d8s184 NPBS3C.CKRK1_b0_r15o16R2.RU).cen.length = 1 := by decide +kernel
theorem hk_mk : (mk LAY_n3d8s184 ((decTube LAY_n3d8s184 NPBS3C.CKRK1_b0_r15o16R2.RU).cen.getD 0 (0, 0)).1 ((decTube LAY_n3d8s184 NPBS3C.CKRK1_b0_r15o16R2.RU).cen.getD 0 (0, 0)).2).2 = true := by decide +kernel
theorem hk_norm : (norm LAY_n3d8s184 (sub (mk LAY_n3d8s184 ((decTube LAY_n3d8s184 NPBS3C.CKRK1_b0_r15o16R2.RU).cen.getD 0 (0, 0)).1 ((decTube LAY_n3d8s184 NPBS3C.CKRK1_b0_r15o16R2.RU).cen.getD 0 (0, 0)).2).1 (cst (23311597568) (-1152921542417793024)))).2 = true := by decide +kernel
theorem hk_hi : hi (norm LAY_n3d8s184 (sub (mk LAY_n3d8s184 ((decTube LAY_n3d8s184 NPBS3C.CKRK1_b0_r15o16R2.RU).cen.getD 0 (0, 0)).1 ((decTube LAY_n3d8s184 NPBS3C.CKRK1_b0_r15o16R2.RU).cen.getD 0 (0, 0)).2).1 (cst (23311597568) (-1152921542417793024)))).1 = 114261853219840 := by decide +kernel
theorem hk_rad : (decTube LAY_n3d8s184 NPBS3C.CKRK1_b0_r15o16R2.RU).rad.getD 0 0 = 166343398324794 := by decide +kernel

/-- the u-tube centre stays within `hiV` of its constant digit on the box -/
theorem hk_cen (P : ℕ → ℝ) (hbox : InBox 60 NPBS3C.CKRK1_b0_r15o16R2.CS NPBS3C.CKRK1_b0_r15o16R2.HS P) :
    ‖SPSP1.D3PTM.cenAt NPBS3C.CKRK1_b0_r15o16R2.CS NPBS3C.CKRK1_b0_r15o16R2.HS (cenOf LAY_n3d8s184 (decTube LAY_n3d8s184 NPBS3C.CKRK1_b0_r15o16R2.RU).cen) P 0 - ((((23311597568 : ℤ) : ℂ) + ((-1152921542417793024 : ℤ) : ℂ) * Complex.I) / 2 ^ 60)‖ ≤ ((114261853219840 : ℕ) : ℝ) / 2 ^ 60 := by
  have hb : tOf LAY_n3d8s184.SC NPBS3C.CKRK1_b0_r15o16R2.CS NPBS3C.CKRK1_b0_r15o16R2.HS P ∈ PD 3 := boxP_PD_of NPBS3C.CKRK1_b0_r15o16R2.box_ok (tOf_mem hbox)
  have hH := cenAt_holds hk_hL hk_mk (PD 3)
  have hd := PPBN1.HkDig.dev_of_holds hk_hL.df (subset_refl _) hH (23311597568) (-1152921542417793024) hk_norm _ hb
  rw [hk_hi] at hd
  have hc : SPSP1.D3PTM.cenAt NPBS3C.CKRK1_b0_r15o16R2.CS NPBS3C.CKRK1_b0_r15o16R2.HS (cenOf LAY_n3d8s184 (decTube LAY_n3d8s184 NPBS3C.CKRK1_b0_r15o16R2.RU).cen) P 0 = cenAt LAY_n3d8s184 ((decTube LAY_n3d8s184 NPBS3C.CKRK1_b0_r15o16R2.RU).cen.getD 0 (0, 0)) (tOf 60 NPBS3C.CKRK1_b0_r15o16R2.CS NPBS3C.CKRK1_b0_r15o16R2.HS P) := by
    show (cenOf LAY_n3d8s184 (decTube LAY_n3d8s184 NPBS3C.CKRK1_b0_r15o16R2.RU).cen (tOf 60 NPBS3C.CKRK1_b0_r15o16R2.CS NPBS3C.CKRK1_b0_r15o16R2.HS P)).getD 0 0 = _
    simp [cenOf, hk_len]
  rw [hc]
  exact hd

/-- **half-plane lemma** of the piece's u-group (manifest group g0) -/
theorem half (P : ℕ → ℝ) (hB : SPSP3.D3PTMB.InBoxNbG4 Q2PK.Corn.gRK1b NPBS3C.CKRK1_b0_r15o16R2.CS NPBS3C.CKRK1_b0_r15o16R2.HS P) (q : ℂ × ℂ)
    (hq : SPSP3.D3PTMB.memUDNb Q2PK.Corn.gRK1b (fun P => SPSP1.D3PTM.cenAt NPBS3C.CKRK1_b0_r15o16R2.CS NPBS3C.CKRK1_b0_r15o16R2.HS (cenOf LAY_n3d8s184 (decTube LAY_n3d8s184 NPBS3C.CKRK1_b0_r15o16R2.RU).cen) P 0) (fun _ => SPSP1.D3PTM.radAt (decTube LAY_n3d8s184 NPBS3C.CKRK1_b0_r15o16R2.RU).rad 0) P q) :
    (q.1 / SPSP3.D3PTMB.epsG Q2PK.Corn.gRK1b P / SPSP3.D3PTMB.muG Q2PK.Corn.gRK1b P ^ 6).im ≤ 0 ∧ ‖q.1 / SPSP3.D3PTMB.epsG Q2PK.Corn.gRK1b P / SPSP3.D3PTMB.muG Q2PK.Corn.gRK1b P ^ 6‖ ≤ 2 := by
  obtain ⟨hbox, -, -⟩ := hB
  have hcen := hk_cen P hbox
  have hr : SPSP1.D3PTM.radAt (decTube LAY_n3d8s184 NPBS3C.CKRK1_b0_r15o16R2.RU).rad 0 = ((166343398324794 : ℕ) : ℝ) / 2 ^ 60 := by
    show ((((decTube LAY_n3d8s184 NPBS3C.CKRK1_b0_r15o16R2.RU).rad.getD 0 0 : ℕ) : ℝ)) / 2 ^ 60 = _
    rw [hk_rad]
  unfold SPSP3.D3PTMB.memUDNb at hq
  dsimp only at hq
  rw [hr] at hq
  have hV : ‖(q.1 / SPSP3.D3PTMB.epsG Q2PK.Corn.gRK1b P / SPSP3.D3PTMB.muG Q2PK.Corn.gRK1b P ^ 6) - ((((23311597568 : ℤ) : ℂ) + ((-1152921542417793024 : ℤ) : ℂ) * Complex.I) / 2 ^ 60)‖ ≤ ((114261853219840 : ℝ) + 166343398324794) / 2 ^ 60 := by
    have h3 := norm_sub_le_norm_sub_add_norm_sub (q.1 / SPSP3.D3PTMB.epsG Q2PK.Corn.gRK1b P / SPSP3.D3PTMB.muG Q2PK.Corn.gRK1b P ^ 6) (SPSP1.D3PTM.cenAt NPBS3C.CKRK1_b0_r15o16R2.CS NPBS3C.CKRK1_b0_r15o16R2.HS (cenOf LAY_n3d8s184 (decTube LAY_n3d8s184 NPBS3C.CKRK1_b0_r15o16R2.RU).cen) P 0) ((((23311597568 : ℤ) : ℂ) + ((-1152921542417793024 : ℤ) : ℂ) * Complex.I) / 2 ^ 60)
    have e : ((114261853219840 : ℝ) + 166343398324794) / 2 ^ 60 = ((166343398324794 : ℕ) : ℝ) / 2 ^ 60 + ((114261853219840 : ℕ) : ℝ) / 2 ^ 60 := by push_cast; ring
    rw [e]
    linarith
  have hd0 : (((((23311597568 : ℤ) : ℂ) + ((-1152921542417793024 : ℤ) : ℂ) * Complex.I) / 2 ^ 60)).re = (23311597568 : ℝ) / 2 ^ 60 ∧
      (((((23311597568 : ℤ) : ℂ) + ((-1152921542417793024 : ℤ) : ℂ) * Complex.I) / 2 ^ 60)).im = (-1152921542417793024 : ℝ) / 2 ^ 60 := by
    have e2 : (2 : ℂ) ^ 60 = (((2 : ℝ) ^ 60 : ℝ) : ℂ) := by push_cast; ring
    rw [e2, Complex.div_ofReal_re, Complex.div_ofReal_im]
    constructor <;> simp
  have him := Complex.abs_im_le_norm ((q.1 / SPSP3.D3PTMB.epsG Q2PK.Corn.gRK1b P / SPSP3.D3PTMB.muG Q2PK.Corn.gRK1b P ^ 6) - ((((23311597568 : ℤ) : ℂ) + ((-1152921542417793024 : ℤ) : ℂ) * Complex.I) / 2 ^ 60))
  rw [Complex.sub_im, hd0.2] at him
  have h4 := abs_le.mp (le_trans him hV)
  have hc : ((-1152921542417793024 : ℝ) / 2 ^ 60) + ((114261853219840 : ℝ) + 166343398324794) / 2 ^ 60 ≤ 0 := by norm_num
  refine ⟨by linarith [h4.2, hc], ?_⟩
  have hn : ‖(((((23311597568 : ℤ) : ℂ) + ((-1152921542417793024 : ℤ) : ℂ) * Complex.I) / 2 ^ 60))‖ ≤ (23311597568 + 1152921542417793024) / 2 ^ 60 := by
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
    rw [hd0.1, hd0.2]
    rw [abs_div, abs_div]
    norm_num
  calc ‖q.1 / SPSP3.D3PTMB.epsG Q2PK.Corn.gRK1b P / SPSP3.D3PTMB.muG Q2PK.Corn.gRK1b P ^ 6‖ ≤ ‖(q.1 / SPSP3.D3PTMB.epsG Q2PK.Corn.gRK1b P / SPSP3.D3PTMB.muG Q2PK.Corn.gRK1b P ^ 6) - ((((23311597568 : ℤ) : ℂ) + ((-1152921542417793024 : ℤ) : ℂ) * Complex.I) / 2 ^ 60)‖ +
        ‖(((((23311597568 : ℤ) : ℂ) + ((-1152921542417793024 : ℤ) : ℂ) * Complex.I) / 2 ^ 60))‖ := norm_le_norm_sub_add _ _
    _ ≤ ((114261853219840 : ℝ) + 166343398324794) / 2 ^ 60 + (23311597568 + 1152921542417793024) / 2 ^ 60 := add_le_add hV hn
    _ ≤ 2 := by norm_num

/-- **the record-free owner package** of piece CKRK1_b0_r15o16R2 (manifest group g0) -/
theorem halfN : PPBFace1.NPB.OwnBandG.HalfMP0 (MPCORN1.Restrict.restrictP NPBS3C.CKRK1_b0_r15o16R2.piece (MPCORN1.Restrict.condB Q2PK.Corn.gRK1b)) :=
  MPCORN1.Restrict.halfMP0_restrict (g := Q2PK.Corn.gRK1b) (CS := NPBS3C.CKRK1_b0_r15o16R2.CS) (HS := NPBS3C.CKRK1_b0_r15o16R2.HS) (cU := fun P => SPSP1.D3PTM.cenAt NPBS3C.CKRK1_b0_r15o16R2.CS NPBS3C.CKRK1_b0_r15o16R2.HS (cenOf LAY_n3d8s184 (decTube LAY_n3d8s184 NPBS3C.CKRK1_b0_r15o16R2.RU).cen) P 0)
    (RU := fun _ => SPSP1.D3PTM.radAt (decTube LAY_n3d8s184 NPBS3C.CKRK1_b0_r15o16R2.RU).rad 0)
    (fun _ h => h) (fun _ _ h => h)
    (fun _ _ h => h) (LGB.qnb_zero_of_tabNb4L HRA2.MCT.TabCornMPRK1bV1.tab_n3d8 NPBS3C.CKRK1_b0_r15o16R2.lay_ok rfl NPBS3C.CKRK1_b0_r15o16R2.box_ok rfl NPBS3C.CKRK1_b0_r15o16R2.tubeU_ok rfl) half

end MPCORN1.BHM.CKRK1_b0_r15o16R2

#print axioms MPCORN1.BHM.CKRK1_b0_r15o16R2.hk_cen
#print axioms MPCORN1.BHM.CKRK1_b0_r15o16R2.half
#print axioms MPCORN1.BHM.CKRK1_b0_r15o16R2.halfN

import NPAMMF2.KeyC0FMMXV1
import NPRLC.TieC0FMPV1
import NPRLC.TieC18FPMFEV2

set_option autoImplicit false
set_option maxHeartbeats 8000000


namespace NPAMMF2.TC0FMMX

open HA1.GK L8B.F1.Iv CHTail.LC D3Mult.D3Inst CHTail.URoot D3TH2.Fibre2 CHTail.GK HRA1.RA NPAL1.RA CHTail.Twin HAL1.LP1
  HAL1.LP1.CECOR NPAL1.RAG
open NPRL1.FS (inBoxS)
open NPRLC.RC0 (baseC0 boxOKC0 boxC0_q0)
open NPRLC.PGTKFE (TieWHolds)
open NPRLC.TC0FMP (tieSZ0)
open NPRLC.TC18FPMFE2 (tieA_of_wsum_in)
open NPRLC.KC0FMP (tPFcP tPFcM tPFdP tPFdM)
open NPRLC3.PC0FMP4 (toF)
open NPAMMF2.KC0FMMX

noncomputable section

def exMM : Nat → ℤ × ℤ × ℤ := fun g => match g with
  | 0 => (0, 0, 9)
  | 1 => (9, 9, 9)
  | 2 => (9, 9, 18)
  | 3 => (12, 12, 12)
  | 4 => (14, 6, 5)
  | 5 => (14, 6, 14)
  | 6 => (14, 6, 23)
  | 7 => (15, 15, 15)
  | 8 => (15, 15, 24)
  | 9 => (21, 21, 21)
  | 10 => (21, 21, 30)
  | 11 => (23, 15, 23)
  | 12 => (23, 15, 32)
  | 13 => (26, 18, 26)
  | 14 => (35, 27, 35)
  | 15 => (35, 27, 44)
  | 16 => (42, 18, 42)
  | 17 => (48, 24, 48)
  | 18 => (54, 30, 54)
  | 19 => (57, 33, 57)
  | 20 => (57, 33, 66)
  | 21 => (63, 39, 63)
  | _ => (63, 39, 72)

theorem n_PFcP_PFf (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFcP.kd.zOf P u2 u3 X 4‖ = P 0 ^ (54 : ℤ) * P 1 ^ (30 : ℤ) * P 2 ^ (54 : ℤ) * ‖rPFf.kd.zOf P u2 u3 X 4‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  have h := NPAL1.FNR.norm_inv3 (P 0) (P 1) (P 2) h0 h1 h2 (-54) (-30) (-54) (GBC146C1.NPAKC0F.tie_PFcP_PFf_4 (-1) (-1) P h0 h1 h2 u2 u3 X)
  simp only [neg_neg, neg_zero] at h
  exact h
theorem n_PFaPP_PFcP (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFaPP.kd.zOf P u2 u3 X 4‖ = P 0 ^ (9 : ℤ) * P 1 ^ (9 : ℤ) * P 2 ^ (9 : ℤ) * ‖rPFcP.kd.zOf P u2 u3 X 4‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  exact GBC146C1.NPAKC0F.tie_PFcP_PFaPP_4 (-1) (-1) P h0 h1 h2 u2 u3 X
theorem n_PFaTMM_PFcP (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFaTMM.kd.zOf P u2 u3 X 4‖ = P 0 ^ (9 : ℤ) * P 1 ^ (9 : ℤ) * P 2 ^ (18 : ℤ) * ‖rPFcP.kd.zOf P u2 u3 X 4‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  exact GBC146C1.NPAKC0F.tie_PFcP_PFaTMM_4 (-1) (-1) P h0 h1 h2 u2 u3 X
theorem n_PFdP_PFcP (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFdP.kd.zOf P u2 u3 X 5‖ = P 0 ^ (14 : ℤ) * P 1 ^ (6 : ℤ) * P 2 ^ (14 : ℤ) * ‖rPFcP.kd.zOf P u2 u3 X 5‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  exact GBC146C1.NPAKC0F.tie_PFcP_PFdP_5 (-1) (-1) P h0 h1 h2 u2 u3 X
theorem n_PFdM_PFcP (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFdM.kd.zOf P u2 u3 X 5‖ = P 0 ^ (14 : ℤ) * P 1 ^ (6 : ℤ) * P 2 ^ (14 : ℤ) * ‖rPFcP.kd.zOf P u2 u3 X 5‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  exact GBC146C1.NPAKC0F.tie_PFcP_PFdM_5 (-1) (-1) P h0 h1 h2 u2 u3 X
theorem n_PFbPP_PFcP (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFbPP.kd.zOf P u2 u3 X 5‖ = P 0 ^ (23 : ℤ) * P 1 ^ (15 : ℤ) * P 2 ^ (23 : ℤ) * ‖rPFcP.kd.zOf P u2 u3 X 5‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  exact GBC146C1.NPAKC0F.tie_PFcP_PFbPP_5 (-1) (-1) P h0 h1 h2 u2 u3 X
theorem n_PFbTMM_PFcP (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFbTMM.kd.zOf P u2 u3 X 5‖ = P 0 ^ (23 : ℤ) * P 1 ^ (15 : ℤ) * P 2 ^ (32 : ℤ) * ‖rPFcP.kd.zOf P u2 u3 X 5‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  exact GBC146C1.NPAKC0F.tie_PFcP_PFbTMM_5 (-1) (-1) P h0 h1 h2 u2 u3 X
theorem n_PFcP_PFe (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFcP.kd.zOf P u2 u3 X 4‖ = P 0 ^ (12 : ℤ) * P 1 ^ (12 : ℤ) * P 2 ^ (12 : ℤ) * ‖rPFe3.kd.zOf P u2 u3 X 4‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  have h := NPAL1.FNR.norm_inv3 (P 0) (P 1) (P 2) h0 h1 h2 (-12) (-12) (-12) (GBC146C1.NPAKC0F.tie_PFcP_PFe_4 (-1) (-1) P h0 h1 h2 u2 u3 X)
  simp only [neg_neg, neg_zero] at h
  exact h
theorem n_PFcM_PFf (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFcM.kd.zOf P u2 u3 X 4‖ = P 0 ^ (54 : ℤ) * P 1 ^ (30 : ℤ) * P 2 ^ (54 : ℤ) * ‖rPFf.kd.zOf P u2 u3 X 4‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  have h := NPAL1.FNR.norm_inv3 (P 0) (P 1) (P 2) h0 h1 h2 (-54) (-30) (-54) (GBC146C1.NPAKC0F.tie_PFcM_PFf_4 (-1) (-1) P h0 h1 h2 u2 u3 X)
  simp only [neg_neg, neg_zero] at h
  exact h
theorem n_PFaPP_PFcM (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFaPP.kd.zOf P u2 u3 X 4‖ = P 0 ^ (9 : ℤ) * P 1 ^ (9 : ℤ) * P 2 ^ (9 : ℤ) * ‖rPFcM.kd.zOf P u2 u3 X 4‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  exact GBC146C1.NPAKC0F.tie_PFcM_PFaPP_4 (-1) (-1) P h0 h1 h2 u2 u3 X
theorem n_PFaTMM_PFcM (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFaTMM.kd.zOf P u2 u3 X 4‖ = P 0 ^ (9 : ℤ) * P 1 ^ (9 : ℤ) * P 2 ^ (18 : ℤ) * ‖rPFcM.kd.zOf P u2 u3 X 4‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  exact GBC146C1.NPAKC0F.tie_PFcM_PFaTMM_4 (-1) (-1) P h0 h1 h2 u2 u3 X
theorem n_PFdP_PFcM (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFdP.kd.zOf P u2 u3 X 5‖ = P 0 ^ (14 : ℤ) * P 1 ^ (6 : ℤ) * P 2 ^ (14 : ℤ) * ‖rPFcM.kd.zOf P u2 u3 X 5‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  exact GBC146C1.NPAKC0F.tie_PFcM_PFdP_5 (-1) (-1) P h0 h1 h2 u2 u3 X
theorem n_PFdM_PFcM (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFdM.kd.zOf P u2 u3 X 5‖ = P 0 ^ (14 : ℤ) * P 1 ^ (6 : ℤ) * P 2 ^ (14 : ℤ) * ‖rPFcM.kd.zOf P u2 u3 X 5‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  exact GBC146C1.NPAKC0F.tie_PFcM_PFdM_5 (-1) (-1) P h0 h1 h2 u2 u3 X
theorem n_PFbPP_PFcM (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFbPP.kd.zOf P u2 u3 X 5‖ = P 0 ^ (23 : ℤ) * P 1 ^ (15 : ℤ) * P 2 ^ (23 : ℤ) * ‖rPFcM.kd.zOf P u2 u3 X 5‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  exact GBC146C1.NPAKC0F.tie_PFcM_PFbPP_5 (-1) (-1) P h0 h1 h2 u2 u3 X
theorem n_PFbTMM_PFcM (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFbTMM.kd.zOf P u2 u3 X 5‖ = P 0 ^ (23 : ℤ) * P 1 ^ (15 : ℤ) * P 2 ^ (32 : ℤ) * ‖rPFcM.kd.zOf P u2 u3 X 5‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  exact GBC146C1.NPAKC0F.tie_PFcM_PFbTMM_5 (-1) (-1) P h0 h1 h2 u2 u3 X
theorem n_PFcM_PFe (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFcM.kd.zOf P u2 u3 X 4‖ = P 0 ^ (12 : ℤ) * P 1 ^ (12 : ℤ) * P 2 ^ (12 : ℤ) * ‖rPFe3.kd.zOf P u2 u3 X 4‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  have h := NPAL1.FNR.norm_inv3 (P 0) (P 1) (P 2) h0 h1 h2 (-12) (-12) (-12) (GBC146C1.NPAKC0F.tie_PFcM_PFe_4 (-1) (-1) P h0 h1 h2 u2 u3 X)
  simp only [neg_neg, neg_zero] at h
  exact h
theorem n_PFaPP_PFf (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFaPP.kd.zOf P u2 u3 X 4‖ = P 0 ^ (63 : ℤ) * P 1 ^ (39 : ℤ) * P 2 ^ (63 : ℤ) * ‖rPFf.kd.zOf P u2 u3 X 4‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  exact GBC146C1.NPAKC0F.tie_PFf_PFaPP_4 (-1) (-1) P h0 h1 h2 u2 u3 X
theorem n_PFaTMM_PFf (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFaTMM.kd.zOf P u2 u3 X 4‖ = P 0 ^ (63 : ℤ) * P 1 ^ (39 : ℤ) * P 2 ^ (72 : ℤ) * ‖rPFf.kd.zOf P u2 u3 X 4‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  exact GBC146C1.NPAKC0F.tie_PFf_PFaTMM_4 (-1) (-1) P h0 h1 h2 u2 u3 X
theorem n_PFdP_PFf (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFdP.kd.zOf P u2 u3 X 4‖ = P 0 ^ (48 : ℤ) * P 1 ^ (24 : ℤ) * P 2 ^ (48 : ℤ) * ‖rPFf.kd.zOf P u2 u3 X 4‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  have h := NPAL1.FNR.norm_inv3 (P 0) (P 1) (P 2) h0 h1 h2 (-48) (-24) (-48) (GBC146C1.NPAKC0F.tie_PFdP_PFf_4 (-1) (-1) P h0 h1 h2 u2 u3 X)
  simp only [neg_neg, neg_zero] at h
  exact h
theorem n_PFdM_PFf (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFdM.kd.zOf P u2 u3 X 4‖ = P 0 ^ (48 : ℤ) * P 1 ^ (24 : ℤ) * P 2 ^ (48 : ℤ) * ‖rPFf.kd.zOf P u2 u3 X 4‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  have h := NPAL1.FNR.norm_inv3 (P 0) (P 1) (P 2) h0 h1 h2 (-48) (-24) (-48) (GBC146C1.NPAKC0F.tie_PFdM_PFf_4 (-1) (-1) P h0 h1 h2 u2 u3 X)
  simp only [neg_neg, neg_zero] at h
  exact h
theorem n_PFbPP_PFf (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFbPP.kd.zOf P u2 u3 X 4‖ = P 0 ^ (57 : ℤ) * P 1 ^ (33 : ℤ) * P 2 ^ (57 : ℤ) * ‖rPFf.kd.zOf P u2 u3 X 4‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  exact GBC146C1.NPAKC0F.tie_PFf_PFbPP_4 (-1) (-1) P h0 h1 h2 u2 u3 X
theorem n_PFbTMM_PFf (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFbTMM.kd.zOf P u2 u3 X 4‖ = P 0 ^ (57 : ℤ) * P 1 ^ (33 : ℤ) * P 2 ^ (66 : ℤ) * ‖rPFf.kd.zOf P u2 u3 X 4‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  exact GBC146C1.NPAKC0F.tie_PFf_PFbTMM_4 (-1) (-1) P h0 h1 h2 u2 u3 X
theorem n_PFe_PFf (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFe3.kd.zOf P u2 u3 X 4‖ = P 0 ^ (42 : ℤ) * P 1 ^ (18 : ℤ) * P 2 ^ (42 : ℤ) * ‖rPFf.kd.zOf P u2 u3 X 4‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  have h := NPAL1.FNR.norm_inv3 (P 0) (P 1) (P 2) h0 h1 h2 (-42) (-18) (-42) (GBC146C1.NPAKC0F.tie_PFe_PFf_4 (-1) (-1) P h0 h1 h2 u2 u3 X)
  simp only [neg_neg, neg_zero] at h
  exact h
theorem n_PFaTMM_PFaPP (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFaTMM.kd.zOf P u2 u3 X 4‖ = P 0 ^ (0 : ℤ) * P 1 ^ (0 : ℤ) * P 2 ^ (9 : ℤ) * ‖rPFaPP.kd.zOf P u2 u3 X 4‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  exact GBC146C1.NPAKC0F.tie_PFaPP_PFaTMM_4 (-1) (-1) P h0 h1 h2 u2 u3 X
theorem n_PFaPP_PFdP (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFaPP.kd.zOf P u2 u3 X 4‖ = P 0 ^ (15 : ℤ) * P 1 ^ (15 : ℤ) * P 2 ^ (15 : ℤ) * ‖rPFdP.kd.zOf P u2 u3 X 4‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  exact GBC146C1.NPAKC0F.tie_PFdP_PFaPP_4 (-1) (-1) P h0 h1 h2 u2 u3 X
theorem n_PFaPP_PFdM (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFaPP.kd.zOf P u2 u3 X 4‖ = P 0 ^ (15 : ℤ) * P 1 ^ (15 : ℤ) * P 2 ^ (15 : ℤ) * ‖rPFdM.kd.zOf P u2 u3 X 4‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  exact GBC146C1.NPAKC0F.tie_PFdM_PFaPP_4 (-1) (-1) P h0 h1 h2 u2 u3 X
theorem n_PFbPP_PFaPP (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFbPP.kd.zOf P u2 u3 X 5‖ = P 0 ^ (14 : ℤ) * P 1 ^ (6 : ℤ) * P 2 ^ (14 : ℤ) * ‖rPFaPP.kd.zOf P u2 u3 X 5‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  exact GBC146C1.NPAKC0F.tie_PFaPP_PFbPP_5 (-1) (-1) P h0 h1 h2 u2 u3 X
theorem n_PFbTMM_PFaPP (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFbTMM.kd.zOf P u2 u3 X 5‖ = P 0 ^ (14 : ℤ) * P 1 ^ (6 : ℤ) * P 2 ^ (23 : ℤ) * ‖rPFaPP.kd.zOf P u2 u3 X 5‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  exact GBC146C1.NPAKC0F.tie_PFaPP_PFbTMM_5 (-1) (-1) P h0 h1 h2 u2 u3 X
theorem n_PFaPP_PFe (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFaPP.kd.zOf P u2 u3 X 4‖ = P 0 ^ (21 : ℤ) * P 1 ^ (21 : ℤ) * P 2 ^ (21 : ℤ) * ‖rPFe3.kd.zOf P u2 u3 X 4‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  exact GBC146C1.NPAKC0F.tie_PFe_PFaPP_4 (-1) (-1) P h0 h1 h2 u2 u3 X
theorem n_PFaTMM_PFdP (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFaTMM.kd.zOf P u2 u3 X 4‖ = P 0 ^ (15 : ℤ) * P 1 ^ (15 : ℤ) * P 2 ^ (24 : ℤ) * ‖rPFdP.kd.zOf P u2 u3 X 4‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  exact GBC146C1.NPAKC0F.tie_PFdP_PFaTMM_4 (-1) (-1) P h0 h1 h2 u2 u3 X
theorem n_PFaTMM_PFdM (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFaTMM.kd.zOf P u2 u3 X 4‖ = P 0 ^ (15 : ℤ) * P 1 ^ (15 : ℤ) * P 2 ^ (24 : ℤ) * ‖rPFdM.kd.zOf P u2 u3 X 4‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  exact GBC146C1.NPAKC0F.tie_PFdM_PFaTMM_4 (-1) (-1) P h0 h1 h2 u2 u3 X
theorem n_PFbPP_PFaTMM (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFbPP.kd.zOf P u2 u3 X 5‖ = P 0 ^ (14 : ℤ) * P 1 ^ (6 : ℤ) * P 2 ^ (5 : ℤ) * ‖rPFaTMM.kd.zOf P u2 u3 X 5‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  have h := NPAL1.FNR.norm_inv3 (P 0) (P 1) (P 2) h0 h1 h2 (-14) (-6) (-5) (GBC146C1.NPAKC0F.tie_PFbPP_PFaTMM_5 (-1) (-1) P h0 h1 h2 u2 u3 X)
  simp only [neg_neg, neg_zero] at h
  exact h
theorem n_PFbTMM_PFaTMM (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFbTMM.kd.zOf P u2 u3 X 5‖ = P 0 ^ (14 : ℤ) * P 1 ^ (6 : ℤ) * P 2 ^ (14 : ℤ) * ‖rPFaTMM.kd.zOf P u2 u3 X 5‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  exact GBC146C1.NPAKC0F.tie_PFaTMM_PFbTMM_5 (-1) (-1) P h0 h1 h2 u2 u3 X
theorem n_PFaTMM_PFe (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFaTMM.kd.zOf P u2 u3 X 4‖ = P 0 ^ (21 : ℤ) * P 1 ^ (21 : ℤ) * P 2 ^ (30 : ℤ) * ‖rPFe3.kd.zOf P u2 u3 X 4‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  exact GBC146C1.NPAKC0F.tie_PFe_PFaTMM_4 (-1) (-1) P h0 h1 h2 u2 u3 X
theorem n_PFbPP_PFdP (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFbPP.kd.zOf P u2 u3 X 4‖ = P 0 ^ (9 : ℤ) * P 1 ^ (9 : ℤ) * P 2 ^ (9 : ℤ) * ‖rPFdP.kd.zOf P u2 u3 X 4‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  exact GBC146C1.NPAKC0F.tie_PFdP_PFbPP_4 (-1) (-1) P h0 h1 h2 u2 u3 X
theorem n_PFbTMM_PFdP (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFbTMM.kd.zOf P u2 u3 X 4‖ = P 0 ^ (9 : ℤ) * P 1 ^ (9 : ℤ) * P 2 ^ (18 : ℤ) * ‖rPFdP.kd.zOf P u2 u3 X 4‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  exact GBC146C1.NPAKC0F.tie_PFdP_PFbTMM_4 (-1) (-1) P h0 h1 h2 u2 u3 X
theorem n_PFdP_PFe (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFdP.kd.zOf P u2 u3 X 5‖ = P 0 ^ (26 : ℤ) * P 1 ^ (18 : ℤ) * P 2 ^ (26 : ℤ) * ‖rPFe3.kd.zOf P u2 u3 X 5‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  have h := NPAL1.FNR.norm_inv3 (P 0) (P 1) (P 2) h0 h1 h2 (-26) (-18) (-26) (GBC146C1.NPAKC0F.tie_PFdP_PFe_5 (-1) (-1) P h0 h1 h2 u2 u3 X)
  simp only [neg_neg, neg_zero] at h
  exact h
theorem n_PFbPP_PFdM (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFbPP.kd.zOf P u2 u3 X 4‖ = P 0 ^ (9 : ℤ) * P 1 ^ (9 : ℤ) * P 2 ^ (9 : ℤ) * ‖rPFdM.kd.zOf P u2 u3 X 4‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  exact GBC146C1.NPAKC0F.tie_PFdM_PFbPP_4 (-1) (-1) P h0 h1 h2 u2 u3 X
theorem n_PFbTMM_PFdM (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFbTMM.kd.zOf P u2 u3 X 4‖ = P 0 ^ (9 : ℤ) * P 1 ^ (9 : ℤ) * P 2 ^ (18 : ℤ) * ‖rPFdM.kd.zOf P u2 u3 X 4‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  exact GBC146C1.NPAKC0F.tie_PFdM_PFbTMM_4 (-1) (-1) P h0 h1 h2 u2 u3 X
theorem n_PFdM_PFe (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFdM.kd.zOf P u2 u3 X 5‖ = P 0 ^ (26 : ℤ) * P 1 ^ (18 : ℤ) * P 2 ^ (26 : ℤ) * ‖rPFe3.kd.zOf P u2 u3 X 5‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  have h := NPAL1.FNR.norm_inv3 (P 0) (P 1) (P 2) h0 h1 h2 (-26) (-18) (-26) (GBC146C1.NPAKC0F.tie_PFdM_PFe_5 (-1) (-1) P h0 h1 h2 u2 u3 X)
  simp only [neg_neg, neg_zero] at h
  exact h
theorem n_PFbTMM_PFbPP (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFbTMM.kd.zOf P u2 u3 X 4‖ = P 0 ^ (0 : ℤ) * P 1 ^ (0 : ℤ) * P 2 ^ (9 : ℤ) * ‖rPFbPP.kd.zOf P u2 u3 X 4‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  exact GBC146C1.NPAKC0F.tie_PFbPP_PFbTMM_4 (-1) (-1) P h0 h1 h2 u2 u3 X
theorem n_PFbPP_PFe (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFbPP.kd.zOf P u2 u3 X 5‖ = P 0 ^ (35 : ℤ) * P 1 ^ (27 : ℤ) * P 2 ^ (35 : ℤ) * ‖rPFe3.kd.zOf P u2 u3 X 5‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  exact GBC146C1.NPAKC0F.tie_PFe_PFbPP_5 (-1) (-1) P h0 h1 h2 u2 u3 X
theorem n_PFbTMM_PFe (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ‖rPFbTMM.kd.zOf P u2 u3 X 5‖ = P 0 ^ (35 : ℤ) * P 1 ^ (27 : ℤ) * P 2 ^ (44 : ℤ) * ‖rPFe3.kd.zOf P u2 u3 X 5‖ := by
  obtain ⟨h0, h1, h2, _⟩ := hb
  exact GBC146C1.NPAKC0F.tie_PFe_PFbTMM_5 (-1) (-1) P h0 h1 h2 u2 u3 X

def tieMM (LN LD : Nat → Int) : Fin 10 → Fin 10 → Option TieD := fun a b =>
  match a.val, b.val with
  | 0, 2 => some ⟨4, 4, LN 18, LD 18, true⟩
  | 2, 0 => some ⟨4, 4, LN 18, LD 18, false⟩
  | 3, 0 => some ⟨4, 4, LN 1, LD 1, true⟩
  | 0, 3 => some ⟨4, 4, LN 1, LD 1, false⟩
  | 4, 0 => some ⟨4, 4, LN 2, LD 2, true⟩
  | 0, 4 => some ⟨4, 4, LN 2, LD 2, false⟩
  | 5, 0 => some ⟨5, 5, LN 5, LD 5, true⟩
  | 0, 5 => some ⟨5, 5, LN 5, LD 5, false⟩
  | 6, 0 => some ⟨5, 5, LN 5, LD 5, true⟩
  | 0, 6 => some ⟨5, 5, LN 5, LD 5, false⟩
  | 7, 0 => some ⟨5, 5, LN 11, LD 11, true⟩
  | 0, 7 => some ⟨5, 5, LN 11, LD 11, false⟩
  | 8, 0 => some ⟨5, 5, LN 12, LD 12, true⟩
  | 0, 8 => some ⟨5, 5, LN 12, LD 12, false⟩
  | 0, 9 => some ⟨4, 4, LN 3, LD 3, true⟩
  | 9, 0 => some ⟨4, 4, LN 3, LD 3, false⟩
  | 1, 2 => some ⟨4, 4, LN 18, LD 18, true⟩
  | 2, 1 => some ⟨4, 4, LN 18, LD 18, false⟩
  | 3, 1 => some ⟨4, 4, LN 1, LD 1, true⟩
  | 1, 3 => some ⟨4, 4, LN 1, LD 1, false⟩
  | 4, 1 => some ⟨4, 4, LN 2, LD 2, true⟩
  | 1, 4 => some ⟨4, 4, LN 2, LD 2, false⟩
  | 5, 1 => some ⟨5, 5, LN 5, LD 5, true⟩
  | 1, 5 => some ⟨5, 5, LN 5, LD 5, false⟩
  | 6, 1 => some ⟨5, 5, LN 5, LD 5, true⟩
  | 1, 6 => some ⟨5, 5, LN 5, LD 5, false⟩
  | 7, 1 => some ⟨5, 5, LN 11, LD 11, true⟩
  | 1, 7 => some ⟨5, 5, LN 11, LD 11, false⟩
  | 8, 1 => some ⟨5, 5, LN 12, LD 12, true⟩
  | 1, 8 => some ⟨5, 5, LN 12, LD 12, false⟩
  | 1, 9 => some ⟨4, 4, LN 3, LD 3, true⟩
  | 9, 1 => some ⟨4, 4, LN 3, LD 3, false⟩
  | 3, 2 => some ⟨4, 4, LN 21, LD 21, true⟩
  | 2, 3 => some ⟨4, 4, LN 21, LD 21, false⟩
  | 4, 2 => some ⟨4, 4, LN 22, LD 22, true⟩
  | 2, 4 => some ⟨4, 4, LN 22, LD 22, false⟩
  | 5, 2 => some ⟨4, 4, LN 17, LD 17, true⟩
  | 2, 5 => some ⟨4, 4, LN 17, LD 17, false⟩
  | 6, 2 => some ⟨4, 4, LN 17, LD 17, true⟩
  | 2, 6 => some ⟨4, 4, LN 17, LD 17, false⟩
  | 7, 2 => some ⟨4, 4, LN 19, LD 19, true⟩
  | 2, 7 => some ⟨4, 4, LN 19, LD 19, false⟩
  | 8, 2 => some ⟨4, 4, LN 20, LD 20, true⟩
  | 2, 8 => some ⟨4, 4, LN 20, LD 20, false⟩
  | 9, 2 => some ⟨4, 4, LN 16, LD 16, true⟩
  | 2, 9 => some ⟨4, 4, LN 16, LD 16, false⟩
  | 4, 3 => some ⟨4, 4, LN 0, LD 0, true⟩
  | 3, 4 => some ⟨4, 4, LN 0, LD 0, false⟩
  | 3, 5 => some ⟨4, 4, LN 7, LD 7, true⟩
  | 5, 3 => some ⟨4, 4, LN 7, LD 7, false⟩
  | 3, 6 => some ⟨4, 4, LN 7, LD 7, true⟩
  | 6, 3 => some ⟨4, 4, LN 7, LD 7, false⟩
  | 7, 3 => some ⟨5, 5, LN 5, LD 5, true⟩
  | 3, 7 => some ⟨5, 5, LN 5, LD 5, false⟩
  | 8, 3 => some ⟨5, 5, LN 6, LD 6, true⟩
  | 3, 8 => some ⟨5, 5, LN 6, LD 6, false⟩
  | 3, 9 => some ⟨4, 4, LN 9, LD 9, true⟩
  | 9, 3 => some ⟨4, 4, LN 9, LD 9, false⟩
  | 4, 5 => some ⟨4, 4, LN 8, LD 8, true⟩
  | 5, 4 => some ⟨4, 4, LN 8, LD 8, false⟩
  | 4, 6 => some ⟨4, 4, LN 8, LD 8, true⟩
  | 6, 4 => some ⟨4, 4, LN 8, LD 8, false⟩
  | 7, 4 => some ⟨5, 5, LN 4, LD 4, true⟩
  | 4, 7 => some ⟨5, 5, LN 4, LD 4, false⟩
  | 8, 4 => some ⟨5, 5, LN 5, LD 5, true⟩
  | 4, 8 => some ⟨5, 5, LN 5, LD 5, false⟩
  | 4, 9 => some ⟨4, 4, LN 10, LD 10, true⟩
  | 9, 4 => some ⟨4, 4, LN 10, LD 10, false⟩
  | 7, 5 => some ⟨4, 4, LN 1, LD 1, true⟩
  | 5, 7 => some ⟨4, 4, LN 1, LD 1, false⟩
  | 8, 5 => some ⟨4, 4, LN 2, LD 2, true⟩
  | 5, 8 => some ⟨4, 4, LN 2, LD 2, false⟩
  | 5, 9 => some ⟨5, 5, LN 13, LD 13, true⟩
  | 9, 5 => some ⟨5, 5, LN 13, LD 13, false⟩
  | 7, 6 => some ⟨4, 4, LN 1, LD 1, true⟩
  | 6, 7 => some ⟨4, 4, LN 1, LD 1, false⟩
  | 8, 6 => some ⟨4, 4, LN 2, LD 2, true⟩
  | 6, 8 => some ⟨4, 4, LN 2, LD 2, false⟩
  | 6, 9 => some ⟨5, 5, LN 13, LD 13, true⟩
  | 9, 6 => some ⟨5, 5, LN 13, LD 13, false⟩
  | 8, 7 => some ⟨4, 4, LN 0, LD 0, true⟩
  | 7, 8 => some ⟨4, 4, LN 0, LD 0, false⟩
  | 7, 9 => some ⟨5, 5, LN 14, LD 14, true⟩
  | 9, 7 => some ⟨5, 5, LN 14, LD 14, false⟩
  | 8, 9 => some ⟨5, 5, LN 15, LD 15, true⟩
  | 9, 8 => some ⟨5, 5, LN 15, LD 15, false⟩
  | _, _ => none

theorem htieMM {inBase : (Nat → ℝ) → Prop} (hb : ∀ P, inBase P → baseC0 P)
    (lo hi : Nat → ℚ) (hbox : ∀ P, inBase P → ∀ i < 3, 0 < P i ∧ (lo i : ℝ) ≤ P i ∧ P i ≤ (hi i : ℝ))
    (LN LD : Nat → Int) (hld : ∀ g < 23, 0 ≤ LD g)
    (hBt : ∀ g < 23, zbound (lo 0) (hi 0) (exMM g).1 * zbound (lo 1) (hi 1) (exMM g).2.1 *
      zbound (lo 2) (hi 2) (exMM g).2.2 * (LD g : ℚ) ≤ (LN g : ℚ)) :
    ∀ (a b : Fin 10) (t : TieD), tieMM LN LD a b = some t → t.c < (kfMM a).kd.n ∧ t.c' < (kfMM b).kd.n ∧
      ∀ P, inBase P → TieHolds t (kfMM a).kd (kfMM b).kd P := by
  have T0 := tieSZ0 hb rPFcP.kd rPFf.kd 4 (54) (30) (54) (by omega) (by omega) (by omega) n_PFcP_PFf lo hi hbox (LN 18) (LD 18) (hld 18 (by norm_num)) (hBt 18 (by norm_num))
  have T1 := tieSZ0 hb rPFaPP.kd rPFcP.kd 4 (9) (9) (9) (by omega) (by omega) (by omega) n_PFaPP_PFcP lo hi hbox (LN 1) (LD 1) (hld 1 (by norm_num)) (hBt 1 (by norm_num))
  have T2 := tieSZ0 hb rPFaTMM.kd rPFcP.kd 4 (9) (9) (18) (by omega) (by omega) (by omega) n_PFaTMM_PFcP lo hi hbox (LN 2) (LD 2) (hld 2 (by norm_num)) (hBt 2 (by norm_num))
  have T3 := tieSZ0 hb rPFdP.kd rPFcP.kd 5 (14) (6) (14) (by omega) (by omega) (by omega) n_PFdP_PFcP lo hi hbox (LN 5) (LD 5) (hld 5 (by norm_num)) (hBt 5 (by norm_num))
  have T4 := tieSZ0 hb rPFdM.kd rPFcP.kd 5 (14) (6) (14) (by omega) (by omega) (by omega) n_PFdM_PFcP lo hi hbox (LN 5) (LD 5) (hld 5 (by norm_num)) (hBt 5 (by norm_num))
  have T5 := tieSZ0 hb rPFbPP.kd rPFcP.kd 5 (23) (15) (23) (by omega) (by omega) (by omega) n_PFbPP_PFcP lo hi hbox (LN 11) (LD 11) (hld 11 (by norm_num)) (hBt 11 (by norm_num))
  have T6 := tieSZ0 hb rPFbTMM.kd rPFcP.kd 5 (23) (15) (32) (by omega) (by omega) (by omega) n_PFbTMM_PFcP lo hi hbox (LN 12) (LD 12) (hld 12 (by norm_num)) (hBt 12 (by norm_num))
  have T7 := tieSZ0 hb rPFcP.kd rPFe3.kd 4 (12) (12) (12) (by omega) (by omega) (by omega) n_PFcP_PFe lo hi hbox (LN 3) (LD 3) (hld 3 (by norm_num)) (hBt 3 (by norm_num))
  have T8 := tieSZ0 hb rPFcM.kd rPFf.kd 4 (54) (30) (54) (by omega) (by omega) (by omega) n_PFcM_PFf lo hi hbox (LN 18) (LD 18) (hld 18 (by norm_num)) (hBt 18 (by norm_num))
  have T9 := tieSZ0 hb rPFaPP.kd rPFcM.kd 4 (9) (9) (9) (by omega) (by omega) (by omega) n_PFaPP_PFcM lo hi hbox (LN 1) (LD 1) (hld 1 (by norm_num)) (hBt 1 (by norm_num))
  have T10 := tieSZ0 hb rPFaTMM.kd rPFcM.kd 4 (9) (9) (18) (by omega) (by omega) (by omega) n_PFaTMM_PFcM lo hi hbox (LN 2) (LD 2) (hld 2 (by norm_num)) (hBt 2 (by norm_num))
  have T11 := tieSZ0 hb rPFdP.kd rPFcM.kd 5 (14) (6) (14) (by omega) (by omega) (by omega) n_PFdP_PFcM lo hi hbox (LN 5) (LD 5) (hld 5 (by norm_num)) (hBt 5 (by norm_num))
  have T12 := tieSZ0 hb rPFdM.kd rPFcM.kd 5 (14) (6) (14) (by omega) (by omega) (by omega) n_PFdM_PFcM lo hi hbox (LN 5) (LD 5) (hld 5 (by norm_num)) (hBt 5 (by norm_num))
  have T13 := tieSZ0 hb rPFbPP.kd rPFcM.kd 5 (23) (15) (23) (by omega) (by omega) (by omega) n_PFbPP_PFcM lo hi hbox (LN 11) (LD 11) (hld 11 (by norm_num)) (hBt 11 (by norm_num))
  have T14 := tieSZ0 hb rPFbTMM.kd rPFcM.kd 5 (23) (15) (32) (by omega) (by omega) (by omega) n_PFbTMM_PFcM lo hi hbox (LN 12) (LD 12) (hld 12 (by norm_num)) (hBt 12 (by norm_num))
  have T15 := tieSZ0 hb rPFcM.kd rPFe3.kd 4 (12) (12) (12) (by omega) (by omega) (by omega) n_PFcM_PFe lo hi hbox (LN 3) (LD 3) (hld 3 (by norm_num)) (hBt 3 (by norm_num))
  have T16 := tieSZ0 hb rPFaPP.kd rPFf.kd 4 (63) (39) (63) (by omega) (by omega) (by omega) n_PFaPP_PFf lo hi hbox (LN 21) (LD 21) (hld 21 (by norm_num)) (hBt 21 (by norm_num))
  have T17 := tieSZ0 hb rPFaTMM.kd rPFf.kd 4 (63) (39) (72) (by omega) (by omega) (by omega) n_PFaTMM_PFf lo hi hbox (LN 22) (LD 22) (hld 22 (by norm_num)) (hBt 22 (by norm_num))
  have T18 := tieSZ0 hb rPFdP.kd rPFf.kd 4 (48) (24) (48) (by omega) (by omega) (by omega) n_PFdP_PFf lo hi hbox (LN 17) (LD 17) (hld 17 (by norm_num)) (hBt 17 (by norm_num))
  have T19 := tieSZ0 hb rPFdM.kd rPFf.kd 4 (48) (24) (48) (by omega) (by omega) (by omega) n_PFdM_PFf lo hi hbox (LN 17) (LD 17) (hld 17 (by norm_num)) (hBt 17 (by norm_num))
  have T20 := tieSZ0 hb rPFbPP.kd rPFf.kd 4 (57) (33) (57) (by omega) (by omega) (by omega) n_PFbPP_PFf lo hi hbox (LN 19) (LD 19) (hld 19 (by norm_num)) (hBt 19 (by norm_num))
  have T21 := tieSZ0 hb rPFbTMM.kd rPFf.kd 4 (57) (33) (66) (by omega) (by omega) (by omega) n_PFbTMM_PFf lo hi hbox (LN 20) (LD 20) (hld 20 (by norm_num)) (hBt 20 (by norm_num))
  have T22 := tieSZ0 hb rPFe3.kd rPFf.kd 4 (42) (18) (42) (by omega) (by omega) (by omega) n_PFe_PFf lo hi hbox (LN 16) (LD 16) (hld 16 (by norm_num)) (hBt 16 (by norm_num))
  have T23 := tieSZ0 hb rPFaTMM.kd rPFaPP.kd 4 (0) (0) (9) (by omega) (by omega) (by omega) n_PFaTMM_PFaPP lo hi hbox (LN 0) (LD 0) (hld 0 (by norm_num)) (hBt 0 (by norm_num))
  have T24 := tieSZ0 hb rPFaPP.kd rPFdP.kd 4 (15) (15) (15) (by omega) (by omega) (by omega) n_PFaPP_PFdP lo hi hbox (LN 7) (LD 7) (hld 7 (by norm_num)) (hBt 7 (by norm_num))
  have T25 := tieSZ0 hb rPFaPP.kd rPFdM.kd 4 (15) (15) (15) (by omega) (by omega) (by omega) n_PFaPP_PFdM lo hi hbox (LN 7) (LD 7) (hld 7 (by norm_num)) (hBt 7 (by norm_num))
  have T26 := tieSZ0 hb rPFbPP.kd rPFaPP.kd 5 (14) (6) (14) (by omega) (by omega) (by omega) n_PFbPP_PFaPP lo hi hbox (LN 5) (LD 5) (hld 5 (by norm_num)) (hBt 5 (by norm_num))
  have T27 := tieSZ0 hb rPFbTMM.kd rPFaPP.kd 5 (14) (6) (23) (by omega) (by omega) (by omega) n_PFbTMM_PFaPP lo hi hbox (LN 6) (LD 6) (hld 6 (by norm_num)) (hBt 6 (by norm_num))
  have T28 := tieSZ0 hb rPFaPP.kd rPFe3.kd 4 (21) (21) (21) (by omega) (by omega) (by omega) n_PFaPP_PFe lo hi hbox (LN 9) (LD 9) (hld 9 (by norm_num)) (hBt 9 (by norm_num))
  have T29 := tieSZ0 hb rPFaTMM.kd rPFdP.kd 4 (15) (15) (24) (by omega) (by omega) (by omega) n_PFaTMM_PFdP lo hi hbox (LN 8) (LD 8) (hld 8 (by norm_num)) (hBt 8 (by norm_num))
  have T30 := tieSZ0 hb rPFaTMM.kd rPFdM.kd 4 (15) (15) (24) (by omega) (by omega) (by omega) n_PFaTMM_PFdM lo hi hbox (LN 8) (LD 8) (hld 8 (by norm_num)) (hBt 8 (by norm_num))
  have T31 := tieSZ0 hb rPFbPP.kd rPFaTMM.kd 5 (14) (6) (5) (by omega) (by omega) (by omega) n_PFbPP_PFaTMM lo hi hbox (LN 4) (LD 4) (hld 4 (by norm_num)) (hBt 4 (by norm_num))
  have T32 := tieSZ0 hb rPFbTMM.kd rPFaTMM.kd 5 (14) (6) (14) (by omega) (by omega) (by omega) n_PFbTMM_PFaTMM lo hi hbox (LN 5) (LD 5) (hld 5 (by norm_num)) (hBt 5 (by norm_num))
  have T33 := tieSZ0 hb rPFaTMM.kd rPFe3.kd 4 (21) (21) (30) (by omega) (by omega) (by omega) n_PFaTMM_PFe lo hi hbox (LN 10) (LD 10) (hld 10 (by norm_num)) (hBt 10 (by norm_num))
  have T34 := tieSZ0 hb rPFbPP.kd rPFdP.kd 4 (9) (9) (9) (by omega) (by omega) (by omega) n_PFbPP_PFdP lo hi hbox (LN 1) (LD 1) (hld 1 (by norm_num)) (hBt 1 (by norm_num))
  have T35 := tieSZ0 hb rPFbTMM.kd rPFdP.kd 4 (9) (9) (18) (by omega) (by omega) (by omega) n_PFbTMM_PFdP lo hi hbox (LN 2) (LD 2) (hld 2 (by norm_num)) (hBt 2 (by norm_num))
  have T36 := tieSZ0 hb rPFdP.kd rPFe3.kd 5 (26) (18) (26) (by omega) (by omega) (by omega) n_PFdP_PFe lo hi hbox (LN 13) (LD 13) (hld 13 (by norm_num)) (hBt 13 (by norm_num))
  have T37 := tieSZ0 hb rPFbPP.kd rPFdM.kd 4 (9) (9) (9) (by omega) (by omega) (by omega) n_PFbPP_PFdM lo hi hbox (LN 1) (LD 1) (hld 1 (by norm_num)) (hBt 1 (by norm_num))
  have T38 := tieSZ0 hb rPFbTMM.kd rPFdM.kd 4 (9) (9) (18) (by omega) (by omega) (by omega) n_PFbTMM_PFdM lo hi hbox (LN 2) (LD 2) (hld 2 (by norm_num)) (hBt 2 (by norm_num))
  have T39 := tieSZ0 hb rPFdM.kd rPFe3.kd 5 (26) (18) (26) (by omega) (by omega) (by omega) n_PFdM_PFe lo hi hbox (LN 13) (LD 13) (hld 13 (by norm_num)) (hBt 13 (by norm_num))
  have T40 := tieSZ0 hb rPFbTMM.kd rPFbPP.kd 4 (0) (0) (9) (by omega) (by omega) (by omega) n_PFbTMM_PFbPP lo hi hbox (LN 0) (LD 0) (hld 0 (by norm_num)) (hBt 0 (by norm_num))
  have T41 := tieSZ0 hb rPFbPP.kd rPFe3.kd 5 (35) (27) (35) (by omega) (by omega) (by omega) n_PFbPP_PFe lo hi hbox (LN 14) (LD 14) (hld 14 (by norm_num)) (hBt 14 (by norm_num))
  have T42 := tieSZ0 hb rPFbTMM.kd rPFe3.kd 5 (35) (27) (44) (by omega) (by omega) (by omega) n_PFbTMM_PFe lo hi hbox (LN 15) (LD 15) (hld 15 (by norm_num)) (hBt 15 (by norm_num))
  intro a b t ht
  rw [hn_MM a, hn_MM b]
  fin_cases a <;> fin_cases b <;> simp [tieMM] at ht <;> subst ht
  · exact ⟨by norm_num, by norm_num, T0.1⟩
  · exact ⟨by norm_num, by norm_num, T1.2⟩
  · exact ⟨by norm_num, by norm_num, T2.2⟩
  · exact ⟨by norm_num, by norm_num, T3.2⟩
  · exact ⟨by norm_num, by norm_num, T4.2⟩
  · exact ⟨by norm_num, by norm_num, T5.2⟩
  · exact ⟨by norm_num, by norm_num, T6.2⟩
  · exact ⟨by norm_num, by norm_num, T7.1⟩
  · exact ⟨by norm_num, by norm_num, T8.1⟩
  · exact ⟨by norm_num, by norm_num, T9.2⟩
  · exact ⟨by norm_num, by norm_num, T10.2⟩
  · exact ⟨by norm_num, by norm_num, T11.2⟩
  · exact ⟨by norm_num, by norm_num, T12.2⟩
  · exact ⟨by norm_num, by norm_num, T13.2⟩
  · exact ⟨by norm_num, by norm_num, T14.2⟩
  · exact ⟨by norm_num, by norm_num, T15.1⟩
  · exact ⟨by norm_num, by norm_num, T0.2⟩
  · exact ⟨by norm_num, by norm_num, T8.2⟩
  · exact ⟨by norm_num, by norm_num, T16.2⟩
  · exact ⟨by norm_num, by norm_num, T17.2⟩
  · exact ⟨by norm_num, by norm_num, T18.2⟩
  · exact ⟨by norm_num, by norm_num, T19.2⟩
  · exact ⟨by norm_num, by norm_num, T20.2⟩
  · exact ⟨by norm_num, by norm_num, T21.2⟩
  · exact ⟨by norm_num, by norm_num, T22.2⟩
  · exact ⟨by norm_num, by norm_num, T1.1⟩
  · exact ⟨by norm_num, by norm_num, T9.1⟩
  · exact ⟨by norm_num, by norm_num, T16.1⟩
  · exact ⟨by norm_num, by norm_num, T23.2⟩
  · exact ⟨by norm_num, by norm_num, T24.1⟩
  · exact ⟨by norm_num, by norm_num, T25.1⟩
  · exact ⟨by norm_num, by norm_num, T26.2⟩
  · exact ⟨by norm_num, by norm_num, T27.2⟩
  · exact ⟨by norm_num, by norm_num, T28.1⟩
  · exact ⟨by norm_num, by norm_num, T2.1⟩
  · exact ⟨by norm_num, by norm_num, T10.1⟩
  · exact ⟨by norm_num, by norm_num, T17.1⟩
  · exact ⟨by norm_num, by norm_num, T23.1⟩
  · exact ⟨by norm_num, by norm_num, T29.1⟩
  · exact ⟨by norm_num, by norm_num, T30.1⟩
  · exact ⟨by norm_num, by norm_num, T31.2⟩
  · exact ⟨by norm_num, by norm_num, T32.2⟩
  · exact ⟨by norm_num, by norm_num, T33.1⟩
  · exact ⟨by norm_num, by norm_num, T3.1⟩
  · exact ⟨by norm_num, by norm_num, T11.1⟩
  · exact ⟨by norm_num, by norm_num, T18.1⟩
  · exact ⟨by norm_num, by norm_num, T24.2⟩
  · exact ⟨by norm_num, by norm_num, T29.2⟩
  · exact ⟨by norm_num, by norm_num, T34.2⟩
  · exact ⟨by norm_num, by norm_num, T35.2⟩
  · exact ⟨by norm_num, by norm_num, T36.1⟩
  · exact ⟨by norm_num, by norm_num, T4.1⟩
  · exact ⟨by norm_num, by norm_num, T12.1⟩
  · exact ⟨by norm_num, by norm_num, T19.1⟩
  · exact ⟨by norm_num, by norm_num, T25.2⟩
  · exact ⟨by norm_num, by norm_num, T30.2⟩
  · exact ⟨by norm_num, by norm_num, T37.2⟩
  · exact ⟨by norm_num, by norm_num, T38.2⟩
  · exact ⟨by norm_num, by norm_num, T39.1⟩
  · exact ⟨by norm_num, by norm_num, T5.1⟩
  · exact ⟨by norm_num, by norm_num, T13.1⟩
  · exact ⟨by norm_num, by norm_num, T20.1⟩
  · exact ⟨by norm_num, by norm_num, T26.1⟩
  · exact ⟨by norm_num, by norm_num, T31.1⟩
  · exact ⟨by norm_num, by norm_num, T34.1⟩
  · exact ⟨by norm_num, by norm_num, T37.1⟩
  · exact ⟨by norm_num, by norm_num, T40.2⟩
  · exact ⟨by norm_num, by norm_num, T41.1⟩
  · exact ⟨by norm_num, by norm_num, T6.1⟩
  · exact ⟨by norm_num, by norm_num, T14.1⟩
  · exact ⟨by norm_num, by norm_num, T21.1⟩
  · exact ⟨by norm_num, by norm_num, T27.1⟩
  · exact ⟨by norm_num, by norm_num, T32.1⟩
  · exact ⟨by norm_num, by norm_num, T35.1⟩
  · exact ⟨by norm_num, by norm_num, T38.1⟩
  · exact ⟨by norm_num, by norm_num, T40.1⟩
  · exact ⟨by norm_num, by norm_num, T42.1⟩
  · exact ⟨by norm_num, by norm_num, T7.2⟩
  · exact ⟨by norm_num, by norm_num, T15.2⟩
  · exact ⟨by norm_num, by norm_num, T22.1⟩
  · exact ⟨by norm_num, by norm_num, T28.2⟩
  · exact ⟨by norm_num, by norm_num, T33.2⟩
  · exact ⟨by norm_num, by norm_num, T36.2⟩
  · exact ⟨by norm_num, by norm_num, T39.2⟩
  · exact ⟨by norm_num, by norm_num, T41.2⟩
  · exact ⟨by norm_num, by norm_num, T42.2⟩


def commMM : Fin 10 → Fin 10 → Nat → Bool := fun a b c =>
  match a.val, b.val with
  | 0, 1 | 1, 0 => decide (c < 7 ∧ c ≠ 2)
  | 5, 6 | 6, 5 => decide (c < 7 ∧ c ≠ 3)
  | _, _ => false

theorem hcommMM : ∀ (a b : Fin 10) (c : Nat), commMM a b c = true → c < (kfMM a).kd.n ∧ c < (kfMM b).kd.n ∧
    ∀ P, baseC0 P → ∀ (u2 u3 : ℂ) (X : D3Sol), (kfMM a).kd.zOf P u2 u3 X c = (kfMM b).kd.zOf P u2 u3 X c := by
  intro a b c hc
  rw [hn_MM a, hn_MM b]
  fin_cases a <;> fin_cases b <;> simp only [commMM, Bool.false_eq_true] at hc
  all_goals
    simp only [decide_eq_true_eq] at hc
    refine ⟨hc.1, hc.1, fun P _ u2 u3 X => ?_⟩
    have hc7 : c < 7 := hc.1
    interval_cases c <;> simp_all [kfMM, toF, rPFcP, rPFcM, rPFdP, rPFdM, tPFcP, tPFcM, tPFdP, tPFdM, GBC146C1.NPAK.corKindGn,
      GBC146C1.NPAKC0F.fromPFcP, GBC146C1.NPAKC0F.fromPFcM, GBC146C1.NPAKC0F.fromPFdP, GBC146C1.NPAKC0F.fromPFdM, v7]


theorem s_PFcP_PFcM (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ((1 : ℝ) : ℂ) * rPFcP.kd.zOf P u2 u3 X 2 + ((1 : ℝ) : ℂ) * rPFcM.kd.zOf P u2 u3 X 2 =
      -2 / ((P 1 ^ 12 * (P 0 * P 2) ^ 12 : ℝ) : ℂ) := by
  have h0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.1.ne'
  have h1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.2.1.ne'
  have h2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.2.2.1.ne'
  show ((1 : ℝ) : ℂ) * GBC146C1.NPAKC0F.fromPFcP (-1) (-1) (GBC146C1.NPAKC0F.iotaC0K6J4 P) u2 u3 X 2 +
    ((1 : ℝ) : ℂ) * GBC146C1.NPAKC0F.fromPFcM (-1) (-1) (GBC146C1.NPAKC0F.iotaC0K6J4 P) u2 u3 X 2 = _
  simp only [GBC146C1.NPAKC0F.fromPFcP, GBC146C1.NPAKC0F.fromPFcM, GBC146C1.NPAKC0F.iotaC0K6J4_0, GBC146C1.NPAKC0F.iotaC0K6J4_1, GBC146C1.NPAKC0F.iotaC0K6J4_2, v7, ↓reduceIte]
  push_cast; field_simp; ring

theorem s_PFcP_PFaTMM (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ((1 : ℝ) : ℂ) * rPFcP.kd.zOf P u2 u3 X 2 + ((P 1 ^ 18 * (P 0 * P 2) ^ 18 * P 2 ^ 18 : ℝ) : ℂ) * rPFaTMM.kd.zOf P u2 u3 X 2 =
      -2 / ((P 1 ^ 12 * (P 0 * P 2) ^ 12 : ℝ) : ℂ) := by
  have h0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.1.ne'
  have h1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.2.1.ne'
  have h2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.2.2.1.ne'
  show ((1 : ℝ) : ℂ) * GBC146C1.NPAKC0F.fromPFcP (-1) (-1) (GBC146C1.NPAKC0F.iotaC0K6J4 P) u2 u3 X 2 +
    ((P 1 ^ 18 * (P 0 * P 2) ^ 18 * P 2 ^ 18 : ℝ) : ℂ) * GBC146C1.NPAKC0F.fromPFaTMM (-1) (-1) (GBC146C1.NPAKC0F.iotaC0K3J4 P) u2 u3 X 2 = _
  simp only [GBC146C1.NPAKC0F.fromPFcP, GBC146C1.NPAKC0F.fromPFaTMM, GBC146C1.NPAKC0F.iotaC0K3J4_0, GBC146C1.NPAKC0F.iotaC0K3J4_1, GBC146C1.NPAKC0F.iotaC0K3J4_2, GBC146C1.NPAKC0F.iotaC0K6J4_0, GBC146C1.NPAKC0F.iotaC0K6J4_1, GBC146C1.NPAKC0F.iotaC0K6J4_2, v7, ↓reduceIte]
  push_cast; field_simp; ring

theorem s_PFcP_PFbTMM (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ((1 : ℝ) : ℂ) * rPFcP.kd.zOf P u2 u3 X 2 + ((P 1 ^ 6 * (P 0 * P 2) ^ 6 * P 2 ^ 18 : ℝ) : ℂ) * rPFbTMM.kd.zOf P u2 u3 X 2 =
      -2 / ((P 1 ^ 12 * (P 0 * P 2) ^ 12 : ℝ) : ℂ) := by
  have h0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.1.ne'
  have h1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.2.1.ne'
  have h2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.2.2.1.ne'
  show ((1 : ℝ) : ℂ) * GBC146C1.NPAKC0F.fromPFcP (-1) (-1) (GBC146C1.NPAKC0F.iotaC0K6J4 P) u2 u3 X 2 +
    ((P 1 ^ 6 * (P 0 * P 2) ^ 6 * P 2 ^ 18 : ℝ) : ℂ) * GBC146C1.NPAKC0F.fromPFbTMM (-1) (-1) (GBC146C1.NPAKC0F.iotaC0K1J4 P) u2 u3 X 2 = _
  simp only [GBC146C1.NPAKC0F.fromPFcP, GBC146C1.NPAKC0F.fromPFbTMM, GBC146C1.NPAKC0F.iotaC0K1J4_0, GBC146C1.NPAKC0F.iotaC0K1J4_1, GBC146C1.NPAKC0F.iotaC0K1J4_2, GBC146C1.NPAKC0F.iotaC0K6J4_0, GBC146C1.NPAKC0F.iotaC0K6J4_1, GBC146C1.NPAKC0F.iotaC0K6J4_2, v7, ↓reduceIte]
  push_cast; field_simp; ring

theorem s_PFaPP_PFcM (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ((P 1 ^ 18 * (P 0 * P 2) ^ 18 : ℝ) : ℂ) * rPFaPP.kd.zOf P u2 u3 X 2 + ((1 : ℝ) : ℂ) * rPFcM.kd.zOf P u2 u3 X 2 =
      -2 / ((P 1 ^ 12 * (P 0 * P 2) ^ 12 : ℝ) : ℂ) := by
  have h0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.1.ne'
  have h1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.2.1.ne'
  have h2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.2.2.1.ne'
  show ((P 1 ^ 18 * (P 0 * P 2) ^ 18 : ℝ) : ℂ) * GBC146C1.NPAKC0F.fromPFaPP (-1) (-1) (GBC146C1.NPAKC0F.iotaC0K3J4 P) u2 u3 X 2 +
    ((1 : ℝ) : ℂ) * GBC146C1.NPAKC0F.fromPFcM (-1) (-1) (GBC146C1.NPAKC0F.iotaC0K6J4 P) u2 u3 X 2 = _
  simp only [GBC146C1.NPAKC0F.fromPFaPP, GBC146C1.NPAKC0F.fromPFcM, GBC146C1.NPAKC0F.iotaC0K3J4_0, GBC146C1.NPAKC0F.iotaC0K3J4_1, GBC146C1.NPAKC0F.iotaC0K3J4_2, GBC146C1.NPAKC0F.iotaC0K6J4_0, GBC146C1.NPAKC0F.iotaC0K6J4_1, GBC146C1.NPAKC0F.iotaC0K6J4_2, v7, ↓reduceIte]
  push_cast; field_simp; ring

theorem s_PFbPP_PFcM (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ((P 1 ^ 6 * (P 0 * P 2) ^ 6 : ℝ) : ℂ) * rPFbPP.kd.zOf P u2 u3 X 2 + ((1 : ℝ) : ℂ) * rPFcM.kd.zOf P u2 u3 X 2 =
      -2 / ((P 1 ^ 12 * (P 0 * P 2) ^ 12 : ℝ) : ℂ) := by
  have h0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.1.ne'
  have h1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.2.1.ne'
  have h2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.2.2.1.ne'
  show ((P 1 ^ 6 * (P 0 * P 2) ^ 6 : ℝ) : ℂ) * GBC146C1.NPAKC0F.fromPFbPP (-1) (-1) (GBC146C1.NPAKC0F.iotaC0K1J4 P) u2 u3 X 2 +
    ((1 : ℝ) : ℂ) * GBC146C1.NPAKC0F.fromPFcM (-1) (-1) (GBC146C1.NPAKC0F.iotaC0K6J4 P) u2 u3 X 2 = _
  simp only [GBC146C1.NPAKC0F.fromPFbPP, GBC146C1.NPAKC0F.fromPFcM, GBC146C1.NPAKC0F.iotaC0K1J4_0, GBC146C1.NPAKC0F.iotaC0K1J4_1, GBC146C1.NPAKC0F.iotaC0K1J4_2, GBC146C1.NPAKC0F.iotaC0K6J4_0, GBC146C1.NPAKC0F.iotaC0K6J4_1, GBC146C1.NPAKC0F.iotaC0K6J4_2, v7, ↓reduceIte]
  push_cast; field_simp; ring

theorem s_PFaPP_PFaTMM (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ((1 : ℝ) : ℂ) * rPFaPP.kd.zOf P u2 u3 X 2 + ((P 2 ^ 18 : ℝ) : ℂ) * rPFaTMM.kd.zOf P u2 u3 X 2 =
      -2 / ((P 1 ^ 30 * (P 0 * P 2) ^ 30 : ℝ) : ℂ) := by
  have h0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.1.ne'
  have h1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.2.1.ne'
  have h2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.2.2.1.ne'
  show ((1 : ℝ) : ℂ) * GBC146C1.NPAKC0F.fromPFaPP (-1) (-1) (GBC146C1.NPAKC0F.iotaC0K3J4 P) u2 u3 X 2 +
    ((P 2 ^ 18 : ℝ) : ℂ) * GBC146C1.NPAKC0F.fromPFaTMM (-1) (-1) (GBC146C1.NPAKC0F.iotaC0K3J4 P) u2 u3 X 2 = _
  simp only [GBC146C1.NPAKC0F.fromPFaPP, GBC146C1.NPAKC0F.fromPFaTMM, GBC146C1.NPAKC0F.iotaC0K3J4_0, GBC146C1.NPAKC0F.iotaC0K3J4_1, GBC146C1.NPAKC0F.iotaC0K3J4_2, v7, ↓reduceIte]
  push_cast; field_simp; ring

theorem s_PFaPP_PFbTMM (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ((P 1 ^ 12 * (P 0 * P 2) ^ 12 : ℝ) : ℂ) * rPFaPP.kd.zOf P u2 u3 X 2 + ((P 2 ^ 18 : ℝ) : ℂ) * rPFbTMM.kd.zOf P u2 u3 X 2 =
      -2 / ((P 1 ^ 18 * (P 0 * P 2) ^ 18 : ℝ) : ℂ) := by
  have h0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.1.ne'
  have h1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.2.1.ne'
  have h2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.2.2.1.ne'
  show ((P 1 ^ 12 * (P 0 * P 2) ^ 12 : ℝ) : ℂ) * GBC146C1.NPAKC0F.fromPFaPP (-1) (-1) (GBC146C1.NPAKC0F.iotaC0K3J4 P) u2 u3 X 2 +
    ((P 2 ^ 18 : ℝ) : ℂ) * GBC146C1.NPAKC0F.fromPFbTMM (-1) (-1) (GBC146C1.NPAKC0F.iotaC0K1J4 P) u2 u3 X 2 = _
  simp only [GBC146C1.NPAKC0F.fromPFaPP, GBC146C1.NPAKC0F.fromPFbTMM, GBC146C1.NPAKC0F.iotaC0K1J4_0, GBC146C1.NPAKC0F.iotaC0K1J4_1, GBC146C1.NPAKC0F.iotaC0K1J4_2, GBC146C1.NPAKC0F.iotaC0K3J4_0, GBC146C1.NPAKC0F.iotaC0K3J4_1, GBC146C1.NPAKC0F.iotaC0K3J4_2, v7, ↓reduceIte]
  push_cast; field_simp; ring

theorem s_PFbPP_PFaTMM (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ((1 : ℝ) : ℂ) * rPFbPP.kd.zOf P u2 u3 X 2 + ((P 1 ^ 12 * (P 0 * P 2) ^ 12 * P 2 ^ 18 : ℝ) : ℂ) * rPFaTMM.kd.zOf P u2 u3 X 2 =
      -2 / ((P 1 ^ 18 * (P 0 * P 2) ^ 18 : ℝ) : ℂ) := by
  have h0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.1.ne'
  have h1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.2.1.ne'
  have h2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.2.2.1.ne'
  show ((1 : ℝ) : ℂ) * GBC146C1.NPAKC0F.fromPFbPP (-1) (-1) (GBC146C1.NPAKC0F.iotaC0K1J4 P) u2 u3 X 2 +
    ((P 1 ^ 12 * (P 0 * P 2) ^ 12 * P 2 ^ 18 : ℝ) : ℂ) * GBC146C1.NPAKC0F.fromPFaTMM (-1) (-1) (GBC146C1.NPAKC0F.iotaC0K3J4 P) u2 u3 X 2 = _
  simp only [GBC146C1.NPAKC0F.fromPFbPP, GBC146C1.NPAKC0F.fromPFaTMM, GBC146C1.NPAKC0F.iotaC0K1J4_0, GBC146C1.NPAKC0F.iotaC0K1J4_1, GBC146C1.NPAKC0F.iotaC0K1J4_2, GBC146C1.NPAKC0F.iotaC0K3J4_0, GBC146C1.NPAKC0F.iotaC0K3J4_1, GBC146C1.NPAKC0F.iotaC0K3J4_2, v7, ↓reduceIte]
  push_cast; field_simp; ring

theorem s_PFbPP_PFbTMM (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ((1 : ℝ) : ℂ) * rPFbPP.kd.zOf P u2 u3 X 3 + ((P 2 ^ 18 : ℝ) : ℂ) * rPFbTMM.kd.zOf P u2 u3 X 3 =
      -2 / ((P 1 ^ 30 * (P 0 * P 2) ^ 46 : ℝ) : ℂ) := by
  have h0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.1.ne'
  have h1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.2.1.ne'
  have h2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.2.2.1.ne'
  show ((1 : ℝ) : ℂ) * GBC146C1.NPAKC0F.fromPFbPP (-1) (-1) (GBC146C1.NPAKC0F.iotaC0K1J4 P) u2 u3 X 3 +
    ((P 2 ^ 18 : ℝ) : ℂ) * GBC146C1.NPAKC0F.fromPFbTMM (-1) (-1) (GBC146C1.NPAKC0F.iotaC0K1J4 P) u2 u3 X 3 = _
  simp only [GBC146C1.NPAKC0F.fromPFbPP, GBC146C1.NPAKC0F.fromPFbTMM, GBC146C1.NPAKC0F.iotaC0K1J4_0, GBC146C1.NPAKC0F.iotaC0K1J4_1, GBC146C1.NPAKC0F.iotaC0K1J4_2, v7, ↓reduceIte]
  push_cast; field_simp; ring

theorem s_PFdP_PFdM (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ((1 : ℝ) : ℂ) * rPFdP.kd.zOf P u2 u3 X 3 + ((1 : ℝ) : ℂ) * rPFdM.kd.zOf P u2 u3 X 3 =
      -2 / ((P 1 ^ 12 * (P 0 * P 2) ^ 28 : ℝ) : ℂ) := by
  have h0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.1.ne'
  have h1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.2.1.ne'
  have h2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.2.2.1.ne'
  show ((1 : ℝ) : ℂ) * GBC146C1.NPAKC0F.fromPFdP (-1) (-1) (GBC146C1.NPAKC0F.iotaC0K2J4 P) u2 u3 X 3 +
    ((1 : ℝ) : ℂ) * GBC146C1.NPAKC0F.fromPFdM (-1) (-1) (GBC146C1.NPAKC0F.iotaC0K2J4 P) u2 u3 X 3 = _
  simp only [GBC146C1.NPAKC0F.fromPFdP, GBC146C1.NPAKC0F.fromPFdM, GBC146C1.NPAKC0F.iotaC0K2J4_0, GBC146C1.NPAKC0F.iotaC0K2J4_1, GBC146C1.NPAKC0F.iotaC0K2J4_2, v7, ↓reduceIte]
  push_cast; field_simp; ring

theorem s_PFdP_PFaTMM (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    (((P 0 * P 2) ^ 16 : ℝ) : ℂ) * rPFdP.kd.zOf P u2 u3 X 3 + ((P 1 ^ 6 * (P 0 * P 2) ^ 6 * P 2 ^ 18 : ℝ) : ℂ) * rPFaTMM.kd.zOf P u2 u3 X 3 =
      -2 / ((P 1 ^ 12 * (P 0 * P 2) ^ 12 : ℝ) : ℂ) := by
  have h0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.1.ne'
  have h1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.2.1.ne'
  have h2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.2.2.1.ne'
  show (((P 0 * P 2) ^ 16 : ℝ) : ℂ) * GBC146C1.NPAKC0F.fromPFdP (-1) (-1) (GBC146C1.NPAKC0F.iotaC0K2J4 P) u2 u3 X 3 +
    ((P 1 ^ 6 * (P 0 * P 2) ^ 6 * P 2 ^ 18 : ℝ) : ℂ) * GBC146C1.NPAKC0F.fromPFaTMM (-1) (-1) (GBC146C1.NPAKC0F.iotaC0K3J4 P) u2 u3 X 3 = _
  simp only [GBC146C1.NPAKC0F.fromPFdP, GBC146C1.NPAKC0F.fromPFaTMM, GBC146C1.NPAKC0F.iotaC0K2J4_0, GBC146C1.NPAKC0F.iotaC0K2J4_1, GBC146C1.NPAKC0F.iotaC0K2J4_2, GBC146C1.NPAKC0F.iotaC0K3J4_0, GBC146C1.NPAKC0F.iotaC0K3J4_1, GBC146C1.NPAKC0F.iotaC0K3J4_2, v7, ↓reduceIte]
  push_cast; field_simp; ring

theorem s_PFdP_PFbTMM (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ((1 : ℝ) : ℂ) * rPFdP.kd.zOf P u2 u3 X 3 + ((P 1 ^ 18 * (P 0 * P 2) ^ 18 * P 2 ^ 18 : ℝ) : ℂ) * rPFbTMM.kd.zOf P u2 u3 X 3 =
      -2 / ((P 1 ^ 12 * (P 0 * P 2) ^ 28 : ℝ) : ℂ) := by
  have h0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.1.ne'
  have h1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.2.1.ne'
  have h2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.2.2.1.ne'
  show ((1 : ℝ) : ℂ) * GBC146C1.NPAKC0F.fromPFdP (-1) (-1) (GBC146C1.NPAKC0F.iotaC0K2J4 P) u2 u3 X 3 +
    ((P 1 ^ 18 * (P 0 * P 2) ^ 18 * P 2 ^ 18 : ℝ) : ℂ) * GBC146C1.NPAKC0F.fromPFbTMM (-1) (-1) (GBC146C1.NPAKC0F.iotaC0K1J4 P) u2 u3 X 3 = _
  simp only [GBC146C1.NPAKC0F.fromPFdP, GBC146C1.NPAKC0F.fromPFbTMM, GBC146C1.NPAKC0F.iotaC0K1J4_0, GBC146C1.NPAKC0F.iotaC0K1J4_1, GBC146C1.NPAKC0F.iotaC0K1J4_2, GBC146C1.NPAKC0F.iotaC0K2J4_0, GBC146C1.NPAKC0F.iotaC0K2J4_1, GBC146C1.NPAKC0F.iotaC0K2J4_2, v7, ↓reduceIte]
  push_cast; field_simp; ring

theorem s_PFaPP_PFdM (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ((P 1 ^ 6 * (P 0 * P 2) ^ 6 : ℝ) : ℂ) * rPFaPP.kd.zOf P u2 u3 X 3 + (((P 0 * P 2) ^ 16 : ℝ) : ℂ) * rPFdM.kd.zOf P u2 u3 X 3 =
      -2 / ((P 1 ^ 12 * (P 0 * P 2) ^ 12 : ℝ) : ℂ) := by
  have h0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.1.ne'
  have h1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.2.1.ne'
  have h2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.2.2.1.ne'
  show ((P 1 ^ 6 * (P 0 * P 2) ^ 6 : ℝ) : ℂ) * GBC146C1.NPAKC0F.fromPFaPP (-1) (-1) (GBC146C1.NPAKC0F.iotaC0K3J4 P) u2 u3 X 3 +
    (((P 0 * P 2) ^ 16 : ℝ) : ℂ) * GBC146C1.NPAKC0F.fromPFdM (-1) (-1) (GBC146C1.NPAKC0F.iotaC0K2J4 P) u2 u3 X 3 = _
  simp only [GBC146C1.NPAKC0F.fromPFaPP, GBC146C1.NPAKC0F.fromPFdM, GBC146C1.NPAKC0F.iotaC0K2J4_0, GBC146C1.NPAKC0F.iotaC0K2J4_1, GBC146C1.NPAKC0F.iotaC0K2J4_2, GBC146C1.NPAKC0F.iotaC0K3J4_0, GBC146C1.NPAKC0F.iotaC0K3J4_1, GBC146C1.NPAKC0F.iotaC0K3J4_2, v7, ↓reduceIte]
  push_cast; field_simp; ring

theorem s_PFbPP_PFdM (P : Nat → ℝ) (hb : baseC0 P) (u2 u3 : ℂ) (X : D3Sol) :
    ((P 1 ^ 18 * (P 0 * P 2) ^ 18 : ℝ) : ℂ) * rPFbPP.kd.zOf P u2 u3 X 3 + ((1 : ℝ) : ℂ) * rPFdM.kd.zOf P u2 u3 X 3 =
      -2 / ((P 1 ^ 12 * (P 0 * P 2) ^ 28 : ℝ) : ℂ) := by
  have h0 : (P 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.1.ne'
  have h1 : (P 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.2.1.ne'
  have h2 : (P 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.2.2.1.ne'
  show ((P 1 ^ 18 * (P 0 * P 2) ^ 18 : ℝ) : ℂ) * GBC146C1.NPAKC0F.fromPFbPP (-1) (-1) (GBC146C1.NPAKC0F.iotaC0K1J4 P) u2 u3 X 3 +
    ((1 : ℝ) : ℂ) * GBC146C1.NPAKC0F.fromPFdM (-1) (-1) (GBC146C1.NPAKC0F.iotaC0K2J4 P) u2 u3 X 3 = _
  simp only [GBC146C1.NPAKC0F.fromPFbPP, GBC146C1.NPAKC0F.fromPFdM, GBC146C1.NPAKC0F.iotaC0K1J4_0, GBC146C1.NPAKC0F.iotaC0K1J4_1, GBC146C1.NPAKC0F.iotaC0K1J4_2, GBC146C1.NPAKC0F.iotaC0K2J4_0, GBC146C1.NPAKC0F.iotaC0K2J4_1, GBC146C1.NPAKC0F.iotaC0K2J4_2, v7, ↓reduceIte]
  push_cast; field_simp; ring

theorem mon_le {p0 p1 q0 q1 c0 c1 : ℚ} (hB : boxOKC0 p0 p1 q0 q1 c0 c1 = true) (P : Nat → ℝ) (hP : inBoxS p0 p1 q0 q1 c0 c1 P) (a b : Nat) :
    0 < P 1 ^ a * (P 0 * P 2) ^ b ∧ P 1 ^ a * (P 0 * P 2) ^ b ≤ ((q1 ^ a * (p1 * c1) ^ b : ℚ) : ℝ) := by
  have hq0 : 0 < q0 := boxC0_q0 hB
  obtain ⟨hp, _, p0h, p1l, p1h, hc, _, p2h⟩ := hP
  have hq0' : (0 : ℝ) < (q0 : ℝ) := by exact_mod_cast hq0
  have hq : 0 < P 1 := lt_of_lt_of_le hq0' p1l
  have hw : 0 < P 0 * P 2 := mul_pos hp hc
  have hw1 : P 0 * P 2 ≤ (p1 : ℝ) * (c1 : ℝ) := mul_le_mul p0h p2h hc.le (le_trans hp.le p0h)
  push_cast
  exact ⟨by positivity, mul_le_mul (pow_le_pow_left₀ hq.le p1h a) (pow_le_pow_left₀ hw.le hw1 b) (by positivity) (pow_nonneg (le_trans hq.le p1h) a)⟩

theorem small3 {p0 p1 q0 q1 c0 c1 : ℚ} (hB : boxOKC0 p0 p1 q0 q1 c0 c1 = true) (hw1 : p1 * c1 ≤ 1) (hqw : q1 ≤ 1) (hc1 : c1 ≤ 1)
    (P : Nat → ℝ) (hP : inBoxS p0 p1 q0 q1 c0 c1 P) (a b c : Nat) :
    0 ≤ P 1 ^ a * (P 0 * P 2) ^ b * P 2 ^ c ∧ P 1 ^ a * (P 0 * P 2) ^ b * P 2 ^ c ≤ 1 := by
  have hq0 : 0 < q0 := boxC0_q0 hB
  obtain ⟨hp, _, p0h, p1l, p1h, hc, _, p2h⟩ := hP
  have hq0' : (0 : ℝ) < (q0 : ℝ) := by exact_mod_cast hq0
  have hq : 0 < P 1 := lt_of_lt_of_le hq0' p1l
  have hw : 0 < P 0 * P 2 := mul_pos hp hc
  have w1 : P 0 * P 2 ≤ 1 := le_trans (mul_le_mul p0h p2h hc.le (le_trans hp.le p0h)) (by exact_mod_cast hw1)
  have q1' : P 1 ≤ 1 := le_trans p1h (by exact_mod_cast hqw)
  have c1' : P 2 ≤ 1 := le_trans p2h (by exact_mod_cast hc1)
  refine ⟨by positivity, ?_⟩
  have h1 : P 1 ^ a * (P 0 * P 2) ^ b ≤ 1 * 1 := mul_le_mul (pow_le_one₀ hq.le q1') (pow_le_one₀ hw.le w1) (by positivity) zero_le_one
  have h2 : P 1 ^ a * (P 0 * P 2) ^ b * P 2 ^ c ≤ 1 * 1 * 1 := mul_le_mul h1 (pow_le_one₀ hc.le c1') (by positivity) (by norm_num)
  linarith

def tieAMM (kC kE kA kD kB : Int) : Fin 10 → Fin 10 → Option TieA := fun a b =>
  match a.val, b.val with
  | 0, 1 | 1, 0 => some ⟨2, 2, kC⟩
  | 0, 4 | 4, 0 => some ⟨2, 2, kC⟩
  | 0, 8 | 8, 0 => some ⟨2, 2, kC⟩
  | 3, 1 | 1, 3 => some ⟨2, 2, kC⟩
  | 7, 1 | 1, 7 => some ⟨2, 2, kC⟩
  | 3, 4 | 4, 3 => some ⟨2, 2, kA⟩
  | 3, 8 | 8, 3 => some ⟨2, 2, kE⟩
  | 7, 4 | 4, 7 => some ⟨2, 2, kE⟩
  | 7, 8 | 8, 7 => some ⟨3, 3, kB⟩
  | 5, 6 | 6, 5 => some ⟨3, 3, kD⟩
  | 5, 4 | 4, 5 => some ⟨3, 3, kC⟩
  | 5, 8 | 8, 5 => some ⟨3, 3, kD⟩
  | 3, 6 | 6, 3 => some ⟨3, 3, kC⟩
  | 7, 6 | 6, 7 => some ⟨3, 3, kD⟩
  | _, _ => none

theorem htieAMM {p0 p1 q0 q1 c0 c1 : ℚ} (hB : boxOKC0 p0 p1 q0 q1 c0 c1 = true) (hw1 : p1 * c1 ≤ 1) (hqw : q1 ≤ 1) (hc1 : c1 ≤ 1) (kC kE kA kD kB : Int)
    (hkC : (kC : ℚ) * (q1 ^ 12 * (p1 * c1) ^ 12) ≤ 2 * ((SC : Int) : ℚ)) (hkE : (kE : ℚ) * (q1 ^ 18 * (p1 * c1) ^ 18) ≤ 2 * ((SC : Int) : ℚ))
    (hkA : (kA : ℚ) * (q1 ^ 30 * (p1 * c1) ^ 30) ≤ 2 * ((SC : Int) : ℚ)) (hkD : (kD : ℚ) * (q1 ^ 12 * (p1 * c1) ^ 28) ≤ 2 * ((SC : Int) : ℚ))
    (hkB : (kB : ℚ) * (q1 ^ 30 * (p1 * c1) ^ 46) ≤ 2 * ((SC : Int) : ℚ)) :
    ∀ (a b : Fin 10) (t : TieA), tieAMM kC kE kA kD kB a b = some t → t.c < (kfMM a).kd.n ∧ t.c' < (kfMM b).kd.n ∧
      (kfMM b).sg t.c' = false ∧ ∀ P, inBoxS p0 p1 q0 q1 c0 c1 P → TieWHolds t (kfMM a).kd (kfMM b).kd P := by
  have hb := NPRLC.RC0.baseC0_of_box hB
  have sm : ∀ P, inBoxS p0 p1 q0 q1 c0 c1 P → ∀ (a b c : Nat) (y : ℝ), y = P 1 ^ a * (P 0 * P 2) ^ b * P 2 ^ c → 0 ≤ y ∧ y ≤ 1 :=
    fun P hP a b c y hy => by rw [hy]; exact small3 hB hw1 hqw hc1 P hP a b c
  have S0 := tieA_of_wsum_in (inBase := inBoxS p0 p1 q0 q1 c0 c1) rPFcP.kd rPFcM.kd 2 kC (fun P => 1) (fun P => 1) (fun P => P 1 ^ 12 * (P 0 * P 2) ^ 12) (q1 ^ 12 * (p1 * c1) ^ 12)
    (fun P hP => s_PFcP_PFcM P (hb P hP)) (fun P hP => ⟨(sm P hP 0 0 0 _ (by ring)).1, (sm P hP 0 0 0 _ (by ring)).2, (sm P hP 0 0 0 _ (by ring)).1, (sm P hP 0 0 0 _ (by ring)).2⟩)
    (fun P hP => mon_le hB P hP 12 12) hkC
  have S0r := tieA_of_wsum_in (inBase := inBoxS p0 p1 q0 q1 c0 c1) rPFcM.kd rPFcP.kd 2 kC (fun P => 1) (fun P => 1) (fun P => P 1 ^ 12 * (P 0 * P 2) ^ 12) (q1 ^ 12 * (p1 * c1) ^ 12)
    (fun P hP u2 u3 X => by rw [add_comm]; exact s_PFcP_PFcM P (hb P hP) u2 u3 X) (fun P hP => ⟨(sm P hP 0 0 0 _ (by ring)).1, (sm P hP 0 0 0 _ (by ring)).2, (sm P hP 0 0 0 _ (by ring)).1, (sm P hP 0 0 0 _ (by ring)).2⟩)
    (fun P hP => mon_le hB P hP 12 12) hkC
  have S1 := tieA_of_wsum_in (inBase := inBoxS p0 p1 q0 q1 c0 c1) rPFcP.kd rPFaTMM.kd 2 kC (fun P => 1) (fun P => P 1 ^ 18 * (P 0 * P 2) ^ 18 * P 2 ^ 18) (fun P => P 1 ^ 12 * (P 0 * P 2) ^ 12) (q1 ^ 12 * (p1 * c1) ^ 12)
    (fun P hP => s_PFcP_PFaTMM P (hb P hP)) (fun P hP => ⟨(sm P hP 0 0 0 _ (by ring)).1, (sm P hP 0 0 0 _ (by ring)).2, (sm P hP 18 18 18 _ (by ring)).1, (sm P hP 18 18 18 _ (by ring)).2⟩)
    (fun P hP => mon_le hB P hP 12 12) hkC
  have S1r := tieA_of_wsum_in (inBase := inBoxS p0 p1 q0 q1 c0 c1) rPFaTMM.kd rPFcP.kd 2 kC (fun P => P 1 ^ 18 * (P 0 * P 2) ^ 18 * P 2 ^ 18) (fun P => 1) (fun P => P 1 ^ 12 * (P 0 * P 2) ^ 12) (q1 ^ 12 * (p1 * c1) ^ 12)
    (fun P hP u2 u3 X => by rw [add_comm]; exact s_PFcP_PFaTMM P (hb P hP) u2 u3 X) (fun P hP => ⟨(sm P hP 18 18 18 _ (by ring)).1, (sm P hP 18 18 18 _ (by ring)).2, (sm P hP 0 0 0 _ (by ring)).1, (sm P hP 0 0 0 _ (by ring)).2⟩)
    (fun P hP => mon_le hB P hP 12 12) hkC
  have S2 := tieA_of_wsum_in (inBase := inBoxS p0 p1 q0 q1 c0 c1) rPFcP.kd rPFbTMM.kd 2 kC (fun P => 1) (fun P => P 1 ^ 6 * (P 0 * P 2) ^ 6 * P 2 ^ 18) (fun P => P 1 ^ 12 * (P 0 * P 2) ^ 12) (q1 ^ 12 * (p1 * c1) ^ 12)
    (fun P hP => s_PFcP_PFbTMM P (hb P hP)) (fun P hP => ⟨(sm P hP 0 0 0 _ (by ring)).1, (sm P hP 0 0 0 _ (by ring)).2, (sm P hP 6 6 18 _ (by ring)).1, (sm P hP 6 6 18 _ (by ring)).2⟩)
    (fun P hP => mon_le hB P hP 12 12) hkC
  have S2r := tieA_of_wsum_in (inBase := inBoxS p0 p1 q0 q1 c0 c1) rPFbTMM.kd rPFcP.kd 2 kC (fun P => P 1 ^ 6 * (P 0 * P 2) ^ 6 * P 2 ^ 18) (fun P => 1) (fun P => P 1 ^ 12 * (P 0 * P 2) ^ 12) (q1 ^ 12 * (p1 * c1) ^ 12)
    (fun P hP u2 u3 X => by rw [add_comm]; exact s_PFcP_PFbTMM P (hb P hP) u2 u3 X) (fun P hP => ⟨(sm P hP 6 6 18 _ (by ring)).1, (sm P hP 6 6 18 _ (by ring)).2, (sm P hP 0 0 0 _ (by ring)).1, (sm P hP 0 0 0 _ (by ring)).2⟩)
    (fun P hP => mon_le hB P hP 12 12) hkC
  have S3 := tieA_of_wsum_in (inBase := inBoxS p0 p1 q0 q1 c0 c1) rPFaPP.kd rPFcM.kd 2 kC (fun P => P 1 ^ 18 * (P 0 * P 2) ^ 18) (fun P => 1) (fun P => P 1 ^ 12 * (P 0 * P 2) ^ 12) (q1 ^ 12 * (p1 * c1) ^ 12)
    (fun P hP => s_PFaPP_PFcM P (hb P hP)) (fun P hP => ⟨(sm P hP 18 18 0 _ (by ring)).1, (sm P hP 18 18 0 _ (by ring)).2, (sm P hP 0 0 0 _ (by ring)).1, (sm P hP 0 0 0 _ (by ring)).2⟩)
    (fun P hP => mon_le hB P hP 12 12) hkC
  have S3r := tieA_of_wsum_in (inBase := inBoxS p0 p1 q0 q1 c0 c1) rPFcM.kd rPFaPP.kd 2 kC (fun P => 1) (fun P => P 1 ^ 18 * (P 0 * P 2) ^ 18) (fun P => P 1 ^ 12 * (P 0 * P 2) ^ 12) (q1 ^ 12 * (p1 * c1) ^ 12)
    (fun P hP u2 u3 X => by rw [add_comm]; exact s_PFaPP_PFcM P (hb P hP) u2 u3 X) (fun P hP => ⟨(sm P hP 0 0 0 _ (by ring)).1, (sm P hP 0 0 0 _ (by ring)).2, (sm P hP 18 18 0 _ (by ring)).1, (sm P hP 18 18 0 _ (by ring)).2⟩)
    (fun P hP => mon_le hB P hP 12 12) hkC
  have S4 := tieA_of_wsum_in (inBase := inBoxS p0 p1 q0 q1 c0 c1) rPFbPP.kd rPFcM.kd 2 kC (fun P => P 1 ^ 6 * (P 0 * P 2) ^ 6) (fun P => 1) (fun P => P 1 ^ 12 * (P 0 * P 2) ^ 12) (q1 ^ 12 * (p1 * c1) ^ 12)
    (fun P hP => s_PFbPP_PFcM P (hb P hP)) (fun P hP => ⟨(sm P hP 6 6 0 _ (by ring)).1, (sm P hP 6 6 0 _ (by ring)).2, (sm P hP 0 0 0 _ (by ring)).1, (sm P hP 0 0 0 _ (by ring)).2⟩)
    (fun P hP => mon_le hB P hP 12 12) hkC
  have S4r := tieA_of_wsum_in (inBase := inBoxS p0 p1 q0 q1 c0 c1) rPFcM.kd rPFbPP.kd 2 kC (fun P => 1) (fun P => P 1 ^ 6 * (P 0 * P 2) ^ 6) (fun P => P 1 ^ 12 * (P 0 * P 2) ^ 12) (q1 ^ 12 * (p1 * c1) ^ 12)
    (fun P hP u2 u3 X => by rw [add_comm]; exact s_PFbPP_PFcM P (hb P hP) u2 u3 X) (fun P hP => ⟨(sm P hP 0 0 0 _ (by ring)).1, (sm P hP 0 0 0 _ (by ring)).2, (sm P hP 6 6 0 _ (by ring)).1, (sm P hP 6 6 0 _ (by ring)).2⟩)
    (fun P hP => mon_le hB P hP 12 12) hkC
  have S5 := tieA_of_wsum_in (inBase := inBoxS p0 p1 q0 q1 c0 c1) rPFaPP.kd rPFaTMM.kd 2 kA (fun P => 1) (fun P => P 2 ^ 18) (fun P => P 1 ^ 30 * (P 0 * P 2) ^ 30) (q1 ^ 30 * (p1 * c1) ^ 30)
    (fun P hP => s_PFaPP_PFaTMM P (hb P hP)) (fun P hP => ⟨(sm P hP 0 0 0 _ (by ring)).1, (sm P hP 0 0 0 _ (by ring)).2, (sm P hP 0 0 18 _ (by ring)).1, (sm P hP 0 0 18 _ (by ring)).2⟩)
    (fun P hP => mon_le hB P hP 30 30) hkA
  have S5r := tieA_of_wsum_in (inBase := inBoxS p0 p1 q0 q1 c0 c1) rPFaTMM.kd rPFaPP.kd 2 kA (fun P => P 2 ^ 18) (fun P => 1) (fun P => P 1 ^ 30 * (P 0 * P 2) ^ 30) (q1 ^ 30 * (p1 * c1) ^ 30)
    (fun P hP u2 u3 X => by rw [add_comm]; exact s_PFaPP_PFaTMM P (hb P hP) u2 u3 X) (fun P hP => ⟨(sm P hP 0 0 18 _ (by ring)).1, (sm P hP 0 0 18 _ (by ring)).2, (sm P hP 0 0 0 _ (by ring)).1, (sm P hP 0 0 0 _ (by ring)).2⟩)
    (fun P hP => mon_le hB P hP 30 30) hkA
  have S6 := tieA_of_wsum_in (inBase := inBoxS p0 p1 q0 q1 c0 c1) rPFaPP.kd rPFbTMM.kd 2 kE (fun P => P 1 ^ 12 * (P 0 * P 2) ^ 12) (fun P => P 2 ^ 18) (fun P => P 1 ^ 18 * (P 0 * P 2) ^ 18) (q1 ^ 18 * (p1 * c1) ^ 18)
    (fun P hP => s_PFaPP_PFbTMM P (hb P hP)) (fun P hP => ⟨(sm P hP 12 12 0 _ (by ring)).1, (sm P hP 12 12 0 _ (by ring)).2, (sm P hP 0 0 18 _ (by ring)).1, (sm P hP 0 0 18 _ (by ring)).2⟩)
    (fun P hP => mon_le hB P hP 18 18) hkE
  have S6r := tieA_of_wsum_in (inBase := inBoxS p0 p1 q0 q1 c0 c1) rPFbTMM.kd rPFaPP.kd 2 kE (fun P => P 2 ^ 18) (fun P => P 1 ^ 12 * (P 0 * P 2) ^ 12) (fun P => P 1 ^ 18 * (P 0 * P 2) ^ 18) (q1 ^ 18 * (p1 * c1) ^ 18)
    (fun P hP u2 u3 X => by rw [add_comm]; exact s_PFaPP_PFbTMM P (hb P hP) u2 u3 X) (fun P hP => ⟨(sm P hP 0 0 18 _ (by ring)).1, (sm P hP 0 0 18 _ (by ring)).2, (sm P hP 12 12 0 _ (by ring)).1, (sm P hP 12 12 0 _ (by ring)).2⟩)
    (fun P hP => mon_le hB P hP 18 18) hkE
  have S7 := tieA_of_wsum_in (inBase := inBoxS p0 p1 q0 q1 c0 c1) rPFbPP.kd rPFaTMM.kd 2 kE (fun P => 1) (fun P => P 1 ^ 12 * (P 0 * P 2) ^ 12 * P 2 ^ 18) (fun P => P 1 ^ 18 * (P 0 * P 2) ^ 18) (q1 ^ 18 * (p1 * c1) ^ 18)
    (fun P hP => s_PFbPP_PFaTMM P (hb P hP)) (fun P hP => ⟨(sm P hP 0 0 0 _ (by ring)).1, (sm P hP 0 0 0 _ (by ring)).2, (sm P hP 12 12 18 _ (by ring)).1, (sm P hP 12 12 18 _ (by ring)).2⟩)
    (fun P hP => mon_le hB P hP 18 18) hkE
  have S7r := tieA_of_wsum_in (inBase := inBoxS p0 p1 q0 q1 c0 c1) rPFaTMM.kd rPFbPP.kd 2 kE (fun P => P 1 ^ 12 * (P 0 * P 2) ^ 12 * P 2 ^ 18) (fun P => 1) (fun P => P 1 ^ 18 * (P 0 * P 2) ^ 18) (q1 ^ 18 * (p1 * c1) ^ 18)
    (fun P hP u2 u3 X => by rw [add_comm]; exact s_PFbPP_PFaTMM P (hb P hP) u2 u3 X) (fun P hP => ⟨(sm P hP 12 12 18 _ (by ring)).1, (sm P hP 12 12 18 _ (by ring)).2, (sm P hP 0 0 0 _ (by ring)).1, (sm P hP 0 0 0 _ (by ring)).2⟩)
    (fun P hP => mon_le hB P hP 18 18) hkE
  have S8 := tieA_of_wsum_in (inBase := inBoxS p0 p1 q0 q1 c0 c1) rPFbPP.kd rPFbTMM.kd 3 kB (fun P => 1) (fun P => P 2 ^ 18) (fun P => P 1 ^ 30 * (P 0 * P 2) ^ 46) (q1 ^ 30 * (p1 * c1) ^ 46)
    (fun P hP => s_PFbPP_PFbTMM P (hb P hP)) (fun P hP => ⟨(sm P hP 0 0 0 _ (by ring)).1, (sm P hP 0 0 0 _ (by ring)).2, (sm P hP 0 0 18 _ (by ring)).1, (sm P hP 0 0 18 _ (by ring)).2⟩)
    (fun P hP => mon_le hB P hP 30 46) hkB
  have S8r := tieA_of_wsum_in (inBase := inBoxS p0 p1 q0 q1 c0 c1) rPFbTMM.kd rPFbPP.kd 3 kB (fun P => P 2 ^ 18) (fun P => 1) (fun P => P 1 ^ 30 * (P 0 * P 2) ^ 46) (q1 ^ 30 * (p1 * c1) ^ 46)
    (fun P hP u2 u3 X => by rw [add_comm]; exact s_PFbPP_PFbTMM P (hb P hP) u2 u3 X) (fun P hP => ⟨(sm P hP 0 0 18 _ (by ring)).1, (sm P hP 0 0 18 _ (by ring)).2, (sm P hP 0 0 0 _ (by ring)).1, (sm P hP 0 0 0 _ (by ring)).2⟩)
    (fun P hP => mon_le hB P hP 30 46) hkB
  have S9 := tieA_of_wsum_in (inBase := inBoxS p0 p1 q0 q1 c0 c1) rPFdP.kd rPFdM.kd 3 kD (fun P => 1) (fun P => 1) (fun P => P 1 ^ 12 * (P 0 * P 2) ^ 28) (q1 ^ 12 * (p1 * c1) ^ 28)
    (fun P hP => s_PFdP_PFdM P (hb P hP)) (fun P hP => ⟨(sm P hP 0 0 0 _ (by ring)).1, (sm P hP 0 0 0 _ (by ring)).2, (sm P hP 0 0 0 _ (by ring)).1, (sm P hP 0 0 0 _ (by ring)).2⟩)
    (fun P hP => mon_le hB P hP 12 28) hkD
  have S9r := tieA_of_wsum_in (inBase := inBoxS p0 p1 q0 q1 c0 c1) rPFdM.kd rPFdP.kd 3 kD (fun P => 1) (fun P => 1) (fun P => P 1 ^ 12 * (P 0 * P 2) ^ 28) (q1 ^ 12 * (p1 * c1) ^ 28)
    (fun P hP u2 u3 X => by rw [add_comm]; exact s_PFdP_PFdM P (hb P hP) u2 u3 X) (fun P hP => ⟨(sm P hP 0 0 0 _ (by ring)).1, (sm P hP 0 0 0 _ (by ring)).2, (sm P hP 0 0 0 _ (by ring)).1, (sm P hP 0 0 0 _ (by ring)).2⟩)
    (fun P hP => mon_le hB P hP 12 28) hkD
  have S10 := tieA_of_wsum_in (inBase := inBoxS p0 p1 q0 q1 c0 c1) rPFdP.kd rPFaTMM.kd 3 kC (fun P => (P 0 * P 2) ^ 16) (fun P => P 1 ^ 6 * (P 0 * P 2) ^ 6 * P 2 ^ 18) (fun P => P 1 ^ 12 * (P 0 * P 2) ^ 12) (q1 ^ 12 * (p1 * c1) ^ 12)
    (fun P hP => s_PFdP_PFaTMM P (hb P hP)) (fun P hP => ⟨(sm P hP 0 16 0 _ (by ring)).1, (sm P hP 0 16 0 _ (by ring)).2, (sm P hP 6 6 18 _ (by ring)).1, (sm P hP 6 6 18 _ (by ring)).2⟩)
    (fun P hP => mon_le hB P hP 12 12) hkC
  have S10r := tieA_of_wsum_in (inBase := inBoxS p0 p1 q0 q1 c0 c1) rPFaTMM.kd rPFdP.kd 3 kC (fun P => P 1 ^ 6 * (P 0 * P 2) ^ 6 * P 2 ^ 18) (fun P => (P 0 * P 2) ^ 16) (fun P => P 1 ^ 12 * (P 0 * P 2) ^ 12) (q1 ^ 12 * (p1 * c1) ^ 12)
    (fun P hP u2 u3 X => by rw [add_comm]; exact s_PFdP_PFaTMM P (hb P hP) u2 u3 X) (fun P hP => ⟨(sm P hP 6 6 18 _ (by ring)).1, (sm P hP 6 6 18 _ (by ring)).2, (sm P hP 0 16 0 _ (by ring)).1, (sm P hP 0 16 0 _ (by ring)).2⟩)
    (fun P hP => mon_le hB P hP 12 12) hkC
  have S11 := tieA_of_wsum_in (inBase := inBoxS p0 p1 q0 q1 c0 c1) rPFdP.kd rPFbTMM.kd 3 kD (fun P => 1) (fun P => P 1 ^ 18 * (P 0 * P 2) ^ 18 * P 2 ^ 18) (fun P => P 1 ^ 12 * (P 0 * P 2) ^ 28) (q1 ^ 12 * (p1 * c1) ^ 28)
    (fun P hP => s_PFdP_PFbTMM P (hb P hP)) (fun P hP => ⟨(sm P hP 0 0 0 _ (by ring)).1, (sm P hP 0 0 0 _ (by ring)).2, (sm P hP 18 18 18 _ (by ring)).1, (sm P hP 18 18 18 _ (by ring)).2⟩)
    (fun P hP => mon_le hB P hP 12 28) hkD
  have S11r := tieA_of_wsum_in (inBase := inBoxS p0 p1 q0 q1 c0 c1) rPFbTMM.kd rPFdP.kd 3 kD (fun P => P 1 ^ 18 * (P 0 * P 2) ^ 18 * P 2 ^ 18) (fun P => 1) (fun P => P 1 ^ 12 * (P 0 * P 2) ^ 28) (q1 ^ 12 * (p1 * c1) ^ 28)
    (fun P hP u2 u3 X => by rw [add_comm]; exact s_PFdP_PFbTMM P (hb P hP) u2 u3 X) (fun P hP => ⟨(sm P hP 18 18 18 _ (by ring)).1, (sm P hP 18 18 18 _ (by ring)).2, (sm P hP 0 0 0 _ (by ring)).1, (sm P hP 0 0 0 _ (by ring)).2⟩)
    (fun P hP => mon_le hB P hP 12 28) hkD
  have S12 := tieA_of_wsum_in (inBase := inBoxS p0 p1 q0 q1 c0 c1) rPFaPP.kd rPFdM.kd 3 kC (fun P => P 1 ^ 6 * (P 0 * P 2) ^ 6) (fun P => (P 0 * P 2) ^ 16) (fun P => P 1 ^ 12 * (P 0 * P 2) ^ 12) (q1 ^ 12 * (p1 * c1) ^ 12)
    (fun P hP => s_PFaPP_PFdM P (hb P hP)) (fun P hP => ⟨(sm P hP 6 6 0 _ (by ring)).1, (sm P hP 6 6 0 _ (by ring)).2, (sm P hP 0 16 0 _ (by ring)).1, (sm P hP 0 16 0 _ (by ring)).2⟩)
    (fun P hP => mon_le hB P hP 12 12) hkC
  have S12r := tieA_of_wsum_in (inBase := inBoxS p0 p1 q0 q1 c0 c1) rPFdM.kd rPFaPP.kd 3 kC (fun P => (P 0 * P 2) ^ 16) (fun P => P 1 ^ 6 * (P 0 * P 2) ^ 6) (fun P => P 1 ^ 12 * (P 0 * P 2) ^ 12) (q1 ^ 12 * (p1 * c1) ^ 12)
    (fun P hP u2 u3 X => by rw [add_comm]; exact s_PFaPP_PFdM P (hb P hP) u2 u3 X) (fun P hP => ⟨(sm P hP 0 16 0 _ (by ring)).1, (sm P hP 0 16 0 _ (by ring)).2, (sm P hP 6 6 0 _ (by ring)).1, (sm P hP 6 6 0 _ (by ring)).2⟩)
    (fun P hP => mon_le hB P hP 12 12) hkC
  have S13 := tieA_of_wsum_in (inBase := inBoxS p0 p1 q0 q1 c0 c1) rPFbPP.kd rPFdM.kd 3 kD (fun P => P 1 ^ 18 * (P 0 * P 2) ^ 18) (fun P => 1) (fun P => P 1 ^ 12 * (P 0 * P 2) ^ 28) (q1 ^ 12 * (p1 * c1) ^ 28)
    (fun P hP => s_PFbPP_PFdM P (hb P hP)) (fun P hP => ⟨(sm P hP 18 18 0 _ (by ring)).1, (sm P hP 18 18 0 _ (by ring)).2, (sm P hP 0 0 0 _ (by ring)).1, (sm P hP 0 0 0 _ (by ring)).2⟩)
    (fun P hP => mon_le hB P hP 12 28) hkD
  have S13r := tieA_of_wsum_in (inBase := inBoxS p0 p1 q0 q1 c0 c1) rPFdM.kd rPFbPP.kd 3 kD (fun P => 1) (fun P => P 1 ^ 18 * (P 0 * P 2) ^ 18) (fun P => P 1 ^ 12 * (P 0 * P 2) ^ 28) (q1 ^ 12 * (p1 * c1) ^ 28)
    (fun P hP u2 u3 X => by rw [add_comm]; exact s_PFbPP_PFdM P (hb P hP) u2 u3 X) (fun P hP => ⟨(sm P hP 0 0 0 _ (by ring)).1, (sm P hP 0 0 0 _ (by ring)).2, (sm P hP 18 18 0 _ (by ring)).1, (sm P hP 18 18 0 _ (by ring)).2⟩)
    (fun P hP => mon_le hB P hP 12 28) hkD
  have hsg2 : GBC146C1.NPAK.sgC 2 = false := by decide
  have hsg3 : GBC146C1.NPAK.sgC 3 = false := by decide
  intro a b t ht
  rw [hn_MM a, hn_MM b, hsg_MM b]
  fin_cases a <;> fin_cases b <;> simp [tieAMM] at ht <;> subst ht
  · exact ⟨by norm_num, by norm_num, hsg2, S0⟩
  · exact ⟨by norm_num, by norm_num, hsg2, S1⟩
  · exact ⟨by norm_num, by norm_num, hsg2, S2⟩
  · exact ⟨by norm_num, by norm_num, hsg2, S0r⟩
  · exact ⟨by norm_num, by norm_num, hsg2, S3r⟩
  · exact ⟨by norm_num, by norm_num, hsg2, S4r⟩
  · exact ⟨by norm_num, by norm_num, hsg2, S3⟩
  · exact ⟨by norm_num, by norm_num, hsg2, S5⟩
  · exact ⟨by norm_num, by norm_num, hsg3, S12⟩
  · exact ⟨by norm_num, by norm_num, hsg2, S6⟩
  · exact ⟨by norm_num, by norm_num, hsg2, S1r⟩
  · exact ⟨by norm_num, by norm_num, hsg2, S5r⟩
  · exact ⟨by norm_num, by norm_num, hsg3, S10r⟩
  · exact ⟨by norm_num, by norm_num, hsg2, S7r⟩
  · exact ⟨by norm_num, by norm_num, hsg3, S10⟩
  · exact ⟨by norm_num, by norm_num, hsg3, S9⟩
  · exact ⟨by norm_num, by norm_num, hsg3, S11⟩
  · exact ⟨by norm_num, by norm_num, hsg3, S12r⟩
  · exact ⟨by norm_num, by norm_num, hsg3, S9r⟩
  · exact ⟨by norm_num, by norm_num, hsg3, S13r⟩
  · exact ⟨by norm_num, by norm_num, hsg2, S4⟩
  · exact ⟨by norm_num, by norm_num, hsg2, S7⟩
  · exact ⟨by norm_num, by norm_num, hsg3, S13⟩
  · exact ⟨by norm_num, by norm_num, hsg3, S8⟩
  · exact ⟨by norm_num, by norm_num, hsg2, S2r⟩
  · exact ⟨by norm_num, by norm_num, hsg2, S6r⟩
  · exact ⟨by norm_num, by norm_num, hsg3, S11r⟩
  · exact ⟨by norm_num, by norm_num, hsg3, S8r⟩

end

end NPAMMF2.TC0FMMX

#print axioms NPAMMF2.TC0FMMX.htieMM
#print axioms NPAMMF2.TC0FMMX.hcommMM
#print axioms NPAMMF2.TC0FMMX.htieAMM

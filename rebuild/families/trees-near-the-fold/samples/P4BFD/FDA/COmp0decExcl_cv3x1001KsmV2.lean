import P4BFD.FDA.COmp0decCnfF0V1
import P4BFD.FDA.COmp0decCnfF1V1
import P4BFD.FDA.COmp0decCnfF2V1
import P4BFD.FDA.COmp0decCnfF3V1
import P4BFD.FDA.COmp0decTcv3x1001Ksm
import P4BFD.FDA.COmp0decTcv3x1001Ksm_scale
import P4BFD.ScaleCnfV1
import H11FD.FDTableV3
import H11FD.FDCoreDiscV1
import H11FD.FDKpuV1
import P3DCL.FDW.K250V1

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! # P4BFD.FDA.COmp0decExcl_cv3x1001KsmV2 (h11apb1h1 / p4bEA1, py/fdx_emit_unit_excl_v3.py, kp-parametric): Layer-A chart-level exclusions for CORE k = 3586, side = 1, s25 = -1
(variants v = [20, 21, 22, 23] of H11FD3.classFD; tree P4BFD.FDA.COmp0decTcv3x1001Ksm + scale P4BFD.FDA.COmp0decTcv3x1001Ksm_scale + range P3DCL.FDW.K250V1.P3DCL.FD.fd_w_cv3_1001_K_sm). -/

namespace P4BFD.FDA.COmp0decExcl_cv3x1001KsmV2
open TM2L C116L.E3 C133R2 P4BFD.Link P4BFD.FDA.COmp0dec RCKIT.MRA

noncomputable section

def kpU : ℤ × ℤ × ℤ := (2198979435448, 13882396632, -41)
def kqU : ℤ × ℤ × ℤ := (-2198979435448, -13882396632, -41)
def kpA : ℤ := 2198979435448
def kpB : ℤ := 13882396632

theorem kcraw_eq : P4BFD.FDA.COmp0decTcv3x1001Ksm_scale.KCraw = KCt kpU kqU := by decide +kernel

theorem kpU_val : RCKITL2.dyC kpU = ⟨(2198979435448 : ℝ) / 2 ^ 41, (13882396632 : ℝ) / 2 ^ 41⟩ := by
  unfold kpU RCKITL2.dyC
  apply Complex.ext <;> simp <;> norm_num

theorem kqu_eq : RCKITL2.dyC kqU = -RCKITL2.dyC kpU := by
  rw [kpU_val]; unfold kqU RCKITL2.dyC
  apply Complex.ext <;> simp <;> norm_num

theorem kpu_ne : RCKITL2.dyC kpU ≠ 0 := by
  rw [kpU_val]; intro h0; have h1 := congrArg Complex.re h0; norm_num at h1

private theorem cv0 : C116L.E3.val 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946588393881410157412352 = (131077 / 131072 : ℝ) := by norm_num [C116L.E3.val, C116L.E3.B]
private theorem hw0 : ((140737488355328 : ℕ) : ℝ) / 2 ^ 64 = (1 / 131072 : ℝ) := by norm_num
private theorem cv1 : C116L.E3.val 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946570847153574480183296 = (25 / 512 : ℝ) := by norm_num [C116L.E3.val, C116L.E3.B]
private theorem hw1 : ((36028797018963968 : ℕ) : ℝ) / 2 ^ 64 = (1 / 512 : ℝ) := by norm_num
private theorem cv2 : C116L.E3.val 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946551319545590201712640 = (-517 / 512 : ℝ) := by norm_num [C116L.E3.val, C116L.E3.B]
private theorem hw2 : ((36028797018963968 : ℕ) : ℝ) / 2 ^ 64 = (1 / 512 : ℝ) := by norm_num
private theorem cv3 : C116L.E3.val 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569910404851987120128 = (-1 / 512 : ℝ) := by norm_num [C116L.E3.val, C116L.E3.B]
private theorem hw3 : ((36028797018963968 : ℕ) : ℝ) / 2 ^ 64 = (1 / 512 : ℝ) := by norm_num
private theorem cv4 : C116L.E3.val 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096 = (0 : ℝ) := by norm_num [C116L.E3.val, C116L.E3.B]
private theorem hw4 : ((268435456 : ℕ) : ℝ) / 2 ^ 64 = (1 / 68719476736 : ℝ) := by norm_num
private theorem cv5 : C116L.E3.val 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096 = (0 : ℝ) := by norm_num [C116L.E3.val, C116L.E3.B]
private theorem hw5 : ((268435456 : ℕ) : ℝ) / 2 ^ 64 = (1 / 68719476736 : ℝ) := by norm_num
private theorem cv6 : C116L.E3.val 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946570753444329201598464 = (48101584923 / 1099511627776 : ℝ) := by norm_num [C116L.E3.val, C116L.E3.B]
private theorem hw6 : ((72057594037927936 : ℕ) : ℝ) / 2 ^ 64 = (1 / 256 : ℝ) := by norm_num
private theorem cv7 : C116L.E3.val 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946570744824282124124160 = (47587790079 / 1099511627776 : ℝ) := by norm_num [C116L.E3.val, C116L.E3.B]
private theorem hw7 : ((72057594037927936 : ℕ) : ℝ) / 2 ^ 64 = (1 / 256 : ℝ) := by norm_num
private theorem cv8 : C116L.E3.val 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096 = (0 : ℝ) := by norm_num [C116L.E3.val, C116L.E3.B]
private theorem hw8 : ((18446744073709551616 : ℕ) : ℝ) / 2 ^ 64 = (1 : ℝ) := by norm_num
private theorem cv9 : C116L.E3.val 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096 = (0 : ℝ) := by norm_num [C116L.E3.val, C116L.E3.B]
private theorem hw9 : ((18446744073709551616 : ℕ) : ℝ) / 2 ^ 64 = (1 : ℝ) := by norm_num

private theorem tile_eq : H11FD.tileOf 1 (H11FD.tile4 (H11FD.FDD.coreBox 3586)) = [(⟨32769, 32767⟩, ⟨65539, 65535⟩), (⟨3, 63⟩, ⟨13, 255⟩), (⟨-259, 255⟩, ⟨-129, 127⟩), (⟨-1, 255⟩, ⟨0, 0⟩)] := by decide +kernel

private theorem core_excl_aux {cz : RCOV2Z.Chart} {zw : ℂ} (AF : AFactsGenZ (-1) (-1) zw cz)
    (NF : RCH2c.NeckFacts (toV2 cz) (r13 (toV2 cz)) (r23 (toV2 cz)))
    (f : Fin 4)
    (hC : P4BFD.FD.FDChart2 (-1 : ℂ) (if f.1 % 2 = 0 then 1 else -1) ((if f.1 / 2 = 0 then 1 else -1) * RCKITL2.dyC kpU) (toV2 cz))
    (hhd : ‖H11FD.hhX (toV2 cz) - 1‖ ≤ 29 / 1024)
    (h23 : (1 : ℝ) / 20 ≤ r23 (toV2 cz))
    (hmem : H11L2.Box.Mem (H11FD.tileOf 1 (H11FD.tile4 (H11FD.FDD.coreBox 3586))) (H11FD.ptC4 (toV2 cz))) : False := by
  rw [tile_eq] at hmem
  have h0 := hmem 0 (⟨32769, 32767⟩, ⟨65539, 65535⟩) rfl; simp only [H11FD.ptC4, H11L2.Q.val, ↓reduceIte] at h0
  have h1 := hmem 1 (⟨3, 63⟩, ⟨13, 255⟩) rfl; simp only [H11FD.ptC4, H11L2.Q.val, one_ne_zero, ↓reduceIte] at h1
  have h2 := hmem 2 (⟨-259, 255⟩, ⟨-129, 127⟩) rfl; simp only [H11FD.ptC4, H11L2.Q.val, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte] at h2
  have h3 := hmem 3 (⟨-1, 255⟩, ⟨0, 0⟩) rfl; simp only [H11FD.ptC4, H11L2.Q.val, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte] at h3
  have h0a : (32769 / 32768 : ℝ) ≤ r13 (toV2 cz) := le_trans (by norm_num) h0.1
  have h0b : r13 (toV2 cz) ≤ (65539 / 65536 : ℝ) := le_trans h0.2 (by norm_num)
  have h1a : (3 / 64 : ℝ) ≤ r23 (toV2 cz) := le_trans (by norm_num) h1.1
  have h1b : r23 (toV2 cz) ≤ (13 / 256 : ℝ) := le_trans h1.2 (by norm_num)
  have h2a : (-259 / 256 : ℝ) ≤ ((toV2 cz).sg * (toV2 cz).xi3).re := le_trans (by norm_num) h2.1
  have h2b : ((toV2 cz).sg * (toV2 cz).xi3).re ≤ (-129 / 128 : ℝ) := le_trans h2.2 (by norm_num)
  have h3a : (-1 / 256 : ℝ) ≤ ((toV2 cz).sg * (toV2 cz).xi3).im := le_trans (by norm_num) h3.1
  have h3b : ((toV2 cz).sg * (toV2 cz).xi3).im ≤ (0 : ℝ) := le_trans h3.2 (by norm_num)
  have hhd' : ‖P3DCL.Q.hh (toV2 cz) - ⟨1, 0⟩‖ ≤ (29 / 1024 : ℝ) := hhd
  obtain ⟨hxlo, hxhi, hylo, hyhi, v, hvsq, hvre0, hvre1, hvim0, hvim1⟩ :=
    P3DCL.FD.fd_w_cv3_1001_K_sm AF hC.2 hC.1.2.2.2.2.2.2.2 hC.1.2.1 h0a h0b h1a h1b h2a h2b h3a h3b hhd'
  set c := toV2 cz
  set xs : List ℝ := [r13 c, r23 c, (P3DCL.Q.w c).re, (P3DCL.Q.w c).im, (P3DCL.QV.x c (-1 : ℂ)).re, (P3DCL.QV.x c (-1 : ℂ)).im, v.re, v.im, 0, 0]
  have hbox : InBox [13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946588393881410157412352, 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946570847153574480183296, 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946551319545590201712640, 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569910404851987120128, 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096, 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096, 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946570753444329201598464, 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946570744824282124124160, 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096, 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096] [140737488355328, 36028797018963968, 36028797018963968, 36028797018963968, 268435456, 268435456, 72057594037927936, 72057594037927936, 18446744073709551616, 18446744073709551616] xs := by
    simp only [xs, InBox, P3DCL.Q.w, cv0, cv1, cv2, cv3, cv4, cv5, cv6, cv7, cv8, cv9, hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9]
    refine ⟨abs_le.mpr ⟨by linarith [h0a], by linarith [h0b]⟩, abs_le.mpr ⟨by linarith [h1a], by linarith [h1b]⟩,
      abs_le.mpr ⟨by linarith [h2a], by linarith [h2b]⟩, abs_le.mpr ⟨by linarith [h3a], by linarith [h3b]⟩,
      abs_le.mpr ⟨by linarith [hxlo], by linarith [hxhi]⟩, abs_le.mpr ⟨by linarith [hylo], by linarith [hyhi]⟩,
      abs_le.mpr ⟨by linarith [hvre0], by linarith [hvre1]⟩, abs_le.mpr ⟨by linarith [hvim0], by linarith [hvim1]⟩,
      by norm_num, by norm_num, trivial⟩
  have hqk := P4BFD.FDA.COmp0decTcv3x1001Ksm.tK_root xs hbox
  have hy_eq : P4BFD.FDA.COmp0decTcv3x1001Ksm_scale.KCraw.map RCKITL2.dyC = ysR kpU kqU := by rw [kcraw_eq]; rfl
  have hraw : CNFden (den P (List.map (fun x : ℝ => (x : ℂ)) xs ++ ysR kpU kqU)) PhiG := by
    have h1 := (P4BFD.Scale.cnf_scale _ _ P4BFD.FDA.COmp0decTcv3x1001Ksm_scale.E (P4BFD.FDA.COmp0decTcv3x1001Ksm_scale.hat_raw xs rfl) PhiG).1 hqk
    rw [hy_eq] at h1; exact h1
  have hxsm : ‖P3DCL.QV.x c (-1 : ℂ)‖ < 1 := by
    have hsq : ‖P3DCL.QV.x c (-1 : ℂ)‖ ^ 2 < 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
    nlinarith [norm_nonneg (P3DCL.QV.x c (-1 : ℂ))]
  have hIn : FDIn xs c (-1 : ℂ) v := ⟨rfl, rfl, rfl, Complex.re_add_im _, Complex.re_add_im _, Complex.re_add_im _, hvsq, by linarith, hxsm⟩
  have hr13 : |r13 c - 1| ≤ 1 / 16 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hr23hi : r23 c ≤ 1 / 2 := by linarith
  fin_cases f
  · simp only [Fin.zero_eta, Fin.isValue, Nat.zero_mod, Nat.zero_div, ↓reduceIte, one_mul] at hC
    exact not_cnf_f0 AF NF xs kpU kqU v hIn _ rfl kpu_ne hC hr13 h23 hr23hi hraw
  · simp only [Fin.mk_one, Fin.isValue, Nat.one_mod, Nat.reduceDiv, ↓reduceIte, one_mul, one_ne_zero] at hC
    exact not_cnf_f1 AF NF xs kpU kqU v hIn _ rfl kpu_ne hC hr13 h23 hr23hi hraw
  · simp only [Fin.reduceFinMk, Fin.isValue, Nat.reduceMod, Nat.reduceDiv, ↓reduceIte, neg_one_mul, one_ne_zero] at hC
    exact not_cnf_f2 AF NF xs kpU kqU v hIn _ kqu_eq (neg_ne_zero.mpr kpu_ne) hC hr13 h23 hr23hi hraw
  · simp only [Fin.reduceFinMk, Fin.isValue, Nat.reduceMod, Nat.reduceDiv, ↓reduceIte, neg_one_mul, one_ne_zero] at hC
    exact not_cnf_f3 AF NF xs kpU kqU v hIn _ kqu_eq (neg_ne_zero.mpr kpu_ne) hC hr13 h23 hr23hi hraw

/-- **Layer-A direct exclusion (`H11FD3`, CORE k = 3586, v = 20)** -/
theorem excl_v20 {kp : ℕ → ℕ → ℕ → ℕ → ℂ} (hkp : kp 2 3586 1 1 = RCKITL2.dyC kpU)
    {cz : RCOV2Z.Chart} {zw : ℂ} (AF : AFactsGenZ (-1) (-1) zw cz)
    (NF : RCH2c.NeckFacts (toV2 cz) (r13 (toV2 cz)) (r23 (toV2 cz)))
    (hC : H11FD3.classFDk kp (H11FD.nC1 + H11FD.nC2 + H11FD.nPAu + H11FD.nPNu + 32 * 3586 + 20) (toV2 cz))
    (hmem : H11L2.Box.Mem (H11FD3.tileFD (H11FD.nC1 + H11FD.nC2 + H11FD.nPAu + H11FD.nPNu + 32 * 3586 + 20)) (H11FD.ptC4 (toV2 cz))) : False := by
  rw [H11FD3.classFDk_co kp (by decide) (by decide)] at hC
  change H11L2.Box.Mem (H11FD.tileFD _) _ at hmem
  rw [H11FD.tileFD_co (by decide) (by decide)] at hmem
  have hhd := H11FD2.co_hh_disc hC.1
  obtain ⟨i, -, hfd, -⟩ := hC.1
  have eT : H11FD.vT 20 = 1 := by decide
  have eC : H11FD.vC 20 = 0 := by decide
  have eS : H11FD.vS 20 = 1 := by decide
  have eK : H11FD.vK 20 = 0 := by decide
  have eD : H11FD.vD 20 = 0 := by decide
  have eP : H11FD.vP 20 = 1 := by decide
  rw [eT] at hmem; rw [eC] at hhd; rw [eS, eD, eK, eP, eC] at hfd
  simp only [H11FD.sgnB, H11FD.rep, ↓reduceIte, one_ne_zero] at hfd hhd
  rw [hkp] at hfd
  exact core_excl_aux AF NF ⟨0, by decide⟩ (by simpa using hfd) hhd hC.2 hmem

/-- **Layer-A direct exclusion (`H11FD3`, CORE k = 3586, v = 21)** -/
theorem excl_v21 {kp : ℕ → ℕ → ℕ → ℕ → ℂ} (hkp : kp 2 3586 1 1 = RCKITL2.dyC kpU)
    {cz : RCOV2Z.Chart} {zw : ℂ} (AF : AFactsGenZ (-1) (-1) zw cz)
    (NF : RCH2c.NeckFacts (toV2 cz) (r13 (toV2 cz)) (r23 (toV2 cz)))
    (hC : H11FD3.classFDk kp (H11FD.nC1 + H11FD.nC2 + H11FD.nPAu + H11FD.nPNu + 32 * 3586 + 21) (toV2 cz))
    (hmem : H11L2.Box.Mem (H11FD3.tileFD (H11FD.nC1 + H11FD.nC2 + H11FD.nPAu + H11FD.nPNu + 32 * 3586 + 21)) (H11FD.ptC4 (toV2 cz))) : False := by
  rw [H11FD3.classFDk_co kp (by decide) (by decide)] at hC
  change H11L2.Box.Mem (H11FD.tileFD _) _ at hmem
  rw [H11FD.tileFD_co (by decide) (by decide)] at hmem
  have hhd := H11FD2.co_hh_disc hC.1
  obtain ⟨i, -, hfd, -⟩ := hC.1
  have eT : H11FD.vT 21 = 1 := by decide
  have eC : H11FD.vC 21 = 0 := by decide
  have eS : H11FD.vS 21 = 1 := by decide
  have eK : H11FD.vK 21 = 0 := by decide
  have eD : H11FD.vD 21 = 1 := by decide
  have eP : H11FD.vP 21 = 1 := by decide
  rw [eT] at hmem; rw [eC] at hhd; rw [eS, eD, eK, eP, eC] at hfd
  simp only [H11FD.sgnB, H11FD.rep, ↓reduceIte, one_ne_zero] at hfd hhd
  rw [hkp] at hfd
  exact core_excl_aux AF NF ⟨1, by decide⟩ (by simpa using hfd) hhd hC.2 hmem

/-- **Layer-A direct exclusion (`H11FD3`, CORE k = 3586, v = 22)** -/
theorem excl_v22 {kp : ℕ → ℕ → ℕ → ℕ → ℂ} (hkp : kp 2 3586 1 1 = RCKITL2.dyC kpU)
    {cz : RCOV2Z.Chart} {zw : ℂ} (AF : AFactsGenZ (-1) (-1) zw cz)
    (NF : RCH2c.NeckFacts (toV2 cz) (r13 (toV2 cz)) (r23 (toV2 cz)))
    (hC : H11FD3.classFDk kp (H11FD.nC1 + H11FD.nC2 + H11FD.nPAu + H11FD.nPNu + 32 * 3586 + 22) (toV2 cz))
    (hmem : H11L2.Box.Mem (H11FD3.tileFD (H11FD.nC1 + H11FD.nC2 + H11FD.nPAu + H11FD.nPNu + 32 * 3586 + 22)) (H11FD.ptC4 (toV2 cz))) : False := by
  rw [H11FD3.classFDk_co kp (by decide) (by decide)] at hC
  change H11L2.Box.Mem (H11FD.tileFD _) _ at hmem
  rw [H11FD.tileFD_co (by decide) (by decide)] at hmem
  have hhd := H11FD2.co_hh_disc hC.1
  obtain ⟨i, -, hfd, -⟩ := hC.1
  have eT : H11FD.vT 22 = 1 := by decide
  have eC : H11FD.vC 22 = 0 := by decide
  have eS : H11FD.vS 22 = 1 := by decide
  have eK : H11FD.vK 22 = 1 := by decide
  have eD : H11FD.vD 22 = 0 := by decide
  have eP : H11FD.vP 22 = 1 := by decide
  rw [eT] at hmem; rw [eC] at hhd; rw [eS, eD, eK, eP, eC] at hfd
  simp only [H11FD.sgnB, H11FD.rep, ↓reduceIte, one_ne_zero] at hfd hhd
  rw [hkp] at hfd
  exact core_excl_aux AF NF ⟨2, by decide⟩ (by simpa using hfd) hhd hC.2 hmem

/-- **Layer-A direct exclusion (`H11FD3`, CORE k = 3586, v = 23)** -/
theorem excl_v23 {kp : ℕ → ℕ → ℕ → ℕ → ℂ} (hkp : kp 2 3586 1 1 = RCKITL2.dyC kpU)
    {cz : RCOV2Z.Chart} {zw : ℂ} (AF : AFactsGenZ (-1) (-1) zw cz)
    (NF : RCH2c.NeckFacts (toV2 cz) (r13 (toV2 cz)) (r23 (toV2 cz)))
    (hC : H11FD3.classFDk kp (H11FD.nC1 + H11FD.nC2 + H11FD.nPAu + H11FD.nPNu + 32 * 3586 + 23) (toV2 cz))
    (hmem : H11L2.Box.Mem (H11FD3.tileFD (H11FD.nC1 + H11FD.nC2 + H11FD.nPAu + H11FD.nPNu + 32 * 3586 + 23)) (H11FD.ptC4 (toV2 cz))) : False := by
  rw [H11FD3.classFDk_co kp (by decide) (by decide)] at hC
  change H11L2.Box.Mem (H11FD.tileFD _) _ at hmem
  rw [H11FD.tileFD_co (by decide) (by decide)] at hmem
  have hhd := H11FD2.co_hh_disc hC.1
  obtain ⟨i, -, hfd, -⟩ := hC.1
  have eT : H11FD.vT 23 = 1 := by decide
  have eC : H11FD.vC 23 = 0 := by decide
  have eS : H11FD.vS 23 = 1 := by decide
  have eK : H11FD.vK 23 = 1 := by decide
  have eD : H11FD.vD 23 = 1 := by decide
  have eP : H11FD.vP 23 = 1 := by decide
  rw [eT] at hmem; rw [eC] at hhd; rw [eS, eD, eK, eP, eC] at hfd
  simp only [H11FD.sgnB, H11FD.rep, ↓reduceIte, one_ne_zero] at hfd hhd
  rw [hkp] at hfd
  exact core_excl_aux AF NF ⟨3, by decide⟩ (by simpa using hfd) hhd hC.2 hmem

end

end P4BFD.FDA.COmp0decExcl_cv3x1001KsmV2

#print axioms P4BFD.FDA.COmp0decExcl_cv3x1001KsmV2.excl_v20
#print axioms P4BFD.FDA.COmp0decExcl_cv3x1001KsmV2.excl_v21
#print axioms P4BFD.FDA.COmp0decExcl_cv3x1001KsmV2.excl_v22
#print axioms P4BFD.FDA.COmp0decExcl_cv3x1001KsmV2.excl_v23

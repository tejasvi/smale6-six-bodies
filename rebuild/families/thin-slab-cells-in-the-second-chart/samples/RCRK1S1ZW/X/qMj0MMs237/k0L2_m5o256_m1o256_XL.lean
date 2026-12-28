import RCRK1S1ZW.X.qMj0MMs237.k0L2_m5o256_m1o256_S2X
import TMStage1.G1Gf0c74e82
import TMStage1.G2GXd2b18bba
import RCRK1S1R3.A1qMj0MMs237
import RCRK1S7.PtZV2
import RCRK1S1R3.BoxBoundsV1
import RCRK1S1R3.BoxCoordV1
import RCRK1S1H1.R3CellV1
import RCRK1S1H1.StageV1
import RCRK1S1H1.StageV2
import RCRK1S1H1.StageV3

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! # RCRK1S1ZW.X.qMj0MMs237.k0L2_m5o256_m1o256_XL (tmStage1, emit_xleaf_v1): LEAF of the p35 exclusion quarter qMj0MMs237_k0_L2_-5/256_-1/256 (verdict RE-): the certified P35 rectangle
`RP` misses the positive real axis (`exclOK`), the box `inBox` and `quarter : False` at every binder point of the quarter. -/

namespace RCRK1S1ZW.X.qMj0MMs237.k0L2_m5o256_m1o256_XL
open C116L.E3 C133R2 TM2L RCRK1S1 TMStage1

noncomputable section

def RP : RCRK1S1ZW.ZRect := ⟨13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946393970133636191, 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946431697601188804, 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946405633268456897, 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946447735053531738⟩

theorem okP : RCRK1S1ZW.X.exclOK RP = true := by decide +kernel

theorem shp1 : RCRK1S1H1.shapeNZ TMStage1.G1Gf0c74e82.DEN RCRK1S1ZW.X.qMj0MMs237.k0L2_m5o256_m1o256_S1.ents = true := by decide +kernel

theorem hpre : RCRK1S1ZW.X.qMj0MMs237.k0L2_m5o256_m1o256_S1.pre.all RCRK1S1R3.TOp.isCst = true := by decide +kernel

/-- the permuted S1 box of the cell holds the stage-1 inputs at the chart point -/
theorem inBox (c : RCOEZ.Chart) (hb : RCKIT.MRE.MRBaseE (RCKIT.EZ.toE c))
    (hthin : |RCKIT.MRE.r23 (RCKIT.EZ.toE c) - 1 - RCKIT.MRE.r13 (RCKIT.EZ.toE c)| < ‖(RCKIT.EZ.toE c).sg ^ 2 * (RCKIT.EZ.toE c).xi3‖ ^ 2)
    (hA1 : InBox RCRK1S1R3.A1qMj0MMs237.bcsA1 RCRK1S1R3.A1qMj0MMs237.bhsA1 (RCRK1S1H1.R3A1.cpIn (RCKIT.EZ.toE c) (⟨(-1 / 64 : ℝ), (-1 / 64 : ℝ)⟩ : ℂ) (((1 / 64 : ℝ) : ℝ) : ℂ)))
    (htau : ‖(RCKIT.EZ.toE c).tau - (⟨(418023694695 / 549755813888 : ℝ), (17056013303 / 68719476736 : ℝ)⟩ : ℂ)‖ ≤ (53560189 / 536870912 : ℝ)) (hw : ‖(RCKIT.EZ.toE c).d25 / (RCKIT.EZ.toE c).d35 - (-Complex.I)‖ ≤ 67 / 5000)
    (hcell : |(RCKIT.EZ.toE c).sg.re - (-5 / 256 : ℝ)| ≤ (1 / 256 : ℝ) ∧ |(RCKIT.EZ.toE c).sg.im - (-1 / 256 : ℝ)| ≤ (1 / 256 : ℝ))
    (hr : (8 : ℝ) ≤ RCKIT.MRE.r13 (RCKIT.EZ.toE c) ∧ RCKIT.MRE.r13 (RCKIT.EZ.toE c) ≤ (33 / 4 : ℝ)) :
    InBox RCRK1S1ZW.X.qMj0MMs237.k0L2_m5o256_m1o256_S1.bcs RCRK1S1ZW.X.qMj0MMs237.k0L2_m5o256_m1o256_S1.bhs (TMStage1.G1Gf0c74e82.cpInZ (RCKIT.EZ.toE c) (⟨(-5 / 256 : ℝ), (-1 / 256 : ℝ)⟩ : ℂ) (((1 / 256 : ℝ) : ℝ) : ℂ)) := by
  have hS1 : (RCRK1S1R3.cvals RCRK1S1R3.A1qMj0MMs237.csA1).getD 2 0 = (⟨(-1 / 64 : ℝ), (-1 / 64 : ℝ)⟩ : ℂ) := by
    rw [RCRK1S1H1.cvals_getD]; exact RCRK1S1H1.cv_mk _ _ _ _ (by norm_num) (by norm_num)
  have hH1 : (RCRK1S1R3.cvals RCRK1S1R3.A1qMj0MMs237.csA1).getD 3 0 = (((1 / 64 : ℝ) : ℝ) : ℂ) := by
    rw [RCRK1S1H1.cvals_getD]; exact RCRK1S1H1.cv_re _ _ (by norm_num)
  have hh1 : (((1 / 64 : ℝ) : ℝ) : ℂ) ≠ 0 := by norm_num
  have hall1 : RCRK1S1R3.A1qMj0MMs237.csA1.all RCRK1S1R3.TOp.isCst = true := by decide +kernel
  have hlen1 : RCRK1S1R3.A1qMj0MMs237.csA1.length = 4 := by decide +kernel
  have hnz1 : RCRK1S1H1.shapeNZ RCRK1S1H1.R3A1.DEN RCRK1S1R3.A1qMj0MMs237.LA1 = true := by decide +kernel
  have qX := RCRK1S1H1.R3A1.rect_X3_1 RCRK1S1R3.A1qMj0MMs237.csA1 RCRK1S1R3.A1qMj0MMs237.bcsA1 RCRK1S1R3.A1qMj0MMs237.bhsA1 RCRK1S1R3.A1qMj0MMs237.LA1 hall1 hlen1 RCRK1S1R3.A1qMj0MMs237.certA1 hnz1 (RCKIT.EZ.toE c) hb (⟨(-1 / 64 : ℝ), (-1 / 64 : ℝ)⟩ : ℂ) (((1 / 64 : ℝ) : ℝ) : ℂ) hh1 hS1 hH1 hA1
    (RCRK1S1R3.A1qMj0MMs237.LA1.getD 7 (⟨0, 0, 0, 0, 0⟩ : RCRK1S1.EncE)) (RCRK1S1H1.getD_mem' _ _ _ (by decide +kernel)) (by decide +kernel)
  have qD := RCRK1S1H1.R3A1.rect_d35_1 RCRK1S1R3.A1qMj0MMs237.csA1 RCRK1S1R3.A1qMj0MMs237.bcsA1 RCRK1S1R3.A1qMj0MMs237.bhsA1 RCRK1S1R3.A1qMj0MMs237.LA1 hall1 hlen1 RCRK1S1R3.A1qMj0MMs237.certA1 hnz1 (RCKIT.EZ.toE c) hb (⟨(-1 / 64 : ℝ), (-1 / 64 : ℝ)⟩ : ℂ) (((1 / 64 : ℝ) : ℝ) : ℂ) hh1 hS1 hH1 hA1
    (RCRK1S1R3.A1qMj0MMs237.LA1.getD 8 (⟨0, 0, 0, 0, 0⟩ : RCRK1S1.EncE)) (RCRK1S1H1.getD_mem' _ _ _ (by decide +kernel)) (by decide +kernel)
  have qx2 := RCRK1S1H1.R3A1.rect_x2 RCRK1S1R3.A1qMj0MMs237.csA1 RCRK1S1R3.A1qMj0MMs237.bcsA1 RCRK1S1R3.A1qMj0MMs237.bhsA1 RCRK1S1R3.A1qMj0MMs237.LA1 hall1 hlen1 RCRK1S1R3.A1qMj0MMs237.certA1 hnz1 (RCKIT.EZ.toE c) hb (⟨(-1 / 64 : ℝ), (-1 / 64 : ℝ)⟩ : ℂ) (((1 / 64 : ℝ) : ℝ) : ℂ) hh1 hS1 hH1 hA1
    (RCRK1S1R3.A1qMj0MMs237.LA1.getD 10 (⟨0, 0, 0, 0, 0⟩ : RCRK1S1.EncE)) (RCRK1S1H1.getD_mem' _ _ _ (by decide +kernel)) (by decide +kernel)
  have qy2 := RCRK1S1H1.R3A1.rect_y2n RCRK1S1R3.A1qMj0MMs237.csA1 RCRK1S1R3.A1qMj0MMs237.bcsA1 RCRK1S1R3.A1qMj0MMs237.bhsA1 RCRK1S1R3.A1qMj0MMs237.LA1 hall1 hlen1 RCRK1S1R3.A1qMj0MMs237.certA1 hnz1 (RCKIT.EZ.toE c) hb (⟨(-1 / 64 : ℝ), (-1 / 64 : ℝ)⟩ : ℂ) (((1 / 64 : ℝ) : ℝ) : ℂ) hh1 hS1 hH1 hA1
    (RCRK1S1R3.A1qMj0MMs237.LA1.getD 11 (⟨0, 0, 0, 0, 0⟩ : RCRK1S1.EncE)) (RCRK1S1H1.getD_mem' _ _ _ (by decide +kernel)) (by decide +kernel)
  have hE := RCRK1S1R3.e_bounds (sg := (RCKIT.EZ.toE c).sg) (sgc := (⟨(-5 / 256 : ℝ), (-1 / 256 : ℝ)⟩ : ℂ)) (hsg := (1 / 256 : ℝ)) (by norm_num)
    (by simpa using hcell.1) (by simpa using hcell.2)
  have hQ := RCRK1S1R3.q_bounds hE.1 hE.2
  have hs13 : (1125899906842623 / 562949953421312 : ℝ) ≤ RCRK1S1H1.R3A1.s13 (RCKIT.EZ.toE c) ∧ RCRK1S1H1.R3A1.s13 (RCKIT.EZ.toE c) ≤ (1137507940686803 / 562949953421312 : ℝ) := by
    unfold RCRK1S1H1.R3A1.s13; rw [RCRK1S1R3.s13_eq]
    exact RCRK1S1R3.cbrt_mem hr.1 hr.2 (by norm_num) (by norm_num) (by norm_num) (by linarith [hr.1])
  have hw2 := RCRK1S1R3.disc_box hw
  have ht2 := RCRK1S1R3.disc_box htau
  have z0 : |RCRK1S1H1.R3A1.s13 (RCKIT.EZ.toE c) - val 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946607030107822928199680| ≤ (190186026503045121 : ℝ) / 2 ^ 64 :=
    RCRK1S1R3.box_coord (RCRK1S1R3.abs_sub_mid hs13.1 hs13.2) (by norm_num [C116L.E3.val, C116L.E3.B])
  have z1 : |(((RCKIT.EZ.toE c).sg - (⟨(-5 / 256 : ℝ), (-1 / 256 : ℝ)⟩ : ℂ)) / (((1 / 256 : ℝ) : ℝ) : ℂ)).re - val 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096| ≤ (18446744073709551617 : ℝ) / 2 ^ 64 :=
    RCRK1S1R3.box_coord (m := 0) (r := 1) (by rw [sub_zero]; exact hE.1) (by norm_num [C116L.E3.val, C116L.E3.B])
  have z2 : |(((RCKIT.EZ.toE c).sg - (⟨(-5 / 256 : ℝ), (-1 / 256 : ℝ)⟩ : ℂ)) / (((1 / 256 : ℝ) : ℝ) : ℂ)).im - val 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096| ≤ (18446744073709551617 : ℝ) / 2 ^ 64 :=
    RCRK1S1R3.box_coord (m := 0) (r := 1) (by rw [sub_zero]; exact hE.2) (by norm_num [C116L.E3.val, C116L.E3.B])
  have z3 : |((((RCKIT.EZ.toE c).sg - (⟨(-5 / 256 : ℝ), (-1 / 256 : ℝ)⟩ : ℂ)) / (((1 / 256 : ℝ) : ℝ) : ℂ)) ^ 2).re - val 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096| ≤ (18446744073709551617 : ℝ) / 2 ^ 64 :=
    RCRK1S1R3.box_coord (m := 0) (r := 1) (by rw [sub_zero]; exact hQ.1) (by norm_num [C116L.E3.val, C116L.E3.B])
  have z4 : |((((RCKIT.EZ.toE c).sg - (⟨(-5 / 256 : ℝ), (-1 / 256 : ℝ)⟩ : ℂ)) / (((1 / 256 : ℝ) : ℝ) : ℂ)) ^ 2).im - val 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096| ≤ (36893488147419103233 : ℝ) / 2 ^ 64 :=
    RCRK1S1R3.box_coord (m := 0) (r := 2) (by rw [sub_zero]; exact hQ.2) (by norm_num [C116L.E3.val, C116L.E3.B])
  have y5 := RCRK1S1H1.coord_of_norm (RCRK1S1H1.d12c_coord (cN := 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096) (hN := 6161283641940065688) (dx := 36890986252516540083) (dy := 0) (dx' := 8781320080754275919) (dy' := 17030336902805901066)
    (ac := 0) hb.fd12 qx2 qy2 (by decide +kernel))
  have y6 := RCRK1S1H1.coord_of_norm (RCRK1S1H1.d12c_coord (cN := 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096) (hN := 6161283641940065688) (dx := 36890986252516540083) (dy := 0) (dx' := 8781320080754275919) (dy' := 17030336902805901066)
    (ac := 0) hb.fd12 qx2 qy2 (by decide +kernel))
  have y7 := RCRK1S1H1.del_coord (dl := RCKIT.MRE.r23 (RCKIT.EZ.toE c) - 1 - RCKIT.MRE.r13 (RCKIT.EZ.toE c)) (X3 := RCKIT.MRE.X3 (RCKIT.EZ.toE c)) (sg := (RCKIT.EZ.toE c).sg) (xi3 := (RCKIT.EZ.toE c).xi3)
    (cN := 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096) (hN := 213612788253084) (dx := 33847122754445504) (dy := 28925964120234517) (ac := 0) rfl hthin qX (by decide +kernel)
  have y8 := RCRK1S1H1.inBox2_of_inRect (cr := 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946588400317762833282193) (hr := 26707082636799024) (ci := 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569942573107559093262) (hi := 25065422673243685) qX
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have y12 := RCRK1S1H1.inBox2_of_inRect (cr := 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946584952147015406406550) (hr := 384170717947795757) (ci := 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946560538786815697186446) (hi := 371278591220584986) qD
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have z10 := RCRK1S1R3.box_coord (c := 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096) (h := 247186370587707993) (m := ((-Complex.I)).re) (r := (67 / 5000 : ℝ)) hw2.1 (by norm_num [C116L.E3.val, C116L.E3.B])
  have z11 := RCRK1S1R3.box_coord (c := 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946551499689575296532480) (h := 247186370587707993) (m := ((-Complex.I)).im) (r := (67 / 5000 : ℝ)) hw2.2 (by norm_num [C116L.E3.val, C116L.E3.B])
  have z14 := RCRK1S1R3.box_coord (c := 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946583972981287038222336) (h := 1840314080980631553) (m := (418023694695 / 549755813888 : ℝ)) (r := (53560189 / 536870912 : ℝ)) ht2.1 (by norm_num [C116L.E3.val, C116L.E3.B])
  have z15 := RCRK1S1R3.box_coord (c := 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946574524872357538955264) (h := 1840314080980631553) (m := (17056013303 / 68719476736 : ℝ)) (r := (53560189 / 536870912 : ℝ)) ht2.2 (by norm_num [C116L.E3.val, C116L.E3.B])
  exact ⟨z0, z1, z2, z3, z4, y5.1, y6.2, y7, y8.1, y8.2, z10, z11, y12.1, y12.2, z14, z15, trivial⟩

/-- **the quarter is empty**: no binder point (any zeta) lies in it -/
theorem quarter (c : RCOEZ.Chart) (σ : ℝ) {zw : ℂ} (P : RCRK1S7.ZW.PtZB zw σ c)
    (hA1 : InBox RCRK1S1R3.A1qMj0MMs237.bcsA1 RCRK1S1R3.A1qMj0MMs237.bhsA1 (RCRK1S1H1.R3A1.cpIn (RCKIT.EZ.toE c) (⟨(-1 / 64 : ℝ), (-1 / 64 : ℝ)⟩ : ℂ) (((1 / 64 : ℝ) : ℝ) : ℂ)))
    (htau : ‖(RCKIT.EZ.toE c).tau - (⟨(418023694695 / 549755813888 : ℝ), (17056013303 / 68719476736 : ℝ)⟩ : ℂ)‖ ≤ (53560189 / 536870912 : ℝ)) (hw : ‖(RCKIT.EZ.toE c).d25 / (RCKIT.EZ.toE c).d35 - (-Complex.I)‖ ≤ 67 / 5000)
    (hcell : |(RCKIT.EZ.toE c).sg.re - (-5 / 256 : ℝ)| ≤ (1 / 256 : ℝ) ∧ |(RCKIT.EZ.toE c).sg.im - (-1 / 256 : ℝ)| ≤ (1 / 256 : ℝ))
    (hr : (8 : ℝ) ≤ RCKIT.MRE.r13 (RCKIT.EZ.toE c) ∧ RCKIT.MRE.r13 (RCKIT.EZ.toE c) ≤ (33 / 4 : ℝ)) : False := by
  have hbox := inBox c P.mr P.thin hA1 htau hw hcell hr
  obtain ⟨h1, h2⟩ := RCRK1S1ZW.X.qMj0MMs237.k0L2_m5o256_m1o256_S2X.staged _ hbox
  have hS : (RCRK1S1R3.cvals RCRK1S1ZW.X.qMj0MMs237.k0L2_m5o256_m1o256_S1.pre).getD 3 0 = (⟨(-5 / 256 : ℝ), (-1 / 256 : ℝ)⟩ : ℂ) := by
    rw [RCRK1S1H1.cvals_getD]; exact RCRK1S1H1.cv_mk _ _ _ _ (by norm_num) (by norm_num)
  have hH : (RCRK1S1R3.cvals RCRK1S1ZW.X.qMj0MMs237.k0L2_m5o256_m1o256_S1.pre).getD 4 0 = (((1 / 256 : ℝ) : ℝ) : ℂ) := by
    rw [RCRK1S1H1.cvals_getD]; exact RCRK1S1H1.cv_re _ _ (by norm_num)
  have hc : (RCRK1S1R3.cvals RCRK1S1ZW.X.qMj0MMs237.k0L2_m5o256_m1o256_S1.pre).length = 5 := by
    unfold RCRK1S1R3.cvals; rw [List.length_map]; rfl
  have hn1 := TMStage1.G1Gf0c74e82.nz_of_ents RCRK1S1ZW.X.qMj0MMs237.k0L2_m5o256_m1o256_S1.pre hpre RCRK1S1ZW.X.qMj0MMs237.k0L2_m5o256_m1o256_S1.ents shp1 _ h1
  have hg := TMStage1.G1Gf0c74e82.glue1 (RCKIT.EZ.toE c) P.mr (⟨(-5 / 256 : ℝ), (-1 / 256 : ℝ)⟩ : ℂ) (((1 / 256 : ℝ) : ℝ) : ℂ) (by norm_num) _ hc hS hH hn1
  have e1 : ∀ k, (den (RCRK1S1ZW.X.qMj0MMs237.k0L2_m5o256_m1o256_S1.pre ++ TMStage1.ZW8R4Qf0c74e82.body1) (List.map (fun x : ℝ => (x : ℂ)) (TMStage1.G1Gf0c74e82.cpInZ (RCKIT.EZ.toE c) (⟨(-5 / 256 : ℝ), (-1 / 256 : ℝ)⟩ : ℂ) (((1 / 256 : ℝ) : ℝ) : ℂ)))).getD k 0 =
      TMStage1.G1Sf0c74e82.R (TMStage1.G1Gf0c74e82.cpInZ (RCKIT.EZ.toE c) (⟨(-5 / 256 : ℝ), (-1 / 256 : ℝ)⟩ : ℂ) (((1 / 256 : ℝ) : ℝ) : ℂ)) (RCRK1S1R3.cvals RCRK1S1ZW.X.qMj0MMs237.k0L2_m5o256_m1o256_S1.pre) k := fun k => TMStage1.G1Gf0c74e82.regs_of_prefix RCRK1S1ZW.X.qMj0MMs237.k0L2_m5o256_m1o256_S1.pre hpre _ k
  have hv : TMStage1.ZW8R4Qf0c74e82.outs1.map (fun k => (den (RCRK1S1ZW.X.qMj0MMs237.k0L2_m5o256_m1o256_S1.pre ++ TMStage1.ZW8R4Qf0c74e82.body1) (List.map (fun x : ℝ => (x : ℂ)) (TMStage1.G1Gf0c74e82.cpInZ (RCKIT.EZ.toE c) (⟨(-5 / 256 : ℝ), (-1 / 256 : ℝ)⟩ : ℂ) (((1 / 256 : ℝ) : ℝ) : ℂ)))).getD k 0) =
      TMStage1.G2GXd2b18bba.vinZ c := by
    simp only [e1]
    exact hg.trans rfl
  rw [hv] at h2
  have hm := TMStage1.G2GXd2b18bba.p35_mem c P.gz RCRK1S1ZW.X.qMj0MMs237.k0L2_m5o256_m1o256_S2X.ents h2 (RCRK1S1ZW.X.qMj0MMs237.k0L2_m5o256_m1o256_S2X.ents.getD 0 (⟨0, 0, 0, 0, 0⟩ : RCRK1S1.EncE)) (RCRK1S1H1.getD_mem' _ _ _ (by decide +kernel)) (by decide +kernel)
  exact RCRK1S1ZW.X.excl_of_binder P.gz RP okP hm

end

end RCRK1S1ZW.X.qMj0MMs237.k0L2_m5o256_m1o256_XL

#print axioms RCRK1S1ZW.X.qMj0MMs237.k0L2_m5o256_m1o256_XL.quarter

import GKM.a0_s11_st1.P10
import GKM.a0_s11_st1.P11
import GKM.a0_s11_st1.P12
import GKM.a0_s11_st1.P13
import GKM.a0_s11_st1.P14
import GKM.a0_s11_st1.P9
import GKM.a0_s11_st2.J0
import GKM.a0_s11_st2.P30
import GKM.a0_s11_st2.P31
import GKM.a0_s11_st2.P32
import GKM.a0_s11_st2.P33
import GKM.a0_s11_st2.P34
import GKM.a0_s11_st2.P35
import GKM.a0_s11_st2.P36
import GKM.a0_s11_st3.P46
import GKM.a0_s11_st3.P47
import GKM.a0_s11_st3.P48
import GKM.a0_s11_st3.P49
import GKM.a0_s11_st3.P50
import GKM.a0_s11_st3.P51
import GKM.a0_s11_st3.P52
import GKM.a0_s11_st3.P53
import GKM.a0_s11_st3.P54
import GKM.a0_s11_st3.P55
import GKM.a0_s11_st3.P56
import GKM.a0_s11_st3.P57
import GKM.a0_s11_st3.P58
import GKM.a0_s11_st3.P59
import GKM.a0_s11_st3.P60
import GKM.a0_s11_st3.P61
import GKM.a0_s11_st3.P62
import GKM.a0_s11_st3.P63
import GKM.a0_s11_stq0.Q44
import GKM.a0_s11_stq1.Q33
import GKM.a0_s11_stq1.Q37
import GKM.a0_s11_stq2.Q103
import GKM.a0_s11_stq2.Q107
import GKM.a0_s11_stq2.Q93
import GKM.a0_s11_stq2.Q97
import GKM.a0_s11_stq2.Q99
import HFN.L2_a0_s11_44_001_001_011.J
import HFN.L2_a0_s11_44_001_001_111.J
import HFN.L2_a0_s11_44_001_101_011.J
import HFN.L2_a0_s11_44_001_111_001.J
import HFN.L2_a0_s11_44_001_111_101.J
import HFN.L2_a0_s11_44_101_011_001.J
import HFN.L2_a0_s11_44_101_011_101.J
import HFN.L2_a0_s11_44_101_111_001.J
import HFN.L2_a0_s11_44_101_111_101.J
import HFN.L2_a0_s11_44_101_111_111.J


set_option autoImplicit false
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-! GKM.a0_s11_stnq0.R44 (ssgc2esc1b, grp/py/mergeR_v1.py, 2026-12-24; input 3, hD): pair certificate number 44 of a0_s11, killed through finer certificates on the parts of its box, 8 nodes of its tree in one module: inclusions from the modules Q, kills of the parts. -/

namespace GKM.a0_s11_stnq0.R44.q2R93

open HDP1.KL2 GKF MixTM5 MixTMKits5 FLW494 WDL1 HA1.GK HA1.GK.TM2 GKN

noncomputable def c93_pc : List Int := GKM.a0_s11_stq2.Q93.c93_pc
noncomputable def c93_h : List Int := GKM.a0_s11_stq2.Q93.c93_h
noncomputable def c93_rR : List Nat := GKM.a0_s11_stq2.Q93.c93_rR
noncomputable def c93_rI : List Nat := GKM.a0_s11_stq2.Q93.c93_rI
noncomputable def c93_X : List MixTM5.CT := GKM.a0_s11_stq2.Q93.c93_X
theorem c93 (T : C143L1.LBox) (Rg : ℝ → ℝ → ℝ → Prop) : HD45.FGZ.certSetF K8 K4 K6 c93_pc c93_h c93_rR c93_rI c93_X T Rg ⊆ HDFIN.KW .one ∧ K03HG.Cover.negSet (HD45.FGZ.certSetF K8 K4 K6 c93_pc c93_h c93_rR c93_rI c93_X T Rg) ⊆ HDFIN.KW .one := by
  refine GKN.RF.kill_of_ref _ _ GKM.a0_s11_stq2.Q93.Sb _ (GKM.a0_s11_stq2.Q93.r93 T Rg) ?_
  intro s hs
  simp only [GKM.a0_s11_stq2.Q93.Sb, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact GKM.a0_s11_st3.P46.c196 T Rg
  · exact GKM.a0_s11_st3.P46.c197 T Rg
  · exact GKM.a0_s11_st3.P47.c198 T Rg
  · exact HFN.L2_a0_s11_44_001_001_011.c0 T Rg
  · exact GKM.a0_s11_st3.P48.c200 T Rg
  · exact GKM.a0_s11_st3.P48.c201 T Rg
  · exact GKM.a0_s11_st3.P49.c202 T Rg
  · exact HFN.L2_a0_s11_44_001_001_111.c0 T Rg

end GKM.a0_s11_stnq0.R44.q2R93

namespace GKM.a0_s11_stnq0.R44.q2R97

open HDP1.KL2 GKF MixTM5 MixTMKits5 FLW494 WDL1 HA1.GK HA1.GK.TM2 GKN

noncomputable def c97_pc : List Int := GKM.a0_s11_stq2.Q97.c97_pc
noncomputable def c97_h : List Int := GKM.a0_s11_stq2.Q97.c97_h
noncomputable def c97_rR : List Nat := GKM.a0_s11_stq2.Q97.c97_rR
noncomputable def c97_rI : List Nat := GKM.a0_s11_stq2.Q97.c97_rI
noncomputable def c97_X : List MixTM5.CT := GKM.a0_s11_stq2.Q97.c97_X
theorem c97 (T : C143L1.LBox) (Rg : ℝ → ℝ → ℝ → Prop) : HD45.FGZ.certSetF K8 K4 K6 c97_pc c97_h c97_rR c97_rI c97_X T Rg ⊆ HDFIN.KW .one ∧ K03HG.Cover.negSet (HD45.FGZ.certSetF K8 K4 K6 c97_pc c97_h c97_rR c97_rI c97_X T Rg) ⊆ HDFIN.KW .one := by
  refine GKN.RF.kill_of_ref _ _ GKM.a0_s11_stq2.Q97.Sb _ (GKM.a0_s11_stq2.Q97.r97 T Rg) ?_
  intro s hs
  simp only [GKM.a0_s11_stq2.Q97.Sb, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact GKM.a0_s11_st3.P50.c204 T Rg
  · exact GKM.a0_s11_st3.P50.c205 T Rg
  · exact GKM.a0_s11_st3.P50.c206 T Rg
  · exact HFN.L2_a0_s11_44_001_101_011.c0 T Rg
  · exact GKM.a0_s11_st3.P50.c208 T Rg
  · exact GKM.a0_s11_st3.P50.c209 T Rg
  · exact GKM.a0_s11_st3.P50.c210 T Rg
  · exact GKM.a0_s11_st3.P50.c211 T Rg

end GKM.a0_s11_stnq0.R44.q2R97

namespace GKM.a0_s11_stnq0.R44.q2R99

open HDP1.KL2 GKF MixTM5 MixTMKits5 FLW494 WDL1 HA1.GK HA1.GK.TM2 GKN

noncomputable def c99_pc : List Int := GKM.a0_s11_stq2.Q99.c99_pc
noncomputable def c99_h : List Int := GKM.a0_s11_stq2.Q99.c99_h
noncomputable def c99_rR : List Nat := GKM.a0_s11_stq2.Q99.c99_rR
noncomputable def c99_rI : List Nat := GKM.a0_s11_stq2.Q99.c99_rI
noncomputable def c99_X : List MixTM5.CT := GKM.a0_s11_stq2.Q99.c99_X
theorem c99 (T : C143L1.LBox) (Rg : ℝ → ℝ → ℝ → Prop) : HD45.FGZ.certSetF K8 K4 K6 c99_pc c99_h c99_rR c99_rI c99_X T Rg ⊆ HDFIN.KW .one ∧ K03HG.Cover.negSet (HD45.FGZ.certSetF K8 K4 K6 c99_pc c99_h c99_rR c99_rI c99_X T Rg) ⊆ HDFIN.KW .one := by
  refine GKN.RF.kill_of_ref _ _ GKM.a0_s11_stq2.Q99.Sb _ (GKM.a0_s11_stq2.Q99.r99 T Rg) ?_
  intro s hs
  simp only [GKM.a0_s11_stq2.Q99.Sb, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact GKM.a0_s11_st3.P51.c212 T Rg
  · exact HFN.L2_a0_s11_44_001_111_001.c0 T Rg
  · exact GKM.a0_s11_st3.P52.c214 T Rg
  · exact GKM.a0_s11_st3.P52.c215 T Rg
  · exact GKM.a0_s11_st3.P53.c216 T Rg
  · exact HFN.L2_a0_s11_44_001_111_101.c0 T Rg
  · exact GKM.a0_s11_st3.P54.c218 T Rg
  · exact GKM.a0_s11_st3.P54.c219 T Rg

end GKM.a0_s11_stnq0.R44.q2R99

namespace GKM.a0_s11_stnq0.R44.q1R33

open HDP1.KL2 GKF MixTM5 MixTMKits5 FLW494 WDL1 HA1.GK HA1.GK.TM2 GKN

noncomputable def c33_pc : List Int := GKM.a0_s11_stq1.Q33.c33_pc
noncomputable def c33_h : List Int := GKM.a0_s11_stq1.Q33.c33_h
noncomputable def c33_rR : List Nat := GKM.a0_s11_stq1.Q33.c33_rR
noncomputable def c33_rI : List Nat := GKM.a0_s11_stq1.Q33.c33_rI
noncomputable def c33_X : List MixTM5.CT := GKM.a0_s11_stq1.Q33.c33_X
theorem c33 (T : C143L1.LBox) (Rg : ℝ → ℝ → ℝ → Prop) : HD45.FGZ.certSetF K8 K4 K6 c33_pc c33_h c33_rR c33_rI c33_X T Rg ⊆ HDFIN.KW .one ∧ K03HG.Cover.negSet (HD45.FGZ.certSetF K8 K4 K6 c33_pc c33_h c33_rR c33_rI c33_X T Rg) ⊆ HDFIN.KW .one := by
  refine GKN.RF.kill_of_ref _ _ GKM.a0_s11_stq1.Q33.Sb _ (GKM.a0_s11_stq1.Q33.r33 T Rg) ?_
  intro s hs
  simp only [GKM.a0_s11_stq1.Q33.Sb, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact GKM.a0_s11_st2.P30.c92 T Rg
  · exact GKM.a0_s11_stnq0.R44.q2R93.c93 T Rg
  · exact GKM.a0_s11_st2.P31.c94 T Rg
  · exact GKM.a0_s11_st2.J0.c95 T Rg
  · exact GKM.a0_s11_st2.P31.c96 T Rg
  · exact GKM.a0_s11_stnq0.R44.q2R97.c97 T Rg
  · exact GKM.a0_s11_st2.P32.c98 T Rg
  · exact GKM.a0_s11_stnq0.R44.q2R99.c99 T Rg

end GKM.a0_s11_stnq0.R44.q1R33

namespace GKM.a0_s11_stnq0.R44.q2R103

open HDP1.KL2 GKF MixTM5 MixTMKits5 FLW494 WDL1 HA1.GK HA1.GK.TM2 GKN

noncomputable def c103_pc : List Int := GKM.a0_s11_stq2.Q103.c103_pc
noncomputable def c103_h : List Int := GKM.a0_s11_stq2.Q103.c103_h
noncomputable def c103_rR : List Nat := GKM.a0_s11_stq2.Q103.c103_rR
noncomputable def c103_rI : List Nat := GKM.a0_s11_stq2.Q103.c103_rI
noncomputable def c103_X : List MixTM5.CT := GKM.a0_s11_stq2.Q103.c103_X
theorem c103 (T : C143L1.LBox) (Rg : ℝ → ℝ → ℝ → Prop) : HD45.FGZ.certSetF K8 K4 K6 c103_pc c103_h c103_rR c103_rI c103_X T Rg ⊆ HDFIN.KW .one ∧ K03HG.Cover.negSet (HD45.FGZ.certSetF K8 K4 K6 c103_pc c103_h c103_rR c103_rI c103_X T Rg) ⊆ HDFIN.KW .one := by
  refine GKN.RF.kill_of_ref _ _ GKM.a0_s11_stq2.Q103.Sb _ (GKM.a0_s11_stq2.Q103.r103 T Rg) ?_
  intro s hs
  simp only [GKM.a0_s11_stq2.Q103.Sb, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact GKM.a0_s11_st3.P55.c220 T Rg
  · exact HFN.L2_a0_s11_44_101_011_001.c0 T Rg
  · exact GKM.a0_s11_st3.P56.c222 T Rg
  · exact GKM.a0_s11_st3.P56.c223 T Rg
  · exact GKM.a0_s11_st3.P57.c224 T Rg
  · exact HFN.L2_a0_s11_44_101_011_101.c0 T Rg
  · exact GKM.a0_s11_st3.P58.c226 T Rg
  · exact GKM.a0_s11_st3.P58.c227 T Rg

end GKM.a0_s11_stnq0.R44.q2R103

namespace GKM.a0_s11_stnq0.R44.q2R107

open HDP1.KL2 GKF MixTM5 MixTMKits5 FLW494 WDL1 HA1.GK HA1.GK.TM2 GKN

noncomputable def c107_pc : List Int := GKM.a0_s11_stq2.Q107.c107_pc
noncomputable def c107_h : List Int := GKM.a0_s11_stq2.Q107.c107_h
noncomputable def c107_rR : List Nat := GKM.a0_s11_stq2.Q107.c107_rR
noncomputable def c107_rI : List Nat := GKM.a0_s11_stq2.Q107.c107_rI
noncomputable def c107_X : List MixTM5.CT := GKM.a0_s11_stq2.Q107.c107_X
theorem c107 (T : C143L1.LBox) (Rg : ℝ → ℝ → ℝ → Prop) : HD45.FGZ.certSetF K8 K4 K6 c107_pc c107_h c107_rR c107_rI c107_X T Rg ⊆ HDFIN.KW .one ∧ K03HG.Cover.negSet (HD45.FGZ.certSetF K8 K4 K6 c107_pc c107_h c107_rR c107_rI c107_X T Rg) ⊆ HDFIN.KW .one := by
  refine GKN.RF.kill_of_ref _ _ GKM.a0_s11_stq2.Q107.Sb _ (GKM.a0_s11_stq2.Q107.r107 T Rg) ?_
  intro s hs
  simp only [GKM.a0_s11_stq2.Q107.Sb, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact GKM.a0_s11_st3.P59.c228 T Rg
  · exact HFN.L2_a0_s11_44_101_111_001.c0 T Rg
  · exact GKM.a0_s11_st3.P60.c230 T Rg
  · exact GKM.a0_s11_st3.P61.c231 T Rg
  · exact GKM.a0_s11_st3.P62.c232 T Rg
  · exact HFN.L2_a0_s11_44_101_111_101.c0 T Rg
  · exact GKM.a0_s11_st3.P63.c234 T Rg
  · exact HFN.L2_a0_s11_44_101_111_111.c0 T Rg

end GKM.a0_s11_stnq0.R44.q2R107

namespace GKM.a0_s11_stnq0.R44.q1R37

open HDP1.KL2 GKF MixTM5 MixTMKits5 FLW494 WDL1 HA1.GK HA1.GK.TM2 GKN

noncomputable def c37_pc : List Int := GKM.a0_s11_stq1.Q37.c37_pc
noncomputable def c37_h : List Int := GKM.a0_s11_stq1.Q37.c37_h
noncomputable def c37_rR : List Nat := GKM.a0_s11_stq1.Q37.c37_rR
noncomputable def c37_rI : List Nat := GKM.a0_s11_stq1.Q37.c37_rI
noncomputable def c37_X : List MixTM5.CT := GKM.a0_s11_stq1.Q37.c37_X
theorem c37 (T : C143L1.LBox) (Rg : ℝ → ℝ → ℝ → Prop) : HD45.FGZ.certSetF K8 K4 K6 c37_pc c37_h c37_rR c37_rI c37_X T Rg ⊆ HDFIN.KW .one ∧ K03HG.Cover.negSet (HD45.FGZ.certSetF K8 K4 K6 c37_pc c37_h c37_rR c37_rI c37_X T Rg) ⊆ HDFIN.KW .one := by
  refine GKN.RF.kill_of_ref _ _ GKM.a0_s11_stq1.Q37.Sb _ (GKM.a0_s11_stq1.Q37.r37 T Rg) ?_
  intro s hs
  simp only [GKM.a0_s11_stq1.Q37.Sb, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact GKM.a0_s11_st2.P33.c100 T Rg
  · exact GKM.a0_s11_st2.P33.c101 T Rg
  · exact GKM.a0_s11_st2.P34.c102 T Rg
  · exact GKM.a0_s11_stnq0.R44.q2R103.c103 T Rg
  · exact GKM.a0_s11_st2.P35.c104 T Rg
  · exact GKM.a0_s11_st2.P35.c105 T Rg
  · exact GKM.a0_s11_st2.P36.c106 T Rg
  · exact GKM.a0_s11_stnq0.R44.q2R107.c107 T Rg

end GKM.a0_s11_stnq0.R44.q1R37

namespace GKM.a0_s11_stnq0.R44

open HDP1.KL2 GKF MixTM5 MixTMKits5 FLW494 WDL1 HA1.GK HA1.GK.TM2 GKN

noncomputable def c44_pc : List Int := GKM.a0_s11_stq0.Q44.c44_pc
noncomputable def c44_h : List Int := GKM.a0_s11_stq0.Q44.c44_h
noncomputable def c44_rR : List Nat := GKM.a0_s11_stq0.Q44.c44_rR
noncomputable def c44_rI : List Nat := GKM.a0_s11_stq0.Q44.c44_rI
noncomputable def c44_X : List MixTM5.CT := GKM.a0_s11_stq0.Q44.c44_X
theorem c44 (T : C143L1.LBox) (Rg : ℝ → ℝ → ℝ → Prop) : HD45.FGZ.certSetF K8 K4 K6 c44_pc c44_h c44_rR c44_rI c44_X T Rg ⊆ HDFIN.KW .one ∧ K03HG.Cover.negSet (HD45.FGZ.certSetF K8 K4 K6 c44_pc c44_h c44_rR c44_rI c44_X T Rg) ⊆ HDFIN.KW .one := by
  refine GKN.RF.kill_of_ref _ _ GKM.a0_s11_stq0.Q44.Sb _ (GKM.a0_s11_stq0.Q44.r44 T Rg) ?_
  intro s hs
  simp only [GKM.a0_s11_stq0.Q44.Sb, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact GKM.a0_s11_st1.P9.c32 T Rg
  · exact GKM.a0_s11_stnq0.R44.q1R33.c33 T Rg
  · exact GKM.a0_s11_st1.P10.c34 T Rg
  · exact GKM.a0_s11_st1.P11.c35 T Rg
  · exact GKM.a0_s11_st1.P12.c36 T Rg
  · exact GKM.a0_s11_stnq0.R44.q1R37.c37 T Rg
  · exact GKM.a0_s11_st1.P13.c38 T Rg
  · exact GKM.a0_s11_st1.P14.c39 T Rg

end GKM.a0_s11_stnq0.R44

#print axioms GKM.a0_s11_stnq0.R44.c44

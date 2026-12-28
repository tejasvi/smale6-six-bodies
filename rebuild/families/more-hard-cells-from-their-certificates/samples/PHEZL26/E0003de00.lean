import PHEZL26.E0003dd

set_option autoImplicit false
set_option Elab.async false

/-! PHEZL26.E0003de00: part of PHEZL26.E0003d, cut without a change by cut_phe_v2.py Standard axioms only. -/

namespace PHEZL26.CH1KRKPL30n0W192p1_2_c90A.S009

open MixTM5 MixTMC6 MixTMS MixTMKitsW192 DSgn.FacTree

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem hall : ((DSgn.TubeData.tubeB K12 K7 K10 K4 K12_lok K7_lok p_pc p_h p_rR p_rI p_nw.1 p_nw.2 10975133210674757543276 7816693330628682340533 && MixHoTM.KrawInclChk.contB K12 K8 K10 6 MixTMCertCH1KRKPL30n0W192p1_2.c90_nw.1 p_nw.1 [(0, true), (2, false), (1, true), (0, true), (2, true), (1, true), (0, false), (2, false)] p_rR p_rI MixTMCertCH1KRKPL30n0W192p1_2.c90_rR MixTMCertCH1KRKPL30n0W192p1_2.c90_rI) && (p_nw.1.length == 6)) = true := by decide +kernel

theorem hTb : DSgn.TubeData.tubeB K12 K7 K10 K4 K12_lok K7_lok p_pc p_h p_rR p_rI p_nw.1 p_nw.2 10975133210674757543276 7816693330628682340533 = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hall).1).1

theorem hct : MixHoTM.KrawInclChk.contB K12 K8 K10 6 MixTMCertCH1KRKPL30n0W192p1_2.c90_nw.1 p_nw.1 [(0, true), (2, false), (1, true), (0, true), (2, true), (1, true), (0, false), (2, false)] p_rR p_rI MixTMCertCH1KRKPL30n0W192p1_2.c90_rR MixTMCertCH1KRKPL30n0W192p1_2.c90_rI = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hall).1).2

theorem hl6 : (p_nw.1.length == 6) = true := (Bool.and_eq_true_iff.mp hall).2

theorem hlen : p_pc.length = 3 ∧ p_nw.1.length = 6 ∧ p_rR.length = 6 ∧ p_rI.length = 6 := ⟨rfl, beq_iff_eq.mp hl6, rfl, rfl⟩

theorem hpb : MixHoTM1h1.KInclK.parBk 3 [(0, true), (2, false), (1, true), (0, true), (2, true), (1, true), (0, false), (2, false)] MixTMCertCH1KRKPL30n0W192p1_2.c90_pc MixTMCertCH1KRKPL30n0W192p1_2.c90_h p_pc p_h = true := by decide +kernel

noncomputable def dat : MixHoTM.Cell.FactCertData := DSgn.TubeData.tubeData K12 K7 K10 K4 K12_lok K7_lok rfl rfl p_pc p_h p_rR p_rI p_nw.1 p_nw.2 10975133210674757543276 7816693330628682340533 hTb

end PHEZL26.CH1KRKPL30n0W192p1_2_c90A.S009

#print axioms PHEZL26.CH1KRKPL30n0W192p1_2_c90A.S009.hall

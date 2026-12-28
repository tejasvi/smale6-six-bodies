/- written by a program (lane a_p_o): sub-root 0 split lam certificates (50 leaves, 200 balls) -/
import W0AL_a_p_o_S
import NSO2LamSplitOF_v1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.W0A.L_a_p_o

open Smale6AllMasses.CaseIpB2.SheetS.TM2V2
open Smale6AllMasses.CaseIpB2.SheetS.TM2PV1
open Smale6AllMasses.CaseIpB2.NSTM4
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.Iface
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.P3H3
open Smale6AllMasses.CaseIpB2.NSO2.P3H3.Asm
open Smale6AllMasses.CaseIpB2.NSO2.W0T
open Smale6AllMasses.CaseIpB2.NSO2.W0A
open Smale6AllMasses.CaseIpB2.NSO2.LamSplit

noncomputable def Lsq_s0_0 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((103079215104), (103079215104), 145776023999)]
theorem tree6_s0_0 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_0) = true := by decide +kernel
theorem ball_s0_0_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1128965975355 1133173739295 1011977827838 1025470865543 (-13743895348) (-6871947674) (-13743895348) (-6871947674))) = true := by decide +kernel
theorem ball_s0_0_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 872682957291 886859749196 1128965975355 1133173739295 1011977827838 1025470865543 (-13743895348) (-6871947674) (-13743895348) (-6871947674))) = true := by decide +kernel
theorem ball_s0_0_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1128965975355 1133173739295 1011977827838 1025470865543 (-13743895348) (-6871947674) (-13743895348) (-6871947674))) = true := by decide +kernel
theorem ball_s0_0_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (103079215104) 145776023999 ((Box.mk 872682957291 886859749196 1128965975355 1133173739295 1011977827838 1025470865543 (-13743895348) (-6871947674) (-13743895348) (-6871947674))) = true := by decide +kernel
theorem balls_s0_0 : forall x, x ∈ Lsq_s0_0 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 872682957291 886859749196 1128965975355 1133173739295 1011977827838 1025470865543 (-13743895348) (-6871947674) (-13743895348) (-6871947674))) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_0_0, List.forall_mem_cons.mpr ⟨ball_s0_0_1, List.forall_mem_cons.mpr ⟨ball_s0_0_2, List.forall_mem_cons.mpr ⟨ball_s0_0_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_0 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 872682957291 886859749196 1128965975355 1133173739295 1011977827838 1025470865543 (-13743895348) (-6871947674) (-13743895348) (-6871947674)) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_0 ((Box.mk 872682957291 886859749196 1128965975355 1133173739295 1011977827838 1025470865543 (-13743895348) (-6871947674) (-13743895348) (-6871947674))) tree6_s0_0 balls_s0_0 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_1 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((103079215104), (103079215104), 145776023999)]
theorem tree6_s0_1 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_1) = true := by decide +kernel
theorem ball_s0_1_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1128965975355 1133173739295 1011977827838 1025470865543 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_1_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 872682957291 886859749196 1128965975355 1133173739295 1011977827838 1025470865543 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_1_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1128965975355 1133173739295 1011977827838 1025470865543 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_1_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (103079215104) 145776023999 ((Box.mk 872682957291 886859749196 1128965975355 1133173739295 1011977827838 1025470865543 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_1 : forall x, x ∈ Lsq_s0_1 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 872682957291 886859749196 1128965975355 1133173739295 1011977827838 1025470865543 (-13743895348) (-6871947674) (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_1_0, List.forall_mem_cons.mpr ⟨ball_s0_1_1, List.forall_mem_cons.mpr ⟨ball_s0_1_2, List.forall_mem_cons.mpr ⟨ball_s0_1_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_1 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 872682957291 886859749196 1128965975355 1133173739295 1011977827838 1025470865543 (-13743895348) (-6871947674) (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_1 ((Box.mk 872682957291 886859749196 1128965975355 1133173739295 1011977827838 1025470865543 (-13743895348) (-6871947674) (-6871947674) 0)) tree6_s0_1 balls_s0_1 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_2 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((103079215104), (103079215104), 145776023999)]
theorem tree6_s0_2 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_2) = true := by decide +kernel
theorem ball_s0_2_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1131069857325 1133173739295 1011977827838 1025470865543 (-6871947674) 0 (-13743895348) (-6871947674))) = true := by decide +kernel
theorem ball_s0_2_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 872682957291 886859749196 1131069857325 1133173739295 1011977827838 1025470865543 (-6871947674) 0 (-13743895348) (-6871947674))) = true := by decide +kernel
theorem ball_s0_2_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1131069857325 1133173739295 1011977827838 1025470865543 (-6871947674) 0 (-13743895348) (-6871947674))) = true := by decide +kernel
theorem ball_s0_2_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (103079215104) 145776023999 ((Box.mk 872682957291 886859749196 1131069857325 1133173739295 1011977827838 1025470865543 (-6871947674) 0 (-13743895348) (-6871947674))) = true := by decide +kernel
theorem balls_s0_2 : forall x, x ∈ Lsq_s0_2 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 872682957291 886859749196 1131069857325 1133173739295 1011977827838 1025470865543 (-6871947674) 0 (-13743895348) (-6871947674))) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_2_0, List.forall_mem_cons.mpr ⟨ball_s0_2_1, List.forall_mem_cons.mpr ⟨ball_s0_2_2, List.forall_mem_cons.mpr ⟨ball_s0_2_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_2 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 872682957291 886859749196 1131069857325 1133173739295 1011977827838 1025470865543 (-6871947674) 0 (-13743895348) (-6871947674)) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_2 ((Box.mk 872682957291 886859749196 1131069857325 1133173739295 1011977827838 1025470865543 (-6871947674) 0 (-13743895348) (-6871947674))) tree6_s0_2 balls_s0_2 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_3 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((103079215104), (103079215104), 145776023999)]
theorem tree6_s0_3 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_3) = true := by decide +kernel
theorem ball_s0_3_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1131069857325 1133173739295 1011977827838 1025470865543 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_3_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 872682957291 886859749196 1131069857325 1133173739295 1011977827838 1025470865543 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_3_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1131069857325 1133173739295 1011977827838 1025470865543 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_3_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (103079215104) 145776023999 ((Box.mk 872682957291 886859749196 1131069857325 1133173739295 1011977827838 1025470865543 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_3 : forall x, x ∈ Lsq_s0_3 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 872682957291 886859749196 1131069857325 1133173739295 1011977827838 1025470865543 (-6871947674) 0 (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_3_0, List.forall_mem_cons.mpr ⟨ball_s0_3_1, List.forall_mem_cons.mpr ⟨ball_s0_3_2, List.forall_mem_cons.mpr ⟨ball_s0_3_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_3 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 872682957291 886859749196 1131069857325 1133173739295 1011977827838 1025470865543 (-6871947674) 0 (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_3 ((Box.mk 872682957291 886859749196 1131069857325 1133173739295 1011977827838 1025470865543 (-6871947674) 0 (-6871947674) 0)) tree6_s0_3 balls_s0_3 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_4 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((103079215104), (103079215104), 145776023999)]
theorem tree6_s0_4 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_4) = true := by decide +kernel
theorem ball_s0_4_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1131069857325 1133173739295 1011977827838 1025470865543 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_4_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 886859749196 901036541101 1131069857325 1133173739295 1011977827838 1025470865543 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_4_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1131069857325 1133173739295 1011977827838 1025470865543 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_4_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (103079215104) 145776023999 ((Box.mk 886859749196 901036541101 1131069857325 1133173739295 1011977827838 1025470865543 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_4 : forall x, x ∈ Lsq_s0_4 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 886859749196 901036541101 1131069857325 1133173739295 1011977827838 1025470865543 (-13743895348) (-6871947674) (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_4_0, List.forall_mem_cons.mpr ⟨ball_s0_4_1, List.forall_mem_cons.mpr ⟨ball_s0_4_2, List.forall_mem_cons.mpr ⟨ball_s0_4_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_4 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 886859749196 901036541101 1131069857325 1133173739295 1011977827838 1025470865543 (-13743895348) (-6871947674) (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_4 ((Box.mk 886859749196 901036541101 1131069857325 1133173739295 1011977827838 1025470865543 (-13743895348) (-6871947674) (-6871947674) 0)) tree6_s0_4 balls_s0_4 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_5 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((103079215104), (103079215104), 145776023999)]
theorem tree6_s0_5 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_5) = true := by decide +kernel
theorem ball_s0_5_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1131069857325 1133173739295 1018724346690 1025470865543 (-6871947674) 0 (-13743895348) (-6871947674))) = true := by decide +kernel
theorem ball_s0_5_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 886859749196 901036541101 1131069857325 1133173739295 1018724346690 1025470865543 (-6871947674) 0 (-13743895348) (-6871947674))) = true := by decide +kernel
theorem ball_s0_5_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1131069857325 1133173739295 1018724346690 1025470865543 (-6871947674) 0 (-13743895348) (-6871947674))) = true := by decide +kernel
theorem ball_s0_5_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (103079215104) 145776023999 ((Box.mk 886859749196 901036541101 1131069857325 1133173739295 1018724346690 1025470865543 (-6871947674) 0 (-13743895348) (-6871947674))) = true := by decide +kernel
theorem balls_s0_5 : forall x, x ∈ Lsq_s0_5 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 886859749196 901036541101 1131069857325 1133173739295 1018724346690 1025470865543 (-6871947674) 0 (-13743895348) (-6871947674))) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_5_0, List.forall_mem_cons.mpr ⟨ball_s0_5_1, List.forall_mem_cons.mpr ⟨ball_s0_5_2, List.forall_mem_cons.mpr ⟨ball_s0_5_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_5 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 886859749196 901036541101 1131069857325 1133173739295 1018724346690 1025470865543 (-6871947674) 0 (-13743895348) (-6871947674)) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_5 ((Box.mk 886859749196 901036541101 1131069857325 1133173739295 1018724346690 1025470865543 (-6871947674) 0 (-13743895348) (-6871947674))) tree6_s0_5 balls_s0_5 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_6 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((103079215104), (103079215104), 145776023999)]
theorem tree6_s0_6 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_6) = true := by decide +kernel
theorem ball_s0_6_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1131069857325 1133173739295 1018724346690 1025470865543 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_6_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 886859749196 901036541101 1131069857325 1133173739295 1018724346690 1025470865543 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_6_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1131069857325 1133173739295 1018724346690 1025470865543 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_6_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (103079215104) 145776023999 ((Box.mk 886859749196 901036541101 1131069857325 1133173739295 1018724346690 1025470865543 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_6 : forall x, x ∈ Lsq_s0_6 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 886859749196 901036541101 1131069857325 1133173739295 1018724346690 1025470865543 (-6871947674) 0 (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_6_0, List.forall_mem_cons.mpr ⟨ball_s0_6_1, List.forall_mem_cons.mpr ⟨ball_s0_6_2, List.forall_mem_cons.mpr ⟨ball_s0_6_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_6 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 886859749196 901036541101 1131069857325 1133173739295 1018724346690 1025470865543 (-6871947674) 0 (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_6 ((Box.mk 886859749196 901036541101 1131069857325 1133173739295 1018724346690 1025470865543 (-6871947674) 0 (-6871947674) 0)) tree6_s0_6 balls_s0_6 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_7 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((103079215104), (103079215104), 145776023999)]
theorem tree6_s0_7 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_7) = true := by decide +kernel
theorem ball_s0_7_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1131069857325 1133173739295 1018724346690 1025470865543 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_7_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 901036541101 915213333006 1131069857325 1133173739295 1018724346690 1025470865543 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_7_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1131069857325 1133173739295 1018724346690 1025470865543 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_7_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (103079215104) 145776023999 ((Box.mk 901036541101 915213333006 1131069857325 1133173739295 1018724346690 1025470865543 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_7 : forall x, x ∈ Lsq_s0_7 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 901036541101 915213333006 1131069857325 1133173739295 1018724346690 1025470865543 (-13743895348) (-6871947674) (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_7_0, List.forall_mem_cons.mpr ⟨ball_s0_7_1, List.forall_mem_cons.mpr ⟨ball_s0_7_2, List.forall_mem_cons.mpr ⟨ball_s0_7_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_7 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 901036541101 915213333006 1131069857325 1133173739295 1018724346690 1025470865543 (-13743895348) (-6871947674) (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_7 ((Box.mk 901036541101 915213333006 1131069857325 1133173739295 1018724346690 1025470865543 (-13743895348) (-6871947674) (-6871947674) 0)) tree6_s0_7 balls_s0_7 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_8 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((206158430208), (206158430208), 291552047998)]
theorem tree6_s0_8 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_8) = true := by decide +kernel
theorem ball_s0_8_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1121602388460 1122654329445 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_8_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 872682957291 886859749196 1121602388460 1122654329445 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_8_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1121602388460 1122654329445 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_8_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (206158430208) (206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1121602388460 1122654329445 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_8 : forall x, x ∈ Lsq_s0_8 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 872682957291 886859749196 1121602388460 1122654329445 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_8_0, List.forall_mem_cons.mpr ⟨ball_s0_8_1, List.forall_mem_cons.mpr ⟨ball_s0_8_2, List.forall_mem_cons.mpr ⟨ball_s0_8_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_8 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 872682957291 886859749196 1121602388460 1122654329445 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_8 ((Box.mk 872682957291 886859749196 1121602388460 1122654329445 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) tree6_s0_8 balls_s0_8 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_9 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((206158430208), (206158430208), 291552047998)]
theorem tree6_s0_9 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_9) = true := by decide +kernel
theorem ball_s0_9_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1123706270430 1124758211415 1052456940952 1059203459804 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_9_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 872682957291 886859749196 1123706270430 1124758211415 1052456940952 1059203459804 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_9_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1123706270430 1124758211415 1052456940952 1059203459804 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_9_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (206158430208) (206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1123706270430 1124758211415 1052456940952 1059203459804 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_9 : forall x, x ∈ Lsq_s0_9 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 872682957291 886859749196 1123706270430 1124758211415 1052456940952 1059203459804 (-13743895348) (-6871947674) (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_9_0, List.forall_mem_cons.mpr ⟨ball_s0_9_1, List.forall_mem_cons.mpr ⟨ball_s0_9_2, List.forall_mem_cons.mpr ⟨ball_s0_9_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_9 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 872682957291 886859749196 1123706270430 1124758211415 1052456940952 1059203459804 (-13743895348) (-6871947674) (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_9 ((Box.mk 872682957291 886859749196 1123706270430 1124758211415 1052456940952 1059203459804 (-13743895348) (-6871947674) (-6871947674) 0)) tree6_s0_9 balls_s0_9 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_10 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((206158430208), (206158430208), 291552047998)]
theorem tree6_s0_10 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_10) = true := by decide +kernel
theorem ball_s0_10_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1123706270430 1124758211415 1052456940952 1059203459804 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_10_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 872682957291 886859749196 1123706270430 1124758211415 1052456940952 1059203459804 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_10_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1123706270430 1124758211415 1052456940952 1059203459804 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_10_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (206158430208) (206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1123706270430 1124758211415 1052456940952 1059203459804 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_10 : forall x, x ∈ Lsq_s0_10 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 872682957291 886859749196 1123706270430 1124758211415 1052456940952 1059203459804 (-6871947674) 0 (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_10_0, List.forall_mem_cons.mpr ⟨ball_s0_10_1, List.forall_mem_cons.mpr ⟨ball_s0_10_2, List.forall_mem_cons.mpr ⟨ball_s0_10_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_10 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 872682957291 886859749196 1123706270430 1124758211415 1052456940952 1059203459804 (-6871947674) 0 (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_10 ((Box.mk 872682957291 886859749196 1123706270430 1124758211415 1052456940952 1059203459804 (-6871947674) 0 (-6871947674) 0)) tree6_s0_10 balls_s0_10 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_11 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((206158430208), (206158430208), 291552047998)]
theorem tree6_s0_11 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_11) = true := by decide +kernel
theorem ball_s0_11_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1123706270430 1124758211415 1052456940952 1059203459804 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_11_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 886859749196 901036541101 1123706270430 1124758211415 1052456940952 1059203459804 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_11_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1123706270430 1124758211415 1052456940952 1059203459804 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_11_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (206158430208) (206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1123706270430 1124758211415 1052456940952 1059203459804 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_11 : forall x, x ∈ Lsq_s0_11 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 886859749196 901036541101 1123706270430 1124758211415 1052456940952 1059203459804 (-13743895348) (-6871947674) (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_11_0, List.forall_mem_cons.mpr ⟨ball_s0_11_1, List.forall_mem_cons.mpr ⟨ball_s0_11_2, List.forall_mem_cons.mpr ⟨ball_s0_11_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_11 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 886859749196 901036541101 1123706270430 1124758211415 1052456940952 1059203459804 (-13743895348) (-6871947674) (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_11 ((Box.mk 886859749196 901036541101 1123706270430 1124758211415 1052456940952 1059203459804 (-13743895348) (-6871947674) (-6871947674) 0)) tree6_s0_11 balls_s0_11 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_12 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((206158430208), (206158430208), 291552047998)]
theorem tree6_s0_12 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_12) = true := by decide +kernel
theorem ball_s0_12_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1122654329445 1123706270430 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_12_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 872682957291 886859749196 1122654329445 1123706270430 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_12_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1122654329445 1123706270430 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_12_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (206158430208) (206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1122654329445 1123706270430 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_12 : forall x, x ∈ Lsq_s0_12 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 872682957291 886859749196 1122654329445 1123706270430 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_12_0, List.forall_mem_cons.mpr ⟨ball_s0_12_1, List.forall_mem_cons.mpr ⟨ball_s0_12_2, List.forall_mem_cons.mpr ⟨ball_s0_12_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_12 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 872682957291 886859749196 1122654329445 1123706270430 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_12 ((Box.mk 872682957291 886859749196 1122654329445 1123706270430 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) tree6_s0_12 balls_s0_12 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_13 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((206158430208), (206158430208), 291552047998)]
theorem tree6_s0_13 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_13) = true := by decide +kernel
theorem ball_s0_13_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1122654329445 1123706270430 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_13_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 886859749196 901036541101 1122654329445 1123706270430 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_13_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1122654329445 1123706270430 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_13_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (206158430208) (206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1122654329445 1123706270430 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_13 : forall x, x ∈ Lsq_s0_13 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 886859749196 901036541101 1122654329445 1123706270430 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_13_0, List.forall_mem_cons.mpr ⟨ball_s0_13_1, List.forall_mem_cons.mpr ⟨ball_s0_13_2, List.forall_mem_cons.mpr ⟨ball_s0_13_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_13 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 886859749196 901036541101 1122654329445 1123706270430 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_13 ((Box.mk 886859749196 901036541101 1122654329445 1123706270430 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) tree6_s0_13 balls_s0_13 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_14 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((206158430208), (206158430208), 291552047998)]
theorem tree6_s0_14 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_14) = true := by decide +kernel
theorem ball_s0_14_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1123706270430 1124758211415 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_14_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 872682957291 886859749196 1123706270430 1124758211415 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_14_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1123706270430 1124758211415 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_14_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (206158430208) (206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1123706270430 1124758211415 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_14 : forall x, x ∈ Lsq_s0_14 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 872682957291 886859749196 1123706270430 1124758211415 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_14_0, List.forall_mem_cons.mpr ⟨ball_s0_14_1, List.forall_mem_cons.mpr ⟨ball_s0_14_2, List.forall_mem_cons.mpr ⟨ball_s0_14_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_14 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 872682957291 886859749196 1123706270430 1124758211415 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_14 ((Box.mk 872682957291 886859749196 1123706270430 1124758211415 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) tree6_s0_14 balls_s0_14 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_15 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((206158430208), (206158430208), 291552047998)]
theorem tree6_s0_15 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_15) = true := by decide +kernel
theorem ball_s0_15_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1123706270430 1124758211415 1059203459804 1065949978656 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_15_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 872682957291 886859749196 1123706270430 1124758211415 1059203459804 1065949978656 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_15_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1123706270430 1124758211415 1059203459804 1065949978656 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_15_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (206158430208) (206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1123706270430 1124758211415 1059203459804 1065949978656 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_15 : forall x, x ∈ Lsq_s0_15 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 872682957291 886859749196 1123706270430 1124758211415 1059203459804 1065949978656 (-6871947674) 0 (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_15_0, List.forall_mem_cons.mpr ⟨ball_s0_15_1, List.forall_mem_cons.mpr ⟨ball_s0_15_2, List.forall_mem_cons.mpr ⟨ball_s0_15_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_15 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 872682957291 886859749196 1123706270430 1124758211415 1059203459804 1065949978656 (-6871947674) 0 (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_15 ((Box.mk 872682957291 886859749196 1123706270430 1124758211415 1059203459804 1065949978656 (-6871947674) 0 (-6871947674) 0)) tree6_s0_15 balls_s0_15 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_16 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((206158430208), (206158430208), 291552047998)]
theorem tree6_s0_16 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_16) = true := by decide +kernel
theorem ball_s0_16_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1123706270430 1124758211415 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_16_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 886859749196 901036541101 1123706270430 1124758211415 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_16_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1123706270430 1124758211415 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_16_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (206158430208) (206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1123706270430 1124758211415 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_16 : forall x, x ∈ Lsq_s0_16 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 886859749196 901036541101 1123706270430 1124758211415 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_16_0, List.forall_mem_cons.mpr ⟨ball_s0_16_1, List.forall_mem_cons.mpr ⟨ball_s0_16_2, List.forall_mem_cons.mpr ⟨ball_s0_16_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_16 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 886859749196 901036541101 1123706270430 1124758211415 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_16 ((Box.mk 886859749196 901036541101 1123706270430 1124758211415 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) tree6_s0_16 balls_s0_16 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_17 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((206158430208), (206158430208), 291552047998)]
theorem tree6_s0_17 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_17) = true := by decide +kernel
theorem ball_s0_17_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1123706270430 1124758211415 1059203459804 1065949978656 (-6871947674) 0 (-13743895348) (-6871947674))) = true := by decide +kernel
theorem ball_s0_17_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 886859749196 901036541101 1123706270430 1124758211415 1059203459804 1065949978656 (-6871947674) 0 (-13743895348) (-6871947674))) = true := by decide +kernel
theorem ball_s0_17_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1123706270430 1124758211415 1059203459804 1065949978656 (-6871947674) 0 (-13743895348) (-6871947674))) = true := by decide +kernel
theorem ball_s0_17_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (206158430208) (206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1123706270430 1124758211415 1059203459804 1065949978656 (-6871947674) 0 (-13743895348) (-6871947674))) = true := by decide +kernel
theorem balls_s0_17 : forall x, x ∈ Lsq_s0_17 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 886859749196 901036541101 1123706270430 1124758211415 1059203459804 1065949978656 (-6871947674) 0 (-13743895348) (-6871947674))) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_17_0, List.forall_mem_cons.mpr ⟨ball_s0_17_1, List.forall_mem_cons.mpr ⟨ball_s0_17_2, List.forall_mem_cons.mpr ⟨ball_s0_17_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_17 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 886859749196 901036541101 1123706270430 1124758211415 1059203459804 1065949978656 (-6871947674) 0 (-13743895348) (-6871947674)) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_17 ((Box.mk 886859749196 901036541101 1123706270430 1124758211415 1059203459804 1065949978656 (-6871947674) 0 (-13743895348) (-6871947674))) tree6_s0_17 balls_s0_17 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_18 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((206158430208), (206158430208), 291552047998)]
theorem tree6_s0_18 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_18) = true := by decide +kernel
theorem ball_s0_18_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1123706270430 1124758211415 1059203459804 1065949978656 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_18_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 886859749196 901036541101 1123706270430 1124758211415 1059203459804 1065949978656 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_18_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1123706270430 1124758211415 1059203459804 1065949978656 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_18_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (206158430208) (206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1123706270430 1124758211415 1059203459804 1065949978656 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_18 : forall x, x ∈ Lsq_s0_18 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 886859749196 901036541101 1123706270430 1124758211415 1059203459804 1065949978656 (-6871947674) 0 (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_18_0, List.forall_mem_cons.mpr ⟨ball_s0_18_1, List.forall_mem_cons.mpr ⟨ball_s0_18_2, List.forall_mem_cons.mpr ⟨ball_s0_18_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_18 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 886859749196 901036541101 1123706270430 1124758211415 1059203459804 1065949978656 (-6871947674) 0 (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_18 ((Box.mk 886859749196 901036541101 1123706270430 1124758211415 1059203459804 1065949978656 (-6871947674) 0 (-6871947674) 0)) tree6_s0_18 balls_s0_18 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_19 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((206158430208), (206158430208), 291552047998)]
theorem tree6_s0_19 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_19) = true := by decide +kernel
theorem ball_s0_19_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1122654329445 1123706270430 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_19_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 901036541101 915213333006 1122654329445 1123706270430 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_19_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1122654329445 1123706270430 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_19_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (206158430208) (206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1122654329445 1123706270430 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_19 : forall x, x ∈ Lsq_s0_19 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 901036541101 915213333006 1122654329445 1123706270430 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_19_0, List.forall_mem_cons.mpr ⟨ball_s0_19_1, List.forall_mem_cons.mpr ⟨ball_s0_19_2, List.forall_mem_cons.mpr ⟨ball_s0_19_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_19 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 901036541101 915213333006 1122654329445 1123706270430 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_19 ((Box.mk 901036541101 915213333006 1122654329445 1123706270430 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) tree6_s0_19 balls_s0_19 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_20 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((206158430208), (206158430208), 291552047998)]
theorem tree6_s0_20 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_20) = true := by decide +kernel
theorem ball_s0_20_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1123706270430 1124758211415 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_20_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 901036541101 915213333006 1123706270430 1124758211415 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_20_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1123706270430 1124758211415 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_20_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (206158430208) (206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1123706270430 1124758211415 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_20 : forall x, x ∈ Lsq_s0_20 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 901036541101 915213333006 1123706270430 1124758211415 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_20_0, List.forall_mem_cons.mpr ⟨ball_s0_20_1, List.forall_mem_cons.mpr ⟨ball_s0_20_2, List.forall_mem_cons.mpr ⟨ball_s0_20_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_20 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 901036541101 915213333006 1123706270430 1124758211415 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_20 ((Box.mk 901036541101 915213333006 1123706270430 1124758211415 1059203459804 1065949978656 (-13743895348) (-6871947674) (-6871947674) 0)) tree6_s0_20 balls_s0_20 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_21 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((206158430208), (206158430208), 291552047998)]
theorem tree6_s0_21 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_21) = true := by decide +kernel
theorem ball_s0_21_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1123706270430 1124758211415 1059203459804 1065949978656 (-6871947674) 0 (-13743895348) (-6871947674))) = true := by decide +kernel
theorem ball_s0_21_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 901036541101 915213333006 1123706270430 1124758211415 1059203459804 1065949978656 (-6871947674) 0 (-13743895348) (-6871947674))) = true := by decide +kernel
theorem ball_s0_21_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1123706270430 1124758211415 1059203459804 1065949978656 (-6871947674) 0 (-13743895348) (-6871947674))) = true := by decide +kernel
theorem ball_s0_21_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (206158430208) (206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1123706270430 1124758211415 1059203459804 1065949978656 (-6871947674) 0 (-13743895348) (-6871947674))) = true := by decide +kernel
theorem balls_s0_21 : forall x, x ∈ Lsq_s0_21 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 901036541101 915213333006 1123706270430 1124758211415 1059203459804 1065949978656 (-6871947674) 0 (-13743895348) (-6871947674))) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_21_0, List.forall_mem_cons.mpr ⟨ball_s0_21_1, List.forall_mem_cons.mpr ⟨ball_s0_21_2, List.forall_mem_cons.mpr ⟨ball_s0_21_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_21 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 901036541101 915213333006 1123706270430 1124758211415 1059203459804 1065949978656 (-6871947674) 0 (-13743895348) (-6871947674)) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_21 ((Box.mk 901036541101 915213333006 1123706270430 1124758211415 1059203459804 1065949978656 (-6871947674) 0 (-13743895348) (-6871947674))) tree6_s0_21 balls_s0_21 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_22 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((206158430208), (206158430208), 291552047998)]
theorem tree6_s0_22 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_22) = true := by decide +kernel
theorem ball_s0_22_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1123706270430 1124758211415 1059203459804 1065949978656 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_22_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 901036541101 915213333006 1123706270430 1124758211415 1059203459804 1065949978656 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_22_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1123706270430 1124758211415 1059203459804 1065949978656 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_22_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (206158430208) (206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1123706270430 1124758211415 1059203459804 1065949978656 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_22 : forall x, x ∈ Lsq_s0_22 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 901036541101 915213333006 1123706270430 1124758211415 1059203459804 1065949978656 (-6871947674) 0 (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_22_0, List.forall_mem_cons.mpr ⟨ball_s0_22_1, List.forall_mem_cons.mpr ⟨ball_s0_22_2, List.forall_mem_cons.mpr ⟨ball_s0_22_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_22 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 901036541101 915213333006 1123706270430 1124758211415 1059203459804 1065949978656 (-6871947674) 0 (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_22 ((Box.mk 901036541101 915213333006 1123706270430 1124758211415 1059203459804 1065949978656 (-6871947674) 0 (-6871947674) 0)) tree6_s0_22 balls_s0_22 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_23 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((206158430208), (206158430208), 291552047998)]
theorem tree6_s0_23 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_23) = true := by decide +kernel
theorem ball_s0_23_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1120550447475 1121602388460 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_23_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 872682957291 886859749196 1120550447475 1121602388460 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_23_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1120550447475 1121602388460 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_23_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (206158430208) (206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1120550447475 1121602388460 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_23 : forall x, x ∈ Lsq_s0_23 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 872682957291 886859749196 1120550447475 1121602388460 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_23_0, List.forall_mem_cons.mpr ⟨ball_s0_23_1, List.forall_mem_cons.mpr ⟨ball_s0_23_2, List.forall_mem_cons.mpr ⟨ball_s0_23_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_23 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 872682957291 886859749196 1120550447475 1121602388460 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_23 ((Box.mk 872682957291 886859749196 1120550447475 1121602388460 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0)) tree6_s0_23 balls_s0_23 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_24 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((206158430208), (206158430208), 291552047998)]
theorem tree6_s0_24 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_24) = true := by decide +kernel
theorem ball_s0_24_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1121602388460 1122654329445 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_24_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 886859749196 901036541101 1121602388460 1122654329445 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_24_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1121602388460 1122654329445 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_24_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (206158430208) (206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1121602388460 1122654329445 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_24 : forall x, x ∈ Lsq_s0_24 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 886859749196 901036541101 1121602388460 1122654329445 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_24_0, List.forall_mem_cons.mpr ⟨ball_s0_24_1, List.forall_mem_cons.mpr ⟨ball_s0_24_2, List.forall_mem_cons.mpr ⟨ball_s0_24_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_24 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 886859749196 901036541101 1121602388460 1122654329445 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_24 ((Box.mk 886859749196 901036541101 1121602388460 1122654329445 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0)) tree6_s0_24 balls_s0_24 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_25 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((206158430208), (206158430208), 291552047998)]
theorem tree6_s0_25 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_25) = true := by decide +kernel
theorem ball_s0_25_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1121602388460 1122654329445 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_25_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 901036541101 915213333006 1121602388460 1122654329445 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_25_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1121602388460 1122654329445 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_25_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (206158430208) (206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1121602388460 1122654329445 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_25 : forall x, x ∈ Lsq_s0_25 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 901036541101 915213333006 1121602388460 1122654329445 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_25_0, List.forall_mem_cons.mpr ⟨ball_s0_25_1, List.forall_mem_cons.mpr ⟨ball_s0_25_2, List.forall_mem_cons.mpr ⟨ball_s0_25_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_25 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 901036541101 915213333006 1121602388460 1122654329445 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_25 ((Box.mk 901036541101 915213333006 1121602388460 1122654329445 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0)) tree6_s0_25 balls_s0_25 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_26 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((206158430208), (206158430208), 291552047998)]
theorem tree6_s0_26 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_26) = true := by decide +kernel
theorem ball_s0_26_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1121602388460 1122654329445 1065949978656 1072696497508 (-6871947674) 0 (-13743895348) (-6871947674))) = true := by decide +kernel
theorem ball_s0_26_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 901036541101 915213333006 1121602388460 1122654329445 1065949978656 1072696497508 (-6871947674) 0 (-13743895348) (-6871947674))) = true := by decide +kernel
theorem ball_s0_26_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1121602388460 1122654329445 1065949978656 1072696497508 (-6871947674) 0 (-13743895348) (-6871947674))) = true := by decide +kernel
theorem ball_s0_26_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (206158430208) (206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1121602388460 1122654329445 1065949978656 1072696497508 (-6871947674) 0 (-13743895348) (-6871947674))) = true := by decide +kernel
theorem balls_s0_26 : forall x, x ∈ Lsq_s0_26 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 901036541101 915213333006 1121602388460 1122654329445 1065949978656 1072696497508 (-6871947674) 0 (-13743895348) (-6871947674))) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_26_0, List.forall_mem_cons.mpr ⟨ball_s0_26_1, List.forall_mem_cons.mpr ⟨ball_s0_26_2, List.forall_mem_cons.mpr ⟨ball_s0_26_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_26 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 901036541101 915213333006 1121602388460 1122654329445 1065949978656 1072696497508 (-6871947674) 0 (-13743895348) (-6871947674)) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_26 ((Box.mk 901036541101 915213333006 1121602388460 1122654329445 1065949978656 1072696497508 (-6871947674) 0 (-13743895348) (-6871947674))) tree6_s0_26 balls_s0_26 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_27 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((206158430208), (206158430208), 291552047998)]
theorem tree6_s0_27 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_27) = true := by decide +kernel
theorem ball_s0_27_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1123706270430 1124758211415 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_27_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 886859749196 901036541101 1123706270430 1124758211415 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_27_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1123706270430 1124758211415 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_27_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (206158430208) (206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1123706270430 1124758211415 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_27 : forall x, x ∈ Lsq_s0_27 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 886859749196 901036541101 1123706270430 1124758211415 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_27_0, List.forall_mem_cons.mpr ⟨ball_s0_27_1, List.forall_mem_cons.mpr ⟨ball_s0_27_2, List.forall_mem_cons.mpr ⟨ball_s0_27_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_27 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 886859749196 901036541101 1123706270430 1124758211415 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_27 ((Box.mk 886859749196 901036541101 1123706270430 1124758211415 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0)) tree6_s0_27 balls_s0_27 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_28 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((206158430208), (206158430208), 291552047998)]
theorem tree6_s0_28 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_28) = true := by decide +kernel
theorem ball_s0_28_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1123706270430 1124758211415 1065949978656 1072696497508 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_28_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 886859749196 901036541101 1123706270430 1124758211415 1065949978656 1072696497508 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_28_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1123706270430 1124758211415 1065949978656 1072696497508 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_28_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (206158430208) (206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1123706270430 1124758211415 1065949978656 1072696497508 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_28 : forall x, x ∈ Lsq_s0_28 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 886859749196 901036541101 1123706270430 1124758211415 1065949978656 1072696497508 (-6871947674) 0 (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_28_0, List.forall_mem_cons.mpr ⟨ball_s0_28_1, List.forall_mem_cons.mpr ⟨ball_s0_28_2, List.forall_mem_cons.mpr ⟨ball_s0_28_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_28 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 886859749196 901036541101 1123706270430 1124758211415 1065949978656 1072696497508 (-6871947674) 0 (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_28 ((Box.mk 886859749196 901036541101 1123706270430 1124758211415 1065949978656 1072696497508 (-6871947674) 0 (-6871947674) 0)) tree6_s0_28 balls_s0_28 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_29 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((206158430208), (206158430208), 291552047998)]
theorem tree6_s0_29 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_29) = true := by decide +kernel
theorem ball_s0_29_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1122654329445 1123706270430 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_29_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 901036541101 915213333006 1122654329445 1123706270430 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_29_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1122654329445 1123706270430 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_29_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (206158430208) (206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1122654329445 1123706270430 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_29 : forall x, x ∈ Lsq_s0_29 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 901036541101 915213333006 1122654329445 1123706270430 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_29_0, List.forall_mem_cons.mpr ⟨ball_s0_29_1, List.forall_mem_cons.mpr ⟨ball_s0_29_2, List.forall_mem_cons.mpr ⟨ball_s0_29_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_29 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 901036541101 915213333006 1122654329445 1123706270430 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_29 ((Box.mk 901036541101 915213333006 1122654329445 1123706270430 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0)) tree6_s0_29 balls_s0_29 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_30 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((206158430208), (206158430208), 291552047998)]
theorem tree6_s0_30 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_30) = true := by decide +kernel
theorem ball_s0_30_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1122654329445 1123706270430 1065949978656 1072696497508 (-6871947674) 0 (-13743895348) (-6871947674))) = true := by decide +kernel
theorem ball_s0_30_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 901036541101 915213333006 1122654329445 1123706270430 1065949978656 1072696497508 (-6871947674) 0 (-13743895348) (-6871947674))) = true := by decide +kernel
theorem ball_s0_30_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1122654329445 1123706270430 1065949978656 1072696497508 (-6871947674) 0 (-13743895348) (-6871947674))) = true := by decide +kernel
theorem ball_s0_30_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (206158430208) (206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1122654329445 1123706270430 1065949978656 1072696497508 (-6871947674) 0 (-13743895348) (-6871947674))) = true := by decide +kernel
theorem balls_s0_30 : forall x, x ∈ Lsq_s0_30 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 901036541101 915213333006 1122654329445 1123706270430 1065949978656 1072696497508 (-6871947674) 0 (-13743895348) (-6871947674))) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_30_0, List.forall_mem_cons.mpr ⟨ball_s0_30_1, List.forall_mem_cons.mpr ⟨ball_s0_30_2, List.forall_mem_cons.mpr ⟨ball_s0_30_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_30 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 901036541101 915213333006 1122654329445 1123706270430 1065949978656 1072696497508 (-6871947674) 0 (-13743895348) (-6871947674)) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_30 ((Box.mk 901036541101 915213333006 1122654329445 1123706270430 1065949978656 1072696497508 (-6871947674) 0 (-13743895348) (-6871947674))) tree6_s0_30 balls_s0_30 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_31 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((206158430208), (206158430208), 291552047998)]
theorem tree6_s0_31 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_31) = true := by decide +kernel
theorem ball_s0_31_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1123706270430 1124758211415 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_31_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 901036541101 915213333006 1123706270430 1124758211415 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_31_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1123706270430 1124758211415 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_31_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (206158430208) (206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1123706270430 1124758211415 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_31 : forall x, x ∈ Lsq_s0_31 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 901036541101 915213333006 1123706270430 1124758211415 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_31_0, List.forall_mem_cons.mpr ⟨ball_s0_31_1, List.forall_mem_cons.mpr ⟨ball_s0_31_2, List.forall_mem_cons.mpr ⟨ball_s0_31_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_31 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 901036541101 915213333006 1123706270430 1124758211415 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_31 ((Box.mk 901036541101 915213333006 1123706270430 1124758211415 1065949978656 1072696497508 (-13743895348) (-6871947674) (-6871947674) 0)) tree6_s0_31 balls_s0_31 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_32 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((206158430208), (206158430208), 291552047998)]
theorem tree6_s0_32 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_32) = true := by decide +kernel
theorem ball_s0_32_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1123706270430 1124758211415 1065949978656 1072696497508 (-6871947674) 0 (-13743895348) (-6871947674))) = true := by decide +kernel
theorem ball_s0_32_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 901036541101 915213333006 1123706270430 1124758211415 1065949978656 1072696497508 (-6871947674) 0 (-13743895348) (-6871947674))) = true := by decide +kernel
theorem ball_s0_32_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1123706270430 1124758211415 1065949978656 1072696497508 (-6871947674) 0 (-13743895348) (-6871947674))) = true := by decide +kernel
theorem ball_s0_32_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (206158430208) (206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1123706270430 1124758211415 1065949978656 1072696497508 (-6871947674) 0 (-13743895348) (-6871947674))) = true := by decide +kernel
theorem balls_s0_32 : forall x, x ∈ Lsq_s0_32 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 901036541101 915213333006 1123706270430 1124758211415 1065949978656 1072696497508 (-6871947674) 0 (-13743895348) (-6871947674))) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_32_0, List.forall_mem_cons.mpr ⟨ball_s0_32_1, List.forall_mem_cons.mpr ⟨ball_s0_32_2, List.forall_mem_cons.mpr ⟨ball_s0_32_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_32 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 901036541101 915213333006 1123706270430 1124758211415 1065949978656 1072696497508 (-6871947674) 0 (-13743895348) (-6871947674)) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_32 ((Box.mk 901036541101 915213333006 1123706270430 1124758211415 1065949978656 1072696497508 (-6871947674) 0 (-13743895348) (-6871947674))) tree6_s0_32 balls_s0_32 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_33 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((206158430208), (206158430208), 291552047998)]
theorem tree6_s0_33 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_33) = true := by decide +kernel
theorem ball_s0_33_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1123706270430 1124758211415 1065949978656 1072696497508 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_33_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 901036541101 915213333006 1123706270430 1124758211415 1065949978656 1072696497508 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_33_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1123706270430 1124758211415 1065949978656 1072696497508 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_33_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (206158430208) (206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1123706270430 1124758211415 1065949978656 1072696497508 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_33 : forall x, x ∈ Lsq_s0_33 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 901036541101 915213333006 1123706270430 1124758211415 1065949978656 1072696497508 (-6871947674) 0 (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_33_0, List.forall_mem_cons.mpr ⟨ball_s0_33_1, List.forall_mem_cons.mpr ⟨ball_s0_33_2, List.forall_mem_cons.mpr ⟨ball_s0_33_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_33 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 901036541101 915213333006 1123706270430 1124758211415 1065949978656 1072696497508 (-6871947674) 0 (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_33 ((Box.mk 901036541101 915213333006 1123706270430 1124758211415 1065949978656 1072696497508 (-6871947674) 0 (-6871947674) 0)) tree6_s0_33 balls_s0_33 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_34 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((206158430208), (206158430208), 291552047998)]
theorem tree6_s0_34 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_34) = true := by decide +kernel
theorem ball_s0_34_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1122654329445 1123706270430 1072696497508 1079443016361 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_34_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 901036541101 915213333006 1122654329445 1123706270430 1072696497508 1079443016361 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_34_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1122654329445 1123706270430 1072696497508 1079443016361 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_34_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (206158430208) (206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1122654329445 1123706270430 1072696497508 1079443016361 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_34 : forall x, x ∈ Lsq_s0_34 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 901036541101 915213333006 1122654329445 1123706270430 1072696497508 1079443016361 (-13743895348) (-6871947674) (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_34_0, List.forall_mem_cons.mpr ⟨ball_s0_34_1, List.forall_mem_cons.mpr ⟨ball_s0_34_2, List.forall_mem_cons.mpr ⟨ball_s0_34_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_34 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 901036541101 915213333006 1122654329445 1123706270430 1072696497508 1079443016361 (-13743895348) (-6871947674) (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_34 ((Box.mk 901036541101 915213333006 1122654329445 1123706270430 1072696497508 1079443016361 (-13743895348) (-6871947674) (-6871947674) 0)) tree6_s0_34 balls_s0_34 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_35 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((206158430208), (206158430208), 291552047998)]
theorem tree6_s0_35 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_35) = true := by decide +kernel
theorem ball_s0_35_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1122654329445 1123706270430 1072696497508 1079443016361 (-6871947674) 0 (-13743895348) (-6871947674))) = true := by decide +kernel
theorem ball_s0_35_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 901036541101 915213333006 1122654329445 1123706270430 1072696497508 1079443016361 (-6871947674) 0 (-13743895348) (-6871947674))) = true := by decide +kernel
theorem ball_s0_35_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1122654329445 1123706270430 1072696497508 1079443016361 (-6871947674) 0 (-13743895348) (-6871947674))) = true := by decide +kernel
theorem ball_s0_35_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (206158430208) (206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1122654329445 1123706270430 1072696497508 1079443016361 (-6871947674) 0 (-13743895348) (-6871947674))) = true := by decide +kernel
theorem balls_s0_35 : forall x, x ∈ Lsq_s0_35 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 901036541101 915213333006 1122654329445 1123706270430 1072696497508 1079443016361 (-6871947674) 0 (-13743895348) (-6871947674))) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_35_0, List.forall_mem_cons.mpr ⟨ball_s0_35_1, List.forall_mem_cons.mpr ⟨ball_s0_35_2, List.forall_mem_cons.mpr ⟨ball_s0_35_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_35 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 901036541101 915213333006 1122654329445 1123706270430 1072696497508 1079443016361 (-6871947674) 0 (-13743895348) (-6871947674)) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_35 ((Box.mk 901036541101 915213333006 1122654329445 1123706270430 1072696497508 1079443016361 (-6871947674) 0 (-13743895348) (-6871947674))) tree6_s0_35 balls_s0_35 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_36 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((103079215104), (103079215104), 145776023999)]
theorem tree6_s0_36 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_36) = true := by decide +kernel
theorem ball_s0_36_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1127914034370 1128965975355 1032217384395 1038963903247 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_36_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 872682957291 886859749196 1127914034370 1128965975355 1032217384395 1038963903247 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_36_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1127914034370 1128965975355 1032217384395 1038963903247 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_36_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (103079215104) 145776023999 ((Box.mk 872682957291 886859749196 1127914034370 1128965975355 1032217384395 1038963903247 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_36 : forall x, x ∈ Lsq_s0_36 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 872682957291 886859749196 1127914034370 1128965975355 1032217384395 1038963903247 (-13743895348) (-6871947674) (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_36_0, List.forall_mem_cons.mpr ⟨ball_s0_36_1, List.forall_mem_cons.mpr ⟨ball_s0_36_2, List.forall_mem_cons.mpr ⟨ball_s0_36_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_36 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 872682957291 886859749196 1127914034370 1128965975355 1032217384395 1038963903247 (-13743895348) (-6871947674) (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_36 ((Box.mk 872682957291 886859749196 1127914034370 1128965975355 1032217384395 1038963903247 (-13743895348) (-6871947674) (-6871947674) 0)) tree6_s0_36 balls_s0_36 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_37 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((206158430208), (206158430208), 291552047998)]
theorem tree6_s0_37 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_37) = true := by decide +kernel
theorem ball_s0_37_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1126336122892 1126862093385 1045710422099 1049083681525 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_37_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 872682957291 886859749196 1126336122892 1126862093385 1045710422099 1049083681525 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_37_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1126336122892 1126862093385 1045710422099 1049083681525 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_37_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (206158430208) (206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1126336122892 1126862093385 1045710422099 1049083681525 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_37 : forall x, x ∈ Lsq_s0_37 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 872682957291 886859749196 1126336122892 1126862093385 1045710422099 1049083681525 (-13743895348) (-6871947674) (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_37_0, List.forall_mem_cons.mpr ⟨ball_s0_37_1, List.forall_mem_cons.mpr ⟨ball_s0_37_2, List.forall_mem_cons.mpr ⟨ball_s0_37_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_37 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 872682957291 886859749196 1126336122892 1126862093385 1045710422099 1049083681525 (-13743895348) (-6871947674) (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_37 ((Box.mk 872682957291 886859749196 1126336122892 1126862093385 1045710422099 1049083681525 (-13743895348) (-6871947674) (-6871947674) 0)) tree6_s0_37 balls_s0_37 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_38 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((206158430208), (206158430208), 291552047998)]
theorem tree6_s0_38 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_38) = true := by decide +kernel
theorem ball_s0_38_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1125810152400 1126336122892 1049083681525 1052456940952 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_38_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 872682957291 886859749196 1125810152400 1126336122892 1049083681525 1052456940952 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_38_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1125810152400 1126336122892 1049083681525 1052456940952 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_38_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (206158430208) (206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1125810152400 1126336122892 1049083681525 1052456940952 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_38 : forall x, x ∈ Lsq_s0_38 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 872682957291 886859749196 1125810152400 1126336122892 1049083681525 1052456940952 (-6871947674) 0 (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_38_0, List.forall_mem_cons.mpr ⟨ball_s0_38_1, List.forall_mem_cons.mpr ⟨ball_s0_38_2, List.forall_mem_cons.mpr ⟨ball_s0_38_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_38 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 872682957291 886859749196 1125810152400 1126336122892 1049083681525 1052456940952 (-6871947674) 0 (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_38 ((Box.mk 872682957291 886859749196 1125810152400 1126336122892 1049083681525 1052456940952 (-6871947674) 0 (-6871947674) 0)) tree6_s0_38 balls_s0_38 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_39 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((206158430208), (206158430208), 291552047998)]
theorem tree6_s0_39 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_39) = true := by decide +kernel
theorem ball_s0_39_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1126336122892 1126862093385 1049083681525 1052456940952 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_39_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 872682957291 886859749196 1126336122892 1126862093385 1049083681525 1052456940952 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_39_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1126336122892 1126862093385 1049083681525 1052456940952 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_39_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (206158430208) (206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1126336122892 1126862093385 1049083681525 1052456940952 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_39 : forall x, x ∈ Lsq_s0_39 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 872682957291 886859749196 1126336122892 1126862093385 1049083681525 1052456940952 (-6871947674) 0 (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_39_0, List.forall_mem_cons.mpr ⟨ball_s0_39_1, List.forall_mem_cons.mpr ⟨ball_s0_39_2, List.forall_mem_cons.mpr ⟨ball_s0_39_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_39 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 872682957291 886859749196 1126336122892 1126862093385 1049083681525 1052456940952 (-6871947674) 0 (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_39 ((Box.mk 872682957291 886859749196 1126336122892 1126862093385 1049083681525 1052456940952 (-6871947674) 0 (-6871947674) 0)) tree6_s0_39 balls_s0_39 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_40 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((206158430208), (206158430208), 291552047998)]
theorem tree6_s0_40 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_40) = true := by decide +kernel
theorem ball_s0_40_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1126336122892 1126862093385 1049083681525 1052456940952 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_40_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 886859749196 901036541101 1126336122892 1126862093385 1049083681525 1052456940952 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_40_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1126336122892 1126862093385 1049083681525 1052456940952 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_40_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (206158430208) (206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1126336122892 1126862093385 1049083681525 1052456940952 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_40 : forall x, x ∈ Lsq_s0_40 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 886859749196 901036541101 1126336122892 1126862093385 1049083681525 1052456940952 (-13743895348) (-6871947674) (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_40_0, List.forall_mem_cons.mpr ⟨ball_s0_40_1, List.forall_mem_cons.mpr ⟨ball_s0_40_2, List.forall_mem_cons.mpr ⟨ball_s0_40_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_40 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 886859749196 901036541101 1126336122892 1126862093385 1049083681525 1052456940952 (-13743895348) (-6871947674) (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_40 ((Box.mk 886859749196 901036541101 1126336122892 1126862093385 1049083681525 1052456940952 (-13743895348) (-6871947674) (-6871947674) 0)) tree6_s0_40 balls_s0_40 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_41 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((206158430208), (206158430208), 291552047998)]
theorem tree6_s0_41 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_41) = true := by decide +kernel
theorem ball_s0_41_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1126336122892 1126862093385 1049083681525 1052456940952 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_41_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 886859749196 901036541101 1126336122892 1126862093385 1049083681525 1052456940952 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_41_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1126336122892 1126862093385 1049083681525 1052456940952 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_41_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (206158430208) (206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1126336122892 1126862093385 1049083681525 1052456940952 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_41 : forall x, x ∈ Lsq_s0_41 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 886859749196 901036541101 1126336122892 1126862093385 1049083681525 1052456940952 (-6871947674) 0 (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_41_0, List.forall_mem_cons.mpr ⟨ball_s0_41_1, List.forall_mem_cons.mpr ⟨ball_s0_41_2, List.forall_mem_cons.mpr ⟨ball_s0_41_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_41 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 886859749196 901036541101 1126336122892 1126862093385 1049083681525 1052456940952 (-6871947674) 0 (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_41 ((Box.mk 886859749196 901036541101 1126336122892 1126862093385 1049083681525 1052456940952 (-6871947674) 0 (-6871947674) 0)) tree6_s0_41 balls_s0_41 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_42 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((206158430208), (206158430208), 291552047998)]
theorem tree6_s0_42 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_42) = true := by decide +kernel
theorem ball_s0_42_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1125810152400 1126862093385 1045710422099 1052456940952 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_42_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 901036541101 915213333006 1125810152400 1126862093385 1045710422099 1052456940952 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_42_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1125810152400 1126862093385 1045710422099 1052456940952 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_42_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (206158430208) (206158430208) 291552047998 ((Box.mk 901036541101 915213333006 1125810152400 1126862093385 1045710422099 1052456940952 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_42 : forall x, x ∈ Lsq_s0_42 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 901036541101 915213333006 1125810152400 1126862093385 1045710422099 1052456940952 (-13743895348) (-6871947674) (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_42_0, List.forall_mem_cons.mpr ⟨ball_s0_42_1, List.forall_mem_cons.mpr ⟨ball_s0_42_2, List.forall_mem_cons.mpr ⟨ball_s0_42_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_42 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 901036541101 915213333006 1125810152400 1126862093385 1045710422099 1052456940952 (-13743895348) (-6871947674) (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_42 ((Box.mk 901036541101 915213333006 1125810152400 1126862093385 1045710422099 1052456940952 (-13743895348) (-6871947674) (-6871947674) 0)) tree6_s0_42 balls_s0_42 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_43 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((103079215104), (103079215104), 145776023999)]
theorem tree6_s0_43 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_43) = true := by decide +kernel
theorem ball_s0_43_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1126862093385 1127914034370 1038963903247 1045710422099 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_43_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 872682957291 886859749196 1126862093385 1127914034370 1038963903247 1045710422099 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_43_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1126862093385 1127914034370 1038963903247 1045710422099 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_43_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (103079215104) 145776023999 ((Box.mk 872682957291 886859749196 1126862093385 1127914034370 1038963903247 1045710422099 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_43 : forall x, x ∈ Lsq_s0_43 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 872682957291 886859749196 1126862093385 1127914034370 1038963903247 1045710422099 (-13743895348) (-6871947674) (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_43_0, List.forall_mem_cons.mpr ⟨ball_s0_43_1, List.forall_mem_cons.mpr ⟨ball_s0_43_2, List.forall_mem_cons.mpr ⟨ball_s0_43_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_43 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 872682957291 886859749196 1126862093385 1127914034370 1038963903247 1045710422099 (-13743895348) (-6871947674) (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_43 ((Box.mk 872682957291 886859749196 1126862093385 1127914034370 1038963903247 1045710422099 (-13743895348) (-6871947674) (-6871947674) 0)) tree6_s0_43 balls_s0_43 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_44 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((206158430208), (206158430208), 291552047998)]
theorem tree6_s0_44 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_44) = true := by decide +kernel
theorem ball_s0_44_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1126862093385 1127914034370 1038963903247 1045710422099 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_44_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 872682957291 886859749196 1126862093385 1127914034370 1038963903247 1045710422099 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_44_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1126862093385 1127914034370 1038963903247 1045710422099 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_44_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (206158430208) (206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1126862093385 1127914034370 1038963903247 1045710422099 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_44 : forall x, x ∈ Lsq_s0_44 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 872682957291 886859749196 1126862093385 1127914034370 1038963903247 1045710422099 (-6871947674) 0 (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_44_0, List.forall_mem_cons.mpr ⟨ball_s0_44_1, List.forall_mem_cons.mpr ⟨ball_s0_44_2, List.forall_mem_cons.mpr ⟨ball_s0_44_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_44 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 872682957291 886859749196 1126862093385 1127914034370 1038963903247 1045710422099 (-6871947674) 0 (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_44 ((Box.mk 872682957291 886859749196 1126862093385 1127914034370 1038963903247 1045710422099 (-6871947674) 0 (-6871947674) 0)) tree6_s0_44 balls_s0_44 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_45 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((103079215104), (103079215104), 145776023999)]
theorem tree6_s0_45 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_45) = true := by decide +kernel
theorem ball_s0_45_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1126862093385 1127914034370 1038963903247 1045710422099 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_45_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 886859749196 901036541101 1126862093385 1127914034370 1038963903247 1045710422099 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_45_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1126862093385 1127914034370 1038963903247 1045710422099 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_45_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (103079215104) 145776023999 ((Box.mk 886859749196 901036541101 1126862093385 1127914034370 1038963903247 1045710422099 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_45 : forall x, x ∈ Lsq_s0_45 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 886859749196 901036541101 1126862093385 1127914034370 1038963903247 1045710422099 (-13743895348) (-6871947674) (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_45_0, List.forall_mem_cons.mpr ⟨ball_s0_45_1, List.forall_mem_cons.mpr ⟨ball_s0_45_2, List.forall_mem_cons.mpr ⟨ball_s0_45_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_45 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 886859749196 901036541101 1126862093385 1127914034370 1038963903247 1045710422099 (-13743895348) (-6871947674) (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_45 ((Box.mk 886859749196 901036541101 1126862093385 1127914034370 1038963903247 1045710422099 (-13743895348) (-6871947674) (-6871947674) 0)) tree6_s0_45 balls_s0_45 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_46 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((103079215104), (103079215104), 145776023999)]
theorem tree6_s0_46 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_46) = true := by decide +kernel
theorem ball_s0_46_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1127914034370 1128965975355 1038963903247 1045710422099 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_46_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 872682957291 886859749196 1127914034370 1128965975355 1038963903247 1045710422099 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_46_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1127914034370 1128965975355 1038963903247 1045710422099 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_46_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (103079215104) 145776023999 ((Box.mk 872682957291 886859749196 1127914034370 1128965975355 1038963903247 1045710422099 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_46 : forall x, x ∈ Lsq_s0_46 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 872682957291 886859749196 1127914034370 1128965975355 1038963903247 1045710422099 (-13743895348) (-6871947674) (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_46_0, List.forall_mem_cons.mpr ⟨ball_s0_46_1, List.forall_mem_cons.mpr ⟨ball_s0_46_2, List.forall_mem_cons.mpr ⟨ball_s0_46_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_46 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 872682957291 886859749196 1127914034370 1128965975355 1038963903247 1045710422099 (-13743895348) (-6871947674) (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_46 ((Box.mk 872682957291 886859749196 1127914034370 1128965975355 1038963903247 1045710422099 (-13743895348) (-6871947674) (-6871947674) 0)) tree6_s0_46 balls_s0_46 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_47 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((103079215104), (103079215104), 145776023999)]
theorem tree6_s0_47 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_47) = true := by decide +kernel
theorem ball_s0_47_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1127914034370 1128965975355 1038963903247 1045710422099 (-6871947674) 0 (-13743895348) (-6871947674))) = true := by decide +kernel
theorem ball_s0_47_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 872682957291 886859749196 1127914034370 1128965975355 1038963903247 1045710422099 (-6871947674) 0 (-13743895348) (-6871947674))) = true := by decide +kernel
theorem ball_s0_47_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1127914034370 1128965975355 1038963903247 1045710422099 (-6871947674) 0 (-13743895348) (-6871947674))) = true := by decide +kernel
theorem ball_s0_47_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (103079215104) 145776023999 ((Box.mk 872682957291 886859749196 1127914034370 1128965975355 1038963903247 1045710422099 (-6871947674) 0 (-13743895348) (-6871947674))) = true := by decide +kernel
theorem balls_s0_47 : forall x, x ∈ Lsq_s0_47 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 872682957291 886859749196 1127914034370 1128965975355 1038963903247 1045710422099 (-6871947674) 0 (-13743895348) (-6871947674))) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_47_0, List.forall_mem_cons.mpr ⟨ball_s0_47_1, List.forall_mem_cons.mpr ⟨ball_s0_47_2, List.forall_mem_cons.mpr ⟨ball_s0_47_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_47 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 872682957291 886859749196 1127914034370 1128965975355 1038963903247 1045710422099 (-6871947674) 0 (-13743895348) (-6871947674)) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_47 ((Box.mk 872682957291 886859749196 1127914034370 1128965975355 1038963903247 1045710422099 (-6871947674) 0 (-13743895348) (-6871947674))) tree6_s0_47 balls_s0_47 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_48 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((206158430208), (206158430208), 291552047998)]
theorem tree6_s0_48 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_48) = true := by decide +kernel
theorem ball_s0_48_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1127914034370 1128965975355 1038963903247 1045710422099 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_48_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 872682957291 886859749196 1127914034370 1128965975355 1038963903247 1045710422099 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_48_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1127914034370 1128965975355 1038963903247 1045710422099 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_48_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (206158430208) (206158430208) 291552047998 ((Box.mk 872682957291 886859749196 1127914034370 1128965975355 1038963903247 1045710422099 (-6871947674) 0 (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_48 : forall x, x ∈ Lsq_s0_48 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 872682957291 886859749196 1127914034370 1128965975355 1038963903247 1045710422099 (-6871947674) 0 (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_48_0, List.forall_mem_cons.mpr ⟨ball_s0_48_1, List.forall_mem_cons.mpr ⟨ball_s0_48_2, List.forall_mem_cons.mpr ⟨ball_s0_48_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_48 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 872682957291 886859749196 1127914034370 1128965975355 1038963903247 1045710422099 (-6871947674) 0 (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_48 ((Box.mk 872682957291 886859749196 1127914034370 1128965975355 1038963903247 1045710422099 (-6871947674) 0 (-6871947674) 0)) tree6_s0_48 balls_s0_48 p s t psi Y hW hF hB hlam

noncomputable def Lsq_s0_49 : List (Int × Int × Nat) := [((-206158430208), (-206158430208), 291552047998), ((103079215104), (-103079215104), 145776023999), ((-206158430208), (206158430208), 291552047998), ((103079215104), (103079215104), 145776023999)]
theorem tree6_s0_49 : Smale6AllMasses.CaseIpB2.NSO2.W0A.LamQ6.lamSearch6OK (memKill Lsq_s0_49) = true := by decide +kernel
theorem ball_s0_49_0 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (-206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1127914034370 1128965975355 1038963903247 1045710422099 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_49_1 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (-103079215104) 145776023999 ((Box.mk 886859749196 901036541101 1127914034370 1128965975355 1038963903247 1045710422099 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_49_2 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (-206158430208) (206158430208) 291552047998 ((Box.mk 886859749196 901036541101 1127914034370 1128965975355 1038963903247 1045710422099 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem ball_s0_49_3 : Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL (103079215104) (103079215104) 145776023999 ((Box.mk 886859749196 901036541101 1127914034370 1128965975355 1038963903247 1045710422099 (-13743895348) (-6871947674) (-6871947674) 0)) = true := by decide +kernel
theorem balls_s0_49 : forall x, x ∈ Lsq_s0_49 -> Smale6AllMasses.CaseIpB2.NSO2.ChkO1pg3H4LF.boxCheckAllL x.1 x.2.1 x.2.2 ((Box.mk 886859749196 901036541101 1127914034370 1128965975355 1038963903247 1045710422099 (-13743895348) (-6871947674) (-6871947674) 0)) = true :=
  List.forall_mem_cons.mpr ⟨ball_s0_49_0, List.forall_mem_cons.mpr ⟨ball_s0_49_1, List.forall_mem_cons.mpr ⟨ball_s0_49_2, List.forall_mem_cons.mpr ⟨ball_s0_49_3, List.forall_mem_nil _⟩⟩⟩⟩
theorem lamKill_s0_49 : forall e, Nat.testBit 255 e = true -> KillOKW0b 6 (FibO true) RegL (Box.mk 886859749196 901036541101 1127914034370 1128965975355 1038963903247 1045710422099 (-13743895348) (-6871947674) (-6871947674) 0) := by
  intro _ _ p hnR s t psi Y hW hF hB
  unfold RegL at hnR
  apply hnR
  intro hT
  obtain ⟨_, _, _, hk6, _⟩ := hT
  obtain ⟨hmuY, _⟩ := o_fib true p Y hF
  rw [hmuY] at hk6
  have hlam : norm (kappaW true p / Y) <= 1 / 6 := by
    rw [norm_div]
    rcases (norm_nonneg Y).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_iff₀ hpos]; linarith
  exact Smale6AllMasses.CaseIpB2.NSO2.LamSplitOF.split6_H4p Lsq_s0_49 ((Box.mk 886859749196 901036541101 1127914034370 1128965975355 1038963903247 1045710422099 (-13743895348) (-6871947674) (-6871947674) 0)) tree6_s0_49 balls_s0_49 p s t psi Y hW hF hB hlam

end Smale6AllMasses.CaseIpB2.NSO2.W0A.L_a_p_o

import B4PINL1.HFaceRoot
import P1B4H1.HFBridge
import P1B4H1.HFSub
import P1B4H1.EPX.P2S0A04857S_EI
import P1B4H1.EPX.P2S0A04857S_EO
import RWKB4T.QE1.R0_10_11.W
import RWKB4T.QE1.R1_10_11.W
import RWKB4T.QF1.R0_10_10
import RWKB4T.QF1.R0_10_11
import RWKB4T.QF1.R0_9_10
import RWKB4T.QF1.R0_9_11
import RWKB4T.QF1.R1_10_10
import RWKB4T.QF1.R1_10_11
import RWKB4T.QF1.R1_9_10
import RWKB4T.QF1.R1_9_11

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-! P1B4H1.EPH.P2S0A04857S_H (p1clsB4h1 py/sheet/hface_emit_v2.py): `hface` of closed S_0 END piece P2S0A04857S (b4pinL1 B4PINL1.HFaceRoot): face zeros of the inner part lie in the window of its leaf records, the outer part has none; the four other classes from FULL-census root modules (rwkill1 QF / QH) and all-g leaf censuses, translated from P1B4H1.EPX.P2S0A04857S_G (8 bullets). -/

namespace P1B4H1.EPH.P2S0A04857S_H

open HA1.GK L8B.F1.Iv P1CN.B4 P1CN.B4.Cert C143CORNR.NK.U0PParam GBC127A1.TP U1H2.TGen P1B4H1.IC P1B4H1.SK P1B4H1.SK13 P1B4H1.TR P1B4H1.CP P1B4H1.PS P1B4H1.S0E P1B4H1.S0P P1B4H1.S0O P1B4H1.S0R2 P1B4H1.S0RT

/-- FULL censuses (no `RegY`) of the four non-escaping classes on every root box of the piece -/
theorem hTF : ∀ r, B4PINL1.RootFOK (P1B4H1.EPX.P2S0A04857S_R.rlo r) (P1B4H1.EPX.P2S0A04857S_R.rhi r) := by
  intro r
  fin_cases r
  · exact P1B4H1.HFB.rootFOK_of_QF _ _ RWKB4T.QF1.R0_9_10.root_FC1w RWKB4T.QF1.R0_9_10.root_FCw1 RWKB4T.QF1.R0_9_10.root_FCww RWKB4T.QF1.R0_9_10.root_FCww2
  · exact P1B4H1.HFB.rootFOK_of_QF _ _ RWKB4T.QF1.R0_9_11.root_FC1w RWKB4T.QF1.R0_9_11.root_FCw1 RWKB4T.QF1.R0_9_11.root_FCww RWKB4T.QF1.R0_9_11.root_FCww2
  · exact P1B4H1.HFB.rootFOK_of_QF _ _ RWKB4T.QF1.R0_10_10.root_FC1w RWKB4T.QF1.R0_10_10.root_FCw1 RWKB4T.QF1.R0_10_10.root_FCww RWKB4T.QF1.R0_10_10.root_FCww2
  · exact P1B4H1.HFS.rootFOK_of_fq _ _
      (P1B4H1.HFS.fq_of_sub 1 om ![1099511627776, 2615094099968, 2851780337664] ![1199025930240, 2851780337664, 3109888512000] _ _ (by decide) RWKB4T.QF1.R0_10_11.root_FC1w)
      (P1B4H1.HFS.fq_of_leaf om 1 _ _ RWKB4T.QE1.R0_10_11.Cw1.L00.pc RWKB4T.QE1.R0_10_11.Cw1.L00.h RWKB4T.SC (by decide +kernel) _ (by norm_cast) (by decide +kernel) RWKB4T.QE1.R0_10_11.W.censusAll_Cw1_L00)
      (P1B4H1.HFS.fq_of_sub om om ![1099511627776, 2615094099968, 2851780337664] ![1199025930240, 2851780337664, 3109888512000] _ _ (by decide) RWKB4T.QF1.R0_10_11.root_FCww)
      (P1B4H1.HFS.fq_of_sub om (om ^ 2) ![1099511627776, 2615094099968, 2851780337664] ![1199025930240, 2851780337664, 3109888512000] _ _ (by decide) RWKB4T.QF1.R0_10_11.root_FCww2)
  · exact P1B4H1.HFB.rootFOK_of_QF _ _ RWKB4T.QF1.R1_9_10.root_FC1w RWKB4T.QF1.R1_9_10.root_FCw1 RWKB4T.QF1.R1_9_10.root_FCww RWKB4T.QF1.R1_9_10.root_FCww2
  · exact P1B4H1.HFB.rootFOK_of_QF _ _ RWKB4T.QF1.R1_9_11.root_FC1w RWKB4T.QF1.R1_9_11.root_FCw1 RWKB4T.QF1.R1_9_11.root_FCww RWKB4T.QF1.R1_9_11.root_FCww2
  · exact P1B4H1.HFB.rootFOK_of_QF _ _ RWKB4T.QF1.R1_10_10.root_FC1w RWKB4T.QF1.R1_10_10.root_FCw1 RWKB4T.QF1.R1_10_10.root_FCww RWKB4T.QF1.R1_10_10.root_FCww2
  · exact P1B4H1.HFS.rootFOK_of_fq _ _
      (P1B4H1.HFS.fq_of_sub 1 om ![1199025930240, 2615094099968, 2851780337664] ![1307547049984, 2851780337664, 3109888512000] _ _ (by decide) RWKB4T.QF1.R1_10_11.root_FC1w)
      (P1B4H1.HFS.fq_of_leaf om 1 _ _ RWKB4T.QE1.R1_10_11.Cw1.L000.pc RWKB4T.QE1.R1_10_11.Cw1.L000.h RWKB4T.SC (by decide +kernel) _ (by norm_cast) (by decide +kernel) RWKB4T.QE1.R1_10_11.W.censusAll_Cw1_L000)
      (P1B4H1.HFS.fq_of_sub om om ![1199025930240, 2615094099968, 2851780337664] ![1307547049984, 2851780337664, 3109888512000] _ _ (by decide) RWKB4T.QF1.R1_10_11.root_FCww)
      (P1B4H1.HFS.fq_of_sub om (om ^ 2) ![1199025930240, 2615094099968, 2851780337664] ![1307547049984, 2851780337664, 3109888512000] _ _ (by decide) RWKB4T.QF1.R1_10_11.root_FCww2)

/-- **`hface`, inner part**: every `κ = 0` U0P face zero at a mass of the inner part lies in the window of the leaf records -/
theorem hface_in : ∀ ρ ∈ MPcR2 P1B4H1.EPX.P2S0A04857S_EI.σE ((1 : ℝ) / 1) (174865683270492254896128) (186994936885336233476096) (393177661958106266992640) P1B4H1.EPX.P2S0A04857_M.pc P1B4H1.EPX.P2S0A04857_M.h (![] : Fin 0 → List Int) ![] P1B4H1.EPX.P2S0A04857S_EI.Dk P1B4H1.EPX.P2S0A04857S_R.rlo P1B4H1.EPX.P2S0A04857S_R.rhi, ∀ w : Fin 9 → ℂ, w 8 = nOf P1B4H1.EPX.P2S0A04857S_EI.σE ((1 : ℝ) / 1) ρ →
    FrowsK scP (tOf P1B4H1.EPX.P2S0A04857S_EI.σE ((1 : ℝ) / 1) ρ, 0) w = 0 → P1CN2B3R3.WinU0.NUw scP (tOf P1B4H1.EPX.P2S0A04857S_EI.σE ((1 : ℝ) / 1) ρ) w →
    (tOf P1B4H1.EPX.P2S0A04857S_EI.σE ((1 : ℝ) / 1) ρ, (0 : ℂ), w) ∈ P1CN2B3R3.WinU0.WRU (fun k => B4PINL1.toRecU (recOf (P1B4H1.EPX.P2S0A04857S_EI.Dk k) (P1B4H1.EPX.P2S0A04857S_EI.lk k).bnum (P1B4H1.EPX.P2S0A04857S_EI.lk k).bden)) :=
  B4PINL1.hface_inRT P1B4H1.EPX.P2S0A04857S_EI.σE ((1 : ℝ) / 1) (by norm_num) (by norm_num) (1) (1) (by norm_num) (by norm_num) P1B4H1.EPX.P2S0A04857_X.D5 rfl rfl rfl P1B4H1.EPX.P2S0A04857_X.k5 P1B4H1.EPX.P2S0A04857_X.Z5 P1B4H1.EPX.P2S0A04857_X.z5 (by decide) (by decide) (174865683270492254896128) (186994936885336233476096) (393177661958106266992640) P1B4H1.EPX.P2S0A04857_M.pc P1B4H1.EPX.P2S0A04857_M.h P1B4H1.EPX.P2S0A04857_M.recs 1 P1B4H1.EPX.P2S0A04857_M.okE (by decide +kernel) (by decide) (by decide) (by decide) (by decide) P1B4H1.EPX.P2S0A04857_X.incl (by decide) P1B4H1.EPX.P2S0A04857S_EI.Dk P1B4H1.EPX.P2S0A04857S_EI.lk P1B4H1.EPX.P2S0A04857S_R.rlo P1B4H1.EPX.P2S0A04857S_R.rhi P1B4H1.EPX.P2S0A04857S_R.hrl hTF

/-- **`hface`, outer part**: no `κ = 0` U0P face zero at a mass of the outer part (any window) -/
theorem hface_out (W : Set ((ℝ × ℝ) × ℂ × (Fin 9 → ℂ))) : ∀ ρ ∈ MOutR2 P1B4H1.EPX.P2S0A04857S_EO.σE ((1 : ℝ) / 1) (174865683270492254896128) (186994936885336233476096) (393177661958106266992640) P1B4H1.EPX.P2S0A04857S_EO.pcO P1B4H1.EPX.P2S0A04857S_EO.hO P1B4H1.EPX.P2S0A04857S_R.rlo P1B4H1.EPX.P2S0A04857S_R.rhi, ∀ w : Fin 9 → ℂ, w 8 = nOf P1B4H1.EPX.P2S0A04857S_EO.σE ((1 : ℝ) / 1) ρ →
    FrowsK scP (tOf P1B4H1.EPX.P2S0A04857S_EO.σE ((1 : ℝ) / 1) ρ, 0) w = 0 → P1CN2B3R3.WinU0.NUw scP (tOf P1B4H1.EPX.P2S0A04857S_EO.σE ((1 : ℝ) / 1) ρ) w → (tOf P1B4H1.EPX.P2S0A04857S_EO.σE ((1 : ℝ) / 1) ρ, (0 : ℂ), w) ∈ W :=
  B4PINL1.hface_outRT P1B4H1.EPX.P2S0A04857S_EO.σE ((1 : ℝ) / 1) (by norm_num) (by norm_num) (1) (1) (by norm_num) (by norm_num) (174865683270492254896128) (186994936885336233476096) (393177661958106266992640) P1B4H1.EPX.P2S0A04857S_EO.pcO P1B4H1.EPX.P2S0A04857S_EO.hO P1B4H1.EPX.P2S0A04857S_EO.rsO P1B4H1.EPX.P2S0A04857S_EO.hkO (by intro i; fin_cases i <;> decide +kernel) P1B4H1.EPX.P2S0A04857S_EO.hlenO P1B4H1.EPX.P2S0A04857S_EO.hpc3O P1B4H1.EPX.P2S0A04857S_EO.hh3O P1B4H1.EPX.P2S0A04857S_R.rlo P1B4H1.EPX.P2S0A04857S_R.rhi P1B4H1.EPX.P2S0A04857S_R.hrl hTF W

end P1B4H1.EPH.P2S0A04857S_H

#print axioms P1B4H1.EPH.P2S0A04857S_H.hTF
#print axioms P1B4H1.EPH.P2S0A04857S_H.hface_in
#print axioms P1B4H1.EPH.P2S0A04857S_H.hface_out

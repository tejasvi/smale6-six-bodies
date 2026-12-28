import P1B4H1.HFW3K
import P1B4MIX1.CensC
import P1B4H1.EPX.P2S0A05144_EI
import P1B4H1.EPX.P2S0A05144_EO
import P1B4MIX1.MX.P2S0A05144_WK
import P1B4MIX1.MX.P2S0A05144_Ww1
import P1B4MIX1.MX.P2S0A05144_Www
import RWKB4T.QF1.R0_11_11
import RWKB4T.QF1.R1_11_11
import RWKB4T.QF1.R2_11_11

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-! P1B4H1.EPW.P2S0A05144_W (p1clsB4h1 py/sheet/hface_w3_emit_v1.py): W3 `hface` of closed S_0 END piece P2S0A05144 (piece P2S0A05144): face zeros of the inner part lie in the window of HFCG.L5 (leaf records + class-C kit records), of the outer part in that of the kit records; roots 0_11_11 1_11_11 2_11_11; kits: w1=P1B4MIX1.MX.P2S0A05144_Ww1 ww=P1B4MIX1.MX.P2S0A05144_Www. -/

namespace P1B4H1.EPW.P2S0A05144_W

open HA1.GK L8B.F1.Iv P1CN.B4 P1CN.B4.Cert C143CORNR.NK.U0PParam GBC127A1.TP U1H2.TGen P1B4H1.IC P1B4H1.SK P1B4H1.SK13 P1B4H1.TR P1B4H1.CP P1B4H1.PS P1B4H1.S0E P1B4H1.S0P P1B4H1.S0O P1B4H1.S0R2 P1B4H1.S0RT

/-- **W3 `hface`, inner part** -/
theorem hface_in : ∀ ρ ∈ MPcR2 P1B4H1.EPX.P2S0A05144_EI.σE ((1 : ℝ) / 1) (178591316162626015199232) (176156489903755472404480) (411409406932727705370624) P1B4H1.EPX.P2S0A05144_M.pc P1B4H1.EPX.P2S0A05144_M.h (![] : Fin 0 → List Int) ![] P1B4H1.EPX.P2S0A05144_EI.Dk P1B4H1.EPX.P2S0A05144_R.rlo P1B4H1.EPX.P2S0A05144_R.rhi, ∀ w : Fin 9 → ℂ, w 8 = nOf P1B4H1.EPX.P2S0A05144_EI.σE ((1 : ℝ) / 1) ρ →
    FrowsK scP (tOf P1B4H1.EPX.P2S0A05144_EI.σE ((1 : ℝ) / 1) ρ, 0) w = 0 → P1CN2B3R3.WinU0.NUw scP (tOf P1B4H1.EPX.P2S0A05144_EI.σE ((1 : ℝ) / 1) ρ) w →
    (tOf P1B4H1.EPX.P2S0A05144_EI.σE ((1 : ℝ) / 1) ρ, (0 : ℂ), w) ∈ P1CN2B3R3.WinU0.WRU (fun k => B4PINL1.toRecU (P1B4H1.HFCG.L5 (fun k => recOf (P1B4H1.EPX.P2S0A05144_EI.Dk k) (P1B4H1.EPX.P2S0A05144_EI.lk k).bnum (P1B4H1.EPX.P2S0A05144_EI.lk k).bden) P1B4MIX1.MX.P2S0A05144_Ww1.LC P1B4MIX1.MX.P2S0A05144_Ww1.LCc P1B4MIX1.MX.P2S0A05144_Www.LC P1B4MIX1.MX.P2S0A05144_Www.LCc k)) :=
  P1B4H1.HFW3.hface_inW3 P1B4H1.EPX.P2S0A05144_EI.σE ((1 : ℝ) / 1) (by norm_num) (by norm_num) (1) (1) (by norm_num) (by norm_num) P1B4H1.EPX.P2S0A05144_X.D5 rfl rfl rfl P1B4H1.EPX.P2S0A05144_X.k5 P1B4H1.EPX.P2S0A05144_X.Z5 P1B4H1.EPX.P2S0A05144_X.z5 (by decide) (by decide) (178591316162626015199232) (176156489903755472404480) (411409406932727705370624) P1B4H1.EPX.P2S0A05144_M.pc P1B4H1.EPX.P2S0A05144_M.h P1B4H1.EPX.P2S0A05144_M.recs 1 P1B4H1.EPX.P2S0A05144_M.okE (by decide +kernel) (by decide) (by decide) (by decide) (by decide) P1B4H1.EPX.P2S0A05144_X.incl (by decide) P1B4H1.EPX.P2S0A05144_EI.Dk P1B4H1.EPX.P2S0A05144_EI.lk P1B4H1.EPX.P2S0A05144_R.rlo P1B4H1.EPX.P2S0A05144_R.rhi P1B4H1.EPX.P2S0A05144_R.hrl
  P1B4MIX1.MX.P2S0A05144_Ww1.LC P1B4MIX1.MX.P2S0A05144_Ww1.LCc P1B4MIX1.MX.P2S0A05144_Www.LC P1B4MIX1.MX.P2S0A05144_Www.LCc
  (P1B4H1.HFW3K.full2In_of_roots P1B4H1.EPX.P2S0A05144_EI.σE ((1 : ℝ) / 1) (by norm_num) (1) (1) (by norm_num) (by norm_num) (178591316162626015199232) (176156489903755472404480) (411409406932727705370624) P1B4H1.EPX.P2S0A05144_M.pc P1B4H1.EPX.P2S0A05144_M.h P1B4H1.EPX.P2S0A05144_EI.Dk P1B4H1.EPX.P2S0A05144_R.rlo P1B4H1.EPX.P2S0A05144_R.rhi P1B4H1.EPX.P2S0A05144_R.hrl
    (by
      intro r
      fin_cases r
      · exact fun ρ h hp => RWKB4T.QF1.R0_11_11.root_FC1w ρ h hp
      · exact fun ρ h hp => RWKB4T.QF1.R1_11_11.root_FC1w ρ h hp
      · exact fun ρ h hp => RWKB4T.QF1.R2_11_11.root_FC1w ρ h hp)
    (by
      intro r
      fin_cases r
      · exact fun ρ h hp => RWKB4T.QF1.R0_11_11.root_FCww2 ρ h hp
      · exact fun ρ h hp => RWKB4T.QF1.R1_11_11.root_FCww2 ρ h hp
      · exact fun ρ h hp => RWKB4T.QF1.R2_11_11.root_FCww2 ρ h hp)
  )
  (P1B4H1.HFW3K.sdpIn_of_roots P1B4H1.EPX.P2S0A05144_EI.σE ((1 : ℝ) / 1) scP (1) (1) (by norm_num) (by norm_num) (178591316162626015199232) (176156489903755472404480) (411409406932727705370624) P1B4H1.EPX.P2S0A05144_M.pc P1B4H1.EPX.P2S0A05144_M.h P1B4H1.EPX.P2S0A05144_EI.Dk P1B4H1.EPX.P2S0A05144_R.rlo P1B4H1.EPX.P2S0A05144_R.rhi P1B4H1.EPX.P2S0A05144_R.hrl _ P1CN.B4.om 1 (by
    intro r
    fin_cases r
    · intro ρ hr hlow hin; exact P1B4H1.HFCG.sdpAt_of_full _ _ _ _ ρ _ _ (RWKB4T.QF1.R0_11_11.root_FCw1 ρ hr (fun t => lt_of_lt_of_le (by norm_num) (hlow t)))
    · intro ρ hr hlow hin; exact P1B4H1.HFW3K.sdpAt_of_kit _ _ _ _ _ _ _ _ _ _ _ _ _ P1B4MIX1.MX.P2S0A05144_Ww1.hsdpC_any ρ (P1B4H1.S0P.mSg_ge ρ _ _ (by norm_num) hlow 0) (fun t => lt_of_lt_of_le (by norm_num) (hlow t)) (P1B4MIX1.CC.inBox_of_boxInU _ _ P1B4MIX1.MX.P2S0A05144_WK.pcU P1B4MIX1.MX.P2S0A05144_WK.hU (by decide) _ hin) ⟨0, hr⟩
    · intro ρ hr hlow hin; exact P1B4H1.HFW3K.sdpAt_of_kit _ _ _ _ _ _ _ _ _ _ _ _ _ P1B4MIX1.MX.P2S0A05144_Ww1.hsdpC_any ρ (P1B4H1.S0P.mSg_ge ρ _ _ (by norm_num) hlow 0) (fun t => lt_of_lt_of_le (by norm_num) (hlow t)) (P1B4MIX1.CC.inBox_of_boxInU _ _ P1B4MIX1.MX.P2S0A05144_WK.pcU P1B4MIX1.MX.P2S0A05144_WK.hU (by decide) _ hin) ⟨1, hr⟩
  ))
  (P1B4H1.HFW3K.sdpIn_of_roots P1B4H1.EPX.P2S0A05144_EI.σE ((1 : ℝ) / 1) scP (1) (1) (by norm_num) (by norm_num) (178591316162626015199232) (176156489903755472404480) (411409406932727705370624) P1B4H1.EPX.P2S0A05144_M.pc P1B4H1.EPX.P2S0A05144_M.h P1B4H1.EPX.P2S0A05144_EI.Dk P1B4H1.EPX.P2S0A05144_R.rlo P1B4H1.EPX.P2S0A05144_R.rhi P1B4H1.EPX.P2S0A05144_R.hrl _ (P1CN.B4.om ^ 2) 1 (by
    intro r
    fin_cases r
    · intro ρ hr hlow hin; exact P1B4H1.HFCG.sdpAt_of_full _ _ _ _ ρ _ _ ((P1B4H1.HFCG.full_w1c ρ (RWKB4T.QF1.R0_11_11.root_FCw1 ρ hr (fun t => lt_of_lt_of_le (by norm_num) (hlow t)))))
    · intro ρ hr hlow hin; exact P1B4H1.HFW3K.sdpAt_conj_w1 _ _ _ _ ρ (P1B4H1.HFW3K.sdpAt_of_kit _ _ _ _ _ _ _ _ _ _ _ _ _ P1B4MIX1.MX.P2S0A05144_Ww1.hsdpCc_any ρ (P1B4H1.S0P.mSg_ge ρ _ _ (by norm_num) hlow 0) (fun t => lt_of_lt_of_le (by norm_num) (hlow t)) (P1B4MIX1.CC.inBox_of_boxInU _ _ P1B4MIX1.MX.P2S0A05144_WK.pcU P1B4MIX1.MX.P2S0A05144_WK.hU (by decide) _ hin) ⟨0, hr⟩)
    · intro ρ hr hlow hin; exact P1B4H1.HFW3K.sdpAt_conj_w1 _ _ _ _ ρ (P1B4H1.HFW3K.sdpAt_of_kit _ _ _ _ _ _ _ _ _ _ _ _ _ P1B4MIX1.MX.P2S0A05144_Ww1.hsdpCc_any ρ (P1B4H1.S0P.mSg_ge ρ _ _ (by norm_num) hlow 0) (fun t => lt_of_lt_of_le (by norm_num) (hlow t)) (P1B4MIX1.CC.inBox_of_boxInU _ _ P1B4MIX1.MX.P2S0A05144_WK.pcU P1B4MIX1.MX.P2S0A05144_WK.hU (by decide) _ hin) ⟨1, hr⟩)
  ))
  (P1B4H1.HFW3K.sdpIn_of_roots P1B4H1.EPX.P2S0A05144_EI.σE ((1 : ℝ) / 1) scP (1) (1) (by norm_num) (by norm_num) (178591316162626015199232) (176156489903755472404480) (411409406932727705370624) P1B4H1.EPX.P2S0A05144_M.pc P1B4H1.EPX.P2S0A05144_M.h P1B4H1.EPX.P2S0A05144_EI.Dk P1B4H1.EPX.P2S0A05144_R.rlo P1B4H1.EPX.P2S0A05144_R.rhi P1B4H1.EPX.P2S0A05144_R.hrl _ P1CN.B4.om P1CN.B4.om (by
    intro r
    fin_cases r
    · intro ρ hr hlow hin; exact P1B4H1.HFCG.sdpAt_of_full _ _ _ _ ρ _ _ (RWKB4T.QF1.R0_11_11.root_FCww ρ hr (fun t => lt_of_lt_of_le (by norm_num) (hlow t)))
    · intro ρ hr hlow hin; exact P1B4H1.HFW3K.sdpAt_of_kit _ _ _ _ _ _ _ _ _ _ _ _ _ P1B4MIX1.MX.P2S0A05144_Www.hsdpC_any ρ (P1B4H1.S0P.mSg_ge ρ _ _ (by norm_num) hlow 0) (fun t => lt_of_lt_of_le (by norm_num) (hlow t)) (P1B4MIX1.CC.inBox_of_boxInU _ _ P1B4MIX1.MX.P2S0A05144_WK.pcU P1B4MIX1.MX.P2S0A05144_WK.hU (by decide) _ hin) ⟨0, hr⟩
    · intro ρ hr hlow hin; exact P1B4H1.HFW3K.sdpAt_of_kit _ _ _ _ _ _ _ _ _ _ _ _ _ P1B4MIX1.MX.P2S0A05144_Www.hsdpC_any ρ (P1B4H1.S0P.mSg_ge ρ _ _ (by norm_num) hlow 0) (fun t => lt_of_lt_of_le (by norm_num) (hlow t)) (P1B4MIX1.CC.inBox_of_boxInU _ _ P1B4MIX1.MX.P2S0A05144_WK.pcU P1B4MIX1.MX.P2S0A05144_WK.hU (by decide) _ hin) ⟨1, hr⟩
  ))
  (P1B4H1.HFW3K.sdpIn_of_roots P1B4H1.EPX.P2S0A05144_EI.σE ((1 : ℝ) / 1) scP (1) (1) (by norm_num) (by norm_num) (178591316162626015199232) (176156489903755472404480) (411409406932727705370624) P1B4H1.EPX.P2S0A05144_M.pc P1B4H1.EPX.P2S0A05144_M.h P1B4H1.EPX.P2S0A05144_EI.Dk P1B4H1.EPX.P2S0A05144_R.rlo P1B4H1.EPX.P2S0A05144_R.rhi P1B4H1.EPX.P2S0A05144_R.hrl _ (P1CN.B4.om ^ 2) (P1CN.B4.om ^ 2) (by
    intro r
    fin_cases r
    · intro ρ hr hlow hin; exact P1B4H1.HFCG.sdpAt_of_full _ _ _ _ ρ _ _ ((P1B4H1.HFCG.full_wwc ρ (RWKB4T.QF1.R0_11_11.root_FCww ρ hr (fun t => lt_of_lt_of_le (by norm_num) (hlow t)))))
    · intro ρ hr hlow hin; exact P1B4H1.HFW3K.sdpAt_conj_ww _ _ _ _ ρ (P1B4H1.HFW3K.sdpAt_of_kit _ _ _ _ _ _ _ _ _ _ _ _ _ P1B4MIX1.MX.P2S0A05144_Www.hsdpCc_any ρ (P1B4H1.S0P.mSg_ge ρ _ _ (by norm_num) hlow 0) (fun t => lt_of_lt_of_le (by norm_num) (hlow t)) (P1B4MIX1.CC.inBox_of_boxInU _ _ P1B4MIX1.MX.P2S0A05144_WK.pcU P1B4MIX1.MX.P2S0A05144_WK.hU (by decide) _ hin) ⟨0, hr⟩)
    · intro ρ hr hlow hin; exact P1B4H1.HFW3K.sdpAt_conj_ww _ _ _ _ ρ (P1B4H1.HFW3K.sdpAt_of_kit _ _ _ _ _ _ _ _ _ _ _ _ _ P1B4MIX1.MX.P2S0A05144_Www.hsdpCc_any ρ (P1B4H1.S0P.mSg_ge ρ _ _ (by norm_num) hlow 0) (fun t => lt_of_lt_of_le (by norm_num) (hlow t)) (P1B4MIX1.CC.inBox_of_boxInU _ _ P1B4MIX1.MX.P2S0A05144_WK.pcU P1B4MIX1.MX.P2S0A05144_WK.hU (by decide) _ hin) ⟨1, hr⟩)
  ))

/-- **W3 `hface`, outer part** -/
theorem hface_out : ∀ ρ ∈ MOutR2 P1B4H1.EPX.P2S0A05144_EO.σE ((1 : ℝ) / 1) (178591316162626015199232) (176156489903755472404480) (411409406932727705370624) P1B4H1.EPX.P2S0A05144_EO.pcO P1B4H1.EPX.P2S0A05144_EO.hO P1B4H1.EPX.P2S0A05144_R.rlo P1B4H1.EPX.P2S0A05144_R.rhi, ∀ w : Fin 9 → ℂ, w 8 = nOf P1B4H1.EPX.P2S0A05144_EO.σE ((1 : ℝ) / 1) ρ →
    FrowsK scP (tOf P1B4H1.EPX.P2S0A05144_EO.σE ((1 : ℝ) / 1) ρ, 0) w = 0 → P1CN2B3R3.WinU0.NUw scP (tOf P1B4H1.EPX.P2S0A05144_EO.σE ((1 : ℝ) / 1) ρ) w →
    (tOf P1B4H1.EPX.P2S0A05144_EO.σE ((1 : ℝ) / 1) ρ, (0 : ℂ), w) ∈ P1CN2B3R3.WinU0.WRU (fun k => B4PINL1.toRecU (P1B4H1.HFCG.L5 (fun e : Empty => e.elim) P1B4MIX1.MX.P2S0A05144_Ww1.LC P1B4MIX1.MX.P2S0A05144_Ww1.LCc P1B4MIX1.MX.P2S0A05144_Www.LC P1B4MIX1.MX.P2S0A05144_Www.LCc k)) :=
  P1B4H1.HFW3.hface_outW3 P1B4H1.EPX.P2S0A05144_EO.σE ((1 : ℝ) / 1) (by norm_num) (by norm_num) (1) (1) (by norm_num) (by norm_num) (178591316162626015199232) (176156489903755472404480) (411409406932727705370624) P1B4H1.EPX.P2S0A05144_EO.pcO P1B4H1.EPX.P2S0A05144_EO.hO P1B4H1.EPX.P2S0A05144_EO.rsO P1B4H1.EPX.P2S0A05144_EO.hkO (by intro i; fin_cases i <;> decide +kernel) P1B4H1.EPX.P2S0A05144_EO.hlenO P1B4H1.EPX.P2S0A05144_EO.hpc3O P1B4H1.EPX.P2S0A05144_EO.hh3O P1B4H1.EPX.P2S0A05144_R.rlo P1B4H1.EPX.P2S0A05144_R.rhi P1B4H1.EPX.P2S0A05144_R.hrl
  P1B4MIX1.MX.P2S0A05144_Ww1.LC P1B4MIX1.MX.P2S0A05144_Ww1.LCc P1B4MIX1.MX.P2S0A05144_Www.LC P1B4MIX1.MX.P2S0A05144_Www.LCc
  (P1B4H1.HFW3K.full2Out_of_roots P1B4H1.EPX.P2S0A05144_EO.σE ((1 : ℝ) / 1) (by norm_num) (1) (1) (by norm_num) (by norm_num) (178591316162626015199232) (176156489903755472404480) (411409406932727705370624) P1B4H1.EPX.P2S0A05144_EO.pcO P1B4H1.EPX.P2S0A05144_EO.hO P1B4H1.EPX.P2S0A05144_R.rlo P1B4H1.EPX.P2S0A05144_R.rhi P1B4H1.EPX.P2S0A05144_R.hrl
    (by
      intro r
      fin_cases r
      · exact fun ρ h hp => RWKB4T.QF1.R0_11_11.root_FC1w ρ h hp
      · exact fun ρ h hp => RWKB4T.QF1.R1_11_11.root_FC1w ρ h hp
      · exact fun ρ h hp => RWKB4T.QF1.R2_11_11.root_FC1w ρ h hp)
    (by
      intro r
      fin_cases r
      · exact fun ρ h hp => RWKB4T.QF1.R0_11_11.root_FCww2 ρ h hp
      · exact fun ρ h hp => RWKB4T.QF1.R1_11_11.root_FCww2 ρ h hp
      · exact fun ρ h hp => RWKB4T.QF1.R2_11_11.root_FCww2 ρ h hp)
  )
  (P1B4H1.HFW3K.sdpOut_of_roots P1B4H1.EPX.P2S0A05144_EO.σE ((1 : ℝ) / 1) scP (1) (1) (by norm_num) (by norm_num) (178591316162626015199232) (176156489903755472404480) (411409406932727705370624) P1B4H1.EPX.P2S0A05144_EO.pcO P1B4H1.EPX.P2S0A05144_EO.hO P1B4H1.EPX.P2S0A05144_R.rlo P1B4H1.EPX.P2S0A05144_R.rhi P1B4H1.EPX.P2S0A05144_R.hrl _ P1CN.B4.om 1 (by
    intro r
    fin_cases r
    · intro i ρ hr hlow hin; fin_cases i <;> exact P1B4H1.HFCG.sdpAt_of_full _ _ _ _ ρ _ _ (RWKB4T.QF1.R0_11_11.root_FCw1 ρ hr (fun t => lt_of_lt_of_le (by norm_num) (hlow t)))
    · intro i ρ hr hlow hin; fin_cases i <;> exact P1B4H1.HFW3K.sdpAt_of_kit _ _ _ _ _ _ _ _ _ _ _ _ _ P1B4MIX1.MX.P2S0A05144_Ww1.hsdpC_any ρ (P1B4H1.S0P.mSg_ge ρ _ _ (by norm_num) hlow 0) (fun t => lt_of_lt_of_le (by norm_num) (hlow t)) (P1B4MIX1.CC.inBox_of_boxInU _ _ P1B4MIX1.MX.P2S0A05144_WK.pcU P1B4MIX1.MX.P2S0A05144_WK.hU (by decide) _ hin) ⟨0, hr⟩
    · intro i ρ hr hlow hin; fin_cases i <;> exact P1B4H1.HFW3K.sdpAt_of_kit _ _ _ _ _ _ _ _ _ _ _ _ _ P1B4MIX1.MX.P2S0A05144_Ww1.hsdpC_any ρ (P1B4H1.S0P.mSg_ge ρ _ _ (by norm_num) hlow 0) (fun t => lt_of_lt_of_le (by norm_num) (hlow t)) (P1B4MIX1.CC.inBox_of_boxInU _ _ P1B4MIX1.MX.P2S0A05144_WK.pcU P1B4MIX1.MX.P2S0A05144_WK.hU (by decide) _ hin) ⟨1, hr⟩
  ))
  (P1B4H1.HFW3K.sdpOut_of_roots P1B4H1.EPX.P2S0A05144_EO.σE ((1 : ℝ) / 1) scP (1) (1) (by norm_num) (by norm_num) (178591316162626015199232) (176156489903755472404480) (411409406932727705370624) P1B4H1.EPX.P2S0A05144_EO.pcO P1B4H1.EPX.P2S0A05144_EO.hO P1B4H1.EPX.P2S0A05144_R.rlo P1B4H1.EPX.P2S0A05144_R.rhi P1B4H1.EPX.P2S0A05144_R.hrl _ (P1CN.B4.om ^ 2) 1 (by
    intro r
    fin_cases r
    · intro i ρ hr hlow hin; fin_cases i <;> exact P1B4H1.HFCG.sdpAt_of_full _ _ _ _ ρ _ _ ((P1B4H1.HFCG.full_w1c ρ (RWKB4T.QF1.R0_11_11.root_FCw1 ρ hr (fun t => lt_of_lt_of_le (by norm_num) (hlow t)))))
    · intro i ρ hr hlow hin; fin_cases i <;> exact P1B4H1.HFW3K.sdpAt_conj_w1 _ _ _ _ ρ (P1B4H1.HFW3K.sdpAt_of_kit _ _ _ _ _ _ _ _ _ _ _ _ _ P1B4MIX1.MX.P2S0A05144_Ww1.hsdpCc_any ρ (P1B4H1.S0P.mSg_ge ρ _ _ (by norm_num) hlow 0) (fun t => lt_of_lt_of_le (by norm_num) (hlow t)) (P1B4MIX1.CC.inBox_of_boxInU _ _ P1B4MIX1.MX.P2S0A05144_WK.pcU P1B4MIX1.MX.P2S0A05144_WK.hU (by decide) _ hin) ⟨0, hr⟩)
    · intro i ρ hr hlow hin; fin_cases i <;> exact P1B4H1.HFW3K.sdpAt_conj_w1 _ _ _ _ ρ (P1B4H1.HFW3K.sdpAt_of_kit _ _ _ _ _ _ _ _ _ _ _ _ _ P1B4MIX1.MX.P2S0A05144_Ww1.hsdpCc_any ρ (P1B4H1.S0P.mSg_ge ρ _ _ (by norm_num) hlow 0) (fun t => lt_of_lt_of_le (by norm_num) (hlow t)) (P1B4MIX1.CC.inBox_of_boxInU _ _ P1B4MIX1.MX.P2S0A05144_WK.pcU P1B4MIX1.MX.P2S0A05144_WK.hU (by decide) _ hin) ⟨1, hr⟩)
  ))
  (P1B4H1.HFW3K.sdpOut_of_roots P1B4H1.EPX.P2S0A05144_EO.σE ((1 : ℝ) / 1) scP (1) (1) (by norm_num) (by norm_num) (178591316162626015199232) (176156489903755472404480) (411409406932727705370624) P1B4H1.EPX.P2S0A05144_EO.pcO P1B4H1.EPX.P2S0A05144_EO.hO P1B4H1.EPX.P2S0A05144_R.rlo P1B4H1.EPX.P2S0A05144_R.rhi P1B4H1.EPX.P2S0A05144_R.hrl _ P1CN.B4.om P1CN.B4.om (by
    intro r
    fin_cases r
    · intro i ρ hr hlow hin; fin_cases i <;> exact P1B4H1.HFCG.sdpAt_of_full _ _ _ _ ρ _ _ (RWKB4T.QF1.R0_11_11.root_FCww ρ hr (fun t => lt_of_lt_of_le (by norm_num) (hlow t)))
    · intro i ρ hr hlow hin; fin_cases i <;> exact P1B4H1.HFW3K.sdpAt_of_kit _ _ _ _ _ _ _ _ _ _ _ _ _ P1B4MIX1.MX.P2S0A05144_Www.hsdpC_any ρ (P1B4H1.S0P.mSg_ge ρ _ _ (by norm_num) hlow 0) (fun t => lt_of_lt_of_le (by norm_num) (hlow t)) (P1B4MIX1.CC.inBox_of_boxInU _ _ P1B4MIX1.MX.P2S0A05144_WK.pcU P1B4MIX1.MX.P2S0A05144_WK.hU (by decide) _ hin) ⟨0, hr⟩
    · intro i ρ hr hlow hin; fin_cases i <;> exact P1B4H1.HFW3K.sdpAt_of_kit _ _ _ _ _ _ _ _ _ _ _ _ _ P1B4MIX1.MX.P2S0A05144_Www.hsdpC_any ρ (P1B4H1.S0P.mSg_ge ρ _ _ (by norm_num) hlow 0) (fun t => lt_of_lt_of_le (by norm_num) (hlow t)) (P1B4MIX1.CC.inBox_of_boxInU _ _ P1B4MIX1.MX.P2S0A05144_WK.pcU P1B4MIX1.MX.P2S0A05144_WK.hU (by decide) _ hin) ⟨1, hr⟩
  ))
  (P1B4H1.HFW3K.sdpOut_of_roots P1B4H1.EPX.P2S0A05144_EO.σE ((1 : ℝ) / 1) scP (1) (1) (by norm_num) (by norm_num) (178591316162626015199232) (176156489903755472404480) (411409406932727705370624) P1B4H1.EPX.P2S0A05144_EO.pcO P1B4H1.EPX.P2S0A05144_EO.hO P1B4H1.EPX.P2S0A05144_R.rlo P1B4H1.EPX.P2S0A05144_R.rhi P1B4H1.EPX.P2S0A05144_R.hrl _ (P1CN.B4.om ^ 2) (P1CN.B4.om ^ 2) (by
    intro r
    fin_cases r
    · intro i ρ hr hlow hin; fin_cases i <;> exact P1B4H1.HFCG.sdpAt_of_full _ _ _ _ ρ _ _ ((P1B4H1.HFCG.full_wwc ρ (RWKB4T.QF1.R0_11_11.root_FCww ρ hr (fun t => lt_of_lt_of_le (by norm_num) (hlow t)))))
    · intro i ρ hr hlow hin; fin_cases i <;> exact P1B4H1.HFW3K.sdpAt_conj_ww _ _ _ _ ρ (P1B4H1.HFW3K.sdpAt_of_kit _ _ _ _ _ _ _ _ _ _ _ _ _ P1B4MIX1.MX.P2S0A05144_Www.hsdpCc_any ρ (P1B4H1.S0P.mSg_ge ρ _ _ (by norm_num) hlow 0) (fun t => lt_of_lt_of_le (by norm_num) (hlow t)) (P1B4MIX1.CC.inBox_of_boxInU _ _ P1B4MIX1.MX.P2S0A05144_WK.pcU P1B4MIX1.MX.P2S0A05144_WK.hU (by decide) _ hin) ⟨0, hr⟩)
    · intro i ρ hr hlow hin; fin_cases i <;> exact P1B4H1.HFW3K.sdpAt_conj_ww _ _ _ _ ρ (P1B4H1.HFW3K.sdpAt_of_kit _ _ _ _ _ _ _ _ _ _ _ _ _ P1B4MIX1.MX.P2S0A05144_Www.hsdpCc_any ρ (P1B4H1.S0P.mSg_ge ρ _ _ (by norm_num) hlow 0) (fun t => lt_of_lt_of_le (by norm_num) (hlow t)) (P1B4MIX1.CC.inBox_of_boxInU _ _ P1B4MIX1.MX.P2S0A05144_WK.pcU P1B4MIX1.MX.P2S0A05144_WK.hU (by decide) _ hin) ⟨1, hr⟩)
  ))

end P1B4H1.EPW.P2S0A05144_W

#print axioms P1B4H1.EPW.P2S0A05144_W.hface_in
#print axioms P1B4H1.EPW.P2S0A05144_W.hface_out

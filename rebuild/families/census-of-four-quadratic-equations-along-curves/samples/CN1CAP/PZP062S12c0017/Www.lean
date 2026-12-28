import RWKB4T.EscG
import RWKB4T.CensusT
import RWKB4T.TreeForm
import CN1CAP.PZP062S12c0017.Cww.L0

set_option autoImplicit false

/-! CN1CAP.PZP062S12c0017.Www (coreN1 cap_emit_v6, 2026-12-23): RegY-FREE capture tree of curve piece ZP062S12c0017, class ww, box lo40 [5910070120448, 7055772655616, 212824844386304] hi40 [5910649724928, 7056391720960, 213106313363456], 1 leaves (esc: every nonzero
leading solution with g = 0 lies in the escaper record box; ok: no leading solution with g = 0). -/

namespace CN1CAP.PZP062S12c0017.Www

open RWKB4T P1CN.B4

theorem allgK_Cww_L0 : allGT CN1CAP.PZP062S12c0017.Cww.L0.recsK = true := by decide +kernel

theorem escG_Cww_L0 (ρ : Fin 3 → ℝ) (hpos : ∀ t, 0 < ρ t)
    (hρ : ∀ t : Fin 3, |ρ t - ((CN1CAP.PZP062S12c0017.Cww.L0.pc.getD t 0 : Int) : ℝ) / ((SC : Int) : ℝ)| ≤
      ((CN1CAP.PZP062S12c0017.Cww.L0.h.getD t 0 : Int) : ℝ) / ((SC : Int) : ℝ)) :
    EscNGTg (ofR ρ) om om (BescT CN1CAP.PZP062S12c0017.Cww.L0.pc CN1CAP.PZP062S12c0017.Cww.L0.h CN1CAP.PZP062S12c0017.Cww.L0.resc ρ) :=
  escCensusG_of_certTE om om CN1CAP.PZP062S12c0017.Cww.L0.C CN1CAP.PZP062S12c0017.Cww.L0.G CN1CAP.PZP062S12c0017.Cww.L0.pc CN1CAP.PZP062S12c0017.Cww.L0.h CN1CAP.PZP062S12c0017.Cww.L0.recsK CN1CAP.PZP062S12c0017.Cww.L0.resc
    (fun u0 u1 u2 => ⟨omT_mem u0 u1 u2, omT_mem u0 u1 u2⟩) CN1CAP.PZP062S12c0017.Cww.L0.cert allgK_Cww_L0 (Or.inl (by decide)) ρ hpos hρ

theorem escleafG_Cww_L0 : ∀ ρ : Fin 3 → ℝ, (∀ t, (((![5910070120448, 7055772655616, 212824844386304] : Fin 3 → ℤ) t : ℝ) / 1099511627776) ≤ ρ t ∧ ρ t ≤ (((![5910649724928, 7056391720960, 213106313363456] : Fin 3 → ℤ) t : ℝ) / 1099511627776)) →
    (∀ t, 0 < ρ t) → EscNGTg (ofR ρ) om om (BescT CN1CAP.PZP062S12c0017.Cww.L0.pc CN1CAP.PZP062S12c0017.Cww.L0.h CN1CAP.PZP062S12c0017.Cww.L0.resc ρ) :=
  fun ρ hz hpos => escG_Cww_L0 ρ hpos (hrho_of_inZ ![5910070120448, 7055772655616, 212824844386304] ![5910649724928, 7056391720960, 213106313363456] CN1CAP.PZP062S12c0017.Cww.L0.pc CN1CAP.PZP062S12c0017.Cww.L0.h (by decide) (by decide) ρ hz)

#print axioms escleafG_Cww_L0

end CN1CAP.PZP062S12c0017.Www

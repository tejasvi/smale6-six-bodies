import SPSP2.D3PTMCUnionV1
import SPSP2.D3PTMVCb0R1JV1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! # SPSP2.D3PTMCKT.D3PTMCKb0R1 (spsplane2, gen/emit_ckexport_v1.py): the Cm strip piece `SPSP2.D3PTMT.D3PTMVCb0R1.piece` as a near-point kill through the chart point
(`SPSP2.D3PTMCU.kill_of_cpiece_m`) and the transported u-root uniqueness (`uex_m`), for the strip cover. -/

namespace SPSP2.D3PTMCKT.D3PTMCKb0R1

open CHTail.LC PTM PTMCore1 SPSP1.D3PTM SPSP2.D3PTMV SPSP2.D3PTMBU SPSP2.D3PTMCU

/-- the record's root-1 u-tube centre / radius in the chart pins -/
noncomputable def cUC : (ℕ → ℝ) → ℂ := fun P =>
  cenAt SPSP2.D3PTMT.D3PTMACb0R1.CS SPSP2.D3PTMT.D3PTMACb0R1.HS (cenOf LAY_n3d8s184 (decTube LAY_n3d8s184 SPSP2.D3PTMT.D3PTMACb0R1.RU).cen) P 0

noncomputable def RUC : (ℕ → ℝ) → ℝ := fun _ => radAt (decTube LAY_n3d8s184 SPSP2.D3PTMT.D3PTMACb0R1.RU).rad 0

/-- **the kill over a near point whose chart point lies in the record box** -/
theorem hK : ∀ Q, PTMCore1.InBox 60 SPSP2.D3PTMT.D3PTMACb0R1.CS SPSP2.D3PTMT.D3PTMACb0R1.HS (cptm Q) → 0 < Q 0 → 0 < -(rhoN Q) → HAL1.LP1.tM3 Q ≠ 0 →
    ∀ p : LPt, LeadCoreS 1 p → HAL1.LP1.RelN Q p.base →
    memUDN (fun Q => cUC (cptm Q)) (fun Q => RUC (cptm Q)) Q (p.u2, p.u3) → False :=
  kill_of_cpiece_m SPSP2.D3PTMT.D3PTMVCb0R1.piece cUC RUC (fun _ h => h) (fun _ _ h => h) (fun _ _ h => h)

/-- **the u-root uniqueness over such near points** -/
theorem ux : ∀ (Q : ℕ → ℝ) (delta sgm : ℝ) (p : LPt), PTMCore1.InBox 60 SPSP2.D3PTMT.D3PTMACb0R1.CS SPSP2.D3PTMT.D3PTMACb0R1.HS (cptm Q) → 0 < Q 0 → 0 < -(rhoN Q) →
    HAL1.LP1.tM3 Q ≠ 0 → LeadChartS delta 0 sgm p → HAL1.LP1.RelN Q p.base →
    memUDN (fun Q => cUC (cptm Q)) (fun Q => RUC (cptm Q)) Q (p.u2, p.u3) → ∀ rt : ℂ × ℂ, CHTail.GK.IsURootP p rt →
    memUDN (fun Q => cUC (cptm Q)) (fun Q => RUC (cptm Q)) Q rt → rt = (p.u2, p.u3) :=
  uex_m SPSP2.D3PTMT.D3PTMACb0R1.reg

end SPSP2.D3PTMCKT.D3PTMCKb0R1

#print axioms SPSP2.D3PTMCKT.D3PTMCKb0R1.hK
#print axioms SPSP2.D3PTMCKT.D3PTMCKb0R1.ux

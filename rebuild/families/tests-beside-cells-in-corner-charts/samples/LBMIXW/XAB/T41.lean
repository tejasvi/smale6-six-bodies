import LBMWP.MX.TileV1
import LBMIXW.XAB.P164

set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false

/-! # LBMIXW.XAB.T41 (lbMixCorner1; py/wide_tile_emit_v3.py): 1 wide tiles of chart MX from the leaf and check modules -/

namespace LBMIXW.XAB.T41

open MixTMKitsW192 LBHCM1W LBHCM1S LBMIXW LBMIXC.CK LBMIXW.MXA HA1.GK HA1.GK.TM2

/-- box 0: start box 52 (g8_1_0), piece 0, kill dom: (65/32, 29/32, 25/64) +- (1/32, 1/32, 1/64) -/
noncomputable def D0 : KDataT := wideD LBMCW.MXL.FMX (mkT K8 K8_lok 96 tsD6 tsD3 LBMIXW.XAB.C164.c0 LBMIXW.XAB.C164.h0 LBMIXW.XAB.C164.cen0 LBMIXW.XAB.C164.rad0 body outB) LBMIXW.XAB.C164.c0 LBMIXW.XAB.C164.h0 LBMIXW.XAB.C164.iv0
noncomputable def Q0 : ℕ → CE := cenQ (mkT K8 K8_lok 96 tsD6 tsD3 LBMIXW.XAB.C164.c0 LBMIXW.XAB.C164.h0 LBMIXW.XAB.C164.cen0 LBMIXW.XAB.C164.rad0 body outB) LBMIXW.XAB.C164.c0 LBMIXW.XAB.C164.iv0
noncomputable def ell0 : ℕ → ℤ := wideEll LBMIXW.XAB.C164.rin0
theorem D0_W : LBMCW.LeafW LBMCW.MXK.K4_MX.K.toCornKZ D0 Q0 ell0 LBMWP.MX.R2x := LBMWP.MX.leafWD_wide LBMIXW.XAB.C164.leaf0 LBMIXW.XAB.P164.pos0
theorem D0_T {m : ℕ} (ea : Fin m → Fin 3 → ℝ) (eb : Fin m → ℝ) : TileUOK (tileK LBMCW.MXK.K4_MX D0 Q0 ea eb LBMWP.MX.R2x) := LBMWP.MX.tileDomMX_wide LBMIXW.XAB.C164.leaf0 LBMIXW.XAB.P164.pos0 ea eb

end LBMIXW.XAB.T41

#print axioms LBMIXW.XAB.T41.D0_T
#print axioms LBMIXW.XAB.T41.D0_W

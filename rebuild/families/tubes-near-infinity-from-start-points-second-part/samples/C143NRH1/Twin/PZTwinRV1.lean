import C143NRH1.PZR.QuadRealIV1
import FastEval2.TwinAuto

/-! C143NRH1.Twin.PZTwinRV1 (c143nrH1C3, 2026-12-24): fast kernel copy of the per-cell check with the realness branch. -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

fast_twin C143NRH1.Twin.A1R C143NRH1.PZR.cellOKR

#print axioms C143NRH1.Twin.A1R.ok

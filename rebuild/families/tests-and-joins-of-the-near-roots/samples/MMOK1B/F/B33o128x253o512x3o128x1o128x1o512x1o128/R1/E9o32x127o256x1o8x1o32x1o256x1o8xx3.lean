import MMOK1.OutLineV1
import MMOK1B.KJL.B33o128x253o512x3o128x1o128x1o512x1o128xskip.R1.E9o32x127o256x1o8x1o32x1o256x1o8xx3
import GBZ931.K.N_33o128_253o512_3o128_1o128_1o512_1o128_r1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! # MMOK1B.F.B33o128x253o512x3o128x1o128x1o512x1o128.R1.E9o32x127o256x1o8x1o32x1o256x1o8xx3 (mmOwn1, 2026-12-23): the near piece of the box N_33o128_253o512_3o128_1o128_1o512_1o128, root 1 (NP-K MM, line m2 = m3), complete: the kill of the exempt class tubes 81,88 (indices 102,103 of the base record)
comes from gbzOwn1's GBZ931.K.N_33o128_253o512_3o128_1o128_1o512_1o128_r1 (T2 or T3re at every zero, on `0 < t`, `m2 ≤ m3`). Base of the piece: joint box, `0 < P 2`, `MMOK1.QLine P`. Standard axioms only. -/

namespace MMOK1B.F.B33o128x253o512x3o128x1o128x1o512x1o128.R1.E9o32x127o256x1o8x1o32x1o256x1o8xx3

open PTM PTMCore1 SPSP1.D3PTM

theorem hcs : GBZ931.K.N_33o128_253o512_3o128_1o128_1o512_1o128_r1.CS = MMOK1B.KB.B33o128x253o512x3o128x1o128x1o512x1o128xskip.D3PTMT.R1.CS := by decide +kernel

theorem hhs : GBZ931.K.N_33o128_253o512_3o128_1o128_1o512_1o128_r1.HS = MMOK1B.KB.B33o128x253o512x3o128x1o128x1o512x1o128xskip.D3PTMT.R1.HS := by decide +kernel

theorem cen81 : (GBZ931.K.N_33o128_253o512_3o128_1o128_1o512_1o128_r1.TS81).cen = (MMOK1B.KB.B33o128x253o512x3o128x1o128x1o512x1o128xskip.D3PTMT.R1.R.getD 102 default).cen := by decide +kernel

theorem rad81 : (GBZ931.K.N_33o128_253o512_3o128_1o128_1o512_1o128_r1.TS81).rad = (MMOK1B.KB.B33o128x253o512x3o128x1o128x1o512x1o128xskip.D3PTMT.R1.R.getD 102 default).rad := by decide +kernel

theorem cen88 : (GBZ931.K.N_33o128_253o512_3o128_1o128_1o512_1o128_r1.TS88).cen = (MMOK1B.KB.B33o128x253o512x3o128x1o128x1o512x1o128xskip.D3PTMT.R1.R.getD 103 default).cen := by decide +kernel

theorem rad88 : (GBZ931.K.N_33o128_253o512_3o128_1o128_1o512_1o128_r1.TS88).rad = (MMOK1B.KB.B33o128x253o512x3o128x1o128x1o512x1o128xskip.D3PTMT.R1.R.getD 103 default).rad := by decide +kernel

/-- the line kill of the exempt tubes of the record -/
theorem hk : ∀ i ∈ ([102, 103] : List ℕ), GBZ931.LineKill MMOK1B.KB.B33o128x253o512x3o128x1o128x1o512x1o128xskip.D3PTMT.R1.CS MMOK1B.KB.B33o128x253o512x3o128x1o128x1o512x1o128xskip.D3PTMT.R1.HS (decTube LAY_n3d8s184 (MMOK1B.KB.B33o128x253o512x3o128x1o128x1o512x1o128xskip.D3PTMT.R1.R.getD i default)).cen (decTube LAY_n3d8s184 (MMOK1B.KB.B33o128x253o512x3o128x1o128x1o512x1o128xskip.D3PTMT.R1.R.getD i default)).rad := by
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · exact MMOK1.lineKill_of_lit hcs hhs cen81 rad81 GBZ931.K.N_33o128_253o512_3o128_1o128_1o512_1o128_r1.kill81
  · exact MMOK1.lineKill_of_lit hcs hhs cen88 rad88 GBZ931.K.N_33o128_253o512_3o128_1o128_1o512_1o128_r1.kill88

theorem hzE : MMOK1.OutT2T3 MMOK1B.KB.B33o128x253o512x3o128x1o128x1o512x1o128xskip.D3PTMT.R1.CS MMOK1B.KB.B33o128x253o512x3o128x1o128x1o512x1o128xskip.D3PTMT.R1.HS MMOK1B.KB.B33o128x253o512x3o128x1o128x1o512x1o128xskip.D3PTMT.R1.R [102, 103] (fun P => InBoxN MMOK1B.KB.B33o128x253o512x3o128x1o128x1o512x1o128xskip.D3PTMT.R1.CS MMOK1B.KB.B33o128x253o512x3o128x1o128x1o512x1o128xskip.D3PTMT.R1.HS P ∧ SPSNH1.D3PTM.InBoxNsE MMOK1B.KL.S9o32x127o256x1o8x1o32x1o256x1o8xx3.D3PTMT.R1.CS MMOK1B.KL.S9o32x127o256x1o8x1o32x1o256x1o8xx3.D3PTMT.R1.HS (sNs P) ∧ 0 < P 2 ∧ MMOK1.QLine P) :=
  MMOK1.outT2T3_of_lineKill (fun _ h => ⟨h.1.1, h.2.2.1, h.2.2.2⟩) hk

/-- **the piece, no hypothesis left** (E2 u-group) -/
noncomputable def pieceE : RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1) := MMOK1B.KJL.B33o128x253o512x3o128x1o128x1o512x1o128xskip.R1.D3PTMJK.E9o32x127o256x1o8x1o32x1o256x1o8xx3.pieceO hzE

end MMOK1B.F.B33o128x253o512x3o128x1o128x1o512x1o128.R1.E9o32x127o256x1o8x1o32x1o256x1o8xx3

#print axioms MMOK1B.F.B33o128x253o512x3o128x1o128x1o512x1o128.R1.E9o32x127o256x1o8x1o32x1o256x1o8xx3.pieceE

import QMM1M.A14Sa1m1V1

set_option autoImplicit false

/-! # QMM1M.A14Sa1m1SV1 (q11mmN1): the multi-resolution leaf QMM1M.A14Sa1m1 (A14 slab near root 1,
box A kappa [3/8, 1/2] x mu [23/32, 3/4] x t [-15/8, 15/8], 120 classes) in the ordinary piece type of the collar pieces, by the last line of
TSW1.NPG.pieceOfTabRF2N (G.F is a RegFamNBGS; NP-G MM has m2 < m3). -/

namespace QMM1M.A14Sa1m1

noncomputable def pieceS : RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1) := G.F.piece (by rw [G_K])

end QMM1M.A14Sa1m1

#print axioms QMM1M.A14Sa1m1.pieceS

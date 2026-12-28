import CPLXTArc.S95427.L

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace CPLXT.ArcII.S95427

open C143ESC.Pack C143ESC.Pack3 C143ESC.Piece C143BII.SlabFinII

theorem q464f : finOK (rowsK3 2) (decode (ns.getD 464 0)).d (decode (ns.getD 464 0)).Fb (decode (ns.getD 464 0)).Bb = true := by decide +kernel
theorem q464z : c0OKK 2 (decode (ns.getD 464 0)).d = true := by decide +kernel
theorem q464r0 : rowOK (rowsK3 2) (decode (ns.getD 464 0)).d (decode (ns.getD 464 0)).Fb 0 = true := by decide +kernel
theorem q464r1 : rowOK (rowsK3 2) (decode (ns.getD 464 0)).d (decode (ns.getD 464 0)).Fb 1 = true := by decide +kernel
theorem q464r2 : rowOK (rowsK3 2) (decode (ns.getD 464 0)).d (decode (ns.getD 464 0)).Fb 2 = true := by decide +kernel
theorem q464r3 : rowOK (rowsK3 2) (decode (ns.getD 464 0)).d (decode (ns.getD 464 0)).Fb 3 = true := by decide +kernel
theorem q464r4 : rowOK (rowsK3 2) (decode (ns.getD 464 0)).d (decode (ns.getD 464 0)).Fb 4 = true := by decide +kernel
theorem q464r5 : rowOK (rowsK3 2) (decode (ns.getD 464 0)).d (decode (ns.getD 464 0)).Fb 5 = true := by decide +kernel
theorem q464c0 : colOK (rowsK3 2) (decode (ns.getD 464 0)).d (decode (ns.getD 464 0)).Bb 0 = true := by decide +kernel
theorem q464c1 : colOK (rowsK3 2) (decode (ns.getD 464 0)).d (decode (ns.getD 464 0)).Bb 1 = true := by decide +kernel
theorem q464c2 : colOK (rowsK3 2) (decode (ns.getD 464 0)).d (decode (ns.getD 464 0)).Bb 2 = true := by decide +kernel
theorem q464c3 : colOK (rowsK3 2) (decode (ns.getD 464 0)).d (decode (ns.getD 464 0)).Bb 3 = true := by decide +kernel
theorem q464c4 : colOK (rowsK3 2) (decode (ns.getD 464 0)).d (decode (ns.getD 464 0)).Bb 4 = true := by decide +kernel
theorem q464c5 : colOK (rowsK3 2) (decode (ns.getD 464 0)).d (decode (ns.getD 464 0)).Bb 5 = true := by decide +kernel
theorem q464t : C143ESC.CovT4.treeOK 3 ns 464 ayQ byQ (C143ESC.CovT4.decodeQT 0x303) (0, 0) C143ESC.CovT4.W0 = true := by decide +kernel
theorem q464m : (decide ((decode (ns.getD 464 0)).d.s0 = S0) && decide ((decode (ns.getD 464 0)).d.hs = HS) && decide ((decode (ns.getD 464 0)).kind = 2)) = true := by decide +kernel

theorem q465f : finOK (rowsK3 2) (decode (ns.getD 465 0)).d (decode (ns.getD 465 0)).Fb (decode (ns.getD 465 0)).Bb = true := by decide +kernel
theorem q465z : c0OKK 2 (decode (ns.getD 465 0)).d = true := by decide +kernel
theorem q465r0 : rowOK (rowsK3 2) (decode (ns.getD 465 0)).d (decode (ns.getD 465 0)).Fb 0 = true := by decide +kernel
theorem q465r1 : rowOK (rowsK3 2) (decode (ns.getD 465 0)).d (decode (ns.getD 465 0)).Fb 1 = true := by decide +kernel
theorem q465r2 : rowOK (rowsK3 2) (decode (ns.getD 465 0)).d (decode (ns.getD 465 0)).Fb 2 = true := by decide +kernel
theorem q465r3 : rowOK (rowsK3 2) (decode (ns.getD 465 0)).d (decode (ns.getD 465 0)).Fb 3 = true := by decide +kernel
theorem q465r4 : rowOK (rowsK3 2) (decode (ns.getD 465 0)).d (decode (ns.getD 465 0)).Fb 4 = true := by decide +kernel
theorem q465r5 : rowOK (rowsK3 2) (decode (ns.getD 465 0)).d (decode (ns.getD 465 0)).Fb 5 = true := by decide +kernel
theorem q465c0 : colOK (rowsK3 2) (decode (ns.getD 465 0)).d (decode (ns.getD 465 0)).Bb 0 = true := by decide +kernel
theorem q465c1 : colOK (rowsK3 2) (decode (ns.getD 465 0)).d (decode (ns.getD 465 0)).Bb 1 = true := by decide +kernel
theorem q465c2 : colOK (rowsK3 2) (decode (ns.getD 465 0)).d (decode (ns.getD 465 0)).Bb 2 = true := by decide +kernel
theorem q465c3 : colOK (rowsK3 2) (decode (ns.getD 465 0)).d (decode (ns.getD 465 0)).Bb 3 = true := by decide +kernel
theorem q465c4 : colOK (rowsK3 2) (decode (ns.getD 465 0)).d (decode (ns.getD 465 0)).Bb 4 = true := by decide +kernel
theorem q465c5 : colOK (rowsK3 2) (decode (ns.getD 465 0)).d (decode (ns.getD 465 0)).Bb 5 = true := by decide +kernel
theorem q465t : C143ESC.CovT4.treeOK 3 ns 465 ayQ byQ (C143ESC.CovT4.decodeQT 0x60781e078180) (0, 0) C143ESC.CovT4.W0 = true := by decide +kernel
theorem q465m : (decide ((decode (ns.getD 465 0)).d.s0 = S0) && decide ((decode (ns.getD 465 0)).d.hs = HS) && decide ((decode (ns.getD 465 0)).kind = 2)) = true := by decide +kernel

theorem q466f : finOK (rowsK3 2) (decode (ns.getD 466 0)).d (decode (ns.getD 466 0)).Fb (decode (ns.getD 466 0)).Bb = true := by decide +kernel
theorem q466z : c0OKK 2 (decode (ns.getD 466 0)).d = true := by decide +kernel
theorem q466r0 : rowOK (rowsK3 2) (decode (ns.getD 466 0)).d (decode (ns.getD 466 0)).Fb 0 = true := by decide +kernel
theorem q466r1 : rowOK (rowsK3 2) (decode (ns.getD 466 0)).d (decode (ns.getD 466 0)).Fb 1 = true := by decide +kernel
theorem q466r2 : rowOK (rowsK3 2) (decode (ns.getD 466 0)).d (decode (ns.getD 466 0)).Fb 2 = true := by decide +kernel
theorem q466r3 : rowOK (rowsK3 2) (decode (ns.getD 466 0)).d (decode (ns.getD 466 0)).Fb 3 = true := by decide +kernel
theorem q466r4 : rowOK (rowsK3 2) (decode (ns.getD 466 0)).d (decode (ns.getD 466 0)).Fb 4 = true := by decide +kernel
theorem q466r5 : rowOK (rowsK3 2) (decode (ns.getD 466 0)).d (decode (ns.getD 466 0)).Fb 5 = true := by decide +kernel
theorem q466c0 : colOK (rowsK3 2) (decode (ns.getD 466 0)).d (decode (ns.getD 466 0)).Bb 0 = true := by decide +kernel
theorem q466c1 : colOK (rowsK3 2) (decode (ns.getD 466 0)).d (decode (ns.getD 466 0)).Bb 1 = true := by decide +kernel
theorem q466c2 : colOK (rowsK3 2) (decode (ns.getD 466 0)).d (decode (ns.getD 466 0)).Bb 2 = true := by decide +kernel
theorem q466c3 : colOK (rowsK3 2) (decode (ns.getD 466 0)).d (decode (ns.getD 466 0)).Bb 3 = true := by decide +kernel
theorem q466c4 : colOK (rowsK3 2) (decode (ns.getD 466 0)).d (decode (ns.getD 466 0)).Bb 4 = true := by decide +kernel
theorem q466c5 : colOK (rowsK3 2) (decode (ns.getD 466 0)).d (decode (ns.getD 466 0)).Bb 5 = true := by decide +kernel
theorem q466t : C143ESC.CovT4.treeOK 3 ns 466 ayQ byQ (C143ESC.CovT4.decodeQT 0x303) (0, 0) C143ESC.CovT4.W0 = true := by decide +kernel
theorem q466m : (decide ((decode (ns.getD 466 0)).d.s0 = S0) && decide ((decode (ns.getD 466 0)).d.hs = HS) && decide ((decode (ns.getD 466 0)).kind = 2)) = true := by decide +kernel

theorem q467f : finOK (rowsK3 2) (decode (ns.getD 467 0)).d (decode (ns.getD 467 0)).Fb (decode (ns.getD 467 0)).Bb = true := by decide +kernel
theorem q467z : c0OKK 2 (decode (ns.getD 467 0)).d = true := by decide +kernel
theorem q467r0 : rowOK (rowsK3 2) (decode (ns.getD 467 0)).d (decode (ns.getD 467 0)).Fb 0 = true := by decide +kernel
theorem q467r1 : rowOK (rowsK3 2) (decode (ns.getD 467 0)).d (decode (ns.getD 467 0)).Fb 1 = true := by decide +kernel
theorem q467r2 : rowOK (rowsK3 2) (decode (ns.getD 467 0)).d (decode (ns.getD 467 0)).Fb 2 = true := by decide +kernel
theorem q467r3 : rowOK (rowsK3 2) (decode (ns.getD 467 0)).d (decode (ns.getD 467 0)).Fb 3 = true := by decide +kernel
theorem q467r4 : rowOK (rowsK3 2) (decode (ns.getD 467 0)).d (decode (ns.getD 467 0)).Fb 4 = true := by decide +kernel
theorem q467r5 : rowOK (rowsK3 2) (decode (ns.getD 467 0)).d (decode (ns.getD 467 0)).Fb 5 = true := by decide +kernel
theorem q467c0 : colOK (rowsK3 2) (decode (ns.getD 467 0)).d (decode (ns.getD 467 0)).Bb 0 = true := by decide +kernel
theorem q467c1 : colOK (rowsK3 2) (decode (ns.getD 467 0)).d (decode (ns.getD 467 0)).Bb 1 = true := by decide +kernel
theorem q467c2 : colOK (rowsK3 2) (decode (ns.getD 467 0)).d (decode (ns.getD 467 0)).Bb 2 = true := by decide +kernel
theorem q467c3 : colOK (rowsK3 2) (decode (ns.getD 467 0)).d (decode (ns.getD 467 0)).Bb 3 = true := by decide +kernel
theorem q467c4 : colOK (rowsK3 2) (decode (ns.getD 467 0)).d (decode (ns.getD 467 0)).Bb 4 = true := by decide +kernel
theorem q467c5 : colOK (rowsK3 2) (decode (ns.getD 467 0)).d (decode (ns.getD 467 0)).Bb 5 = true := by decide +kernel
theorem q467t : C143ESC.CovT4.treeOK 3 ns 467 ayQ byQ (C143ESC.CovT4.decodeQT 0x303) (0, 0) C143ESC.CovT4.W0 = true := by decide +kernel
theorem q467m : (decide ((decode (ns.getD 467 0)).d.s0 = S0) && decide ((decode (ns.getD 467 0)).d.hs = HS) && decide ((decode (ns.getD 467 0)).kind = 2)) = true := by decide +kernel

end CPLXT.ArcII.S95427

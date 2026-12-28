import BwW3Bridge_v1
import W1Fc2025_P0All_v1
import W2T2bPieces_v1

/-! W3-chart face exclusion for the W1 sheared block `W2T2bPieces.S_c2025_P0` (shared module W2T2bPieces_v1): the fit of the certificate to the
block constants and `PSSNoFace` of the block (w1pbFace1, emit_w1_lean_v1.py; checker = gbipbnd3sc's BwW3 fast checker). -/

noncomputable section

namespace W1Fc2025_P0

open Complex Z1 HpZ1.E5BwScaledV1 HpZ1.E5BwPSSV1

def S : BwPSS := W2T2bPieces.S_c2025_P0

theorem fit : BwW3.FitS S BLK ROOT where
  hta := by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]
  hκ := by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]
  c0m := by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]
  su := by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]
  d_c := by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]
  d_r := by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]
  t_lo := by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]
  t_hi := by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]
  re_c := by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]
  re_r := by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]
  im_c := by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]
  im_r := by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]
  w_lo := by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]
  w_hi := by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]
  wi_lo := by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]
  wi_hi := by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]
  k2o := by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]
  k2i := by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]
  W3 := BwF.SqFit.of (by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]) (by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]) (by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]) (by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]) (by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]) (by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]) (by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]) (by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR])
  v02 := BwF.SqFit.of (by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]) (by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]) (by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]) (by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]) (by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]) (by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]) (by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]) (by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR])
  n03 := BwF.SqFit.of (by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]) (by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]) (by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]) (by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]) (by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]) (by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]) (by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR]) (by norm_num [S, W2T2bPieces.S_c2025_P0, BLK, ROOT, SCR])

/-- **the face-exclusion target** for the block. -/
theorem pssNoFace : PSSNoFace S := BwW3.pssNoFace_of_blockS top_ok' mods_ok fit

/-- the same, stated on the shared block constant. -/
theorem pssNoFace_blk : PSSNoFace W2T2bPieces.S_c2025_P0 := pssNoFace

end W1Fc2025_P0

end

#print axioms W1Fc2025_P0.pssNoFace_blk

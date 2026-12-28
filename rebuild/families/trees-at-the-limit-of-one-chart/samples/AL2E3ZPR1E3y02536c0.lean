import AL2E3ZPR1E3y02536c0_s0

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! AL2E3ZPR1E3y02536c0 (hpAL2, e3lim/py/e3zp_emit_v4.py): the column tree of `WE3PR1E3y02536.P0` from its 1 subtrees. -/

namespace AL2E3ZPR1E3y02536c0
open HpureE3Zone2 AL2E3ZP WallE1

def T : ZTree := AL2E3ZPR1E3y02536c0_s0.S
theorem T_ok : checkTree WE3PR1E3y02536.P0.S.Ku (WE3PR1E3y02536.P0.S.Kci 0) (WE3PR1E3y02536.P0.S.Kci 1) (WE3PR1E3y02536.P0.S.Kci 2) (WE3PR1E3y02536.P0.S.Kci 3) (WE3PR1E3y02536.P0.S.Kci 4) (2215641088) (2271215616) (10636754944) (10653532160) T = true := by
  exact AL2E3ZPR1E3y02536c0_s0.S_ok

end AL2E3ZPR1E3y02536c0

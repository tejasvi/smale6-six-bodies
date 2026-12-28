import AL2E3ZPHPAw39bc0_s0
import AL2E3ZPHPAw39bc0_s1
import AL2E3ZPHPAw39bc0_s2
import AL2E3ZPHPAw39bc0_s3
import AL2E3ZPHPAw39bc0_s4
import AL2E3ZPHPAw39bc0_s5

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! AL2E3ZPHPAw39bc0 (e3union1, py/e3zp_emit_k2_v2.py; E3ZPK2 NS, one decide per leaf): the column tree of `WE3PHPAw39b.P0` from its 6 subtrees. -/

namespace AL2E3ZPHPAw39bc0
open HpureE3Zone2 AL2E3ZP E3ZPK2 WallE1

def T : ZTree := (ZTree.sX2 (ZTree.sX2 (ZTree.sX3 AL2E3ZPHPAw39bc0_s0.S AL2E3ZPHPAw39bc0_s1.S) (ZTree.sX3 AL2E3ZPHPAw39bc0_s2.S AL2E3ZPHPAw39bc0_s3.S)) (ZTree.sX2 AL2E3ZPHPAw39bc0_s4.S AL2E3ZPHPAw39bc0_s5.S))
theorem T_ok : checkTree2 3 WE3PHPAw39b.P0.S.Ku (WE3PHPAw39b.P0.S.Kci 0) (WE3PHPAw39b.P0.S.Kci 1) (WE3PHPAw39b.P0.S.Kci 2) (WE3PHPAw39b.P0.S.Kci 3) (WE3PHPAw39b.P0.S.Kci 4) (10468982784) (10737418240) (27111981056) (27380416512) T = true := by
  simp only [T, checkTree2, Bool.and_eq_true, Int.reduceAdd, Int.reduceDiv]
  exact ⟨⟨⟨AL2E3ZPHPAw39bc0_s0.S_ok, AL2E3ZPHPAw39bc0_s1.S_ok⟩, ⟨AL2E3ZPHPAw39bc0_s2.S_ok, AL2E3ZPHPAw39bc0_s3.S_ok⟩⟩, ⟨AL2E3ZPHPAw39bc0_s4.S_ok, AL2E3ZPHPAw39bc0_s5.S_ok⟩⟩

end AL2E3ZPHPAw39bc0

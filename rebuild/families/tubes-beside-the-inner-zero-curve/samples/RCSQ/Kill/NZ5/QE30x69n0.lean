import ANFL.KTV2
import RCSQ.Box.NZ5.QE30x69n0

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option Elab.async false

/-! # RCSQ.Kill.NZ5.QE30x69n0 (rcTubeK1, 2026-12-25, written by anClip9's pair/py4/kill_T_v2.py; input 3, core, face curve): the kills of the single tubes of `RCSQ.Box.NZ5.QE30x69n0`, block and sign partner, in the words of the rows (`FCPW.KT`). Standard axioms only. -/

namespace RCSQ.Kill.NZ5.QE30x69n0

open MixTM5 MixTMC6 MixTMS MixTMKits5 FCF FCPL FCPO RCSQ.Frame.NZ5 RCSQ.Box.NZ5.QE30x69n0

theorem k0_b : ANFL.lfB K10 K5 K7 K5 K5_lok K5_lok ANFL.Ct.T2.C c0_pc c0_h c0_rR c0_rI c0_X prog1 27 (.nu 0) (.nu 1) = true := by decide +kernel
theorem k0 (A : Bool) : ANFL.RowK2 rc ra rb K10 K7 c0_pc c0_h c0_rR c0_rI c0_X A (ANFL.K2P A) := ANFL.row2_of D K10 K5 K7 K5 K10_lok K5_lok K5_lok rfl rfl rfl rfl ANFL.Tube.ccast55 _ _ k0_b A

theorem k1_b : ANFL.lfB K10 K5 K7 K5 K5_lok K5_lok ANFL.Ct.T2.C c1_pc c1_h c1_rR c1_rI c1_X prog1 27 (.nu 0) (.nu 1) = true := by decide +kernel
theorem k1 (A : Bool) : ANFL.RowK2 rc ra rb K10 K7 c1_pc c1_h c1_rR c1_rI c1_X A (ANFL.K2P A) := ANFL.row2_of D K10 K5 K7 K5 K10_lok K5_lok K5_lok rfl rfl rfl rfl ANFL.Tube.ccast55 _ _ k1_b A

theorem k2_b : ANFL.lfB K10 K5 K7 K5 K5_lok K5_lok ANFL.Ct.T2.C c2_pc c2_h c2_rR c2_rI c2_X prog1 27 (.nu 0) (.nu 1) = true := by decide +kernel
theorem k2 (A : Bool) : ANFL.RowK2 rc ra rb K10 K7 c2_pc c2_h c2_rR c2_rI c2_X A (ANFL.K2P A) := ANFL.row2_of D K10 K5 K7 K5 K10_lok K5_lok K5_lok rfl rfl rfl rfl ANFL.Tube.ccast55 _ _ k2_b A

theorem k3_b : ANFL.lfB K10 K5 K7 K5 K5_lok K5_lok ANFL.Ct.T2.C c3_pc c3_h c3_rR c3_rI c3_X prog1 27 (.nu 0) (.nu 1) = true := by decide +kernel
theorem k3 (A : Bool) : ANFL.RowK2 rc ra rb K10 K7 c3_pc c3_h c3_rR c3_rI c3_X A (ANFL.K2P A) := ANFL.row2_of D K10 K5 K7 K5 K10_lok K5_lok K5_lok rfl rfl rfl rfl ANFL.Tube.ccast55 _ _ k3_b A

end RCSQ.Kill.NZ5.QE30x69n0

#print axioms RCSQ.Kill.NZ5.QE30x69n0.k0
#print axioms RCSQ.Kill.NZ5.QE30x69n0.k1
#print axioms RCSQ.Kill.NZ5.QE30x69n0.k2
#print axioms RCSQ.Kill.NZ5.QE30x69n0.k3

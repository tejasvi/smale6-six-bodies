import C143T0TM2Check_v1

/-
C143ESCH.T0C4.RecipDefV1: the Mathlib-free definition of ctm2InvReal1 (degree-2 CTm2 enclosure of 1/m2 =
SCALE / (m2c + h2 t1) on t1 in [-1, 1], 0 <= h2 < m2c); soundness in C143ESCH.T0C4.RecipV1. Kept Init-only (like the base checker
C143T0TM2Check_v1) so that the chart-4 checker modules and the T0 box modules that use them stay light.
-/

namespace C143ESCH.T0C4

open Smale6AllMasses.C143NonReal.FastCheckV2
open Smale6AllMasses.C143NonReal.TM2CheckV1

def ctm2InvReal1 (m2c h2 : Int) : CTm2 :=
  let A0 := Int.ediv (SCALE * SCALE) m2c
  let A1 := -(Int.ediv (h2 * SCALE * SCALE) (m2c * m2c))
  let A3 := Int.ediv (h2 * h2 * SCALE * SCALE) (m2c * m2c * m2c)
  let R := Int.ediv (h2 * h2 * h2 * SCALE * SCALE) (m2c * m2c * m2c * (m2c - h2)) + 4
  CTm2.mk (CInt.mk A0 0) (CInt.mk A1 0) cintZero (CInt.mk A3 0) cintZero cintZero R 0

end C143ESCH.T0C4

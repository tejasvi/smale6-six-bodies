/- GSC1Z48U2ZM48mB00: its boxes are those of a table of another file;
   the parts put together. -/
import GSC1Z48U2ZM48mB00EqP0
import GSC1Z48U2ZM48mB00EqP1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.GBSL.ZoneCertU2ZM48mB00

open Smale6AllMasses.CaseIpB2.NSO2.Tree

theorem eq_join {P : Nat -> Prop} {a b c : Nat} (h1 : forall k, a <= k -> k < b -> P k) (h2 : forall k, b <= k -> k < c -> P k) :
    forall k, a <= k -> k < c -> P k := by
  intro k ha hc
  by_cases hk : k < b
  · exact h1 k ha hk
  · exact h2 k (by omega) hc

theorem rootBox_eq : forall i, i < NRoots -> rootBox i = Smale6AllMasses.CaseIpB2.NSO2.Z1213.PT.ZM48m.zrootM2b00 (i) := fun i hi =>
  (eq_join eq_part_0 eq_part_1) i (Nat.zero_le i) (Nat.lt_of_lt_of_le hi (Nat.le_of_eq NRoots_eq))

end Smale6AllMasses.CaseIpB2.NSO2.GBSL.ZoneCertU2ZM48mB00

#print axioms Smale6AllMasses.CaseIpB2.NSO2.GBSL.ZoneCertU2ZM48mB00.rootBox_eq

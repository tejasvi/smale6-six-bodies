/- GSC1Z48U2ZM48mB00: its boxes from number 0 up to, but not including, number 1024 are those of a table of another file. -/
import GSC1Z48U2ZM48mB00Final
import NSZPTabM2ZM48mB00_v1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.GBSL.ZoneCertU2ZM48mB00

open Smale6AllMasses.CaseIpB2.NSO2.Tree

theorem eq_join_p0 {P : Nat -> Prop} {a b c : Nat} (h1 : forall k, a <= k -> k < b -> P k) (h2 : forall k, b <= k -> k < c -> P k) :
    forall k, a <= k -> k < c -> P k := by
  intro k ha hc
  by_cases hk : k < b
  · exact h1 k ha hk
  · exact h2 k (by omega) hc

theorem eq_seg_0 : forall k, 0 <= k -> k < 256 -> rootBox k = Smale6AllMasses.CaseIpB2.NSO2.Z1213.PT.ZM48m.zrootM2b00 (k) := by
  have h : forall j, j < 256 -> rootBox (0 + j) = Smale6AllMasses.CaseIpB2.NSO2.Z1213.PT.ZM48m.zrootM2b00 ((0 + j)) := by decide +kernel
  intro k h1 h2
  have h3 := h (k - 0) (by omega)
  rwa [show 0 + (k - 0) = k by omega] at h3

theorem eq_seg_256 : forall k, 256 <= k -> k < 512 -> rootBox k = Smale6AllMasses.CaseIpB2.NSO2.Z1213.PT.ZM48m.zrootM2b00 (k) := by
  have h : forall j, j < 256 -> rootBox (256 + j) = Smale6AllMasses.CaseIpB2.NSO2.Z1213.PT.ZM48m.zrootM2b00 ((256 + j)) := by decide +kernel
  intro k h1 h2
  have h3 := h (k - 256) (by omega)
  rwa [show 256 + (k - 256) = k by omega] at h3

theorem eq_seg_512 : forall k, 512 <= k -> k < 768 -> rootBox k = Smale6AllMasses.CaseIpB2.NSO2.Z1213.PT.ZM48m.zrootM2b00 (k) := by
  have h : forall j, j < 256 -> rootBox (512 + j) = Smale6AllMasses.CaseIpB2.NSO2.Z1213.PT.ZM48m.zrootM2b00 ((512 + j)) := by decide +kernel
  intro k h1 h2
  have h3 := h (k - 512) (by omega)
  rwa [show 512 + (k - 512) = k by omega] at h3

theorem eq_seg_768 : forall k, 768 <= k -> k < 1024 -> rootBox k = Smale6AllMasses.CaseIpB2.NSO2.Z1213.PT.ZM48m.zrootM2b00 (k) := by
  have h : forall j, j < 256 -> rootBox (768 + j) = Smale6AllMasses.CaseIpB2.NSO2.Z1213.PT.ZM48m.zrootM2b00 ((768 + j)) := by decide +kernel
  intro k h1 h2
  have h3 := h (k - 768) (by omega)
  rwa [show 768 + (k - 768) = k by omega] at h3

theorem eq_part_0 : forall k, 0 <= k -> k < 1024 -> rootBox k = Smale6AllMasses.CaseIpB2.NSO2.Z1213.PT.ZM48m.zrootM2b00 (k) := (eq_join_p0 eq_seg_0 (eq_join_p0 eq_seg_256 (eq_join_p0 eq_seg_512 eq_seg_768)))

end Smale6AllMasses.CaseIpB2.NSO2.GBSL.ZoneCertU2ZM48mB00

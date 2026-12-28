/- glue part AnnHkL2r6343G_0 of the tree AnnHkL2r6343: 13 boxes,
   each done because its certificate is right and its children are done, with the root of the tree. -/
import P3ZZ6BLPmmWABoxAnnG_v2
import AnnHkL2r6343_0
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import AnnHkL2r6343G_g0_0
import AnnHkL2r6343G_g1_0
import AnnHkL2r6343G_g2_0
import AnnHkL2r6343G_g3_0
import AnnHkL2r6343G_g4_0
import AnnHkL2r6343G_g5_0
import AnnHkL2r6343G_g6_0
import AnnHkL2r6343G_g7_0

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.AnnHkL2r6343

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSDFormGb

theorem ok_c12 (hst : Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.StageZ) (hcs : Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxCFB12.StageZCut) (Reg : NSDFormPoint -> Prop) (hLB : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> Smale6AllMasses.CaseIpB2.NSO2.ZO6Kit.lamBig24 (-1 : Complex) (1 : Int) p -> Reg p) (hMu : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.MuMiss (-17694720) 393216 185366 p -> Reg p) (hR0 : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> norm (Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.Yv p) <= 3 -> Reg p) (hR1 : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> 16 < norm (Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.Yv p) -> Reg p) : forall e, Nat.testBit 255 e = true -> Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.KillOKA Reg box_c12 :=
  Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.treeCheckAll_sound_A hst hcs Reg (-17694720) 393216 185366 hLB hMu hR0 hR1 0 box_c12 255 tree_c12 _ cert_c12 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl
    · exact ok_c20 hst hcs Reg hLB hMu hR0 hR1
    )

theorem ok_c11 (hst : Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.StageZ) (hcs : Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxCFB12.StageZCut) (Reg : NSDFormPoint -> Prop) (hLB : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> Smale6AllMasses.CaseIpB2.NSO2.ZO6Kit.lamBig24 (-1 : Complex) (1 : Int) p -> Reg p) (hMu : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.MuMiss (-17694720) 393216 185366 p -> Reg p) (hR0 : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> norm (Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.Yv p) <= 3 -> Reg p) (hR1 : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> 16 < norm (Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.Yv p) -> Reg p) : forall e, Nat.testBit 255 e = true -> Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.KillOKA Reg box_c11 :=
  Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.treeCheckAll_sound_A hst hcs Reg (-17694720) 393216 185366 hLB hMu hR0 hR1 0 box_c11 255 tree_c11 _ cert_c11 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c18 hst hcs Reg hLB hMu hR0 hR1
    · exact ok_c19 hst hcs Reg hLB hMu hR0 hR1
    )

theorem ok_c10 (hst : Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.StageZ) (hcs : Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxCFB12.StageZCut) (Reg : NSDFormPoint -> Prop) (hLB : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> Smale6AllMasses.CaseIpB2.NSO2.ZO6Kit.lamBig24 (-1 : Complex) (1 : Int) p -> Reg p) (hMu : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.MuMiss (-17694720) 393216 185366 p -> Reg p) (hR0 : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> norm (Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.Yv p) <= 3 -> Reg p) (hR1 : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> 16 < norm (Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.Yv p) -> Reg p) : forall e, Nat.testBit 255 e = true -> Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.KillOKA Reg box_c10 :=
  Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.treeCheckAll_sound_A hst hcs Reg (-17694720) 393216 185366 hLB hMu hR0 hR1 0 box_c10 255 tree_c10 _ cert_c10 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl
    · exact ok_c17 hst hcs Reg hLB hMu hR0 hR1
    )

theorem ok_c9 (hst : Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.StageZ) (hcs : Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxCFB12.StageZCut) (Reg : NSDFormPoint -> Prop) (hLB : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> Smale6AllMasses.CaseIpB2.NSO2.ZO6Kit.lamBig24 (-1 : Complex) (1 : Int) p -> Reg p) (hMu : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.MuMiss (-17694720) 393216 185366 p -> Reg p) (hR0 : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> norm (Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.Yv p) <= 3 -> Reg p) (hR1 : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> 16 < norm (Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.Yv p) -> Reg p) : forall e, Nat.testBit 255 e = true -> Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.KillOKA Reg box_c9 :=
  Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.treeCheckAll_sound_A hst hcs Reg (-17694720) 393216 185366 hLB hMu hR0 hR1 0 box_c9 255 tree_c9 _ cert_c9 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c15 hst hcs Reg hLB hMu hR0 hR1
    · exact ok_c16 hst hcs Reg hLB hMu hR0 hR1
    )

theorem ok_c8 (hst : Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.StageZ) (hcs : Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxCFB12.StageZCut) (Reg : NSDFormPoint -> Prop) (hLB : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> Smale6AllMasses.CaseIpB2.NSO2.ZO6Kit.lamBig24 (-1 : Complex) (1 : Int) p -> Reg p) (hMu : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.MuMiss (-17694720) 393216 185366 p -> Reg p) (hR0 : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> norm (Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.Yv p) <= 3 -> Reg p) (hR1 : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> 16 < norm (Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.Yv p) -> Reg p) : forall e, Nat.testBit 255 e = true -> Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.KillOKA Reg box_c8 :=
  Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.treeCheckAll_sound_A hst hcs Reg (-17694720) 393216 185366 hLB hMu hR0 hR1 0 box_c8 255 tree_c8 _ cert_c8 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl
    · exact ok_c14 hst hcs Reg hLB hMu hR0 hR1
    )

theorem ok_c7 (hst : Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.StageZ) (hcs : Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxCFB12.StageZCut) (Reg : NSDFormPoint -> Prop) (hLB : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> Smale6AllMasses.CaseIpB2.NSO2.ZO6Kit.lamBig24 (-1 : Complex) (1 : Int) p -> Reg p) (hMu : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.MuMiss (-17694720) 393216 185366 p -> Reg p) (hR0 : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> norm (Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.Yv p) <= 3 -> Reg p) (hR1 : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> 16 < norm (Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.Yv p) -> Reg p) : forall e, Nat.testBit 255 e = true -> Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.KillOKA Reg box_c7 :=
  Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.treeCheckAll_sound_A hst hcs Reg (-17694720) 393216 185366 hLB hMu hR0 hR1 0 box_c7 255 tree_c7 _ cert_c7 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl
    · exact ok_c13 hst hcs Reg hLB hMu hR0 hR1
    )

theorem ok_c6 (hst : Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.StageZ) (hcs : Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxCFB12.StageZCut) (Reg : NSDFormPoint -> Prop) (hLB : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> Smale6AllMasses.CaseIpB2.NSO2.ZO6Kit.lamBig24 (-1 : Complex) (1 : Int) p -> Reg p) (hMu : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.MuMiss (-17694720) 393216 185366 p -> Reg p) (hR0 : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> norm (Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.Yv p) <= 3 -> Reg p) (hR1 : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> 16 < norm (Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.Yv p) -> Reg p) : forall e, Nat.testBit 255 e = true -> Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.KillOKA Reg box_c6 :=
  Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.treeCheckAll_sound_A hst hcs Reg (-17694720) 393216 185366 hLB hMu hR0 hR1 0 box_c6 255 tree_c6 _ cert_c6 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c11 hst hcs Reg hLB hMu hR0 hR1
    · exact ok_c12 hst hcs Reg hLB hMu hR0 hR1
    )

theorem ok_c5 (hst : Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.StageZ) (hcs : Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxCFB12.StageZCut) (Reg : NSDFormPoint -> Prop) (hLB : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> Smale6AllMasses.CaseIpB2.NSO2.ZO6Kit.lamBig24 (-1 : Complex) (1 : Int) p -> Reg p) (hMu : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.MuMiss (-17694720) 393216 185366 p -> Reg p) (hR0 : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> norm (Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.Yv p) <= 3 -> Reg p) (hR1 : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> 16 < norm (Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.Yv p) -> Reg p) : forall e, Nat.testBit 255 e = true -> Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.KillOKA Reg box_c5 :=
  Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.treeCheckAll_sound_A hst hcs Reg (-17694720) 393216 185366 hLB hMu hR0 hR1 0 box_c5 255 tree_c5 _ cert_c5 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c9 hst hcs Reg hLB hMu hR0 hR1
    · exact ok_c10 hst hcs Reg hLB hMu hR0 hR1
    )

theorem ok_c4 (hst : Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.StageZ) (hcs : Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxCFB12.StageZCut) (Reg : NSDFormPoint -> Prop) (hLB : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> Smale6AllMasses.CaseIpB2.NSO2.ZO6Kit.lamBig24 (-1 : Complex) (1 : Int) p -> Reg p) (hMu : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.MuMiss (-17694720) 393216 185366 p -> Reg p) (hR0 : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> norm (Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.Yv p) <= 3 -> Reg p) (hR1 : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> 16 < norm (Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.Yv p) -> Reg p) : forall e, Nat.testBit 255 e = true -> Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.KillOKA Reg box_c4 :=
  Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.treeCheckAll_sound_A hst hcs Reg (-17694720) 393216 185366 hLB hMu hR0 hR1 0 box_c4 255 tree_c4 _ cert_c4 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl
    · exact ok_c8 hst hcs Reg hLB hMu hR0 hR1
    )

theorem ok_c3 (hst : Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.StageZ) (hcs : Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxCFB12.StageZCut) (Reg : NSDFormPoint -> Prop) (hLB : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> Smale6AllMasses.CaseIpB2.NSO2.ZO6Kit.lamBig24 (-1 : Complex) (1 : Int) p -> Reg p) (hMu : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.MuMiss (-17694720) 393216 185366 p -> Reg p) (hR0 : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> norm (Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.Yv p) <= 3 -> Reg p) (hR1 : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> 16 < norm (Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.Yv p) -> Reg p) : forall e, Nat.testBit 255 e = true -> Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.KillOKA Reg box_c3 :=
  Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.treeCheckAll_sound_A hst hcs Reg (-17694720) 393216 185366 hLB hMu hR0 hR1 0 box_c3 255 tree_c3 _ cert_c3 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl
    · exact ok_c7 hst hcs Reg hLB hMu hR0 hR1
    )

theorem ok_c2 (hst : Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.StageZ) (hcs : Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxCFB12.StageZCut) (Reg : NSDFormPoint -> Prop) (hLB : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> Smale6AllMasses.CaseIpB2.NSO2.ZO6Kit.lamBig24 (-1 : Complex) (1 : Int) p -> Reg p) (hMu : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.MuMiss (-17694720) 393216 185366 p -> Reg p) (hR0 : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> norm (Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.Yv p) <= 3 -> Reg p) (hR1 : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> 16 < norm (Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.Yv p) -> Reg p) : forall e, Nat.testBit 255 e = true -> Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.KillOKA Reg box_c2 :=
  Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.treeCheckAll_sound_A hst hcs Reg (-17694720) 393216 185366 hLB hMu hR0 hR1 0 box_c2 255 tree_c2 _ cert_c2 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c5 hst hcs Reg hLB hMu hR0 hR1
    · exact ok_c6 hst hcs Reg hLB hMu hR0 hR1
    )

theorem ok_c1 (hst : Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.StageZ) (hcs : Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxCFB12.StageZCut) (Reg : NSDFormPoint -> Prop) (hLB : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> Smale6AllMasses.CaseIpB2.NSO2.ZO6Kit.lamBig24 (-1 : Complex) (1 : Int) p -> Reg p) (hMu : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.MuMiss (-17694720) 393216 185366 p -> Reg p) (hR0 : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> norm (Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.Yv p) <= 3 -> Reg p) (hR1 : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> 16 < norm (Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.Yv p) -> Reg p) : forall e, Nat.testBit 255 e = true -> Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.KillOKA Reg box_c1 :=
  Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.treeCheckAll_sound_A hst hcs Reg (-17694720) 393216 185366 hLB hMu hR0 hR1 0 box_c1 255 tree_c1 _ cert_c1 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c3 hst hcs Reg hLB hMu hR0 hR1
    · exact ok_c4 hst hcs Reg hLB hMu hR0 hR1
    )

theorem ok_c0 (hst : Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.StageZ) (hcs : Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxCFB12.StageZCut) (Reg : NSDFormPoint -> Prop) (hLB : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> Smale6AllMasses.CaseIpB2.NSO2.ZO6Kit.lamBig24 (-1 : Complex) (1 : Int) p -> Reg p) (hMu : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.MuMiss (-17694720) 393216 185366 p -> Reg p) (hR0 : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> norm (Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.Yv p) <= 3 -> Reg p) (hR1 : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> 16 < norm (Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.Yv p) -> Reg p) : forall e, Nat.testBit 255 e = true -> Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.KillOKA Reg box_c0 :=
  Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.treeCheckAll_sound_A hst hcs Reg (-17694720) 393216 185366 hLB hMu hR0 hR1 0 box_c0 255 tree_c0 _ cert_c0 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c1 hst hcs Reg hLB hMu hR0 hR1
    · exact ok_c2 hst hcs Reg hLB hMu hR0 hR1
    )

/-- per-tree root (annGen1): the checker's per-tree conclusion on the pocket's root box, literal mu entry cx -17694720 cy 393216 r 185366 -/
theorem root_AnnHkL2r6343 (hst : Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.StageZ) (hcs : Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxCFB12.StageZCut) (Reg : NSDFormPoint -> Prop) (hLB : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> Smale6AllMasses.CaseIpB2.NSO2.ZO6Kit.lamBig24 (-1 : Complex) (1 : Int) p -> Reg p) (hMu : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.MuMiss (-17694720) 393216 185366 p -> Reg p) (hR0 : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> norm (Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.Yv p) <= 3 -> Reg p) (hR1 : forall p, Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.InStripA p -> 16 < norm (Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxB12.Yv p) -> Reg p) : Smale6AllMasses.CaseIpB2.NSO2.P3YS.ZZ6BLPmmWABoxAnnGV2.KillOKA Reg (Box.mk 1077019478773 1084516861774 34359738368 273159920025 296846829499 323832904908 (-17592186044416) 17592186044416 (-17592186044416) 17592186044416) :=
  ok_c0 hst hcs Reg hLB hMu hR0 hR1 0 (by decide)

/-- the four exact corner facts of the mu entry (shape of P3B2ZoomAnnGlue_v1.muEntry_normSq_le c00 / c01 / c10 / c11) -/
theorem corner00_AnnHkL2r6343 : ((16777216 : ℝ) * (-1 : ℝ) * ((51539607552 : ℝ) / 1099511627776) + ((16777216 : ℝ) * (-1 : ℝ) - (-17694720 : ℝ))) ^ 2 + ((16777216 : ℝ) * (-1 : ℝ) * ((-34359738368 : ℝ) / 1099511627776) + -(393216 : ℝ)) ^ 2 ≤ ((185366 : ℝ) - 1) ^ 2 := by norm_num
theorem corner01_AnnHkL2r6343 : ((16777216 : ℝ) * (-1 : ℝ) * ((51539607552 : ℝ) / 1099511627776) + ((16777216 : ℝ) * (-1 : ℝ) - (-17694720 : ℝ))) ^ 2 + ((16777216 : ℝ) * (-1 : ℝ) * ((-17179869184 : ℝ) / 1099511627776) + -(393216 : ℝ)) ^ 2 ≤ ((185366 : ℝ) - 1) ^ 2 := by norm_num
theorem corner10_AnnHkL2r6343 : ((16777216 : ℝ) * (-1 : ℝ) * ((68719476736 : ℝ) / 1099511627776) + ((16777216 : ℝ) * (-1 : ℝ) - (-17694720 : ℝ))) ^ 2 + ((16777216 : ℝ) * (-1 : ℝ) * ((-34359738368 : ℝ) / 1099511627776) + -(393216 : ℝ)) ^ 2 ≤ ((185366 : ℝ) - 1) ^ 2 := by norm_num
theorem corner11_AnnHkL2r6343 : ((16777216 : ℝ) * (-1 : ℝ) * ((68719476736 : ℝ) / 1099511627776) + ((16777216 : ℝ) * (-1 : ℝ) - (-17694720 : ℝ))) ^ 2 + ((16777216 : ℝ) * (-1 : ℝ) * ((-17179869184 : ℝ) / 1099511627776) + -(393216 : ℝ)) ^ 2 ≤ ((185366 : ℝ) - 1) ^ 2 := by norm_num

end Smale6AllMasses.CaseIpB2.NSO2.Cert.AnnHkL2r6343

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.AnnHkL2r6343.root_AnnHkL2r6343
#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.AnnHkL2r6343.corner00_AnnHkL2r6343
#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.AnnHkL2r6343.corner01_AnnHkL2r6343
#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.AnnHkL2r6343.corner10_AnnHkL2r6343
#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.AnnHkL2r6343.corner11_AnnHkL2r6343

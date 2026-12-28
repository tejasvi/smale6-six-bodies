/- tree W0YQ0Q0B3, joining file GlueTop: 108 theorems for the pieces c0 to c908: what is left open on each box is settled by its certificate and by the boxes that come out of it
-/
import NSVBoxAllW0YQ0OR_v1
import W0YQ0Q0B3GlueU_0
import W0YQ0Q0B3GlueU_1
import W0YQ0Q0B3GlueU_2
import W0YQ0Q0B3GlueU_3
import W0YQ0Q0B3GlueU_4
import W0YQ0Q0B3GlueU_5
import W0YQ0Q0B3GlueU_6
import W0YQ0Q0B3GlueU_7
import W0YQ0Q0B3GlueU_8
import W0YQ0Q0B3GlueU_9
import W0YQ0Q0B3GlueU_10
import W0YQ0Q0B3GlueU_11
import W0YQ0Q0B3GlueU_12
import W0YQ0Q0B3GlueU_13
import W0YQ0Q0B3GlueU_14
import W0YQ0Q0B3GlueU_15
import W0YQ0Q0B3GlueU_16
import W0YQ0Q0B3GlueU_17
import W0YQ0Q0B3GlueU_18
import W0YQ0Q0B3GlueU_19
import W0YQ0Q0B3GlueU_20
import W0YQ0Q0B3GlueU_21
import W0YQ0Q0B3GlueU_22
import W0YQ0Q0B3GlueU_23
import W0YQ0Q0B3GlueU_24
import W0YQ0Q0B3GlueU_25
import W0YQ0Q0B3GlueU_26
import W0YQ0Q0B3GlueU_27
import W0YQ0Q0B3GlueU_28
import W0YQ0Q0B3GlueU_29
import W0YQ0Q0B3GlueU_30
import W0YQ0Q0B3GlueU_31
import W0YQ0Q0B3GlueU_32
import W0YQ0Q0B3GlueU_33
import W0YQ0Q0B3GlueU_34
import W0YQ0Q0B3GlueU_35
import W0YQ0Q0B3GlueU_36
import W0YQ0Q0B3GlueU_37
import W0YQ0Q0B3GlueU_38
import W0YQ0Q0B3GlueU_39
import W0YQ0Q0B3GlueU_40
import W0YQ0Q0B3GlueU_41
import W0YQ0Q0B3GlueU_42
import W0YQ0Q0B3GlueU_43
import W0YQ0Q0B3GlueU_44
import W0YQ0Q0B3GlueU_45
import W0YQ0Q0B3GlueU_46
import W0YQ0Q0B3GlueU_47
import W0YQ0Q0B3GlueU_48
import W0YQ0Q0B3GlueU_49
import W0YQ0Q0B3GlueU_50
import W0YQ0Q0B3GlueU_51
import W0YQ0Q0B3GlueU_52
import W0YQ0Q0B3GlueU_53
import W0YQ0Q0B3GlueU_54
import W0YQ0Q0B3GlueU_55
import W0YQ0Q0B3GlueU_56
import W0YQ0Q0B3GlueU_57
import W0YQ0Q0B3GlueU_58
import W0YQ0Q0B3GlueU_59
import W0YQ0Q0B3GlueU_60
import W0YQ0Q0B3GlueU_61
import W0YQ0Q0B3GlueU_62
import W0YQ0Q0B3GlueU_63
import W0YQ0Q0B3GlueU_64
import W0YQ0Q0B3GlueU_65
import W0YQ0Q0B3GlueU_66
import W0YQ0Q0B3GlueU_67
import W0YQ0Q0B3GlueU_68
import W0YQ0Q0B3GlueU_69
import W0YQ0Q0B3GlueU_70
import W0YQ0Q0B3GlueU_71
import W0YQ0Q0B3GlueU_72
import W0YQ0Q0B3GlueU_73
import W0YQ0Q0B3GlueU_74
import W0YQ0Q0B3GlueU_75
import W0YQ0Q0B3GlueU_76
import W0YQ0Q0B3GlueU_77
import W0YQ0Q0B3GlueU_78
import W0YQ0Q0B3GlueU_79
import W0YQ0Q0B3GlueU_80
import W0YQ0Q0B3GlueU_81
import W0YQ0Q0B3GlueU_82
import W0YQ0Q0B3GlueU_83
import W0YQ0Q0B3GlueU_84
import W0YQ0Q0B3GlueU_85
import W0YQ0Q0B3GlueU_86
import W0YQ0Q0B3GlueU_87
import W0YQ0Q0B3GlueU_88
import W0YQ0Q0B3_0
import W0YQ0Q0B3_1
import W0YQ0Q0B3_2
import W0YQ0Q0B3_3
import W0YQ0Q0B3_5
import W0YQ0Q0B3_7
import W0YQ0Q0B3_13
import W0YQ0Q0B3_14

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.W0YQ0Q0B3

open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H3
open Smale6AllMasses.CaseIpB2.NSVQh
open Smale6AllMasses.CaseIpB2.NSVW0b
open Smale6AllMasses.CaseIpB2.NSO2.W0F.Q0ORBox

theorem ok_c326 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c326 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c326 255 (by decide) tree_c326 _ cert_c326 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c589 Reg hRegMu hRegZZ hReg hX
    · exact ok_c590 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c162 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c162 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c162 255 (by decide) tree_c162 _ cert_c162 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c325 Reg hRegMu hRegZZ hReg hX
    · exact ok_c326 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c80 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c80 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c80 255 (by decide) tree_c80 _ cert_c80 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c161 Reg hRegMu hRegZZ hReg hX
    · exact ok_c162 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c39 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c39 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c39 255 (by decide) tree_c39 _ cert_c39 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c79 Reg hRegMu hRegZZ hReg hX
    · exact ok_c80 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c334 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c334 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c334 255 (by decide) tree_c334 _ cert_c334 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c605 Reg hRegMu hRegZZ hReg hX
    · exact ok_c606 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c166 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c166 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c166 255 (by decide) tree_c166 _ cert_c166 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c333 Reg hRegMu hRegZZ hReg hX
    · exact ok_c334 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c82 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c82 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c82 255 (by decide) tree_c82 _ cert_c82 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c165 Reg hRegMu hRegZZ hReg hX
    · exact ok_c166 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c40 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c40 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c40 255 (by decide) tree_c40 _ cert_c40 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c81 Reg hRegMu hRegZZ hReg hX
    · exact ok_c82 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c19 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c19 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c19 255 (by decide) tree_c19 _ cert_c19 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c39 Reg hRegMu hRegZZ hReg hX
    · exact ok_c40 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c341 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c341 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c341 255 (by decide) tree_c341 _ cert_c341 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c619 Reg hRegMu hRegZZ hReg hX
    · exact ok_c620 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c170 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c170 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c170 255 (by decide) tree_c170 _ cert_c170 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c341 Reg hRegMu hRegZZ hReg hX
    · exact ok_c342 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c84 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c84 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c84 255 (by decide) tree_c84 _ cert_c84 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c169 Reg hRegMu hRegZZ hReg hX
    · exact ok_c170 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c41 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c41 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c41 255 (by decide) tree_c41 _ cert_c41 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c83 Reg hRegMu hRegZZ hReg hX
    · exact ok_c84 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c349 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c349 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c349 255 (by decide) tree_c349 _ cert_c349 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c635 Reg hRegMu hRegZZ hReg hX
    · exact ok_c636 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c174 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c174 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c174 255 (by decide) tree_c174 _ cert_c174 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c349 Reg hRegMu hRegZZ hReg hX
    · exact ok_c350 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c86 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c86 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c86 255 (by decide) tree_c86 _ cert_c86 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c173 Reg hRegMu hRegZZ hReg hX
    · exact ok_c174 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c42 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c42 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c42 255 (by decide) tree_c42 _ cert_c42 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c85 Reg hRegMu hRegZZ hReg hX
    · exact ok_c86 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c20 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c20 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c20 255 (by decide) tree_c20 _ cert_c20 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c41 Reg hRegMu hRegZZ hReg hX
    · exact ok_c42 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c9 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c9 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c9 255 (by decide) tree_c9 _ cert_c9 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c19 Reg hRegMu hRegZZ hReg hX
    · exact ok_c20 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c356 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c356 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c356 255 (by decide) tree_c356 _ cert_c356 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c649 Reg hRegMu hRegZZ hReg hX
    · exact ok_c650 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c177 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c177 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c177 255 (by decide) tree_c177 _ cert_c177 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c355 Reg hRegMu hRegZZ hReg hX
    · exact ok_c356 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c88 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c88 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c88 255 (by decide) tree_c88 _ cert_c88 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c177 Reg hRegMu hRegZZ hReg hX
    · exact ok_c178 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c43 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c43 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c43 255 (by decide) tree_c43 _ cert_c43 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c87 Reg hRegMu hRegZZ hReg hX
    · exact ok_c88 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c181 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c181 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c181 255 (by decide) tree_c181 _ cert_c181 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c363 Reg hRegMu hRegZZ hReg hX
    · exact ok_c364 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c90 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c90 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c90 255 (by decide) tree_c90 _ cert_c90 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c181 Reg hRegMu hRegZZ hReg hX
    · exact ok_c182 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c44 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c44 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c44 255 (by decide) tree_c44 _ cert_c44 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c89 Reg hRegMu hRegZZ hReg hX
    · exact ok_c90 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c21 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c21 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c21 255 (by decide) tree_c21 _ cert_c21 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c43 Reg hRegMu hRegZZ hReg hX
    · exact ok_c44 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c185 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c185 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c185 255 (by decide) tree_c185 _ cert_c185 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c371 Reg hRegMu hRegZZ hReg hX
    · exact ok_c372 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c92 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c92 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c92 255 (by decide) tree_c92 _ cert_c92 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c185 Reg hRegMu hRegZZ hReg hX
    · exact ok_c186 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c45 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c45 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c45 255 (by decide) tree_c45 _ cert_c45 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c91 Reg hRegMu hRegZZ hReg hX
    · exact ok_c92 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c94 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c94 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c94 255 (by decide) tree_c94 _ cert_c94 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c189 Reg hRegMu hRegZZ hReg hX
    · exact ok_c190 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c46 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c46 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c46 255 (by decide) tree_c46 _ cert_c46 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c93 Reg hRegMu hRegZZ hReg hX
    · exact ok_c94 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c22 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c22 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c22 255 (by decide) tree_c22 _ cert_c22 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c45 Reg hRegMu hRegZZ hReg hX
    · exact ok_c46 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c10 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c10 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c10 255 (by decide) tree_c10 _ cert_c10 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c21 Reg hRegMu hRegZZ hReg hX
    · exact ok_c22 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c4 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c4 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c4 255 (by decide) tree_c4 _ cert_c4 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c9 Reg hRegMu hRegZZ hReg hX
    · exact ok_c10 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c1 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c1 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c1 255 (by decide) tree_c1 _ cert_c1 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c3 Reg hRegMu hRegZZ hReg hX
    · exact ok_c4 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c5 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c5 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c5 255 (by decide) tree_c5 _ cert_c5 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c11 Reg hRegMu hRegZZ hReg hX
    · exact ok_c12 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c838 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c838 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c838 255 (by decide) tree_c838 _ cert_c838 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c1399 Reg hRegMu hRegZZ hReg hX
    · exact ok_c1400 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c450 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c450 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c450 255 (by decide) tree_c450 _ cert_c450 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c837 Reg hRegMu hRegZZ hReg hX
    · exact ok_c838 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c224 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c224 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c224 255 (by decide) tree_c224 _ cert_c224 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c449 Reg hRegMu hRegZZ hReg hX
    · exact ok_c450 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c111 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c111 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c111 255 (by decide) tree_c111 _ cert_c111 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c223 Reg hRegMu hRegZZ hReg hX
    · exact ok_c224 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c846 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c846 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c846 255 (by decide) tree_c846 _ cert_c846 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c1415 Reg hRegMu hRegZZ hReg hX
    · exact ok_c1416 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c454 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c454 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c454 255 (by decide) tree_c454 _ cert_c454 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c845 Reg hRegMu hRegZZ hReg hX
    · exact ok_c846 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c226 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c226 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c226 255 (by decide) tree_c226 _ cert_c226 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c453 Reg hRegMu hRegZZ hReg hX
    · exact ok_c454 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c112 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c112 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c112 255 (by decide) tree_c112 _ cert_c112 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c225 Reg hRegMu hRegZZ hReg hX
    · exact ok_c226 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c55 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c55 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c55 255 (by decide) tree_c55 _ cert_c55 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c111 Reg hRegMu hRegZZ hReg hX
    · exact ok_c112 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c854 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c854 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c854 255 (by decide) tree_c854 _ cert_c854 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c1431 Reg hRegMu hRegZZ hReg hX
    · exact ok_c1432 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c458 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c458 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c458 255 (by decide) tree_c458 _ cert_c458 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c853 Reg hRegMu hRegZZ hReg hX
    · exact ok_c854 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c228 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c228 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c228 255 (by decide) tree_c228 _ cert_c228 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c457 Reg hRegMu hRegZZ hReg hX
    · exact ok_c458 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c113 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c113 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c113 255 (by decide) tree_c113 _ cert_c113 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c227 Reg hRegMu hRegZZ hReg hX
    · exact ok_c228 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c862 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c862 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c862 255 (by decide) tree_c862 _ cert_c862 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c1447 Reg hRegMu hRegZZ hReg hX
    · exact ok_c1448 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c462 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c462 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c462 255 (by decide) tree_c462 _ cert_c462 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c861 Reg hRegMu hRegZZ hReg hX
    · exact ok_c862 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c230 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c230 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c230 255 (by decide) tree_c230 _ cert_c230 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c461 Reg hRegMu hRegZZ hReg hX
    · exact ok_c462 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c114 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c114 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c114 255 (by decide) tree_c114 _ cert_c114 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c229 Reg hRegMu hRegZZ hReg hX
    · exact ok_c230 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c56 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c56 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c56 255 (by decide) tree_c56 _ cert_c56 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c113 Reg hRegMu hRegZZ hReg hX
    · exact ok_c114 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c27 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c27 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c27 255 (by decide) tree_c27 _ cert_c27 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c55 Reg hRegMu hRegZZ hReg hX
    · exact ok_c56 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c466 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c466 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c466 255 (by decide) tree_c466 _ cert_c466 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c869 Reg hRegMu hRegZZ hReg hX
    · exact ok_c870 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c232 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c232 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c232 255 (by decide) tree_c232 _ cert_c232 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c465 Reg hRegMu hRegZZ hReg hX
    · exact ok_c466 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c115 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c115 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c115 255 (by decide) tree_c115 _ cert_c115 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c231 Reg hRegMu hRegZZ hReg hX
    · exact ok_c232 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c877 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c877 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c877 255 (by decide) tree_c877 _ cert_c877 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c1477 Reg hRegMu hRegZZ hReg hX
    · exact ok_c1478 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c470 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c470 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c470 255 (by decide) tree_c470 _ cert_c470 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c877 Reg hRegMu hRegZZ hReg hX
    · exact ok_c878 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c234 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c234 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c234 255 (by decide) tree_c234 _ cert_c234 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c469 Reg hRegMu hRegZZ hReg hX
    · exact ok_c470 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c116 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c116 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c116 255 (by decide) tree_c116 _ cert_c116 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c233 Reg hRegMu hRegZZ hReg hX
    · exact ok_c234 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c57 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c57 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c57 255 (by decide) tree_c57 _ cert_c57 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c115 Reg hRegMu hRegZZ hReg hX
    · exact ok_c116 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c474 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c474 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c474 255 (by decide) tree_c474 _ cert_c474 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c885 Reg hRegMu hRegZZ hReg hX
    · exact ok_c886 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c236 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c236 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c236 255 (by decide) tree_c236 _ cert_c236 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c473 Reg hRegMu hRegZZ hReg hX
    · exact ok_c474 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c117 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c117 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c117 255 (by decide) tree_c117 _ cert_c117 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c235 Reg hRegMu hRegZZ hReg hX
    · exact ok_c236 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c893 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c893 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c893 255 (by decide) tree_c893 _ cert_c893 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c1509 Reg hRegMu hRegZZ hReg hX
    · exact ok_c1510 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c478 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c478 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c478 255 (by decide) tree_c478 _ cert_c478 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c893 Reg hRegMu hRegZZ hReg hX
    · exact ok_c894 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c238 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c238 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c238 255 (by decide) tree_c238 _ cert_c238 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c477 Reg hRegMu hRegZZ hReg hX
    · exact ok_c478 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c118 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c118 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c118 255 (by decide) tree_c118 _ cert_c118 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c237 Reg hRegMu hRegZZ hReg hX
    · exact ok_c238 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c58 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c58 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c58 255 (by decide) tree_c58 _ cert_c58 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c117 Reg hRegMu hRegZZ hReg hX
    · exact ok_c118 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c28 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c28 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c28 255 (by decide) tree_c28 _ cert_c28 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c57 Reg hRegMu hRegZZ hReg hX
    · exact ok_c58 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c13 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c13 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c13 255 (by decide) tree_c13 _ cert_c13 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c27 Reg hRegMu hRegZZ hReg hX
    · exact ok_c28 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c900 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c900 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c900 255 (by decide) tree_c900 _ cert_c900 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c1523 Reg hRegMu hRegZZ hReg hX
    · exact ok_c1524 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c481 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c481 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c481 255 (by decide) tree_c481 _ cert_c481 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c899 Reg hRegMu hRegZZ hReg hX
    · exact ok_c900 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c240 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c240 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c240 255 (by decide) tree_c240 _ cert_c240 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c481 Reg hRegMu hRegZZ hReg hX
    · exact ok_c482 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c119 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c119 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c119 255 (by decide) tree_c119 _ cert_c119 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c239 Reg hRegMu hRegZZ hReg hX
    · exact ok_c240 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c908 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c908 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c908 255 (by decide) tree_c908 _ cert_c908 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c1539 Reg hRegMu hRegZZ hReg hX
    · exact ok_c1540 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c485 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c485 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c485 255 (by decide) tree_c485 _ cert_c485 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c907 Reg hRegMu hRegZZ hReg hX
    · exact ok_c908 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c242 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c242 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c242 255 (by decide) tree_c242 _ cert_c242 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c485 Reg hRegMu hRegZZ hReg hX
    · exact ok_c486 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c120 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c120 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c120 255 (by decide) tree_c120 _ cert_c120 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c241 Reg hRegMu hRegZZ hReg hX
    · exact ok_c242 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c59 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c59 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c59 255 (by decide) tree_c59 _ cert_c59 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c119 Reg hRegMu hRegZZ hReg hX
    · exact ok_c120 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c489 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c489 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c489 255 (by decide) tree_c489 _ cert_c489 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c915 Reg hRegMu hRegZZ hReg hX
    · exact ok_c916 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c244 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c244 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c244 255 (by decide) tree_c244 _ cert_c244 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c489 Reg hRegMu hRegZZ hReg hX
    · exact ok_c490 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c121 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c121 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c121 255 (by decide) tree_c121 _ cert_c121 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c243 Reg hRegMu hRegZZ hReg hX
    · exact ok_c244 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c493 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c493 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c493 255 (by decide) tree_c493 _ cert_c493 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c923 Reg hRegMu hRegZZ hReg hX
    · exact ok_c924 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c246 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c246 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c246 255 (by decide) tree_c246 _ cert_c246 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c493 Reg hRegMu hRegZZ hReg hX
    · exact ok_c494 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c122 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c122 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c122 255 (by decide) tree_c122 _ cert_c122 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c245 Reg hRegMu hRegZZ hReg hX
    · exact ok_c246 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c60 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c60 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c60 255 (by decide) tree_c60 _ cert_c60 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c121 Reg hRegMu hRegZZ hReg hX
    · exact ok_c122 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c29 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c29 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c29 255 (by decide) tree_c29 _ cert_c29 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c59 Reg hRegMu hRegZZ hReg hX
    · exact ok_c60 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c497 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c497 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c497 255 (by decide) tree_c497 _ cert_c497 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c931 Reg hRegMu hRegZZ hReg hX
    · exact ok_c932 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c248 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c248 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c248 255 (by decide) tree_c248 _ cert_c248 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c497 Reg hRegMu hRegZZ hReg hX
    · exact ok_c498 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c123 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c123 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c123 255 (by decide) tree_c123 _ cert_c123 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c247 Reg hRegMu hRegZZ hReg hX
    · exact ok_c248 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c501 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c501 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c501 255 (by decide) tree_c501 _ cert_c501 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c939 Reg hRegMu hRegZZ hReg hX
    · exact ok_c940 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c250 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c250 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c250 255 (by decide) tree_c250 _ cert_c250 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c501 Reg hRegMu hRegZZ hReg hX
    · exact ok_c502 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c124 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c124 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c124 255 (by decide) tree_c124 _ cert_c124 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c249 Reg hRegMu hRegZZ hReg hX
    · exact ok_c250 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c61 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c61 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c61 255 (by decide) tree_c61 _ cert_c61 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c123 Reg hRegMu hRegZZ hReg hX
    · exact ok_c124 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c252 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c252 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c252 255 (by decide) tree_c252 _ cert_c252 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c505 Reg hRegMu hRegZZ hReg hX
    · exact ok_c506 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c125 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c125 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c125 255 (by decide) tree_c125 _ cert_c125 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c251 Reg hRegMu hRegZZ hReg hX
    · exact ok_c252 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c254 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c254 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c254 255 (by decide) tree_c254 _ cert_c254 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c509 Reg hRegMu hRegZZ hReg hX
    · exact ok_c510 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c126 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c126 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c126 255 (by decide) tree_c126 _ cert_c126 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c253 Reg hRegMu hRegZZ hReg hX
    · exact ok_c254 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c62 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c62 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c62 255 (by decide) tree_c62 _ cert_c62 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c125 Reg hRegMu hRegZZ hReg hX
    · exact ok_c126 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c30 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c30 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c30 255 (by decide) tree_c30 _ cert_c30 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c61 Reg hRegMu hRegZZ hReg hX
    · exact ok_c62 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c14 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c14 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c14 255 (by decide) tree_c14 _ cert_c14 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c29 Reg hRegMu hRegZZ hReg hX
    · exact ok_c30 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c6 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c6 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c6 255 (by decide) tree_c6 _ cert_c6 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c13 Reg hRegMu hRegZZ hReg hX
    · exact ok_c14 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c2 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c2 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c2 255 (by decide) tree_c2 _ cert_c2 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c5 Reg hRegMu hRegZZ hReg hX
    · exact ok_c6 Reg hRegMu hRegZZ hReg hX
    )

theorem ok_c0 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c0 :=
  treeChunk Reg hRegMu hRegZZ hReg hX 0 box_c0 255 (by decide) tree_c0 _ cert_c0 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c1 Reg hRegMu hRegZZ hReg hX
    · exact ok_c2 Reg hRegMu hRegZZ hReg hX
    )

theorem root_W0YQ0Q0B3 (Reg : NSDFormPoint -> Prop)
    (hRegMu : forall (q : NSDFormPoint) (near : Bool), SideClaim near q ->
      norm (P3B2Seam.cOf near * (q.Q / q.P) * (1 + kappaW near q) - 1) <= 3 / 10 -> Reg q)
    (hRegZZ : forall (q : NSDFormPoint) (near : Bool), norm (q.Q / q.P - P3B2Seam.cOf near) <= norm (kappaW near q) / 4 -> Reg q)
    (hReg : forall p : NSDFormPoint, Not (RegH1 p) -> Reg p)
    (hX : forall p : NSDFormPoint, norm (1 / p.u - (-1)) <= 1 / 25 -> Reg p) : KillOKW0b 6 (FibQH 0) Reg box_c0 := ok_c0 Reg hRegMu hRegZZ hReg hX

end Smale6AllMasses.CaseIpB2.NSO2.Cert.W0YQ0Q0B3

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.W0YQ0Q0B3.root_W0YQ0Q0B3

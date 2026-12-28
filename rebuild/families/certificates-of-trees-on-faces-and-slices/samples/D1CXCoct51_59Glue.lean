/- tree D1CXCoct51_59, joining file Glue: 3 theorems for the pieces c0 to c6: what is left open on each box is settled by its certificate and by the boxes that come out of it
-/
import NSVBoxAllXWd1CXCoct5k1xB_v1
import D1CXCoct51_59G0
import D1CXCoct51_59G1
import D1CXCoct51_59G2
import D1CXCoct51_59_0

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.D1CXCoct51_59

open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.X12W0b.H1
open Smale6AllMasses.CaseIpB2.NSO2.TreeG
open Smale6AllMasses.CaseIpB2.NSO2.X12W0b.CPWD1
open Smale6AllMasses.CaseIpB2.CPWD1K5.BoxXWd1CXCoct5k1xB

theorem ok_c6 (Reg : NSDFormPoint -> Prop) (hRegR : forall q : NSDFormPoint, (1 : Real) / 128 < norm ((q.mu2 : Complex) * q.u + 1) -> Reg q) (hRegQ : forall q : NSDFormPoint, norm (q.Q / q.P) <= 2 -> Reg q) (hRegF : forall q : NSDFormPoint, (7 : Real) / 75 < norm ((1 / q.P) ^ 3 - 1) -> Reg q) (hRegX : forall q : NSDFormPoint, (1 : Real) / 25 < norm (1 + 1 / q.u) -> Reg q) (hRegB : forall q : NSDFormPoint, KapLo2 q -> Reg q) (hRegA : forall q : NSDFormPoint, KapHi q -> Reg q) : KillOK5 (fun p x0 x1 x2 x3 om => XCct5At 1 p x0 x1 x2 x3 om) Reg box_c6 :=
  treeChunk Reg hRegR hRegQ hRegF hRegX hRegB hRegA 0 box_c6 255 (by decide) tree_c6 _ cert_c6 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c11 Reg hRegR hRegQ hRegF hRegX hRegB hRegA
    · exact ok_c12 Reg hRegR hRegQ hRegF hRegX hRegB hRegA
    )

theorem ok_c2 (Reg : NSDFormPoint -> Prop) (hRegR : forall q : NSDFormPoint, (1 : Real) / 128 < norm ((q.mu2 : Complex) * q.u + 1) -> Reg q) (hRegQ : forall q : NSDFormPoint, norm (q.Q / q.P) <= 2 -> Reg q) (hRegF : forall q : NSDFormPoint, (7 : Real) / 75 < norm ((1 / q.P) ^ 3 - 1) -> Reg q) (hRegX : forall q : NSDFormPoint, (1 : Real) / 25 < norm (1 + 1 / q.u) -> Reg q) (hRegB : forall q : NSDFormPoint, KapLo2 q -> Reg q) (hRegA : forall q : NSDFormPoint, KapHi q -> Reg q) : KillOK5 (fun p x0 x1 x2 x3 om => XCct5At 1 p x0 x1 x2 x3 om) Reg box_c2 :=
  treeChunk Reg hRegR hRegQ hRegF hRegX hRegB hRegA 0 box_c2 255 (by decide) tree_c2 _ cert_c2 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c5 Reg hRegR hRegQ hRegF hRegX hRegB hRegA
    · exact ok_c6 Reg hRegR hRegQ hRegF hRegX hRegB hRegA
    )

theorem ok_c0 (Reg : NSDFormPoint -> Prop) (hRegR : forall q : NSDFormPoint, (1 : Real) / 128 < norm ((q.mu2 : Complex) * q.u + 1) -> Reg q) (hRegQ : forall q : NSDFormPoint, norm (q.Q / q.P) <= 2 -> Reg q) (hRegF : forall q : NSDFormPoint, (7 : Real) / 75 < norm ((1 / q.P) ^ 3 - 1) -> Reg q) (hRegX : forall q : NSDFormPoint, (1 : Real) / 25 < norm (1 + 1 / q.u) -> Reg q) (hRegB : forall q : NSDFormPoint, KapLo2 q -> Reg q) (hRegA : forall q : NSDFormPoint, KapHi q -> Reg q) : KillOK5 (fun p x0 x1 x2 x3 om => XCct5At 1 p x0 x1 x2 x3 om) Reg box_c0 :=
  treeChunk Reg hRegR hRegQ hRegF hRegX hRegB hRegA 0 box_c0 255 (by decide) tree_c0 _ cert_c0 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c1 Reg hRegR hRegQ hRegF hRegX hRegB hRegA
    · exact ok_c2 Reg hRegR hRegQ hRegF hRegX hRegB hRegA
    )

theorem root_D1CXCoct51_59 (Reg : NSDFormPoint -> Prop) (hRegR : forall q : NSDFormPoint, (1 : Real) / 128 < norm ((q.mu2 : Complex) * q.u + 1) -> Reg q) (hRegQ : forall q : NSDFormPoint, norm (q.Q / q.P) <= 2 -> Reg q) (hRegF : forall q : NSDFormPoint, (7 : Real) / 75 < norm ((1 / q.P) ^ 3 - 1) -> Reg q) (hRegX : forall q : NSDFormPoint, (1 : Real) / 25 < norm (1 + 1 / q.u) -> Reg q) (hRegB : forall q : NSDFormPoint, KapLo2 q -> Reg q) (hRegA : forall q : NSDFormPoint, KapHi q -> Reg q) : KillOK5 (fun p x0 x1 x2 x3 om => XCct5At 1 p x0 x1 x2 x3 om) Reg box_c0 := ok_c0 Reg hRegR hRegQ hRegF hRegX hRegB hRegA

end Smale6AllMasses.CaseIpB2.NSO2.Cert.D1CXCoct51_59

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.D1CXCoct51_59.root_D1CXCoct51_59

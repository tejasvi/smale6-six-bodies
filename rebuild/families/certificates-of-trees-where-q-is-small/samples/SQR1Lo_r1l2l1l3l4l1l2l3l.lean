/- SQR1Lo_r1l2l1l3l4l1l2l3l: a certificate for a tree of boxes, in 2 chunks of about 16 ends each.  The six numbers hold the trees, their boxes and how they hang together;
   Lean's kernel runs all their tests, 2 at a time.  The theorem on the first box stands in the module that joins the certificates. -/
import NSO2SQhR1FChkLo_v2
import NSO2PackDefs_v2
import HLQPackBox_v1
import NSO2SlabK_v1
import KDecide_v3

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.SQR1Lo_r1l2l1l3l4l1l2l3l

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.HLQPack
open Smale6AllMasses.CaseIpB2.NSWV.SQhR1F.ChkLo

def tslab : Nat := 0x417417041741704417417034171817817081748173084174170417417044174170341718178170817304
def bslab : Nat := 0x13fffffffff013fffffffff027fffffffff017fffffffff01ffffffffff017fffffffff01ffffffffff020000000000016a09e667f2000000000000027fffffffff013fffffffff027fffffffff017fffffffff01ffffffffff017fffffffff01ffffffffff020000000000016a09e667f2
def oslab : Nat := 0x2900000000
def aslab : Nat := 0xffff
def kslab : Nat := 0x100000001
def koslab : Nat := 0x200000000
def NCH : Nat := 2

def offK (k : Nat) : Nat := (oslab >>> (32 * k)) % 4294967296
def aK (k : Nat) : Nat := (aslab >>> (8 * k)) % 256
def boxK (k : Nat) : Box := boxOf bslab k
def treeK (k : Nat) : NSTree := unpackT2 (tslab >>> (4 * offK k))
def kidsK (k : Nat) : List Nat :=
  let st := (koslab >>> (32 * k)) % 4294967296
  let cnt := (kslab >>> (32 * st)) % 4294967296
  (List.range cnt).map (fun i => (kslab >>> (32 * (st + 1 + i))) % 4294967296)
noncomputable def tcK (B : Box) (A : Nat) (t : NSTree) : Prod Bool (List (Prod Box Nat)) := Smale6AllMasses.CaseIpB2.NSWV.SQhR1F.ChkLo.treeCheck 0 B A t
noncomputable def okAt (k : Nat) : Bool := Smale6AllMasses.CaseIpB2.NSO2.SlabK.okAtG tcK boxK aK treeK kidsK NCH k

kcheck ch_0 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 0 2

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.SQR1Lo_r1l2l1l3l4l1l2l3l

/- CON3WpK0G0: a tree of cuts in 1 portions (at most 16 leaves each), 1 checks, 1 tree leaves.
   The numbers of the tree and the functions that read them. -/
import NSO2O1g3NS3WHD_v1
import NSO2PackDefs_v2
import HLQPackBox_v1
import NSO2SlabK_v1
import KDecide_v3

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.CON3WpK0G0

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.HLQPack
open Smale6AllMasses.CaseIpB2.NSO2.P3H3.O1pg3NS3WHD

def tslab : Nat := 0x317
def bslab : Nat := 0x4ccccccccd009999999999004ccccccccd00999999999901300000000000e0000000000208f2ea60c0020000000000004000000000000000000000
def oslab : Nat := 0x0
def aslab : Nat := 0xff
def kslab : Nat := 0x0
def koslab : Nat := 0x0
def NCH : Nat := 1

def offK (k : Nat) : Nat := (oslab >>> (32 * k)) % 4294967296
def aK (k : Nat) : Nat := (aslab >>> (8 * k)) % 256
def boxK (k : Nat) : Box := boxOf bslab k
def treeK (k : Nat) : NSTree := unpackT2 (tslab >>> (4 * offK k))
def kidsK (k : Nat) : List Nat :=
  let st := (koslab >>> (32 * k)) % 4294967296
  let cnt := (kslab >>> (32 * st)) % 4294967296
  (List.range cnt).map (fun i => (kslab >>> (32 * (st + 1 + i))) % 4294967296)
noncomputable def tcK (B : Box) (A : Nat) (t : NSTree) : Prod Bool (List (Prod Box Nat)) := Smale6AllMasses.CaseIpB2.NSO2.P3H3.O1pg3NS3WHD.treeCheck 0 B A t
noncomputable def okAt (k : Nat) : Bool := Smale6AllMasses.CaseIpB2.NSO2.SlabK.okAtG tcK boxK aK treeK kidsK NCH k

kcheck ch_0 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 0 1

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.CON3WpK0G0

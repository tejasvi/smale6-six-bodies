/- PZS0ctF0: 2 trees of cuts in 2 portions (at most 4 leaves each), 1 checks, 2 tree leaves.
   The numbers of the trees and the functions that read them. -/
import NSO2GZx0DFChkBSH_v1
import NSO2PackDefs_v2
import HLQPackBox_v1
import NSO2SlabK_v2
import KDecide_v3

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 100

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.PZS0ctF0

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.HLQPack

def tslab : Nat := 0x117117
def bslab : Nat := 0x1000000000000ffffffffff00000000000000ffffffffff04000000000003000000000004000000000003000000000002000000000001800000000001000000000000ffffffffff00000000000000ffffffffff04000000000003000000000002ffffffffff03ffffffffff020000000000018000000000
def oslab : Nat := 0x60000000300000000
def aslab : Nat := 0xffff
def kslab : Nat := 0x0
def koslab : Nat := 0x100000000
def rslab : Nat := 0x100000000
def NCH : Nat := 2
def NR : Nat := 2

def offK (k : Nat) : Nat := (oslab >>> (32 * k)) % 4294967296
def aK (k : Nat) : Nat := (aslab >>> (8 * k)) % 256
def boxK (k : Nat) : Box := boxOf bslab k
def treeK (k : Nat) : NSTree := unpackT2 ((tslab >>> (4 * offK k)) % 2 ^ (4 * (offK (k + 1) - offK k)))
def kidsK (k : Nat) : List Nat :=
  let st := (koslab >>> (32 * k)) % 4294967296
  let cnt := (kslab >>> (32 * st)) % 4294967296
  (List.range cnt).map (fun i => (kslab >>> (32 * (st + 1 + i))) % 4294967296)
def rK (i : Nat) : Nat := (rslab >>> (32 * i)) % 4294967296
def rbslab : Nat := 0x1000000000000ffffffffff00000000000000ffffffffff04000000000003000000000004000000000003000000000002000000000001800000000001000000000000ffffffffff00000000000000ffffffffff04000000000003000000000002ffffffffff03ffffffffff020000000000018000000000
def rootBoxR (i : Nat) : Box := boxOf rbslab i
noncomputable def tcK (B : Box) (A : Nat) (t : NSTree) : Prod Bool (List (Prod Box Nat)) := Smale6AllMasses.CaseIpB2.NSWV.GZx0DF.ChkBS.treeCheckH 0 B A t
noncomputable def okAt (k : Nat) : Bool := Smale6AllMasses.CaseIpB2.NSO2.SlabK.okAtG tcK boxK aK treeK kidsK NCH k
def okRoot (i : Nat) : Bool := Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRootG boxK aK rK rootBoxR NCH NR i

kcheck ch_0 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 0 2
kcheck rr_0 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okRoot 0 64

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.PZS0ctF0

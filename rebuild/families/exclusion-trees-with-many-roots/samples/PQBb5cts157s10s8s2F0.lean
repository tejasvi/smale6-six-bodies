/- PQBb5cts157s10s8s2F0: 1 trees of cuts in 1 portions (at most 4 leaves each), 1 checks, 3 tree leaves.
   The numbers of the trees and the functions that read them. -/
import NSO2ZQx0DFChkHgb_v2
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

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.PQBb5cts157s10s8s2F0

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.HLQPack

def tslab : Nat := 0x6ff256ff2526ff253
def bslab : Nat := 0x666666666700999999999b00333333333300666666666702200000000002000000000002000000000001f00000000001e40000000001e000000000
def oslab : Nat := 0x1100000000
def aslab : Nat := 0xff
def kslab : Nat := 0x0
def koslab : Nat := 0x0
def rslab : Nat := 0x0
def NCH : Nat := 1
def NR : Nat := 1

def offK (k : Nat) : Nat := (oslab >>> (32 * k)) % 4294967296
def aK (k : Nat) : Nat := (aslab >>> (8 * k)) % 256
def boxK (k : Nat) : Box := boxOf bslab k
def treeK (k : Nat) : NSTree := unpackT2 ((tslab >>> (4 * offK k)) % 2 ^ (4 * (offK (k + 1) - offK k)))
def kidsK (k : Nat) : List Nat :=
  let st := (koslab >>> (32 * k)) % 4294967296
  let cnt := (kslab >>> (32 * st)) % 4294967296
  (List.range cnt).map (fun i => (kslab >>> (32 * (st + 1 + i))) % 4294967296)
def rK (i : Nat) : Nat := (rslab >>> (32 * i)) % 4294967296
def rbslab : Nat := 0x666666666700999999999b00333333333300666666666702200000000002000000000002000000000001f00000000001e40000000001e000000000
def rootBoxR (i : Nat) : Box := boxOf rbslab i
noncomputable def tcK (B : Box) (A : Nat) (t : NSTree) : Prod Bool (List (Prod Box Nat)) := Smale6AllMasses.CaseIpB2.NSWV.ZQx0DF.Chkgb2.treeCheckH 0 B A t
noncomputable def okAt (k : Nat) : Bool := Smale6AllMasses.CaseIpB2.NSO2.SlabK.okAtG tcK boxK aK treeK kidsK NCH k
def okRoot (i : Nat) : Bool := Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRootG boxK aK rK rootBoxR NCH NR i

kcheck ch_0 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 0 1
kcheck rr_0 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okRoot 0 64

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.PQBb5cts157s10s8s2F0

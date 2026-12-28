/- NSG48K12C01K0N8B109T: 3 trees of cuts in 3 portions (at most 8 leaves each), 1 checks, 3 tree leaves.
   The numbers of the trees and the functions that read them. -/
import NSG48TreeHW3C01Defs_v1
import NSO2PackDefs_v2
import HLQPackBox_v1
import NSO2SlabK_v2
import KDecide_v3
import NSG48Slot_v2

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 100

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.NSG48K12C01K0N8B109T

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.HLQPack
open Smale6AllMasses.CaseIpB2.NSG48.ChkAllC01
open Smale6AllMasses.CaseIpB2.NSG48.TreeHW3C01

def tslab_0 : Nat := 0x3e8373e8373e837
def tslabG (m : Nat) : Nat := [tslab_0].getD m 0
def oslab_0 : Nat := 0xf0000000a0000000500000000
def oslabG (m : Nat) : Nat := [oslab_0].getD m 0
def bslab_0 : Nat := 0x108000000000107ffffffff0108000000000107ffffffff00400000000000000000000001800000000001400000000004000000000003c0000000000108000000000107ffffffff0108000000000107ffffffff00800000000000400000000001400000000001000000000004000000000003c0000000000108000000000107ffffffff0108000000000107ffffffff00400000000000000000000001400000000001000000000004000000000003c000000000
def bslabG (m : Nat) : Nat := [bslab_0].getD m 0
def aslab_0 : Nat := 0xffffff
def aslabG (m : Nat) : Nat := [aslab_0].getD m 0
def kslab_0 : Nat := 0x0
def kslabG (m : Nat) : Nat := [kslab_0].getD m 0
def koslab_0 : Nat := 0x20000000100000000
def koslabG (m : Nat) : Nat := [koslab_0].getD m 0
def rslab : Nat := 0x20000000100000000
def NCH : Nat := 3
def NR : Nat := 3

def aK (k : Nat) : Nat := (aslabG (k / 512) >>> (8 * (k % 512))) % 256
def boxK (k : Nat) : Box := boxOf (bslabG (k / 512)) (k % 512)
def treeK (k : Nat) : NSTree :=
  let m := k / 512
  let i := k % 512
  let o0 := (oslabG m >>> (32 * i)) % 4294967296
  let o1 := (oslabG m >>> (32 * (i + 1))) % 4294967296
  unpackT2 ((tslabG m >>> (4 * o0)) % 2 ^ (4 * (o1 - o0)))
def kidsK (k : Nat) : List Nat :=
  let m := k / 512
  let st := (koslabG m >>> (32 * (k % 512))) % 4294967296
  let cnt := (kslabG m >>> (32 * st)) % 4294967296
  (List.range cnt).map (fun i => (kslabG m >>> (32 * (st + 1 + i))) % 4294967296)
def rK (i : Nat) : Nat := (rslab >>> (32 * i)) % 4294967296
def idxT : List Nat := [872, 873, 879]
def posT : List Nat := [0, 1, 0, 0, 0, 0, 0, 2]
def rootBoxR (p : Nat) : Box := Smale6AllMasses.CaseIpB2.NSG48.Slot2.recvRootBoxS 566935683072 0 0 (idxT.getD p 0)
noncomputable def tcK (B : Box) (A : Nat) (t : NSTree) : Prod Bool (List (Prod Box Nat)) := treeCheckHW3 0 B A t
noncomputable def okAt (k : Nat) : Bool := Smale6AllMasses.CaseIpB2.NSO2.SlabK.okAtG tcK boxK aK treeK kidsK NCH k
def okRoot (i : Nat) : Bool := Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRootG boxK aK rK rootBoxR NCH NR i

kcheck ch_0 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt 0 3
kcheck rr_0 : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okRoot 0 64

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.NSG48K12C01K0N8B109T

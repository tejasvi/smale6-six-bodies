/- PD0s1c0: a tree of cuts in 5 portions (at most 4 leaves each), 2 checks of 4 portions, 19 tree leaves.
   W0a+ pch 0 (tests R3Wa0DF, checker v2, kill hints) -/
import NSO2R3Wa0DFChkBH_v2
import NSO2PackDefs_v2
import HLQPackBox_v1
import NSO2SlabK_v1
import KDecide_v3

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.PD0s1c0

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.HLQPack
open Smale6AllMasses.CaseIpB2.NSWV.R3Wa0DF.ChkB

def tslab : Nat := 0x6924924924924924924ff1496924924924924924924ff14941736924924924924924924ff149436924924924924924924ff14986924924924924323323ff14943692492490c90c24b24bff14946924924249249ffe568cc8cc249249ffe5074369249248cc8cc924924ff14969249248cc8cc249249ff149483846924924924924249249ff1496924924000000249249ff1496924924249249ffe53483
def bslab : Nat := 0x3fffffffff01bfffffffff01ffffffffff00c90fdaa22000000000000000400000000000000000000001400000000001200000000000000000000000ffffffffff017fffffffff01ffffffffff00c90fdaa22000000000000000400000000000000000000001400000000001200000000000ffffffffff01ffffffffff00ffffffffff01ffffffffff00c90fdaa22000000000000000400000000000000000000001400000000001200000000000000000000001ffffffffff00ffffffffff01ffffffffff00c90fdaa22000000000000000400000000000000000000001400000000001200000000000000000000001ffffffffff00000000000001ffffffffff00c90fdaa220000000000000004000000000000000000000014000000000012000000000
def oslab : Nat := 0xec000000a00000007a0000004500000000
def aslab : Nat := 0xffffffffff
def kslab : Nat := 0x400000001000000000000000300000002000000020000000100000001
def koslab : Nat := 0x800000006000000050000000200000000
def NCH : Nat := 5

def offK (k : Nat) : Nat := (oslab >>> (32 * k)) % 4294967296
def aK (k : Nat) : Nat := (aslab >>> (8 * k)) % 256
def boxK (k : Nat) : Box := boxOf bslab k
def treeK (k : Nat) : NSTree := unpackT2 (tslab >>> (4 * offK k))
def kidsK (k : Nat) : List Nat :=
  let st := (koslab >>> (32 * k)) % 4294967296
  let cnt := (kslab >>> (32 * st)) % 4294967296
  (List.range cnt).map (fun i => (kslab >>> (32 * (st + 1 + i))) % 4294967296)
noncomputable def tcK (B : Box) (A : Nat) (t : NSTree) : Prod Bool (List (Prod Box Nat)) := Smale6AllMasses.CaseIpB2.NSWV.R3Wa0DF.ChkB.treeCheckH 0 B A t
noncomputable def okAt (k : Nat) : Bool := Smale6AllMasses.CaseIpB2.NSO2.SlabK.okAtG tcK boxK aK treeK kidsK NCH k


-- the 2 checks of this module are in PD0s1c0K0 .. PD0s1c0K0
end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.PD0s1c0

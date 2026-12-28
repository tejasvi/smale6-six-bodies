/-


  certificates of the tree GBIN1NC.SDNCLYKTr, file 58222: the boxes c120624 to c120626 with 25 leaves, each with its tree of cases and the smaller boxes that are left over
-/
import GBIN1NC.SDNCLYKChkV1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

namespace GBIN1NC.SDNCLYK.Tr

open Smale6AllMasses.CaseIpB2.NSO2.Tree GBIN1NC.SDNCLYK.Chk

def bxc120624 : Box := ⟨1038429352763, 1043982286855, 102005473280, 103079215104, 1133871366144, 1168231104512, 893353197568, 927712935936, 549755813888, 618475290624⟩
def trc120624 : NSTree := (NSTree.split 3 (NSTree.split 4 (NSTree.region 0) (NSTree.split 2 (NSTree.kill 1 NSTree.done) (NSTree.region 0))) (NSTree.split 4 (NSTree.region 0) (NSTree.split 1 (NSTree.split 2 (NSTree.split 4 (NSTree.kill 1 NSTree.done) (NSTree.kill 1 NSTree.done)) (NSTree.region 0)) (NSTree.split 2 (NSTree.split 4 (NSTree.kill 1 NSTree.done) (NSTree.kill 1 NSTree.done)) (NSTree.region 0)))))
def exc120624 : List (Prod Box Nat) := []
theorem chkc120624 : treeCheck bxc120624 1 trc120624 = (true, exc120624) := by decide +kernel

def bxc120625 : Box := ⟨1032876418671, 1038429352763, 100931731456, 102005473280, 1099511627776, 1133871366144, 927712935936, 962072674304, 549755813888, 618475290624⟩
def trc120625 : NSTree := (NSTree.split 3 (NSTree.split 4 (NSTree.split 2 (NSTree.kill 1 NSTree.done) (NSTree.kill 1 NSTree.done)) (NSTree.split 2 (NSTree.kill 1 NSTree.done) (NSTree.kill 1 NSTree.done))) (NSTree.split 4 (NSTree.split 2 (NSTree.kill 1 NSTree.done) (NSTree.split 4 (NSTree.kill 1 NSTree.done) (NSTree.region 0))) (NSTree.region 0)))
def exc120625 : List (Prod Box Nat) := []
theorem chkc120625 : treeCheck bxc120625 1 trc120625 = (true, exc120625) := by decide +kernel

def bxc120626 : Box := ⟨1038429352763, 1043982286855, 100931731456, 102005473280, 1099511627776, 1133871366144, 927712935936, 944892805120, 549755813888, 618475290624⟩
def trc120626 : NSTree := (NSTree.split 4 (NSTree.split 2 (NSTree.kill 1 NSTree.done) (NSTree.split 4 (NSTree.kill 1 NSTree.done) (NSTree.kill 1 NSTree.done))) (NSTree.split 2 (NSTree.split 4 (NSTree.kill 1 NSTree.done) (NSTree.region 0)) (NSTree.split 4 (NSTree.kill 1 NSTree.done) (NSTree.region 0))))
def exc120626 : List (Prod Box Nat) := []
theorem chkc120626 : treeCheck bxc120626 1 trc120626 = (true, exc120626) := by decide +kernel

end GBIN1NC.SDNCLYK.Tr

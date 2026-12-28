import L6K.F2S.Load
import L6K.F34K.Check
import L6K.F34K.CheckAt
import L6CheckF.C0.Class
import L6CheckF.C0.Certs

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! Class 0, group 0: kernel checks. -/

/-! Unit 0: the claims and entries of the cells below 11 node(s) at depth 6. -/

namespace L6CheckF.C0.N0

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c0/n0.tbl"

def certs : List CertKey := []

def nodes : List (Nat × TS × TS) := [(127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 88, 91], some 3⟩), (127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 88, 91, 90], some 3⟩), (127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 88, 89, 91], some 3⟩), (127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 88, 91, 3], some 3⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 88, 91], some 3⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 88, 91, 90], some 3⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 88, 89, 91], some 3⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 88, 91, 3], some 3⟩), (127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 88, 91], some 3⟩), (127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 88, 91, 90], some 3⟩), (127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 88, 89, 91], some 3⟩)]

def claims : List ClaimK := []

def entries : List CellEntryK := []

theorem ok : checkCellsAt certs L6CheckF.C0.classCerts (nodes.flatMap (belowRL (keepR T) D ord 6)) entries claims = true := by
  decide +kernel

end L6CheckF.C0.N0

/-! Unit 1: the claims and entries of the cells below 5 node(s) at depth 6. -/

namespace L6CheckF.C0.N1

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c0/n1.tbl"

def certs : List CertKey := []

def nodes : List (Nat × TS × TS) := [(127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 88, 91, 3], some 3⟩), (127, ⟨[100, 127, 103, 3], some 2⟩, ⟨[127, 88, 91], some 3⟩), (127, ⟨[100, 127, 103, 3], some 2⟩, ⟨[127, 88, 91, 90], some 3⟩), (127, ⟨[100, 127, 103, 3], some 2⟩, ⟨[127, 88, 89, 91], some 3⟩), (127, ⟨[100, 127, 103, 3], some 2⟩, ⟨[127, 88, 91, 3], some 3⟩)]

def claims : List ClaimK := []

def entries : List CellEntryK := []

theorem ok : checkCellsAt certs L6CheckF.C0.classCerts (nodes.flatMap (belowRL (keepR T) D ord 6)) entries claims = true := by
  decide +kernel

end L6CheckF.C0.N1

/-! Level node 2 at depth 5: the insertion of body 1. -/

namespace L6CheckF.C0.N2

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c0/n2.tbl"

def node : Nat × TS × TS := (125, ⟨[100, 125, 101], some 2⟩, ⟨[125, 88, 89], some 3⟩)

def children : List (Nat × TS × TS) := L6CheckF.C0.N0.nodes ++ (L6CheckF.C0.N1.nodes)

theorem lv : treeLevelL (keepR T) D [1] node.1 node.2.1 node.2.2 = children := by
  decide +kernel

end L6CheckF.C0.N2

/-! Level node 3 at depth 4: the insertion of body 0. -/

namespace L6CheckF.C0.N3

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c0/n3.tbl"

def node : Nat × TS × TS := (124, ⟨[100, 124], some 2⟩, ⟨[124, 88], some 3⟩)

def children : List (Nat × TS × TS) := [L6CheckF.C0.N2.node]

theorem lv : treeLevelL (keepR T) D [0] node.1 node.2.1 node.2.2 = children := by
  decide +kernel

end L6CheckF.C0.N3

/-! Unit 4: the claims and entries of the cells below 2 node(s) at depth 5. -/

namespace L6CheckF.C0.N4

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c0/n4.tbl"

def certs : List CertKey := []

def nodes : List (Nat × TS × TS) := [(125, ⟨[100, 125, 24, 101], some 2⟩, ⟨[125, 89], some 3⟩), (125, ⟨[100, 125, 24, 101], some 2⟩, ⟨[125, 88, 89], some 3⟩)]

def claims : List ClaimK := []

def entries : List CellEntryK := []

theorem ok : checkCellsAt certs L6CheckF.C0.classCerts (nodes.flatMap (belowRL (keepR T) D ord 5)) entries claims = true := by
  decide +kernel

end L6CheckF.C0.N4

/-! Unit 5: the claims and entries of the cells below 2 node(s) at depth 5. -/

namespace L6CheckF.C0.N5

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c0/n5.tbl"

def certs : List CertKey := []

def nodes : List (Nat × TS × TS) := [(125, ⟨[100, 125, 24, 101], some 2⟩, ⟨[125, 89, 17], some 3⟩), (125, ⟨[100, 125, 24, 101], some 2⟩, ⟨[125, 89, 73], some 3⟩)]

def claims : List ClaimK := []

def entries : List CellEntryK := []

theorem ok : checkCellsAt certs L6CheckF.C0.classCerts (nodes.flatMap (belowRL (keepR T) D ord 5)) entries claims = true := by
  decide +kernel

end L6CheckF.C0.N5

/-! Level node 6 at depth 4: the insertion of body 0. -/

namespace L6CheckF.C0.N6

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c0/n6.tbl"

def node : Nat × TS × TS := (124, ⟨[100, 124, 24], some 2⟩, ⟨[124, 88], some 3⟩)

def children : List (Nat × TS × TS) := L6CheckF.C0.N4.nodes ++ (L6CheckF.C0.N5.nodes)

theorem lv : treeLevelL (keepR T) D [0] node.1 node.2.1 node.2.2 = children := by
  decide +kernel

end L6CheckF.C0.N6

/-! Level node 7 at depth 3: the insertion of body 4. -/

namespace L6CheckF.C0.N7

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c0/n7.tbl"

def node : Nat × TS × TS := (108, ⟨[100, 108], some 2⟩, ⟨[108], some 3⟩)

def children : List (Nat × TS × TS) := [L6CheckF.C0.N3.node] ++ ([L6CheckF.C0.N6.node])

theorem lv : treeLevelL (keepR T) D [4] node.1 node.2.1 node.2.2 = children := by
  decide +kernel

end L6CheckF.C0.N7

/-! Unit 8: the claims and entries of the cells below 11 node(s) at depth 6. -/

namespace L6CheckF.C0.N8

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c0/n8.tbl"

def certs : List CertKey := []

def nodes : List (Nat × TS × TS) := [(127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 88, 91], some 4⟩), (127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 88, 91, 90], some 4⟩), (127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 88, 89, 91], some 4⟩), (127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 88, 91, 3], some 4⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 88, 91], some 4⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 88, 91, 90], some 4⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 88, 89, 91], some 4⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 88, 91, 3], some 4⟩), (127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 88, 91], some 4⟩), (127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 88, 91, 90], some 4⟩), (127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 88, 89, 91], some 4⟩)]

def claims : List ClaimK := []

def entries : List CellEntryK := []

theorem ok : checkCellsAt certs L6CheckF.C0.classCerts (nodes.flatMap (belowRL (keepR T) D ord 6)) entries claims = true := by
  decide +kernel

end L6CheckF.C0.N8

/-! Unit 9: the claims and entries of the cells below 5 node(s) at depth 6. -/

namespace L6CheckF.C0.N9

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c0/n9.tbl"

def certs : List CertKey := []

def nodes : List (Nat × TS × TS) := [(127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 88, 91, 3], some 4⟩), (127, ⟨[100, 127, 103, 3], some 2⟩, ⟨[127, 88, 91], some 4⟩), (127, ⟨[100, 127, 103, 3], some 2⟩, ⟨[127, 88, 91, 90], some 4⟩), (127, ⟨[100, 127, 103, 3], some 2⟩, ⟨[127, 88, 89, 91], some 4⟩), (127, ⟨[100, 127, 103, 3], some 2⟩, ⟨[127, 88, 91, 3], some 4⟩)]

def claims : List ClaimK := []

def entries : List CellEntryK := []

theorem ok : checkCellsAt certs L6CheckF.C0.classCerts (nodes.flatMap (belowRL (keepR T) D ord 6)) entries claims = true := by
  decide +kernel

end L6CheckF.C0.N9

/-! Level node 10 at depth 5: the insertion of body 1. -/

namespace L6CheckF.C0.N10

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c0/n10.tbl"

def node : Nat × TS × TS := (125, ⟨[100, 125, 101], some 2⟩, ⟨[125, 88, 89], some 4⟩)

def children : List (Nat × TS × TS) := L6CheckF.C0.N8.nodes ++ (L6CheckF.C0.N9.nodes)

theorem lv : treeLevelL (keepR T) D [1] node.1 node.2.1 node.2.2 = children := by
  decide +kernel

end L6CheckF.C0.N10

/-! Level node 11 at depth 4: the insertion of body 0. -/

namespace L6CheckF.C0.N11

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c0/n11.tbl"

def node : Nat × TS × TS := (124, ⟨[100, 124], some 2⟩, ⟨[124, 88], some 4⟩)

def children : List (Nat × TS × TS) := [L6CheckF.C0.N10.node]

theorem lv : treeLevelL (keepR T) D [0] node.1 node.2.1 node.2.2 = children := by
  decide +kernel

end L6CheckF.C0.N11

/-! Unit 12: the claims and entries of the cells below 11 node(s) at depth 6. -/

namespace L6CheckF.C0.N12

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c0/n12.tbl"

def certs : List CertKey := []

def nodes : List (Nat × TS × TS) := [(127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 88, 91], none⟩), (127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 88, 91, 90], none⟩), (127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 88, 89, 91], none⟩), (127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 88, 91, 3], none⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 88, 91], none⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 88, 91, 90], none⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 88, 89, 91], none⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 88, 91, 3], none⟩), (127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 88, 91], none⟩), (127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 88, 91, 90], none⟩), (127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 88, 89, 91], none⟩)]

def claims : List ClaimK := []

def entries : List CellEntryK := []

theorem ok : checkCellsAt certs L6CheckF.C0.classCerts (nodes.flatMap (belowRL (keepR T) D ord 6)) entries claims = true := by
  decide +kernel

end L6CheckF.C0.N12

/-! Unit 13: the claims and entries of the cells below 5 node(s) at depth 6. -/

namespace L6CheckF.C0.N13

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c0/n13.tbl"

def certs : List CertKey := []

def nodes : List (Nat × TS × TS) := [(127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 88, 91, 3], none⟩), (127, ⟨[100, 127, 103, 3], some 2⟩, ⟨[127, 88, 91], none⟩), (127, ⟨[100, 127, 103, 3], some 2⟩, ⟨[127, 88, 91, 90], none⟩), (127, ⟨[100, 127, 103, 3], some 2⟩, ⟨[127, 88, 89, 91], none⟩), (127, ⟨[100, 127, 103, 3], some 2⟩, ⟨[127, 88, 91, 3], none⟩)]

def claims : List ClaimK := []

def entries : List CellEntryK := []

theorem ok : checkCellsAt certs L6CheckF.C0.classCerts (nodes.flatMap (belowRL (keepR T) D ord 6)) entries claims = true := by
  decide +kernel

end L6CheckF.C0.N13

/-! Level node 14 at depth 5: the insertion of body 1. -/

namespace L6CheckF.C0.N14

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c0/n14.tbl"

def node : Nat × TS × TS := (125, ⟨[100, 125, 101], some 2⟩, ⟨[125, 88, 89], none⟩)

def children : List (Nat × TS × TS) := L6CheckF.C0.N12.nodes ++ (L6CheckF.C0.N13.nodes)

theorem lv : treeLevelL (keepR T) D [1] node.1 node.2.1 node.2.2 = children := by
  decide +kernel

end L6CheckF.C0.N14

/-! Level node 15 at depth 4: the insertion of body 0. -/

namespace L6CheckF.C0.N15

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c0/n15.tbl"

def node : Nat × TS × TS := (124, ⟨[100, 124], some 2⟩, ⟨[124, 88], none⟩)

def children : List (Nat × TS × TS) := [L6CheckF.C0.N14.node]

theorem lv : treeLevelL (keepR T) D [0] node.1 node.2.1 node.2.2 = children := by
  decide +kernel

end L6CheckF.C0.N15

/-! Unit 16: the claims and entries of the cells below 11 node(s) at depth 6. -/

namespace L6CheckF.C0.N16

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c0/n16.tbl"

def certs : List CertKey := []

def nodes : List (Nat × TS × TS) := [(127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 72, 88, 91], none⟩), (127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 72, 88, 91, 90], none⟩), (127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 72, 88, 89, 91], none⟩), (127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 72, 88, 91, 3], none⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 72, 88, 91], none⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 72, 88, 91, 90], none⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 72, 88, 89, 91], none⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 72, 88, 91, 3], none⟩), (127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 72, 88, 91], none⟩), (127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 72, 88, 91, 90], none⟩), (127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 72, 88, 89, 91], none⟩)]

def claims : List ClaimK := []

def entries : List CellEntryK := []

theorem ok : checkCellsAt certs L6CheckF.C0.classCerts (nodes.flatMap (belowRL (keepR T) D ord 6)) entries claims = true := by
  decide +kernel

end L6CheckF.C0.N16

/-! Unit 17: the claims and entries of the cells below 5 node(s) at depth 6. -/

namespace L6CheckF.C0.N17

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c0/n17.tbl"

def certs : List CertKey := []

def nodes : List (Nat × TS × TS) := [(127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 72, 88, 91, 3], none⟩), (127, ⟨[100, 127, 103, 3], some 2⟩, ⟨[127, 72, 88, 91], none⟩), (127, ⟨[100, 127, 103, 3], some 2⟩, ⟨[127, 72, 88, 91, 90], none⟩), (127, ⟨[100, 127, 103, 3], some 2⟩, ⟨[127, 72, 88, 89, 91], none⟩), (127, ⟨[100, 127, 103, 3], some 2⟩, ⟨[127, 72, 88, 91, 3], none⟩)]

def claims : List ClaimK := []

def entries : List CellEntryK := []

theorem ok : checkCellsAt certs L6CheckF.C0.classCerts (nodes.flatMap (belowRL (keepR T) D ord 6)) entries claims = true := by
  decide +kernel

end L6CheckF.C0.N17

/-! Level node 18 at depth 5: the insertion of body 1. -/

namespace L6CheckF.C0.N18

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c0/n18.tbl"

def node : Nat × TS × TS := (125, ⟨[100, 125, 101], some 2⟩, ⟨[125, 72, 88, 89], none⟩)

def children : List (Nat × TS × TS) := L6CheckF.C0.N16.nodes ++ (L6CheckF.C0.N17.nodes)

theorem lv : treeLevelL (keepR T) D [1] node.1 node.2.1 node.2.2 = children := by
  decide +kernel

end L6CheckF.C0.N18

/-! Level node 19 at depth 4: the insertion of body 0. -/

namespace L6CheckF.C0.N19

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c0/n19.tbl"

def node : Nat × TS × TS := (124, ⟨[100, 124], some 2⟩, ⟨[124, 72, 88], none⟩)

def children : List (Nat × TS × TS) := [L6CheckF.C0.N18.node]

theorem lv : treeLevelL (keepR T) D [0] node.1 node.2.1 node.2.2 = children := by
  decide +kernel

end L6CheckF.C0.N19

/-! Unit 20: the claims and entries of the cells below 11 node(s) at depth 6. -/

namespace L6CheckF.C0.N20

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c0/n20.tbl"

def certs : List CertKey := []

def nodes : List (Nat × TS × TS) := [(127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 91, 24], some 0⟩), (127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 89, 24, 91], some 0⟩), (127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 91, 24, 26], some 0⟩), (127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 91, 24, 67], some 0⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 91, 24], some 0⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 89, 24, 91], some 0⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 91, 24, 26], some 0⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 91, 24, 67], some 0⟩), (127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 91, 24], some 0⟩), (127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 89, 24, 91], some 0⟩), (127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 91, 24, 26], some 0⟩)]

def claims : List ClaimK := []

def entries : List CellEntryK := []

theorem ok : checkCellsAt certs L6CheckF.C0.classCerts (nodes.flatMap (belowRL (keepR T) D ord 6)) entries claims = true := by
  decide +kernel

end L6CheckF.C0.N20

/-! Unit 21: the claims and entries of the cells below 5 node(s) at depth 6. -/

namespace L6CheckF.C0.N21

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c0/n21.tbl"

def certs : List CertKey := []

def nodes : List (Nat × TS × TS) := [(127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 91, 24, 67], some 0⟩), (127, ⟨[100, 127, 103, 3], some 2⟩, ⟨[127, 91, 24], some 0⟩), (127, ⟨[100, 127, 103, 3], some 2⟩, ⟨[127, 89, 24, 91], some 0⟩), (127, ⟨[100, 127, 103, 3], some 2⟩, ⟨[127, 91, 24, 26], some 0⟩), (127, ⟨[100, 127, 103, 3], some 2⟩, ⟨[127, 91, 24, 67], some 0⟩)]

def claims : List ClaimK := []

def entries : List CellEntryK := []

theorem ok : checkCellsAt certs L6CheckF.C0.classCerts (nodes.flatMap (belowRL (keepR T) D ord 6)) entries claims = true := by
  decide +kernel

end L6CheckF.C0.N21

/-! Level node 22 at depth 5: the insertion of body 1. -/

namespace L6CheckF.C0.N22

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c0/n22.tbl"

def node : Nat × TS × TS := (125, ⟨[100, 125, 101], some 2⟩, ⟨[125, 89, 24], some 0⟩)

def children : List (Nat × TS × TS) := L6CheckF.C0.N20.nodes ++ (L6CheckF.C0.N21.nodes)

theorem lv : treeLevelL (keepR T) D [1] node.1 node.2.1 node.2.2 = children := by
  decide +kernel

end L6CheckF.C0.N22

/-! Unit 23: the claims and entries of the cells below 13 node(s) at depth 6. -/

namespace L6CheckF.C0.N23

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c0/n23.tbl"

def certs : List CertKey := []

def nodes : List (Nat × TS × TS) := [(127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 91, 24], some 1⟩), (127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 91, 24], none⟩), (127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 89, 24, 91], none⟩), (127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 91, 24, 26], none⟩), (127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 91, 24, 3], none⟩), (127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 91, 24, 66], none⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 91, 24], some 1⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 91, 24], none⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 89, 24, 91], none⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 91, 24, 26], none⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 91, 24, 3], none⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 91, 24, 66], none⟩), (127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 91, 24], some 1⟩)]

def claims : List ClaimK := []

def entries : List CellEntryK := []

theorem ok : checkCellsAt certs L6CheckF.C0.classCerts (nodes.flatMap (belowRL (keepR T) D ord 6)) entries claims = true := by
  decide +kernel

end L6CheckF.C0.N23

/-! Unit 24: the claims and entries of the cells below 11 node(s) at depth 6. -/

namespace L6CheckF.C0.N24

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c0/n24.tbl"

def certs : List CertKey := []

def nodes : List (Nat × TS × TS) := [(127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 91, 24], none⟩), (127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 89, 24, 91], none⟩), (127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 91, 24, 26], none⟩), (127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 91, 24, 3], none⟩), (127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 91, 24, 66], none⟩), (127, ⟨[100, 127, 103, 3], some 2⟩, ⟨[127, 91, 24], some 1⟩), (127, ⟨[100, 127, 103, 3], some 2⟩, ⟨[127, 91, 24], none⟩), (127, ⟨[100, 127, 103, 3], some 2⟩, ⟨[127, 89, 24, 91], none⟩), (127, ⟨[100, 127, 103, 3], some 2⟩, ⟨[127, 91, 24, 26], none⟩), (127, ⟨[100, 127, 103, 3], some 2⟩, ⟨[127, 91, 24, 3], none⟩), (127, ⟨[100, 127, 103, 3], some 2⟩, ⟨[127, 91, 24, 66], none⟩)]

def claims : List ClaimK := []

def entries : List CellEntryK := []

theorem ok : checkCellsAt certs L6CheckF.C0.classCerts (nodes.flatMap (belowRL (keepR T) D ord 6)) entries claims = true := by
  decide +kernel

end L6CheckF.C0.N24

/-! Level node 25 at depth 5: the insertion of body 1. -/

namespace L6CheckF.C0.N25

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c0/n25.tbl"

def node : Nat × TS × TS := (125, ⟨[100, 125, 101], some 2⟩, ⟨[125, 89, 24], none⟩)

def children : List (Nat × TS × TS) := L6CheckF.C0.N23.nodes ++ (L6CheckF.C0.N24.nodes)

theorem lv : treeLevelL (keepR T) D [1] node.1 node.2.1 node.2.2 = children := by
  decide +kernel

end L6CheckF.C0.N25

/-! Unit 26: the claims and entries of the cells below 11 node(s) at depth 6. -/

namespace L6CheckF.C0.N26

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c0/n26.tbl"

def certs : List CertKey := []

def nodes : List (Nat × TS × TS) := [(127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 90, 24, 91], some 1⟩), (127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 90, 24, 91], none⟩), (127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 88, 24, 91], none⟩), (127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 88, 24, 91, 90], none⟩), (127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 90, 24, 91, 26], none⟩), (127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 88, 24, 89, 91], none⟩), (127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 88, 24, 91, 3], none⟩), (127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 90, 24, 91, 66], none⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 90, 24, 91], some 1⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 90, 24, 91], none⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 88, 24, 91], none⟩)]

def claims : List ClaimK := []

def entries : List CellEntryK := []

theorem ok : checkCellsAt certs L6CheckF.C0.classCerts (nodes.flatMap (belowRL (keepR T) D ord 6)) entries claims = true := by
  decide +kernel

end L6CheckF.C0.N26

/-! Unit 27: the claims and entries of the cells below 12 node(s) at depth 6. -/

namespace L6CheckF.C0.N27

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c0/n27.tbl"

def certs : List CertKey := []

def nodes : List (Nat × TS × TS) := [(127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 88, 24, 91, 90], none⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 90, 24, 91, 26], none⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 88, 24, 89, 91], none⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 88, 24, 91, 3], none⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 90, 24, 91, 66], none⟩), (127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 90, 24, 91], some 1⟩), (127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 90, 24, 91], none⟩), (127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 88, 24, 91], none⟩), (127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 88, 24, 91, 90], none⟩), (127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 90, 24, 91, 26], none⟩), (127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 88, 24, 89, 91], none⟩), (127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 88, 24, 91, 3], none⟩)]

def claims : List ClaimK := []

def entries : List CellEntryK := []

theorem ok : checkCellsAt certs L6CheckF.C0.classCerts (nodes.flatMap (belowRL (keepR T) D ord 6)) entries claims = true := by
  decide +kernel

end L6CheckF.C0.N27

/-! Unit 28: the claims and entries of the cells below 9 node(s) at depth 6. -/

namespace L6CheckF.C0.N28

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c0/n28.tbl"

def certs : List CertKey := []

def nodes : List (Nat × TS × TS) := [(127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 90, 24, 91, 66], none⟩), (127, ⟨[100, 127, 103, 3], some 2⟩, ⟨[127, 90, 24, 91], some 1⟩), (127, ⟨[100, 127, 103, 3], some 2⟩, ⟨[127, 90, 24, 91], none⟩), (127, ⟨[100, 127, 103, 3], some 2⟩, ⟨[127, 88, 24, 91], none⟩), (127, ⟨[100, 127, 103, 3], some 2⟩, ⟨[127, 88, 24, 91, 90], none⟩), (127, ⟨[100, 127, 103, 3], some 2⟩, ⟨[127, 90, 24, 91, 26], none⟩), (127, ⟨[100, 127, 103, 3], some 2⟩, ⟨[127, 88, 24, 89, 91], none⟩), (127, ⟨[100, 127, 103, 3], some 2⟩, ⟨[127, 88, 24, 91, 3], none⟩), (127, ⟨[100, 127, 103, 3], some 2⟩, ⟨[127, 90, 24, 91, 66], none⟩)]

def claims : List ClaimK := []

def entries : List CellEntryK := []

theorem ok : checkCellsAt certs L6CheckF.C0.classCerts (nodes.flatMap (belowRL (keepR T) D ord 6)) entries claims = true := by
  decide +kernel

end L6CheckF.C0.N28

/-! Level node 29 at depth 5: the insertion of body 1. -/

namespace L6CheckF.C0.N29

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c0/n29.tbl"

def node : Nat × TS × TS := (125, ⟨[100, 125, 101], some 2⟩, ⟨[125, 88, 24, 89], none⟩)

def children : List (Nat × TS × TS) := L6CheckF.C0.N26.nodes ++ (L6CheckF.C0.N27.nodes ++ (L6CheckF.C0.N28.nodes))

theorem lv : treeLevelL (keepR T) D [1] node.1 node.2.1 node.2.2 = children := by
  decide +kernel

end L6CheckF.C0.N29

/-! Unit 30: the claims and entries of the cells below 7 node(s) at depth 6. -/

namespace L6CheckF.C0.N30

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c0/n30.tbl"

def certs : List CertKey := []

def nodes : List (Nat × TS × TS) := [(127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 91, 24, 25], some 1⟩), (127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 91, 24, 25], none⟩), (127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 91, 24, 27], none⟩), (127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 89, 24, 25, 91], none⟩), (127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 91, 24, 27, 26], none⟩), (127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 91, 24, 25, 27], none⟩), (127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 91, 24, 27, 3], none⟩)]

def claims : List ClaimK := []

def entries : List CellEntryK := []

theorem ok : checkCellsAt certs L6CheckF.C0.classCerts (nodes.flatMap (belowRL (keepR T) D ord 6)) entries claims = true := by
  decide +kernel

end L6CheckF.C0.N30

/-! Unit 31: the claims and entries of the cells below 7 node(s) at depth 6. -/

namespace L6CheckF.C0.N31

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c0/n31.tbl"

def certs : List CertKey := []

def nodes : List (Nat × TS × TS) := [(127, ⟨[100, 127, 103], some 2⟩, ⟨[127, 91, 24, 25, 66], none⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 91, 24, 25], some 1⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 91, 24, 25], none⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 91, 24, 27], none⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 89, 24, 25, 91], none⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 91, 24, 27, 26], none⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 91, 24, 25, 27], none⟩)]

def claims : List ClaimK := []

def entries : List CellEntryK := []

theorem ok : checkCellsAt certs L6CheckF.C0.classCerts (nodes.flatMap (belowRL (keepR T) D ord 6)) entries claims = true := by
  decide +kernel

end L6CheckF.C0.N31

/-! Unit 32: the claims and entries of the cells below 7 node(s) at depth 6. -/

namespace L6CheckF.C0.N32

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c0/n32.tbl"

def certs : List CertKey := []

def nodes : List (Nat × TS × TS) := [(127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 91, 24, 27, 3], none⟩), (127, ⟨[100, 127, 103, 102], some 2⟩, ⟨[127, 91, 24, 25, 66], none⟩), (127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 91, 24, 25], some 1⟩), (127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 91, 24, 25], none⟩), (127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 91, 24, 27], none⟩), (127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 89, 24, 25, 91], none⟩), (127, ⟨[100, 127, 101, 103], some 2⟩, ⟨[127, 91, 24, 27, 26], none⟩)]

def claims : List ClaimK := []

def entries : List CellEntryK := []

theorem ok : checkCellsAt certs L6CheckF.C0.classCerts (nodes.flatMap (belowRL (keepR T) D ord 6)) entries claims = true := by
  decide +kernel

end L6CheckF.C0.N32


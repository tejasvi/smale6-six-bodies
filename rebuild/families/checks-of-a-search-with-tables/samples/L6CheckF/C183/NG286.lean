import L6K.F2S.Load
import L6K.F34K.Check
import L6K.F34K.CheckAt
import L6CheckF.C183.Class
import L6CheckF.C183.Certs
import L6CheckF.C183.NG250
import L6CheckF.C183.NG251
import L6CheckF.C183.NG252
import L6CheckF.C183.NG253
import L6CheckF.C183.NG254
import L6CheckF.C183.NG255
import L6CheckF.C183.NG256
import L6CheckF.C183.NG257
import L6CheckF.C183.NG258
import L6CheckF.C183.NG259
import L6CheckF.C183.NG260
import L6CheckF.C183.NG261
import L6CheckF.C183.NG262
import L6CheckF.C183.NG263
import L6CheckF.C183.NG264
import L6CheckF.C183.NG265
import L6CheckF.C183.NG266
import L6CheckF.C183.NG267
import L6CheckF.C183.NG268
import L6CheckF.C183.NG269
import L6CheckF.C183.NG270
import L6CheckF.C183.NG271
import L6CheckF.C183.NG272
import L6CheckF.C183.NG273
import L6CheckF.C183.NG274
import L6CheckF.C183.NG275
import L6CheckF.C183.NG276
import L6CheckF.C183.NG277
import L6CheckF.C183.NG278
import L6CheckF.C183.NG279
import L6CheckF.C183.NG280
import L6CheckF.C183.NG281
import L6CheckF.C183.NG282
import L6CheckF.C183.NG283
import L6CheckF.C183.NG284
import L6CheckF.C183.NG285

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! Class 183, group 286: kernel checks. -/

/-! Level node 2000000000 at depth 1: the insertion of body 4. -/

namespace L6CheckF.C183.N2000000000

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c183/n2000000000.tbl"

def node : Nat × TS × TS := (65, ⟨[], some 0⟩, ⟨[], some 0⟩)

def children : List (Nat × TS × TS) := [L6CheckF.C183.N26.node]

theorem lv : treeLevelL (keepR T) D [4] node.1 node.2.1 node.2.2 = children := by
  decide +kernel

end L6CheckF.C183.N2000000000

/-! Level node 2000000001 at depth 1: the insertion of body 4. -/

namespace L6CheckF.C183.N2000000001

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c183/n2000000001.tbl"

def node : Nat × TS × TS := (65, ⟨[], some 0⟩, ⟨[65], none⟩)

def children : List (Nat × TS × TS) := [L6CheckF.C183.N1000026.node] ++ ([L6CheckF.C183.N2000106.node] ++ ([L6CheckF.C183.N3000106.node] ++ ([L6CheckF.C183.N4000044.node] ++ ([L6CheckF.C183.N5000044.node]))))

theorem lv : treeLevelL (keepR T) D [4] node.1 node.2.1 node.2.2 = children := by
  decide +kernel

end L6CheckF.C183.N2000000001

/-! Level node 2000000002 at depth 1: the insertion of body 4. -/

namespace L6CheckF.C183.N2000000002

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c183/n2000000002.tbl"

def node : Nat × TS × TS := (65, ⟨[65], none⟩, ⟨[], some 0⟩)

def children : List (Nat × TS × TS) := [L6CheckF.C183.N6000026.node] ++ ([L6CheckF.C183.N7000106.node] ++ ([L6CheckF.C183.N8000106.node] ++ ([L6CheckF.C183.N9000044.node] ++ ([L6CheckF.C183.N10000044.node]))))

theorem lv : treeLevelL (keepR T) D [4] node.1 node.2.1 node.2.2 = children := by
  decide +kernel

end L6CheckF.C183.N2000000002

/-! Level node 2000000003 at depth 1: the insertion of body 4. -/

namespace L6CheckF.C183.N2000000003

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c183/n2000000003.tbl"

def node : Nat × TS × TS := (65, ⟨[65], none⟩, ⟨[65], none⟩)

def children : List (Nat × TS × TS) := [L6CheckF.C183.N11000026.node] ++ ([L6CheckF.C183.N12000106.node] ++ ([L6CheckF.C183.N13000106.node] ++ ([L6CheckF.C183.N14000044.node] ++ ([L6CheckF.C183.N15000044.node] ++ ([L6CheckF.C183.N16000106.node] ++ ([L6CheckF.C183.N17000465.node] ++ ([L6CheckF.C183.N18000673.node] ++ ([L6CheckF.C183.N19000201.node] ++ ([L6CheckF.C183.N20000201.node] ++ ([L6CheckF.C183.N21000106.node] ++ ([L6CheckF.C183.N22000680.node] ++ ([L6CheckF.C183.N23000334.node] ++ ([L6CheckF.C183.N24000346.node] ++ ([L6CheckF.C183.N25000346.node] ++ ([L6CheckF.C183.N26000044.node] ++ ([L6CheckF.C183.N27000201.node] ++ ([L6CheckF.C183.N28000344.node] ++ ([L6CheckF.C183.N29000089.node] ++ ([L6CheckF.C183.N30000089.node] ++ ([L6CheckF.C183.N31000044.node] ++ ([L6CheckF.C183.N32000201.node] ++ ([L6CheckF.C183.N33000344.node] ++ ([L6CheckF.C183.N34000089.node] ++ ([L6CheckF.C183.N35000089.node]))))))))))))))))))))))))

theorem lv : treeLevelL (keepR T) D [4] node.1 node.2.1 node.2.2 = children := by
  decide +kernel

end L6CheckF.C183.N2000000003

/-! Level node 2000000004 at depth 0: the insertion of body 0. -/

namespace L6CheckF.C183.N2000000004

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c183/n2000000004.tbl"

def node : Nat × TS × TS := (64, ⟨[], none⟩, ⟨[], none⟩)

def children : List (Nat × TS × TS) := [L6CheckF.C183.N2000000000.node] ++ ([L6CheckF.C183.N2000000001.node] ++ ([L6CheckF.C183.N2000000002.node] ++ ([L6CheckF.C183.N2000000003.node])))

theorem lv : treeLevelL (keepR T) D [0] node.1 node.2.1 node.2.2 = children := by
  decide +kernel

end L6CheckF.C183.N2000000004


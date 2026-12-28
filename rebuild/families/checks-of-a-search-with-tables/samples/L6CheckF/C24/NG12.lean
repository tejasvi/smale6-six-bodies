import L6K.F2S.Load
import L6K.F34K.Check
import L6K.F34K.CheckAt
import L6CheckF.C24.Class
import L6CheckF.C24.Certs
import L6CheckF.C24.NG11

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! Class 24, group 12: kernel checks. -/

/-! Level node 417 at depth 1: the insertion of body 4. -/

namespace L6CheckF.C24.N417

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c24/n417.tbl"

def node : Nat × TS × TS := (72, ⟨[72], none⟩, ⟨[72], none⟩)

def children : List (Nat × TS × TS) := [L6CheckF.C24.N84.node] ++ ([L6CheckF.C24.N105.node] ++ ([L6CheckF.C24.N109.node] ++ ([L6CheckF.C24.N119.node] ++ ([L6CheckF.C24.N124.node] ++ ([L6CheckF.C24.N135.node] ++ ([L6CheckF.C24.N200.node] ++ ([L6CheckF.C24.N211.node] ++ ([L6CheckF.C24.N243.node] ++ ([L6CheckF.C24.N257.node] ++ ([L6CheckF.C24.N262.node] ++ ([L6CheckF.C24.N286.node] ++ ([L6CheckF.C24.N291.node] ++ ([L6CheckF.C24.N304.node] ++ ([L6CheckF.C24.N310.node] ++ ([L6CheckF.C24.N315.node] ++ ([L6CheckF.C24.N339.node] ++ ([L6CheckF.C24.N344.node] ++ ([L6CheckF.C24.N357.node] ++ ([L6CheckF.C24.N363.node] ++ ([L6CheckF.C24.N368.node] ++ ([L6CheckF.C24.N392.node] ++ ([L6CheckF.C24.N397.node] ++ ([L6CheckF.C24.N410.node] ++ ([L6CheckF.C24.N416.node]))))))))))))))))))))))))

theorem lv : treeLevelL (keepR T) D [4] node.1 node.2.1 node.2.2 = children := by
  decide +kernel

end L6CheckF.C24.N417

/-! Level node 418 at depth 0: the insertion of body 3. -/

namespace L6CheckF.C24.N418

open L6 L6.F2S L6K.F2S L6K.F34K L6.F34S

load_ctree T "data/f34k/c24/n418.tbl"

def node : Nat × TS × TS := (64, ⟨[], none⟩, ⟨[], none⟩)

def children : List (Nat × TS × TS) := [L6CheckF.C24.N4.node] ++ ([L6CheckF.C24.N49.node] ++ ([L6CheckF.C24.N80.node] ++ ([L6CheckF.C24.N417.node])))

theorem lv : treeLevelL (keepR T) D [3] node.1 node.2.1 node.2.2 = children := by
  decide +kernel

end L6CheckF.C24.N418


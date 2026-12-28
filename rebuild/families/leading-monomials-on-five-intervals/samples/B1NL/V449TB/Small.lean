import B1NL.V449TB.Rows

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace B1NL.V449TB

open B1NL

theorem s_bts : ∀ r ∈ C.rows, ∀ b ∈ r.bt, btOK r.vb b = true := by decide +kernel
theorem s_nodup : (C.gps.map (fun g => (g.G0, g.G1))).Nodup := by decide +kernel
theorem s_light : ∀ g ∈ C.gps, heavyB C.q1 C.p1 C.q2 C.p2 g.G0 g.G1 = false := by decide +kernel
theorem s_cuts : C.gps.all (fun g => cutsB TOP 0 g.cuts) = true := by decide +kernel
theorem s_cover : ∀ c ∈ combos C.rows, heavyB C.q1 C.p1 C.q2 C.p2 (cG0 c) (cG1 c) = false →
    ∃ g ∈ C.gps, g.G0 = cG0 c ∧ g.G1 = cG1 c := by decide +kernel
theorem s_tgt : ∃ g ∈ C.gps, g.G0 = C.tG0 ∧ g.G1 = C.tG1 ∧ C.tw < (wins TOP 0 g.cuts).length := by decide +kernel
theorem s_wlen : Nat.ble (allWinsL C).length 87 = true := by decide +kernel
theorem s_blen : Nat.ble (allBlksL C).length 3905 = true := by decide +kernel

end B1NL.V449TB

import C143NRE1K.E1KB.G218047A900.P0
import C143NRE1K.E1KB.G218047A900.P1
import C143NRE1K.E1KB.G218047A900.S

/-! # C143NRE1K.E1KB.G218047A900.A2 (esc1E1, py/e3_emit_box_e2_v1.py): the CHART-2 Case-1E escape box G218047A900: the premises hall / hlat / hslab / hrt
of E1ESC.Final.rowTube_four2. -/

set_option maxHeartbeats 0

namespace C143NRE1K.E1KB.G218047A900

open Set C143ESC.Pack C143ONRA.EscTubeG

theorem len_ns : ns.length = 8 := by decide +kernel

theorem hlatN : E1ESC.CovLatN.latOKN LN = true := by
  simp only [E1ESC.CovLatN.latOKN, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨by decide, fun k hk => ?_⟩
  have hk' : k < 8 := by rw [← len_ns]; exact hk
  interval_cases k
  · exact lat0
  · exact lat1
  · exact lat2
  · exact lat3
  · exact lat4
  · exact lat5
  · exact lat6
  · exact lat7

theorem hall : ∀ n ∈ ns, E1ESCA.PackE2.pieceAllE2N n = true := by
  apply C143ESC.Pack.forall_mem_of_getD
  intro i hi
  rw [len_ns] at hi
  interval_cases i
  · exact ok0
  · exact ok1
  · exact ok2
  · exact ok3
  · exact ok4
  · exact ok5
  · exact ok6
  · exact ok7

theorem hlat : E1ESC.CovLatE3.latOK2 (E1ESC.PackE3.latD ns wit H 7 ((m3c - h3 : ℤ) / (C143ESC.TM.SC : ℚ))
    ((m3c + h3 : ℤ) / (C143ESC.TM.SC : ℚ))) = true :=
  E1ESC.CovLatN.latOK2_of_latOKN LN hlatN

theorem hsr : ∀ n ∈ ns, decide ((C143ESC.Pack.decode n).d.s0 = m2c ∧ (C143ESC.Pack.decode n).d.hs = h2 ∧
    (C143ESC.Pack.decode n).d.rt = H) = true := by
  apply C143ESC.Pack.forall_mem_of_getD (f := fun n => decide ((C143ESC.Pack.decode n).d.s0 = m2c ∧
    (C143ESC.Pack.decode n).d.hs = h2 ∧ (C143ESC.Pack.decode n).d.rt = H))
  intro i hi
  rw [len_ns] at hi
  interval_cases i
  · exact hs0
  · exact hs1
  · exact hs2
  · exact hs3
  · exact hs4
  · exact hs5
  · exact hs6
  · exact hs7

theorem hslab : E1ESC.PackE3.slabOK m2c h2 ns = true := by
  unfold E1ESC.PackE3.slabOK
  rw [List.all_eq_true]
  intro n hn
  have h := hsr n hn
  simp only [decide_eq_true_eq] at h ⊢
  exact ⟨h.1, h.2.1⟩

theorem hrt : ns.all (fun n => decide ((decode n).d.rt = H)) = true := by
  rw [List.all_eq_true]
  intro n hn
  have h := hsr n hn
  simp only [decide_eq_true_eq] at h ⊢
  exact h.2.2

end C143NRE1K.E1KB.G218047A900

#print axioms C143NRE1K.E1KB.G218047A900.hall
#print axioms C143NRE1K.E1KB.G218047A900.hlat
#print axioms C143NRE1K.E1KB.G218047A900.hslab
#print axioms C143NRE1K.E1KB.G218047A900.hrt

import E1ESC.Box.B6m3s10x0.P0

/-! # E1ESC.Box.B6m3s10x0.A2 (esc1E1, py/e3_emit_box_v4.py): assembly of the Case-1E escape box B6m3s10x0: CHART 31: the premises
hall / hlat / hslab / hrt of E1ESC.Final.rowTube_four. -/

set_option maxHeartbeats 0

namespace E1ESC.Box.B6m3s10x0

open Set C143ESC.Pack C143ONRA.EscTubeG

theorem len_ns : ns.length = 3 := by decide +kernel

theorem hlatN : E1ESC.CovLatN.latOKN LN = true := by
  simp only [E1ESC.CovLatN.latOKN, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨by decide, fun k hk => ?_⟩
  have hk' : k < 3 := by rw [← len_ns]; exact hk
  interval_cases k
  · exact lat0
  · exact lat1
  · exact lat2

theorem hbox : ∀ n ∈ ns, E1ESCA.PackE31.pieceBoxOK31 m2c h2 H n = true := by
  apply C143ESC.Pack.forall_mem_of_getD
  intro i hi
  rw [len_ns] at hi
  interval_cases i
  · exact ok0
  · exact ok1
  · exact ok2

theorem hall : ∀ n ∈ ns, E1ESCA.PackE31.pieceAllE31N n = true := fun n hn => (E1ESCA.PackE31.of_pieceBoxOK31 (hbox n hn)).1

theorem hlat : E1ESC.CovLatE3.latOK2 (E1ESC.PackE3.latD ns wit H 7 ((m3c - h3 : ℤ) / (C143ESC.TM.SC : ℚ))
    ((m3c + h3 : ℤ) / (C143ESC.TM.SC : ℚ))) = true :=
  E1ESC.CovLatN.latOK2_of_latOKN LN hlatN

theorem hslab : E1ESC.PackE3.slabOK m2c h2 ns = true := by
  unfold E1ESC.PackE3.slabOK
  rw [List.all_eq_true]
  intro n hn
  have h := E1ESCA.PackE31.of_pieceBoxOK31 (hbox n hn)
  simp only [decide_eq_true_eq]
  exact ⟨h.2.1, h.2.2.1⟩

theorem hrt : ns.all (fun n => decide ((decode n).d.rt = H)) = true := by
  rw [List.all_eq_true]
  intro n hn
  have h := E1ESCA.PackE31.of_pieceBoxOK31 (hbox n hn)
  simp only [decide_eq_true_eq]
  exact h.2.2.2

end E1ESC.Box.B6m3s10x0

#print axioms E1ESC.Box.B6m3s10x0.hlat

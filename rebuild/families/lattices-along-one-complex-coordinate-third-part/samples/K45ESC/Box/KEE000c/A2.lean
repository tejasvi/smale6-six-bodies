import K45ESC.Box.KEE000c.P0

/-! # K45ESC.Box.KEE000c.A2 (esc1E1, py/e3_emit_box_v4.py): assembly of the Case-1E escape box KEE000c: ContG / KOKE3 / Cov (box_facts_B), with the premises
hall / hlat / hslab / hrt of E1ESC.Final.rowTube_four. -/

set_option maxHeartbeats 0

namespace K45ESC.Box.KEE000c

open Set C143ESC.Pack C143ONRA.EscTubeG

theorem len_ns : ns.length = 4 := by decide +kernel

theorem hlatN : E1ESC.CovLatN.latOKN LN = true := by
  simp only [E1ESC.CovLatN.latOKN, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨by decide, fun k hk => ?_⟩
  have hk' : k < 4 := by rw [← len_ns]; exact hk
  interval_cases k
  · exact lat0
  · exact lat1
  · exact lat2
  · exact lat3

theorem hbox : ∀ n ∈ ns, E1ESC.PackE3B.pieceBoxOK m2c h2 H n = true := by
  apply C143ESC.Pack.forall_mem_of_getD
  intro i hi
  rw [len_ns] at hi
  interval_cases i
  · exact ok0
  · exact ok1
  · exact ok2
  · exact ok3

theorem hall : ∀ n ∈ ns, E1ESC.PackE3.pieceAllE3N n = true := fun n hn => (E1ESC.PackE3B.of_pieceBoxOK (hbox n hn)).1

theorem hlat : E1ESC.CovLatE3.latOK2 (E1ESC.PackE3.latD ns wit H 7 ((m3c - h3 : ℤ) / (C143ESC.TM.SC : ℚ))
    ((m3c + h3 : ℤ) / (C143ESC.TM.SC : ℚ))) = true :=
  E1ESC.CovLatN.latOK2_of_latOKN LN hlatN

theorem hslab : E1ESC.PackE3.slabOK m2c h2 ns = true := by
  unfold E1ESC.PackE3.slabOK
  rw [List.all_eq_true]
  intro n hn
  have h := E1ESC.PackE3B.of_pieceBoxOK (hbox n hn)
  simp only [decide_eq_true_eq]
  exact ⟨h.2.1, h.2.2.1⟩

theorem hrt : ns.all (fun n => decide ((decode n).d.rt = H)) = true := by
  rw [List.all_eq_true]
  intro n hn
  have h := E1ESC.PackE3B.of_pieceBoxOK (hbox n hn)
  simp only [decide_eq_true_eq]
  exact h.2.2.2

theorem facts :
    (∀ P ∈ E1ESC.PackE3.boxPs ns H, ContG P) ∧
    (∀ P ∈ E1ESC.PackE3.boxPs ns H, E1ESC.GlueE3.KOKE3
      (((m2c - h2 : Int) : Real) / Smale6AllMasses.C143NonReal.FastArithSound.scaleR)
      (((m2c + h2 : Int) : Real) / Smale6AllMasses.C143NonReal.FastArithSound.scaleR) P) ∧
    Cov (((m2c - h2 : Int) : Real) / Smale6AllMasses.C143NonReal.FastArithSound.scaleR)
      (((m2c + h2 : Int) : Real) / Smale6AllMasses.C143NonReal.FastArithSound.scaleR)
      (((m3c - h3 : Int) : Real) / Smale6AllMasses.C143NonReal.FastArithSound.scaleR)
      (((m3c + h3 : Int) : Real) / Smale6AllMasses.C143NonReal.FastArithSound.scaleR) (E1ESC.PackE3.boxPs ns H) :=
  E1ESC.PackE3B.box_facts_B m2c h2 m3c h3 ns wit H 7 hbox hlatN

end K45ESC.Box.KEE000c

#print axioms K45ESC.Box.KEE000c.facts

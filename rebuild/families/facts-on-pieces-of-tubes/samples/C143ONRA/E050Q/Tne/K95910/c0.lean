import EsubL1.K95910.L
import C143CHL.AnInstIV3
import C143ONRA.E050Q.TneLemmaV1

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-! C143ONRA.E050Q.Tne.K95910.c0 (c143onrA, gen_tne_chunks_v2): tneOKI on the esubL1 leaf list(s) c0 c1 c2 c3 (100 pieces), index form. -/

namespace C143ONRA.E050Q.Tne.K95910

theorem r_c0 : (List.range 25).all (fun i => C143CHL.EscS.tneOKI (C143ESC.Pack.decode (EsubL1.K95910.c0.getD i 0))) = true := by decide +kernel
theorem l_c0 : EsubL1.K95910.c0.length = 25 := by decide +kernel
theorem t_c0 : EsubL1.K95910.c0.all (fun n => C143CHL.EscS.tneOKI (C143ESC.Pack.decode n)) = true :=
  C143ONRA.E050Q.TneLemma.all_of_range (fun n => C143CHL.EscS.tneOKI (C143ESC.Pack.decode n)) EsubL1.K95910.c0 25 l_c0 r_c0

theorem r_c1 : (List.range 25).all (fun i => C143CHL.EscS.tneOKI (C143ESC.Pack.decode (EsubL1.K95910.c1.getD i 0))) = true := by decide +kernel
theorem l_c1 : EsubL1.K95910.c1.length = 25 := by decide +kernel
theorem t_c1 : EsubL1.K95910.c1.all (fun n => C143CHL.EscS.tneOKI (C143ESC.Pack.decode n)) = true :=
  C143ONRA.E050Q.TneLemma.all_of_range (fun n => C143CHL.EscS.tneOKI (C143ESC.Pack.decode n)) EsubL1.K95910.c1 25 l_c1 r_c1

theorem r_c2 : (List.range 25).all (fun i => C143CHL.EscS.tneOKI (C143ESC.Pack.decode (EsubL1.K95910.c2.getD i 0))) = true := by decide +kernel
theorem l_c2 : EsubL1.K95910.c2.length = 25 := by decide +kernel
theorem t_c2 : EsubL1.K95910.c2.all (fun n => C143CHL.EscS.tneOKI (C143ESC.Pack.decode n)) = true :=
  C143ONRA.E050Q.TneLemma.all_of_range (fun n => C143CHL.EscS.tneOKI (C143ESC.Pack.decode n)) EsubL1.K95910.c2 25 l_c2 r_c2

theorem r_c3 : (List.range 25).all (fun i => C143CHL.EscS.tneOKI (C143ESC.Pack.decode (EsubL1.K95910.c3.getD i 0))) = true := by decide +kernel
theorem l_c3 : EsubL1.K95910.c3.length = 25 := by decide +kernel
theorem t_c3 : EsubL1.K95910.c3.all (fun n => C143CHL.EscS.tneOKI (C143ESC.Pack.decode n)) = true :=
  C143ONRA.E050Q.TneLemma.all_of_range (fun n => C143CHL.EscS.tneOKI (C143ESC.Pack.decode n)) EsubL1.K95910.c3 25 l_c3 r_c3

end C143ONRA.E050Q.Tne.K95910

import PHEZ970.E0050s000Z
import PHEZ970.E0050s001
import PHEZ970.E0050s002
import PHEZ970.E0050s003
import PHZF.KindFNV1
import PHZF.KindUV1
import MixTMKitLok192V1
import CFEL.FastM
import MixTMCensusCH1KhxN9m56xm4x28b0W192p0_2
import PHZFFastV1

set_option autoImplicit false
set_option Elab.async false

/-! PHEZ970.E0050: the hard lift MixTMCertCH1KhxN9m56xm4x28b0W192p0_2.c86 A, 4 records, every label. Standard axioms only. -/

/-! place 0 of MixTMCertCH1KhxN9m56xm4x28b0W192p0_2.c86_data (MixTMCertCH1KhxN9m56xm4x28b0W192p0_2.c86), lift A, path 1-,2- -/

/-! PHEZ970.E0050cj (= PHEZ970.E0050 over the cut modules) -/

namespace PHEZ970.CH1KhxN9m56xm4x28b0W192p0_2_c86A

open MixTM5 MixTMC6 MixTMS MixTMKitsW192 DSgn.FacTree

/-- **no end over the whole certificate box, every label**: MixTMCertCH1KhxN9m56xm4x28b0W192p0_2.c86_data (MixTMCertCH1KhxN9m56xm4x28b0W192p0_2.c86), lift A -/
theorem kill : RG.RestBoxKillAll (DQ1bBK.DFR.CellDF MixTMCertCH1KhxN9m56xm4x28b0W192p0_2.c86_data false) :=
  DSgn.FacPart3.killF_pieces MixTMCertCH1KhxN9m56xm4x28b0W192p0_2.c86_data K12 K8 MixTMCertCH1KhxN9m56xm4x28b0W192p0_2.c86_pc MixTMCertCH1KhxN9m56xm4x28b0W192p0_2.c86_h MixTMCertCH1KhxN9m56xm4x28b0W192p0_2.c86_rR MixTMCertCH1KhxN9m56xm4x28b0W192p0_2.c86_rI MixTMCertCH1KhxN9m56xm4x28b0W192p0_2.c86_nw.1 (fun _ _ _ _ h => h) false
    (.split 1 (.split 2 .leaf (.split 1 .leaf .leaf)) .leaf)
    ⟨⟨S000.ok, ⟨S001.ok, S002.ok⟩⟩, S003.ok⟩

end PHEZ970.CH1KhxN9m56xm4x28b0W192p0_2_c86A

#print axioms PHEZ970.CH1KhxN9m56xm4x28b0W192p0_2_c86A.kill

import AL2E3Glue3V1
import WE3PBLc10267k75n039

set_option autoImplicit false

/-! E3UKBLc10267k75n039 (e3union1, tools/node_py_v1.sh): the strip K set `K3R = K3 WE3PBLc10267k75n039.P0.S.Kset` of E3 union node c10267k75_n039
(for the kill generator gen_e3xkill_al2_v2; no zeta tree). Standard axioms only. -/

noncomputable section

namespace E3UKBLc10267k75n039

open Complex HpureE3Zone2 WallE1 AL2E3ZP AL2E3ZPSound AL2E3Glue

def K3R : Set (Fin 6 → ℂ) := K3 WE3PBLc10267k75n039.P0.S.Kset

theorem isCompact_K3R : IsCompact K3R := isCompact_K3 (WStrip.Kset_compact _)

end E3UKBLc10267k75n039

end

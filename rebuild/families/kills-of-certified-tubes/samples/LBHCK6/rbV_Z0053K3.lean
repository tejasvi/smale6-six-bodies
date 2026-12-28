import LBHCNK.PiecePV1
import LBHCRB.rbV_Z0053C3

set_option autoImplicit false
set_option maxRecDepth 100000

/-! # LBHCK6.rbV_Z0053K3 (f5Prod1 k6w_v10.py with lbHcS1K1 pc_emit_v8.py): six kills of 1 tubes of LBHCRB.rbV_Z0053C3 (energy / HOLD or cone in pair form / T1, on pieces where needed); per tube
namespace LBHCK6.rbV_Z0053.<tag>N<node> with k6 and, standard chart, facts.  Standard axioms only. -/

namespace LBHCK6.rbV_Z0053

open NKDSharp.V1 NKDSharp.G GBC127A1.TP FFarGap1.ZFBoxNK BOXKIT1 BOXKIT1.NK BOXKIT1.NKK LBHCNK

namespace sD1C2M0_Z0053_40_40N174

noncomputable def Gi : Fin 3 → Fin 3 → ℚ := GiStd
theorem hGi : ginvOK LBHCRB.rbV_Z0053.n174.cert Gi := ginv_std rfl
noncomputable def D0 : HDat := ⟨⟨15617744300094259200, ((-1), (0), (0)), (1, 0, 6)⟩, ⟨131121460316311912448000, ((-7), (-12), (-6)), (13, 6, 6)⟩, ⟨20109025323511459245719552, ((-7), (-12), (-12)), (13, 6, 12)⟩, 198142954691175727717, 92237399181618100838, 221364251128292008434, 221379219578435018297⟩
theorem h0 : hChk LBHCRB.rbV_Z0053.n174.cert D0 = true := by decide +kernel
theorem k6 (M : Set (Fin 3 → ℝ)) (hMs : M ⊆ MsetNK LBHCRB.rbV_Z0053.n174.cert Gi) : Kill6 (tubeNK LBHCRB.rbV_Z0053.n174.cert (xg LBHCRB.rbV_Z0053.n174.cert Gi) M) :=
  kill6_holdG LBHCRB.rbV_Z0053.n174.cert (nkSound_of_checkNK _ LBHCRB.rbV_Z0053.n174.cert_ok) Gi hGi M hMs D0 h0
theorem facts (M : Set (Fin 3 → ℝ)) (hM : IsClosed M) (hMs : M ⊆ MsetNK LBHCRB.rbV_Z0053.n174.cert GiStd) :
    TubeFacts (tubeNK LBHCRB.rbV_Z0053.n174.cert (xg LBHCRB.rbV_Z0053.n174.cert GiStd) M) M ∧ LBdd (tubeNK LBHCRB.rbV_Z0053.n174.cert (xg LBHCRB.rbV_Z0053.n174.cert GiStd) M) M ∧ Kill6 (tubeNK LBHCRB.rbV_Z0053.n174.cert (xg LBHCRB.rbV_Z0053.n174.cert GiStd) M) :=
  facts_holdG (nkSound_of_checkNK _ LBHCRB.rbV_Z0053.n174.cert_ok) rfl M hM hMs h0

end sD1C2M0_Z0053_40_40N174

end LBHCK6.rbV_Z0053

#print axioms LBHCK6.rbV_Z0053.sD1C2M0_Z0053_40_40N174.k6
#print axioms LBHCK6.rbV_Z0053.sD1C2M0_Z0053_40_40N174.facts

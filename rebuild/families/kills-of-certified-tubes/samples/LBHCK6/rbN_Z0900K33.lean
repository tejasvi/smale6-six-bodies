import LBHCNK.PiecePV1
import LBHCRB.rbN_Z0900C33

set_option autoImplicit false
set_option maxRecDepth 100000

/-! # LBHCK6.rbN_Z0900K33 (f5Prod2 k6w_v9.py = f5Prod1 k6w_v5 with lbHcS1K1 pc_emit_v8.py): six kills of 1 tubes of LBHCRB.rbN_Z0900C33 (energy / HOLD in pair form / T1, on pieces where needed); per tube
namespace LBHCK6.rbN_Z0900.<tag>N<node> with k6 and, standard chart, facts.  Standard axioms only. -/

namespace LBHCK6.rbN_Z0900

open NKDSharp.V1 NKDSharp.G GBC127A1.TP FFarGap1.ZFBoxNK BOXKIT1 BOXKIT1.NK BOXKIT1.NKK LBHCNK

namespace o1189N1962

noncomputable def Gi : Fin 3 → Fin 3 → ℚ := GiStd
theorem hGi : ginvOK LBHCRB.rbN_Z0900.n1962.cert.toNKCert Gi := ginv_std rfl
noncomputable def D0 : HDat := ⟨⟨18446744073709551616, ((0), (0), (0)), (0, 0, 6)⟩, ⟨192194039869500257468416, ((-6), (-12), (-6)), (12, 7, 10)⟩, ⟨23751576193517382883344384, ((-6), (-12), (-12)), (12, 7, 16)⟩, 59442909140317757513, 92273748701975989352, 221511722437513578128, 221523057511709555718⟩
theorem h0 : hChk LBHCRB.rbN_Z0900.n1962.cert.toNKCert D0 = true := by decide +kernel
theorem k6 (M : Set (Fin 3 → ℝ)) (hMs : M ⊆ MsetNK LBHCRB.rbN_Z0900.n1962.cert.toNKCert Gi) : Kill6 (tubeNK LBHCRB.rbN_Z0900.n1962.cert.toNKCert (xg LBHCRB.rbN_Z0900.n1962.cert.toNKCert Gi) M) :=
  kill6_holdG LBHCRB.rbN_Z0900.n1962.cert.toNKCert (NKDSharp.V2.checkNK2_sound _ LBHCRB.rbN_Z0900.n1962.cert_ok) Gi hGi M hMs D0 h0
theorem facts (M : Set (Fin 3 → ℝ)) (hM : IsClosed M) (hMs : M ⊆ MsetNK LBHCRB.rbN_Z0900.n1962.cert.toNKCert GiStd) :
    TubeFacts (tubeNK LBHCRB.rbN_Z0900.n1962.cert.toNKCert (xg LBHCRB.rbN_Z0900.n1962.cert.toNKCert GiStd) M) M ∧ LBdd (tubeNK LBHCRB.rbN_Z0900.n1962.cert.toNKCert (xg LBHCRB.rbN_Z0900.n1962.cert.toNKCert GiStd) M) M ∧ Kill6 (tubeNK LBHCRB.rbN_Z0900.n1962.cert.toNKCert (xg LBHCRB.rbN_Z0900.n1962.cert.toNKCert GiStd) M) :=
  facts_holdG (NKDSharp.V2.checkNK2_sound _ LBHCRB.rbN_Z0900.n1962.cert_ok) rfl M hM hMs h0

end o1189N1962

end LBHCK6.rbN_Z0900

#print axioms LBHCK6.rbN_Z0900.o1189N1962.k6
#print axioms LBHCK6.rbN_Z0900.o1189N1962.facts

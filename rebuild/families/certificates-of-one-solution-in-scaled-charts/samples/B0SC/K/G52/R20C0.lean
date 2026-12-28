import B0SC.G52.R20C0
import B0SC.LinkK5

set_option autoImplicit false

/-! # B0SC.K.G52.R20C0 (b0scale1, 2026-12-13): per-point kill data of the 186 certificates of B0SC.G52.R20C0

`kAR` / `kBR`: `RGC1H4.EngR.CertKAR` / `CertKBR` of each plain certificate `B0SC.G52.R20C0.Ck i` (the same term as its `sound : XOKE (Ck i)`),
from the module's `all_ok` and `B0SC.gcOK3_kAR` / `_kBR` (B0SC.LinkK5). For rwc119h1's E1 split (RWCC.Dead.memDead_killA / killB). -/

namespace B0SC.K.G52.R20C0

theorem kAR : ∀ i < 186, RGC1H4.EngR.CertKAR (B0SC.G52.R20C0.Ck i) := fun i hi =>
  B0SC.gcOK3_kAR 112 72 0 (B0SC.G52.R20C0.Ds.getD i 0) (B0SC.G52.R20C0.Es.getD i 0) (B0SC.G52.R20C0.all_ok i (Nat.zero_le i) hi)

theorem kBR : ∀ i < 186, RGC1H4.EngR.CertKBR (B0SC.G52.R20C0.Ck i) := fun i hi =>
  B0SC.gcOK3_kBR 112 72 0 (B0SC.G52.R20C0.Ds.getD i 0) (B0SC.G52.R20C0.Es.getD i 0) (B0SC.G52.R20C0.all_ok i (Nat.zero_le i) hi)

end B0SC.K.G52.R20C0

#print axioms B0SC.K.G52.R20C0.kAR
#print axioms B0SC.K.G52.R20C0.kBR

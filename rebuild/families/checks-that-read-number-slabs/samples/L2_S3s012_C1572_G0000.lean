import FamsP.BridgeBatchS128V1
import NatLitMod
import KCheckMod
set_option autoImplicit false
set_option Elab.async false
namespace FamsP.L2_S3s012_C1572.G0000
open FamsP.BridgeS128V1 FamsP.BridgeBatchS128V1
noncomputable def rawB : Nat := natfile% "d02//02409.bin"
noncomputable def bslab : Nat := rawB >>> 64
def nOwn : Nat := 4
noncomputable def seg (i : Nat) : SegS128Cert := unpackSegS128 bslab i
kcheck chk : checkBridgeGroup 2 4 bslab
theorem segs_ok : forall i, i < 4 -> checkSegS128 2 (seg i) = true :=
  (checkBridgeGroup_sound ⟨2, by decide⟩ 4 bslab chk).1
theorem ovs_ok : forall i, i + 1 < 4 -> checkSegOverlap128 (seg i) (seg (i + 1)) = true :=
  (checkBridgeGroup_sound ⟨2, by decide⟩ 4 bslab chk).2
end FamsP.L2_S3s012_C1572.G0000

import RouteA.GrAPMOpsV1
import GrAPoly9D6V4_2
import NatLitMod
import KCheckMod
set_option Elab.async false
namespace RouteA.Poly9ProdV42.PrefixLeg_L0_P0_V42.C0000
open RouteA.GrAPoly9D6V4_2
noncomputable def rawSlab : Nat := natfile% "d04/04648.bin"
noncomputable def slab : Nat := rawSlab >>> 64
kcheck chk : checkRangeD4Wide swarMasksV4 slab 0 16
theorem chunk_ok : forall (j : Nat), j < 16 -> checkPoly9V4 swarMasksV4 (unpackPoly9D4WideSlot slab j) = true :=
  fun j hj => checkRangeD4Wide_elim swarMasksV4 slab 0 16 chk j (Nat.zero_le j) hj
end RouteA.Poly9ProdV42.PrefixLeg_L0_P0_V42.C0000

import RouteA.GrAPMOpsV1
import GrAPoly9D6V4_2
import NatLitMod
import KCheckMod
set_option Elab.async false
namespace RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0456
open RouteA.GrAPoly9D6V4_2
noncomputable def rawSlab : Nat := natfile% "./././././././././././data/S1_64_T02_G12_V42/slab_0456.bin"
noncomputable def slab : Nat := rawSlab >>> 64
kcheck chk : checkRangeD4 swarMasksV4 slab 0 16
theorem chunk_ok : ∀ j < 16, checkPoly9V4 swarMasksV4 (unpackPoly9D4Slot slab j) = true :=
  fun j hj => checkRangeD4_elim swarMasksV4 slab 0 16 chk j (Nat.zero_le j) hj
end RouteA.Poly9ProdV42.S1_64_T02_G12_V42.C0456

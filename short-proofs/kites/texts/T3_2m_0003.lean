import KT
set_option autoImplicit false
namespace KSD.T3_2m
open KS
theorem t102 : runOk (lfC false false 2) 6 0x12a11a8228228aa11a118a22aa9 ⟨773094113280, 3332894621696, 322122547200, 51539607552, 240518168576, 21474836480⟩ = true := by decide +kernel
end KSD.T3_2m

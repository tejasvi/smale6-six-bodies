import KT
set_option autoImplicit false
namespace KSD.T4_8m
open KS
theorem t161 : runOk (lfC true false 8) 8 0x191802928a98000292802928a98a ⟨1597727834112, 322122547200, 322122547200, 51539607552, 21474836480, 21474836480⟩ = true := by decide +kernel
end KSD.T4_8m

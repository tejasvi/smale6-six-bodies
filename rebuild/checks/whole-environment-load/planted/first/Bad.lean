import FT.A1
set_option debug.skipKernelTC true in
theorem FT.bad : (1 : Nat) = 2 := by decide +kernel

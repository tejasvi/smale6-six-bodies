import FT.A1
theorem FT.good : FT.f 3 = 4 := by decide +kernel
inductive FT.T where | a | b (n : Nat)
def FT.g : FT.T → Nat | .a => 0 | .b n => n
theorem FT.gg : FT.g (.b 5) = 5 := rfl

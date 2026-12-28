/-- a small definition and one theorem by computation -/
def sq (n : Nat) : Nat := n * n
theorem three : sq 3 < 10 := by decide

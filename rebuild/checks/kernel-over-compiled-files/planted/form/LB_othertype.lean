/- LB_othertype.lean: the base with a checker that takes one argument more -/
def chk (n : Nat) (m : Nat := 10) : Bool := Nat.ble n m
def Q (n : Nat) : Prop := chk n = true ∧ True
theorem chkQ (n : Nat) (h : chk n = true) : Q n := ⟨h, trivial⟩
def P (n : Nat) : Prop := chk n = true
theorem useP (n : Nat) (h : P n) : Q n := ⟨h, trivial⟩

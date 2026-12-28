/-- A definition: Lean writes code for it into the compiled file, and the kept form leaves this code out. -/
def twice (n : Nat) : Nat := n + n

theorem twice_two : twice 2 = 4 := rfl

theorem two_add_two : 2 + 2 = 4 := rfl

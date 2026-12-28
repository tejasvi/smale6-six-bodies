import T.A

/-- a definition, so that Lean writes code for it too -/
def T.twice (n : Nat) : Nat := n + n

theorem T.b : T.twice 1 = 2 := T.a

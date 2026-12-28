/- LB.lean: the base with ANOTHER checker of the same type: 5 no longer passes -/
def chk (n : Nat) : Bool := Nat.ble n 4
def Q (n : Nat) : Prop := chk n = true ∧ True
theorem chkQ (n : Nat) (h : chk n = true) : Q n := ⟨h, trivial⟩
def P (n : Nat) : Prop := chk n = true
theorem useP (n : Nat) (h : P n) : Q n := ⟨h, trivial⟩
theorem of12 (h : (1 : Nat) = 2) : False := absurd h (by decide)
def Q2 (n : Nat) (_ : chk n = true) : Prop := True
structure Pt where
  n : Nat
  h : chk n = true
theorem both (a b : Prop) (x : a) (y : b) : a ∧ b := ⟨x, y⟩
theorem same5 : chk 3 = true := Eq.refl true
/-- a check that costs the kernel something: counts down -/
def slow : Nat → Bool | 0 => true | n + 1 => slow n
theorem ofSlow (n : Nat) (h : slow n = true) : slow n = true ∧ True := ⟨h, trivial⟩

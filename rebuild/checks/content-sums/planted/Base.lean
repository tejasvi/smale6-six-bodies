/-! A small text for the test of the two sums. -/

universe u

namespace Planted

-- a plain comment
/-- numbers that two statements name -/
def table : List Nat := [3, 1, 4, 1, 5, 9, 2, 6]

/-- numbers that no statement names -/
def free : List Nat := [2, 7, 1, 8]

def half : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => half n + 1

theorem table_sum : table.sum = 31 := by decide

theorem bound (n : Nat) (h : n ∈ table) : n ≤ 9 := by
  simp [table] at h
  omega

structure Box where
  lo : Nat
  hi : Nat
  ok : lo ≤ hi

structure Two where
  first : Nat
  second : Nat

inductive Colour where
  | red
  | green

def box (a b : Nat) : Box := ⟨min a b, max a b, by omega⟩

theorem half_four : half 4 = 2 := by decide

theorem box_width (a b : Nat) (h : a ≤ b) : (box a b).hi - (box a b).lo = b - a := by
  simp only [box]
  omega

theorem two_first (t : Two) : t.first = t.first := rfl

theorem with_warning (n : Nat) (unused : Nat) : n = n := rfl

private def secret : Nat := 12

theorem secret_even : secret % 2 = 0 := by decide

theorem turn {α : Type u} (x y : α) (h : x = y) : y = x := h.symm

def big : Nat := 123456789012345678901234567890123456789012345678901234567890

def word : String := "abc"

opaque closed : Nat := 5

def take (p : Nat × Nat) : Nat := p.1

def step : Nat := let x := 3; x + 1

inductive Tree where
  | leaf (value : Nat)
  | node (left right : Tree)

def Tree.leaves : Tree → Nat
  | .leaf _ => 1
  | .node l r => l.leaves + r.leaves

theorem two_leaves : (Tree.node (.leaf 5) (.leaf 7)).leaves = 2 := rfl

mutual
inductive Even : Nat → Prop where
  | zero : Even 0
  | succ (n : Nat) (h : Odd n) : Even (n + 1)
inductive Odd : Nat → Prop where
  | succ (n : Nat) (h : Even n) : Odd (n + 1)
end

theorem even_two : Even 2 := .succ 1 (.succ 0 .zero)

partial def walk (n : Nat) : Nat := if n = 0 then 0 else walk (n / 2)

theorem step_is : (let x := 3; x + 1) = 4 := rfl

end Planted

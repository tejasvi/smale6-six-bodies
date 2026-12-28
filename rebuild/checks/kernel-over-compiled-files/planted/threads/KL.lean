/- KL.lean: right constants of every kind, for the way with many threads: types declared together, a nested type, a structure, recursion, a class with an instance, a theorem over all of them, partial and unsafe helpers -/
mutual
inductive KE : Type | z : KE | s : KO → KE
inductive KO : Type | s : KE → KO
end
inductive KT (α : Type u) : Type u | leaf : α → KT α | node : List (KT α) → KT α
structure KS (α : Type u) where
  a : α
  n : Nat
  h : n = n
inductive KEq {α : Type u} (a : α) : α → Prop | refl : KEq a a
mutual
def KE.size : KE → Nat | .z => 0 | .s o => o.size + 1
def KO.size : KO → Nat | .s e => e.size + 1
end
def kadd : Nat → Nat → Nat | 0, m => m | n+1, m => (kadd n m) + 1
theorem kadd_zero (n : Nat) : kadd n 0 = n := by induction n with | zero => rfl | succ n ih => simp [kadd, ih]
theorem kadd_succ (n m : Nat) : kadd n (m+1) = kadd n m + 1 := by induction n with | zero => rfl | succ n ih => simp [kadd, ih]
theorem kadd_comm (n m : Nat) : kadd n m = kadd m n := by induction n with | zero => simp [kadd, kadd_zero] | succ n ih => simp [kadd, ih, kadd_succ]
class KC (α : Type u) where op : α → α → α
instance : KC Nat := ⟨kadd⟩
theorem kc_comm (a b : Nat) : KC.op a b = KC.op b a := kadd_comm a b
def kcheck (n : Nat) : Bool := kadd n 3 == kadd 3 n
theorem kc5 : kcheck 5 = true := rfl
theorem kc_all : kcheck 5 = true ∧ kcheck 6 = true := ⟨kc5, by decide⟩
partial def kloop (n : Nat) : Nat := if n > 100 then n else kloop (n + 1)
unsafe def kunsafe (n : Nat) : Nat := unsafeCast n
opaque ksecret : Nat
theorem ksec : ksecret = ksecret := rfl
theorem kpair (x : KS Nat) : KS.n x = x.n := by cases x; rfl
theorem keq_symm {α : Type u} {a b : α} (h : KEq a b) : KEq b a := by cases h; exact .refl

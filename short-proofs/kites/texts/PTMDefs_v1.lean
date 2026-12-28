import Mathlib

set_option autoImplicit false

/-!
# PTM shared semantic definitions (`PTMDefs_v1.lean`)

The definitions of `SPEC_digits_v2.txt`, in one module imported by both `PTMDigits_v1` (digit lemmas) and `PTMSem_v1`
(model semantics), so that the two sides state their lemmas about the same constants.

* `idx Dv a = ∑ i, a i * ∏_{k < i} Dv k`: mixed-radix slot index of an exponent vector.
* `Gbox Dv`: the product grid `a i < Dv i`.
* `kron s Dv S c = ∑_{g ∈ S} c g * 2 ^ (s * idx Dv g)`: packed value of a coefficient function.
* `maskOf s Dv S v = ∑_{g ∈ S} v * 2 ^ (s * idx Dv g)`: a slot mask.
* `dataRange Dv N`: the exponents of the slots below `N` (the data range `R` of a layout).
-/

namespace PTM

/-- mixed-radix slot index -/
def idx {n : ℕ} (Dv : Fin n → ℕ) (a : Fin n → ℕ) : ℕ := ∑ i, a i * ∏ k : Fin n with k < i, Dv k

/-- the product grid: `a i < Dv i` for every `i` -/
def Gbox {n : ℕ} (Dv : Fin n → ℕ) : Finset (Fin n → ℕ) := Fintype.piFinset fun i => Finset.range (Dv i)

/-- packed value of a coefficient function on a finite set of exponents -/
def kron (s : ℕ) {n : ℕ} (Dv : Fin n → ℕ) (S : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → ℤ) : ℤ :=
  ∑ g ∈ S, c g * 2 ^ (s * idx Dv g)

/-- a slot mask: `v` in the slot of every exponent of `S` -/
def maskOf (s : ℕ) {n : ℕ} (Dv : Fin n → ℕ) (S : Finset (Fin n → ℕ)) (v : ℕ) : ℕ := ∑ g ∈ S, v * 2 ^ (s * idx Dv g)

/-- the exponents of the slots below `N` -/
def dataRange {n : ℕ} (Dv : Fin n → ℕ) (N : ℕ) : Finset (Fin n → ℕ) := (Gbox Dv).filter (fun g => idx Dv g < N)

end PTM

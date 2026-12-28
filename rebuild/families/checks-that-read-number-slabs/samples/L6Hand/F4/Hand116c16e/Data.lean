import L6K.F4.Check
import L6K.F4.Load

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

/-! Certificate `hand116c16e`: generators and `h` (the statement), cofactor pieces and buckets (split variables []). -/

namespace L6CheckK.F4.Chand116c16e

open L6.Poly L6K.F4

/-- The generators. -/
def gens : List Poly := [[(1208944266921652837679104, -1), (0, -1)], [(4740957342131430621184, -1), (0, -1)], [(1208925820459054104838401, 1), (4722582655656053964801, 1)], [(1208925819614629174706432, 1), (4722366482873940180992, 1)]]

def h0 : Poly := [(4294968321, 1), (17179869441, 1)]
/-- The polynomial `h` (2 terms). -/
def h : Poly := h0

/-- The certificate: the generators and `h` (the cofactors are the sums of the pieces). -/
def certH : Cert := ⟨5, -1, gens, [], h⟩

/-! The cofactor pieces `pcs` and the buckets `b0`, `b1`, … (data for the kernel). -/
load_f4_cert "data/f4k/hand116c16e.bin" 245 "data/f4k/hand116c16e.idx"

end L6CheckK.F4.Chand116c16e

/-! Certificate `hand116c16e`, buckets 0–0. -/

namespace L6CheckK.F4.Chand116c16e.B0

open L6.Poly L6K.F4 L6CheckK.F4.Chand116c16e

theorem ok0 : bucketOK (guardMask (6 + 5)) b0.1 b0.2.1 gens pcs b0.2.2.1 b0.2.2.2 = true := by decide +kernel

/-- The buckets of this block. -/
noncomputable def bks : List (Nat × Nat × List Nat × Piece) := [b0]

theorem all_ok : bks.all (fun b => bucketOK (guardMask (6 + 5)) b.1 b.2.1 gens pcs b.2.2.1 b.2.2.2) = true := by
  simp only [bks, List.all_cons, List.all_nil, Bool.and_true, ok0]

end L6CheckK.F4.Chand116c16e.B0


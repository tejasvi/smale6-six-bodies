import FWSU.ZKill
import FWSU.CF
import FWSU.CFJ
import FWSU.CFJ_ok

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000

/-! # FWSU.CFK (k2bFold1, 2026-12-24): the flat chart: the traced rows are `rowZ` with the masses `Mf`, the traced kill, and the instance of `FWSU.Z.ChartZ` for EVERY data `C` (which body sits at which place) -/

namespace FWSU.CF

open MixHoTM.V0 MixHoTM.Sem PK2 PK2.RG UTRS0M FWSU.Z

theorem m0 (p : ℕ → ℂ) : Mf p 0 = p 0 ^ 3 * (1 + 4 * p 1 ^ 3) := rfl
theorem m1 (p : ℕ → ℂ) : Mf p 1 = p 0 ^ 2 * ((1 + 4 * p 1 ^ 3) * (1 + p 0 ^ 2)) ^ 2 := rfl
theorem m2 (p : ℕ → ℂ) : Mf p 2 = ((1 + 4 * p 1 ^ 3) * (1 + p 0 ^ 2)) ^ 2 := rfl
theorem m3 (p : ℕ → ℂ) : Mf p 3 = p 0 ^ 2 * (p 1 * p 2) * (2 + 3 * p 0 ^ 2) := rfl

/-- **the traced rows** -/
theorem row (x p : ℕ → ℂ) : ∀ i < 10, chartRow 10 body outB x p i = rowZ (Mf p) x i := by
  intro i hi
  unfold chartRow
  generalize hR : body.foldl (cstep (chartEnv 10 x p)) (ceval (chartEnv 10 x p) (varsP (10 + 3))) = R
  simp (config := { maxSteps := 400000000 }) only [body, ceval, varsP, List.nil_append,
    List.cons_append, Nat.reduceAdd, List.foldl_cons, List.foldl_nil, cstep, chartEnv, Nat.ofNat_pos, ↓reduceIte,
    Nat.one_lt_ofNat, Nat.reduceLT, Nat.lt_add_one, lt_self_iff_false, tsub_self, Nat.reduceSub, rget, List.length_cons,
    List.length_nil, zero_add, Nat.add_one_sub_one, List.getD_eq_getElem?_getD, getElem?_pos, List.getElem_cons_succ,
    List.getElem_cons_zero, Option.getD_some, tsub_zero] at hR
  subst hR
  interval_cases i <;>
    simp (config := { maxSteps := 400000000 }) only [outB, rget, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, zero_add, tsub_zero] <;>
    simp only [cmk, rowZ, Ac, m0, m1, m2, m3] <;>
    push_cast <;>
    ring1

/-- the program of the three outputs of the light kill -/
def nzB : List Ins := [.cst (1) (0), .cst (2) (0), .mul 11 11, .add 14 16, .mul 12 12, .mul 18 12, .kmul 19 (4) (0), .add 14 20, .kmul 16 (3) (0), .add 15 22, .mul 21 17, .mul 24 24, .mul 16 11, .mul 26 21, .mul 16 25, .mul 12 13, .mul 16 29, .mul 30 23, .add 28 25, .add 32 31, .mul 27 33, .add 25 31, .mul 28 35, .mul 25 31, .add 36 37, .add 34 38, .mul 28 4, .mul 25 5, .add 40 41, .mul 27 42, .mul 25 6, .mul 28 44, .add 43 45, .mul 27 7, .mul 28 8, .add 47 48, .mul 25 9, .add 49 50, .mul 3 3, .mul 52 46, .mul 31 51, .add 53 54, .mul 10 10, .mul 39 56, .mul 55 56, .kmul 57 (128) (0), .sub 57 58, .kmul 58 (64) (112), .add 59 61, .kmul 58 (64) (-112), .add 59 63]
def nzO : List ℕ := [60, 62, 64]

theorem krow (x p : ℕ → ℂ) : ∀ i < 3, chartRow 11 nzB nzO x p i = killF (Mf p) x i * x 10 ^ 2 := by
  intro i hi
  unfold chartRow
  generalize hR : nzB.foldl (cstep (chartEnv 11 x p)) (ceval (chartEnv 11 x p) (varsP (11 + 3))) = R
  simp (config := { maxSteps := 400000000 }) only [nzB, ceval, varsP, List.nil_append,
    List.cons_append, Nat.reduceAdd, List.foldl_cons, List.foldl_nil, cstep, chartEnv, Nat.ofNat_pos, ↓reduceIte,
    Nat.one_lt_ofNat, Nat.reduceLT, Nat.lt_add_one, lt_self_iff_false, tsub_self, Nat.reduceSub, rget, List.length_cons,
    List.length_nil, zero_add, Nat.add_one_sub_one, List.getD_eq_getElem?_getD, getElem?_pos, List.getElem_cons_succ,
    List.getElem_cons_zero, Option.getD_some, tsub_zero] at hR
  subst hR
  interval_cases i <;>
    simp (config := { maxSteps := 400000000 }) only [nzO, rget, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, zero_add, tsub_zero] <;>
    simp only [cmk, killF, SZ, TZ, m0, m1, m2, m3] <;>
    push_cast <;>
    ring1

theorem Mfun (C : CD) (p : ℕ → ℂ) : C.M p = Mf p := funext (C.M_eq p)

/-- **the chart**, for every surface -/
theorem ch (C : CD) : ChartZ C body outB FWSU.CFJ.prog2 FWSU.CFJ.out2 FWSU.CFJ.mp nzB nzO where
  ok := trivial
  cse := FWSU.CFJ.cse
  wf := by decide +kernel
  out := by decide +kernel
  row := fun x p i hi => by rw [Mfun]; exact row x p i hi
  kwf := by decide +kernel
  kout := by decide +kernel
  kpr := PKL.progOK_of_b _ (by decide +kernel)
  krow := fun x p i hi => by rw [Mfun]; exact krow x p i hi

end FWSU.CF

#print axioms FWSU.CF.ch

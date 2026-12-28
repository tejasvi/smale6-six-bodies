import FWSE.ZKill
import FWSE.CF
import FWSE.CFJ
import FWSE.CFJ_ok

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000

/-! # FWSE.CFK (k2bFold1, 2026-12-24): the flat chart: the traced rows are `rowZ` with the masses `Mf`, the traced kill, and the instance of `FWSE.Z.ChartZ` for EVERY data `C` (which body sits at which place) -/

namespace FWSE.CF

open MixHoTM.V0 MixHoTM.Sem PK2 PK2.RG UTRS0M FWSE.Z

theorem m0 (p : ℕ → ℂ) : Mf p 0 = p 0 ^ 3 := rfl
theorem m1 (p : ℕ → ℂ) : Mf p 1 = p 0 ^ 2 * (p 1 * (1 + p 0 ^ 2) ^ 2) := rfl
theorem m2 (p : ℕ → ℂ) : Mf p 2 = p 1 * (1 + p 0 ^ 2) ^ 2 := rfl
theorem m3 (p : ℕ → ℂ) : Mf p 3 = p 2 * (p 0 ^ 2 * (p 1 * (1 + p 0 ^ 2) ^ 2)) := rfl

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
def nzB : List Ins := [.cst (1) (0), .mul 11 11, .add 14 15, .mul 16 16, .mul 12 17, .mul 15 11, .mul 15 18, .mul 13 20, .add 20 18, .add 22 21, .mul 19 23, .add 18 21, .mul 20 25, .mul 18 21, .add 26 27, .add 24 28, .mul 20 4, .mul 18 5, .add 30 31, .mul 19 32, .mul 18 6, .mul 20 34, .add 33 35, .mul 19 7, .mul 20 8, .add 37 38, .mul 18 9, .add 39 40, .mul 3 3, .mul 42 36, .mul 21 41, .add 43 44, .mul 10 10, .mul 29 46, .mul 45 46, .kmul 47 (128) (0), .sub 47 48, .kmul 48 (64) (112), .add 49 51, .kmul 48 (64) (-112), .add 49 53]
def nzO : List ℕ := [50, 52, 54]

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
theorem ch (C : CD) : ChartZ C body outB FWSE.CFJ.prog2 FWSE.CFJ.out2 FWSE.CFJ.mp nzB nzO where
  ok := trivial
  cse := FWSE.CFJ.cse
  wf := by decide +kernel
  out := by decide +kernel
  row := fun x p i hi => by rw [Mfun]; exact row x p i hi
  kwf := by decide +kernel
  kout := by decide +kernel
  kpr := PKL.progOK_of_b _ (by decide +kernel)
  krow := fun x p i hi => by rw [Mfun]; exact krow x p i hi

end FWSE.CF

#print axioms FWSE.CF.ch

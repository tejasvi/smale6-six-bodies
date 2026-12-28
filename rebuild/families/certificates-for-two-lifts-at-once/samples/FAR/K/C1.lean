import FAR.CoreV2
import FAR.P.C1

set_option autoImplicit false
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! # FAR.K.C1 (refLead1, far_gen_v1.py, 2026-12-24; INPUT 3, hD, cells 1007 / 1015 outside the fold window): the scaled rows of the kind `C1` (one root, classes 1 and 2, charts M and L):
programs, trees with named parts, values, and `rowsK`: a zero of the scaled rows gives `HDP1.Rows`. Variables 0, 1, 2 = the two parameters of the kind and `D`; 3 .. 8 = the outer unknown, E, S, P, Q, Z. Standard axioms only. -/

namespace FAR.KC1

open HA1.GK MixHoTM.V0 MixHoTM.Sem FLW494 W0AB FAR HDP1
open C143L1 (Xt Yt)

def cu2 (M : Bool) : CE := .mul (.var 0) (.var 0)
def cu3 (M : Bool) : CE := .mul (cu2 M) (.var 0)
def cmh (M : Bool) : CE := mD M (.var 1)
def clh (M : Bool) : CE := lD M (.var 1)
def cW (M : Bool) : CE := .sub (cz 1) (cmh M)
def cta (M : Bool) : CE := .sub (cz 1) (clh M)
def cX (M : Bool) : CE := .add (kz 0 1 (cta M)) (cz 1)
def cY (M : Bool) : CE := .sub (cz 1) (kz 0 1 (cta M))
def cX2 (M : Bool) : CE := .mul (cX M) (cX M)
def cY2 (M : Bool) : CE := .mul (cY M) (cY M)
def cc (M : Bool) : CE := mD M (.add (.sub (cz 3) (kz 3 0 (cmh M))) (.mul (cmh M) (cmh M)))
def cql (M : Bool) : CE := lD M (kz 2 0 (.sub (cz 2) (clh M)))
def cB2 (M : Bool) : CE := .mul (.var 3) (.var 3)
def cB4 (M : Bool) : CE := .mul (cB2 M) (cB2 M)
def cW2 (M : Bool) : CE := .mul (cW M) (cW M)
def cQ2 (M : Bool) : CE := .mul (.var 7) (.var 7)
def cQ3 (M : Bool) : CE := .mul (cQ2 M) (.var 7)
def cP2 (M : Bool) : CE := .mul (.var 6) (.var 6)
def cP3 (M : Bool) : CE := .mul (cP2 M) (.var 6)
def ce2 (M : Bool) : CE := .mul (.var 4) (.var 4)
def ce3 (M : Bool) : CE := .mul (ce2 M) (.var 4)
def cuh (M : Bool) : CE := .mul (cu3 M) (.var 1)
def cT (M : Bool) : CE := .add (cB2 M) (cuh M)
def cT2 (M : Bool) : CE := .mul (cT M) (cT M)
def cTW (M : Bool) : CE := .mul (cT M) (cW M)
def caW (M : Bool) : CE := .mul (cB2 M) (cW M)
def cH (M : Bool) : CE := .add (.add (cuh M) (cB2 M)) (caW M)
def cB4W (M : Bool) : CE := .mul (cB4 M) (cW2 M)
def cTB (M : Bool) : CE := .add (kz 2 0 (cB2 M)) (cuh M)
def cuW (M : Bool) : CE := .add (.mul (cu2 M) (cW M)) (cT M)
def cBu (M : Bool) : CE := .sub (cB2 M) (cu2 M)
def cs2 (M : Bool) : CE := .mul (.var 5) (.var 5)
def cs3 (M : Bool) : CE := .mul (cs2 M) (.var 5)
def cQQ (M : Bool) : CE := .mul (.mul (cQ3 M) (.var 5)) (.sub (cB4W M) (.mul (cT2 M) (cs2 M)))
def cZ2 (M : Bool) : CE := .mul (.var 8) (.var 8)
def cZ3 (M : Bool) : CE := .mul (cZ2 M) (.var 8)
def cu4 (M : Bool) : CE := .mul (cu2 M) (cu2 M)
def cu6 (M : Bool) : CE := .mul (cu3 M) (cu3 M)
def cTs (M : Bool) : CE := .mul (cT M) (.var 5)
def coord (M : Bool) : ℕ → CE
  | 0 => .var 4
  | 1 => cTs M
  | 2 => .mul (.var 4) (.var 6)
  | 3 => .mul (cTs M) (.var 7)
  | 4 => .mul (.mul (.var 4) (cTs M)) (.var 8)
  | _ => cT M

def row (c1 M : Bool) : ℕ → CE
  | 0 => bif c1 then (.add (.add (.add (.add (.mul (cu3 M) (cY2 M)) (kz 2 0 (.mul (.mul (cX M) (cY M)) (.mul (.mul (.var 1) (cu3 M)) (.var 3))))) (.mul (.add (.sub (cql M) (.mul (cX2 M) (cc M))) (.mul (cX2 M) (.mul (.mul (.var 1) (.var 1)) (cu3 M)))) (cB2 M))) (kz 2 0 (.mul (.mul (cX M) (cY M)) (.mul (cB2 M) (.var 3))))) (.mul (.mul (cX2 M) (.var 1)) (cB4 M))) else (.add (.add (.add (.add (.mul (cu3 M) (cX2 M)) (kz 2 0 (.mul (cX2 M) (.mul (.mul (.var 1) (cu3 M)) (.var 3))))) (.mul (.add (.sub (cql M) (.mul (cY2 M) (cc M))) (.mul (cX2 M) (.mul (.mul (.var 1) (.var 1)) (cu3 M)))) (cB2 M))) (kz 2 0 (.mul (cX2 M) (.mul (cB2 M) (.var 3))))) (.mul (.mul (cX2 M) (.var 1)) (cB4 M)))
  | 1 => .sub (.sub (.mul (cs3 M) (cT M)) (cB2 M)) (.mul (.mul (cu6 M) (.var 1)) (ce3 M))
  | 2 => .add (.mul (.mul (cP2 M) (.sub (cB2 M) (.mul (cu4 M) (ce2 M)))) (cBu M)) (cB2 M)
  | 3 => .sub (.mul (.mul (cQ2 M) (.add (.mul (cT M) (cs2 M)) (caW M))) (cH M)) (.mul (cB2 M) (cTW M))
  | 4 => .sub (.mul (.mul (cZ2 M) (cuW M)) (.add (.mul (cu4 M) (.mul (cW M) (ce2 M))) (.mul (cT M) (cs2 M)))) (cTW M)
  | _ => .add (.add (cQQ M) (.mul (.mul (.mul (cT2 M) (.var 4)) (cP3 M)) (.sub (.mul (cu6 M) (ce2 M)) (cB4 M)))) (.mul (.mul (.mul (.mul (cB4 M) (.var 4)) (.var 5)) (cZ3 M)) (.sub (.mul (cT2 M) (cs2 M)) (.mul (cu6 M) (.mul (cW2 M) (ce2 M)))))

theorem okP (c1 M : Bool) : (prog c1 M).all okI = true := by cases c1 <;> cases M <;> decide +kernel
theorem treeP (c1 M : Bool) : ∀ i < 6, sget (srun (prog c1 M)) ((out c1 M).getD i 0) = row c1 M i := by
  intro i hi
  cases c1 <;> cases M <;> interval_cases i <;> rfl
theorem okQ (M : Bool) : (cprog M).all okI = true := by cases M <;> decide +kernel
theorem treeQ (M : Bool) : ∀ i < 6, sget (srun (cprog M)) ((cout M).getD i 0) = coord M i := by
  intro i hi
  cases M <;> interval_cases i <;> rfl

section
variable (c1 M : Bool) (env : ℕ → ℂ)

noncomputable def vu2 (M : Bool) (env : ℕ → ℂ) : ℂ := (env 0) * (env 0)
noncomputable def vu3 (M : Bool) (env : ℕ → ℂ) : ℂ := (vu2 M env) * (env 0)
noncomputable def vmh (M : Bool) (env : ℕ → ℂ) : ℂ := (mV M env) * (env 1)
noncomputable def vlh (M : Bool) (env : ℕ → ℂ) : ℂ := (lV M env) * (env 1)
noncomputable def vW (M : Bool) (env : ℕ → ℂ) : ℂ := 1 - (vmh M env)
noncomputable def vta (M : Bool) (env : ℕ → ℂ) : ℂ := 1 - (vlh M env)
noncomputable def vX (M : Bool) (env : ℕ → ℂ) : ℂ := Complex.I * (vta M env) + 1
noncomputable def vY (M : Bool) (env : ℕ → ℂ) : ℂ := 1 - Complex.I * (vta M env)
noncomputable def vX2 (M : Bool) (env : ℕ → ℂ) : ℂ := (vX M env) * (vX M env)
noncomputable def vY2 (M : Bool) (env : ℕ → ℂ) : ℂ := (vY M env) * (vY M env)
noncomputable def vc (M : Bool) (env : ℕ → ℂ) : ℂ := (mV M env) * (3 - 3 * (vmh M env) + (vmh M env) * (vmh M env))
noncomputable def vql (M : Bool) (env : ℕ → ℂ) : ℂ := (lV M env) * (2 * (2 - (vlh M env)))
noncomputable def vB2 (M : Bool) (env : ℕ → ℂ) : ℂ := (env 3) * (env 3)
noncomputable def vB4 (M : Bool) (env : ℕ → ℂ) : ℂ := (vB2 M env) * (vB2 M env)
noncomputable def vW2 (M : Bool) (env : ℕ → ℂ) : ℂ := (vW M env) * (vW M env)
noncomputable def vQ2 (M : Bool) (env : ℕ → ℂ) : ℂ := (env 7) * (env 7)
noncomputable def vQ3 (M : Bool) (env : ℕ → ℂ) : ℂ := (vQ2 M env) * (env 7)
noncomputable def vP2 (M : Bool) (env : ℕ → ℂ) : ℂ := (env 6) * (env 6)
noncomputable def vP3 (M : Bool) (env : ℕ → ℂ) : ℂ := (vP2 M env) * (env 6)
noncomputable def ve2 (M : Bool) (env : ℕ → ℂ) : ℂ := (env 4) * (env 4)
noncomputable def ve3 (M : Bool) (env : ℕ → ℂ) : ℂ := (ve2 M env) * (env 4)
noncomputable def vuh (M : Bool) (env : ℕ → ℂ) : ℂ := (vu3 M env) * (env 1)
noncomputable def vT (M : Bool) (env : ℕ → ℂ) : ℂ := (vB2 M env) + (vuh M env)
noncomputable def vT2 (M : Bool) (env : ℕ → ℂ) : ℂ := (vT M env) * (vT M env)
noncomputable def vTW (M : Bool) (env : ℕ → ℂ) : ℂ := (vT M env) * (vW M env)
noncomputable def vaW (M : Bool) (env : ℕ → ℂ) : ℂ := (vB2 M env) * (vW M env)
noncomputable def vH (M : Bool) (env : ℕ → ℂ) : ℂ := (vuh M env) + (vB2 M env) + (vaW M env)
noncomputable def vB4W (M : Bool) (env : ℕ → ℂ) : ℂ := (vB4 M env) * (vW2 M env)
noncomputable def vTB (M : Bool) (env : ℕ → ℂ) : ℂ := 2 * (vB2 M env) + (vuh M env)
noncomputable def vuW (M : Bool) (env : ℕ → ℂ) : ℂ := (vu2 M env) * (vW M env) + (vT M env)
noncomputable def vBu (M : Bool) (env : ℕ → ℂ) : ℂ := (vB2 M env) - (vu2 M env)
noncomputable def vs2 (M : Bool) (env : ℕ → ℂ) : ℂ := (env 5) * (env 5)
noncomputable def vs3 (M : Bool) (env : ℕ → ℂ) : ℂ := (vs2 M env) * (env 5)
noncomputable def vQQ (M : Bool) (env : ℕ → ℂ) : ℂ := (vQ3 M env) * (env 5) * ((vB4W M env) - (vT2 M env) * (vs2 M env))
noncomputable def vZ2 (M : Bool) (env : ℕ → ℂ) : ℂ := (env 8) * (env 8)
noncomputable def vZ3 (M : Bool) (env : ℕ → ℂ) : ℂ := (vZ2 M env) * (env 8)
noncomputable def vu4 (M : Bool) (env : ℕ → ℂ) : ℂ := (vu2 M env) * (vu2 M env)
noncomputable def vu6 (M : Bool) (env : ℕ → ℂ) : ℂ := (vu3 M env) * (vu3 M env)
noncomputable def vTs (M : Bool) (env : ℕ → ℂ) : ℂ := (vT M env) * (env 5)
theorem eu2 (M : Bool) (env : ℕ → ℂ) : (cu2 M).eval env = vu2 M env := by
  simp only [cu2, vu2, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var]
  try push_cast
  try ring
theorem eu3 (M : Bool) (env : ℕ → ℂ) : (cu3 M).eval env = vu3 M env := by
  simp only [cu3, vu3, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, eu2 M env]
  try push_cast
  try ring
theorem emh (M : Bool) (env : ℕ → ℂ) : (cmh M).eval env = vmh M env := by
  simp only [cmh, vmh, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var]
  try push_cast
  try ring
theorem elh (M : Bool) (env : ℕ → ℂ) : (clh M).eval env = vlh M env := by
  simp only [clh, vlh, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var]
  try push_cast
  try ring
theorem eW (M : Bool) (env : ℕ → ℂ) : (cW M).eval env = vW M env := by
  simp only [cW, vW, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, emh M env]
  try push_cast
  try ring
theorem eta (M : Bool) (env : ℕ → ℂ) : (cta M).eval env = vta M env := by
  simp only [cta, vta, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, elh M env]
  try push_cast
  try ring
theorem eX (M : Bool) (env : ℕ → ℂ) : (cX M).eval env = vX M env := by
  simp only [cX, vX, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, eta M env]
  try push_cast
  try ring
theorem eY (M : Bool) (env : ℕ → ℂ) : (cY M).eval env = vY M env := by
  simp only [cY, vY, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, eta M env]
  try push_cast
  try ring
theorem eX2 (M : Bool) (env : ℕ → ℂ) : (cX2 M).eval env = vX2 M env := by
  simp only [cX2, vX2, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, eX M env]
  try push_cast
  try ring
theorem eY2 (M : Bool) (env : ℕ → ℂ) : (cY2 M).eval env = vY2 M env := by
  simp only [cY2, vY2, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, eY M env]
  try push_cast
  try ring
theorem ec (M : Bool) (env : ℕ → ℂ) : (cc M).eval env = vc M env := by
  simp only [cc, vc, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, emh M env]
  try push_cast
  try ring
theorem eql (M : Bool) (env : ℕ → ℂ) : (cql M).eval env = vql M env := by
  simp only [cql, vql, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, elh M env]
  try push_cast
  try ring
theorem eB2 (M : Bool) (env : ℕ → ℂ) : (cB2 M).eval env = vB2 M env := by
  simp only [cB2, vB2, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var]
  try push_cast
  try ring
theorem eB4 (M : Bool) (env : ℕ → ℂ) : (cB4 M).eval env = vB4 M env := by
  simp only [cB4, vB4, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, eB2 M env]
  try push_cast
  try ring
theorem eW2 (M : Bool) (env : ℕ → ℂ) : (cW2 M).eval env = vW2 M env := by
  simp only [cW2, vW2, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, eW M env]
  try push_cast
  try ring
theorem eQ2 (M : Bool) (env : ℕ → ℂ) : (cQ2 M).eval env = vQ2 M env := by
  simp only [cQ2, vQ2, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var]
  try push_cast
  try ring
theorem eQ3 (M : Bool) (env : ℕ → ℂ) : (cQ3 M).eval env = vQ3 M env := by
  simp only [cQ3, vQ3, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, eQ2 M env]
  try push_cast
  try ring
theorem eP2 (M : Bool) (env : ℕ → ℂ) : (cP2 M).eval env = vP2 M env := by
  simp only [cP2, vP2, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var]
  try push_cast
  try ring
theorem eP3 (M : Bool) (env : ℕ → ℂ) : (cP3 M).eval env = vP3 M env := by
  simp only [cP3, vP3, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, eP2 M env]
  try push_cast
  try ring
theorem ee2 (M : Bool) (env : ℕ → ℂ) : (ce2 M).eval env = ve2 M env := by
  simp only [ce2, ve2, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var]
  try push_cast
  try ring
theorem ee3 (M : Bool) (env : ℕ → ℂ) : (ce3 M).eval env = ve3 M env := by
  simp only [ce3, ve3, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, ee2 M env]
  try push_cast
  try ring
theorem euh (M : Bool) (env : ℕ → ℂ) : (cuh M).eval env = vuh M env := by
  simp only [cuh, vuh, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, eu3 M env]
  try push_cast
  try ring
theorem eT (M : Bool) (env : ℕ → ℂ) : (cT M).eval env = vT M env := by
  simp only [cT, vT, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, eB2 M env, euh M env]
  try push_cast
  try ring
theorem eT2 (M : Bool) (env : ℕ → ℂ) : (cT2 M).eval env = vT2 M env := by
  simp only [cT2, vT2, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, eT M env]
  try push_cast
  try ring
theorem eTW (M : Bool) (env : ℕ → ℂ) : (cTW M).eval env = vTW M env := by
  simp only [cTW, vTW, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, eW M env, eT M env]
  try push_cast
  try ring
theorem eaW (M : Bool) (env : ℕ → ℂ) : (caW M).eval env = vaW M env := by
  simp only [caW, vaW, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, eW M env, eB2 M env]
  try push_cast
  try ring
theorem eH (M : Bool) (env : ℕ → ℂ) : (cH M).eval env = vH M env := by
  simp only [cH, vH, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, eB2 M env, euh M env, eaW M env]
  try push_cast
  try ring
theorem eB4W (M : Bool) (env : ℕ → ℂ) : (cB4W M).eval env = vB4W M env := by
  simp only [cB4W, vB4W, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, eB4 M env, eW2 M env]
  try push_cast
  try ring
theorem eTB (M : Bool) (env : ℕ → ℂ) : (cTB M).eval env = vTB M env := by
  simp only [cTB, vTB, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, eB2 M env, euh M env]
  try push_cast
  try ring
theorem euW (M : Bool) (env : ℕ → ℂ) : (cuW M).eval env = vuW M env := by
  simp only [cuW, vuW, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, eu2 M env, eW M env, eT M env]
  try push_cast
  try ring
theorem eBu (M : Bool) (env : ℕ → ℂ) : (cBu M).eval env = vBu M env := by
  simp only [cBu, vBu, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, eu2 M env, eB2 M env]
  try push_cast
  try ring
theorem es2 (M : Bool) (env : ℕ → ℂ) : (cs2 M).eval env = vs2 M env := by
  simp only [cs2, vs2, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var]
  try push_cast
  try ring
theorem es3 (M : Bool) (env : ℕ → ℂ) : (cs3 M).eval env = vs3 M env := by
  simp only [cs3, vs3, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, es2 M env]
  try push_cast
  try ring
theorem eQQ (M : Bool) (env : ℕ → ℂ) : (cQQ M).eval env = vQQ M env := by
  simp only [cQQ, vQQ, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, eQ3 M env, eT2 M env, eB4W M env, es2 M env]
  try push_cast
  try ring
theorem eZ2 (M : Bool) (env : ℕ → ℂ) : (cZ2 M).eval env = vZ2 M env := by
  simp only [cZ2, vZ2, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var]
  try push_cast
  try ring
theorem eZ3 (M : Bool) (env : ℕ → ℂ) : (cZ3 M).eval env = vZ3 M env := by
  simp only [cZ3, vZ3, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, eZ2 M env]
  try push_cast
  try ring
theorem eu4 (M : Bool) (env : ℕ → ℂ) : (cu4 M).eval env = vu4 M env := by
  simp only [cu4, vu4, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, eu2 M env]
  try push_cast
  try ring
theorem eu6 (M : Bool) (env : ℕ → ℂ) : (cu6 M).eval env = vu6 M env := by
  simp only [cu6, vu6, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, eu3 M env]
  try push_cast
  try ring
theorem eTs (M : Bool) (env : ℕ → ℂ) : (cTs M).eval env = vTs M env := by
  simp only [cTs, vTs, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, eT M env]
  try push_cast
  try ring
theorem er1 : (row c1 M 1).eval env = (vs3 M env) * (vT M env) - (vB2 M env) - (vu6 M env) * (env 1) * (ve3 M env) := by
  simp only [row, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, eB2 M env, ee3 M env, eT M env, es3 M env, eu6 M env]
  try push_cast
  try ring
theorem er2 : (row c1 M 2).eval env = (vP2 M env) * ((vB2 M env) - (vu4 M env) * (ve2 M env)) * (vBu M env) + (vB2 M env) := by
  simp only [row, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, eB2 M env, eP2 M env, ee2 M env, eBu M env, eu4 M env]
  try push_cast
  try ring
theorem er3 : (row c1 M 3).eval env = (vQ2 M env) * ((vT M env) * (vs2 M env) + (vaW M env)) * (vH M env) - (vB2 M env) * (vTW M env) := by
  simp only [row, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, eB2 M env, eQ2 M env, eT M env, eTW M env, eaW M env, eH M env, es2 M env]
  try push_cast
  try ring
theorem er4 : (row c1 M 4).eval env = (vZ2 M env) * (vuW M env) * ((vu4 M env) * ((vW M env) * (ve2 M env)) + (vT M env) * (vs2 M env)) - (vTW M env) := by
  simp only [row, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, eW M env, ee2 M env, eT M env, eTW M env, euW M env, es2 M env, eZ2 M env, eu4 M env]
  try push_cast
  try ring
theorem er5 : (row c1 M 5).eval env = (vQQ M env) + (vT2 M env) * (env 4) * (vP3 M env) * ((vu6 M env) * (ve2 M env) - (vB4 M env)) + (vB4 M env) * (env 4) * (env 5) * (vZ3 M env) * ((vT2 M env) * (vs2 M env) - (vu6 M env) * ((vW2 M env) * (ve2 M env))) := by
  simp only [row, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, eB4 M env, eW2 M env, eP3 M env, ee2 M env, eT2 M env, es2 M env, eQQ M env, eZ3 M env, eu6 M env]
  try push_cast
  try ring
theorem er0t : (row true M 0).eval env = (vu3 M env) * (vY2 M env) + 2 * (vX M env) * (vY M env) * ((env 1) * (vu3 M env) * (env 3)) + ((vql M env) - (vX2 M env) * (vc M env) + (vX2 M env) * ((env 1) * (env 1) * (vu3 M env))) * (vB2 M env) + 2 * (vX M env) * (vY M env) * ((vB2 M env) * (env 3)) + (vX2 M env) * (env 1) * (vB4 M env) := by
  show (.add (.add (.add (.add (.mul (cu3 M) (cY2 M)) (kz 2 0 (.mul (.mul (cX M) (cY M)) (.mul (.mul (.var 1) (cu3 M)) (.var 3))))) (.mul (.add (.sub (cql M) (.mul (cX2 M) (cc M))) (.mul (cX2 M) (.mul (.mul (.var 1) (.var 1)) (cu3 M)))) (cB2 M))) (kz 2 0 (.mul (.mul (cX M) (cY M)) (.mul (cB2 M) (.var 3))))) (.mul (.mul (cX2 M) (.var 1)) (cB4 M)) : CE).eval env = _
  simp only [ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, eu3 M env, eX M env, eY M env, eX2 M env, eY2 M env, ec M env, eql M env, eB2 M env, eB4 M env]
  try push_cast
  try ring
theorem er0f : (row false M 0).eval env = (vu3 M env) * (vX2 M env) + 2 * (vX2 M env) * ((env 1) * (vu3 M env) * (env 3)) + ((vql M env) - (vY2 M env) * (vc M env) + (vX2 M env) * ((env 1) * (env 1) * (vu3 M env))) * (vB2 M env) + 2 * (vX2 M env) * ((vB2 M env) * (env 3)) + (vX2 M env) * (env 1) * (vB4 M env) := by
  show (.add (.add (.add (.add (.mul (cu3 M) (cX2 M)) (kz 2 0 (.mul (cX2 M) (.mul (.mul (.var 1) (cu3 M)) (.var 3))))) (.mul (.add (.sub (cql M) (.mul (cY2 M) (cc M))) (.mul (cX2 M) (.mul (.mul (.var 1) (.var 1)) (cu3 M)))) (cB2 M))) (kz 2 0 (.mul (cX2 M) (.mul (cB2 M) (.var 3))))) (.mul (.mul (cX2 M) (.var 1)) (cB4 M)) : CE).eval env = _
  simp only [ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, eu3 M env, eX2 M env, eY2 M env, ec M env, eql M env, eB2 M env, eB4 M env]
  try push_cast
  try ring
theorem crd0_ev : (coord M 0).eval env = (env 4) := by
  simp only [coord, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var]
  try push_cast
  try ring
theorem crd1_ev : (coord M 1).eval env = (vTs M env) := by
  simp only [coord, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, eTs M env]
  try push_cast
  try ring
theorem crd2_ev : (coord M 2).eval env = (env 4) * (env 6) := by
  simp only [coord, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var]
  try push_cast
  try ring
theorem crd3_ev : (coord M 3).eval env = (vTs M env) * (env 7) := by
  simp only [coord, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, eTs M env]
  try push_cast
  try ring
theorem crd4_ev : (coord M 4).eval env = (env 4) * (vTs M env) * (env 8) := by
  simp only [coord, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, eTs M env]
  try push_cast
  try ring
theorem crd5_ev : (coord M 5).eval env = (vT M env) := by
  simp only [coord, ev_cz, ev_kz, ev_mD, ev_lD, ev_add, ev_sub, ev_mul, ev_var, eT M env]
  try push_cast
  try ring
end

/-! ## the algebra -/

theorem alg1 {x y d m l B E S P Q Z u2 u3 B2 e2 e3 T s2 s3 u6 : ℂ} (h_u2 : u2 = x * x) (h_u3 : u3 = u2 * x) (h_B2 : B2 = B * B) (h_e2 : e2 = E * E) (h_e3 : e3 = e2 * E) (h_s2 : s2 = S * S) (h_s3 : s3 = s2 * S) (h_u6 : u6 = u3 * u3) (hx : x ≠ 0) (hy : y ≠ 0) (hB : B ≠ 0) (hT0 : T ≠ 0) (r1 : s3 * T - B2 - u6 * y * e3 = 0) :
    (S) ^ 3 * (T / x ^ 2) - (B / x) ^ 2 - (x * y) * (x * E) ^ 3 = 0 := by
  have e0 : (S) ^ 3 * (T / x ^ 2) - (B / x) ^ 2 - (x * y) * (x * E) ^ 3 = 1 / (x ^ 2) * ((s3 * T - B2 - u6 * y * e3)) := by
    subst h_u6
    subst h_s3
    subst h_s2
    subst h_e3
    subst h_e2
    subst h_B2
    subst h_u3
    subst h_u2
    field_simp
    try ring
  rw [e0]
  simp only [r1, mul_zero, zero_mul, add_zero]

theorem alg2 {x y d m l B E S P Q Z u2 B2 P2 e2 Bu u4 : ℂ} (h_u2 : u2 = x * x) (h_B2 : B2 = B * B) (h_P2 : P2 = P * P) (h_e2 : e2 = E * E) (h_Bu : Bu = B2 - u2) (h_u4 : u4 = u2 * u2) (hx : x ≠ 0) (hy : y ≠ 0) (hB : B ≠ 0) (r2 : P2 * (B2 - u4 * e2) * Bu + B2 = 0) :
    (x * P) ^ 2 * ((B / x) ^ 2 - 1) * ((x * E) ^ 2 - (B / x) ^ 2) - (B / x) ^ 2 = 0 := by
  have e0 : (x * P) ^ 2 * ((B / x) ^ 2 - 1) * ((x * E) ^ 2 - (B / x) ^ 2) - (B / x) ^ 2 = -(1 / (x ^ 2)) * ((P2 * (B2 - u4 * e2) * Bu + B2)) := by
    subst h_u4
    subst h_Bu
    subst h_e2
    subst h_P2
    subst h_B2
    subst h_u2
    field_simp
    try ring
  rw [e0]
  simp only [r2, mul_zero, zero_mul, add_zero]

theorem alg3 {x y d m l B E S P Q Z u2 u3 W B2 Q2 uh T TW aW H s2 : ℂ} (h_u2 : u2 = x * x) (h_u3 : u3 = u2 * x) (h_B2 : B2 = B * B) (h_Q2 : Q2 = Q * Q) (h_uh : uh = u3 * y) (h_T : T = B2 + uh) (h_TW : TW = T * W) (h_aW : aW = B2 * W) (h_H : H = uh + B2 + aW) (h_s2 : s2 = S * S) (hx : x ≠ 0) (hy : y ≠ 0) (hB : B ≠ 0) (hT0 : T ≠ 0) (r3 : Q2 * (T * s2 + aW) * H - B2 * TW = 0) :
    (Q) ^ 2 * (W * (B / x) ^ 2 + (T / x ^ 2)) * ((T / x ^ 2) * (S) ^ 2 + W * (B / x) ^ 2) - W * (B / x) ^ 2 * (T / x ^ 2) = 0 := by
  have e0 : (Q) ^ 2 * (W * (B / x) ^ 2 + (T / x ^ 2)) * ((T / x ^ 2) * (S) ^ 2 + W * (B / x) ^ 2) - W * (B / x) ^ 2 * (T / x ^ 2) = 1 / (x ^ 4) * ((Q2 * (T * s2 + aW) * H - B2 * TW)) := by
    subst h_s2
    subst h_H
    subst h_aW
    subst h_TW
    subst h_T
    subst h_uh
    subst h_Q2
    subst h_B2
    subst h_u3
    subst h_u2
    field_simp
    try ring
  rw [e0]
  simp only [r3, mul_zero, zero_mul, add_zero]

theorem alg4 {x y d m l B E S P Q Z u2 W e2 T TW uW s2 Z2 u4 : ℂ} (h_u2 : u2 = x * x) (h_e2 : e2 = E * E) (h_TW : TW = T * W) (h_uW : uW = u2 * W + T) (h_s2 : s2 = S * S) (h_Z2 : Z2 = Z * Z) (h_u4 : u4 = u2 * u2) (hx : x ≠ 0) (hy : y ≠ 0) (hB : B ≠ 0) (hT0 : T ≠ 0) (r4 : Z2 * uW * (u4 * (W * e2) + T * s2) - TW = 0) :
    (x * Z) ^ 2 * (W + (T / x ^ 2)) * ((T / x ^ 2) * (S) ^ 2 + W * (x * E) ^ 2) - W * (T / x ^ 2) = 0 := by
  have e0 : (x * Z) ^ 2 * (W + (T / x ^ 2)) * ((T / x ^ 2) * (S) ^ 2 + W * (x * E) ^ 2) - W * (T / x ^ 2) = 1 / (x ^ 2) * ((Z2 * uW * (u4 * (W * e2) + T * s2) - TW)) := by
    subst h_u4
    subst h_Z2
    subst h_s2
    subst h_uW
    subst h_TW
    subst h_e2
    subst h_u2
    field_simp
    try ring
  rw [e0]
  simp only [r4, mul_zero, zero_mul, add_zero]

theorem alg5 {x y d m l B E S P Q Z u2 u3 W B2 B4 W2 Q2 Q3 P2 P3 e2 T T2 B4W s2 QQ Z2 Z3 u6 : ℂ} (h_u2 : u2 = x * x) (h_u3 : u3 = u2 * x) (h_B2 : B2 = B * B) (h_B4 : B4 = B2 * B2) (h_W2 : W2 = W * W) (h_Q2 : Q2 = Q * Q) (h_Q3 : Q3 = Q2 * Q) (h_P2 : P2 = P * P) (h_P3 : P3 = P2 * P) (h_e2 : e2 = E * E) (h_T2 : T2 = T * T) (h_B4W : B4W = B4 * W2) (h_s2 : s2 = S * S) (h_QQ : QQ = Q3 * S * (B4W - T2 * s2)) (h_Z2 : Z2 = Z * Z) (h_Z3 : Z3 = Z2 * Z) (h_u6 : u6 = u3 * u3) (hx : x ≠ 0) (hy : y ≠ 0) (hB : B ≠ 0) (hT0 : T ≠ 0) (r5 : QQ + T2 * E * P3 * (u6 * e2 - B4) + B4 * E * S * Z3 * (T2 * s2 - u6 * (W2 * e2)) = 0) :
    (x * P) ^ 3 * (T / x ^ 2) ^ 2 * ((x * E) * ((x * E) ^ 2 - (B / x) ^ 4)) - (Q) ^ 3 * ((S) * ((T / x ^ 2) ^ 2 * (S) ^ 2 - W ^ 2 * (B / x) ^ 4)) - (x * Z) ^ 3 * ((B / x) ^ 4 * ((x * E) * (S) * (W ^ 2 * (x * E) ^ 2 - (T / x ^ 2) ^ 2 * (S) ^ 2))) = 0 := by
  have e0 : (x * P) ^ 3 * (T / x ^ 2) ^ 2 * ((x * E) * ((x * E) ^ 2 - (B / x) ^ 4)) - (Q) ^ 3 * ((S) * ((T / x ^ 2) ^ 2 * (S) ^ 2 - W ^ 2 * (B / x) ^ 4)) - (x * Z) ^ 3 * ((B / x) ^ 4 * ((x * E) * (S) * (W ^ 2 * (x * E) ^ 2 - (T / x ^ 2) ^ 2 * (S) ^ 2))) = 1 / (x ^ 4) * ((QQ + T2 * E * P3 * (u6 * e2 - B4) + B4 * E * S * Z3 * (T2 * s2 - u6 * (W2 * e2)))) := by
    subst h_u6
    subst h_Z3
    subst h_Z2
    subst h_QQ
    subst h_s2
    subst h_B4W
    subst h_T2
    subst h_e2
    subst h_P3
    subst h_P2
    subst h_Q3
    subst h_Q2
    subst h_W2
    subst h_B4
    subst h_B2
    subst h_u3
    subst h_u2
    field_simp
    try ring
  rw [e0]
  simp only [r5, mul_zero, zero_mul, add_zero]

section
variable (c1 M : Bool) (env : ℕ → ℂ)

noncomputable def fa (M : Bool) (env : ℕ → ℂ) : ℂ := (env 3) / (env 0)
noncomputable def fr (M : Bool) (env : ℕ → ℂ) : ℂ := (env 0) * (env 1)
noncomputable def fN (M : Bool) (env : ℕ → ℂ) : ℂ := (vT M env) / (env 0) ^ 2
noncomputable def fe (M : Bool) (env : ℕ → ℂ) : ℂ := (env 0) * (env 4)
noncomputable def fs (M : Bool) (env : ℕ → ℂ) : ℂ := (env 5)
noncomputable def fp (M : Bool) (env : ℕ → ℂ) : ℂ := (env 0) * (env 6)
noncomputable def fq (M : Bool) (env : ℕ → ℂ) : ℂ := (env 7)
noncomputable def fz (M : Bool) (env : ℕ → ℂ) : ℂ := (env 0) * (env 8)

theorem fN_eq (h0 : env 0 ≠ 0) (h1 : env 1 ≠ 0) : fN M env = fa M env ^ 2 + fr M env := by
  simp only [fN, fa, fr, vu2, vu3, vmh, vlh, vW, vta, vX, vY, vX2, vY2, vc, vql, vB2, vB4, vW2, vQ2, vQ3, vP2, vP3, ve2, ve3, vuh, vT]
  field_simp
  try ring

/-- **a zero of the scaled rows gives the rows of one root** -/
theorem rowsK (h0 : env 0 ≠ 0) (h1 : env 1 ≠ 0) (hB : env 3 ≠ 0) (hT : vT M env ≠ 0) (hF : ∀ i < 6, (row c1 M i).eval env = 0) :
    Rows (fr M env) (vW M env) (fa M env) (fN M env) (fe M env) (fs M env) (fp M env) (fq M env) (fz M env) := by
  have r1 := hF 1 (by norm_num)
  rw [er1] at r1
  have r2 := hF 2 (by norm_num)
  rw [er2] at r2
  have r3 := hF 3 (by norm_num)
  rw [er3] at r3
  have r4 := hF 4 (by norm_num)
  rw [er4] at r4
  have r5 := hF 5 (by norm_num)
  rw [er5] at r5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact alg1 (x := env 0) (y := env 1) (d := env 2) (m := mV M env) (l := lV M env) (B := env 3) (E := env 4) (S := env 5) (P := env 6) (Q := env 7) (Z := env 8) (u2 := vu2 M env) (u3 := vu3 M env) (B2 := vB2 M env) (e2 := ve2 M env) (e3 := ve3 M env) (T := vT M env) (s2 := vs2 M env) (s3 := vs3 M env) (u6 := vu6 M env) rfl rfl rfl rfl rfl rfl rfl rfl h0 h1 hB hT r1
  · exact alg2 (x := env 0) (y := env 1) (d := env 2) (m := mV M env) (l := lV M env) (B := env 3) (E := env 4) (S := env 5) (P := env 6) (Q := env 7) (Z := env 8) (u2 := vu2 M env) (B2 := vB2 M env) (P2 := vP2 M env) (e2 := ve2 M env) (Bu := vBu M env) (u4 := vu4 M env) rfl rfl rfl rfl rfl rfl h0 h1 hB r2
  · exact alg3 (x := env 0) (y := env 1) (d := env 2) (m := mV M env) (l := lV M env) (B := env 3) (E := env 4) (S := env 5) (P := env 6) (Q := env 7) (Z := env 8) (u2 := vu2 M env) (u3 := vu3 M env) (W := vW M env) (B2 := vB2 M env) (Q2 := vQ2 M env) (uh := vuh M env) (T := vT M env) (TW := vTW M env) (aW := vaW M env) (H := vH M env) (s2 := vs2 M env) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl h0 h1 hB hT r3
  · exact alg4 (x := env 0) (y := env 1) (d := env 2) (m := mV M env) (l := lV M env) (B := env 3) (E := env 4) (S := env 5) (P := env 6) (Q := env 7) (Z := env 8) (u2 := vu2 M env) (W := vW M env) (e2 := ve2 M env) (T := vT M env) (TW := vTW M env) (uW := vuW M env) (s2 := vs2 M env) (Z2 := vZ2 M env) (u4 := vu4 M env) rfl rfl rfl rfl rfl rfl rfl h0 h1 hB hT r4
  · exact alg5 (x := env 0) (y := env 1) (d := env 2) (m := mV M env) (l := lV M env) (B := env 3) (E := env 4) (S := env 5) (P := env 6) (Q := env 7) (Z := env 8) (u2 := vu2 M env) (u3 := vu3 M env) (W := vW M env) (B2 := vB2 M env) (B4 := vB4 M env) (W2 := vW2 M env) (Q2 := vQ2 M env) (Q3 := vQ3 M env) (P2 := vP2 M env) (P3 := vP3 M env) (e2 := ve2 M env) (T := vT M env) (T2 := vT2 M env) (B4W := vB4W M env) (s2 := vs2 M env) (QQ := vQQ M env) (Z2 := vZ2 M env) (Z3 := vZ3 M env) (u6 := vu6 M env) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl h0 h1 hB hT r5
end

theorem algO1 {x y d m l B u2 u3 mh lh W ta X Y X2 Y2 c ql B2 B4 : ℂ} (h_u2 : u2 = x * x) (h_u3 : u3 = u2 * x) (h_mh : mh = m * y) (h_lh : lh = l * y) (h_W : W = 1 - mh) (h_ta : ta = 1 - lh) (h_X2 : X2 = X * X) (h_Y2 : Y2 = Y * Y) (h_c : c = m * (3 - 3 * mh + mh * mh)) (h_ql : ql = l * (2 * (2 - lh))) (h_B2 : B2 = B * B) (h_B4 : B4 = B2 * B2) (h_X : X = Complex.I * ta + 1) (h_Y : Y = 1 - Complex.I * ta) (hx : x ≠ 0) (hy : y ≠ 0) (hB : B ≠ 0) (r0 : u3 * Y2 + 2 * X * Y * (y * u3 * B) + (ql - X2 * c + X2 * (y * y * u3)) * B2 + 2 * X * Y * (B2 * B) + X2 * y * B4 = 0) :
    ((x * y) * (B / x) * X + Y) ^ 2 * ((B / x) ^ 2 + (x * y)) + W ^ 3 * (B / x) ^ 2 * X ^ 2 = 0 := by
  have e1 : X ^ 2 + Y ^ 2 - y * ql = 0 := by
    rw [h_X, h_Y, h_ql, h_ta, h_lh]
    linear_combination (2 * (1 - l * y) ^ 2) * Complex.I_sq
  have e0 : ((x * y) * (B / x) * X + Y) ^ 2 * ((B / x) ^ 2 + (x * y)) + W ^ 3 * (B / x) ^ 2 * X ^ 2 = y / (x ^ 2) * (u3 * Y2 + 2 * X * Y * (y * u3 * B) + (ql - X2 * c + X2 * (y * y * u3)) * B2 + 2 * X * Y * (B2 * B) + X2 * y * B4) + (B / x) ^ 2 * (X ^ 2 + Y ^ 2 - y * ql) := by
    clear h_X h_Y e1 r0
    subst h_B4
    subst h_B2
    subst h_ql
    subst h_c
    subst h_Y2
    subst h_X2
    subst h_ta
    subst h_W
    subst h_lh
    subst h_mh
    subst h_u3
    subst h_u2
    field_simp
    try ring
  rw [e0, r0, e1, mul_zero, mul_zero, add_zero]

theorem algO2 {x y d m l B u2 u3 mh lh W ta X Y X2 Y2 c ql B2 B4 : ℂ} (h_u2 : u2 = x * x) (h_u3 : u3 = u2 * x) (h_mh : mh = m * y) (h_lh : lh = l * y) (h_W : W = 1 - mh) (h_ta : ta = 1 - lh) (h_X2 : X2 = X * X) (h_Y2 : Y2 = Y * Y) (h_c : c = m * (3 - 3 * mh + mh * mh)) (h_ql : ql = l * (2 * (2 - lh))) (h_B2 : B2 = B * B) (h_B4 : B4 = B2 * B2) (h_X : X = Complex.I * ta + 1) (h_Y : Y = 1 - Complex.I * ta) (hx : x ≠ 0) (hy : y ≠ 0) (hB : B ≠ 0) (r0 : u3 * X2 + 2 * X2 * (y * u3 * B) + (ql - Y2 * c + X2 * (y * y * u3)) * B2 + 2 * X2 * (B2 * B) + X2 * y * B4 = 0) :
    (X * (1 + (x * y) * (B / x))) ^ 2 * ((B / x) ^ 2 + (x * y)) + W ^ 3 * (B / x) ^ 2 * Y ^ 2 = 0 := by
  have e1 : X ^ 2 + Y ^ 2 - y * ql = 0 := by
    rw [h_X, h_Y, h_ql, h_ta, h_lh]
    linear_combination (2 * (1 - l * y) ^ 2) * Complex.I_sq
  have e0 : (X * (1 + (x * y) * (B / x))) ^ 2 * ((B / x) ^ 2 + (x * y)) + W ^ 3 * (B / x) ^ 2 * Y ^ 2 = y / (x ^ 2) * (u3 * X2 + 2 * X2 * (y * u3 * B) + (ql - Y2 * c + X2 * (y * y * u3)) * B2 + 2 * X2 * (B2 * B) + X2 * y * B4) + (B / x) ^ 2 * (X ^ 2 + Y ^ 2 - y * ql) := by
    clear h_X h_Y e1 r0
    subst h_B4
    subst h_B2
    subst h_ql
    subst h_c
    subst h_Y2
    subst h_X2
    subst h_ta
    subst h_W
    subst h_lh
    subst h_mh
    subst h_u3
    subst h_u2
    field_simp
    try ring
  rw [e0, r0, e1, mul_zero, mul_zero, add_zero]

/-- exponents of `al = U^(1/30)`, `be = H^(1/90)` in the two parameters and in the scales of the five coordinates -/
def ke : KE := ⟨(30, 0), (0, 90), (30, 0), (-60, 0), (60, 0), (-60, 0), (0, 0)⟩
def oe : ℤ × ℤ := (-30, 0)

/-- **a zero of the scaled rows at a point: the root of the kit behind it** -/
theorem sound (c1 M : Bool) {ρ2 ρ3 τ : ℝ} (hD : Dom M ρ2 ρ3 τ) (env : ℕ → ℂ) (e0 : env 0 = ((parF M ke.p0 ρ2 ρ3 τ : ℝ) : ℂ)) (e1 : env 1 = ((parF M ke.p1 ρ2 ρ3 τ : ℝ) : ℂ))
    (e2 : env 2 = ((Do M ρ2 ρ3 τ : ℝ) : ℂ)) (hB : env 3 ≠ 0) (hF : ∀ i < 6, rget (ceval env (prog c1 M)) ((out c1 M).getD i 0) = 0) :
    SoundAt c1 M ke oe (cprog M) (cout M) env ρ2 ρ3 τ (fa M env) (fe M env) (fs M env) (fp M env) (fq M env) (fz M env) := by
  have h0 : env 0 ≠ 0 := by rw [e0]; exact Complex.ofReal_ne_zero.mpr (parF_pos hD _).ne'
  have h1 : env 1 ≠ 0 := by rw [e1]; exact Complex.ofReal_ne_zero.mpr (parF_pos hD _).ne'
  have hF' : ∀ i < 6, (row c1 M i).eval env = 0 := fun i hi => by
    rw [← rows_of_srun (prog c1 M) (out c1 M) (row c1 M) 6 (okP c1 M) (treeP c1 M) env i hi]; exact hF i hi
  have hU : env 0 ^ 1 * env 1 ^ 0 = ((Uo M ρ2 ρ3 τ : ℝ) : ℂ) := by
    rw [e0, e1, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, par_nat hD ke.p0 ke.p1 (30, 0) 1 0 (by decide), par_U hD]
  have hH : env 0 ^ 0 * env 1 ^ 1 = ((Ho M ρ2 ρ3 τ : ℝ) : ℂ) := by
    rw [e0, e1, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, par_nat hD ke.p0 ke.p1 (0, 90) 0 1 (by decide), par_H hD]
  have hh : env 1 = ((Ho M ρ2 ρ3 τ : ℝ) : ℂ) := by
    rw [← hH]
    ring
  have hr : fr M env = ((1 / ρ2 : ℝ) : ℂ) := by
    have : fr M env = (env 0 ^ 1 * env 1 ^ 0) * (env 0 ^ 0 * env 1 ^ 1) := by simp only [fr]; ring
    rw [this, hU, hH, ← Complex.ofReal_mul, (UH_pos hD).2.2]
  have hW : vW M env = 1 + ((1 / ρ2 : ℝ) : ℂ) * ((ρ3 - ρ2 : ℝ) : ℂ) := by
    simp only [vW, vmh]; rw [hh]; exact W_of hD e2
  have hta : vta M env = (τ : ℂ) := by
    simp only [vta, vlh]; rw [hh]; exact tau_of hD e2
  have hX : vX M env = Xt τ := by simp only [vX]; rw [hta]; unfold Xt; ring
  have hY : vY M env = Yt τ := by simp only [vY]; rw [hta]; unfold Yt; ring
  have hG : OutEq (clB c1) τ ((1 / ρ2 : ℝ) : ℂ) (1 + ((1 / ρ2 : ℝ) : ℂ) * ((ρ3 - ρ2 : ℝ) : ℂ)) (fa M env) := by
    rw [← hW, ← hr]; have r0 := hF' 0 (by norm_num)
    cases c1
    · rw [er0f] at r0; show (Xt τ * (1 + _ * _)) ^ 2 * (_ ^ 2 + _) + _ ^ 3 * _ ^ 2 * Yt τ ^ 2 = 0; rw [← hX, ← hY]
      exact algO2 (x := env 0) (y := env 1) (d := env 2) (m := mV M env) (l := lV M env) (B := env 3) (u2 := vu2 M env) (u3 := vu3 M env) (mh := vmh M env) (lh := vlh M env) (W := vW M env) (ta := vta M env) (X := vX M env) (Y := vY M env) (X2 := vX2 M env) (Y2 := vY2 M env) (c := vc M env) (ql := vql M env) (B2 := vB2 M env) (B4 := vB4 M env) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl h0 h1 hB r0
    · rw [er0t] at r0; show (_ * _ * Xt τ + Yt τ) ^ 2 * (_ ^ 2 + _) + _ ^ 3 * _ ^ 2 * Xt τ ^ 2 = 0; rw [← hX, ← hY]
      exact algO1 (x := env 0) (y := env 1) (d := env 2) (m := mV M env) (l := lV M env) (B := env 3) (u2 := vu2 M env) (u3 := vu3 M env) (mh := vmh M env) (lh := vlh M env) (W := vW M env) (ta := vta M env) (X := vX M env) (Y := vY M env) (X2 := vX2 M env) (Y2 := vY2 M env) (c := vc M env) (ql := vql M env) (B2 := vB2 M env) (B4 := vB4 M env) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl h0 h1 hB r0
  have hr0 : ((1 / ρ2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (one_div_pos.mpr hD.1).ne'
  have hW0 : 1 + ((1 / ρ2 : ℝ) : ℂ) * ((ρ3 - ρ2 : ℝ) : ℂ) ≠ 0 := by
    have : 1 + ((1 / ρ2 : ℝ) : ℂ) * ((ρ3 - ρ2 : ℝ) : ℂ) = ((ρ3 / ρ2 : ℝ) : ℂ) := by
      have h2 := hD.1.ne'; rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add]; congr 1; field_simp; ring
    rw [this]; exact Complex.ofReal_ne_zero.mpr (div_pos hD.2.1 hD.1).ne'
  have hN := fN_eq M env h0 h1
  have hN0 := (outer_neC hr0 hW0 hG).2
  rw [← hr, ← hN] at hN0
  have hT : vT M env ≠ 0 := by intro h; apply hN0; simp only [fN]; rw [h]; simp
  have K := rowsK c1 M env h0 h1 hB hT hF'
  rw [hN, hr, hW] at K
  have sc : ∀ (g : ℤ × ℤ) (i j : ℤ), i • ke.p0 + j • ke.p1 = g → ((parF M g ρ2 ρ3 τ : ℝ) : ℂ) = env 0 ^ i * env 1 ^ j := fun g i j h => by
    rw [e0, e1, par_zpow hD ke.p0 ke.p1 g i j h]; push_cast; rfl
  refine ⟨K, hG, ?_, ?_⟩
  · rw [sc oe (-1) (0) (by decide)]; simp only [fa, vu2, vu3, vmh, vlh, vW, vta, vX, vY, vX2, vY2, vc, vql, vB2, vB4, vW2, vQ2, vQ3, vP2, vP3, ve2, ve3, vuh, vT]; field_simp
  · intro j
    rw [← hr, ← hN, rows_of_srun (cprog M) (cout M) (coord M) 6 (okQ M) (treeQ M) env j.val (by omega)]
    fin_cases j
    · show fe M env = (coord M 0).eval env * ((parF M ke.s0 ρ2 ρ3 τ : ℝ) : ℂ)
      rw [crd0_ev, sc ke.s0 (1) (0) (by decide)]; simp only [fa, fr, fN, fe, fs, fp, fq, fz, fa]; field_simp
      try ring
    · show fN M env * fs M env = (coord M 1).eval env * ((parF M ke.s1 ρ2 ρ3 τ : ℝ) : ℂ)
      rw [crd1_ev, sc ke.s1 (-2) (0) (by decide)]; simp only [fa, fr, fN, fe, fs, fp, fq, fz, vTs]; field_simp
      try ring
    · show fe M env * fp M env = (coord M 2).eval env * ((parF M ke.s2 ρ2 ρ3 τ : ℝ) : ℂ)
      rw [crd2_ev, sc ke.s2 (2) (0) (by decide)]; simp only [fa, fr, fN, fe, fs, fp, fq, fz, fa]; field_simp
      try ring
    · show fN M env * fs M env * fq M env = (coord M 3).eval env * ((parF M ke.s3 ρ2 ρ3 τ : ℝ) : ℂ)
      rw [crd3_ev, sc ke.s3 (-2) (0) (by decide)]; simp only [fa, fr, fN, fe, fs, fp, fq, fz, vTs]; field_simp
      try ring
    · show fe M env * (fN M env * fs M env) * fz M env = (coord M 4).eval env * ((parF M ke.s4 ρ2 ρ3 τ : ℝ) : ℂ)
      rw [crd4_ev, sc ke.s4 (0) (0) (by decide)]; simp only [fa, fr, fN, fe, fs, fp, fq, fz, vTs]; field_simp
      try ring

/-- the kind as one datum -/
noncomputable def kd : KData := ⟨prog, out, cprog, cout, okP, okQ, ke, false, fa, fe, fs, fp, fq, fz, fun c1 M _ _ _ hD env e0 e1 e2 hB hF => sound c1 M hD env e0 e1 e2 hB hF⟩

end FAR.KC1

#print axioms FAR.KC1.sound
#print axioms FAR.KC1.treeP
#print axioms FAR.KC1.rowsK

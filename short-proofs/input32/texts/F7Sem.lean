import F7Prog
import PTMSemSym_v1
import PTMSem_v1
import Mathlib
noncomputable section

set_option autoImplicit false

/-!
# F7Sem.lean: what the programs of `F7Prog.lean` compute (written by a program)

`one` is the whole number with `(one : ℂ) = 2 ^ SC`. The fibre point is `z = (W2, W3, v02, v12, v03, v13, v23)`, the pins
are `pnv x y = [x, y, i x, i y, i - x, -i - x, i - y, -i - y]`.
* `E7 x y z`: the seven equations of the kite, written out.
* `sem_F7P`: the outputs of `F7P` are `E7 x y z i`, twice that for `i = 5, 6`.
* `sem_KP`, `sem_D01P`: the outputs of the exclusion programs and of `D01P`.
-/

namespace F7W

open PTM Complex

/-- `i B`, `d0`, `d1`, `N` of the kite -/
noncomputable def iBv (x y : ℂ) (z : Fin 7 → ℂ) : ℂ := I * (y * z 0 - x * z 1)
noncomputable def d0v (x y : ℂ) (z : Fin 7 → ℂ) : ℂ := (z 0 - z 1 - x + y - iBv x y z) / 2
noncomputable def d1v (x y : ℂ) (z : Fin 7 → ℂ) : ℂ := (z 0 - z 1 - x + y + iBv x y z) / 2
noncomputable def Nv (x y : ℂ) (z : Fin 7 → ℂ) : ℂ := d1v x y z * z 2 ^ 3 - d0v x y z * z 3 ^ 3

/-- the seven equations -/
noncomputable def E7 (x y : ℂ) (z : Fin 7 → ℂ) (i : ℕ) : ℂ :=
  match i with
  | 0 => z 2 ^ 2 * ((I - x) * (I - z 0)) + 4
  | 1 => z 3 ^ 2 * ((-I - x) * (-I - z 0)) + 4
  | 2 => z 4 ^ 2 * ((I - y) * (I - z 1)) + 4
  | 3 => z 5 ^ 2 * ((-I - y) * (-I - z 1)) + 4
  | 4 => z 6 ^ 2 * ((x - y) * (z 0 - z 1)) + 4
  | 5 => d1v x y z * (z 2 ^ 3 - z 4 ^ 3) - d0v x y z * (z 3 ^ 3 - z 5 ^ 3)
  | 6 => iBv x y z * (z 2 ^ 3 * z 5 ^ 3 - z 6 ^ 3) - Nv x y z * (z 2 ^ 3 + z 5 ^ 3 - z 6 ^ 3 - 1)
  | _ => 0

/-- the values of the pins -/
noncomputable def pnv (x y : ℂ) : List ℂ := [x, y, I * x, I * y, I - x, -I - x, I - y, -I - y]

section

variable {SC : ℕ} {one : ℤ}

theorem cI (h : (one : ℂ) = 2 ^ SC) : (((0 : ℤ) : ℂ) + (one : ℂ) * I) / 2 ^ SC = I := by
  have h2 : (2 : ℂ) ^ SC ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [h, Int.cast_zero, zero_add, mul_comm, mul_div_assoc, div_self h2, mul_one]

theorem cmI (h : (one : ℂ) = 2 ^ SC) : (((0 : ℤ) : ℂ) + ((PT.ineg one : ℤ) : ℂ) * I) / 2 ^ SC = -I := by
  have h2 : (2 : ℂ) ^ SC ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [ineg_eq, Int.cast_neg, h, Int.cast_zero, zero_add, neg_mul, neg_div, mul_comm, mul_div_assoc,
    div_self h2, mul_one]

theorem c1 (h : (one : ℂ) = 2 ^ SC) : ((one : ℂ) + ((0 : ℤ) : ℂ) * I) / 2 ^ SC = 1 := by
  have h2 : (2 : ℂ) ^ SC ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [h, Int.cast_zero, zero_mul, add_zero, div_self h2]

theorem c4 (h : (one : ℂ) = 2 ^ SC) : (((PT.imul 4 one : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * I) / 2 ^ SC = 4 := by
  have h2 : (2 : ℂ) ^ SC ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [imul_eq, Int.cast_mul, h, Int.cast_zero, zero_mul, add_zero, mul_div_assoc, div_self h2, mul_one]
  norm_num

theorem pnv0 (x y : ℂ) : (pnv x y).getD 0 0 = x := rfl
theorem pnv1 (x y : ℂ) : (pnv x y).getD 1 0 = y := rfl
theorem pnv2 (x y : ℂ) : (pnv x y).getD 2 0 = I * x := rfl
theorem pnv3 (x y : ℂ) : (pnv x y).getD 3 0 = I * y := rfl
theorem pnv4 (x y : ℂ) : (pnv x y).getD 4 0 = I - x := rfl
theorem pnv5 (x y : ℂ) : (pnv x y).getD 5 0 = -I - x := rfl
theorem pnv6 (x y : ℂ) : (pnv x y).getD 6 0 = I - y := rfl
theorem pnv7 (x y : ℂ) : (pnv x y).getD 7 0 = -I - y := rfl
theorem fz0 (z : Fin 7 → ℂ) : (List.ofFn z).getD 0 0 = z 0 := by simp [List.ofFn_succ]
theorem fz1 (z : Fin 7 → ℂ) : (List.ofFn z).getD 1 0 = z 1 := by simp [List.ofFn_succ]
theorem fz2 (z : Fin 7 → ℂ) : (List.ofFn z).getD 2 0 = z 2 := by simp [List.ofFn_succ]
theorem fz3 (z : Fin 7 → ℂ) : (List.ofFn z).getD 3 0 = z 3 := by simp [List.ofFn_succ]
theorem fz4 (z : Fin 7 → ℂ) : (List.ofFn z).getD 4 0 = z 4 := by simp [List.ofFn_succ]
theorem fz5 (z : Fin 7 → ℂ) : (List.ofFn z).getD 5 0 = z 5 := by simp [List.ofFn_succ]
theorem fz6 (z : Fin 7 → ℂ) : (List.ofFn z).getD 6 0 = z 6 := by simp [List.ofFn_succ]

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

theorem sem_F0 (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (x y : ℂ) (z : Fin 7 → ℂ) :
    semAt SC b (List.ofFn z) (pnv x y) (F7P one) 42 = E7 x y z 0 := by
  have _ := h
  rw [semAt_eq_eval, show symAt (F7P one) 42 = (.add (.cst (PT.imul 4 one) 0) (.mul (.mul (.fv 2) (.fv 2)) (.mul (.pv 4) (.sub (.cst 0 one) (.fv 0))))) from rfl]
  simp only [SE.eval, cI h, cmI h, c1 h, c4 h, pnv0, pnv1, pnv2, pnv3, pnv4, pnv5, pnv6, pnv7, fz0, fz1, fz2, fz3, fz4, fz5, fz6]
  try simp only [E7, iBv, d0v, d1v, Nv]
  first | ring | (push_cast; ring)

theorem sem_F1 (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (x y : ℂ) (z : Fin 7 → ℂ) :
    semAt SC b (List.ofFn z) (pnv x y) (F7P one) 44 = E7 x y z 1 := by
  have _ := h
  rw [semAt_eq_eval, show symAt (F7P one) 44 = (.add (.cst (PT.imul 4 one) 0) (.mul (.mul (.fv 3) (.fv 3)) (.mul (.pv 5) (.sub (.cst 0 (PT.ineg one)) (.fv 0))))) from rfl]
  simp only [SE.eval, cI h, cmI h, c1 h, c4 h, pnv0, pnv1, pnv2, pnv3, pnv4, pnv5, pnv6, pnv7, fz0, fz1, fz2, fz3, fz4, fz5, fz6]
  try simp only [E7, iBv, d0v, d1v, Nv]
  first | ring | (push_cast; ring)

theorem sem_F2 (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (x y : ℂ) (z : Fin 7 → ℂ) :
    semAt SC b (List.ofFn z) (pnv x y) (F7P one) 46 = E7 x y z 2 := by
  have _ := h
  rw [semAt_eq_eval, show symAt (F7P one) 46 = (.add (.cst (PT.imul 4 one) 0) (.mul (.mul (.fv 4) (.fv 4)) (.mul (.pv 6) (.sub (.cst 0 one) (.fv 1))))) from rfl]
  simp only [SE.eval, cI h, cmI h, c1 h, c4 h, pnv0, pnv1, pnv2, pnv3, pnv4, pnv5, pnv6, pnv7, fz0, fz1, fz2, fz3, fz4, fz5, fz6]
  try simp only [E7, iBv, d0v, d1v, Nv]
  first | ring | (push_cast; ring)

theorem sem_F3 (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (x y : ℂ) (z : Fin 7 → ℂ) :
    semAt SC b (List.ofFn z) (pnv x y) (F7P one) 48 = E7 x y z 3 := by
  have _ := h
  rw [semAt_eq_eval, show symAt (F7P one) 48 = (.add (.cst (PT.imul 4 one) 0) (.mul (.mul (.fv 5) (.fv 5)) (.mul (.pv 7) (.sub (.cst 0 (PT.ineg one)) (.fv 1))))) from rfl]
  simp only [SE.eval, cI h, cmI h, c1 h, c4 h, pnv0, pnv1, pnv2, pnv3, pnv4, pnv5, pnv6, pnv7, fz0, fz1, fz2, fz3, fz4, fz5, fz6]
  try simp only [E7, iBv, d0v, d1v, Nv]
  first | ring | (push_cast; ring)

theorem sem_F4 (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (x y : ℂ) (z : Fin 7 → ℂ) :
    semAt SC b (List.ofFn z) (pnv x y) (F7P one) 50 = E7 x y z 4 := by
  have _ := h
  rw [semAt_eq_eval, show symAt (F7P one) 50 = (.add (.cst (PT.imul 4 one) 0) (.mul (.mul (.fv 6) (.fv 6)) (.mul (.sub (.fv 0) (.fv 1)) (.sub (.pv 0) (.pv 1))))) from rfl]
  simp only [SE.eval, cI h, cmI h, c1 h, c4 h, pnv0, pnv1, pnv2, pnv3, pnv4, pnv5, pnv6, pnv7, fz0, fz1, fz2, fz3, fz4, fz5, fz6]
  try simp only [E7, iBv, d0v, d1v, Nv]
  first | ring | (push_cast; ring)

theorem sem_F5 (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (x y : ℂ) (z : Fin 7 → ℂ) :
    semAt SC b (List.ofFn z) (pnv x y) (F7P one) 60 = 2 * E7 x y z 5 := by
  have _ := h
  rw [semAt_eq_eval, show symAt (F7P one) 60 = (.sub (.mul (.add (.sub (.mul (.fv 0) (.pv 3)) (.mul (.fv 1) (.pv 2))) (.sub (.sub (.fv 0) (.fv 1)) (.sub (.pv 0) (.pv 1)))) (.sub (.mul (.fv 2) (.mul (.fv 2) (.fv 2))) (.mul (.fv 4) (.mul (.fv 4) (.fv 4))))) (.mul (.sub (.sub (.sub (.fv 0) (.fv 1)) (.sub (.pv 0) (.pv 1))) (.sub (.mul (.fv 0) (.pv 3)) (.mul (.fv 1) (.pv 2)))) (.sub (.mul (.fv 3) (.mul (.fv 3) (.fv 3))) (.mul (.fv 5) (.mul (.fv 5) (.fv 5)))))) from rfl]
  simp only [SE.eval, cI h, cmI h, c1 h, c4 h, pnv0, pnv1, pnv2, pnv3, pnv4, pnv5, pnv6, pnv7, fz0, fz1, fz2, fz3, fz4, fz5, fz6]
  try simp only [E7, iBv, d0v, d1v, Nv]
  first | ring | (push_cast; ring)

theorem sem_F6 (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (x y : ℂ) (z : Fin 7 → ℂ) :
    semAt SC b (List.ofFn z) (pnv x y) (F7P one) 72 = 2 * E7 x y z 6 := by
  have _ := h
  rw [semAt_eq_eval, show symAt (F7P one) 72 = (.sub (.mul (.smul 2 (.sub (.mul (.fv 0) (.pv 3)) (.mul (.fv 1) (.pv 2)))) (.sub (.mul (.mul (.fv 2) (.mul (.fv 2) (.fv 2))) (.mul (.fv 5) (.mul (.fv 5) (.fv 5)))) (.mul (.fv 6) (.mul (.fv 6) (.fv 6))))) (.mul (.sub (.mul (.add (.sub (.mul (.fv 0) (.pv 3)) (.mul (.fv 1) (.pv 2))) (.sub (.sub (.fv 0) (.fv 1)) (.sub (.pv 0) (.pv 1)))) (.mul (.fv 2) (.mul (.fv 2) (.fv 2)))) (.mul (.sub (.sub (.sub (.fv 0) (.fv 1)) (.sub (.pv 0) (.pv 1))) (.sub (.mul (.fv 0) (.pv 3)) (.mul (.fv 1) (.pv 2)))) (.mul (.fv 3) (.mul (.fv 3) (.fv 3))))) (.sub (.sub (.add (.mul (.fv 2) (.mul (.fv 2) (.fv 2))) (.mul (.fv 5) (.mul (.fv 5) (.fv 5)))) (.mul (.fv 6) (.mul (.fv 6) (.fv 6)))) (.cst one 0)))) from rfl]
  simp only [SE.eval, cI h, cmI h, c1 h, c4 h, pnv0, pnv1, pnv2, pnv3, pnv4, pnv5, pnv6, pnv7, fz0, fz1, fz2, fz3, fz4, fz5, fz6]
  try simp only [E7, iBv, d0v, d1v, Nv]
  first | ring | (push_cast; ring)

/-- the outputs of `F7P` are the seven equations -/
theorem sem_F7P (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (x y : ℂ) (z : Fin 7 → ℂ) (i : ℕ) (hi : i < 7) :
    semAt SC b (List.ofFn z) (pnv x y) (F7P one) (F7O.getD i 0) = (if i < 5 then 1 else 2) * E7 x y z i := by
  interval_cases i
  · rw [ite_eq_left (by norm_num), one_mul]; exact sem_F0 h b x y z
  · rw [ite_eq_left (by norm_num), one_mul]; exact sem_F1 h b x y z
  · rw [ite_eq_left (by norm_num), one_mul]; exact sem_F2 h b x y z
  · rw [ite_eq_left (by norm_num), one_mul]; exact sem_F3 h b x y z
  · rw [ite_eq_left (by norm_num), one_mul]; exact sem_F4 h b x y z
  · rw [ite_eq_right (by norm_num)]; exact sem_F5 h b x y z
  · rw [ite_eq_right (by norm_num)]; exact sem_F6 h b x y z

theorem sem_K00n (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (x y : ℂ) (z : Fin 7 → ℂ) :
    semAt SC b (List.ofFn z) (pnv x y) (K00P one) 29 = 2 * ((z 1 - y) * (iBv x y z - Nv x y z)) := by
  have _ := h
  rw [semAt_eq_eval, show symAt (K00P one) 29 = (.mul (.sub (.smul 2 (.sub (.mul (.fv 0) (.pv 3)) (.mul (.fv 1) (.pv 2)))) (.sub (.mul (.add (.sub (.mul (.fv 0) (.pv 3)) (.mul (.fv 1) (.pv 2))) (.sub (.sub (.fv 0) (.fv 1)) (.sub (.pv 0) (.pv 1)))) (.mul (.fv 2) (.mul (.fv 2) (.fv 2)))) (.mul (.sub (.sub (.sub (.fv 0) (.fv 1)) (.sub (.pv 0) (.pv 1))) (.sub (.mul (.fv 0) (.pv 3)) (.mul (.fv 1) (.pv 2)))) (.mul (.fv 3) (.mul (.fv 3) (.fv 3)))))) (.sub (.fv 1) (.pv 1))) from rfl]
  simp only [SE.eval, cI h, cmI h, c1 h, c4 h, pnv0, pnv1, pnv2, pnv3, pnv4, pnv5, pnv6, pnv7, fz0, fz1, fz2, fz3, fz4, fz5, fz6]
  try simp only [E7, iBv, d0v, d1v, Nv]
  first | ring | (push_cast; ring)

theorem sem_K00e (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (x y : ℂ) (z : Fin 7 → ℂ) :
    semAt SC b (List.ofFn z) (pnv x y) (K00P one) 27 = 4 * (d1v x y z * (iBv x y z * z 2 ^ 3 - Nv x y z)) := by
  have _ := h
  rw [semAt_eq_eval, show symAt (K00P one) 27 = (.mul (.add (.sub (.mul (.fv 0) (.pv 3)) (.mul (.fv 1) (.pv 2))) (.sub (.sub (.fv 0) (.fv 1)) (.sub (.pv 0) (.pv 1)))) (.sub (.mul (.mul (.fv 2) (.mul (.fv 2) (.fv 2))) (.smul 2 (.sub (.mul (.fv 0) (.pv 3)) (.mul (.fv 1) (.pv 2))))) (.sub (.mul (.add (.sub (.mul (.fv 0) (.pv 3)) (.mul (.fv 1) (.pv 2))) (.sub (.sub (.fv 0) (.fv 1)) (.sub (.pv 0) (.pv 1)))) (.mul (.fv 2) (.mul (.fv 2) (.fv 2)))) (.mul (.sub (.sub (.sub (.fv 0) (.fv 1)) (.sub (.pv 0) (.pv 1))) (.sub (.mul (.fv 0) (.pv 3)) (.mul (.fv 1) (.pv 2)))) (.mul (.fv 3) (.mul (.fv 3) (.fv 3))))))) from rfl]
  simp only [SE.eval, cI h, cmI h, c1 h, c4 h, pnv0, pnv1, pnv2, pnv3, pnv4, pnv5, pnv6, pnv7, fz0, fz1, fz2, fz3, fz4, fz5, fz6]
  try simp only [E7, iBv, d0v, d1v, Nv]
  first | ring | (push_cast; ring)

theorem sem_K01n (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (x y : ℂ) (z : Fin 7 → ℂ) :
    semAt SC b (List.ofFn z) (pnv x y) (K01P one) 32 = 2 * ((x - z 0) * (iBv x y z - Nv x y z)) := by
  have _ := h
  rw [semAt_eq_eval, show symAt (K01P one) 32 = (.mul (.sub (.smul 2 (.sub (.mul (.fv 0) (.pv 3)) (.mul (.fv 1) (.pv 2)))) (.sub (.mul (.add (.sub (.mul (.fv 0) (.pv 3)) (.mul (.fv 1) (.pv 2))) (.sub (.sub (.fv 0) (.fv 1)) (.sub (.pv 0) (.pv 1)))) (.mul (.fv 2) (.mul (.fv 2) (.fv 2)))) (.mul (.sub (.sub (.sub (.fv 0) (.fv 1)) (.sub (.pv 0) (.pv 1))) (.sub (.mul (.fv 0) (.pv 3)) (.mul (.fv 1) (.pv 2)))) (.mul (.fv 3) (.mul (.fv 3) (.fv 3)))))) (.sub (.pv 0) (.fv 0))) from rfl]
  simp only [SE.eval, cI h, cmI h, c1 h, c4 h, pnv0, pnv1, pnv2, pnv3, pnv4, pnv5, pnv6, pnv7, fz0, fz1, fz2, fz3, fz4, fz5, fz6]
  try simp only [E7, iBv, d0v, d1v, Nv]
  first | ring | (push_cast; ring)

theorem sem_K01e (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (x y : ℂ) (z : Fin 7 → ℂ) :
    semAt SC b (List.ofFn z) (pnv x y) (K01P one) 30 = 4 * (d1v x y z * (iBv x y z * z 4 ^ 3 - Nv x y z)) := by
  have _ := h
  rw [semAt_eq_eval, show symAt (K01P one) 30 = (.mul (.add (.sub (.mul (.fv 0) (.pv 3)) (.mul (.fv 1) (.pv 2))) (.sub (.sub (.fv 0) (.fv 1)) (.sub (.pv 0) (.pv 1)))) (.sub (.mul (.mul (.fv 4) (.mul (.fv 4) (.fv 4))) (.smul 2 (.sub (.mul (.fv 0) (.pv 3)) (.mul (.fv 1) (.pv 2))))) (.sub (.mul (.add (.sub (.mul (.fv 0) (.pv 3)) (.mul (.fv 1) (.pv 2))) (.sub (.sub (.fv 0) (.fv 1)) (.sub (.pv 0) (.pv 1)))) (.mul (.fv 2) (.mul (.fv 2) (.fv 2)))) (.mul (.sub (.sub (.sub (.fv 0) (.fv 1)) (.sub (.pv 0) (.pv 1))) (.sub (.mul (.fv 0) (.pv 3)) (.mul (.fv 1) (.pv 2)))) (.mul (.fv 3) (.mul (.fv 3) (.fv 3))))))) from rfl]
  simp only [SE.eval, cI h, cmI h, c1 h, c4 h, pnv0, pnv1, pnv2, pnv3, pnv4, pnv5, pnv6, pnv7, fz0, fz1, fz2, fz3, fz4, fz5, fz6]
  try simp only [E7, iBv, d0v, d1v, Nv]
  first | ring | (push_cast; ring)

theorem sem_K02n (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (x y : ℂ) (z : Fin 7 → ℂ) :
    semAt SC b (List.ofFn z) (pnv x y) (K02P one) 35 = x * (4 * (d1v x y z * (iBv x y z * z 4 ^ 3 - Nv x y z))) - (2 * ((x - z 0) * (iBv x y z - Nv x y z))) * (y - x) := by
  have _ := h
  rw [semAt_eq_eval, show symAt (K02P one) 35 = (.add (.mul (.pv 0) (.mul (.add (.sub (.mul (.fv 0) (.pv 3)) (.mul (.fv 1) (.pv 2))) (.sub (.sub (.fv 0) (.fv 1)) (.sub (.pv 0) (.pv 1)))) (.sub (.mul (.mul (.fv 4) (.mul (.fv 4) (.fv 4))) (.smul 2 (.sub (.mul (.fv 0) (.pv 3)) (.mul (.fv 1) (.pv 2))))) (.sub (.mul (.add (.sub (.mul (.fv 0) (.pv 3)) (.mul (.fv 1) (.pv 2))) (.sub (.sub (.fv 0) (.fv 1)) (.sub (.pv 0) (.pv 1)))) (.mul (.fv 2) (.mul (.fv 2) (.fv 2)))) (.mul (.sub (.sub (.sub (.fv 0) (.fv 1)) (.sub (.pv 0) (.pv 1))) (.sub (.mul (.fv 0) (.pv 3)) (.mul (.fv 1) (.pv 2)))) (.mul (.fv 3) (.mul (.fv 3) (.fv 3)))))))) (.mul (.sub (.pv 0) (.pv 1)) (.mul (.sub (.smul 2 (.sub (.mul (.fv 0) (.pv 3)) (.mul (.fv 1) (.pv 2)))) (.sub (.mul (.add (.sub (.mul (.fv 0) (.pv 3)) (.mul (.fv 1) (.pv 2))) (.sub (.sub (.fv 0) (.fv 1)) (.sub (.pv 0) (.pv 1)))) (.mul (.fv 2) (.mul (.fv 2) (.fv 2)))) (.mul (.sub (.sub (.sub (.fv 0) (.fv 1)) (.sub (.pv 0) (.pv 1))) (.sub (.mul (.fv 0) (.pv 3)) (.mul (.fv 1) (.pv 2)))) (.mul (.fv 3) (.mul (.fv 3) (.fv 3)))))) (.sub (.pv 0) (.fv 0))))) from rfl]
  simp only [SE.eval, cI h, cmI h, c1 h, c4 h, pnv0, pnv1, pnv2, pnv3, pnv4, pnv5, pnv6, pnv7, fz0, fz1, fz2, fz3, fz4, fz5, fz6]
  try simp only [E7, iBv, d0v, d1v, Nv]
  first | ring | (push_cast; ring)

theorem sem_K02e (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (x y : ℂ) (z : Fin 7 → ℂ) :
    semAt SC b (List.ofFn z) (pnv x y) (K02P one) 30 = 4 * (d1v x y z * (iBv x y z * z 4 ^ 3 - Nv x y z)) := by
  have _ := h
  rw [semAt_eq_eval, show symAt (K02P one) 30 = (.mul (.add (.sub (.mul (.fv 0) (.pv 3)) (.mul (.fv 1) (.pv 2))) (.sub (.sub (.fv 0) (.fv 1)) (.sub (.pv 0) (.pv 1)))) (.sub (.mul (.mul (.fv 4) (.mul (.fv 4) (.fv 4))) (.smul 2 (.sub (.mul (.fv 0) (.pv 3)) (.mul (.fv 1) (.pv 2))))) (.sub (.mul (.add (.sub (.mul (.fv 0) (.pv 3)) (.mul (.fv 1) (.pv 2))) (.sub (.sub (.fv 0) (.fv 1)) (.sub (.pv 0) (.pv 1)))) (.mul (.fv 2) (.mul (.fv 2) (.fv 2)))) (.mul (.sub (.sub (.sub (.fv 0) (.fv 1)) (.sub (.pv 0) (.pv 1))) (.sub (.mul (.fv 0) (.pv 3)) (.mul (.fv 1) (.pv 2)))) (.mul (.fv 3) (.mul (.fv 3) (.fv 3))))))) from rfl]
  simp only [SE.eval, cI h, cmI h, c1 h, c4 h, pnv0, pnv1, pnv2, pnv3, pnv4, pnv5, pnv6, pnv7, fz0, fz1, fz2, fz3, fz4, fz5, fz6]
  try simp only [E7, iBv, d0v, d1v, Nv]
  first | ring | (push_cast; ring)

theorem sem_K50n (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (x y : ℂ) (z : Fin 7 → ℂ) :
    semAt SC b (List.ofFn z) (pnv x y) (K50P one) 27 = (z 1 - y) * (1 - z 5 ^ 3) := by
  have _ := h
  rw [semAt_eq_eval, show symAt (K50P one) 27 = (.mul (.sub (.cst one 0) (.mul (.fv 5) (.mul (.fv 5) (.fv 5)))) (.sub (.fv 1) (.pv 1))) from rfl]
  simp only [SE.eval, cI h, cmI h, c1 h, c4 h, pnv0, pnv1, pnv2, pnv3, pnv4, pnv5, pnv6, pnv7, fz0, fz1, fz2, fz3, fz4, fz5, fz6]
  try simp only [E7, iBv, d0v, d1v, Nv]
  first | ring | (push_cast; ring)

theorem sem_K50e (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (x y : ℂ) (z : Fin 7 → ℂ) :
    semAt SC b (List.ofFn z) (pnv x y) (K50P one) 25 = 2 * (d1v x y z * (z 2 ^ 3 - z 6 ^ 3)) := by
  have _ := h
  rw [semAt_eq_eval, show symAt (K50P one) 25 = (.mul (.add (.sub (.mul (.fv 0) (.pv 3)) (.mul (.fv 1) (.pv 2))) (.sub (.sub (.fv 0) (.fv 1)) (.sub (.pv 0) (.pv 1)))) (.sub (.mul (.fv 2) (.mul (.fv 2) (.fv 2))) (.mul (.fv 6) (.mul (.fv 6) (.fv 6))))) from rfl]
  simp only [SE.eval, cI h, cmI h, c1 h, c4 h, pnv0, pnv1, pnv2, pnv3, pnv4, pnv5, pnv6, pnv7, fz0, fz1, fz2, fz3, fz4, fz5, fz6]
  try simp only [E7, iBv, d0v, d1v, Nv]
  first | ring | (push_cast; ring)

theorem sem_K51n (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (x y : ℂ) (z : Fin 7 → ℂ) :
    semAt SC b (List.ofFn z) (pnv x y) (K51P one) 27 = (x - z 0) * (1 - z 3 ^ 3) := by
  have _ := h
  rw [semAt_eq_eval, show symAt (K51P one) 27 = (.mul (.sub (.cst one 0) (.mul (.fv 3) (.mul (.fv 3) (.fv 3)))) (.sub (.pv 0) (.fv 0))) from rfl]
  simp only [SE.eval, cI h, cmI h, c1 h, c4 h, pnv0, pnv1, pnv2, pnv3, pnv4, pnv5, pnv6, pnv7, fz0, fz1, fz2, fz3, fz4, fz5, fz6]
  try simp only [E7, iBv, d0v, d1v, Nv]
  first | ring | (push_cast; ring)

theorem sem_K51e (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (x y : ℂ) (z : Fin 7 → ℂ) :
    semAt SC b (List.ofFn z) (pnv x y) (K51P one) 25 = 2 * (d1v x y z * (z 4 ^ 3 - z 6 ^ 3)) := by
  have _ := h
  rw [semAt_eq_eval, show symAt (K51P one) 25 = (.mul (.add (.sub (.mul (.fv 0) (.pv 3)) (.mul (.fv 1) (.pv 2))) (.sub (.sub (.fv 0) (.fv 1)) (.sub (.pv 0) (.pv 1)))) (.sub (.mul (.fv 4) (.mul (.fv 4) (.fv 4))) (.mul (.fv 6) (.mul (.fv 6) (.fv 6))))) from rfl]
  simp only [SE.eval, cI h, cmI h, c1 h, c4 h, pnv0, pnv1, pnv2, pnv3, pnv4, pnv5, pnv6, pnv7, fz0, fz1, fz2, fz3, fz4, fz5, fz6]
  try simp only [E7, iBv, d0v, d1v, Nv]
  first | ring | (push_cast; ring)

theorem sem_K52n (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (x y : ℂ) (z : Fin 7 → ℂ) :
    semAt SC b (List.ofFn z) (pnv x y) (K52P one) 30 = x * (2 * (d1v x y z * (z 4 ^ 3 - z 6 ^ 3))) - ((x - z 0) * (1 - z 3 ^ 3)) * (y - x) := by
  have _ := h
  rw [semAt_eq_eval, show symAt (K52P one) 30 = (.add (.mul (.pv 0) (.mul (.add (.sub (.mul (.fv 0) (.pv 3)) (.mul (.fv 1) (.pv 2))) (.sub (.sub (.fv 0) (.fv 1)) (.sub (.pv 0) (.pv 1)))) (.sub (.mul (.fv 4) (.mul (.fv 4) (.fv 4))) (.mul (.fv 6) (.mul (.fv 6) (.fv 6)))))) (.mul (.sub (.pv 0) (.pv 1)) (.mul (.sub (.cst one 0) (.mul (.fv 3) (.mul (.fv 3) (.fv 3)))) (.sub (.pv 0) (.fv 0))))) from rfl]
  simp only [SE.eval, cI h, cmI h, c1 h, c4 h, pnv0, pnv1, pnv2, pnv3, pnv4, pnv5, pnv6, pnv7, fz0, fz1, fz2, fz3, fz4, fz5, fz6]
  try simp only [E7, iBv, d0v, d1v, Nv]
  first | ring | (push_cast; ring)

theorem sem_K52e (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (x y : ℂ) (z : Fin 7 → ℂ) :
    semAt SC b (List.ofFn z) (pnv x y) (K52P one) 25 = 2 * (d1v x y z * (z 4 ^ 3 - z 6 ^ 3)) := by
  have _ := h
  rw [semAt_eq_eval, show symAt (K52P one) 25 = (.mul (.add (.sub (.mul (.fv 0) (.pv 3)) (.mul (.fv 1) (.pv 2))) (.sub (.sub (.fv 0) (.fv 1)) (.sub (.pv 0) (.pv 1)))) (.sub (.mul (.fv 4) (.mul (.fv 4) (.fv 4))) (.mul (.fv 6) (.mul (.fv 6) (.fv 6))))) from rfl]
  simp only [SE.eval, cI h, cmI h, c1 h, c4 h, pnv0, pnv1, pnv2, pnv3, pnv4, pnv5, pnv6, pnv7, fz0, fz1, fz2, fz3, fz4, fz5, fz6]
  try simp only [E7, iBv, d0v, d1v, Nv]
  first | ring | (push_cast; ring)

theorem sem_D0 (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (x y : ℂ) (z : Fin 7 → ℂ) :
    semAt SC b (List.ofFn z) (pnv x y) (D01P one) 12 = 2 * d0v x y z := by
  have _ := h
  rw [semAt_eq_eval, show symAt (D01P one) 12 = (.sub (.sub (.sub (.fv 0) (.fv 1)) (.sub (.pv 0) (.pv 1))) (.sub (.mul (.fv 0) (.pv 3)) (.mul (.fv 1) (.pv 2)))) from rfl]
  simp only [SE.eval, cI h, cmI h, c1 h, c4 h, pnv0, pnv1, pnv2, pnv3, pnv4, pnv5, pnv6, pnv7, fz0, fz1, fz2, fz3, fz4, fz5, fz6]
  try simp only [E7, iBv, d0v, d1v, Nv]
  first | ring | (push_cast; ring)

theorem sem_D1 (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (x y : ℂ) (z : Fin 7 → ℂ) :
    semAt SC b (List.ofFn z) (pnv x y) (D01P one) 13 = 2 * d1v x y z := by
  have _ := h
  rw [semAt_eq_eval, show symAt (D01P one) 13 = (.add (.sub (.mul (.fv 0) (.pv 3)) (.mul (.fv 1) (.pv 2))) (.sub (.sub (.fv 0) (.fv 1)) (.sub (.pv 0) (.pv 1)))) from rfl]
  simp only [SE.eval, cI h, cmI h, c1 h, c4 h, pnv0, pnv1, pnv2, pnv3, pnv4, pnv5, pnv6, pnv7, fz0, fz1, fz2, fz3, fz4, fz5, fz6]
  try simp only [E7, iBv, d0v, d1v, Nv]
  first | ring | (push_cast; ring)

end

end F7W

#print axioms F7W.sem_F7P
#print axioms F7W.sem_K02n
#print axioms F7W.sem_K52n
#print axioms F7W.sem_D1

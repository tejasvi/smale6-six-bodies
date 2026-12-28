import MixHoTM.SLPSem
import MixHoTM.Check
import MixFact.HugeV1

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! # MixHoTM.RowsHM1: the row program of HChart(mix1) evaluates to
   MixFact.MixHugeRows term by term (S5 for the huge chart). -/

namespace MixHoTM.RowsHM1
open MixHoTM.V0 MixHoTM.Sem MixHoTM.Chk MixFact MixSE C1PL

def prog : List Ins := [.var 0, .cst 1 0, .var 2, .pow 2 3, .kmul 3 0 1, .add 1 4, .var 3, .mul 6 0, .sub 1 4, .mul 7 8, .add 5 9, .pow 10 2, .mul 0 11, .pow 6 2, .mul 13 11, .add 12 14, .var 1, .pow 16 3, .mul 13 17, .pow 8 2, .mul 18 19, .add 15 20, .neg 0, .var 5, .pow 23 3, .add 0 13, .mul 24 25, .add 22 26, .var 4, .pow 28 3, .mul 13 29, .sub 27 30, .neg 13, .var 6, .pow 33 2, .pow 28 2, .mul 13 35, .sub 1 36, .mul 34 37, .cst (-1) 0, .add 39 13, .mul 38 40, .add 32 41, .var 7, .pow 43 2, .pow 16 2, .mul 45 19, .sub 11 46, .mul 44 47, .mul 35 11, .neg 49, .pow 23 2, .mul 45 51, .mul 52 19, .add 50 53, .mul 48 54, .mul 53 11, .sub 55 56, .var 8, .pow 58 2, .mul 13 45, .mul 60 19, .sub 11 61, .mul 59 62, .neg 11, .mul 60 51, .mul 65 19, .add 64 66, .mul 63 67, .mul 66 11, .sub 68 69, .pow 58 3, .pow 10 4, .pow 6 4, .pow 16 4, .mul 73 74, .mul 75 51, .pow 8 4, .mul 76 77, .sub 72 78, .mul 71 79, .neg 80, .pow 43 3, .mul 28 82, .mul 35 72, .neg 84, .mul 74 51, .mul 86 77, .add 85 87, .mul 83 88, .sub 81 89, .pow 33 3, .mul 28 91, .mul 92 74, .mul 93 51, .mul 94 77, .mul 73 35, .sub 1 96, .mul 95 97, .add 90 98]
def out : List Nat := [21, 31, 42, 57, 70, 99]

/-- the parameter environment (rho2, rho3, s) -/
noncomputable def par (ρ2 ρ3 s : ℝ) : Nat → ℂ := fun i => if i = 0 then (ρ2 : ℂ) else if i = 1 then (ρ3 : ℂ) else (s : ℂ)

theorem I_eq : (⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) = Complex.I := Complex.ext (by simp) (by simp)
theorem K_eq (a b : Int) : (⟨((a : Int) : ℝ), ((b : Int) : ℝ)⟩ : ℂ) = (a : ℂ) + (b : ℂ) * Complex.I := Complex.ext (by simp) (by simp)

set_option maxRecDepth 100000 in
theorem eval0 (ρ2 ρ3 s : ℝ) (z : Nat → ℂ) :
    rget (ceval (envOf 3 6 (par ρ2 ρ3 s) z) prog) (out.getD 0 0) = ((((ρ2 : ℂ) * ((((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) + ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))) + ((z 0 * (ρ2 : ℂ)) * ((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))))) ^ 2)) + ((z 0 ^ 2) * ((((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) + ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))) + ((z 0 * (ρ2 : ℂ)) * ((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))))) ^ 2))) + (((z 0 ^ 2) * ((ρ3 : ℂ) ^ 3)) * (((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))) ^ 2))) := by
  rfl
theorem row0 (ρ2 ρ3 s : ℝ) (z : Nat → ℂ) :
    rget (ceval (envOf 3 6 (par ρ2 ρ3 s) z) prog) (out.getD 0 0) = PR0 C1PL.Cls.mix1 ρ2 ρ3 (s ^ 3) z := by
  rw [eval0]
  simp only [PR0, HR1, HR2, HR3, HR4, HR5, PP, cc, K_eq]
  push_cast
  ring

set_option maxRecDepth 100000 in
theorem eval1 (ρ2 ρ3 s : ℝ) (z : Nat → ℂ) :
    rget (ceval (envOf 3 6 (par ρ2 ρ3 s) z) prog) (out.getD 1 0) = (((-(ρ2 : ℂ)) + ((z 2 ^ 3) * ((ρ2 : ℂ) + (z 0 ^ 2)))) - ((z 0 ^ 2) * (z 1 ^ 3))) := by
  rfl
theorem row1 (ρ2 ρ3 s : ℝ) (z : Nat → ℂ) :
    rget (ceval (envOf 3 6 (par ρ2 ρ3 s) z) prog) (out.getD 1 0) = HR1 ρ2 z := by
  rw [eval1]
  simp only [PR0, HR1, HR2, HR3, HR4, HR5, PP, cc, K_eq]
  push_cast
  ring

set_option maxRecDepth 100000 in
theorem eval2 (ρ2 ρ3 s : ℝ) (z : Nat → ℂ) :
    rget (ceval (envOf 3 6 (par ρ2 ρ3 s) z) prog) (out.getD 2 0) = ((-(z 0 ^ 2)) + (((z 3 ^ 2) * ((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((z 0 ^ 2) * (z 1 ^ 2)))) * ((⟨((((-1) : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) + (z 0 ^ 2)))) := by
  rfl
theorem row2 (ρ2 ρ3 s : ℝ) (z : Nat → ℂ) :
    rget (ceval (envOf 3 6 (par ρ2 ρ3 s) z) prog) (out.getD 2 0) = HR2 z := by
  rw [eval2]
  simp only [PR0, HR1, HR2, HR3, HR4, HR5, PP, cc, K_eq]
  push_cast
  ring

set_option maxRecDepth 100000 in
theorem eval3 (ρ2 ρ3 s : ℝ) (z : Nat → ℂ) :
    rget (ceval (envOf 3 6 (par ρ2 ρ3 s) z) prog) (out.getD 3 0) = ((((z 4 ^ 2) * (((((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) + ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))) + ((z 0 * (ρ2 : ℂ)) * ((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))))) ^ 2) - (((ρ3 : ℂ) ^ 2) * (((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))) ^ 2)))) * ((-((z 1 ^ 2) * ((((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) + ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))) + ((z 0 * (ρ2 : ℂ)) * ((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))))) ^ 2))) + ((((ρ3 : ℂ) ^ 2) * (z 2 ^ 2)) * (((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))) ^ 2)))) - (((((ρ3 : ℂ) ^ 2) * (z 2 ^ 2)) * (((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))) ^ 2)) * ((((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) + ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))) + ((z 0 * (ρ2 : ℂ)) * ((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))))) ^ 2))) := by
  rfl
theorem row3 (ρ2 ρ3 s : ℝ) (z : Nat → ℂ) :
    rget (ceval (envOf 3 6 (par ρ2 ρ3 s) z) prog) (out.getD 3 0) = HR3 C1PL.Cls.mix1 ρ2 ρ3 (s ^ 3) z := by
  rw [eval3]
  simp only [PR0, HR1, HR2, HR3, HR4, HR5, PP, cc, K_eq]
  push_cast
  ring

set_option maxRecDepth 100000 in
theorem eval4 (ρ2 ρ3 s : ℝ) (z : Nat → ℂ) :
    rget (ceval (envOf 3 6 (par ρ2 ρ3 s) z) prog) (out.getD 4 0) = ((((z 5 ^ 2) * (((((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) + ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))) + ((z 0 * (ρ2 : ℂ)) * ((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))))) ^ 2) - (((z 0 ^ 2) * ((ρ3 : ℂ) ^ 2)) * (((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))) ^ 2)))) * ((-((((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) + ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))) + ((z 0 * (ρ2 : ℂ)) * ((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))))) ^ 2)) + ((((z 0 ^ 2) * ((ρ3 : ℂ) ^ 2)) * (z 2 ^ 2)) * (((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))) ^ 2)))) - (((((z 0 ^ 2) * ((ρ3 : ℂ) ^ 2)) * (z 2 ^ 2)) * (((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))) ^ 2)) * ((((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) + ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))) + ((z 0 * (ρ2 : ℂ)) * ((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))))) ^ 2))) := by
  rfl
theorem row4 (ρ2 ρ3 s : ℝ) (z : Nat → ℂ) :
    rget (ceval (envOf 3 6 (par ρ2 ρ3 s) z) prog) (out.getD 4 0) = HR4 C1PL.Cls.mix1 ρ2 ρ3 (s ^ 3) z := by
  rw [eval4]
  simp only [PR0, HR1, HR2, HR3, HR4, HR5, PP, cc, K_eq]
  push_cast
  ring

set_option maxRecDepth 100000 in
theorem eval5 (ρ2 ρ3 s : ℝ) (z : Nat → ℂ) :
    rget (ceval (envOf 3 6 (par ρ2 ρ3 s) z) prog) (out.getD 5 0) = (((-((z 5 ^ 3) * (((((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) + ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))) + ((z 0 * (ρ2 : ℂ)) * ((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))))) ^ 4) - ((((z 0 ^ 4) * ((ρ3 : ℂ) ^ 4)) * (z 2 ^ 2)) * (((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))) ^ 4))))) - ((z 1 * (z 4 ^ 3)) * ((-((z 1 ^ 2) * ((((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) + ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))) + ((z 0 * (ρ2 : ℂ)) * ((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))))) ^ 4))) + ((((ρ3 : ℂ) ^ 4) * (z 2 ^ 2)) * (((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))) ^ 4))))) + (((((z 1 * (z 3 ^ 3)) * ((ρ3 : ℂ) ^ 4)) * (z 2 ^ 2)) * (((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))) ^ 4)) * ((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((z 0 ^ 4) * (z 1 ^ 2))))) := by
  rfl
theorem row5 (ρ2 ρ3 s : ℝ) (z : Nat → ℂ) :
    rget (ceval (envOf 3 6 (par ρ2 ρ3 s) z) prog) (out.getD 5 0) = HR5 C1PL.Cls.mix1 ρ2 ρ3 (s ^ 3) z := by
  rw [eval5]
  simp only [PR0, HR1, HR2, HR3, HR4, HR5, PP, cc, K_eq]
  push_cast
  ring

end MixHoTM.RowsHM1

#print axioms MixHoTM.RowsHM1.row5

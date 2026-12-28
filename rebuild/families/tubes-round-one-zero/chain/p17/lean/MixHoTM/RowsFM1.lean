import MixHoTM.SLPSem
import MixHoTM.Check
import MixFact.FactoredV1

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! # MixHoTM.RowsFM1: the row program of FChart(mix1) evaluates to
   MixFact.FactRows term by term (S5 for the factored chart). -/

namespace MixHoTM.RowsFM1
open MixHoTM.V0 MixHoTM.Sem MixHoTM.Chk MixFact MixSE C1PL

def prog : List Ins := [.var 0, .cst 1 0, .var 2, .pow 2 3, .kmul 3 0 1, .add 1 4, .var 3, .mul 6 0, .sub 1 4, .mul 7 8, .add 5 9, .pow 10 2, .mul 0 11, .pow 6 2, .mul 13 11, .add 12 14, .var 1, .pow 16 3, .mul 13 17, .pow 8 2, .mul 18 19, .add 15 20, .neg 13, .var 5, .pow 23 3, .add 0 13, .mul 24 25, .add 22 26, .var 4, .pow 28 3, .mul 0 29, .sub 27 30, .var 6, .pow 32 2, .cst (-1) 0, .add 34 13, .mul 33 35, .pow 28 2, .sub 37 13, .mul 36 38, .add 22 39, .var 7, .pow 41 2, .pow 16 2, .mul 43 19, .sub 11 44, .mul 42 45, .neg 11, .pow 23 2, .mul 48 43, .mul 49 19, .add 47 50, .mul 46 51, .mul 44 11, .sub 52 53, .var 8, .pow 55 2, .mul 13 43, .mul 57 19, .sub 11 58, .mul 56 59, .mul 37 11, .neg 61, .mul 13 48, .mul 63 43, .mul 64 19, .add 62 65, .mul 60 66, .mul 58 11, .sub 67 68, .pow 41 3, .mul 23 70, .pow 10 4, .neg 72, .pow 16 4, .mul 48 74, .pow 8 4, .mul 75 76, .add 73 77, .mul 71 78, .neg 79, .mul 23 28, .pow 55 3, .mul 81 82, .mul 37 72, .pow 6 4, .mul 85 48, .mul 86 74, .mul 87 76, .sub 84 88, .mul 83 89, .sub 80 90, .pow 32 3, .mul 28 92, .mul 93 74, .mul 94 76, .sub 37 85, .mul 95 96, .add 91 97]
def out : List Nat := [21, 31, 40, 54, 69, 98]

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
  simp only [PR0, PR1, SR2, FR3, FR4, FR5, PP, cc, K_eq]
  push_cast
  ring

set_option maxRecDepth 100000 in
theorem eval1 (ρ2 ρ3 s : ℝ) (z : Nat → ℂ) :
    rget (ceval (envOf 3 6 (par ρ2 ρ3 s) z) prog) (out.getD 1 0) = (((-(z 0 ^ 2)) + ((z 2 ^ 3) * ((ρ2 : ℂ) + (z 0 ^ 2)))) - ((ρ2 : ℂ) * (z 1 ^ 3))) := by
  rfl
theorem row1 (ρ2 ρ3 s : ℝ) (z : Nat → ℂ) :
    rget (ceval (envOf 3 6 (par ρ2 ρ3 s) z) prog) (out.getD 1 0) = PR1 ρ2 z := by
  rw [eval1]
  simp only [PR0, PR1, SR2, FR3, FR4, FR5, PP, cc, K_eq]
  push_cast
  ring

set_option maxRecDepth 100000 in
theorem eval2 (ρ2 ρ3 s : ℝ) (z : Nat → ℂ) :
    rget (ceval (envOf 3 6 (par ρ2 ρ3 s) z) prog) (out.getD 2 0) = ((-(z 0 ^ 2)) + (((z 3 ^ 2) * ((⟨((((-1) : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) + (z 0 ^ 2))) * ((z 1 ^ 2) - (z 0 ^ 2)))) := by
  rfl
theorem row2 (ρ2 ρ3 s : ℝ) (z : Nat → ℂ) :
    rget (ceval (envOf 3 6 (par ρ2 ρ3 s) z) prog) (out.getD 2 0) = SR2 z := by
  rw [eval2]
  simp only [PR0, PR1, SR2, FR3, FR4, FR5, PP, cc, K_eq]
  push_cast
  ring

set_option maxRecDepth 100000 in
theorem eval3 (ρ2 ρ3 s : ℝ) (z : Nat → ℂ) :
    rget (ceval (envOf 3 6 (par ρ2 ρ3 s) z) prog) (out.getD 3 0) = ((((z 4 ^ 2) * (((((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) + ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))) + ((z 0 * (ρ2 : ℂ)) * ((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))))) ^ 2) - (((ρ3 : ℂ) ^ 2) * (((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))) ^ 2)))) * ((-((((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) + ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))) + ((z 0 * (ρ2 : ℂ)) * ((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))))) ^ 2)) + (((z 2 ^ 2) * ((ρ3 : ℂ) ^ 2)) * (((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))) ^ 2)))) - ((((ρ3 : ℂ) ^ 2) * (((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))) ^ 2)) * ((((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) + ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))) + ((z 0 * (ρ2 : ℂ)) * ((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))))) ^ 2))) := by
  rfl
theorem row3 (ρ2 ρ3 s : ℝ) (z : Nat → ℂ) :
    rget (ceval (envOf 3 6 (par ρ2 ρ3 s) z) prog) (out.getD 3 0) = FR3 C1PL.Cls.mix1 ρ2 ρ3 (s ^ 3) z := by
  rw [eval3]
  simp only [PR0, PR1, SR2, FR3, FR4, FR5, PP, cc, K_eq]
  push_cast
  ring

set_option maxRecDepth 100000 in
theorem eval4 (ρ2 ρ3 s : ℝ) (z : Nat → ℂ) :
    rget (ceval (envOf 3 6 (par ρ2 ρ3 s) z) prog) (out.getD 4 0) = ((((z 5 ^ 2) * (((((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) + ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))) + ((z 0 * (ρ2 : ℂ)) * ((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))))) ^ 2) - (((z 0 ^ 2) * ((ρ3 : ℂ) ^ 2)) * (((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))) ^ 2)))) * ((-((z 1 ^ 2) * ((((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) + ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))) + ((z 0 * (ρ2 : ℂ)) * ((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))))) ^ 2))) + ((((z 0 ^ 2) * (z 2 ^ 2)) * ((ρ3 : ℂ) ^ 2)) * (((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))) ^ 2)))) - ((((z 0 ^ 2) * ((ρ3 : ℂ) ^ 2)) * (((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))) ^ 2)) * ((((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) + ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))) + ((z 0 * (ρ2 : ℂ)) * ((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))))) ^ 2))) := by
  rfl
theorem row4 (ρ2 ρ3 s : ℝ) (z : Nat → ℂ) :
    rget (ceval (envOf 3 6 (par ρ2 ρ3 s) z) prog) (out.getD 4 0) = FR4 C1PL.Cls.mix1 ρ2 ρ3 (s ^ 3) z := by
  rw [eval4]
  simp only [PR0, PR1, SR2, FR3, FR4, FR5, PP, cc, K_eq]
  push_cast
  ring

set_option maxRecDepth 100000 in
theorem eval5 (ρ2 ρ3 s : ℝ) (z : Nat → ℂ) :
    rget (ceval (envOf 3 6 (par ρ2 ρ3 s) z) prog) (out.getD 5 0) = (((-((z 2 * (z 4 ^ 3)) * ((-((((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) + ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))) + ((z 0 * (ρ2 : ℂ)) * ((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))))) ^ 4)) + (((z 2 ^ 2) * ((ρ3 : ℂ) ^ 4)) * (((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))) ^ 4))))) - (((z 2 * z 1) * (z 5 ^ 3)) * (((z 1 ^ 2) * ((((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) + ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))) + ((z 0 * (ρ2 : ℂ)) * ((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))))) ^ 4)) - ((((z 0 ^ 4) * (z 2 ^ 2)) * ((ρ3 : ℂ) ^ 4)) * (((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))) ^ 4))))) + ((((z 1 * (z 3 ^ 3)) * ((ρ3 : ℂ) ^ 4)) * (((⟨(((1 : Int)) : ℝ), (((0 : Int)) : ℝ)⟩ : ℂ) - ((⟨(((0 : Int)) : ℝ), (((1 : Int)) : ℝ)⟩ : ℂ) * ((s : ℂ) ^ 3))) ^ 4)) * ((z 1 ^ 2) - (z 0 ^ 4)))) := by
  rfl
theorem row5 (ρ2 ρ3 s : ℝ) (z : Nat → ℂ) :
    rget (ceval (envOf 3 6 (par ρ2 ρ3 s) z) prog) (out.getD 5 0) = FR5 C1PL.Cls.mix1 ρ2 ρ3 (s ^ 3) z := by
  rw [eval5]
  simp only [PR0, PR1, SR2, FR3, FR4, FR5, PP, cc, K_eq]
  push_cast
  ring

end MixHoTM.RowsFM1

#print axioms MixHoTM.RowsFM1.row5

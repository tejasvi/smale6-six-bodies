import NamedNodes
import TileBaseN
import SysQ
noncomputable section

set_option autoImplicit false
set_option maxRecDepth 100000

/-! what the programs of `SysQ.lean` compute, written by a program: one lemma for each named node -/

namespace P32T

open PTM PT GK F7W P32L Complex

/-- the named nodes of `PsyP` -/
def PsyN : List ℕ := [30, 31, 34, 36, 38, 40, 42, 44, 46, 48, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 65, 67, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 91, 92, 93, 98, 101, 104, 107, 109, 111, 113, 115, 119, 123, 126, 135, 143, 148, 151, 158, 164]

theorem Psy_nb (one : ℤ) : noBv (PsyP one) = true := by krefl

theorem Psy_30 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 30 = (tlN l w).S := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 30, show stopAt PsyN (PsyP one) 30 = (.mul (.pv 0) (.pv 1)) from by krefl]
  simp only [SE.eval]
  try simp only [tlN_S]
  try ring

theorem Psy_31 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 31 = (tlN l w).v := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 31, show stopAt PsyN (PsyP one) 31 = (.mul (.pv 0) (.pv 0)) from by krefl]
  simp only [SE.eval]
  try simp only [tlN_v]
  try ring

theorem Psy_34 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 34 = (tlN l w).c^3 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 34, show stopAt PsyN (PsyP one) 34 = (.mul (.fv 1) (.mul (.fv 1) (.fv 1))) from by krefl]
  simp only [SE.eval, fN1 l w]
  try ring

theorem Psy_36 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 36 = (tlN l w).L := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 36, show stopAt PsyN (PsyP one) 36 = (.add (.cst one 0) (.mul (.pv 2) (.bv 34))) from by krefl]
  simp only [SE.eval, Psy_34 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlN, tlR]
  try ring

theorem Psy_38 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 38 = (tlN l w).R := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 38, show stopAt PsyN (PsyP one) 38 = (.add (.cst one 0) (.mul (.pv 3) (.bv 34))) from by krefl]
  simp only [SE.eval, Psy_34 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlN, tlR]
  try ring

theorem Psy_40 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 40 = (tlN l w).mu := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 40, show stopAt PsyN (PsyP one) 40 = (.add (.cst one 0) (.mul (.pv 4) (.bv 34))) from by krefl]
  simp only [SE.eval, Psy_34 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlN, tlR]
  try ring

theorem Psy_42 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 42 = (tlN l w).y0 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 42, show stopAt PsyN (PsyP one) 42 = (.add (.cst one 0) (.mul (.pv 5) (.bv 34))) from by krefl]
  simp only [SE.eval, Psy_34 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlN, tlR]
  try ring

theorem Psy_44 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 44 = (tlN l w).y1 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 44, show stopAt PsyN (PsyP one) 44 = (.add (.cst one 0) (.mul (.pv 6) (.bv 34))) from by krefl]
  simp only [SE.eval, Psy_34 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlN, tlR]
  try ring

theorem Psy_46 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 46 = (tlN l w).eJ := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 46, show stopAt PsyN (PsyP one) 46 = (.add (.cst one 0) (.mul (.pv 7) (.bv 34))) from by krefl]
  simp only [SE.eval, Psy_34 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlN, tlR]
  try ring

theorem Psy_48 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 48 = (tlN l w).N1 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 48, show stopAt PsyN (PsyP one) 48 = (.add (.cst one 0) (.mul (.pv 8) (.bv 34))) from by krefl]
  simp only [SE.eval, Psy_34 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlN, tlR]
  try ring

theorem Psy_51 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 51 = (tlN l w).Mp := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 51, show stopAt PsyN (PsyP one) 51 = (.add (.cst (PT.imul 2 one) 0) (.mul (.pv 9) (.bv 34))) from by krefl]
  simp only [SE.eval, Psy_34 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlN, tlR]
  try ring

theorem Psy_53 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 53 = (tlN l w).Y1S := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 53, show stopAt PsyN (PsyP one) 53 = (.add (.cst one 0) (.mul (.pv 10) (.bv 34))) from by krefl]
  simp only [SE.eval, Psy_34 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlN, tlR]
  try ring

theorem Psy_54 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 54 = (tlN l w).T^2 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 54, show stopAt PsyN (PsyP one) 54 = (.mul (.fv 0) (.fv 0)) from by krefl]
  simp only [SE.eval, fN0 l w]
  try ring

theorem Psy_55 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 55 = 1 + (tlN l w).t := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 55, show stopAt PsyN (PsyP one) 55 = (.add (.fv 2) (.cst one 0)) from by krefl]
  simp only [SE.eval, fN2 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try ring

theorem Psy_56 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 56 = (tlN l w).toPt.s2 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 56, show stopAt PsyN (PsyP one) 56 = (.sub (.fv 2) (.fv 3)) from by krefl]
  simp only [SE.eval, fN2 l w, fN3 l w]
  try simp only [Pt.s2]
  try ring

theorem Psy_57 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 57 = (tlN l w).toPt.s3 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 57, show stopAt PsyN (PsyP one) 57 = (.add (.fv 2) (.bv 31)) from by krefl]
  simp only [SE.eval, Psy_31 h b l w, fN2 l w]
  try simp only [Pt.s3]
  try ring

theorem Psy_58 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 58 = 1 + (tlN l w).toPt.s2 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 58, show stopAt PsyN (PsyP one) 58 = (.add (.cst one 0) (.bv 56)) from by krefl]
  simp only [SE.eval, Psy_56 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try ring

theorem Psy_59 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 59 = 1 + (tlN l w).toPt.s3 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 59, show stopAt PsyN (PsyP one) 59 = (.add (.cst one 0) (.bv 57)) from by krefl]
  simp only [SE.eval, Psy_57 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try ring

theorem Psy_60 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 60 = (tlN l w).u * (tlN l w).S := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 60, show stopAt PsyN (PsyP one) 60 = (.mul (.fv 3) (.bv 30)) from by krefl]
  simp only [SE.eval, Psy_30 h b l w, fN3 l w]
  try ring

theorem Psy_61 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 61 = (tlN l w).v * (tlN l w).S := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 61, show stopAt PsyN (PsyP one) 61 = (.mul (.bv 30) (.bv 31)) from by krefl]
  simp only [SE.eval, Psy_30 h b l w, Psy_31 h b l w]
  try ring

theorem Psy_65 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 65 = ((tlN l w).t - (tlN l w).u)^2 - ((tlN l w).u * (tlN l w).S)^2 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 65, show stopAt PsyN (PsyP one) 65 = (.sub (.mul (.bv 56) (.bv 56)) (.mul (.bv 60) (.bv 60))) from by krefl]
  simp only [SE.eval, Psy_56 h b l w, Psy_60 h b l w]
  try simp only [Pt.s2]
  try ring

theorem Psy_67 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 67 = (1 + ((tlN l w).t - (tlN l w).u))^2 - ((tlN l w).u * (tlN l w).S)^2 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 67, show stopAt PsyN (PsyP one) 67 = (.sub (.mul (.bv 58) (.bv 58)) (.mul (.bv 60) (.bv 60))) from by krefl]
  simp only [SE.eval, Psy_58 h b l w, Psy_60 h b l w]
  try simp only [Pt.s2]
  try ring

theorem Psy_69 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 69 = ((tlN l w).t + (tlN l w).v)^2 - ((tlN l w).v * (tlN l w).S)^2 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 69, show stopAt PsyN (PsyP one) 69 = (.sub (.mul (.bv 57) (.bv 57)) (.mul (.bv 61) (.bv 61))) from by krefl]
  simp only [SE.eval, Psy_57 h b l w, Psy_61 h b l w]
  try simp only [Pt.s3]
  try ring

theorem Psy_71 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 71 = (1 + ((tlN l w).t + (tlN l w).v))^2 - ((tlN l w).v * (tlN l w).S)^2 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 71, show stopAt PsyN (PsyP one) 71 = (.sub (.mul (.bv 59) (.bv 59)) (.mul (.bv 61) (.bv 61))) from by krefl]
  simp only [SE.eval, Psy_59 h b l w, Psy_61 h b l w]
  try simp only [Pt.s3]
  try ring

theorem Psy_72 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 72 = (tlN l w).x12^2 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 72, show stopAt PsyN (PsyP one) 72 = (.mul (.fv 4) (.fv 4)) from by krefl]
  simp only [SE.eval, fN4 l w]
  try ring

theorem Psy_73 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 73 = (tlN l w).x12^3 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 73, show stopAt PsyN (PsyP one) 73 = (.mul (.fv 4) (.bv 72)) from by krefl]
  simp only [SE.eval, Psy_72 h b l w, fN4 l w]
  try ring

theorem Psy_74 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 74 = (tlN l w).x13^2 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 74, show stopAt PsyN (PsyP one) 74 = (.mul (.fv 5) (.fv 5)) from by krefl]
  simp only [SE.eval, fN5 l w]
  try ring

theorem Psy_75 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 75 = (tlN l w).x13^3 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 75, show stopAt PsyN (PsyP one) 75 = (.mul (.fv 5) (.bv 74)) from by krefl]
  simp only [SE.eval, Psy_74 h b l w, fN5 l w]
  try ring

theorem Psy_76 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 76 = (tlN l w).x02^2 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 76, show stopAt PsyN (PsyP one) 76 = (.mul (.fv 6) (.fv 6)) from by krefl]
  simp only [SE.eval, fN6 l w]
  try ring

theorem Psy_77 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 77 = (tlN l w).x02^3 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 77, show stopAt PsyN (PsyP one) 77 = (.mul (.fv 6) (.bv 76)) from by krefl]
  simp only [SE.eval, Psy_76 h b l w, fN6 l w]
  try ring

theorem Psy_78 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 78 = (tlN l w).x03^2 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 78, show stopAt PsyN (PsyP one) 78 = (.mul (.fv 7) (.fv 7)) from by krefl]
  simp only [SE.eval, fN7 l w]
  try ring

theorem Psy_79 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 79 = (tlN l w).x03^3 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 79, show stopAt PsyN (PsyP one) 79 = (.mul (.fv 7) (.bv 78)) from by krefl]
  simp only [SE.eval, Psy_78 h b l w, fN7 l w]
  try ring

theorem Psy_80 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 80 = (tlN l w).y2^2 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 80, show stopAt PsyN (PsyP one) 80 = (.mul (.fv 8) (.fv 8)) from by krefl]
  simp only [SE.eval, fN8 l w]
  try ring

theorem Psy_81 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 81 = (tlN l w).y3^2 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 81, show stopAt PsyN (PsyP one) 81 = (.mul (.fv 9) (.fv 9)) from by krefl]
  simp only [SE.eval, fN9 l w]
  try ring

theorem Psy_82 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 82 = (tlN l w).toPt.a12 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 82, show stopAt PsyN (PsyP one) 82 = (.sub (.bv 73) (.bv 36)) from by krefl]
  simp only [SE.eval, Psy_36 h b l w, Psy_73 h b l w]
  try simp only [Pt.a12]
  try ring

theorem Psy_83 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 83 = (tlN l w).toPt.a13 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 83, show stopAt PsyN (PsyP one) 83 = (.sub (.bv 75) (.bv 36)) from by krefl]
  simp only [SE.eval, Psy_36 h b l w, Psy_75 h b l w]
  try simp only [Pt.a13]
  try ring

theorem Psy_84 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 84 = (tlN l w).toPt.a02 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 84, show stopAt PsyN (PsyP one) 84 = (.add (.bv 36) (.bv 77)) from by krefl]
  simp only [SE.eval, Psy_36 h b l w, Psy_77 h b l w]
  try simp only [Pt.a02]
  try ring

theorem Psy_85 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 85 = (tlN l w).toPt.a03 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 85, show stopAt PsyN (PsyP one) 85 = (.sub (.bv 36) (.bv 79)) from by krefl]
  simp only [SE.eval, Psy_36 h b l w, Psy_79 h b l w]
  try simp only [Pt.a03]
  try ring

theorem Psy_86 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 86 = (tlN l w).a2 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 86, show stopAt PsyN (PsyP one) 86 = (.sub (.bv 56) (.bv 60)) from by krefl]
  simp only [SE.eval, Psy_56 h b l w, Psy_60 h b l w]
  try simp only [TL.a2, Pt.s2]
  try ring

theorem Psy_87 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 87 = (tlN l w).a3 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 87, show stopAt PsyN (PsyP one) 87 = (.add (.bv 57) (.bv 61)) from by krefl]
  simp only [SE.eval, Psy_57 h b l w, Psy_61 h b l w]
  try simp only [TL.a3, Pt.s3]
  try ring

theorem Psy_89 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 89 = (tlN l w).toPt.ve2 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 89, show stopAt PsyN (PsyP one) 89 = (.mul (.fv 10) (.mul (.bv 31) (.bv 83))) from by krefl]
  simp only [SE.eval, Psy_31 h b l w, Psy_83 h b l w, fN10 l w]
  try simp only [Pt.ve2]
  try ring

theorem Psy_91 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 91 = (tlN l w).toPt.ue3 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 91, show stopAt PsyN (PsyP one) 91 = (.mul (.fv 10) (.mul (.fv 3) (.bv 82))) from by krefl]
  simp only [SE.eval, Psy_82 h b l w, fN3 l w, fN10 l w]
  try simp only [Pt.ue3]
  try ring

theorem Psy_92 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 92 = (tlN l w).y0^2 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 92, show stopAt PsyN (PsyP one) 92 = (.mul (.bv 42) (.bv 42)) from by krefl]
  simp only [SE.eval, Psy_42 h b l w]
  try ring

theorem Psy_93 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 93 = (tlN l w).y1^2 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 93, show stopAt PsyN (PsyP one) 93 = (.mul (.bv 44) (.bv 44)) from by krefl]
  simp only [SE.eval, Psy_44 h b l w]
  try ring

theorem Psy_98 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 98 = posF (tlN l w) 0 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 98, show stopAt PsyN (PsyP one) 98 = (.sub (.mul (.bv 30) (.add (.cst one 0) (.bv 54))) (.smul 2 (.fv 0))) from by krefl]
  simp only [SE.eval, Psy_30 h b l w, Psy_54 h b l w, fN0 l w, c_one h, c_I h, c_mone h, c_k h, c_z, Int.cast_ofNat]
  try simp only [posF]
  try ring

theorem Psy_101 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 101 = posF (tlN l w) 1 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 101, show stopAt PsyN (PsyP one) 101 = (.sub (.mul (.fv 1) (.add (.cst one 0) (.bv 54))) (.sub (.cst one 0) (.bv 54))) from by krefl]
  simp only [SE.eval, Psy_54 h b l w, fN1 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Psy_104 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 104 = posF (tlN l w) 2 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 104, show stopAt PsyN (PsyP one) 104 = (.sub (.mul (.fv 2) (.bv 82)) (.mul (.bv 84) (.mul (.bv 38) (.bv 55)))) from by krefl]
  simp only [SE.eval, Psy_38 h b l w, Psy_55 h b l w, Psy_82 h b l w, Psy_84 h b l w, fN2 l w]
  try simp only [posF]
  try ring

theorem Psy_107 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 107 = posF (tlN l w) 3 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 107, show stopAt PsyN (PsyP one) 107 = (.sub (.mul (.fv 2) (.bv 83)) (.mul (.bv 85) (.mul (.bv 38) (.bv 55)))) from by krefl]
  simp only [SE.eval, Psy_38 h b l w, Psy_55 h b l w, Psy_83 h b l w, Psy_85 h b l w, fN2 l w]
  try simp only [posF]
  try ring

theorem Psy_109 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 109 = posF (tlN l w) 4 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 109, show stopAt PsyN (PsyP one) 109 = (.sub (.mul (.bv 65) (.bv 72)) (.cst one 0)) from by krefl]
  simp only [SE.eval, Psy_65 h b l w, Psy_72 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Psy_111 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 111 = posF (tlN l w) 5 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 111, show stopAt PsyN (PsyP one) 111 = (.sub (.mul (.bv 69) (.bv 74)) (.cst one 0)) from by krefl]
  simp only [SE.eval, Psy_69 h b l w, Psy_74 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Psy_113 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 113 = posF (tlN l w) 6 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 113, show stopAt PsyN (PsyP one) 113 = (.sub (.mul (.bv 67) (.bv 76)) (.cst one 0)) from by krefl]
  simp only [SE.eval, Psy_67 h b l w, Psy_76 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Psy_115 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 115 = posF (tlN l w) 7 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 115, show stopAt PsyN (PsyP one) 115 = (.sub (.mul (.bv 71) (.bv 78)) (.cst one 0)) from by krefl]
  simp only [SE.eval, Psy_71 h b l w, Psy_78 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Psy_119 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 119 = posF (tlN l w) 8 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 119, show stopAt PsyN (PsyP one) 119 = (.sub (.mul (.bv 80) (.add (.bv 48) (.mul (.bv 51) (.bv 86)))) (.cst one 0)) from by krefl]
  simp only [SE.eval, Psy_48 h b l w, Psy_51 h b l w, Psy_80 h b l w, Psy_86 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Psy_123 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 123 = posF (tlN l w) 9 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 123, show stopAt PsyN (PsyP one) 123 = (.sub (.mul (.bv 81) (.add (.bv 48) (.mul (.bv 51) (.bv 87)))) (.cst one 0)) from by krefl]
  simp only [SE.eval, Psy_48 h b l w, Psy_51 h b l w, Psy_81 h b l w, Psy_87 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Psy_126 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 126 = posF (tlN l w) 10 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 126, show stopAt PsyN (PsyP one) 126 = (.sub (.mul (.bv 46) (.mul (.fv 10) (.bv 55))) (.cst one 0)) from by krefl]
  simp only [SE.eval, Psy_46 h b l w, Psy_55 h b l w, fN10 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Psy_135 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 135 = posF (tlN l w) 11 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 135, show stopAt PsyN (PsyP one) 135 = (.add (.mul (.fv 11) (.add (.cst one 0) (.bv 42))) (.mul (.bv 92) (.add (.mul (.bv 89) (.add (.cst one 0) (.bv 86))) (.mul (.bv 91) (.add (.cst one 0) (.bv 87)))))) from by krefl]
  simp only [SE.eval, Psy_42 h b l w, Psy_86 h b l w, Psy_87 h b l w, Psy_89 h b l w, Psy_91 h b l w, Psy_92 h b l w, fN11 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Psy_143 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 143 = posF (tlN l w) 12 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 143, show stopAt PsyN (PsyP one) 143 = (.add (.mul (.fv 12) (.add (.cst one 0) (.bv 44))) (.mul (.bv 93) (.sub (.fv 13) (.add (.mul (.bv 86) (.bv 89)) (.mul (.bv 87) (.bv 91)))))) from by krefl]
  simp only [SE.eval, Psy_44 h b l w, Psy_86 h b l w, Psy_87 h b l w, Psy_89 h b l w, Psy_91 h b l w, Psy_93 h b l w, fN12 l w, fN13 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Psy_148 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 148 = (tlN l w).Sg := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 148, show stopAt PsyN (PsyP one) 148 = (.add (.mul (.pv 13) (.mul (.fv 8) (.bv 89))) (.mul (.pv 14) (.mul (.fv 9) (.bv 91)))) from by krefl]
  simp only [SE.eval, Psy_89 h b l w, Psy_91 h b l w, fN8 l w, fN9 l w, pN13 l w, pN14 l w]
  try simp only [TL.Sg]
  try ring

theorem Psy_151 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 151 = (tlN l w).Sp := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 151, show stopAt PsyN (PsyP one) 151 = (.add (.mul (.pv 15) (.mul (.fv 8) (.bv 89))) (.mul (.pv 16) (.mul (.fv 9) (.bv 91)))) from by krefl]
  simp only [SE.eval, Psy_89 h b l w, Psy_91 h b l w, fN8 l w, fN9 l w, pN15 l w, pN16 l w]
  try simp only [TL.Sp]
  try ring

theorem Psy_158 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 158 = posF (tlN l w) 13 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 158, show stopAt PsyN (PsyP one) 158 = (.sub (.add (.fv 11) (.add (.mul (.bv 42) (.mul (.fv 13) (.bv 40))) (.mul (.fv 14) (.bv 42)))) (.add (.fv 12) (.bv 148))) from by krefl]
  simp only [SE.eval, Psy_40 h b l w, Psy_42 h b l w, Psy_148 h b l w, fN11 l w, fN12 l w, fN13 l w, fN14 l w]
  try simp only [posF]
  try ring

theorem Psy_164 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) 164 = posF (tlN l w) 14 := by
  rw [semAt_stop SC b l w PsyN (PsyP one) (Psy_nb one) 164, show stopAt PsyN (PsyP one) 164 = (.sub (.add (.fv 11) (.mul (.fv 13) (.bv 42))) (.add (.bv 151) (.add (.fv 12) (.mul (.fv 14) (.bv 53))))) from by krefl]
  simp only [SE.eval, Psy_42 h b l w, Psy_53 h b l w, Psy_151 h b l w, fN11 l w, fN12 l w, fN13 l w, fN14 l w]
  try simp only [posF]
  try ring

/-- output 0 of `PsyP` -/
theorem Psy_out0 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) (PsyO.getD 0 0) = posF (tlN l w) 0 := Psy_98 h b l w

/-- output 1 of `PsyP` -/
theorem Psy_out1 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) (PsyO.getD 1 0) = posF (tlN l w) 1 := Psy_101 h b l w

/-- output 2 of `PsyP` -/
theorem Psy_out2 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) (PsyO.getD 2 0) = posF (tlN l w) 2 := Psy_104 h b l w

/-- output 3 of `PsyP` -/
theorem Psy_out3 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) (PsyO.getD 3 0) = posF (tlN l w) 3 := Psy_107 h b l w

/-- output 4 of `PsyP` -/
theorem Psy_out4 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) (PsyO.getD 4 0) = posF (tlN l w) 4 := Psy_109 h b l w

/-- output 5 of `PsyP` -/
theorem Psy_out5 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) (PsyO.getD 5 0) = posF (tlN l w) 5 := Psy_111 h b l w

/-- output 6 of `PsyP` -/
theorem Psy_out6 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) (PsyO.getD 6 0) = posF (tlN l w) 6 := Psy_113 h b l w

/-- output 7 of `PsyP` -/
theorem Psy_out7 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) (PsyO.getD 7 0) = posF (tlN l w) 7 := Psy_115 h b l w

/-- output 8 of `PsyP` -/
theorem Psy_out8 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) (PsyO.getD 8 0) = posF (tlN l w) 8 := Psy_119 h b l w

/-- output 9 of `PsyP` -/
theorem Psy_out9 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) (PsyO.getD 9 0) = posF (tlN l w) 9 := Psy_123 h b l w

/-- output 10 of `PsyP` -/
theorem Psy_out10 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) (PsyO.getD 10 0) = posF (tlN l w) 10 := Psy_126 h b l w

/-- output 11 of `PsyP` -/
theorem Psy_out11 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) (PsyO.getD 11 0) = posF (tlN l w) 11 := Psy_135 h b l w

/-- output 12 of `PsyP` -/
theorem Psy_out12 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) (PsyO.getD 12 0) = posF (tlN l w) 12 := Psy_143 h b l w

/-- output 13 of `PsyP` -/
theorem Psy_out13 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) (PsyO.getD 13 0) = posF (tlN l w) 13 := Psy_158 h b l w

/-- output 14 of `PsyP` -/
theorem Psy_out14 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PsyP one) (PsyO.getD 14 0) = posF (tlN l w) 14 := Psy_164 h b l w

end P32T

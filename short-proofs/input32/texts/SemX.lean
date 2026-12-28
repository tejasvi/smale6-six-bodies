import NamedNodes
import TileBase
import SysX
noncomputable section

set_option autoImplicit false
set_option maxRecDepth 100000

/-! what the programs of `SysX.lean` compute, written by a program: one lemma for each named node -/

namespace P32T

open PTM PT GK F7W P32L Complex

/-- the named nodes of `CtrP` -/
def CtrN : List ℕ := [33, 35, 37, 39, 41, 43, 45, 47, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 64, 66, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 91, 92, 93, 98, 101, 104, 107, 109, 111, 113, 115, 119, 123, 126, 135, 143, 148, 151, 158, 164, 166, 167, 172, 184, 188, 195, 201]

theorem Ctr_nb (one : ℤ) : noBv (CtrP one) = true := by krefl

theorem Ctr_33 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 33 = (tlR l w).c^3 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 33, show stopAt CtrN (CtrP one) 33 = (.mul (.fv 1) (.mul (.fv 1) (.fv 1))) from by krefl]
  simp only [SE.eval, fR1 l w]
  try ring

theorem Ctr_35 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 35 = (tlR l w).L := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 35, show stopAt CtrN (CtrP one) 35 = (.add (.cst one 0) (.mul (.pv 2) (.bv 33))) from by krefl]
  simp only [SE.eval, Ctr_33 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlR]
  try ring

theorem Ctr_37 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 37 = (tlR l w).R := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 37, show stopAt CtrN (CtrP one) 37 = (.add (.cst one 0) (.mul (.pv 3) (.bv 33))) from by krefl]
  simp only [SE.eval, Ctr_33 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlR]
  try ring

theorem Ctr_39 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 39 = (tlR l w).mu := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 39, show stopAt CtrN (CtrP one) 39 = (.add (.cst one 0) (.mul (.pv 4) (.bv 33))) from by krefl]
  simp only [SE.eval, Ctr_33 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlR]
  try ring

theorem Ctr_41 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 41 = (tlR l w).y0 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 41, show stopAt CtrN (CtrP one) 41 = (.add (.cst one 0) (.mul (.pv 5) (.bv 33))) from by krefl]
  simp only [SE.eval, Ctr_33 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlR]
  try ring

theorem Ctr_43 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 43 = (tlR l w).y1 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 43, show stopAt CtrN (CtrP one) 43 = (.add (.cst one 0) (.mul (.pv 6) (.bv 33))) from by krefl]
  simp only [SE.eval, Ctr_33 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlR]
  try ring

theorem Ctr_45 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 45 = (tlR l w).eJ := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 45, show stopAt CtrN (CtrP one) 45 = (.add (.cst one 0) (.mul (.pv 7) (.bv 33))) from by krefl]
  simp only [SE.eval, Ctr_33 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlR]
  try ring

theorem Ctr_47 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 47 = (tlR l w).N1 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 47, show stopAt CtrN (CtrP one) 47 = (.add (.cst one 0) (.mul (.pv 8) (.bv 33))) from by krefl]
  simp only [SE.eval, Ctr_33 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlR]
  try ring

theorem Ctr_50 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 50 = (tlR l w).Mp := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 50, show stopAt CtrN (CtrP one) 50 = (.add (.cst (PT.imul 2 one) 0) (.mul (.pv 9) (.bv 33))) from by krefl]
  simp only [SE.eval, Ctr_33 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlR]
  try ring

theorem Ctr_52 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 52 = (tlR l w).Y1S := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 52, show stopAt CtrN (CtrP one) 52 = (.add (.cst one 0) (.mul (.pv 10) (.bv 33))) from by krefl]
  simp only [SE.eval, Ctr_33 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlR]
  try ring

theorem Ctr_53 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 53 = (tlR l w).T^2 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 53, show stopAt CtrN (CtrP one) 53 = (.mul (.pv 0) (.pv 0)) from by krefl]
  simp only [SE.eval, pR0 l w]
  try ring

theorem Ctr_54 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 54 = 1 + (tlR l w).t := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 54, show stopAt CtrN (CtrP one) 54 = (.add (.fv 2) (.cst one 0)) from by krefl]
  simp only [SE.eval, fR2 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try ring

theorem Ctr_55 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 55 = (tlR l w).toPt.s2 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 55, show stopAt CtrN (CtrP one) 55 = (.sub (.fv 2) (.fv 3)) from by krefl]
  simp only [SE.eval, fR2 l w, fR3 l w]
  try simp only [Pt.s2]
  try ring

theorem Ctr_56 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 56 = (tlR l w).toPt.s3 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 56, show stopAt CtrN (CtrP one) 56 = (.add (.fv 2) (.pv 1)) from by krefl]
  simp only [SE.eval, fR2 l w, pR1 l w]
  try simp only [Pt.s3]
  try ring

theorem Ctr_57 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 57 = 1 + (tlR l w).toPt.s2 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 57, show stopAt CtrN (CtrP one) 57 = (.add (.cst one 0) (.bv 55)) from by krefl]
  simp only [SE.eval, Ctr_55 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try ring

theorem Ctr_58 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 58 = 1 + (tlR l w).toPt.s3 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 58, show stopAt CtrN (CtrP one) 58 = (.add (.cst one 0) (.bv 56)) from by krefl]
  simp only [SE.eval, Ctr_56 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try ring

theorem Ctr_59 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 59 = (tlR l w).u * (tlR l w).S := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 59, show stopAt CtrN (CtrP one) 59 = (.mul (.fv 0) (.fv 3)) from by krefl]
  simp only [SE.eval, fR0 l w, fR3 l w]
  try ring

theorem Ctr_60 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 60 = (tlR l w).v * (tlR l w).S := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 60, show stopAt CtrN (CtrP one) 60 = (.mul (.fv 0) (.pv 1)) from by krefl]
  simp only [SE.eval, fR0 l w, pR1 l w]
  try ring

theorem Ctr_64 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 64 = ((tlR l w).t - (tlR l w).u)^2 - ((tlR l w).u * (tlR l w).S)^2 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 64, show stopAt CtrN (CtrP one) 64 = (.sub (.mul (.bv 55) (.bv 55)) (.mul (.bv 59) (.bv 59))) from by krefl]
  simp only [SE.eval, Ctr_55 h b l w, Ctr_59 h b l w]
  try simp only [Pt.s2]
  try ring

theorem Ctr_66 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 66 = (1 + ((tlR l w).t - (tlR l w).u))^2 - ((tlR l w).u * (tlR l w).S)^2 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 66, show stopAt CtrN (CtrP one) 66 = (.sub (.mul (.bv 57) (.bv 57)) (.mul (.bv 59) (.bv 59))) from by krefl]
  simp only [SE.eval, Ctr_57 h b l w, Ctr_59 h b l w]
  try simp only [Pt.s2]
  try ring

theorem Ctr_68 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 68 = ((tlR l w).t + (tlR l w).v)^2 - ((tlR l w).v * (tlR l w).S)^2 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 68, show stopAt CtrN (CtrP one) 68 = (.sub (.mul (.bv 56) (.bv 56)) (.mul (.bv 60) (.bv 60))) from by krefl]
  simp only [SE.eval, Ctr_56 h b l w, Ctr_60 h b l w]
  try simp only [Pt.s3]
  try ring

theorem Ctr_70 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 70 = (1 + ((tlR l w).t + (tlR l w).v))^2 - ((tlR l w).v * (tlR l w).S)^2 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 70, show stopAt CtrN (CtrP one) 70 = (.sub (.mul (.bv 58) (.bv 58)) (.mul (.bv 60) (.bv 60))) from by krefl]
  simp only [SE.eval, Ctr_58 h b l w, Ctr_60 h b l w]
  try simp only [Pt.s3]
  try ring

theorem Ctr_71 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 71 = (tlR l w).toPt.rho := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 71, show stopAt CtrN (CtrP one) 71 = (.add (.fv 3) (.pv 1)) from by krefl]
  simp only [SE.eval, fR3 l w, pR1 l w]
  try simp only [Pt.rho]
  try ring

theorem Ctr_72 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 72 = (tlR l w).x12^2 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 72, show stopAt CtrN (CtrP one) 72 = (.mul (.fv 4) (.fv 4)) from by krefl]
  simp only [SE.eval, fR4 l w]
  try ring

theorem Ctr_73 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 73 = (tlR l w).x12^3 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 73, show stopAt CtrN (CtrP one) 73 = (.mul (.fv 4) (.bv 72)) from by krefl]
  simp only [SE.eval, Ctr_72 h b l w, fR4 l w]
  try ring

theorem Ctr_74 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 74 = (tlR l w).x13^2 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 74, show stopAt CtrN (CtrP one) 74 = (.mul (.fv 5) (.fv 5)) from by krefl]
  simp only [SE.eval, fR5 l w]
  try ring

theorem Ctr_75 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 75 = (tlR l w).x13^3 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 75, show stopAt CtrN (CtrP one) 75 = (.mul (.fv 5) (.bv 74)) from by krefl]
  simp only [SE.eval, Ctr_74 h b l w, fR5 l w]
  try ring

theorem Ctr_76 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 76 = (tlR l w).x02^2 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 76, show stopAt CtrN (CtrP one) 76 = (.mul (.fv 6) (.fv 6)) from by krefl]
  simp only [SE.eval, fR6 l w]
  try ring

theorem Ctr_77 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 77 = (tlR l w).x02^3 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 77, show stopAt CtrN (CtrP one) 77 = (.mul (.fv 6) (.bv 76)) from by krefl]
  simp only [SE.eval, Ctr_76 h b l w, fR6 l w]
  try ring

theorem Ctr_78 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 78 = (tlR l w).x03^2 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 78, show stopAt CtrN (CtrP one) 78 = (.mul (.fv 7) (.fv 7)) from by krefl]
  simp only [SE.eval, fR7 l w]
  try ring

theorem Ctr_79 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 79 = (tlR l w).x03^3 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 79, show stopAt CtrN (CtrP one) 79 = (.mul (.fv 7) (.bv 78)) from by krefl]
  simp only [SE.eval, Ctr_78 h b l w, fR7 l w]
  try ring

theorem Ctr_80 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 80 = (tlR l w).y2^2 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 80, show stopAt CtrN (CtrP one) 80 = (.mul (.fv 8) (.fv 8)) from by krefl]
  simp only [SE.eval, fR8 l w]
  try ring

theorem Ctr_81 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 81 = (tlR l w).y3^2 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 81, show stopAt CtrN (CtrP one) 81 = (.mul (.fv 9) (.fv 9)) from by krefl]
  simp only [SE.eval, fR9 l w]
  try ring

theorem Ctr_82 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 82 = (tlR l w).toPt.a12 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 82, show stopAt CtrN (CtrP one) 82 = (.sub (.bv 73) (.bv 35)) from by krefl]
  simp only [SE.eval, Ctr_35 h b l w, Ctr_73 h b l w]
  try simp only [Pt.a12]
  try ring

theorem Ctr_83 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 83 = (tlR l w).toPt.a13 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 83, show stopAt CtrN (CtrP one) 83 = (.sub (.bv 75) (.bv 35)) from by krefl]
  simp only [SE.eval, Ctr_35 h b l w, Ctr_75 h b l w]
  try simp only [Pt.a13]
  try ring

theorem Ctr_84 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 84 = (tlR l w).toPt.a02 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 84, show stopAt CtrN (CtrP one) 84 = (.add (.bv 35) (.bv 77)) from by krefl]
  simp only [SE.eval, Ctr_35 h b l w, Ctr_77 h b l w]
  try simp only [Pt.a02]
  try ring

theorem Ctr_85 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 85 = (tlR l w).toPt.a03 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 85, show stopAt CtrN (CtrP one) 85 = (.sub (.bv 35) (.bv 79)) from by krefl]
  simp only [SE.eval, Ctr_35 h b l w, Ctr_79 h b l w]
  try simp only [Pt.a03]
  try ring

theorem Ctr_86 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 86 = (tlR l w).a2 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 86, show stopAt CtrN (CtrP one) 86 = (.sub (.bv 55) (.bv 59)) from by krefl]
  simp only [SE.eval, Ctr_55 h b l w, Ctr_59 h b l w]
  try simp only [TL.a2, Pt.s2]
  try ring

theorem Ctr_87 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 87 = (tlR l w).a3 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 87, show stopAt CtrN (CtrP one) 87 = (.add (.bv 56) (.bv 60)) from by krefl]
  simp only [SE.eval, Ctr_56 h b l w, Ctr_60 h b l w]
  try simp only [TL.a3, Pt.s3]
  try ring

theorem Ctr_89 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 89 = (tlR l w).toPt.ve2 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 89, show stopAt CtrN (CtrP one) 89 = (.mul (.fv 10) (.mul (.pv 1) (.bv 83))) from by krefl]
  simp only [SE.eval, Ctr_83 h b l w, fR10 l w, pR1 l w]
  try simp only [Pt.ve2]
  try ring

theorem Ctr_91 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 91 = (tlR l w).toPt.ue3 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 91, show stopAt CtrN (CtrP one) 91 = (.mul (.fv 10) (.mul (.fv 3) (.bv 82))) from by krefl]
  simp only [SE.eval, Ctr_82 h b l w, fR3 l w, fR10 l w]
  try simp only [Pt.ue3]
  try ring

theorem Ctr_92 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 92 = (tlR l w).y0^2 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 92, show stopAt CtrN (CtrP one) 92 = (.mul (.bv 41) (.bv 41)) from by krefl]
  simp only [SE.eval, Ctr_41 h b l w]
  try ring

theorem Ctr_93 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 93 = (tlR l w).y1^2 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 93, show stopAt CtrN (CtrP one) 93 = (.mul (.bv 43) (.bv 43)) from by krefl]
  simp only [SE.eval, Ctr_43 h b l w]
  try ring

theorem Ctr_98 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 98 = posF (tlR l w) 0 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 98, show stopAt CtrN (CtrP one) 98 = (.sub (.mul (.fv 0) (.add (.cst one 0) (.bv 53))) (.smul 2 (.pv 0))) from by krefl]
  simp only [SE.eval, Ctr_53 h b l w, fR0 l w, pR0 l w, c_one h, c_I h, c_mone h, c_k h, c_z, Int.cast_ofNat]
  try simp only [posF]
  try ring

theorem Ctr_101 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 101 = posF (tlR l w) 1 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 101, show stopAt CtrN (CtrP one) 101 = (.sub (.mul (.fv 1) (.add (.cst one 0) (.bv 53))) (.sub (.cst one 0) (.bv 53))) from by krefl]
  simp only [SE.eval, Ctr_53 h b l w, fR1 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Ctr_104 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 104 = posF (tlR l w) 2 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 104, show stopAt CtrN (CtrP one) 104 = (.sub (.mul (.fv 2) (.bv 82)) (.mul (.bv 84) (.mul (.bv 37) (.bv 54)))) from by krefl]
  simp only [SE.eval, Ctr_37 h b l w, Ctr_54 h b l w, Ctr_82 h b l w, Ctr_84 h b l w, fR2 l w]
  try simp only [posF]
  try ring

theorem Ctr_107 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 107 = posF (tlR l w) 3 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 107, show stopAt CtrN (CtrP one) 107 = (.sub (.mul (.fv 2) (.bv 83)) (.mul (.bv 85) (.mul (.bv 37) (.bv 54)))) from by krefl]
  simp only [SE.eval, Ctr_37 h b l w, Ctr_54 h b l w, Ctr_83 h b l w, Ctr_85 h b l w, fR2 l w]
  try simp only [posF]
  try ring

theorem Ctr_109 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 109 = posF (tlR l w) 4 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 109, show stopAt CtrN (CtrP one) 109 = (.sub (.mul (.bv 64) (.bv 72)) (.cst one 0)) from by krefl]
  simp only [SE.eval, Ctr_64 h b l w, Ctr_72 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Ctr_111 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 111 = posF (tlR l w) 5 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 111, show stopAt CtrN (CtrP one) 111 = (.sub (.mul (.bv 68) (.bv 74)) (.cst one 0)) from by krefl]
  simp only [SE.eval, Ctr_68 h b l w, Ctr_74 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Ctr_113 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 113 = posF (tlR l w) 6 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 113, show stopAt CtrN (CtrP one) 113 = (.sub (.mul (.bv 66) (.bv 76)) (.cst one 0)) from by krefl]
  simp only [SE.eval, Ctr_66 h b l w, Ctr_76 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Ctr_115 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 115 = posF (tlR l w) 7 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 115, show stopAt CtrN (CtrP one) 115 = (.sub (.mul (.bv 70) (.bv 78)) (.cst one 0)) from by krefl]
  simp only [SE.eval, Ctr_70 h b l w, Ctr_78 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Ctr_119 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 119 = posF (tlR l w) 8 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 119, show stopAt CtrN (CtrP one) 119 = (.sub (.mul (.bv 80) (.add (.bv 47) (.mul (.bv 50) (.bv 86)))) (.cst one 0)) from by krefl]
  simp only [SE.eval, Ctr_47 h b l w, Ctr_50 h b l w, Ctr_80 h b l w, Ctr_86 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Ctr_123 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 123 = posF (tlR l w) 9 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 123, show stopAt CtrN (CtrP one) 123 = (.sub (.mul (.bv 81) (.add (.bv 47) (.mul (.bv 50) (.bv 87)))) (.cst one 0)) from by krefl]
  simp only [SE.eval, Ctr_47 h b l w, Ctr_50 h b l w, Ctr_81 h b l w, Ctr_87 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Ctr_126 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 126 = posF (tlR l w) 10 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 126, show stopAt CtrN (CtrP one) 126 = (.sub (.mul (.bv 45) (.mul (.fv 10) (.bv 54))) (.cst one 0)) from by krefl]
  simp only [SE.eval, Ctr_45 h b l w, Ctr_54 h b l w, fR10 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Ctr_135 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 135 = posF (tlR l w) 11 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 135, show stopAt CtrN (CtrP one) 135 = (.add (.mul (.fv 11) (.add (.cst one 0) (.bv 41))) (.mul (.bv 92) (.add (.mul (.bv 89) (.add (.cst one 0) (.bv 86))) (.mul (.bv 91) (.add (.cst one 0) (.bv 87)))))) from by krefl]
  simp only [SE.eval, Ctr_41 h b l w, Ctr_86 h b l w, Ctr_87 h b l w, Ctr_89 h b l w, Ctr_91 h b l w, Ctr_92 h b l w, fR11 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Ctr_143 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 143 = posF (tlR l w) 12 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 143, show stopAt CtrN (CtrP one) 143 = (.add (.mul (.fv 12) (.add (.cst one 0) (.bv 43))) (.mul (.bv 93) (.sub (.fv 13) (.add (.mul (.bv 86) (.bv 89)) (.mul (.bv 87) (.bv 91)))))) from by krefl]
  simp only [SE.eval, Ctr_43 h b l w, Ctr_86 h b l w, Ctr_87 h b l w, Ctr_89 h b l w, Ctr_91 h b l w, Ctr_93 h b l w, fR12 l w, fR13 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Ctr_148 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 148 = (tlR l w).Sg := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 148, show stopAt CtrN (CtrP one) 148 = (.add (.mul (.pv 13) (.mul (.fv 8) (.bv 89))) (.mul (.pv 14) (.mul (.fv 9) (.bv 91)))) from by krefl]
  simp only [SE.eval, Ctr_89 h b l w, Ctr_91 h b l w, fR8 l w, fR9 l w, pR13 l w, pR14 l w]
  try simp only [TL.Sg]
  try ring

theorem Ctr_151 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 151 = (tlR l w).Sp := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 151, show stopAt CtrN (CtrP one) 151 = (.add (.mul (.pv 15) (.mul (.fv 8) (.bv 89))) (.mul (.pv 16) (.mul (.fv 9) (.bv 91)))) from by krefl]
  simp only [SE.eval, Ctr_89 h b l w, Ctr_91 h b l w, fR8 l w, fR9 l w, pR15 l w, pR16 l w]
  try simp only [TL.Sp]
  try ring

theorem Ctr_158 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 158 = posF (tlR l w) 13 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 158, show stopAt CtrN (CtrP one) 158 = (.sub (.add (.fv 11) (.add (.mul (.bv 41) (.mul (.fv 13) (.bv 39))) (.mul (.fv 14) (.bv 41)))) (.add (.fv 12) (.bv 148))) from by krefl]
  simp only [SE.eval, Ctr_39 h b l w, Ctr_41 h b l w, Ctr_148 h b l w, fR11 l w, fR12 l w, fR13 l w, fR14 l w]
  try simp only [posF]
  try ring

theorem Ctr_164 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 164 = posF (tlR l w) 14 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 164, show stopAt CtrN (CtrP one) 164 = (.sub (.add (.fv 11) (.mul (.fv 13) (.bv 41))) (.add (.bv 151) (.add (.fv 12) (.mul (.fv 14) (.bv 52))))) from by krefl]
  simp only [SE.eval, Ctr_41 h b l w, Ctr_52 h b l w, Ctr_151 h b l w, fR11 l w, fR12 l w, fR13 l w, fR14 l w]
  try simp only [posF]
  try ring

theorem Ctr_166 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 166 = (tlR l w).toPt.om := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 166, show stopAt CtrN (CtrP one) 166 = (.mul (.bv 33) (.mul (.bv 71) (.bv 71))) from by krefl]
  simp only [SE.eval, Ctr_33 h b l w, Ctr_71 h b l w]
  try simp only [Pt.om]
  try ring

theorem Ctr_167 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 167 = (tlR l w).toPt.ve2 * (tlR l w).toPt.ue3 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 167, show stopAt CtrN (CtrP one) 167 = (.mul (.bv 89) (.bv 91)) from by krefl]
  simp only [SE.eval, Ctr_89 h b l w, Ctr_91 h b l w]
  try ring

theorem Ctr_172 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 172 = RDs (tlR l w).toPt := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 172, show stopAt CtrN (CtrP one) 172 = (.add (.mul (.add (.bv 89) (.bv 91)) (.add (.cst one 0) (.bv 37))) (.mul (.bv 166) (.bv 167))) from by krefl]
  simp only [SE.eval, Ctr_37 h b l w, Ctr_89 h b l w, Ctr_91 h b l w, Ctr_166 h b l w, Ctr_167 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [RDs]
  try ring

theorem Ctr_184 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 184 = RDe (tlR l w).toPt := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 184, show stopAt CtrN (CtrP one) 184 = (.sub (.add (.mul (.bv 37) (.sub (.mul (.fv 7) (.bv 91)) (.mul (.fv 6) (.bv 89)))) (.add (.mul (.fv 4) (.bv 89)) (.mul (.fv 5) (.bv 91)))) (.mul (.bv 167) (.mul (.fv 1) (.mul (.fv 1) (.bv 71))))) from by krefl]
  simp only [SE.eval, Ctr_37 h b l w, Ctr_71 h b l w, Ctr_89 h b l w, Ctr_91 h b l w, Ctr_167 h b l w, fR1 l w, fR4 l w, fR5 l w, fR6 l w, fR7 l w]
  try simp only [RDe]
  try ring

theorem Ctr_188 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 188 = (tlR l w).toPt.rho * (1 + (tlR l w).toPt.t) * (tlR l w).toPt.J * (tlR l w).toPt.a02 * (tlR l w).toPt.a13 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 188, show stopAt CtrN (CtrP one) 188 = (.mul (.bv 83) (.mul (.bv 84) (.mul (.fv 10) (.mul (.bv 54) (.bv 71))))) from by krefl]
  simp only [SE.eval, Ctr_54 h b l w, Ctr_71 h b l w, Ctr_83 h b l w, Ctr_84 h b l w, fR10 l w]
  try ring

theorem Ctr_195 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 195 = RNH (tlR l w).toPt := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 195, show stopAt CtrN (CtrP one) 195 = (.sub (.smul 3 (.mul (.bv 35) (.sub (.bv 172) (.bv 184)))) (.mul (.bv 188) (.add (.bv 37) (.mul (.bv 166) (.bv 184))))) from by krefl]
  simp only [SE.eval, Ctr_35 h b l w, Ctr_37 h b l w, Ctr_166 h b l w, Ctr_172 h b l w, Ctr_184 h b l w, Ctr_188 h b l w, Int.cast_ofNat]
  try simp only [RNH]
  try ring

theorem Ctr_201 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) 201 = nhv (tlR l w).toPt - l.getD 15 0 := by
  rw [semAt_stop SC b l w CtrN (CtrP one) (Ctr_nb one) 201, show stopAt CtrN (CtrP one) 201 = (.sub (.add (.sub (.smul 250 (.bv 195)) (.smul 1000 (.pv 1))) (.cst (PT.imul 52 one) 0)) (.fv 15)) from by krefl]
  simp only [SE.eval, Ctr_195 h b l w, pR1 l w, c_one h, c_I h, c_mone h, c_k h, c_z, Int.cast_ofNat]
  try simp only [nhv]
  try ring

/-- the named nodes of `CtrOutP` -/
def CtrOutN : List ℕ := [2]

theorem CtrOut_nb (one : ℤ) : noBv (CtrOutP one) = true := by krefl

theorem CtrOut_0 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrOutP one) 0 = l.getD 15 0 := by
  rw [semAt_stop SC b l w CtrOutN (CtrOutP one) (CtrOut_nb one) 0, show stopAt CtrOutN (CtrOutP one) 0 = (.fv 15) from by krefl]
  simp only [SE.eval]
  try ring

theorem CtrOut_1 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrOutP one) 1 = 1 := by
  rw [semAt_stop SC b l w CtrOutN (CtrOutP one) (CtrOut_nb one) 1, show stopAt CtrOutN (CtrOutP one) 1 = (.cst one 0) from by krefl]
  simp only [SE.eval, c_one h, c_I h, c_mone h, c_k h, c_z]
  try ring

theorem CtrOut_2 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrOutP one) 2 = -1 := by
  rw [semAt_stop SC b l w CtrOutN (CtrOutP one) (CtrOut_nb one) 2, show stopAt CtrOutN (CtrOutP one) 2 = (.neg (.cst one 0)) from by krefl]
  simp only [SE.eval, c_one h, c_I h, c_mone h, c_k h, c_z]
  try ring

/-- output 0 of `CtrP` -/
theorem Ctr_out0 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) (CtrO.getD 0 0) = posF (tlR l w) 0 := Ctr_98 h b l w

/-- output 1 of `CtrP` -/
theorem Ctr_out1 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) (CtrO.getD 1 0) = posF (tlR l w) 1 := Ctr_101 h b l w

/-- output 2 of `CtrP` -/
theorem Ctr_out2 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) (CtrO.getD 2 0) = posF (tlR l w) 2 := Ctr_104 h b l w

/-- output 3 of `CtrP` -/
theorem Ctr_out3 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) (CtrO.getD 3 0) = posF (tlR l w) 3 := Ctr_107 h b l w

/-- output 4 of `CtrP` -/
theorem Ctr_out4 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) (CtrO.getD 4 0) = posF (tlR l w) 4 := Ctr_109 h b l w

/-- output 5 of `CtrP` -/
theorem Ctr_out5 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) (CtrO.getD 5 0) = posF (tlR l w) 5 := Ctr_111 h b l w

/-- output 6 of `CtrP` -/
theorem Ctr_out6 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) (CtrO.getD 6 0) = posF (tlR l w) 6 := Ctr_113 h b l w

/-- output 7 of `CtrP` -/
theorem Ctr_out7 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) (CtrO.getD 7 0) = posF (tlR l w) 7 := Ctr_115 h b l w

/-- output 8 of `CtrP` -/
theorem Ctr_out8 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) (CtrO.getD 8 0) = posF (tlR l w) 8 := Ctr_119 h b l w

/-- output 9 of `CtrP` -/
theorem Ctr_out9 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) (CtrO.getD 9 0) = posF (tlR l w) 9 := Ctr_123 h b l w

/-- output 10 of `CtrP` -/
theorem Ctr_out10 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) (CtrO.getD 10 0) = posF (tlR l w) 10 := Ctr_126 h b l w

/-- output 11 of `CtrP` -/
theorem Ctr_out11 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) (CtrO.getD 11 0) = posF (tlR l w) 11 := Ctr_135 h b l w

/-- output 12 of `CtrP` -/
theorem Ctr_out12 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) (CtrO.getD 12 0) = posF (tlR l w) 12 := Ctr_143 h b l w

/-- output 13 of `CtrP` -/
theorem Ctr_out13 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) (CtrO.getD 13 0) = posF (tlR l w) 13 := Ctr_158 h b l w

/-- output 14 of `CtrP` -/
theorem Ctr_out14 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) (CtrO.getD 14 0) = posF (tlR l w) 14 := Ctr_164 h b l w

/-- output 15 of `CtrP` -/
theorem Ctr_out15 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrP one) (CtrO.getD 15 0) = nhv (tlR l w).toPt - l.getD 15 0 := Ctr_201 h b l w

/-- output 0 of `CtrOutP` -/
theorem CtrOut_out0 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrOutP one) (CtrOutO.getD 0 0) = l.getD 15 0 := CtrOut_0 h b l w

/-- output 1 of `CtrOutP` -/
theorem CtrOut_out1 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrOutP one) (CtrOutO.getD 1 0) = 1 := CtrOut_1 h b l w

/-- output 2 of `CtrOutP` -/
theorem CtrOut_out2 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (CtrOutP one) (CtrOutO.getD 2 0) = -1 := CtrOut_2 h b l w

end P32T

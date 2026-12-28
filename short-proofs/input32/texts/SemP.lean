import NamedNodes
import TileBase
import SysP
noncomputable section

set_option autoImplicit false
set_option maxRecDepth 100000

/-! what the programs of `SysP.lean` compute, written by a program: one lemma for each named node -/

namespace P32T

open PTM PT GK F7W P32L Complex

/-- the named nodes of `PosP` -/
def PosN : List ℕ := [31, 32, 33, 34, 35, 36, 37, 38, 42, 44, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 68, 69, 70, 75, 78, 81, 84, 86, 88, 90, 92, 96, 100, 103, 112, 120, 125, 128, 135, 141]

theorem Pos_nb (one : ℤ) : noBv (PosP one) = true := by krefl

theorem Pos_31 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 31 = (tlP l w).T^2 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 31, show stopAt PosN (PosP one) 31 = (.mul (.pv 0) (.pv 0)) from by krefl]
  simp only [SE.eval, pP0 l w]
  try ring

theorem Pos_32 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 32 = 1 + (tlP l w).t := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 32, show stopAt PosN (PosP one) 32 = (.add (.fv 2) (.cst one 0)) from by krefl]
  simp only [SE.eval, fP2 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try ring

theorem Pos_33 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 33 = (tlP l w).toPt.s2 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 33, show stopAt PosN (PosP one) 33 = (.sub (.fv 2) (.fv 3)) from by krefl]
  simp only [SE.eval, fP2 l w, fP3 l w]
  try simp only [Pt.s2]
  try ring

theorem Pos_34 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 34 = (tlP l w).toPt.s3 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 34, show stopAt PosN (PosP one) 34 = (.add (.fv 2) (.pv 1)) from by krefl]
  simp only [SE.eval, fP2 l w, pP1 l w]
  try simp only [Pt.s3]
  try ring

theorem Pos_35 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 35 = 1 + (tlP l w).toPt.s2 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 35, show stopAt PosN (PosP one) 35 = (.add (.cst one 0) (.bv 33)) from by krefl]
  simp only [SE.eval, Pos_33 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try ring

theorem Pos_36 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 36 = 1 + (tlP l w).toPt.s3 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 36, show stopAt PosN (PosP one) 36 = (.add (.cst one 0) (.bv 34)) from by krefl]
  simp only [SE.eval, Pos_34 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try ring

theorem Pos_37 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 37 = (tlP l w).u * (tlP l w).S := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 37, show stopAt PosN (PosP one) 37 = (.mul (.fv 0) (.fv 3)) from by krefl]
  simp only [SE.eval, fP0 l w, fP3 l w]
  try ring

theorem Pos_38 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 38 = (tlP l w).v * (tlP l w).S := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 38, show stopAt PosN (PosP one) 38 = (.mul (.fv 0) (.pv 1)) from by krefl]
  simp only [SE.eval, fP0 l w, pP1 l w]
  try ring

theorem Pos_42 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 42 = ((tlP l w).t - (tlP l w).u)^2 - ((tlP l w).u * (tlP l w).S)^2 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 42, show stopAt PosN (PosP one) 42 = (.sub (.mul (.bv 33) (.bv 33)) (.mul (.bv 37) (.bv 37))) from by krefl]
  simp only [SE.eval, Pos_33 h b l w, Pos_37 h b l w]
  try simp only [Pt.s2]
  try ring

theorem Pos_44 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 44 = (1 + ((tlP l w).t - (tlP l w).u))^2 - ((tlP l w).u * (tlP l w).S)^2 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 44, show stopAt PosN (PosP one) 44 = (.sub (.mul (.bv 35) (.bv 35)) (.mul (.bv 37) (.bv 37))) from by krefl]
  simp only [SE.eval, Pos_35 h b l w, Pos_37 h b l w]
  try simp only [Pt.s2]
  try ring

theorem Pos_46 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 46 = ((tlP l w).t + (tlP l w).v)^2 - ((tlP l w).v * (tlP l w).S)^2 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 46, show stopAt PosN (PosP one) 46 = (.sub (.mul (.bv 34) (.bv 34)) (.mul (.bv 38) (.bv 38))) from by krefl]
  simp only [SE.eval, Pos_34 h b l w, Pos_38 h b l w]
  try simp only [Pt.s3]
  try ring

theorem Pos_48 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 48 = (1 + ((tlP l w).t + (tlP l w).v))^2 - ((tlP l w).v * (tlP l w).S)^2 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 48, show stopAt PosN (PosP one) 48 = (.sub (.mul (.bv 36) (.bv 36)) (.mul (.bv 38) (.bv 38))) from by krefl]
  simp only [SE.eval, Pos_36 h b l w, Pos_38 h b l w]
  try simp only [Pt.s3]
  try ring

theorem Pos_49 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 49 = (tlP l w).x12^2 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 49, show stopAt PosN (PosP one) 49 = (.mul (.fv 4) (.fv 4)) from by krefl]
  simp only [SE.eval, fP4 l w]
  try ring

theorem Pos_50 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 50 = (tlP l w).x12^3 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 50, show stopAt PosN (PosP one) 50 = (.mul (.fv 4) (.bv 49)) from by krefl]
  simp only [SE.eval, Pos_49 h b l w, fP4 l w]
  try ring

theorem Pos_51 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 51 = (tlP l w).x13^2 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 51, show stopAt PosN (PosP one) 51 = (.mul (.fv 5) (.fv 5)) from by krefl]
  simp only [SE.eval, fP5 l w]
  try ring

theorem Pos_52 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 52 = (tlP l w).x13^3 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 52, show stopAt PosN (PosP one) 52 = (.mul (.fv 5) (.bv 51)) from by krefl]
  simp only [SE.eval, Pos_51 h b l w, fP5 l w]
  try ring

theorem Pos_53 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 53 = (tlP l w).x02^2 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 53, show stopAt PosN (PosP one) 53 = (.mul (.fv 6) (.fv 6)) from by krefl]
  simp only [SE.eval, fP6 l w]
  try ring

theorem Pos_54 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 54 = (tlP l w).x02^3 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 54, show stopAt PosN (PosP one) 54 = (.mul (.fv 6) (.bv 53)) from by krefl]
  simp only [SE.eval, Pos_53 h b l w, fP6 l w]
  try ring

theorem Pos_55 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 55 = (tlP l w).x03^2 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 55, show stopAt PosN (PosP one) 55 = (.mul (.fv 7) (.fv 7)) from by krefl]
  simp only [SE.eval, fP7 l w]
  try ring

theorem Pos_56 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 56 = (tlP l w).x03^3 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 56, show stopAt PosN (PosP one) 56 = (.mul (.fv 7) (.bv 55)) from by krefl]
  simp only [SE.eval, Pos_55 h b l w, fP7 l w]
  try ring

theorem Pos_57 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 57 = (tlP l w).y2^2 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 57, show stopAt PosN (PosP one) 57 = (.mul (.fv 8) (.fv 8)) from by krefl]
  simp only [SE.eval, fP8 l w]
  try ring

theorem Pos_58 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 58 = (tlP l w).y3^2 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 58, show stopAt PosN (PosP one) 58 = (.mul (.fv 9) (.fv 9)) from by krefl]
  simp only [SE.eval, fP9 l w]
  try ring

theorem Pos_59 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 59 = (tlP l w).toPt.a12 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 59, show stopAt PosN (PosP one) 59 = (.sub (.bv 50) (.pv 2)) from by krefl]
  simp only [SE.eval, Pos_50 h b l w, pP2 l w]
  try simp only [Pt.a12]
  try ring

theorem Pos_60 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 60 = (tlP l w).toPt.a13 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 60, show stopAt PosN (PosP one) 60 = (.sub (.bv 52) (.pv 2)) from by krefl]
  simp only [SE.eval, Pos_52 h b l w, pP2 l w]
  try simp only [Pt.a13]
  try ring

theorem Pos_61 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 61 = (tlP l w).toPt.a02 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 61, show stopAt PosN (PosP one) 61 = (.add (.pv 2) (.bv 54)) from by krefl]
  simp only [SE.eval, Pos_54 h b l w, pP2 l w]
  try simp only [Pt.a02]
  try ring

theorem Pos_62 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 62 = (tlP l w).toPt.a03 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 62, show stopAt PosN (PosP one) 62 = (.sub (.pv 2) (.bv 56)) from by krefl]
  simp only [SE.eval, Pos_56 h b l w, pP2 l w]
  try simp only [Pt.a03]
  try ring

theorem Pos_63 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 63 = (tlP l w).a2 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 63, show stopAt PosN (PosP one) 63 = (.sub (.bv 33) (.bv 37)) from by krefl]
  simp only [SE.eval, Pos_33 h b l w, Pos_37 h b l w]
  try simp only [TL.a2, Pt.s2]
  try ring

theorem Pos_64 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 64 = (tlP l w).a3 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 64, show stopAt PosN (PosP one) 64 = (.add (.bv 34) (.bv 38)) from by krefl]
  simp only [SE.eval, Pos_34 h b l w, Pos_38 h b l w]
  try simp only [TL.a3, Pt.s3]
  try ring

theorem Pos_66 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 66 = (tlP l w).toPt.ve2 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 66, show stopAt PosN (PosP one) 66 = (.mul (.fv 10) (.mul (.pv 1) (.bv 60))) from by krefl]
  simp only [SE.eval, Pos_60 h b l w, fP10 l w, pP1 l w]
  try simp only [Pt.ve2]
  try ring

theorem Pos_68 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 68 = (tlP l w).toPt.ue3 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 68, show stopAt PosN (PosP one) 68 = (.mul (.fv 10) (.mul (.fv 3) (.bv 59))) from by krefl]
  simp only [SE.eval, Pos_59 h b l w, fP3 l w, fP10 l w]
  try simp only [Pt.ue3]
  try ring

theorem Pos_69 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 69 = (tlP l w).y0^2 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 69, show stopAt PosN (PosP one) 69 = (.mul (.pv 5) (.pv 5)) from by krefl]
  simp only [SE.eval, pP5 l w]
  try ring

theorem Pos_70 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 70 = (tlP l w).y1^2 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 70, show stopAt PosN (PosP one) 70 = (.mul (.pv 6) (.pv 6)) from by krefl]
  simp only [SE.eval, pP6 l w]
  try ring

theorem Pos_75 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 75 = posF (tlP l w) 0 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 75, show stopAt PosN (PosP one) 75 = (.sub (.mul (.fv 0) (.add (.cst one 0) (.bv 31))) (.smul 2 (.pv 0))) from by krefl]
  simp only [SE.eval, Pos_31 h b l w, fP0 l w, pP0 l w, c_one h, c_I h, c_mone h, c_k h, c_z, Int.cast_ofNat]
  try simp only [posF]
  try ring

theorem Pos_78 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 78 = posF (tlP l w) 1 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 78, show stopAt PosN (PosP one) 78 = (.sub (.mul (.fv 1) (.add (.cst one 0) (.bv 31))) (.sub (.cst one 0) (.bv 31))) from by krefl]
  simp only [SE.eval, Pos_31 h b l w, fP1 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Pos_81 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 81 = posF (tlP l w) 2 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 81, show stopAt PosN (PosP one) 81 = (.sub (.mul (.fv 2) (.bv 59)) (.mul (.bv 61) (.mul (.pv 3) (.bv 32)))) from by krefl]
  simp only [SE.eval, Pos_32 h b l w, Pos_59 h b l w, Pos_61 h b l w, fP2 l w, pP3 l w]
  try simp only [posF]
  try ring

theorem Pos_84 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 84 = posF (tlP l w) 3 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 84, show stopAt PosN (PosP one) 84 = (.sub (.mul (.fv 2) (.bv 60)) (.mul (.bv 62) (.mul (.pv 3) (.bv 32)))) from by krefl]
  simp only [SE.eval, Pos_32 h b l w, Pos_60 h b l w, Pos_62 h b l w, fP2 l w, pP3 l w]
  try simp only [posF]
  try ring

theorem Pos_86 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 86 = posF (tlP l w) 4 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 86, show stopAt PosN (PosP one) 86 = (.sub (.mul (.bv 42) (.bv 49)) (.cst one 0)) from by krefl]
  simp only [SE.eval, Pos_42 h b l w, Pos_49 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Pos_88 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 88 = posF (tlP l w) 5 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 88, show stopAt PosN (PosP one) 88 = (.sub (.mul (.bv 46) (.bv 51)) (.cst one 0)) from by krefl]
  simp only [SE.eval, Pos_46 h b l w, Pos_51 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Pos_90 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 90 = posF (tlP l w) 6 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 90, show stopAt PosN (PosP one) 90 = (.sub (.mul (.bv 44) (.bv 53)) (.cst one 0)) from by krefl]
  simp only [SE.eval, Pos_44 h b l w, Pos_53 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Pos_92 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 92 = posF (tlP l w) 7 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 92, show stopAt PosN (PosP one) 92 = (.sub (.mul (.bv 48) (.bv 55)) (.cst one 0)) from by krefl]
  simp only [SE.eval, Pos_48 h b l w, Pos_55 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Pos_96 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 96 = posF (tlP l w) 8 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 96, show stopAt PosN (PosP one) 96 = (.sub (.mul (.bv 57) (.add (.pv 8) (.mul (.pv 9) (.bv 63)))) (.cst one 0)) from by krefl]
  simp only [SE.eval, Pos_57 h b l w, Pos_63 h b l w, pP8 l w, pP9 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Pos_100 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 100 = posF (tlP l w) 9 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 100, show stopAt PosN (PosP one) 100 = (.sub (.mul (.bv 58) (.add (.pv 8) (.mul (.pv 9) (.bv 64)))) (.cst one 0)) from by krefl]
  simp only [SE.eval, Pos_58 h b l w, Pos_64 h b l w, pP8 l w, pP9 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Pos_103 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 103 = posF (tlP l w) 10 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 103, show stopAt PosN (PosP one) 103 = (.sub (.mul (.pv 7) (.mul (.fv 10) (.bv 32))) (.cst one 0)) from by krefl]
  simp only [SE.eval, Pos_32 h b l w, fP10 l w, pP7 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Pos_112 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 112 = posF (tlP l w) 11 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 112, show stopAt PosN (PosP one) 112 = (.add (.mul (.fv 11) (.add (.pv 5) (.cst one 0))) (.mul (.bv 69) (.add (.mul (.bv 66) (.add (.cst one 0) (.bv 63))) (.mul (.bv 68) (.add (.cst one 0) (.bv 64)))))) from by krefl]
  simp only [SE.eval, Pos_63 h b l w, Pos_64 h b l w, Pos_66 h b l w, Pos_68 h b l w, Pos_69 h b l w, fP11 l w, pP5 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Pos_120 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 120 = posF (tlP l w) 12 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 120, show stopAt PosN (PosP one) 120 = (.add (.mul (.fv 12) (.add (.pv 6) (.cst one 0))) (.mul (.bv 70) (.sub (.fv 13) (.add (.mul (.bv 63) (.bv 66)) (.mul (.bv 64) (.bv 68)))))) from by krefl]
  simp only [SE.eval, Pos_63 h b l w, Pos_64 h b l w, Pos_66 h b l w, Pos_68 h b l w, Pos_70 h b l w, fP12 l w, fP13 l w, pP6 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Pos_125 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 125 = (tlP l w).Sg := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 125, show stopAt PosN (PosP one) 125 = (.add (.mul (.pv 11) (.mul (.fv 8) (.bv 66))) (.mul (.pv 12) (.mul (.fv 9) (.bv 68)))) from by krefl]
  simp only [SE.eval, Pos_66 h b l w, Pos_68 h b l w, fP8 l w, fP9 l w, pP11 l w, pP12 l w]
  try simp only [TL.Sg]
  try ring

theorem Pos_128 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 128 = (tlP l w).Sp := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 128, show stopAt PosN (PosP one) 128 = (.add (.mul (.pv 13) (.mul (.fv 8) (.bv 66))) (.mul (.pv 14) (.mul (.fv 9) (.bv 68)))) from by krefl]
  simp only [SE.eval, Pos_66 h b l w, Pos_68 h b l w, fP8 l w, fP9 l w, pP13 l w, pP14 l w]
  try simp only [TL.Sp]
  try ring

theorem Pos_135 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 135 = posF (tlP l w) 13 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 135, show stopAt PosN (PosP one) 135 = (.sub (.add (.fv 11) (.add (.mul (.pv 5) (.mul (.fv 13) (.pv 4))) (.mul (.fv 14) (.pv 5)))) (.add (.fv 12) (.bv 125))) from by krefl]
  simp only [SE.eval, Pos_125 h b l w, fP11 l w, fP12 l w, fP13 l w, fP14 l w, pP4 l w, pP5 l w]
  try simp only [posF]
  try ring

theorem Pos_141 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) 141 = posF (tlP l w) 14 := by
  rw [semAt_stop SC b l w PosN (PosP one) (Pos_nb one) 141, show stopAt PosN (PosP one) 141 = (.sub (.add (.fv 11) (.mul (.fv 13) (.pv 5))) (.add (.bv 128) (.add (.fv 12) (.mul (.fv 14) (.pv 10))))) from by krefl]
  simp only [SE.eval, Pos_128 h b l w, fP11 l w, fP12 l w, fP13 l w, fP14 l w, pP5 l w, pP10 l w]
  try simp only [posF]
  try ring

/-- the named nodes of `PosOutP` -/
def PosOutN : List ℕ := [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 38, 47, 54, 55, 56, 57, 58, 59, 60, 63, 65, 66, 67]

theorem PosOut_nb (one : ℤ) : noBv (PosOutP one) = true := by krefl

theorem PosOut_18 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) 18 = 1 + (tlP l w).t := by
  rw [semAt_stop SC b l w PosOutN (PosOutP one) (PosOut_nb one) 18, show stopAt PosOutN (PosOutP one) 18 = (.add (.fv 2) (.cst one 0)) from by krefl]
  simp only [SE.eval, fP2 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try ring

theorem PosOut_19 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) 19 = (tlP l w).toPt.s2 := by
  rw [semAt_stop SC b l w PosOutN (PosOutP one) (PosOut_nb one) 19, show stopAt PosOutN (PosOutP one) 19 = (.sub (.fv 2) (.fv 3)) from by krefl]
  simp only [SE.eval, fP2 l w, fP3 l w]
  try simp only [Pt.s2]
  try ring

theorem PosOut_20 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) 20 = (tlP l w).toPt.s3 := by
  rw [semAt_stop SC b l w PosOutN (PosOutP one) (PosOut_nb one) 20, show stopAt PosOutN (PosOutP one) 20 = (.add (.fv 2) (.pv 1)) from by krefl]
  simp only [SE.eval, fP2 l w, pP1 l w]
  try simp only [Pt.s3]
  try ring

theorem PosOut_21 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) 21 = (tlP l w).u * (tlP l w).S := by
  rw [semAt_stop SC b l w PosOutN (PosOutP one) (PosOut_nb one) 21, show stopAt PosOutN (PosOutP one) 21 = (.mul (.fv 0) (.fv 3)) from by krefl]
  simp only [SE.eval, fP0 l w, fP3 l w]
  try ring

theorem PosOut_22 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) 22 = (tlP l w).v * (tlP l w).S := by
  rw [semAt_stop SC b l w PosOutN (PosOutP one) (PosOut_nb one) 22, show stopAt PosOutN (PosOutP one) 22 = (.mul (.fv 0) (.pv 1)) from by krefl]
  simp only [SE.eval, fP0 l w, pP1 l w]
  try ring

theorem PosOut_23 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) 23 = (tlP l w).toPt.rho := by
  rw [semAt_stop SC b l w PosOutN (PosOutP one) (PosOut_nb one) 23, show stopAt PosOutN (PosOutP one) 23 = (.add (.fv 3) (.pv 1)) from by krefl]
  simp only [SE.eval, fP3 l w, pP1 l w]
  try simp only [Pt.rho]
  try ring

theorem PosOut_24 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) 24 = (tlP l w).x12^2 := by
  rw [semAt_stop SC b l w PosOutN (PosOutP one) (PosOut_nb one) 24, show stopAt PosOutN (PosOutP one) 24 = (.mul (.fv 4) (.fv 4)) from by krefl]
  simp only [SE.eval, fP4 l w]
  try ring

theorem PosOut_25 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) 25 = (tlP l w).x12^3 := by
  rw [semAt_stop SC b l w PosOutN (PosOutP one) (PosOut_nb one) 25, show stopAt PosOutN (PosOutP one) 25 = (.mul (.fv 4) (.bv 24)) from by krefl]
  simp only [SE.eval, PosOut_24 h b l w, fP4 l w]
  try ring

theorem PosOut_26 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) 26 = (tlP l w).x13^2 := by
  rw [semAt_stop SC b l w PosOutN (PosOutP one) (PosOut_nb one) 26, show stopAt PosOutN (PosOutP one) 26 = (.mul (.fv 5) (.fv 5)) from by krefl]
  simp only [SE.eval, fP5 l w]
  try ring

theorem PosOut_27 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) 27 = (tlP l w).x13^3 := by
  rw [semAt_stop SC b l w PosOutN (PosOutP one) (PosOut_nb one) 27, show stopAt PosOutN (PosOutP one) 27 = (.mul (.fv 5) (.bv 26)) from by krefl]
  simp only [SE.eval, PosOut_26 h b l w, fP5 l w]
  try ring

theorem PosOut_28 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) 28 = (tlP l w).x02^2 := by
  rw [semAt_stop SC b l w PosOutN (PosOutP one) (PosOut_nb one) 28, show stopAt PosOutN (PosOutP one) 28 = (.mul (.fv 6) (.fv 6)) from by krefl]
  simp only [SE.eval, fP6 l w]
  try ring

theorem PosOut_29 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) 29 = (tlP l w).x02^3 := by
  rw [semAt_stop SC b l w PosOutN (PosOutP one) (PosOut_nb one) 29, show stopAt PosOutN (PosOutP one) 29 = (.mul (.fv 6) (.bv 28)) from by krefl]
  simp only [SE.eval, PosOut_28 h b l w, fP6 l w]
  try ring

theorem PosOut_30 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) 30 = (tlP l w).toPt.a12 := by
  rw [semAt_stop SC b l w PosOutN (PosOutP one) (PosOut_nb one) 30, show stopAt PosOutN (PosOutP one) 30 = (.sub (.bv 25) (.pv 2)) from by krefl]
  simp only [SE.eval, PosOut_25 h b l w, pP2 l w]
  try simp only [Pt.a12]
  try ring

theorem PosOut_31 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) 31 = (tlP l w).toPt.a13 := by
  rw [semAt_stop SC b l w PosOutN (PosOutP one) (PosOut_nb one) 31, show stopAt PosOutN (PosOutP one) 31 = (.sub (.bv 27) (.pv 2)) from by krefl]
  simp only [SE.eval, PosOut_27 h b l w, pP2 l w]
  try simp only [Pt.a13]
  try ring

theorem PosOut_32 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) 32 = (tlP l w).toPt.a02 := by
  rw [semAt_stop SC b l w PosOutN (PosOutP one) (PosOut_nb one) 32, show stopAt PosOutN (PosOutP one) 32 = (.add (.pv 2) (.bv 29)) from by krefl]
  simp only [SE.eval, PosOut_29 h b l w, pP2 l w]
  try simp only [Pt.a02]
  try ring

theorem PosOut_33 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) 33 = (tlP l w).a2 := by
  rw [semAt_stop SC b l w PosOutN (PosOutP one) (PosOut_nb one) 33, show stopAt PosOutN (PosOutP one) 33 = (.sub (.bv 19) (.bv 21)) from by krefl]
  simp only [SE.eval, PosOut_19 h b l w, PosOut_21 h b l w]
  try simp only [TL.a2, Pt.s2]
  try ring

theorem PosOut_34 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) 34 = (tlP l w).a3 := by
  rw [semAt_stop SC b l w PosOutN (PosOutP one) (PosOut_nb one) 34, show stopAt PosOutN (PosOutP one) 34 = (.add (.bv 20) (.bv 22)) from by krefl]
  simp only [SE.eval, PosOut_20 h b l w, PosOut_22 h b l w]
  try simp only [TL.a3, Pt.s3]
  try ring

theorem PosOut_36 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) 36 = (tlP l w).toPt.ve2 := by
  rw [semAt_stop SC b l w PosOutN (PosOutP one) (PosOut_nb one) 36, show stopAt PosOutN (PosOutP one) 36 = (.mul (.fv 10) (.mul (.pv 1) (.bv 31))) from by krefl]
  simp only [SE.eval, PosOut_31 h b l w, fP10 l w, pP1 l w]
  try simp only [Pt.ve2]
  try ring

theorem PosOut_38 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) 38 = (tlP l w).toPt.ue3 := by
  rw [semAt_stop SC b l w PosOutN (PosOutP one) (PosOut_nb one) 38, show stopAt PosOutN (PosOutP one) 38 = (.mul (.fv 10) (.mul (.fv 3) (.bv 30))) from by krefl]
  simp only [SE.eval, PosOut_30 h b l w, fP3 l w, fP10 l w]
  try simp only [Pt.ue3]
  try ring

theorem PosOut_47 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) 47 = (tlP l w).Sp := by
  rw [semAt_stop SC b l w PosOutN (PosOutP one) (PosOut_nb one) 47, show stopAt PosOutN (PosOutP one) 47 = (.add (.mul (.pv 13) (.mul (.fv 8) (.bv 36))) (.mul (.pv 14) (.mul (.fv 9) (.bv 38)))) from by krefl]
  simp only [SE.eval, PosOut_36 h b l w, PosOut_38 h b l w, fP8 l w, fP9 l w, pP13 l w, pP14 l w]
  try simp only [TL.Sp]
  try ring

theorem PosOut_54 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) 54 = outF (tlP l w) 0 := by
  rw [semAt_stop SC b l w PosOutN (PosOutP one) (PosOut_nb one) 54, show stopAt PosOutN (PosOutP one) 54 = (.neg (.mul (.bv 18) (.mul (.fv 10) (.mul (.bv 31) (.mul (.bv 32) (.mul (.bv 23) (.mul (.bv 23) (.bv 23)))))))) from by krefl]
  simp only [SE.eval, PosOut_18 h b l w, PosOut_23 h b l w, PosOut_31 h b l w, PosOut_32 h b l w, fP10 l w]
  try simp only [outF]
  try ring

theorem PosOut_55 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) 55 = outF (tlP l w) 1 := by
  rw [semAt_stop SC b l w PosOutN (PosOutP one) (PosOut_nb one) 55, show stopAt PosOutN (PosOutP one) 55 = (.mul (.fv 13) (.mul (.bv 23) (.bv 23))) from by krefl]
  simp only [SE.eval, PosOut_23 h b l w, fP13 l w]
  try simp only [outF]
  try ring

theorem PosOut_56 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) 56 = outF (tlP l w) 2 := by
  rw [semAt_stop SC b l w PosOutN (PosOutP one) (PosOut_nb one) 56, show stopAt PosOutN (PosOutP one) 56 = (.mul (.fv 14) (.mul (.bv 23) (.bv 23))) from by krefl]
  simp only [SE.eval, PosOut_23 h b l w, fP14 l w]
  try simp only [outF]
  try ring

theorem PosOut_57 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) 57 = outF (tlP l w) 3 := by
  rw [semAt_stop SC b l w PosOutN (PosOutP one) (PosOut_nb one) 57, show stopAt PosOutN (PosOutP one) 57 = (.mul (.fv 11) (.mul (.bv 23) (.bv 23))) from by krefl]
  simp only [SE.eval, PosOut_23 h b l w, fP11 l w]
  try simp only [outF]
  try ring

theorem PosOut_58 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) 58 = outF (tlP l w) 4 := by
  rw [semAt_stop SC b l w PosOutN (PosOutP one) (PosOut_nb one) 58, show stopAt PosOutN (PosOutP one) 58 = (.mul (.fv 12) (.mul (.bv 23) (.bv 23))) from by krefl]
  simp only [SE.eval, PosOut_23 h b l w, fP12 l w]
  try simp only [outF]
  try ring

theorem PosOut_59 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) 59 = outF (tlP l w) 5 := by
  rw [semAt_stop SC b l w PosOutN (PosOutP one) (PosOut_nb one) 59, show stopAt PosOutN (PosOutP one) 59 = (.mul (.pv 2) (.mul (.bv 23) (.mul (.bv 23) (.bv 23)))) from by krefl]
  simp only [SE.eval, PosOut_23 h b l w, pP2 l w]
  try simp only [outF]
  try ring

theorem PosOut_60 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) 60 = outF (tlP l w) 6 := by
  rw [semAt_stop SC b l w PosOutN (PosOutP one) (PosOut_nb one) 60, show stopAt PosOutN (PosOutP one) 60 = (.mul (.sub (.fv 13) (.add (.mul (.bv 33) (.bv 36)) (.mul (.bv 34) (.bv 38)))) (.mul (.bv 23) (.bv 23))) from by krefl]
  simp only [SE.eval, PosOut_23 h b l w, PosOut_33 h b l w, PosOut_34 h b l w, PosOut_36 h b l w, PosOut_38 h b l w, fP13 l w]
  try simp only [outF]
  try ring

theorem PosOut_63 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) 63 = outF (tlP l w) 7 := by
  rw [semAt_stop SC b l w PosOutN (PosOutP one) (PosOut_nb one) 63, show stopAt PosOutN (PosOutP one) 63 = (.mul (.mul (.bv 23) (.bv 23)) (.add (.bv 38) (.add (.fv 13) (.bv 36)))) from by krefl]
  simp only [SE.eval, PosOut_23 h b l w, PosOut_36 h b l w, PosOut_38 h b l w, fP13 l w]
  try simp only [outF]
  try ring

theorem PosOut_65 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) 65 = outF (tlP l w) 8 := by
  rw [semAt_stop SC b l w PosOutN (PosOutP one) (PosOut_nb one) 65, show stopAt PosOutN (PosOutP one) 65 = (.mul (.mul (.bv 23) (.bv 23)) (.add (.fv 12) (.bv 47))) from by krefl]
  simp only [SE.eval, PosOut_23 h b l w, PosOut_47 h b l w, fP12 l w]
  try simp only [outF]
  try ring

theorem PosOut_66 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) 66 = outF (tlP l w) 9 := by
  rw [semAt_stop SC b l w PosOutN (PosOutP one) (PosOut_nb one) 66, show stopAt PosOutN (PosOutP one) 66 = (.mul (.bv 36) (.mul (.bv 23) (.bv 23))) from by krefl]
  simp only [SE.eval, PosOut_23 h b l w, PosOut_36 h b l w]
  try simp only [outF]
  try ring

theorem PosOut_67 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) 67 = outF (tlP l w) 10 := by
  rw [semAt_stop SC b l w PosOutN (PosOutP one) (PosOut_nb one) 67, show stopAt PosOutN (PosOutP one) 67 = (.mul (.bv 38) (.mul (.bv 23) (.bv 23))) from by krefl]
  simp only [SE.eval, PosOut_23 h b l w, PosOut_38 h b l w]
  try simp only [outF]
  try ring

/-- output 0 of `PosP` -/
theorem Pos_out0 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) (PosO.getD 0 0) = posF (tlP l w) 0 := Pos_75 h b l w

/-- output 1 of `PosP` -/
theorem Pos_out1 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) (PosO.getD 1 0) = posF (tlP l w) 1 := Pos_78 h b l w

/-- output 2 of `PosP` -/
theorem Pos_out2 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) (PosO.getD 2 0) = posF (tlP l w) 2 := Pos_81 h b l w

/-- output 3 of `PosP` -/
theorem Pos_out3 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) (PosO.getD 3 0) = posF (tlP l w) 3 := Pos_84 h b l w

/-- output 4 of `PosP` -/
theorem Pos_out4 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) (PosO.getD 4 0) = posF (tlP l w) 4 := Pos_86 h b l w

/-- output 5 of `PosP` -/
theorem Pos_out5 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) (PosO.getD 5 0) = posF (tlP l w) 5 := Pos_88 h b l w

/-- output 6 of `PosP` -/
theorem Pos_out6 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) (PosO.getD 6 0) = posF (tlP l w) 6 := Pos_90 h b l w

/-- output 7 of `PosP` -/
theorem Pos_out7 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) (PosO.getD 7 0) = posF (tlP l w) 7 := Pos_92 h b l w

/-- output 8 of `PosP` -/
theorem Pos_out8 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) (PosO.getD 8 0) = posF (tlP l w) 8 := Pos_96 h b l w

/-- output 9 of `PosP` -/
theorem Pos_out9 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) (PosO.getD 9 0) = posF (tlP l w) 9 := Pos_100 h b l w

/-- output 10 of `PosP` -/
theorem Pos_out10 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) (PosO.getD 10 0) = posF (tlP l w) 10 := Pos_103 h b l w

/-- output 11 of `PosP` -/
theorem Pos_out11 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) (PosO.getD 11 0) = posF (tlP l w) 11 := Pos_112 h b l w

/-- output 12 of `PosP` -/
theorem Pos_out12 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) (PosO.getD 12 0) = posF (tlP l w) 12 := Pos_120 h b l w

/-- output 13 of `PosP` -/
theorem Pos_out13 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) (PosO.getD 13 0) = posF (tlP l w) 13 := Pos_135 h b l w

/-- output 14 of `PosP` -/
theorem Pos_out14 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosP one) (PosO.getD 14 0) = posF (tlP l w) 14 := Pos_141 h b l w

/-- output 0 of `PosOutP` -/
theorem PosOut_out0 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) (PosOutO.getD 0 0) = outF (tlP l w) 0 := PosOut_54 h b l w

/-- output 1 of `PosOutP` -/
theorem PosOut_out1 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) (PosOutO.getD 1 0) = outF (tlP l w) 1 := PosOut_55 h b l w

/-- output 2 of `PosOutP` -/
theorem PosOut_out2 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) (PosOutO.getD 2 0) = outF (tlP l w) 2 := PosOut_56 h b l w

/-- output 3 of `PosOutP` -/
theorem PosOut_out3 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) (PosOutO.getD 3 0) = outF (tlP l w) 3 := PosOut_57 h b l w

/-- output 4 of `PosOutP` -/
theorem PosOut_out4 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) (PosOutO.getD 4 0) = outF (tlP l w) 4 := PosOut_58 h b l w

/-- output 5 of `PosOutP` -/
theorem PosOut_out5 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) (PosOutO.getD 5 0) = outF (tlP l w) 5 := PosOut_59 h b l w

/-- output 6 of `PosOutP` -/
theorem PosOut_out6 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) (PosOutO.getD 6 0) = outF (tlP l w) 6 := PosOut_60 h b l w

/-- output 7 of `PosOutP` -/
theorem PosOut_out7 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) (PosOutO.getD 7 0) = outF (tlP l w) 7 := PosOut_63 h b l w

/-- output 8 of `PosOutP` -/
theorem PosOut_out8 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) (PosOutO.getD 8 0) = outF (tlP l w) 8 := PosOut_65 h b l w

/-- output 9 of `PosOutP` -/
theorem PosOut_out9 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) (PosOutO.getD 9 0) = outF (tlP l w) 9 := PosOut_66 h b l w

/-- output 10 of `PosOutP` -/
theorem PosOut_out10 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (PosOutP one) (PosOutO.getD 10 0) = outF (tlP l w) 10 := PosOut_67 h b l w

end P32T

import NamedNodes
import TileBase
import SysR
noncomputable section

set_option autoImplicit false
set_option maxRecDepth 100000

/-! what the programs of `SysR.lean` compute, written by a program: one lemma for each named node -/

namespace P32T

open PTM PT GK F7W P32L Complex

/-- the named nodes of `RspP` -/
def RspN : List ℕ := [43, 45, 47, 49, 51, 53, 55, 57, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 76, 78, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 105, 106, 107, 112, 115, 118, 121, 123, 125, 127, 129, 133, 137, 140, 149, 157, 162, 165, 172, 178, 181, 185, 188, 191, 194, 201, 208, 225, 228, 229, 232, 233, 236, 237, 240, 241, 243, 244, 245, 246, 247, 248, 251, 253, 255, 257, 263, 270, 282, 285, 287, 288, 289, 294, 296, 298, 300, 307, 314, 320, 332, 342, 344, 346, 350, 351, 352, 354, 358, 360, 364, 366, 372, 379, 394, 408, 422, 425, 427, 442, 447]

theorem Rsp_nb (one : ℤ) : noBv (RspP one) = true := by krefl

theorem Rsp_43 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 43 = (tlR l w).c^3 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 43, show stopAt RspN (RspP one) 43 = (.mul (.fv 1) (.mul (.fv 1) (.fv 1))) from by krefl]
  simp only [SE.eval, fR1 l w]
  try ring

theorem Rsp_45 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 45 = (tlR l w).L := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 45, show stopAt RspN (RspP one) 45 = (.add (.cst one 0) (.mul (.pv 2) (.bv 43))) from by krefl]
  simp only [SE.eval, Rsp_43 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlR]
  try ring

theorem Rsp_47 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 47 = (tlR l w).R := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 47, show stopAt RspN (RspP one) 47 = (.add (.cst one 0) (.mul (.pv 3) (.bv 43))) from by krefl]
  simp only [SE.eval, Rsp_43 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlR]
  try ring

theorem Rsp_49 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 49 = (tlR l w).mu := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 49, show stopAt RspN (RspP one) 49 = (.add (.cst one 0) (.mul (.pv 4) (.bv 43))) from by krefl]
  simp only [SE.eval, Rsp_43 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlR]
  try ring

theorem Rsp_51 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 51 = (tlR l w).y0 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 51, show stopAt RspN (RspP one) 51 = (.add (.cst one 0) (.mul (.pv 5) (.bv 43))) from by krefl]
  simp only [SE.eval, Rsp_43 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlR]
  try ring

theorem Rsp_53 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 53 = (tlR l w).y1 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 53, show stopAt RspN (RspP one) 53 = (.add (.cst one 0) (.mul (.pv 6) (.bv 43))) from by krefl]
  simp only [SE.eval, Rsp_43 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlR]
  try ring

theorem Rsp_55 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 55 = (tlR l w).eJ := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 55, show stopAt RspN (RspP one) 55 = (.add (.cst one 0) (.mul (.pv 7) (.bv 43))) from by krefl]
  simp only [SE.eval, Rsp_43 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlR]
  try ring

theorem Rsp_57 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 57 = (tlR l w).N1 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 57, show stopAt RspN (RspP one) 57 = (.add (.cst one 0) (.mul (.pv 8) (.bv 43))) from by krefl]
  simp only [SE.eval, Rsp_43 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlR]
  try ring

theorem Rsp_60 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 60 = (tlR l w).Mp := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 60, show stopAt RspN (RspP one) 60 = (.add (.cst (PT.imul 2 one) 0) (.mul (.pv 9) (.bv 43))) from by krefl]
  simp only [SE.eval, Rsp_43 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlR]
  try ring

theorem Rsp_62 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 62 = (tlR l w).Y1S := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 62, show stopAt RspN (RspP one) 62 = (.add (.cst one 0) (.mul (.pv 10) (.bv 43))) from by krefl]
  simp only [SE.eval, Rsp_43 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlR]
  try ring

theorem Rsp_63 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 63 = (lt2 l w) := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 63, show stopAt RspN (RspP one) 63 = (.mul (.pv 11) (.bv 43)) from by krefl]
  simp only [SE.eval, Rsp_43 h b l w]
  try simp only [lt2, tlR]
  try ring

theorem Rsp_64 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 64 = (lt3 l w) := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 64, show stopAt RspN (RspP one) 64 = (.mul (.pv 12) (.bv 43)) from by krefl]
  simp only [SE.eval, Rsp_43 h b l w]
  try simp only [lt3, tlR]
  try ring

theorem Rsp_65 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 65 = (tlR l w).T^2 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 65, show stopAt RspN (RspP one) 65 = (.mul (.pv 0) (.pv 0)) from by krefl]
  simp only [SE.eval, pR0 l w]
  try ring

theorem Rsp_66 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 66 = 1 + (tlR l w).t := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 66, show stopAt RspN (RspP one) 66 = (.add (.fv 2) (.cst one 0)) from by krefl]
  simp only [SE.eval, fR2 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try ring

theorem Rsp_67 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 67 = (tlR l w).toPt.s2 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 67, show stopAt RspN (RspP one) 67 = (.sub (.fv 2) (.fv 3)) from by krefl]
  simp only [SE.eval, fR2 l w, fR3 l w]
  try simp only [Pt.s2]
  try ring

theorem Rsp_68 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 68 = (tlR l w).toPt.s3 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 68, show stopAt RspN (RspP one) 68 = (.add (.fv 2) (.pv 1)) from by krefl]
  simp only [SE.eval, fR2 l w, pR1 l w]
  try simp only [Pt.s3]
  try ring

theorem Rsp_69 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 69 = 1 + (tlR l w).toPt.s2 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 69, show stopAt RspN (RspP one) 69 = (.add (.cst one 0) (.bv 67)) from by krefl]
  simp only [SE.eval, Rsp_67 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try ring

theorem Rsp_70 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 70 = 1 + (tlR l w).toPt.s3 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 70, show stopAt RspN (RspP one) 70 = (.add (.cst one 0) (.bv 68)) from by krefl]
  simp only [SE.eval, Rsp_68 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try ring

theorem Rsp_71 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 71 = (tlR l w).u * (tlR l w).S := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 71, show stopAt RspN (RspP one) 71 = (.mul (.fv 0) (.fv 3)) from by krefl]
  simp only [SE.eval, fR0 l w, fR3 l w]
  try ring

theorem Rsp_72 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 72 = (tlR l w).v * (tlR l w).S := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 72, show stopAt RspN (RspP one) 72 = (.mul (.fv 0) (.pv 1)) from by krefl]
  simp only [SE.eval, fR0 l w, pR1 l w]
  try ring

theorem Rsp_76 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 76 = ((tlR l w).t - (tlR l w).u)^2 - ((tlR l w).u * (tlR l w).S)^2 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 76, show stopAt RspN (RspP one) 76 = (.sub (.mul (.bv 67) (.bv 67)) (.mul (.bv 71) (.bv 71))) from by krefl]
  simp only [SE.eval, Rsp_67 h b l w, Rsp_71 h b l w]
  try simp only [Pt.s2]
  try ring

theorem Rsp_78 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 78 = (1 + ((tlR l w).t - (tlR l w).u))^2 - ((tlR l w).u * (tlR l w).S)^2 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 78, show stopAt RspN (RspP one) 78 = (.sub (.mul (.bv 69) (.bv 69)) (.mul (.bv 71) (.bv 71))) from by krefl]
  simp only [SE.eval, Rsp_69 h b l w, Rsp_71 h b l w]
  try simp only [Pt.s2]
  try ring

theorem Rsp_80 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 80 = ((tlR l w).t + (tlR l w).v)^2 - ((tlR l w).v * (tlR l w).S)^2 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 80, show stopAt RspN (RspP one) 80 = (.sub (.mul (.bv 68) (.bv 68)) (.mul (.bv 72) (.bv 72))) from by krefl]
  simp only [SE.eval, Rsp_68 h b l w, Rsp_72 h b l w]
  try simp only [Pt.s3]
  try ring

theorem Rsp_82 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 82 = (1 + ((tlR l w).t + (tlR l w).v))^2 - ((tlR l w).v * (tlR l w).S)^2 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 82, show stopAt RspN (RspP one) 82 = (.sub (.mul (.bv 70) (.bv 70)) (.mul (.bv 72) (.bv 72))) from by krefl]
  simp only [SE.eval, Rsp_70 h b l w, Rsp_72 h b l w]
  try simp only [Pt.s3]
  try ring

theorem Rsp_83 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 83 = (tlR l w).toPt.rho := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 83, show stopAt RspN (RspP one) 83 = (.add (.fv 3) (.pv 1)) from by krefl]
  simp only [SE.eval, fR3 l w, pR1 l w]
  try simp only [Pt.rho]
  try ring

theorem Rsp_84 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 84 = (tlR l w).x12^2 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 84, show stopAt RspN (RspP one) 84 = (.mul (.fv 4) (.fv 4)) from by krefl]
  simp only [SE.eval, fR4 l w]
  try ring

theorem Rsp_85 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 85 = (tlR l w).x12^3 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 85, show stopAt RspN (RspP one) 85 = (.mul (.fv 4) (.bv 84)) from by krefl]
  simp only [SE.eval, Rsp_84 h b l w, fR4 l w]
  try ring

theorem Rsp_86 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 86 = (tlR l w).x13^2 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 86, show stopAt RspN (RspP one) 86 = (.mul (.fv 5) (.fv 5)) from by krefl]
  simp only [SE.eval, fR5 l w]
  try ring

theorem Rsp_87 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 87 = (tlR l w).x13^3 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 87, show stopAt RspN (RspP one) 87 = (.mul (.fv 5) (.bv 86)) from by krefl]
  simp only [SE.eval, Rsp_86 h b l w, fR5 l w]
  try ring

theorem Rsp_88 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 88 = (tlR l w).x02^2 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 88, show stopAt RspN (RspP one) 88 = (.mul (.fv 6) (.fv 6)) from by krefl]
  simp only [SE.eval, fR6 l w]
  try ring

theorem Rsp_89 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 89 = (tlR l w).x02^3 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 89, show stopAt RspN (RspP one) 89 = (.mul (.fv 6) (.bv 88)) from by krefl]
  simp only [SE.eval, Rsp_88 h b l w, fR6 l w]
  try ring

theorem Rsp_90 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 90 = (tlR l w).x03^2 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 90, show stopAt RspN (RspP one) 90 = (.mul (.fv 7) (.fv 7)) from by krefl]
  simp only [SE.eval, fR7 l w]
  try ring

theorem Rsp_91 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 91 = (tlR l w).x03^3 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 91, show stopAt RspN (RspP one) 91 = (.mul (.fv 7) (.bv 90)) from by krefl]
  simp only [SE.eval, Rsp_90 h b l w, fR7 l w]
  try ring

theorem Rsp_92 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 92 = (tlR l w).y2^2 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 92, show stopAt RspN (RspP one) 92 = (.mul (.fv 8) (.fv 8)) from by krefl]
  simp only [SE.eval, fR8 l w]
  try ring

theorem Rsp_93 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 93 = (tlR l w).y2^3 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 93, show stopAt RspN (RspP one) 93 = (.mul (.fv 8) (.bv 92)) from by krefl]
  simp only [SE.eval, Rsp_92 h b l w, fR8 l w]
  try ring

theorem Rsp_94 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 94 = (tlR l w).y3^2 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 94, show stopAt RspN (RspP one) 94 = (.mul (.fv 9) (.fv 9)) from by krefl]
  simp only [SE.eval, fR9 l w]
  try ring

theorem Rsp_95 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 95 = (tlR l w).y3^3 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 95, show stopAt RspN (RspP one) 95 = (.mul (.fv 9) (.bv 94)) from by krefl]
  simp only [SE.eval, Rsp_94 h b l w, fR9 l w]
  try ring

theorem Rsp_96 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 96 = (tlR l w).toPt.a12 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 96, show stopAt RspN (RspP one) 96 = (.sub (.bv 85) (.bv 45)) from by krefl]
  simp only [SE.eval, Rsp_45 h b l w, Rsp_85 h b l w]
  try simp only [Pt.a12]
  try ring

theorem Rsp_97 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 97 = (tlR l w).toPt.a13 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 97, show stopAt RspN (RspP one) 97 = (.sub (.bv 87) (.bv 45)) from by krefl]
  simp only [SE.eval, Rsp_45 h b l w, Rsp_87 h b l w]
  try simp only [Pt.a13]
  try ring

theorem Rsp_98 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 98 = (tlR l w).toPt.a02 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 98, show stopAt RspN (RspP one) 98 = (.add (.bv 45) (.bv 89)) from by krefl]
  simp only [SE.eval, Rsp_45 h b l w, Rsp_89 h b l w]
  try simp only [Pt.a02]
  try ring

theorem Rsp_99 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 99 = (tlR l w).toPt.a03 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 99, show stopAt RspN (RspP one) 99 = (.sub (.bv 45) (.bv 91)) from by krefl]
  simp only [SE.eval, Rsp_45 h b l w, Rsp_91 h b l w]
  try simp only [Pt.a03]
  try ring

theorem Rsp_100 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 100 = (tlR l w).a2 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 100, show stopAt RspN (RspP one) 100 = (.sub (.bv 67) (.bv 71)) from by krefl]
  simp only [SE.eval, Rsp_67 h b l w, Rsp_71 h b l w]
  try simp only [TL.a2, Pt.s2]
  try ring

theorem Rsp_101 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 101 = (tlR l w).a3 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 101, show stopAt RspN (RspP one) 101 = (.add (.bv 68) (.bv 72)) from by krefl]
  simp only [SE.eval, Rsp_68 h b l w, Rsp_72 h b l w]
  try simp only [TL.a3, Pt.s3]
  try ring

theorem Rsp_103 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 103 = (tlR l w).toPt.ve2 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 103, show stopAt RspN (RspP one) 103 = (.mul (.fv 10) (.mul (.pv 1) (.bv 97))) from by krefl]
  simp only [SE.eval, Rsp_97 h b l w, fR10 l w, pR1 l w]
  try simp only [Pt.ve2]
  try ring

theorem Rsp_105 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 105 = (tlR l w).toPt.ue3 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 105, show stopAt RspN (RspP one) 105 = (.mul (.fv 10) (.mul (.fv 3) (.bv 96))) from by krefl]
  simp only [SE.eval, Rsp_96 h b l w, fR3 l w, fR10 l w]
  try simp only [Pt.ue3]
  try ring

theorem Rsp_106 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 106 = (tlR l w).y0^2 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 106, show stopAt RspN (RspP one) 106 = (.mul (.bv 51) (.bv 51)) from by krefl]
  simp only [SE.eval, Rsp_51 h b l w]
  try ring

theorem Rsp_107 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 107 = (tlR l w).y1^2 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 107, show stopAt RspN (RspP one) 107 = (.mul (.bv 53) (.bv 53)) from by krefl]
  simp only [SE.eval, Rsp_53 h b l w]
  try ring

theorem Rsp_112 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 112 = posF (tlR l w) 0 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 112, show stopAt RspN (RspP one) 112 = (.sub (.mul (.fv 0) (.add (.cst one 0) (.bv 65))) (.smul 2 (.pv 0))) from by krefl]
  simp only [SE.eval, Rsp_65 h b l w, fR0 l w, pR0 l w, c_one h, c_I h, c_mone h, c_k h, c_z, Int.cast_ofNat]
  try simp only [posF]
  try ring

theorem Rsp_115 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 115 = posF (tlR l w) 1 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 115, show stopAt RspN (RspP one) 115 = (.sub (.mul (.fv 1) (.add (.cst one 0) (.bv 65))) (.sub (.cst one 0) (.bv 65))) from by krefl]
  simp only [SE.eval, Rsp_65 h b l w, fR1 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Rsp_118 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 118 = posF (tlR l w) 2 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 118, show stopAt RspN (RspP one) 118 = (.sub (.mul (.fv 2) (.bv 96)) (.mul (.bv 98) (.mul (.bv 47) (.bv 66)))) from by krefl]
  simp only [SE.eval, Rsp_47 h b l w, Rsp_66 h b l w, Rsp_96 h b l w, Rsp_98 h b l w, fR2 l w]
  try simp only [posF]
  try ring

theorem Rsp_121 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 121 = posF (tlR l w) 3 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 121, show stopAt RspN (RspP one) 121 = (.sub (.mul (.fv 2) (.bv 97)) (.mul (.bv 99) (.mul (.bv 47) (.bv 66)))) from by krefl]
  simp only [SE.eval, Rsp_47 h b l w, Rsp_66 h b l w, Rsp_97 h b l w, Rsp_99 h b l w, fR2 l w]
  try simp only [posF]
  try ring

theorem Rsp_123 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 123 = posF (tlR l w) 4 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 123, show stopAt RspN (RspP one) 123 = (.sub (.mul (.bv 76) (.bv 84)) (.cst one 0)) from by krefl]
  simp only [SE.eval, Rsp_76 h b l w, Rsp_84 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Rsp_125 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 125 = posF (tlR l w) 5 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 125, show stopAt RspN (RspP one) 125 = (.sub (.mul (.bv 80) (.bv 86)) (.cst one 0)) from by krefl]
  simp only [SE.eval, Rsp_80 h b l w, Rsp_86 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Rsp_127 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 127 = posF (tlR l w) 6 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 127, show stopAt RspN (RspP one) 127 = (.sub (.mul (.bv 78) (.bv 88)) (.cst one 0)) from by krefl]
  simp only [SE.eval, Rsp_78 h b l w, Rsp_88 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Rsp_129 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 129 = posF (tlR l w) 7 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 129, show stopAt RspN (RspP one) 129 = (.sub (.mul (.bv 82) (.bv 90)) (.cst one 0)) from by krefl]
  simp only [SE.eval, Rsp_82 h b l w, Rsp_90 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Rsp_133 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 133 = posF (tlR l w) 8 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 133, show stopAt RspN (RspP one) 133 = (.sub (.mul (.bv 92) (.add (.bv 57) (.mul (.bv 60) (.bv 100)))) (.cst one 0)) from by krefl]
  simp only [SE.eval, Rsp_57 h b l w, Rsp_60 h b l w, Rsp_92 h b l w, Rsp_100 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Rsp_137 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 137 = posF (tlR l w) 9 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 137, show stopAt RspN (RspP one) 137 = (.sub (.mul (.bv 94) (.add (.bv 57) (.mul (.bv 60) (.bv 101)))) (.cst one 0)) from by krefl]
  simp only [SE.eval, Rsp_57 h b l w, Rsp_60 h b l w, Rsp_94 h b l w, Rsp_101 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Rsp_140 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 140 = posF (tlR l w) 10 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 140, show stopAt RspN (RspP one) 140 = (.sub (.mul (.bv 55) (.mul (.fv 10) (.bv 66))) (.cst one 0)) from by krefl]
  simp only [SE.eval, Rsp_55 h b l w, Rsp_66 h b l w, fR10 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Rsp_149 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 149 = posF (tlR l w) 11 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 149, show stopAt RspN (RspP one) 149 = (.add (.mul (.fv 11) (.add (.cst one 0) (.bv 51))) (.mul (.bv 106) (.add (.mul (.bv 103) (.add (.cst one 0) (.bv 100))) (.mul (.bv 105) (.add (.cst one 0) (.bv 101)))))) from by krefl]
  simp only [SE.eval, Rsp_51 h b l w, Rsp_100 h b l w, Rsp_101 h b l w, Rsp_103 h b l w, Rsp_105 h b l w, Rsp_106 h b l w, fR11 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Rsp_157 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 157 = posF (tlR l w) 12 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 157, show stopAt RspN (RspP one) 157 = (.add (.mul (.fv 12) (.add (.cst one 0) (.bv 53))) (.mul (.bv 107) (.sub (.fv 13) (.add (.mul (.bv 100) (.bv 103)) (.mul (.bv 101) (.bv 105)))))) from by krefl]
  simp only [SE.eval, Rsp_53 h b l w, Rsp_100 h b l w, Rsp_101 h b l w, Rsp_103 h b l w, Rsp_105 h b l w, Rsp_107 h b l w, fR12 l w, fR13 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Rsp_162 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 162 = (tlR l w).Sg := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 162, show stopAt RspN (RspP one) 162 = (.add (.mul (.pv 13) (.mul (.fv 8) (.bv 103))) (.mul (.pv 14) (.mul (.fv 9) (.bv 105)))) from by krefl]
  simp only [SE.eval, Rsp_103 h b l w, Rsp_105 h b l w, fR8 l w, fR9 l w, pR13 l w, pR14 l w]
  try simp only [TL.Sg]
  try ring

theorem Rsp_165 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 165 = (tlR l w).Sp := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 165, show stopAt RspN (RspP one) 165 = (.add (.mul (.pv 15) (.mul (.fv 8) (.bv 103))) (.mul (.pv 16) (.mul (.fv 9) (.bv 105)))) from by krefl]
  simp only [SE.eval, Rsp_103 h b l w, Rsp_105 h b l w, fR8 l w, fR9 l w, pR15 l w, pR16 l w]
  try simp only [TL.Sp]
  try ring

theorem Rsp_172 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 172 = posF (tlR l w) 13 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 172, show stopAt RspN (RspP one) 172 = (.sub (.add (.fv 11) (.add (.mul (.bv 51) (.mul (.fv 13) (.bv 49))) (.mul (.fv 14) (.bv 51)))) (.add (.fv 12) (.bv 162))) from by krefl]
  simp only [SE.eval, Rsp_49 h b l w, Rsp_51 h b l w, Rsp_162 h b l w, fR11 l w, fR12 l w, fR13 l w, fR14 l w]
  try simp only [posF]
  try ring

theorem Rsp_178 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 178 = posF (tlR l w) 14 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 178, show stopAt RspN (RspP one) 178 = (.sub (.add (.fv 11) (.mul (.fv 13) (.bv 51))) (.add (.bv 165) (.add (.fv 12) (.mul (.fv 14) (.bv 62))))) from by krefl]
  simp only [SE.eval, Rsp_51 h b l w, Rsp_62 h b l w, Rsp_165 h b l w, fR11 l w, fR12 l w, fR13 l w, fR14 l w]
  try simp only [posF]
  try ring

theorem Rsp_181 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 181 = (tlR l w).toPt.om := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 181, show stopAt RspN (RspP one) 181 = (.mul (.bv 43) (.mul (.bv 83) (.bv 83))) from by krefl]
  simp only [SE.eval, Rsp_43 h b l w, Rsp_83 h b l w]
  try simp only [Pt.om]
  try ring

theorem Rsp_185 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 185 = F0 (tlR l w) := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 185, show stopAt RspN (RspP one) 185 = (.mul (.bv 51) (.mul (.bv 106) (.add (.bv 49) (.cst 0 one)))) from by krefl]
  simp only [SE.eval, Rsp_49 h b l w, Rsp_51 h b l w, Rsp_106 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [F0, f0]
  try ring

theorem Rsp_188 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 188 = F1 (tlR l w) := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 188, show stopAt RspN (RspP one) 188 = (.mul (.bv 53) (.mul (.bv 107) (.add (.cst one 0) (.mul (.bv 49) (.cst 0 one))))) from by krefl]
  simp only [SE.eval, Rsp_49 h b l w, Rsp_53 h b l w, Rsp_107 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [F1, f1]
  try ring

theorem Rsp_191 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 191 = F2 (tlR l w) := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 191, show stopAt RspN (RspP one) 191 = (.mul (.bv 93) (.add (.pv 13) (.mul (.pv 15) (.mul (.bv 49) (.cst 0 one))))) from by krefl]
  simp only [SE.eval, Rsp_49 h b l w, Rsp_93 h b l w, pR13 l w, pR15 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [F2, fk]
  try ring

theorem Rsp_194 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 194 = F3 (tlR l w) := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 194, show stopAt RspN (RspP one) 194 = (.mul (.bv 95) (.add (.pv 14) (.mul (.pv 16) (.mul (.bv 49) (.cst 0 one))))) from by krefl]
  simp only [SE.eval, Rsp_49 h b l w, Rsp_95 h b l w, pR14 l w, pR16 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [F3, fk]
  try ring

theorem Rsp_201 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 201 = (PH2 (tlR l w) (lt3 l w)) := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 201, show stopAt RspN (RspP one) 201 = (.add (.mul (.bv 64) (.sub (.bv 191) (.bv 194))) (.add (.mul (.bv 47) (.sub (.bv 191) (.bv 185))) (.sub (.bv 191) (.bv 188)))) from by krefl]
  simp only [SE.eval, Rsp_47 h b l w, Rsp_64 h b l w, Rsp_185 h b l w, Rsp_188 h b l w, Rsp_191 h b l w, Rsp_194 h b l w]
  try simp only [PH2, ph2]
  try ring

theorem Rsp_208 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 208 = (PH3 (tlR l w) (lt2 l w)) := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 208, show stopAt RspN (RspP one) 208 = (.add (.mul (.bv 63) (.sub (.bv 194) (.bv 191))) (.add (.mul (.bv 47) (.sub (.bv 194) (.bv 185))) (.sub (.bv 194) (.bv 188)))) from by krefl]
  simp only [SE.eval, Rsp_47 h b l w, Rsp_63 h b l w, Rsp_185 h b l w, Rsp_188 h b l w, Rsp_191 h b l w, Rsp_194 h b l w]
  try simp only [PH3, ph3]
  try ring

theorem Rsp_225 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 225 = (PH0 (tlR l w)) := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 225, show stopAt RspN (RspP one) 225 = (.add (.mul (.bv 105) (.sub (.bv 185) (.bv 194))) (.add (.mul (.bv 103) (.sub (.bv 185) (.bv 191))) (.add (.mul (.fv 14) (.sub (.cst one 0) (.cst 0 one))) (.add (.mul (.fv 11) (.mul (.add (.bv 49) (.cst 0 one)) (.add (.bv 106) (.add (.cst one 0) (.bv 51))))) (.neg (.mul (.fv 12) (.mul (.add (.cst one 0) (.mul (.bv 49) (.cst 0 one))) (.add (.bv 107) (.add (.cst one 0) (.bv 53)))))))))) from by krefl]
  simp only [SE.eval, Rsp_49 h b l w, Rsp_51 h b l w, Rsp_53 h b l w, Rsp_103 h b l w, Rsp_105 h b l w, Rsp_106 h b l w, Rsp_107 h b l w, Rsp_185 h b l w, Rsp_191 h b l w, Rsp_194 h b l w, fR11 l w, fR12 l w, fR14 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [PH0]
  try ring

theorem Rsp_228 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 228 = d02 (tlR l w).toPt := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 228, show stopAt RspN (RspP one) 228 = (.smul 3 (.mul (.bv 69) (.mul (.bv 88) (.bv 89)))) from by krefl]
  simp only [SE.eval, Rsp_69 h b l w, Rsp_88 h b l w, Rsp_89 h b l w, Int.cast_ofNat]
  try simp only [d02]
  try ring

theorem Rsp_229 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 229 = 3 * (tlR l w).toPt.x02^5 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 229, show stopAt RspN (RspP one) 229 = (.smul 3 (.mul (.bv 88) (.bv 89))) from by krefl]
  simp only [SE.eval, Rsp_88 h b l w, Rsp_89 h b l w, Int.cast_ofNat]
  try ring

theorem Rsp_232 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 232 = d12 (tlR l w).toPt := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 232, show stopAt RspN (RspP one) 232 = (.smul 3 (.mul (.bv 67) (.mul (.bv 84) (.bv 85)))) from by krefl]
  simp only [SE.eval, Rsp_67 h b l w, Rsp_84 h b l w, Rsp_85 h b l w, Int.cast_ofNat]
  try simp only [d12]
  try ring

theorem Rsp_233 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 233 = 3 * (tlR l w).toPt.x12^5 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 233, show stopAt RspN (RspP one) 233 = (.smul 3 (.mul (.bv 84) (.bv 85))) from by krefl]
  simp only [SE.eval, Rsp_84 h b l w, Rsp_85 h b l w, Int.cast_ofNat]
  try ring

theorem Rsp_236 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 236 = d03 (tlR l w).toPt := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 236, show stopAt RspN (RspP one) 236 = (.smul 3 (.mul (.bv 70) (.mul (.bv 90) (.bv 91)))) from by krefl]
  simp only [SE.eval, Rsp_70 h b l w, Rsp_90 h b l w, Rsp_91 h b l w, Int.cast_ofNat]
  try simp only [d03]
  try ring

theorem Rsp_237 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 237 = 3 * (tlR l w).toPt.x03^5 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 237, show stopAt RspN (RspP one) 237 = (.smul 3 (.mul (.bv 90) (.bv 91))) from by krefl]
  simp only [SE.eval, Rsp_90 h b l w, Rsp_91 h b l w, Int.cast_ofNat]
  try ring

theorem Rsp_240 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 240 = d13 (tlR l w).toPt := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 240, show stopAt RspN (RspP one) 240 = (.smul 3 (.mul (.bv 68) (.mul (.bv 86) (.bv 87)))) from by krefl]
  simp only [SE.eval, Rsp_68 h b l w, Rsp_86 h b l w, Rsp_87 h b l w, Int.cast_ofNat]
  try simp only [d13]
  try ring

theorem Rsp_241 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 241 = 3 * (tlR l w).toPt.x13^5 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 241, show stopAt RspN (RspP one) 241 = (.smul 3 (.mul (.bv 86) (.bv 87))) from by krefl]
  simp only [SE.eval, Rsp_86 h b l w, Rsp_87 h b l w, Int.cast_ofNat]
  try ring

theorem Rsp_243 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 243 = V4 (tlR l w).toPt (xn l) := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 243, show stopAt RspN (RspP one) 243 = (.add (.fv 19) (.mul (.fv 21) (.mul (.fv 1) (.fv 1)))) from by krefl]
  simp only [SE.eval, fR1 l w, fx19 l, fx21 l]
  try simp only [V4]
  try ring

theorem Rsp_244 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 244 = (tlR l w).u * (tlR l w).S * (xn l).G := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 244, show stopAt RspN (RspP one) 244 = (.mul (.fv 20) (.bv 71)) from by krefl]
  simp only [SE.eval, Rsp_71 h b l w, fx20 l]
  try ring

theorem Rsp_245 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 245 = (tlR l w).v * (tlR l w).S * (xn l).G := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 245, show stopAt RspN (RspP one) 245 = (.mul (.fv 20) (.bv 72)) from by krefl]
  simp only [SE.eval, Rsp_72 h b l w, fx20 l]
  try ring

theorem Rsp_246 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 246 = (tlR l w).toPt.om * (xn l).L1 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 246, show stopAt RspN (RspP one) 246 = (.mul (.fv 17) (.bv 181)) from by krefl]
  simp only [SE.eval, Rsp_181 h b l w, fx17 l]
  try ring

theorem Rsp_247 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 247 = (tlR l w).toPt.om * (xn l).L2 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 247, show stopAt RspN (RspP one) 247 = (.mul (.fv 18) (.bv 181)) from by krefl]
  simp only [SE.eval, Rsp_181 h b l w, fx18 l]
  try ring

theorem Rsp_248 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 248 = (xn l).U1 + (tlR l w).toPt.om * (xn l).L1 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 248, show stopAt RspN (RspP one) 248 = (.add (.fv 15) (.bv 246)) from by krefl]
  simp only [SE.eval, Rsp_246 h b l w, fx15 l]
  try ring

theorem Rsp_251 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 251 = K20a (tlR l w).toPt (xn l) := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 251, show stopAt RspN (RspP one) 251 = (.add (.bv 244) (.mul (.bv 69) (.bv 248))) from by krefl]
  simp only [SE.eval, Rsp_69 h b l w, Rsp_244 h b l w, Rsp_248 h b l w]
  try simp only [K20a]
  try ring

theorem Rsp_253 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 253 = K21a (tlR l w).toPt (xn l) := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 253, show stopAt RspN (RspP one) 253 = (.add (.bv 244) (.mul (.fv 15) (.bv 67))) from by krefl]
  simp only [SE.eval, Rsp_67 h b l w, Rsp_244 h b l w, fx15 l]
  try simp only [K21a]
  try ring

theorem Rsp_255 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 255 = K30a (tlR l w).toPt (xn l) := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 255, show stopAt RspN (RspP one) 255 = (.sub (.mul (.bv 70) (.bv 248)) (.bv 245)) from by krefl]
  simp only [SE.eval, Rsp_70 h b l w, Rsp_245 h b l w, Rsp_248 h b l w]
  try simp only [K30a]
  try ring

theorem Rsp_257 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 257 = K31a (tlR l w).toPt (xn l) := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 257, show stopAt RspN (RspP one) 257 = (.sub (.mul (.fv 15) (.bv 68)) (.bv 245)) from by krefl]
  simp only [SE.eval, Rsp_68 h b l w, Rsp_245 h b l w, fx15 l]
  try simp only [K31a]
  try ring

theorem Rsp_263 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 263 = X2a (tlR l w).toPt (xn l) := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 263, show stopAt RspN (RspP one) 263 = (.sub (.mul (.bv 47) (.sub (.mul (.bv 228) (.bv 251)) (.mul (.bv 98) (.bv 246)))) (.mul (.bv 232) (.bv 253))) from by krefl]
  simp only [SE.eval, Rsp_47 h b l w, Rsp_98 h b l w, Rsp_228 h b l w, Rsp_232 h b l w, Rsp_246 h b l w, Rsp_251 h b l w, Rsp_253 h b l w]
  try simp only [X2a]
  try ring

theorem Rsp_270 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 270 = X3a (tlR l w).toPt (xn l) := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 270, show stopAt RspN (RspP one) 270 = (.neg (.add (.mul (.bv 47) (.add (.mul (.bv 236) (.bv 255)) (.mul (.bv 99) (.bv 246)))) (.mul (.bv 240) (.bv 257)))) from by krefl]
  simp only [SE.eval, Rsp_47 h b l w, Rsp_99 h b l w, Rsp_236 h b l w, Rsp_240 h b l w, Rsp_246 h b l w, Rsp_255 h b l w, Rsp_257 h b l w]
  try simp only [X3a]
  try ring

theorem Rsp_282 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 282 = linF (tlR l w).toPt (xn l) (PH2 (tlR l w) (lt3 l w)) (PH3 (tlR l w) (lt2 l w)) (PH0 (tlR l w)) 0 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 282, show stopAt RspN (RspP one) 282 = (.add (.smul 2 (.mul (.fv 15) (.mul (.bv 83) (.mul (.bv 96) (.bv 97))))) (.mul (.bv 66) (.add (.mul (.mul (.pv 1) (.bv 97)) (.add (.bv 201) (.smul 2 (.bv 263)))) (.mul (.mul (.fv 3) (.bv 96)) (.add (.bv 208) (.smul 2 (.bv 270))))))) from by krefl]
  simp only [SE.eval, Rsp_66 h b l w, Rsp_83 h b l w, Rsp_96 h b l w, Rsp_97 h b l w, Rsp_201 h b l w, Rsp_208 h b l w, Rsp_263 h b l w, Rsp_270 h b l w, fR3 l w, fx15 l, pR1 l w, Int.cast_ofNat]
  try simp only [linF]
  try ring

theorem Rsp_285 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 285 = P2 (tlR l w).toPt (xn l) := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 285, show stopAt RspN (RspP one) 285 = (.add (.mul (.fv 16) (.pv 1)) (.mul (.fv 3) (.fv 19))) from by krefl]
  simp only [SE.eval, fR3 l w, fx16 l, fx19 l, pR1 l w]
  try simp only [P2]
  try ring

theorem Rsp_287 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 287 = P2p (tlR l w).toPt (xn l) := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 287, show stopAt RspN (RspP one) 287 = (.add (.bv 285) (.mul (.pv 1) (.bv 247))) from by krefl]
  simp only [SE.eval, Rsp_247 h b l w, Rsp_285 h b l w, pR1 l w]
  try simp only [P2p]
  try ring

theorem Rsp_288 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 288 = P3 (xn l) := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 288, show stopAt RspN (RspP one) 288 = (.sub (.fv 16) (.fv 19)) from by krefl]
  simp only [SE.eval, fx16 l, fx19 l]
  try simp only [P3]
  try ring

theorem Rsp_289 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 289 = P3p (tlR l w).toPt (xn l) := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 289, show stopAt RspN (RspP one) 289 = (.add (.bv 247) (.bv 288)) from by krefl]
  simp only [SE.eval, Rsp_247 h b l w, Rsp_288 h b l w]
  try simp only [P3p]
  try ring

theorem Rsp_294 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 294 = K20b (tlR l w).toPt (xn l) := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 294, show stopAt RspN (RspP one) 294 = (.add (.mul (.bv 243) (.mul (.fv 3) (.fv 3))) (.mul (.bv 69) (.bv 287))) from by krefl]
  simp only [SE.eval, Rsp_69 h b l w, Rsp_243 h b l w, Rsp_287 h b l w, fR3 l w]
  try simp only [K20b]
  try ring

theorem Rsp_296 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 296 = K21b (tlR l w).toPt (xn l) := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 296, show stopAt RspN (RspP one) 296 = (.add (.mul (.bv 243) (.mul (.fv 3) (.fv 3))) (.mul (.bv 67) (.bv 285))) from by krefl]
  simp only [SE.eval, Rsp_67 h b l w, Rsp_243 h b l w, Rsp_285 h b l w, fR3 l w]
  try simp only [K21b]
  try ring

theorem Rsp_298 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 298 = K30b (tlR l w).toPt (xn l) := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 298, show stopAt RspN (RspP one) 298 = (.add (.mul (.pv 1) (.bv 243)) (.mul (.bv 70) (.bv 289))) from by krefl]
  simp only [SE.eval, Rsp_70 h b l w, Rsp_243 h b l w, Rsp_289 h b l w, pR1 l w]
  try simp only [K30b]
  try ring

theorem Rsp_300 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 300 = K31b (tlR l w).toPt (xn l) := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 300, show stopAt RspN (RspP one) 300 = (.add (.mul (.pv 1) (.bv 243)) (.mul (.bv 68) (.bv 288))) from by krefl]
  simp only [SE.eval, Rsp_68 h b l w, Rsp_243 h b l w, Rsp_288 h b l w, pR1 l w]
  try simp only [K31b]
  try ring

theorem Rsp_307 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 307 = Y2 (tlR l w).toPt (xn l) := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 307, show stopAt RspN (RspP one) 307 = (.sub (.mul (.bv 47) (.sub (.mul (.bv 228) (.bv 294)) (.mul (.bv 247) (.mul (.pv 1) (.bv 98))))) (.mul (.bv 232) (.bv 296))) from by krefl]
  simp only [SE.eval, Rsp_47 h b l w, Rsp_98 h b l w, Rsp_228 h b l w, Rsp_232 h b l w, Rsp_247 h b l w, Rsp_294 h b l w, Rsp_296 h b l w, pR1 l w]
  try simp only [Y2]
  try ring

theorem Rsp_314 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 314 = Y3 (tlR l w).toPt (xn l) := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 314, show stopAt RspN (RspP one) 314 = (.neg (.add (.mul (.bv 47) (.add (.mul (.bv 236) (.bv 298)) (.mul (.bv 99) (.bv 247)))) (.mul (.bv 240) (.bv 300)))) from by krefl]
  simp only [SE.eval, Rsp_47 h b l w, Rsp_99 h b l w, Rsp_236 h b l w, Rsp_240 h b l w, Rsp_247 h b l w, Rsp_298 h b l w, Rsp_300 h b l w]
  try simp only [Y3]
  try ring

theorem Rsp_320 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 320 = linF (tlR l w).toPt (xn l) (PH2 (tlR l w) (lt3 l w)) (PH3 (tlR l w) (lt2 l w)) (PH0 (tlR l w)) 1 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 320, show stopAt RspN (RspP one) 320 = (.add (.mul (.fv 16) (.mul (.bv 83) (.mul (.bv 96) (.bv 97)))) (.mul (.bv 66) (.add (.mul (.bv 97) (.bv 307)) (.mul (.mul (.fv 3) (.bv 96)) (.bv 314))))) from by krefl]
  simp only [SE.eval, Rsp_66 h b l w, Rsp_83 h b l w, Rsp_96 h b l w, Rsp_97 h b l w, Rsp_307 h b l w, Rsp_314 h b l w, fR3 l w, fx16 l]
  try simp only [linF]
  try ring

theorem Rsp_332 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 332 = linF (tlR l w).toPt (xn l) (PH2 (tlR l w) (lt3 l w)) (PH3 (tlR l w) (lt2 l w)) (PH0 (tlR l w)) 2 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 332, show stopAt RspN (RspP one) 332 = (.add (.bv 225) (.smul 2 (.add (.mul (.bv 105) (.add (.mul (.bv 236) (.bv 255)) (.mul (.bv 99) (.bv 248)))) (.add (.mul (.fv 17) (.add (.bv 45) (.cst (PT.imul 2 one) 0))) (.mul (.bv 103) (.sub (.mul (.bv 98) (.bv 248)) (.mul (.bv 228) (.bv 251)))))))) from by krefl]
  simp only [SE.eval, Rsp_45 h b l w, Rsp_98 h b l w, Rsp_99 h b l w, Rsp_103 h b l w, Rsp_105 h b l w, Rsp_225 h b l w, Rsp_228 h b l w, Rsp_236 h b l w, Rsp_248 h b l w, Rsp_251 h b l w, Rsp_255 h b l w, fx17 l, c_one h, c_I h, c_mone h, c_k h, c_z, Int.cast_ofNat]
  try simp only [linF]
  try ring

theorem Rsp_342 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 342 = linF (tlR l w).toPt (xn l) (PH2 (tlR l w) (lt3 l w)) (PH3 (tlR l w) (lt2 l w)) (PH0 (tlR l w)) 3 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 342, show stopAt RspN (RspP one) 342 = (.add (.mul (.bv 105) (.add (.mul (.bv 236) (.bv 298)) (.mul (.bv 99) (.bv 289)))) (.add (.mul (.fv 18) (.add (.bv 45) (.cst (PT.imul 2 one) 0))) (.mul (.sub (.mul (.bv 98) (.bv 287)) (.mul (.bv 228) (.bv 294))) (.mul (.fv 10) (.bv 97))))) from by krefl]
  simp only [SE.eval, Rsp_45 h b l w, Rsp_97 h b l w, Rsp_98 h b l w, Rsp_99 h b l w, Rsp_105 h b l w, Rsp_228 h b l w, Rsp_236 h b l w, Rsp_287 h b l w, Rsp_289 h b l w, Rsp_294 h b l w, Rsp_298 h b l w, fR10 l w, fx18 l, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [linF]
  try ring

theorem Rsp_344 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 344 = (un (tlR l w).toPt (xn l)).U := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 344, show stopAt RspN (RspP one) 344 = (.add (.mul (.fv 16) (.pv 1)) (.mul (.fv 0) (.fv 15))) from by krefl]
  simp only [SE.eval, fR0 l w, fx15 l, fx16 l, pR1 l w]
  try simp only [un]
  try ring

theorem Rsp_346 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 346 = oL (tlR l w).toPt (un (tlR l w).toPt (xn l)) := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 346, show stopAt RspN (RspP one) 346 = (.add (.mul (.pv 1) (.bv 247)) (.mul (.fv 0) (.bv 246))) from by krefl]
  simp only [SE.eval, Rsp_246 h b l w, Rsp_247 h b l w, fR0 l w, pR1 l w]
  try simp only [oL, un]
  try ring

theorem Rsp_350 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 350 = Nu2 (tlR l w).toPt (un (tlR l w).toPt (xn l)) := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 350, show stopAt RspN (RspP one) 350 = (.add (.mul (.fv 20) (.mul (.fv 0) (.fv 0))) (.mul (.fv 3) (.bv 243))) from by krefl]
  simp only [SE.eval, Rsp_243 h b l w, fR0 l w, fR3 l w, fx20 l]
  try simp only [Nu2, Vv, V4, un_W, un_G, un_Q]
  try ring

theorem Rsp_351 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 351 = Nu3 (tlR l w).toPt (un (tlR l w).toPt (xn l)) := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 351, show stopAt RspN (RspP one) 351 = (.sub (.mul (.fv 20) (.mul (.fv 0) (.fv 0))) (.mul (.pv 1) (.bv 243))) from by krefl]
  simp only [SE.eval, Rsp_243 h b l w, fR0 l w, fx20 l, pR1 l w]
  try simp only [Nu3, Vv, V4, un_W, un_G, un_Q]
  try ring

theorem Rsp_352 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 352 = (un (tlR l w).toPt (xn l)).U + (tlR l w).u * (xn l).W := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 352, show stopAt RspN (RspP one) 352 = (.add (.mul (.fv 3) (.fv 19)) (.bv 344)) from by krefl]
  simp only [SE.eval, Rsp_344 h b l w, fR3 l w, fx19 l]
  try ring

theorem Rsp_354 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 354 = (un (tlR l w).toPt (xn l)).U - (tlR l w).v * (xn l).W := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 354, show stopAt RspN (RspP one) 354 = (.sub (.bv 344) (.mul (.fv 19) (.pv 1))) from by krefl]
  simp only [SE.eval, Rsp_344 h b l w, fx19 l, pR1 l w]
  try ring

theorem Rsp_358 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 358 = K20 (tlR l w).toPt (un (tlR l w).toPt (xn l)) := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 358, show stopAt RspN (RspP one) 358 = (.add (.mul (.bv 69) (.add (.bv 346) (.bv 352))) (.mul (.fv 3) (.bv 350))) from by krefl]
  simp only [SE.eval, Rsp_69 h b l w, Rsp_346 h b l w, Rsp_350 h b l w, Rsp_352 h b l w, fR3 l w]
  try simp only [K20, un_W]
  try ring

theorem Rsp_360 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 360 = K21 (tlR l w).toPt (un (tlR l w).toPt (xn l)) := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 360, show stopAt RspN (RspP one) 360 = (.add (.mul (.fv 3) (.bv 350)) (.mul (.bv 67) (.bv 352))) from by krefl]
  simp only [SE.eval, Rsp_67 h b l w, Rsp_350 h b l w, Rsp_352 h b l w, fR3 l w]
  try simp only [K21, un_W]
  try ring

theorem Rsp_364 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 364 = K30 (tlR l w).toPt (un (tlR l w).toPt (xn l)) := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 364, show stopAt RspN (RspP one) 364 = (.sub (.mul (.bv 70) (.add (.bv 346) (.bv 354))) (.mul (.pv 1) (.bv 351))) from by krefl]
  simp only [SE.eval, Rsp_70 h b l w, Rsp_346 h b l w, Rsp_351 h b l w, Rsp_354 h b l w, pR1 l w]
  try simp only [K30, un_W]
  try ring

theorem Rsp_366 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 366 = K31 (tlR l w).toPt (un (tlR l w).toPt (xn l)) := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 366, show stopAt RspN (RspP one) 366 = (.sub (.mul (.bv 68) (.bv 354)) (.mul (.pv 1) (.bv 351))) from by krefl]
  simp only [SE.eval, Rsp_68 h b l w, Rsp_351 h b l w, Rsp_354 h b l w, pR1 l w]
  try simp only [K31, un_W]
  try ring

theorem Rsp_372 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 372 = X2 (tlR l w).toPt (un (tlR l w).toPt (xn l)) := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 372, show stopAt RspN (RspP one) 372 = (.sub (.mul (.bv 47) (.sub (.mul (.bv 228) (.bv 358)) (.mul (.bv 98) (.bv 346)))) (.mul (.bv 232) (.bv 360))) from by krefl]
  simp only [SE.eval, Rsp_47 h b l w, Rsp_98 h b l w, Rsp_228 h b l w, Rsp_232 h b l w, Rsp_346 h b l w, Rsp_358 h b l w, Rsp_360 h b l w]
  try simp only [X2, d02, d12]
  try ring

theorem Rsp_379 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 379 = X3 (tlR l w).toPt (un (tlR l w).toPt (xn l)) := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 379, show stopAt RspN (RspP one) 379 = (.neg (.add (.mul (.bv 47) (.add (.mul (.bv 236) (.bv 364)) (.mul (.bv 99) (.bv 346)))) (.mul (.bv 240) (.bv 366)))) from by krefl]
  simp only [SE.eval, Rsp_47 h b l w, Rsp_99 h b l w, Rsp_236 h b l w, Rsp_240 h b l w, Rsp_346 h b l w, Rsp_364 h b l w, Rsp_366 h b l w]
  try simp only [X3, d03, d13]
  try ring

theorem Rsp_394 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 394 = linF (tlR l w).toPt (xn l) (PH2 (tlR l w) (lt3 l w)) (PH3 (tlR l w) (lt2 l w)) (PH0 (tlR l w)) 4 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 394, show stopAt RspN (RspP one) 394 = (.sub (.sub (.mul (.bv 97) (.add (.smul 2 (.bv 372)) (.mul (.fv 0) (.bv 201)))) (.mul (.bv 96) (.add (.smul 2 (.bv 379)) (.mul (.fv 0) (.bv 208))))) (.smul 6 (.mul (.fv 21) (.mul (.bv 96) (.mul (.fv 10) (.mul (.bv 83) (.bv 97))))))) from by krefl]
  simp only [SE.eval, Rsp_83 h b l w, Rsp_96 h b l w, Rsp_97 h b l w, Rsp_201 h b l w, Rsp_208 h b l w, Rsp_372 h b l w, Rsp_379 h b l w, fR0 l w, fR10 l w, fx21 l, Int.cast_ofNat]
  try simp only [linF]
  try ring

theorem Rsp_408 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 408 = linF (tlR l w).toPt (xn l) (PH2 (tlR l w) (lt3 l w)) (PH3 (tlR l w) (lt2 l w)) (PH0 (tlR l w)) 5 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 408, show stopAt RspN (RspP one) 408 = (.sub (.smul 2 (.mul (.fv 20) (.bv 96))) (.mul (.bv 66) (.add (.bv 201) (.add (.smul 2 (.mul (.fv 3) (.sub (.mul (.bv 358) (.mul (.bv 47) (.bv 229))) (.mul (.bv 233) (.bv 360))))) (.smul 6 (.mul (.fv 21) (.bv 105))))))) from by krefl]
  simp only [SE.eval, Rsp_47 h b l w, Rsp_66 h b l w, Rsp_96 h b l w, Rsp_105 h b l w, Rsp_201 h b l w, Rsp_229 h b l w, Rsp_233 h b l w, Rsp_358 h b l w, Rsp_360 h b l w, fR3 l w, fx20 l, fx21 l, Int.cast_ofNat]
  try simp only [linF]
  try ring

theorem Rsp_422 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 422 = linF (tlR l w).toPt (xn l) (PH2 (tlR l w) (lt3 l w)) (PH3 (tlR l w) (lt2 l w)) (PH0 (tlR l w)) 6 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 422, show stopAt RspN (RspP one) 422 = (.sub (.smul 2 (.mul (.fv 20) (.bv 97))) (.mul (.bv 66) (.add (.bv 208) (.sub (.smul 2 (.mul (.pv 1) (.add (.mul (.bv 364) (.mul (.bv 47) (.bv 237))) (.mul (.bv 241) (.bv 366))))) (.smul 6 (.mul (.fv 21) (.bv 103))))))) from by krefl]
  simp only [SE.eval, Rsp_47 h b l w, Rsp_66 h b l w, Rsp_97 h b l w, Rsp_103 h b l w, Rsp_208 h b l w, Rsp_237 h b l w, Rsp_241 h b l w, Rsp_364 h b l w, Rsp_366 h b l w, fx20 l, fx21 l, pR1 l w, Int.cast_ofNat]
  try simp only [linF]
  try ring

theorem Rsp_425 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 425 = (tlR l w).toPt.ve2 * (PH2 (tlR l w) (lt3 l w)) + (tlR l w).toPt.ue3 * (PH3 (tlR l w) (lt2 l w)) := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 425, show stopAt RspN (RspP one) 425 = (.add (.mul (.bv 103) (.bv 201)) (.mul (.bv 105) (.bv 208))) from by krefl]
  simp only [SE.eval, Rsp_103 h b l w, Rsp_105 h b l w, Rsp_201 h b l w, Rsp_208 h b l w]
  try ring

theorem Rsp_427 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 427 = (tlR l w).toPt.R * (tlR l w).toPt.om * (PH0 (tlR l w)) := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 427, show stopAt RspN (RspP one) 427 = (.mul (.bv 225) (.mul (.bv 47) (.bv 181))) from by krefl]
  simp only [SE.eval, Rsp_47 h b l w, Rsp_181 h b l w, Rsp_225 h b l w]
  try ring

theorem Rsp_442 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 442 = linF (tlR l w).toPt (xn l) (PH2 (tlR l w) (lt3 l w)) (PH3 (tlR l w) (lt2 l w)) (PH0 (tlR l w)) 7 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 442, show stopAt RspN (RspP one) 442 = (.sub (.sub (.add (.mul (.add (.bv 243) (.mul (.fv 0) (.fv 19))) (.mul (.fv 3) (.sub (.mul (.bv 201) (.mul (.fv 10) (.bv 97))) (.mul (.bv 208) (.mul (.fv 10) (.bv 96)))))) (.mul (.fv 16) (.mul (.fv 0) (.bv 425)))) (.mul (.fv 18) (.mul (.fv 0) (.bv 427)))) (.fv 22)) from by krefl]
  simp only [SE.eval, Rsp_96 h b l w, Rsp_97 h b l w, Rsp_201 h b l w, Rsp_208 h b l w, Rsp_243 h b l w, Rsp_425 h b l w, Rsp_427 h b l w, fR0 l w, fR3 l w, fR10 l w, fx16 l, fx18 l, fx19 l, fx22 l]
  try simp only [linF]
  try ring

theorem Rsp_447 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) 447 = linF (tlR l w).toPt (xn l) (PH2 (tlR l w) (lt3 l w)) (PH3 (tlR l w) (lt2 l w)) (PH0 (tlR l w)) 8 := by
  rw [semAt_stop SC b l w RspN (RspP one) (Rsp_nb one) 447, show stopAt RspN (RspP one) 447 = (.sub (.sub (.mul (.bv 425) (.add (.fv 15) (.fv 20))) (.mul (.fv 17) (.bv 427))) (.fv 23)) from by krefl]
  simp only [SE.eval, Rsp_425 h b l w, Rsp_427 h b l w, fx15 l, fx17 l, fx20 l, fx23 l]
  try simp only [linF]
  try ring

/-- the named nodes of `RspOutP` -/
def RspOutN : List ℕ := [16, 18, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 43, 45, 48, 51, 54, 57, 78, 88, 93, 96, 99, 102, 103]

theorem RspOut_nb (one : ℤ) : noBv (RspOutP one) = true := by krefl

theorem RspOut_9 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) 9 = (xn l).oA := by
  rw [semAt_stop SC b l w RspOutN (RspOutP one) (RspOut_nb one) 9, show stopAt RspOutN (RspOutP one) 9 = (.fv 22) from by krefl]
  simp only [SE.eval, fx22 l]
  try ring

theorem RspOut_10 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) 10 = (xn l).oB := by
  rw [semAt_stop SC b l w RspOutN (RspOutP one) (RspOut_nb one) 10, show stopAt RspOutN (RspOutP one) 10 = (.fv 23) from by krefl]
  simp only [SE.eval, fx23 l]
  try ring

theorem RspOut_14 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) 14 = 1 := by
  rw [semAt_stop SC b l w RspOutN (RspOutP one) (RspOut_nb one) 14, show stopAt RspOutN (RspOutP one) 14 = (.cst one 0) from by krefl]
  simp only [SE.eval, c_one h, c_I h, c_mone h, c_k h, c_z]
  try ring

theorem RspOut_16 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) 16 = (tlR l w).c^3 := by
  rw [semAt_stop SC b l w RspOutN (RspOutP one) (RspOut_nb one) 16, show stopAt RspOutN (RspOutP one) 16 = (.mul (.fv 1) (.mul (.fv 1) (.fv 1))) from by krefl]
  simp only [SE.eval, fR1 l w]
  try ring

theorem RspOut_18 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) 18 = (tlR l w).L := by
  rw [semAt_stop SC b l w RspOutN (RspOutP one) (RspOut_nb one) 18, show stopAt RspOutN (RspOutP one) 18 = (.add (.cst one 0) (.mul (.pv 2) (.bv 16))) from by krefl]
  simp only [SE.eval, RspOut_16 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlR]
  try ring

theorem RspOut_20 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) 20 = (tlR l w).R := by
  rw [semAt_stop SC b l w RspOutN (RspOutP one) (RspOut_nb one) 20, show stopAt RspOutN (RspOutP one) 20 = (.add (.cst one 0) (.mul (.pv 3) (.bv 16))) from by krefl]
  simp only [SE.eval, RspOut_16 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlR]
  try ring

theorem RspOut_22 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) 22 = 1 + (tlR l w).t := by
  rw [semAt_stop SC b l w RspOutN (RspOutP one) (RspOut_nb one) 22, show stopAt RspOutN (RspOutP one) 22 = (.add (.fv 2) (.cst one 0)) from by krefl]
  simp only [SE.eval, fR2 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try ring

theorem RspOut_23 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) 23 = (tlR l w).toPt.s2 := by
  rw [semAt_stop SC b l w RspOutN (RspOutP one) (RspOut_nb one) 23, show stopAt RspOutN (RspOutP one) 23 = (.sub (.fv 2) (.fv 3)) from by krefl]
  simp only [SE.eval, fR2 l w, fR3 l w]
  try simp only [Pt.s2]
  try ring

theorem RspOut_24 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) 24 = (tlR l w).toPt.s3 := by
  rw [semAt_stop SC b l w RspOutN (RspOutP one) (RspOut_nb one) 24, show stopAt RspOutN (RspOutP one) 24 = (.add (.fv 2) (.pv 1)) from by krefl]
  simp only [SE.eval, fR2 l w, pR1 l w]
  try simp only [Pt.s3]
  try ring

theorem RspOut_25 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) 25 = 1 + (tlR l w).toPt.s2 := by
  rw [semAt_stop SC b l w RspOutN (RspOutP one) (RspOut_nb one) 25, show stopAt RspOutN (RspOutP one) 25 = (.add (.cst one 0) (.bv 23)) from by krefl]
  simp only [SE.eval, RspOut_23 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try ring

theorem RspOut_26 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) 26 = 1 + (tlR l w).toPt.s3 := by
  rw [semAt_stop SC b l w RspOutN (RspOutP one) (RspOut_nb one) 26, show stopAt RspOutN (RspOutP one) 26 = (.add (.cst one 0) (.bv 24)) from by krefl]
  simp only [SE.eval, RspOut_24 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try ring

theorem RspOut_27 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) 27 = (tlR l w).toPt.rho := by
  rw [semAt_stop SC b l w RspOutN (RspOutP one) (RspOut_nb one) 27, show stopAt RspOutN (RspOutP one) 27 = (.add (.fv 3) (.pv 1)) from by krefl]
  simp only [SE.eval, fR3 l w, pR1 l w]
  try simp only [Pt.rho]
  try ring

theorem RspOut_28 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) 28 = (tlR l w).x12^2 := by
  rw [semAt_stop SC b l w RspOutN (RspOutP one) (RspOut_nb one) 28, show stopAt RspOutN (RspOutP one) 28 = (.mul (.fv 4) (.fv 4)) from by krefl]
  simp only [SE.eval, fR4 l w]
  try ring

theorem RspOut_29 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) 29 = (tlR l w).x12^3 := by
  rw [semAt_stop SC b l w RspOutN (RspOutP one) (RspOut_nb one) 29, show stopAt RspOutN (RspOutP one) 29 = (.mul (.fv 4) (.bv 28)) from by krefl]
  simp only [SE.eval, RspOut_28 h b l w, fR4 l w]
  try ring

theorem RspOut_30 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) 30 = (tlR l w).x13^2 := by
  rw [semAt_stop SC b l w RspOutN (RspOutP one) (RspOut_nb one) 30, show stopAt RspOutN (RspOutP one) 30 = (.mul (.fv 5) (.fv 5)) from by krefl]
  simp only [SE.eval, fR5 l w]
  try ring

theorem RspOut_31 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) 31 = (tlR l w).x13^3 := by
  rw [semAt_stop SC b l w RspOutN (RspOutP one) (RspOut_nb one) 31, show stopAt RspOutN (RspOutP one) 31 = (.mul (.fv 5) (.bv 30)) from by krefl]
  simp only [SE.eval, RspOut_30 h b l w, fR5 l w]
  try ring

theorem RspOut_32 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) 32 = (tlR l w).x02^2 := by
  rw [semAt_stop SC b l w RspOutN (RspOutP one) (RspOut_nb one) 32, show stopAt RspOutN (RspOutP one) 32 = (.mul (.fv 6) (.fv 6)) from by krefl]
  simp only [SE.eval, fR6 l w]
  try ring

theorem RspOut_33 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) 33 = (tlR l w).x02^3 := by
  rw [semAt_stop SC b l w RspOutN (RspOutP one) (RspOut_nb one) 33, show stopAt RspOutN (RspOutP one) 33 = (.mul (.fv 6) (.bv 32)) from by krefl]
  simp only [SE.eval, RspOut_32 h b l w, fR6 l w]
  try ring

theorem RspOut_34 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) 34 = (tlR l w).x03^2 := by
  rw [semAt_stop SC b l w RspOutN (RspOutP one) (RspOut_nb one) 34, show stopAt RspOutN (RspOutP one) 34 = (.mul (.fv 7) (.fv 7)) from by krefl]
  simp only [SE.eval, fR7 l w]
  try ring

theorem RspOut_35 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) 35 = (tlR l w).x03^3 := by
  rw [semAt_stop SC b l w RspOutN (RspOutP one) (RspOut_nb one) 35, show stopAt RspOutN (RspOutP one) 35 = (.mul (.fv 7) (.bv 34)) from by krefl]
  simp only [SE.eval, RspOut_34 h b l w, fR7 l w]
  try ring

theorem RspOut_36 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) 36 = (tlR l w).toPt.a12 := by
  rw [semAt_stop SC b l w RspOutN (RspOutP one) (RspOut_nb one) 36, show stopAt RspOutN (RspOutP one) 36 = (.sub (.bv 29) (.bv 18)) from by krefl]
  simp only [SE.eval, RspOut_18 h b l w, RspOut_29 h b l w]
  try simp only [Pt.a12]
  try ring

theorem RspOut_37 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) 37 = (tlR l w).toPt.a13 := by
  rw [semAt_stop SC b l w RspOutN (RspOutP one) (RspOut_nb one) 37, show stopAt RspOutN (RspOutP one) 37 = (.sub (.bv 31) (.bv 18)) from by krefl]
  simp only [SE.eval, RspOut_18 h b l w, RspOut_31 h b l w]
  try simp only [Pt.a13]
  try ring

theorem RspOut_38 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) 38 = (tlR l w).toPt.a02 := by
  rw [semAt_stop SC b l w RspOutN (RspOutP one) (RspOut_nb one) 38, show stopAt RspOutN (RspOutP one) 38 = (.add (.bv 18) (.bv 33)) from by krefl]
  simp only [SE.eval, RspOut_18 h b l w, RspOut_33 h b l w]
  try simp only [Pt.a02]
  try ring

theorem RspOut_39 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) 39 = (tlR l w).toPt.a03 := by
  rw [semAt_stop SC b l w RspOutN (RspOutP one) (RspOut_nb one) 39, show stopAt RspOutN (RspOutP one) 39 = (.sub (.bv 18) (.bv 35)) from by krefl]
  simp only [SE.eval, RspOut_18 h b l w, RspOut_35 h b l w]
  try simp only [Pt.a03]
  try ring

theorem RspOut_41 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) 41 = (tlR l w).toPt.ve2 := by
  rw [semAt_stop SC b l w RspOutN (RspOutP one) (RspOut_nb one) 41, show stopAt RspOutN (RspOutP one) 41 = (.mul (.fv 10) (.mul (.pv 1) (.bv 37))) from by krefl]
  simp only [SE.eval, RspOut_37 h b l w, fR10 l w, pR1 l w]
  try simp only [Pt.ve2]
  try ring

theorem RspOut_43 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) 43 = (tlR l w).toPt.ue3 := by
  rw [semAt_stop SC b l w RspOutN (RspOutP one) (RspOut_nb one) 43, show stopAt RspOutN (RspOutP one) 43 = (.mul (.fv 10) (.mul (.fv 3) (.bv 36))) from by krefl]
  simp only [SE.eval, RspOut_36 h b l w, fR3 l w, fR10 l w]
  try simp only [Pt.ue3]
  try ring

theorem RspOut_45 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) 45 = (tlR l w).toPt.om := by
  rw [semAt_stop SC b l w RspOutN (RspOutP one) (RspOut_nb one) 45, show stopAt RspOutN (RspOutP one) 45 = (.mul (.bv 16) (.mul (.bv 27) (.bv 27))) from by krefl]
  simp only [SE.eval, RspOut_16 h b l w, RspOut_27 h b l w]
  try simp only [Pt.om]
  try ring

theorem RspOut_48 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) 48 = d02 (tlR l w).toPt := by
  rw [semAt_stop SC b l w RspOutN (RspOutP one) (RspOut_nb one) 48, show stopAt RspOutN (RspOutP one) 48 = (.smul 3 (.mul (.bv 25) (.mul (.bv 32) (.bv 33)))) from by krefl]
  simp only [SE.eval, RspOut_25 h b l w, RspOut_32 h b l w, RspOut_33 h b l w, Int.cast_ofNat]
  try simp only [d02]
  try ring

theorem RspOut_51 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) 51 = d12 (tlR l w).toPt := by
  rw [semAt_stop SC b l w RspOutN (RspOutP one) (RspOut_nb one) 51, show stopAt RspOutN (RspOutP one) 51 = (.smul 3 (.mul (.bv 23) (.mul (.bv 28) (.bv 29)))) from by krefl]
  simp only [SE.eval, RspOut_23 h b l w, RspOut_28 h b l w, RspOut_29 h b l w, Int.cast_ofNat]
  try simp only [d12]
  try ring

theorem RspOut_54 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) 54 = d03 (tlR l w).toPt := by
  rw [semAt_stop SC b l w RspOutN (RspOutP one) (RspOut_nb one) 54, show stopAt RspOutN (RspOutP one) 54 = (.smul 3 (.mul (.bv 26) (.mul (.bv 34) (.bv 35)))) from by krefl]
  simp only [SE.eval, RspOut_26 h b l w, RspOut_34 h b l w, RspOut_35 h b l w, Int.cast_ofNat]
  try simp only [d03]
  try ring

theorem RspOut_57 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) 57 = d13 (tlR l w).toPt := by
  rw [semAt_stop SC b l w RspOutN (RspOutP one) (RspOut_nb one) 57, show stopAt RspOutN (RspOutP one) 57 = (.smul 3 (.mul (.bv 24) (.mul (.bv 30) (.bv 31)))) from by krefl]
  simp only [SE.eval, RspOut_24 h b l w, RspOut_30 h b l w, RspOut_31 h b l w, Int.cast_ofNat]
  try simp only [d13]
  try ring

theorem RspOut_78 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) 78 = dA (tlR l w).toPt := by
  rw [semAt_stop SC b l w RspOutN (RspOutP one) (RspOut_nb one) 78, show stopAt RspOutN (RspOutP one) 78 = (.add (.smul 2 (.mul (.bv 27) (.mul (.bv 36) (.bv 37)))) (.smul 2 (.mul (.bv 22) (.add (.mul (.mul (.pv 1) (.bv 37)) (.sub (.mul (.bv 25) (.mul (.bv 20) (.bv 48))) (.mul (.bv 23) (.bv 51)))) (.neg (.mul (.mul (.fv 3) (.bv 36)) (.add (.mul (.bv 26) (.mul (.bv 20) (.bv 54))) (.mul (.bv 24) (.bv 57))))))))) from by krefl]
  simp only [SE.eval, RspOut_20 h b l w, RspOut_22 h b l w, RspOut_23 h b l w, RspOut_24 h b l w, RspOut_25 h b l w, RspOut_26 h b l w, RspOut_27 h b l w, RspOut_36 h b l w, RspOut_37 h b l w, RspOut_48 h b l w, RspOut_51 h b l w, RspOut_54 h b l w, RspOut_57 h b l w, fR3 l w, pR1 l w, Int.cast_ofNat]
  try simp only [dA]
  try ring

theorem RspOut_88 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) 88 = dB (tlR l w).toPt := by
  rw [semAt_stop SC b l w RspOutN (RspOutP one) (RspOut_nb one) 88, show stopAt RspOutN (RspOutP one) 88 = (.smul 2 (.mul (.bv 22) (.mul (.mul (.bv 20) (.bv 45)) (.sub (.mul (.mul (.pv 1) (.bv 37)) (.sub (.mul (.bv 25) (.bv 48)) (.bv 38))) (.mul (.mul (.fv 3) (.bv 36)) (.add (.bv 39) (.mul (.bv 26) (.bv 54)))))))) from by krefl]
  simp only [SE.eval, RspOut_20 h b l w, RspOut_22 h b l w, RspOut_25 h b l w, RspOut_26 h b l w, RspOut_36 h b l w, RspOut_37 h b l w, RspOut_38 h b l w, RspOut_39 h b l w, RspOut_45 h b l w, RspOut_48 h b l w, RspOut_54 h b l w, fR3 l w, pR1 l w, Int.cast_ofNat]
  try simp only [dB]
  try ring

theorem RspOut_93 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) 93 = dC (tlR l w).toPt := by
  rw [semAt_stop SC b l w RspOutN (RspOutP one) (RspOut_nb one) 93, show stopAt RspOutN (RspOutP one) 93 = (.smul 2 (.add (.mul (.bv 41) (.sub (.bv 38) (.mul (.bv 25) (.bv 48)))) (.mul (.bv 43) (.add (.bv 39) (.mul (.bv 26) (.bv 54)))))) from by krefl]
  simp only [SE.eval, RspOut_25 h b l w, RspOut_26 h b l w, RspOut_38 h b l w, RspOut_39 h b l w, RspOut_41 h b l w, RspOut_43 h b l w, RspOut_48 h b l w, RspOut_54 h b l w, Int.cast_ofNat]
  try simp only [dC]
  try ring

theorem RspOut_96 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) 96 = dD (tlR l w).toPt := by
  rw [semAt_stop SC b l w RspOutN (RspOutP one) (RspOut_nb one) 96, show stopAt RspOutN (RspOutP one) 96 = (.smul 2 (.add (.add (.bv 18) (.cst (PT.imul 2 one) 0)) (.mul (.bv 45) (.add (.mul (.bv 41) (.sub (.bv 38) (.mul (.bv 25) (.bv 48)))) (.mul (.bv 43) (.add (.bv 39) (.mul (.bv 26) (.bv 54)))))))) from by krefl]
  simp only [SE.eval, RspOut_18 h b l w, RspOut_25 h b l w, RspOut_26 h b l w, RspOut_38 h b l w, RspOut_39 h b l w, RspOut_41 h b l w, RspOut_43 h b l w, RspOut_45 h b l w, RspOut_48 h b l w, RspOut_54 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z, Int.cast_ofNat]
  try simp only [dD]
  try ring

theorem RspOut_99 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) 99 = (tlR l w).v * (xn l).oA + (tlR l w).S * (tlR l w).S * (xn l).oB := by
  rw [semAt_stop SC b l w RspOutN (RspOutP one) (RspOut_nb one) 99, show stopAt RspOutN (RspOutP one) 99 = (.add (.mul (.fv 22) (.pv 1)) (.mul (.fv 23) (.mul (.fv 0) (.fv 0)))) from by krefl]
  simp only [SE.eval, fR0 l w, fx22 l, fx23 l, pR1 l w]
  try ring

theorem RspOut_102 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) 102 = dA (tlR l w).toPt * dD (tlR l w).toPt - dB (tlR l w).toPt * dC (tlR l w).toPt := by
  rw [semAt_stop SC b l w RspOutN (RspOutP one) (RspOut_nb one) 102, show stopAt RspOutN (RspOutP one) 102 = (.sub (.mul (.bv 78) (.bv 96)) (.mul (.bv 88) (.bv 93))) from by krefl]
  simp only [SE.eval, RspOut_78 h b l w, RspOut_88 h b l w, RspOut_93 h b l w, RspOut_96 h b l w]
  try ring

theorem RspOut_103 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) 103 = -1 := by
  rw [semAt_stop SC b l w RspOutN (RspOutP one) (RspOut_nb one) 103, show stopAt RspOutN (RspOutP one) 103 = (.neg (.cst one 0)) from by krefl]
  simp only [SE.eval, c_one h, c_I h, c_mone h, c_k h, c_z]
  try ring

/-- output 0 of `RspP` -/
theorem Rsp_out0 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) (RspO.getD 0 0) = posF (tlR l w) 0 := Rsp_112 h b l w

/-- output 1 of `RspP` -/
theorem Rsp_out1 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) (RspO.getD 1 0) = posF (tlR l w) 1 := Rsp_115 h b l w

/-- output 2 of `RspP` -/
theorem Rsp_out2 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) (RspO.getD 2 0) = posF (tlR l w) 2 := Rsp_118 h b l w

/-- output 3 of `RspP` -/
theorem Rsp_out3 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) (RspO.getD 3 0) = posF (tlR l w) 3 := Rsp_121 h b l w

/-- output 4 of `RspP` -/
theorem Rsp_out4 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) (RspO.getD 4 0) = posF (tlR l w) 4 := Rsp_123 h b l w

/-- output 5 of `RspP` -/
theorem Rsp_out5 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) (RspO.getD 5 0) = posF (tlR l w) 5 := Rsp_125 h b l w

/-- output 6 of `RspP` -/
theorem Rsp_out6 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) (RspO.getD 6 0) = posF (tlR l w) 6 := Rsp_127 h b l w

/-- output 7 of `RspP` -/
theorem Rsp_out7 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) (RspO.getD 7 0) = posF (tlR l w) 7 := Rsp_129 h b l w

/-- output 8 of `RspP` -/
theorem Rsp_out8 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) (RspO.getD 8 0) = posF (tlR l w) 8 := Rsp_133 h b l w

/-- output 9 of `RspP` -/
theorem Rsp_out9 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) (RspO.getD 9 0) = posF (tlR l w) 9 := Rsp_137 h b l w

/-- output 10 of `RspP` -/
theorem Rsp_out10 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) (RspO.getD 10 0) = posF (tlR l w) 10 := Rsp_140 h b l w

/-- output 11 of `RspP` -/
theorem Rsp_out11 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) (RspO.getD 11 0) = posF (tlR l w) 11 := Rsp_149 h b l w

/-- output 12 of `RspP` -/
theorem Rsp_out12 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) (RspO.getD 12 0) = posF (tlR l w) 12 := Rsp_157 h b l w

/-- output 13 of `RspP` -/
theorem Rsp_out13 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) (RspO.getD 13 0) = posF (tlR l w) 13 := Rsp_172 h b l w

/-- output 14 of `RspP` -/
theorem Rsp_out14 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) (RspO.getD 14 0) = posF (tlR l w) 14 := Rsp_178 h b l w

/-- output 15 of `RspP` -/
theorem Rsp_out15 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) (RspO.getD 15 0) = linF (tlR l w).toPt (xn l) (PH2 (tlR l w) (lt3 l w)) (PH3 (tlR l w) (lt2 l w)) (PH0 (tlR l w)) 0 := Rsp_282 h b l w

/-- output 16 of `RspP` -/
theorem Rsp_out16 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) (RspO.getD 16 0) = linF (tlR l w).toPt (xn l) (PH2 (tlR l w) (lt3 l w)) (PH3 (tlR l w) (lt2 l w)) (PH0 (tlR l w)) 1 := Rsp_320 h b l w

/-- output 17 of `RspP` -/
theorem Rsp_out17 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) (RspO.getD 17 0) = linF (tlR l w).toPt (xn l) (PH2 (tlR l w) (lt3 l w)) (PH3 (tlR l w) (lt2 l w)) (PH0 (tlR l w)) 2 := Rsp_332 h b l w

/-- output 18 of `RspP` -/
theorem Rsp_out18 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) (RspO.getD 18 0) = linF (tlR l w).toPt (xn l) (PH2 (tlR l w) (lt3 l w)) (PH3 (tlR l w) (lt2 l w)) (PH0 (tlR l w)) 3 := Rsp_342 h b l w

/-- output 19 of `RspP` -/
theorem Rsp_out19 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) (RspO.getD 19 0) = linF (tlR l w).toPt (xn l) (PH2 (tlR l w) (lt3 l w)) (PH3 (tlR l w) (lt2 l w)) (PH0 (tlR l w)) 4 := Rsp_394 h b l w

/-- output 20 of `RspP` -/
theorem Rsp_out20 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) (RspO.getD 20 0) = linF (tlR l w).toPt (xn l) (PH2 (tlR l w) (lt3 l w)) (PH3 (tlR l w) (lt2 l w)) (PH0 (tlR l w)) 5 := Rsp_408 h b l w

/-- output 21 of `RspP` -/
theorem Rsp_out21 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) (RspO.getD 21 0) = linF (tlR l w).toPt (xn l) (PH2 (tlR l w) (lt3 l w)) (PH3 (tlR l w) (lt2 l w)) (PH0 (tlR l w)) 6 := Rsp_422 h b l w

/-- output 22 of `RspP` -/
theorem Rsp_out22 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) (RspO.getD 22 0) = linF (tlR l w).toPt (xn l) (PH2 (tlR l w) (lt3 l w)) (PH3 (tlR l w) (lt2 l w)) (PH0 (tlR l w)) 7 := Rsp_442 h b l w

/-- output 23 of `RspP` -/
theorem Rsp_out23 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspP one) (RspO.getD 23 0) = linF (tlR l w).toPt (xn l) (PH2 (tlR l w) (lt3 l w)) (PH3 (tlR l w) (lt2 l w)) (PH0 (tlR l w)) 8 := Rsp_447 h b l w

/-- output 0 of `RspOutP` -/
theorem RspOut_out0 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) (RspOutO.getD 0 0) = (xn l).oA := RspOut_9 h b l w

/-- output 1 of `RspOutP` -/
theorem RspOut_out1 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) (RspOutO.getD 1 0) = (xn l).oB := RspOut_10 h b l w

/-- output 2 of `RspOutP` -/
theorem RspOut_out2 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) (RspOutO.getD 2 0) = (tlR l w).v * (xn l).oA + (tlR l w).S * (tlR l w).S * (xn l).oB := RspOut_99 h b l w

/-- output 3 of `RspOutP` -/
theorem RspOut_out3 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) (RspOutO.getD 3 0) = dA (tlR l w).toPt * dD (tlR l w).toPt - dB (tlR l w).toPt * dC (tlR l w).toPt := RspOut_102 h b l w

/-- output 4 of `RspOutP` -/
theorem RspOut_out4 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) (RspOutO.getD 4 0) = 1 := RspOut_14 h b l w

/-- output 5 of `RspOutP` -/
theorem RspOut_out5 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (RspOutP one) (RspOutO.getD 5 0) = -1 := RspOut_103 h b l w

end P32T

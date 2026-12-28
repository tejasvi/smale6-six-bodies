import NamedNodes
import TileBaseN
import SysN
noncomputable section

set_option autoImplicit false
set_option maxRecDepth 100000

/-! what the programs of `SysN.lean` compute, written by a program: one lemma for each named node -/

namespace P32T

open PTM PT GK F7W P32L Complex

theorem c_oI {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) : ((one : ℂ) + (one : ℂ) * I) / 2 ^ SC = 1 + I := by
  have h2 : (2 : ℂ) ^ SC ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [h, add_div, mul_div_right_comm, div_self h2, one_mul]

/-- the named nodes of `NerP` -/
def NerN : List ℕ := [46, 47, 50, 52, 54, 56, 58, 60, 62, 64, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 83, 85, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 112, 113, 114, 119, 122, 125, 128, 130, 132, 134, 136, 140, 144, 147, 156, 164, 169, 172, 179, 185, 188, 192, 195, 198, 201, 208, 215, 232, 235, 236, 239, 240, 243, 244, 247, 248, 250, 251, 252, 253, 254, 255, 258, 260, 262, 264, 270, 277, 289, 292, 294, 295, 296, 301, 303, 305, 307, 314, 321, 327, 339, 349, 351, 353, 357, 358, 359, 361, 365, 367, 371, 373, 379, 386, 401, 415, 429, 430, 432, 434, 439, 440, 447, 449, 451, 458, 467, 472, 474, 477, 483, 485, 490, 491, 503, 506, 516, 520, 521, 523, 534, 537, 545, 549, 563, 569, 572, 574, 580, 585, 600, 603, 609, 612, 615, 617, 621, 626, 628, 635, 653, 657, 669, 670, 680, 683, 693, 698, 705, 708, 710, 723, 727, 732, 736, 738, 741, 743, 745, 747, 764, 771, 776, 778, 780, 802, 804, 805, 906, 922, 923, 926]

theorem Ner_nb (one : ℤ) : noBv (NerP one) = true := by krefl

theorem Ner_46 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 46 = (tlN l w).S := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 46, show stopAt NerN (NerP one) 46 = (.mul (.pv 0) (.pv 1)) from by krefl]
  simp only [SE.eval]
  try simp only [tlN_S]
  try ring

theorem Ner_47 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 47 = (tlN l w).v := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 47, show stopAt NerN (NerP one) 47 = (.mul (.pv 0) (.pv 0)) from by krefl]
  simp only [SE.eval]
  try simp only [tlN_v]
  try ring

theorem Ner_50 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 50 = (tlN l w).c^3 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 50, show stopAt NerN (NerP one) 50 = (.mul (.fv 1) (.mul (.fv 1) (.fv 1))) from by krefl]
  simp only [SE.eval, fN1 l w]
  try ring

theorem Ner_52 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 52 = (tlN l w).L := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 52, show stopAt NerN (NerP one) 52 = (.add (.cst one 0) (.mul (.pv 2) (.bv 50))) from by krefl]
  simp only [SE.eval, Ner_50 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlN, tlR]
  try ring

theorem Ner_54 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 54 = (tlN l w).R := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 54, show stopAt NerN (NerP one) 54 = (.add (.cst one 0) (.mul (.pv 3) (.bv 50))) from by krefl]
  simp only [SE.eval, Ner_50 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlN, tlR]
  try ring

theorem Ner_56 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 56 = (tlN l w).mu := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 56, show stopAt NerN (NerP one) 56 = (.add (.cst one 0) (.mul (.pv 4) (.bv 50))) from by krefl]
  simp only [SE.eval, Ner_50 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlN, tlR]
  try ring

theorem Ner_58 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 58 = (tlN l w).y0 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 58, show stopAt NerN (NerP one) 58 = (.add (.cst one 0) (.mul (.pv 5) (.bv 50))) from by krefl]
  simp only [SE.eval, Ner_50 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlN, tlR]
  try ring

theorem Ner_60 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 60 = (tlN l w).y1 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 60, show stopAt NerN (NerP one) 60 = (.add (.cst one 0) (.mul (.pv 6) (.bv 50))) from by krefl]
  simp only [SE.eval, Ner_50 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlN, tlR]
  try ring

theorem Ner_62 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 62 = (tlN l w).eJ := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 62, show stopAt NerN (NerP one) 62 = (.add (.cst one 0) (.mul (.pv 7) (.bv 50))) from by krefl]
  simp only [SE.eval, Ner_50 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlN, tlR]
  try ring

theorem Ner_64 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 64 = (tlN l w).N1 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 64, show stopAt NerN (NerP one) 64 = (.add (.cst one 0) (.mul (.pv 8) (.bv 50))) from by krefl]
  simp only [SE.eval, Ner_50 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlN, tlR]
  try ring

theorem Ner_67 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 67 = (tlN l w).Mp := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 67, show stopAt NerN (NerP one) 67 = (.add (.cst (PT.imul 2 one) 0) (.mul (.pv 9) (.bv 50))) from by krefl]
  simp only [SE.eval, Ner_50 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlN, tlR]
  try ring

theorem Ner_69 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 69 = (tlN l w).Y1S := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 69, show stopAt NerN (NerP one) 69 = (.add (.cst one 0) (.mul (.pv 10) (.bv 50))) from by krefl]
  simp only [SE.eval, Ner_50 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlN, tlR]
  try ring

theorem Ner_70 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 70 = (lt2 l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 70, show stopAt NerN (NerP one) 70 = (.mul (.pv 11) (.bv 50)) from by krefl]
  simp only [SE.eval, Ner_50 h b l w]
  try simp only [lt2, tlN, tlR]
  try ring

theorem Ner_71 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 71 = (lt3 l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 71, show stopAt NerN (NerP one) 71 = (.mul (.pv 12) (.bv 50)) from by krefl]
  simp only [SE.eval, Ner_50 h b l w]
  try simp only [lt3, tlN, tlR]
  try ring

theorem Ner_72 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 72 = (tlN l w).T^2 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 72, show stopAt NerN (NerP one) 72 = (.mul (.fv 0) (.fv 0)) from by krefl]
  simp only [SE.eval, fN0 l w]
  try ring

theorem Ner_73 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 73 = 1 + (tlN l w).t := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 73, show stopAt NerN (NerP one) 73 = (.add (.fv 2) (.cst one 0)) from by krefl]
  simp only [SE.eval, fN2 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try ring

theorem Ner_74 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 74 = (tlN l w).toPt.s2 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 74, show stopAt NerN (NerP one) 74 = (.sub (.fv 2) (.fv 3)) from by krefl]
  simp only [SE.eval, fN2 l w, fN3 l w]
  try simp only [Pt.s2]
  try ring

theorem Ner_75 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 75 = (tlN l w).toPt.s3 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 75, show stopAt NerN (NerP one) 75 = (.add (.fv 2) (.bv 47)) from by krefl]
  simp only [SE.eval, Ner_47 h b l w, fN2 l w]
  try simp only [Pt.s3]
  try ring

theorem Ner_76 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 76 = 1 + (tlN l w).toPt.s2 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 76, show stopAt NerN (NerP one) 76 = (.add (.cst one 0) (.bv 74)) from by krefl]
  simp only [SE.eval, Ner_74 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try ring

theorem Ner_77 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 77 = 1 + (tlN l w).toPt.s3 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 77, show stopAt NerN (NerP one) 77 = (.add (.cst one 0) (.bv 75)) from by krefl]
  simp only [SE.eval, Ner_75 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try ring

theorem Ner_78 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 78 = (tlN l w).u * (tlN l w).S := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 78, show stopAt NerN (NerP one) 78 = (.mul (.fv 3) (.bv 46)) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, fN3 l w]
  try ring

theorem Ner_79 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 79 = (tlN l w).v * (tlN l w).S := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 79, show stopAt NerN (NerP one) 79 = (.mul (.bv 46) (.bv 47)) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_47 h b l w]
  try ring

theorem Ner_83 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 83 = ((tlN l w).t - (tlN l w).u)^2 - ((tlN l w).u * (tlN l w).S)^2 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 83, show stopAt NerN (NerP one) 83 = (.sub (.mul (.bv 74) (.bv 74)) (.mul (.bv 78) (.bv 78))) from by krefl]
  simp only [SE.eval, Ner_74 h b l w, Ner_78 h b l w]
  try simp only [Pt.s2]
  try ring

theorem Ner_85 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 85 = (1 + ((tlN l w).t - (tlN l w).u))^2 - ((tlN l w).u * (tlN l w).S)^2 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 85, show stopAt NerN (NerP one) 85 = (.sub (.mul (.bv 76) (.bv 76)) (.mul (.bv 78) (.bv 78))) from by krefl]
  simp only [SE.eval, Ner_76 h b l w, Ner_78 h b l w]
  try simp only [Pt.s2]
  try ring

theorem Ner_87 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 87 = ((tlN l w).t + (tlN l w).v)^2 - ((tlN l w).v * (tlN l w).S)^2 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 87, show stopAt NerN (NerP one) 87 = (.sub (.mul (.bv 75) (.bv 75)) (.mul (.bv 79) (.bv 79))) from by krefl]
  simp only [SE.eval, Ner_75 h b l w, Ner_79 h b l w]
  try simp only [Pt.s3]
  try ring

theorem Ner_89 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 89 = (1 + ((tlN l w).t + (tlN l w).v))^2 - ((tlN l w).v * (tlN l w).S)^2 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 89, show stopAt NerN (NerP one) 89 = (.sub (.mul (.bv 77) (.bv 77)) (.mul (.bv 79) (.bv 79))) from by krefl]
  simp only [SE.eval, Ner_77 h b l w, Ner_79 h b l w]
  try simp only [Pt.s3]
  try ring

theorem Ner_90 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 90 = (tlN l w).toPt.rho := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 90, show stopAt NerN (NerP one) 90 = (.add (.fv 3) (.bv 47)) from by krefl]
  simp only [SE.eval, Ner_47 h b l w, fN3 l w]
  try simp only [Pt.rho]
  try ring

theorem Ner_91 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 91 = (tlN l w).x12^2 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 91, show stopAt NerN (NerP one) 91 = (.mul (.fv 4) (.fv 4)) from by krefl]
  simp only [SE.eval, fN4 l w]
  try ring

theorem Ner_92 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 92 = (tlN l w).x12^3 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 92, show stopAt NerN (NerP one) 92 = (.mul (.fv 4) (.bv 91)) from by krefl]
  simp only [SE.eval, Ner_91 h b l w, fN4 l w]
  try ring

theorem Ner_93 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 93 = (tlN l w).x13^2 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 93, show stopAt NerN (NerP one) 93 = (.mul (.fv 5) (.fv 5)) from by krefl]
  simp only [SE.eval, fN5 l w]
  try ring

theorem Ner_94 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 94 = (tlN l w).x13^3 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 94, show stopAt NerN (NerP one) 94 = (.mul (.fv 5) (.bv 93)) from by krefl]
  simp only [SE.eval, Ner_93 h b l w, fN5 l w]
  try ring

theorem Ner_95 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 95 = (tlN l w).x02^2 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 95, show stopAt NerN (NerP one) 95 = (.mul (.fv 6) (.fv 6)) from by krefl]
  simp only [SE.eval, fN6 l w]
  try ring

theorem Ner_96 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 96 = (tlN l w).x02^3 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 96, show stopAt NerN (NerP one) 96 = (.mul (.fv 6) (.bv 95)) from by krefl]
  simp only [SE.eval, Ner_95 h b l w, fN6 l w]
  try ring

theorem Ner_97 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 97 = (tlN l w).x03^2 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 97, show stopAt NerN (NerP one) 97 = (.mul (.fv 7) (.fv 7)) from by krefl]
  simp only [SE.eval, fN7 l w]
  try ring

theorem Ner_98 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 98 = (tlN l w).x03^3 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 98, show stopAt NerN (NerP one) 98 = (.mul (.fv 7) (.bv 97)) from by krefl]
  simp only [SE.eval, Ner_97 h b l w, fN7 l w]
  try ring

theorem Ner_99 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 99 = (tlN l w).y2^2 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 99, show stopAt NerN (NerP one) 99 = (.mul (.fv 8) (.fv 8)) from by krefl]
  simp only [SE.eval, fN8 l w]
  try ring

theorem Ner_100 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 100 = (tlN l w).y2^3 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 100, show stopAt NerN (NerP one) 100 = (.mul (.fv 8) (.bv 99)) from by krefl]
  simp only [SE.eval, Ner_99 h b l w, fN8 l w]
  try ring

theorem Ner_101 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 101 = (tlN l w).y3^2 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 101, show stopAt NerN (NerP one) 101 = (.mul (.fv 9) (.fv 9)) from by krefl]
  simp only [SE.eval, fN9 l w]
  try ring

theorem Ner_102 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 102 = (tlN l w).y3^3 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 102, show stopAt NerN (NerP one) 102 = (.mul (.fv 9) (.bv 101)) from by krefl]
  simp only [SE.eval, Ner_101 h b l w, fN9 l w]
  try ring

theorem Ner_103 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 103 = (tlN l w).toPt.a12 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 103, show stopAt NerN (NerP one) 103 = (.sub (.bv 92) (.bv 52)) from by krefl]
  simp only [SE.eval, Ner_52 h b l w, Ner_92 h b l w]
  try simp only [Pt.a12]
  try ring

theorem Ner_104 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 104 = (tlN l w).toPt.a13 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 104, show stopAt NerN (NerP one) 104 = (.sub (.bv 94) (.bv 52)) from by krefl]
  simp only [SE.eval, Ner_52 h b l w, Ner_94 h b l w]
  try simp only [Pt.a13]
  try ring

theorem Ner_105 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 105 = (tlN l w).toPt.a02 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 105, show stopAt NerN (NerP one) 105 = (.add (.bv 52) (.bv 96)) from by krefl]
  simp only [SE.eval, Ner_52 h b l w, Ner_96 h b l w]
  try simp only [Pt.a02]
  try ring

theorem Ner_106 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 106 = (tlN l w).toPt.a03 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 106, show stopAt NerN (NerP one) 106 = (.sub (.bv 52) (.bv 98)) from by krefl]
  simp only [SE.eval, Ner_52 h b l w, Ner_98 h b l w]
  try simp only [Pt.a03]
  try ring

theorem Ner_107 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 107 = (tlN l w).a2 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 107, show stopAt NerN (NerP one) 107 = (.sub (.bv 74) (.bv 78)) from by krefl]
  simp only [SE.eval, Ner_74 h b l w, Ner_78 h b l w]
  try simp only [TL.a2, Pt.s2]
  try ring

theorem Ner_108 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 108 = (tlN l w).a3 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 108, show stopAt NerN (NerP one) 108 = (.add (.bv 75) (.bv 79)) from by krefl]
  simp only [SE.eval, Ner_75 h b l w, Ner_79 h b l w]
  try simp only [TL.a3, Pt.s3]
  try ring

theorem Ner_110 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 110 = (tlN l w).toPt.ve2 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 110, show stopAt NerN (NerP one) 110 = (.mul (.fv 10) (.mul (.bv 47) (.bv 104))) from by krefl]
  simp only [SE.eval, Ner_47 h b l w, Ner_104 h b l w, fN10 l w]
  try simp only [Pt.ve2]
  try ring

theorem Ner_112 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 112 = (tlN l w).toPt.ue3 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 112, show stopAt NerN (NerP one) 112 = (.mul (.fv 10) (.mul (.fv 3) (.bv 103))) from by krefl]
  simp only [SE.eval, Ner_103 h b l w, fN3 l w, fN10 l w]
  try simp only [Pt.ue3]
  try ring

theorem Ner_113 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 113 = (tlN l w).y0^2 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 113, show stopAt NerN (NerP one) 113 = (.mul (.bv 58) (.bv 58)) from by krefl]
  simp only [SE.eval, Ner_58 h b l w]
  try ring

theorem Ner_114 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 114 = (tlN l w).y1^2 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 114, show stopAt NerN (NerP one) 114 = (.mul (.bv 60) (.bv 60)) from by krefl]
  simp only [SE.eval, Ner_60 h b l w]
  try ring

theorem Ner_119 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 119 = posF (tlN l w) 0 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 119, show stopAt NerN (NerP one) 119 = (.sub (.mul (.bv 46) (.add (.cst one 0) (.bv 72))) (.smul 2 (.fv 0))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_72 h b l w, fN0 l w, c_one h, c_I h, c_mone h, c_k h, c_z, Int.cast_ofNat]
  try simp only [posF]
  try ring

theorem Ner_122 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 122 = posF (tlN l w) 1 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 122, show stopAt NerN (NerP one) 122 = (.sub (.mul (.fv 1) (.add (.cst one 0) (.bv 72))) (.sub (.cst one 0) (.bv 72))) from by krefl]
  simp only [SE.eval, Ner_72 h b l w, fN1 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Ner_125 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 125 = posF (tlN l w) 2 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 125, show stopAt NerN (NerP one) 125 = (.sub (.mul (.fv 2) (.bv 103)) (.mul (.bv 105) (.mul (.bv 54) (.bv 73)))) from by krefl]
  simp only [SE.eval, Ner_54 h b l w, Ner_73 h b l w, Ner_103 h b l w, Ner_105 h b l w, fN2 l w]
  try simp only [posF]
  try ring

theorem Ner_128 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 128 = posF (tlN l w) 3 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 128, show stopAt NerN (NerP one) 128 = (.sub (.mul (.fv 2) (.bv 104)) (.mul (.bv 106) (.mul (.bv 54) (.bv 73)))) from by krefl]
  simp only [SE.eval, Ner_54 h b l w, Ner_73 h b l w, Ner_104 h b l w, Ner_106 h b l w, fN2 l w]
  try simp only [posF]
  try ring

theorem Ner_130 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 130 = posF (tlN l w) 4 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 130, show stopAt NerN (NerP one) 130 = (.sub (.mul (.bv 83) (.bv 91)) (.cst one 0)) from by krefl]
  simp only [SE.eval, Ner_83 h b l w, Ner_91 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Ner_132 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 132 = posF (tlN l w) 5 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 132, show stopAt NerN (NerP one) 132 = (.sub (.mul (.bv 87) (.bv 93)) (.cst one 0)) from by krefl]
  simp only [SE.eval, Ner_87 h b l w, Ner_93 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Ner_134 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 134 = posF (tlN l w) 6 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 134, show stopAt NerN (NerP one) 134 = (.sub (.mul (.bv 85) (.bv 95)) (.cst one 0)) from by krefl]
  simp only [SE.eval, Ner_85 h b l w, Ner_95 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Ner_136 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 136 = posF (tlN l w) 7 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 136, show stopAt NerN (NerP one) 136 = (.sub (.mul (.bv 89) (.bv 97)) (.cst one 0)) from by krefl]
  simp only [SE.eval, Ner_89 h b l w, Ner_97 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Ner_140 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 140 = posF (tlN l w) 8 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 140, show stopAt NerN (NerP one) 140 = (.sub (.mul (.bv 99) (.add (.bv 64) (.mul (.bv 67) (.bv 107)))) (.cst one 0)) from by krefl]
  simp only [SE.eval, Ner_64 h b l w, Ner_67 h b l w, Ner_99 h b l w, Ner_107 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Ner_144 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 144 = posF (tlN l w) 9 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 144, show stopAt NerN (NerP one) 144 = (.sub (.mul (.bv 101) (.add (.bv 64) (.mul (.bv 67) (.bv 108)))) (.cst one 0)) from by krefl]
  simp only [SE.eval, Ner_64 h b l w, Ner_67 h b l w, Ner_101 h b l w, Ner_108 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Ner_147 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 147 = posF (tlN l w) 10 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 147, show stopAt NerN (NerP one) 147 = (.sub (.mul (.bv 62) (.mul (.fv 10) (.bv 73))) (.cst one 0)) from by krefl]
  simp only [SE.eval, Ner_62 h b l w, Ner_73 h b l w, fN10 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Ner_156 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 156 = posF (tlN l w) 11 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 156, show stopAt NerN (NerP one) 156 = (.add (.mul (.fv 11) (.add (.cst one 0) (.bv 58))) (.mul (.bv 113) (.add (.mul (.bv 110) (.add (.cst one 0) (.bv 107))) (.mul (.bv 112) (.add (.cst one 0) (.bv 108)))))) from by krefl]
  simp only [SE.eval, Ner_58 h b l w, Ner_107 h b l w, Ner_108 h b l w, Ner_110 h b l w, Ner_112 h b l w, Ner_113 h b l w, fN11 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Ner_164 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 164 = posF (tlN l w) 12 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 164, show stopAt NerN (NerP one) 164 = (.add (.mul (.fv 12) (.add (.cst one 0) (.bv 60))) (.mul (.bv 114) (.sub (.fv 13) (.add (.mul (.bv 107) (.bv 110)) (.mul (.bv 108) (.bv 112)))))) from by krefl]
  simp only [SE.eval, Ner_60 h b l w, Ner_107 h b l w, Ner_108 h b l w, Ner_110 h b l w, Ner_112 h b l w, Ner_114 h b l w, fN12 l w, fN13 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [posF]
  try ring

theorem Ner_169 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 169 = (tlN l w).Sg := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 169, show stopAt NerN (NerP one) 169 = (.add (.mul (.pv 13) (.mul (.fv 8) (.bv 110))) (.mul (.pv 14) (.mul (.fv 9) (.bv 112)))) from by krefl]
  simp only [SE.eval, Ner_110 h b l w, Ner_112 h b l w, fN8 l w, fN9 l w, pN13 l w, pN14 l w]
  try simp only [TL.Sg]
  try ring

theorem Ner_172 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 172 = (tlN l w).Sp := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 172, show stopAt NerN (NerP one) 172 = (.add (.mul (.pv 15) (.mul (.fv 8) (.bv 110))) (.mul (.pv 16) (.mul (.fv 9) (.bv 112)))) from by krefl]
  simp only [SE.eval, Ner_110 h b l w, Ner_112 h b l w, fN8 l w, fN9 l w, pN15 l w, pN16 l w]
  try simp only [TL.Sp]
  try ring

theorem Ner_179 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 179 = posF (tlN l w) 13 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 179, show stopAt NerN (NerP one) 179 = (.sub (.add (.fv 11) (.add (.mul (.bv 58) (.mul (.fv 13) (.bv 56))) (.mul (.fv 14) (.bv 58)))) (.add (.fv 12) (.bv 169))) from by krefl]
  simp only [SE.eval, Ner_56 h b l w, Ner_58 h b l w, Ner_169 h b l w, fN11 l w, fN12 l w, fN13 l w, fN14 l w]
  try simp only [posF]
  try ring

theorem Ner_185 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 185 = posF (tlN l w) 14 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 185, show stopAt NerN (NerP one) 185 = (.sub (.add (.fv 11) (.mul (.fv 13) (.bv 58))) (.add (.bv 172) (.add (.fv 12) (.mul (.fv 14) (.bv 69))))) from by krefl]
  simp only [SE.eval, Ner_58 h b l w, Ner_69 h b l w, Ner_172 h b l w, fN11 l w, fN12 l w, fN13 l w, fN14 l w]
  try simp only [posF]
  try ring

theorem Ner_188 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 188 = (tlN l w).toPt.om := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 188, show stopAt NerN (NerP one) 188 = (.mul (.bv 50) (.mul (.bv 90) (.bv 90))) from by krefl]
  simp only [SE.eval, Ner_50 h b l w, Ner_90 h b l w]
  try simp only [Pt.om]
  try ring

theorem Ner_192 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 192 = F0 (tlN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 192, show stopAt NerN (NerP one) 192 = (.mul (.bv 58) (.mul (.bv 113) (.add (.bv 56) (.cst 0 one)))) from by krefl]
  simp only [SE.eval, Ner_56 h b l w, Ner_58 h b l w, Ner_113 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [F0, f0]
  try ring

theorem Ner_195 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 195 = F1 (tlN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 195, show stopAt NerN (NerP one) 195 = (.mul (.bv 60) (.mul (.bv 114) (.add (.cst one 0) (.mul (.bv 56) (.cst 0 one))))) from by krefl]
  simp only [SE.eval, Ner_56 h b l w, Ner_60 h b l w, Ner_114 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [F1, f1]
  try ring

theorem Ner_198 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 198 = F2 (tlN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 198, show stopAt NerN (NerP one) 198 = (.mul (.bv 100) (.add (.pv 13) (.mul (.pv 15) (.mul (.bv 56) (.cst 0 one))))) from by krefl]
  simp only [SE.eval, Ner_56 h b l w, Ner_100 h b l w, pN13 l w, pN15 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [F2, fk]
  try ring

theorem Ner_201 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 201 = F3 (tlN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 201, show stopAt NerN (NerP one) 201 = (.mul (.bv 102) (.add (.pv 14) (.mul (.pv 16) (.mul (.bv 56) (.cst 0 one))))) from by krefl]
  simp only [SE.eval, Ner_56 h b l w, Ner_102 h b l w, pN14 l w, pN16 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [F3, fk]
  try ring

theorem Ner_208 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 208 = (PH2 (tlN l w) (lt3 l w)) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 208, show stopAt NerN (NerP one) 208 = (.add (.mul (.bv 71) (.sub (.bv 198) (.bv 201))) (.add (.mul (.bv 54) (.sub (.bv 198) (.bv 192))) (.sub (.bv 198) (.bv 195)))) from by krefl]
  simp only [SE.eval, Ner_54 h b l w, Ner_71 h b l w, Ner_192 h b l w, Ner_195 h b l w, Ner_198 h b l w, Ner_201 h b l w]
  try simp only [PH2, ph2]
  try ring

theorem Ner_215 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 215 = (PH3 (tlN l w) (lt2 l w)) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 215, show stopAt NerN (NerP one) 215 = (.add (.mul (.bv 70) (.sub (.bv 201) (.bv 198))) (.add (.mul (.bv 54) (.sub (.bv 201) (.bv 192))) (.sub (.bv 201) (.bv 195)))) from by krefl]
  simp only [SE.eval, Ner_54 h b l w, Ner_70 h b l w, Ner_192 h b l w, Ner_195 h b l w, Ner_198 h b l w, Ner_201 h b l w]
  try simp only [PH3, ph3]
  try ring

theorem Ner_232 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 232 = (PH0 (tlN l w)) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 232, show stopAt NerN (NerP one) 232 = (.add (.mul (.bv 112) (.sub (.bv 192) (.bv 201))) (.add (.mul (.bv 110) (.sub (.bv 192) (.bv 198))) (.add (.mul (.fv 14) (.sub (.cst one 0) (.cst 0 one))) (.add (.mul (.fv 11) (.mul (.add (.bv 56) (.cst 0 one)) (.add (.bv 113) (.add (.cst one 0) (.bv 58))))) (.neg (.mul (.fv 12) (.mul (.add (.cst one 0) (.mul (.bv 56) (.cst 0 one))) (.add (.bv 114) (.add (.cst one 0) (.bv 60)))))))))) from by krefl]
  simp only [SE.eval, Ner_56 h b l w, Ner_58 h b l w, Ner_60 h b l w, Ner_110 h b l w, Ner_112 h b l w, Ner_113 h b l w, Ner_114 h b l w, Ner_192 h b l w, Ner_198 h b l w, Ner_201 h b l w, fN11 l w, fN12 l w, fN14 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [PH0]
  try ring

theorem Ner_235 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 235 = d02 (tlN l w).toPt := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 235, show stopAt NerN (NerP one) 235 = (.smul 3 (.mul (.bv 76) (.mul (.bv 95) (.bv 96)))) from by krefl]
  simp only [SE.eval, Ner_76 h b l w, Ner_95 h b l w, Ner_96 h b l w, Int.cast_ofNat]
  try simp only [d02]
  try ring

theorem Ner_236 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 236 = 3 * (tlN l w).toPt.x02^5 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 236, show stopAt NerN (NerP one) 236 = (.smul 3 (.mul (.bv 95) (.bv 96))) from by krefl]
  simp only [SE.eval, Ner_95 h b l w, Ner_96 h b l w, Int.cast_ofNat]
  try ring

theorem Ner_239 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 239 = d12 (tlN l w).toPt := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 239, show stopAt NerN (NerP one) 239 = (.smul 3 (.mul (.bv 74) (.mul (.bv 91) (.bv 92)))) from by krefl]
  simp only [SE.eval, Ner_74 h b l w, Ner_91 h b l w, Ner_92 h b l w, Int.cast_ofNat]
  try simp only [d12]
  try ring

theorem Ner_240 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 240 = 3 * (tlN l w).toPt.x12^5 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 240, show stopAt NerN (NerP one) 240 = (.smul 3 (.mul (.bv 91) (.bv 92))) from by krefl]
  simp only [SE.eval, Ner_91 h b l w, Ner_92 h b l w, Int.cast_ofNat]
  try ring

theorem Ner_243 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 243 = d03 (tlN l w).toPt := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 243, show stopAt NerN (NerP one) 243 = (.smul 3 (.mul (.bv 77) (.mul (.bv 97) (.bv 98)))) from by krefl]
  simp only [SE.eval, Ner_77 h b l w, Ner_97 h b l w, Ner_98 h b l w, Int.cast_ofNat]
  try simp only [d03]
  try ring

theorem Ner_244 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 244 = 3 * (tlN l w).toPt.x03^5 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 244, show stopAt NerN (NerP one) 244 = (.smul 3 (.mul (.bv 97) (.bv 98))) from by krefl]
  simp only [SE.eval, Ner_97 h b l w, Ner_98 h b l w, Int.cast_ofNat]
  try ring

theorem Ner_247 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 247 = d13 (tlN l w).toPt := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 247, show stopAt NerN (NerP one) 247 = (.smul 3 (.mul (.bv 75) (.mul (.bv 93) (.bv 94)))) from by krefl]
  simp only [SE.eval, Ner_75 h b l w, Ner_93 h b l w, Ner_94 h b l w, Int.cast_ofNat]
  try simp only [d13]
  try ring

theorem Ner_248 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 248 = 3 * (tlN l w).toPt.x13^5 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 248, show stopAt NerN (NerP one) 248 = (.smul 3 (.mul (.bv 93) (.bv 94))) from by krefl]
  simp only [SE.eval, Ner_93 h b l w, Ner_94 h b l w, Int.cast_ofNat]
  try ring

theorem Ner_250 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 250 = V4 (tlN l w).toPt (xnN l) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 250, show stopAt NerN (NerP one) 250 = (.add (.fv 19) (.mul (.fv 21) (.mul (.fv 1) (.fv 1)))) from by krefl]
  simp only [SE.eval, fN1 l w, fy19 l, fy21 l]
  try simp only [V4]
  try ring

theorem Ner_251 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 251 = (tlN l w).u * (tlN l w).S * (xnN l).G := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 251, show stopAt NerN (NerP one) 251 = (.mul (.fv 20) (.bv 78)) from by krefl]
  simp only [SE.eval, Ner_78 h b l w, fy20 l]
  try ring

theorem Ner_252 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 252 = (tlN l w).v * (tlN l w).S * (xnN l).G := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 252, show stopAt NerN (NerP one) 252 = (.mul (.fv 20) (.bv 79)) from by krefl]
  simp only [SE.eval, Ner_79 h b l w, fy20 l]
  try ring

theorem Ner_253 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 253 = (tlN l w).toPt.om * (xnN l).L1 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 253, show stopAt NerN (NerP one) 253 = (.mul (.fv 17) (.bv 188)) from by krefl]
  simp only [SE.eval, Ner_188 h b l w, fy17 l]
  try ring

theorem Ner_254 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 254 = (tlN l w).toPt.om * (xnN l).L2 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 254, show stopAt NerN (NerP one) 254 = (.mul (.fv 18) (.bv 188)) from by krefl]
  simp only [SE.eval, Ner_188 h b l w, fy18 l]
  try ring

theorem Ner_255 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 255 = (xnN l).U1 + (tlN l w).toPt.om * (xnN l).L1 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 255, show stopAt NerN (NerP one) 255 = (.add (.fv 15) (.bv 253)) from by krefl]
  simp only [SE.eval, Ner_253 h b l w, fy15 l]
  try ring

theorem Ner_258 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 258 = K20a (tlN l w).toPt (xnN l) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 258, show stopAt NerN (NerP one) 258 = (.add (.bv 251) (.mul (.bv 76) (.bv 255))) from by krefl]
  simp only [SE.eval, Ner_76 h b l w, Ner_251 h b l w, Ner_255 h b l w]
  try simp only [K20a]
  try ring

theorem Ner_260 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 260 = K21a (tlN l w).toPt (xnN l) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 260, show stopAt NerN (NerP one) 260 = (.add (.bv 251) (.mul (.fv 15) (.bv 74))) from by krefl]
  simp only [SE.eval, Ner_74 h b l w, Ner_251 h b l w, fy15 l]
  try simp only [K21a]
  try ring

theorem Ner_262 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 262 = K30a (tlN l w).toPt (xnN l) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 262, show stopAt NerN (NerP one) 262 = (.sub (.mul (.bv 77) (.bv 255)) (.bv 252)) from by krefl]
  simp only [SE.eval, Ner_77 h b l w, Ner_252 h b l w, Ner_255 h b l w]
  try simp only [K30a]
  try ring

theorem Ner_264 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 264 = K31a (tlN l w).toPt (xnN l) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 264, show stopAt NerN (NerP one) 264 = (.sub (.mul (.fv 15) (.bv 75)) (.bv 252)) from by krefl]
  simp only [SE.eval, Ner_75 h b l w, Ner_252 h b l w, fy15 l]
  try simp only [K31a]
  try ring

theorem Ner_270 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 270 = X2a (tlN l w).toPt (xnN l) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 270, show stopAt NerN (NerP one) 270 = (.sub (.mul (.bv 54) (.sub (.mul (.bv 235) (.bv 258)) (.mul (.bv 105) (.bv 253)))) (.mul (.bv 239) (.bv 260))) from by krefl]
  simp only [SE.eval, Ner_54 h b l w, Ner_105 h b l w, Ner_235 h b l w, Ner_239 h b l w, Ner_253 h b l w, Ner_258 h b l w, Ner_260 h b l w]
  try simp only [X2a]
  try ring

theorem Ner_277 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 277 = X3a (tlN l w).toPt (xnN l) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 277, show stopAt NerN (NerP one) 277 = (.neg (.add (.mul (.bv 54) (.add (.mul (.bv 243) (.bv 262)) (.mul (.bv 106) (.bv 253)))) (.mul (.bv 247) (.bv 264)))) from by krefl]
  simp only [SE.eval, Ner_54 h b l w, Ner_106 h b l w, Ner_243 h b l w, Ner_247 h b l w, Ner_253 h b l w, Ner_262 h b l w, Ner_264 h b l w]
  try simp only [X3a]
  try ring

theorem Ner_289 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 289 = linF (tlN l w).toPt (xnN l) (PH2 (tlN l w) (lt3 l w)) (PH3 (tlN l w) (lt2 l w)) (PH0 (tlN l w)) 0 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 289, show stopAt NerN (NerP one) 289 = (.add (.smul 2 (.mul (.fv 15) (.mul (.bv 90) (.mul (.bv 103) (.bv 104))))) (.mul (.bv 73) (.add (.mul (.mul (.bv 47) (.bv 104)) (.add (.bv 208) (.smul 2 (.bv 270)))) (.mul (.mul (.fv 3) (.bv 103)) (.add (.bv 215) (.smul 2 (.bv 277))))))) from by krefl]
  simp only [SE.eval, Ner_47 h b l w, Ner_73 h b l w, Ner_90 h b l w, Ner_103 h b l w, Ner_104 h b l w, Ner_208 h b l w, Ner_215 h b l w, Ner_270 h b l w, Ner_277 h b l w, fN3 l w, fy15 l, Int.cast_ofNat]
  try simp only [linF]
  try ring

theorem Ner_292 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 292 = P2 (tlN l w).toPt (xnN l) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 292, show stopAt NerN (NerP one) 292 = (.add (.mul (.fv 16) (.bv 47)) (.mul (.fv 3) (.fv 19))) from by krefl]
  simp only [SE.eval, Ner_47 h b l w, fN3 l w, fy16 l, fy19 l]
  try simp only [P2]
  try ring

theorem Ner_294 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 294 = P2p (tlN l w).toPt (xnN l) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 294, show stopAt NerN (NerP one) 294 = (.add (.bv 292) (.mul (.bv 47) (.bv 254))) from by krefl]
  simp only [SE.eval, Ner_47 h b l w, Ner_254 h b l w, Ner_292 h b l w]
  try simp only [P2p]
  try ring

theorem Ner_295 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 295 = P3 (xnN l) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 295, show stopAt NerN (NerP one) 295 = (.sub (.fv 16) (.fv 19)) from by krefl]
  simp only [SE.eval, fy16 l, fy19 l]
  try simp only [P3]
  try ring

theorem Ner_296 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 296 = P3p (tlN l w).toPt (xnN l) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 296, show stopAt NerN (NerP one) 296 = (.add (.bv 254) (.bv 295)) from by krefl]
  simp only [SE.eval, Ner_254 h b l w, Ner_295 h b l w]
  try simp only [P3p]
  try ring

theorem Ner_301 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 301 = K20b (tlN l w).toPt (xnN l) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 301, show stopAt NerN (NerP one) 301 = (.add (.mul (.bv 250) (.mul (.fv 3) (.fv 3))) (.mul (.bv 76) (.bv 294))) from by krefl]
  simp only [SE.eval, Ner_76 h b l w, Ner_250 h b l w, Ner_294 h b l w, fN3 l w]
  try simp only [K20b]
  try ring

theorem Ner_303 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 303 = K21b (tlN l w).toPt (xnN l) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 303, show stopAt NerN (NerP one) 303 = (.add (.mul (.bv 250) (.mul (.fv 3) (.fv 3))) (.mul (.bv 74) (.bv 292))) from by krefl]
  simp only [SE.eval, Ner_74 h b l w, Ner_250 h b l w, Ner_292 h b l w, fN3 l w]
  try simp only [K21b]
  try ring

theorem Ner_305 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 305 = K30b (tlN l w).toPt (xnN l) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 305, show stopAt NerN (NerP one) 305 = (.add (.mul (.bv 47) (.bv 250)) (.mul (.bv 77) (.bv 296))) from by krefl]
  simp only [SE.eval, Ner_47 h b l w, Ner_77 h b l w, Ner_250 h b l w, Ner_296 h b l w]
  try simp only [K30b]
  try ring

theorem Ner_307 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 307 = K31b (tlN l w).toPt (xnN l) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 307, show stopAt NerN (NerP one) 307 = (.add (.mul (.bv 47) (.bv 250)) (.mul (.bv 75) (.bv 295))) from by krefl]
  simp only [SE.eval, Ner_47 h b l w, Ner_75 h b l w, Ner_250 h b l w, Ner_295 h b l w]
  try simp only [K31b]
  try ring

theorem Ner_314 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 314 = Y2 (tlN l w).toPt (xnN l) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 314, show stopAt NerN (NerP one) 314 = (.sub (.mul (.bv 54) (.sub (.mul (.bv 235) (.bv 301)) (.mul (.bv 254) (.mul (.bv 47) (.bv 105))))) (.mul (.bv 239) (.bv 303))) from by krefl]
  simp only [SE.eval, Ner_47 h b l w, Ner_54 h b l w, Ner_105 h b l w, Ner_235 h b l w, Ner_239 h b l w, Ner_254 h b l w, Ner_301 h b l w, Ner_303 h b l w]
  try simp only [Y2]
  try ring

theorem Ner_321 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 321 = Y3 (tlN l w).toPt (xnN l) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 321, show stopAt NerN (NerP one) 321 = (.neg (.add (.mul (.bv 54) (.add (.mul (.bv 243) (.bv 305)) (.mul (.bv 106) (.bv 254)))) (.mul (.bv 247) (.bv 307)))) from by krefl]
  simp only [SE.eval, Ner_54 h b l w, Ner_106 h b l w, Ner_243 h b l w, Ner_247 h b l w, Ner_254 h b l w, Ner_305 h b l w, Ner_307 h b l w]
  try simp only [Y3]
  try ring

theorem Ner_327 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 327 = linF (tlN l w).toPt (xnN l) (PH2 (tlN l w) (lt3 l w)) (PH3 (tlN l w) (lt2 l w)) (PH0 (tlN l w)) 1 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 327, show stopAt NerN (NerP one) 327 = (.add (.mul (.fv 16) (.mul (.bv 90) (.mul (.bv 103) (.bv 104)))) (.mul (.bv 73) (.add (.mul (.bv 104) (.bv 314)) (.mul (.mul (.fv 3) (.bv 103)) (.bv 321))))) from by krefl]
  simp only [SE.eval, Ner_73 h b l w, Ner_90 h b l w, Ner_103 h b l w, Ner_104 h b l w, Ner_314 h b l w, Ner_321 h b l w, fN3 l w, fy16 l]
  try simp only [linF]
  try ring

theorem Ner_339 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 339 = linF (tlN l w).toPt (xnN l) (PH2 (tlN l w) (lt3 l w)) (PH3 (tlN l w) (lt2 l w)) (PH0 (tlN l w)) 2 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 339, show stopAt NerN (NerP one) 339 = (.add (.bv 232) (.smul 2 (.add (.mul (.bv 112) (.add (.mul (.bv 243) (.bv 262)) (.mul (.bv 106) (.bv 255)))) (.add (.mul (.fv 17) (.add (.bv 52) (.cst (PT.imul 2 one) 0))) (.mul (.bv 110) (.sub (.mul (.bv 105) (.bv 255)) (.mul (.bv 235) (.bv 258)))))))) from by krefl]
  simp only [SE.eval, Ner_52 h b l w, Ner_105 h b l w, Ner_106 h b l w, Ner_110 h b l w, Ner_112 h b l w, Ner_232 h b l w, Ner_235 h b l w, Ner_243 h b l w, Ner_255 h b l w, Ner_258 h b l w, Ner_262 h b l w, fy17 l, c_one h, c_I h, c_mone h, c_k h, c_z, Int.cast_ofNat]
  try simp only [linF]
  try ring

theorem Ner_349 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 349 = linF (tlN l w).toPt (xnN l) (PH2 (tlN l w) (lt3 l w)) (PH3 (tlN l w) (lt2 l w)) (PH0 (tlN l w)) 3 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 349, show stopAt NerN (NerP one) 349 = (.add (.mul (.bv 112) (.add (.mul (.bv 243) (.bv 305)) (.mul (.bv 106) (.bv 296)))) (.add (.mul (.fv 18) (.add (.bv 52) (.cst (PT.imul 2 one) 0))) (.mul (.sub (.mul (.bv 105) (.bv 294)) (.mul (.bv 235) (.bv 301))) (.mul (.fv 10) (.bv 104))))) from by krefl]
  simp only [SE.eval, Ner_52 h b l w, Ner_104 h b l w, Ner_105 h b l w, Ner_106 h b l w, Ner_112 h b l w, Ner_235 h b l w, Ner_243 h b l w, Ner_294 h b l w, Ner_296 h b l w, Ner_301 h b l w, Ner_305 h b l w, fN10 l w, fy18 l, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [linF]
  try ring

theorem Ner_351 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 351 = (un (tlN l w).toPt (xnN l)).U := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 351, show stopAt NerN (NerP one) 351 = (.add (.mul (.fv 16) (.bv 47)) (.mul (.fv 15) (.bv 46))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_47 h b l w, fy15 l, fy16 l]
  try simp only [un]
  try ring

theorem Ner_353 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 353 = oL (tlN l w).toPt (un (tlN l w).toPt (xnN l)) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 353, show stopAt NerN (NerP one) 353 = (.add (.mul (.bv 47) (.bv 254)) (.mul (.bv 46) (.bv 253))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_47 h b l w, Ner_253 h b l w, Ner_254 h b l w]
  try simp only [oL, un]
  try ring

theorem Ner_357 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 357 = Nu2 (tlN l w).toPt (un (tlN l w).toPt (xnN l)) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 357, show stopAt NerN (NerP one) 357 = (.add (.mul (.fv 20) (.mul (.bv 46) (.bv 46))) (.mul (.fv 3) (.bv 250))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_250 h b l w, fN3 l w, fy20 l]
  try simp only [Nu2, Vv, V4, un_W, un_G, un_Q]
  try ring

theorem Ner_358 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 358 = Nu3 (tlN l w).toPt (un (tlN l w).toPt (xnN l)) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 358, show stopAt NerN (NerP one) 358 = (.sub (.mul (.fv 20) (.mul (.bv 46) (.bv 46))) (.mul (.bv 47) (.bv 250))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_47 h b l w, Ner_250 h b l w, fy20 l]
  try simp only [Nu3, Vv, V4, un_W, un_G, un_Q]
  try ring

theorem Ner_359 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 359 = (un (tlN l w).toPt (xnN l)).U + (tlN l w).u * (xnN l).W := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 359, show stopAt NerN (NerP one) 359 = (.add (.mul (.fv 3) (.fv 19)) (.bv 351)) from by krefl]
  simp only [SE.eval, Ner_351 h b l w, fN3 l w, fy19 l]
  try ring

theorem Ner_361 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 361 = (un (tlN l w).toPt (xnN l)).U - (tlN l w).v * (xnN l).W := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 361, show stopAt NerN (NerP one) 361 = (.sub (.bv 351) (.mul (.fv 19) (.bv 47))) from by krefl]
  simp only [SE.eval, Ner_47 h b l w, Ner_351 h b l w, fy19 l]
  try ring

theorem Ner_365 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 365 = K20 (tlN l w).toPt (un (tlN l w).toPt (xnN l)) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 365, show stopAt NerN (NerP one) 365 = (.add (.mul (.bv 76) (.add (.bv 353) (.bv 359))) (.mul (.fv 3) (.bv 357))) from by krefl]
  simp only [SE.eval, Ner_76 h b l w, Ner_353 h b l w, Ner_357 h b l w, Ner_359 h b l w, fN3 l w]
  try simp only [K20, un_W]
  try ring

theorem Ner_367 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 367 = K21 (tlN l w).toPt (un (tlN l w).toPt (xnN l)) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 367, show stopAt NerN (NerP one) 367 = (.add (.mul (.fv 3) (.bv 357)) (.mul (.bv 74) (.bv 359))) from by krefl]
  simp only [SE.eval, Ner_74 h b l w, Ner_357 h b l w, Ner_359 h b l w, fN3 l w]
  try simp only [K21, un_W]
  try ring

theorem Ner_371 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 371 = K30 (tlN l w).toPt (un (tlN l w).toPt (xnN l)) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 371, show stopAt NerN (NerP one) 371 = (.sub (.mul (.bv 77) (.add (.bv 353) (.bv 361))) (.mul (.bv 47) (.bv 358))) from by krefl]
  simp only [SE.eval, Ner_47 h b l w, Ner_77 h b l w, Ner_353 h b l w, Ner_358 h b l w, Ner_361 h b l w]
  try simp only [K30, un_W]
  try ring

theorem Ner_373 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 373 = K31 (tlN l w).toPt (un (tlN l w).toPt (xnN l)) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 373, show stopAt NerN (NerP one) 373 = (.sub (.mul (.bv 75) (.bv 361)) (.mul (.bv 47) (.bv 358))) from by krefl]
  simp only [SE.eval, Ner_47 h b l w, Ner_75 h b l w, Ner_358 h b l w, Ner_361 h b l w]
  try simp only [K31, un_W]
  try ring

theorem Ner_379 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 379 = X2 (tlN l w).toPt (un (tlN l w).toPt (xnN l)) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 379, show stopAt NerN (NerP one) 379 = (.sub (.mul (.bv 54) (.sub (.mul (.bv 235) (.bv 365)) (.mul (.bv 105) (.bv 353)))) (.mul (.bv 239) (.bv 367))) from by krefl]
  simp only [SE.eval, Ner_54 h b l w, Ner_105 h b l w, Ner_235 h b l w, Ner_239 h b l w, Ner_353 h b l w, Ner_365 h b l w, Ner_367 h b l w]
  try simp only [X2, d02, d12]
  try ring

theorem Ner_386 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 386 = X3 (tlN l w).toPt (un (tlN l w).toPt (xnN l)) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 386, show stopAt NerN (NerP one) 386 = (.neg (.add (.mul (.bv 54) (.add (.mul (.bv 243) (.bv 371)) (.mul (.bv 106) (.bv 353)))) (.mul (.bv 247) (.bv 373)))) from by krefl]
  simp only [SE.eval, Ner_54 h b l w, Ner_106 h b l w, Ner_243 h b l w, Ner_247 h b l w, Ner_353 h b l w, Ner_371 h b l w, Ner_373 h b l w]
  try simp only [X3, d03, d13]
  try ring

theorem Ner_401 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 401 = linF (tlN l w).toPt (xnN l) (PH2 (tlN l w) (lt3 l w)) (PH3 (tlN l w) (lt2 l w)) (PH0 (tlN l w)) 4 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 401, show stopAt NerN (NerP one) 401 = (.sub (.sub (.mul (.bv 104) (.add (.smul 2 (.bv 379)) (.mul (.bv 46) (.bv 208)))) (.mul (.bv 103) (.add (.smul 2 (.bv 386)) (.mul (.bv 46) (.bv 215))))) (.smul 6 (.mul (.fv 21) (.mul (.bv 103) (.mul (.fv 10) (.mul (.bv 90) (.bv 104))))))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_90 h b l w, Ner_103 h b l w, Ner_104 h b l w, Ner_208 h b l w, Ner_215 h b l w, Ner_379 h b l w, Ner_386 h b l w, fN10 l w, fy21 l, Int.cast_ofNat]
  try simp only [linF]
  try ring

theorem Ner_415 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 415 = linF (tlN l w).toPt (xnN l) (PH2 (tlN l w) (lt3 l w)) (PH3 (tlN l w) (lt2 l w)) (PH0 (tlN l w)) 5 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 415, show stopAt NerN (NerP one) 415 = (.sub (.smul 2 (.mul (.fv 20) (.bv 103))) (.mul (.bv 73) (.add (.bv 208) (.add (.smul 2 (.mul (.fv 3) (.sub (.mul (.bv 365) (.mul (.bv 54) (.bv 236))) (.mul (.bv 240) (.bv 367))))) (.smul 6 (.mul (.fv 21) (.bv 112))))))) from by krefl]
  simp only [SE.eval, Ner_54 h b l w, Ner_73 h b l w, Ner_103 h b l w, Ner_112 h b l w, Ner_208 h b l w, Ner_236 h b l w, Ner_240 h b l w, Ner_365 h b l w, Ner_367 h b l w, fN3 l w, fy20 l, fy21 l, Int.cast_ofNat]
  try simp only [linF]
  try ring

theorem Ner_429 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 429 = linF (tlN l w).toPt (xnN l) (PH2 (tlN l w) (lt3 l w)) (PH3 (tlN l w) (lt2 l w)) (PH0 (tlN l w)) 6 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 429, show stopAt NerN (NerP one) 429 = (.sub (.smul 2 (.mul (.fv 20) (.bv 104))) (.mul (.bv 73) (.add (.bv 215) (.sub (.smul 2 (.mul (.bv 47) (.add (.mul (.bv 371) (.mul (.bv 54) (.bv 244))) (.mul (.bv 248) (.bv 373))))) (.smul 6 (.mul (.fv 21) (.bv 110))))))) from by krefl]
  simp only [SE.eval, Ner_47 h b l w, Ner_54 h b l w, Ner_73 h b l w, Ner_104 h b l w, Ner_110 h b l w, Ner_215 h b l w, Ner_244 h b l w, Ner_248 h b l w, Ner_371 h b l w, Ner_373 h b l w, fy20 l, fy21 l, Int.cast_ofNat]
  try simp only [linF]
  try ring

theorem Ner_430 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 430 = l.getD 22 0 * (tlN l w).S := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 430, show stopAt NerN (NerP one) 430 = (.mul (.fv 22) (.bv 46)) from by krefl]
  simp only [SE.eval, Ner_46 h b l w]
  try ring

theorem Ner_432 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 432 = (ndN l w).Uh := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 432, show stopAt NerN (NerP one) 432 = (.add (.fv 15) (.mul (.fv 16) (.bv 430))) from by krefl]
  simp only [SE.eval, Ner_430 h b l w, fy15 l, fy16 l]
  try simp only [ndN_Uh]
  try ring

theorem Ner_434 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 434 = (ndN l w).Lh := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 434, show stopAt NerN (NerP one) 434 = (.add (.fv 17) (.mul (.fv 18) (.bv 430))) from by krefl]
  simp only [SE.eval, Ner_430 h b l w, fy17 l, fy18 l]
  try simp only [ndN_Lh]
  try ring

theorem Ner_439 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 439 = P32N.z2 (ndN l w) (n2N l) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 439, show stopAt NerN (NerP one) 439 = (.add (.mul (.fv 23) (.mul (.bv 46) (.bv 46))) (.mul (.fv 3) (.fv 25))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, fN3 l w]
  try simp only [P32N.z2, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_440 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 440 = P32N.oLt (ndN l w) (n2N l) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 440, show stopAt NerN (NerP one) 440 = (.mul (.fv 24) (.bv 188)) from by krefl]
  simp only [SE.eval, Ner_188 h b l w]
  try simp only [P32N.oLt, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_447 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 447 = P32N.Vt (ndN l w) (n2N l) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 447, show stopAt NerN (NerP one) 447 = (.add (.fv 25) (.mul (.fv 27) (.mul (.fv 1) (.fv 1)))) from by krefl]
  simp only [SE.eval, fN1 l w]
  try simp only [P32N.Vt, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_449 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 449 = P32N.m2 (ndN l w) (n2N l) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 449, show stopAt NerN (NerP one) 449 = (.add (.mul (.fv 26) (.mul (.mul (.bv 46) (.bv 46)) (.mul (.bv 46) (.bv 46)))) (.mul (.fv 3) (.bv 447))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_447 h b l w, fN3 l w]
  try simp only [P32N.m2, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_451 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 451 = P32N.t20 (ndN l w) (n2N l) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 451, show stopAt NerN (NerP one) 451 = (.add (.mul (.bv 76) (.add (.bv 439) (.mul (.mul (.bv 46) (.bv 46)) (.bv 440)))) (.mul (.fv 3) (.bv 449))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_76 h b l w, Ner_439 h b l w, Ner_440 h b l w, Ner_449 h b l w, fN3 l w]
  try simp only [P32N.t20, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_458 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 458 = P32N.t21 (ndN l w) (n2N l) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 458, show stopAt NerN (NerP one) 458 = (.add (.mul (.fv 3) (.bv 449)) (.mul (.bv 74) (.bv 439))) from by krefl]
  simp only [SE.eval, Ner_74 h b l w, Ner_439 h b l w, Ner_449 h b l w, fN3 l w]
  try simp only [P32N.t21, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_467 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 467 = P32N.Sg2 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 467, show stopAt NerN (NerP one) 467 = (.add (.mul (.fv 3) (.fv 19)) (.mul (.bv 46) (.bv 432))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_432 h b l w, fN3 l w, fy19 l]
  try simp only [P32N.Sg2, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_472 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 472 = (tlN l w).toPt.l2 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 472, show stopAt NerN (NerP one) 472 = (.mul (.bv 110) (.bv 188)) from by krefl]
  simp only [SE.eval, Ner_110 h b l w, Ner_188 h b l w]
  try simp only [Pt.l2]
  try ring

theorem Ner_474 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 474 = (tlN l w).toPt.l3 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 474, show stopAt NerN (NerP one) 474 = (.mul (.bv 112) (.bv 188)) from by krefl]
  simp only [SE.eval, Ner_112 h b l w, Ner_188 h b l w]
  try simp only [Pt.l3]
  try ring

theorem Ner_477 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 477 = P32N.e2w (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 477, show stopAt NerN (NerP one) 477 = (.mul (.fv 22) (.mul (.fv 10) (.bv 104))) from by krefl]
  simp only [SE.eval, Ner_104 h b l w, fN10 l w]
  try simp only [P32N.e2w, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_483 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 483 = P32N.sg3 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 483, show stopAt NerN (NerP one) 483 = (.sub (.bv 432) (.mul (.fv 19) (.bv 430))) from by krefl]
  simp only [SE.eval, Ner_430 h b l w, Ner_432 h b l w, fy19 l]
  try simp only [P32N.sg3, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_485 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 485 = P32N.nn3 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 485, show stopAt NerN (NerP one) 485 = (.sub (.fv 20) (.mul (.fv 22) (.bv 250))) from by krefl]
  simp only [SE.eval, Ner_250 h b l w, fy20 l]
  try simp only [P32N.nn3, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_490 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 490 = P32N.tau (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 490, show stopAt NerN (NerP one) 490 = (.neg (.mul (.bv 113) (.add (.add (.mul (.bv 434) (.add (.add (.cst one 0) (.bv 472)) (.bv 474))) (.mul (.bv 477) (.add (.bv 357) (.mul (.bv 46) (.bv 467))))) (.mul (.bv 112) (.add (.bv 483) (.bv 485)))))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_112 h b l w, Ner_113 h b l w, Ner_357 h b l w, Ner_434 h b l w, Ner_467 h b l w, Ner_472 h b l w, Ner_474 h b l w, Ner_477 h b l w, Ner_483 h b l w, Ner_485 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [P32N.tau, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_491 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 491 = P32N.th (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 491, show stopAt NerN (NerP one) 491 = (.mul (.bv 188) (.bv 490)) from by krefl]
  simp only [SE.eval, Ner_188 h b l w, Ner_490 h b l w]
  try simp only [P32N.th, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_503 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 503 = P32N.n21 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 503, show stopAt NerN (NerP one) 503 = (.sub (.mul (.bv 91) (.sub (.sub (.mul (.mul (.bv 46) (.bv 46)) (.mul (.bv 467) (.bv 467))) (.mul (.bv 357) (.bv 357))) (.smul 2 (.mul (.mul (.mul (.bv 46) (.bv 46)) (.bv 491)) (.add (.mul (.bv 467) (.mul (.fv 3) (.mul (.bv 46) (.bv 46)))) (.mul (.bv 74) (.bv 357))))))) (.mul (.mul (.mul (.bv 46) (.bv 46)) (.mul (.bv 46) (.bv 46))) (.mul (.bv 491) (.bv 491)))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_74 h b l w, Ner_91 h b l w, Ner_357 h b l w, Ner_467 h b l w, Ner_491 h b l w, fN3 l w, Int.cast_ofNat]
  try simp only [P32N.n21, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_506 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 506 = P32N.k21 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 506, show stopAt NerN (NerP one) 506 = (.mul (.bv 91) (.add (.mul (.fv 3) (.bv 357)) (.mul (.bv 74) (.bv 467)))) from by krefl]
  simp only [SE.eval, Ner_74 h b l w, Ner_91 h b l w, Ner_357 h b l w, Ner_467 h b l w, fN3 l w]
  try simp only [P32N.k21, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_516 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 516 = P32N.u21 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 516, show stopAt NerN (NerP one) 516 = (.sub (.bv 467) (.mul (.mul (.bv 46) (.bv 46)) (.mul (.fv 3) (.bv 491)))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_467 h b l w, Ner_491 h b l w, fN3 l w]
  try simp only [P32N.u21, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_520 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 520 = P32N.j21 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 520, show stopAt NerN (NerP one) 520 = (.mul (.bv 92) (.sub (.mul (.bv 74) (.sub (.smul 15 (.mul (.mul (.bv 46) (.bv 46)) (.mul (.bv 506) (.bv 506)))) (.smul 3 (.bv 503)))) (.smul 6 (.mul (.mul (.mul (.bv 46) (.bv 46)) (.bv 506)) (.bv 516))))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_74 h b l w, Ner_92 h b l w, Ner_503 h b l w, Ner_506 h b l w, Ner_516 h b l w, Int.cast_ofNat]
  try simp only [P32N.j21, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_521 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 521 = P32N.la (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 521, show stopAt NerN (NerP one) 521 = (.mul (.bv 188) (.bv 434)) from by krefl]
  simp only [SE.eval, Ner_188 h b l w, Ner_434 h b l w]
  try simp only [P32N.la, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_523 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 523 = P32N.sl2 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 523, show stopAt NerN (NerP one) 523 = (.add (.bv 467) (.mul (.bv 46) (.bv 521))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_467 h b l w, Ner_521 h b l w]
  try simp only [P32N.sl2, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_534 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 534 = P32N.n20 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 534, show stopAt NerN (NerP one) 534 = (.sub (.mul (.bv 95) (.sub (.sub (.mul (.mul (.bv 46) (.bv 46)) (.mul (.bv 523) (.bv 523))) (.mul (.bv 357) (.bv 357))) (.smul 2 (.mul (.mul (.mul (.bv 46) (.bv 46)) (.bv 491)) (.add (.mul (.mul (.fv 3) (.mul (.bv 46) (.bv 46))) (.bv 523)) (.mul (.bv 76) (.bv 357))))))) (.mul (.mul (.mul (.bv 46) (.bv 46)) (.mul (.bv 46) (.bv 46))) (.mul (.bv 491) (.bv 491)))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_76 h b l w, Ner_95 h b l w, Ner_357 h b l w, Ner_491 h b l w, Ner_523 h b l w, fN3 l w, Int.cast_ofNat]
  try simp only [P32N.n20, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_537 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 537 = P32N.k20 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 537, show stopAt NerN (NerP one) 537 = (.mul (.bv 95) (.add (.mul (.fv 3) (.bv 357)) (.mul (.bv 76) (.bv 523)))) from by krefl]
  simp only [SE.eval, Ner_76 h b l w, Ner_95 h b l w, Ner_357 h b l w, Ner_523 h b l w, fN3 l w]
  try simp only [P32N.k20, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_545 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 545 = P32N.u20 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 545, show stopAt NerN (NerP one) 545 = (.sub (.bv 523) (.mul (.mul (.bv 46) (.bv 46)) (.mul (.fv 3) (.bv 491)))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_491 h b l w, Ner_523 h b l w, fN3 l w]
  try simp only [P32N.u20, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_549 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 549 = P32N.j20 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 549, show stopAt NerN (NerP one) 549 = (.mul (.bv 96) (.sub (.mul (.bv 76) (.sub (.smul 15 (.mul (.mul (.bv 46) (.bv 46)) (.mul (.bv 537) (.bv 537)))) (.smul 3 (.bv 534)))) (.smul 6 (.mul (.mul (.mul (.bv 46) (.bv 46)) (.bv 537)) (.bv 545))))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_76 h b l w, Ner_96 h b l w, Ner_534 h b l w, Ner_537 h b l w, Ner_545 h b l w, Int.cast_ofNat]
  try simp only [P32N.j20, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_563 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 563 = P32N.n23 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 563, show stopAt NerN (NerP one) 563 = (.sub (.sub (.smul 2 (.mul (.mul (.mul (.bv 46) (.bv 46)) (.bv 491)) (.add (.fv 19) (.fv 21)))) (.add (.add (.mul (.fv 19) (.fv 19)) (.smul 2 (.mul (.fv 19) (.fv 21)))) (.mul (.mul (.fv 1) (.fv 1)) (.mul (.fv 21) (.fv 21))))) (.mul (.mul (.mul (.bv 46) (.bv 46)) (.mul (.bv 46) (.bv 46))) (.mul (.bv 491) (.bv 491)))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_491 h b l w, fN1 l w, fy19 l, fy21 l, Int.cast_ofNat]
  try simp only [P32N.n23, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_569 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 569 = P32N.u23 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 569, show stopAt NerN (NerP one) 569 = (.sub (.fv 19) (.mul (.mul (.bv 46) (.bv 46)) (.bv 491))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_491 h b l w, fy19 l]
  try simp only [P32N.u23, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_572 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 572 = P32N.j23 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 572, show stopAt NerN (NerP one) 572 = (.add (.sub (.smul 15 (.mul (.mul (.bv 46) (.bv 46)) (.mul (.fv 21) (.fv 21)))) (.smul 3 (.bv 563))) (.smul 6 (.mul (.mul (.fv 21) (.mul (.bv 46) (.bv 46))) (.bv 569)))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_563 h b l w, Ner_569 h b l w, fy21 l, Int.cast_ofNat]
  try simp only [P32N.j23, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_574 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 574 = P32N.qs2 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 574, show stopAt NerN (NerP one) 574 = (.add (.sub (.bv 520) (.mul (.bv 54) (.bv 549))) (.mul (.bv 112) (.bv 572))) from by krefl]
  simp only [SE.eval, Ner_54 h b l w, Ner_112 h b l w, Ner_520 h b l w, Ner_549 h b l w, Ner_572 h b l w]
  try simp only [P32N.qs2, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_580 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 580 = P32N.a2v (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 580, show stopAt NerN (NerP one) 580 = (.sub (.fv 2) (.mul (.fv 3) (.add (.bv 46) (.cst one 0)))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, fN2 l w, fN3 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [P32N.a2v, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_585 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 585 = P32N.A2 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 585, show stopAt NerN (NerP one) 585 = (.add (.add (.bv 357) (.mul (.bv 46) (.bv 467))) (.mul (.mul (.bv 46) (.bv 46)) (.add (.bv 521) (.mul (.bv 491) (.add (.cst one 0) (.bv 580)))))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_357 h b l w, Ner_467 h b l w, Ner_491 h b l w, Ner_521 h b l w, Ner_580 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [P32N.A2, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_600 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 600 = P32N.a3v (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 600, show stopAt NerN (NerP one) 600 = (.add (.fv 2) (.mul (.bv 47) (.add (.bv 46) (.cst one 0)))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_47 h b l w, fN2 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [P32N.a3v, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_603 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 603 = P32N.A3 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 603, show stopAt NerN (NerP one) 603 = (.add (.add (.add (.bv 483) (.bv 485)) (.bv 521)) (.mul (.bv 491) (.add (.cst one 0) (.bv 600)))) from by krefl]
  simp only [SE.eval, Ner_483 h b l w, Ner_485 h b l w, Ner_491 h b l w, Ner_521 h b l w, Ner_600 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [P32N.A3, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_609 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 609 = P32N.rb1 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 609, show stopAt NerN (NerP one) 609 = (.neg (.smul 3 (.mul (.bv 67) (.add (.add (.mul (.bv 114) (.mul (.bv 195) (.add (.bv 434) (.bv 490)))) (.mul (.bv 99) (.mul (.bv 585) (.mul (.bv 198) (.bv 477))))) (.mul (.bv 101) (.mul (.mul (.bv 112) (.bv 201)) (.bv 603))))))) from by krefl]
  simp only [SE.eval, Ner_67 h b l w, Ner_99 h b l w, Ner_101 h b l w, Ner_112 h b l w, Ner_114 h b l w, Ner_195 h b l w, Ner_198 h b l w, Ner_201 h b l w, Ner_434 h b l w, Ner_477 h b l w, Ner_490 h b l w, Ner_585 h b l w, Ner_603 h b l w, Int.cast_ofNat]
  try simp only [P32N.rb1, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_612 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 612 = P32N.gt2 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 612, show stopAt NerN (NerP one) 612 = (.sub (.neg (.smul 3 (.mul (.bv 99) (.mul (.mul (.bv 198) (.mul (.bv 67) (.bv 67))) (.bv 585))))) (.mul (.mul (.bv 46) (.bv 46)) (.mul (.bv 188) (.bv 609)))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_67 h b l w, Ner_99 h b l w, Ner_188 h b l w, Ner_198 h b l w, Ner_585 h b l w, Ner_609 h b l w, Int.cast_ofNat]
  try simp only [P32N.gt2, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_615 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 615 = P32N.P2s (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 615, show stopAt NerN (NerP one) 615 = (.neg (.add (.smul 2 (.bv 574)) (.mul (.mul (.bv 46) (.bv 46)) (.bv 612)))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_574 h b l w, Ner_612 h b l w, Int.cast_ofNat]
  try simp only [P32N.P2s, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_617 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 617 = P32N.nearF (ndN l w) (n2N l) 0 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 617, show stopAt NerN (NerP one) 617 = (.sub (.add (.mul (.bv 103) (.mul (.fv 23) (.mul (.bv 46) (.bv 46)))) (.mul (.bv 73) (.sub (.sub (.mul (.bv 54) (.sub (.mul (.mul (.bv 76) (.bv 236)) (.bv 451)) (.mul (.bv 105) (.mul (.mul (.bv 46) (.bv 46)) (.bv 440))))) (.mul (.mul (.bv 74) (.bv 240)) (.bv 458))) (.smul 3 (.mul (.fv 27) (.bv 112)))))) (.mul (.bv 73) (.bv 615))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_54 h b l w, Ner_73 h b l w, Ner_74 h b l w, Ner_76 h b l w, Ner_103 h b l w, Ner_105 h b l w, Ner_112 h b l w, Ner_236 h b l w, Ner_240 h b l w, Ner_440 h b l w, Ner_451 h b l w, Ner_458 h b l w, Ner_615 h b l w, Int.cast_ofNat]
  try simp only [P32N.nearF, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_621 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 621 = P32N.z3 (ndN l w) (n2N l) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 621, show stopAt NerN (NerP one) 621 = (.sub (.fv 23) (.mul (.fv 22) (.fv 25))) from by krefl]
  simp only [SE.eval]
  try simp only [P32N.z3, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_626 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 626 = P32N.m3 (ndN l w) (n2N l) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 626, show stopAt NerN (NerP one) 626 = (.sub (.mul (.fv 26) (.mul (.bv 46) (.bv 46))) (.mul (.fv 22) (.bv 447))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_447 h b l w]
  try simp only [P32N.m3, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_628 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 628 = P32N.t30 (ndN l w) (n2N l) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 628, show stopAt NerN (NerP one) 628 = (.sub (.mul (.bv 77) (.add (.bv 440) (.bv 621))) (.mul (.bv 47) (.bv 626))) from by krefl]
  simp only [SE.eval, Ner_47 h b l w, Ner_77 h b l w, Ner_440 h b l w, Ner_621 h b l w, Ner_626 h b l w]
  try simp only [P32N.t30, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_635 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 635 = P32N.t31 (ndN l w) (n2N l) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 635, show stopAt NerN (NerP one) 635 = (.sub (.mul (.bv 75) (.bv 621)) (.mul (.bv 47) (.bv 626))) from by krefl]
  simp only [SE.eval, Ner_47 h b l w, Ner_75 h b l w, Ner_621 h b l w, Ner_626 h b l w]
  try simp only [P32N.t31, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_653 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 653 = P32N.n31 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 653, show stopAt NerN (NerP one) 653 = (.sub (.mul (.bv 93) (.sub (.sub (.mul (.bv 483) (.bv 483)) (.mul (.bv 485) (.bv 485))) (.smul 2 (.mul (.bv 491) (.sub (.mul (.bv 75) (.bv 485)) (.mul (.bv 79) (.bv 483))))))) (.mul (.bv 491) (.bv 491))) from by krefl]
  simp only [SE.eval, Ner_75 h b l w, Ner_79 h b l w, Ner_93 h b l w, Ner_483 h b l w, Ner_485 h b l w, Ner_491 h b l w, Int.cast_ofNat]
  try simp only [P32N.n31, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_657 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 657 = P32N.k31 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 657, show stopAt NerN (NerP one) 657 = (.mul (.bv 93) (.sub (.mul (.bv 75) (.bv 483)) (.mul (.bv 79) (.bv 485)))) from by krefl]
  simp only [SE.eval, Ner_75 h b l w, Ner_79 h b l w, Ner_93 h b l w, Ner_483 h b l w, Ner_485 h b l w]
  try simp only [P32N.k31, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_669 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 669 = P32N.j31 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 669, show stopAt NerN (NerP one) 669 = (.mul (.bv 94) (.sub (.mul (.bv 75) (.sub (.smul 15 (.mul (.bv 657) (.bv 657))) (.smul 3 (.bv 653)))) (.smul 6 (.mul (.bv 657) (.add (.bv 483) (.mul (.bv 46) (.mul (.bv 47) (.bv 491)))))))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_47 h b l w, Ner_75 h b l w, Ner_94 h b l w, Ner_483 h b l w, Ner_491 h b l w, Ner_653 h b l w, Ner_657 h b l w, Int.cast_ofNat]
  try simp only [P32N.j31, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_670 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 670 = P32N.sl3 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 670, show stopAt NerN (NerP one) 670 = (.add (.bv 483) (.bv 521)) from by krefl]
  simp only [SE.eval, Ner_483 h b l w, Ner_521 h b l w]
  try simp only [P32N.sl3, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_680 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 680 = P32N.n30 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 680, show stopAt NerN (NerP one) 680 = (.sub (.mul (.bv 97) (.sub (.sub (.mul (.bv 670) (.bv 670)) (.mul (.bv 485) (.bv 485))) (.smul 2 (.mul (.bv 491) (.sub (.mul (.bv 77) (.bv 485)) (.mul (.bv 79) (.bv 670))))))) (.mul (.bv 491) (.bv 491))) from by krefl]
  simp only [SE.eval, Ner_77 h b l w, Ner_79 h b l w, Ner_97 h b l w, Ner_485 h b l w, Ner_491 h b l w, Ner_670 h b l w, Int.cast_ofNat]
  try simp only [P32N.n30, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_683 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 683 = P32N.k30 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 683, show stopAt NerN (NerP one) 683 = (.mul (.bv 97) (.sub (.mul (.bv 77) (.bv 670)) (.mul (.bv 79) (.bv 485)))) from by krefl]
  simp only [SE.eval, Ner_77 h b l w, Ner_79 h b l w, Ner_97 h b l w, Ner_485 h b l w, Ner_670 h b l w]
  try simp only [P32N.k30, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_693 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 693 = P32N.j30 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 693, show stopAt NerN (NerP one) 693 = (.mul (.bv 98) (.sub (.mul (.bv 77) (.sub (.smul 15 (.mul (.bv 683) (.bv 683))) (.smul 3 (.bv 680)))) (.smul 6 (.mul (.bv 683) (.add (.mul (.bv 46) (.mul (.bv 47) (.bv 491))) (.bv 670)))))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_47 h b l w, Ner_77 h b l w, Ner_98 h b l w, Ner_491 h b l w, Ner_670 h b l w, Ner_680 h b l w, Ner_683 h b l w, Int.cast_ofNat]
  try simp only [P32N.j30, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_698 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 698 = P32N.qs3 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 698, show stopAt NerN (NerP one) 698 = (.sub (.mul (.mul (.bv 46) (.bv 46)) (.add (.bv 669) (.mul (.bv 54) (.bv 693)))) (.mul (.bv 477) (.bv 572))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_54 h b l w, Ner_477 h b l w, Ner_572 h b l w, Ner_669 h b l w, Ner_693 h b l w]
  try simp only [P32N.qs3, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_705 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 705 = P32N.gt3 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 705, show stopAt NerN (NerP one) 705 = (.sub (.neg (.smul 3 (.mul (.bv 101) (.mul (.bv 603) (.mul (.bv 201) (.mul (.bv 67) (.bv 67))))))) (.mul (.bv 188) (.bv 609))) from by krefl]
  simp only [SE.eval, Ner_67 h b l w, Ner_101 h b l w, Ner_188 h b l w, Ner_201 h b l w, Ner_603 h b l w, Ner_609 h b l w, Int.cast_ofNat]
  try simp only [P32N.gt3, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_708 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 708 = P32N.P3s (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 708, show stopAt NerN (NerP one) 708 = (.neg (.add (.smul 2 (.bv 698)) (.mul (.mul (.bv 46) (.bv 46)) (.bv 705)))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_698 h b l w, Ner_705 h b l w, Int.cast_ofNat]
  try simp only [P32N.P3s, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_710 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 710 = P32N.nearF (ndN l w) (n2N l) 1 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 710, show stopAt NerN (NerP one) 710 = (.sub (.sub (.mul (.fv 23) (.bv 104)) (.mul (.bv 73) (.sub (.add (.mul (.bv 54) (.add (.mul (.mul (.bv 77) (.bv 244)) (.bv 628)) (.mul (.bv 106) (.bv 440)))) (.mul (.mul (.bv 75) (.bv 248)) (.bv 635))) (.smul 3 (.mul (.fv 27) (.bv 477)))))) (.mul (.bv 73) (.bv 708))) from by krefl]
  simp only [SE.eval, Ner_54 h b l w, Ner_73 h b l w, Ner_75 h b l w, Ner_77 h b l w, Ner_104 h b l w, Ner_106 h b l w, Ner_244 h b l w, Ner_248 h b l w, Ner_440 h b l w, Ner_477 h b l w, Ner_628 h b l w, Ner_635 h b l w, Ner_708 h b l w, Int.cast_ofNat]
  try simp only [P32N.nearF, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_723 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 723 = P32N.w20 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 723, show stopAt NerN (NerP one) 723 = (.add (.bv 357) (.mul (.mul (.bv 46) (.bv 46)) (.mul (.bv 76) (.bv 491)))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_76 h b l w, Ner_357 h b l w, Ner_491 h b l w]
  try simp only [P32N.w20, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_727 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 727 = P32N.h20 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 727, show stopAt NerN (NerP one) 727 = (.mul (.bv 96) (.add (.mul (.fv 3) (.sub (.smul 15 (.mul (.mul (.bv 46) (.bv 46)) (.mul (.bv 537) (.bv 537)))) (.smul 3 (.bv 534)))) (.smul 6 (.mul (.bv 537) (.bv 723))))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_96 h b l w, Ner_534 h b l w, Ner_537 h b l w, Ner_723 h b l w, fN3 l w, Int.cast_ofNat]
  try simp only [P32N.h20, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_732 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 732 = P32N.w21 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 732, show stopAt NerN (NerP one) 732 = (.add (.bv 357) (.mul (.mul (.bv 46) (.bv 46)) (.mul (.bv 74) (.bv 491)))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_74 h b l w, Ner_357 h b l w, Ner_491 h b l w]
  try simp only [P32N.w21, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_736 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 736 = P32N.h21 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 736, show stopAt NerN (NerP one) 736 = (.mul (.bv 92) (.add (.mul (.fv 3) (.sub (.smul 15 (.mul (.mul (.bv 46) (.bv 46)) (.mul (.bv 506) (.bv 506)))) (.smul 3 (.bv 503)))) (.smul 6 (.mul (.bv 506) (.bv 732))))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_92 h b l w, Ner_503 h b l w, Ner_506 h b l w, Ner_732 h b l w, fN3 l w, Int.cast_ofNat]
  try simp only [P32N.h21, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_738 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 738 = P32N.w23 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 738, show stopAt NerN (NerP one) 738 = (.sub (.bv 250) (.mul (.mul (.bv 46) (.bv 46)) (.bv 491))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_250 h b l w, Ner_491 h b l w]
  try simp only [P32N.w23, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_741 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 741 = P32N.h23 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 741, show stopAt NerN (NerP one) 741 = (.add (.sub (.smul 15 (.mul (.mul (.bv 46) (.bv 46)) (.mul (.fv 21) (.fv 21)))) (.smul 3 (.bv 563))) (.smul 6 (.mul (.fv 21) (.bv 738)))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_563 h b l w, Ner_738 h b l w, fy21 l, Int.cast_ofNat]
  try simp only [P32N.h23, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_743 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 743 = P32N.qn2 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 743, show stopAt NerN (NerP one) 743 = (.add (.sub (.mul (.bv 54) (.bv 727)) (.bv 736)) (.mul (.bv 112) (.bv 741))) from by krefl]
  simp only [SE.eval, Ner_54 h b l w, Ner_112 h b l w, Ner_727 h b l w, Ner_736 h b l w, Ner_741 h b l w]
  try simp only [P32N.qn2, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_745 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 745 = P32N.P2n (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 745, show stopAt NerN (NerP one) 745 = (.sub (.mul (.bv 46) (.bv 612)) (.smul 2 (.bv 743))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_612 h b l w, Ner_743 h b l w, Int.cast_ofNat]
  try simp only [P32N.P2n, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_747 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 747 = P32N.nearF (ndN l w) (n2N l) 2 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 747, show stopAt NerN (NerP one) 747 = (.sub (.sub (.mul (.bv 103) (.mul (.fv 26) (.mul (.bv 46) (.bv 46)))) (.mul (.bv 73) (.add (.smul 3 (.mul (.fv 27) (.bv 112))) (.mul (.fv 3) (.sub (.mul (.mul (.bv 54) (.bv 236)) (.bv 451)) (.mul (.bv 240) (.bv 458))))))) (.mul (.bv 73) (.bv 745))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_54 h b l w, Ner_73 h b l w, Ner_103 h b l w, Ner_112 h b l w, Ner_236 h b l w, Ner_240 h b l w, Ner_451 h b l w, Ner_458 h b l w, Ner_745 h b l w, fN3 l w, Int.cast_ofNat]
  try simp only [P32N.nearF, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_764 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 764 = P32N.h31 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 764, show stopAt NerN (NerP one) 764 = (.mul (.bv 94) (.sub (.mul (.bv 79) (.sub (.smul 15 (.mul (.bv 657) (.bv 657))) (.smul 3 (.bv 653)))) (.smul 6 (.mul (.bv 657) (.add (.bv 485) (.mul (.bv 75) (.bv 491))))))) from by krefl]
  simp only [SE.eval, Ner_75 h b l w, Ner_79 h b l w, Ner_94 h b l w, Ner_485 h b l w, Ner_491 h b l w, Ner_653 h b l w, Ner_657 h b l w, Int.cast_ofNat]
  try simp only [P32N.h31, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_771 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 771 = P32N.h30 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 771, show stopAt NerN (NerP one) 771 = (.mul (.bv 98) (.sub (.mul (.bv 79) (.sub (.smul 15 (.mul (.bv 683) (.bv 683))) (.smul 3 (.bv 680)))) (.smul 6 (.mul (.bv 683) (.add (.bv 485) (.mul (.bv 77) (.bv 491))))))) from by krefl]
  simp only [SE.eval, Ner_77 h b l w, Ner_79 h b l w, Ner_98 h b l w, Ner_485 h b l w, Ner_491 h b l w, Ner_680 h b l w, Ner_683 h b l w, Int.cast_ofNat]
  try simp only [P32N.h30, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_776 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 776 = P32N.qn3 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 776, show stopAt NerN (NerP one) 776 = (.sub (.mul (.bv 46) (.add (.bv 764) (.mul (.bv 54) (.bv 771)))) (.mul (.bv 477) (.bv 741))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_54 h b l w, Ner_477 h b l w, Ner_741 h b l w, Ner_764 h b l w, Ner_771 h b l w]
  try simp only [P32N.qn3, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_778 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 778 = P32N.P3n (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 778, show stopAt NerN (NerP one) 778 = (.sub (.mul (.bv 46) (.bv 705)) (.smul 2 (.bv 776))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_705 h b l w, Ner_776 h b l w, Int.cast_ofNat]
  try simp only [P32N.P3n, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_780 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 780 = P32N.nearF (ndN l w) (n2N l) 3 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 780, show stopAt NerN (NerP one) 780 = (.sub (.sub (.mul (.fv 26) (.bv 104)) (.mul (.bv 73) (.sub (.mul (.mul (.fv 22) (.mul (.bv 46) (.bv 46))) (.add (.mul (.mul (.bv 54) (.bv 244)) (.bv 628)) (.mul (.bv 248) (.bv 635)))) (.smul 3 (.mul (.fv 27) (.bv 477)))))) (.mul (.bv 73) (.bv 778))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_54 h b l w, Ner_73 h b l w, Ner_104 h b l w, Ner_244 h b l w, Ner_248 h b l w, Ner_477 h b l w, Ner_628 h b l w, Ner_635 h b l w, Ner_778 h b l w, Int.cast_ofNat]
  try simp only [P32N.nearF, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_802 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 802 = P32N.qs0 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 802, show stopAt NerN (NerP one) 802 = (.sub (.sub (.mul (.bv 477) (.bv 549)) (.mul (.mul (.bv 46) (.bv 46)) (.mul (.bv 112) (.bv 693)))) (.mul (.mul (.bv 46) (.bv 46)) (.mul (.bv 188) (.add (.smul 6 (.mul (.bv 434) (.bv 434))) (.smul 3 (.mul (.bv 490) (.bv 490))))))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_112 h b l w, Ner_188 h b l w, Ner_434 h b l w, Ner_477 h b l w, Ner_490 h b l w, Ner_549 h b l w, Ner_693 h b l w, Int.cast_ofNat]
  try simp only [P32N.qs0, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_804 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 804 = P32N.P0s (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 804, show stopAt NerN (NerP one) 804 = (.sub (.mul (.mul (.bv 46) (.bv 46)) (.bv 609)) (.smul 2 (.bv 802))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_609 h b l w, Ner_802 h b l w, Int.cast_ofNat]
  try simp only [P32N.P0s, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_805 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 805 = P32N.nearF (ndN l w) (n2N l) 4 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 805, show stopAt NerN (NerP one) 805 = (.sub (.add (.add (.mul (.fv 24) (.add (.bv 52) (.cst (PT.imul 2 one) 0))) (.mul (.bv 477) (.sub (.mul (.bv 105) (.add (.bv 439) (.mul (.mul (.bv 46) (.bv 46)) (.bv 440)))) (.mul (.mul (.bv 76) (.bv 236)) (.bv 451))))) (.mul (.bv 112) (.add (.mul (.mul (.bv 77) (.bv 244)) (.bv 628)) (.mul (.bv 106) (.add (.bv 440) (.bv 621)))))) (.bv 804)) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_52 h b l w, Ner_76 h b l w, Ner_77 h b l w, Ner_105 h b l w, Ner_106 h b l w, Ner_112 h b l w, Ner_236 h b l w, Ner_244 h b l w, Ner_439 h b l w, Ner_440 h b l w, Ner_451 h b l w, Ner_477 h b l w, Ner_621 h b l w, Ner_628 h b l w, Ner_804 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [P32N.nearF, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_906 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 906 = P32N.q48 (ndN l w) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 906, show stopAt NerN (NerP one) 906 = (.sub (.add (.smul 4 (.mul (.bv 477) (.sub (.sub (.mul (.fv 4) (.add (.sub (.smul 3 (.mul (.bv 503) (.bv 503))) (.smul 30 (.mul (.bv 503) (.mul (.mul (.bv 46) (.bv 46)) (.mul (.bv 506) (.bv 506)))))) (.smul 35 (.mul (.mul (.mul (.bv 46) (.bv 46)) (.mul (.bv 46) (.bv 46))) (.mul (.mul (.bv 506) (.bv 506)) (.mul (.bv 506) (.bv 506))))))) (.mul (.mul (.fv 6) (.bv 54)) (.add (.sub (.smul 3 (.mul (.bv 534) (.bv 534))) (.smul 30 (.mul (.bv 534) (.mul (.mul (.bv 46) (.bv 46)) (.mul (.bv 537) (.bv 537)))))) (.smul 35 (.mul (.mul (.mul (.bv 46) (.bv 46)) (.mul (.bv 46) (.bv 46))) (.mul (.mul (.bv 537) (.bv 537)) (.mul (.bv 537) (.bv 537)))))))) (.mul (.mul (.bv 112) (.mul (.mul (.fv 1) (.fv 1)) (.bv 90))) (.add (.sub (.smul 3 (.mul (.bv 563) (.bv 563))) (.smul 30 (.mul (.bv 563) (.mul (.mul (.bv 46) (.bv 46)) (.mul (.fv 21) (.fv 21)))))) (.smul 35 (.mul (.mul (.mul (.bv 46) (.bv 46)) (.mul (.bv 46) (.bv 46))) (.mul (.mul (.fv 21) (.fv 21)) (.mul (.fv 21) (.fv 21)))))))))) (.smul 4 (.mul (.mul (.mul (.bv 46) (.mul (.bv 46) (.bv 46))) (.mul (.bv 46) (.mul (.bv 46) (.bv 46)))) (.add (.mul (.bv 112) (.add (.mul (.fv 5) (.add (.sub (.smul 3 (.mul (.bv 653) (.bv 653))) (.smul 30 (.mul (.bv 653) (.mul (.bv 657) (.bv 657))))) (.smul 35 (.mul (.mul (.bv 657) (.bv 657)) (.mul (.bv 657) (.bv 657)))))) (.mul (.mul (.fv 7) (.bv 54)) (.add (.sub (.smul 3 (.mul (.bv 680) (.bv 680))) (.smul 30 (.mul (.bv 680) (.mul (.bv 683) (.bv 683))))) (.smul 35 (.mul (.mul (.bv 683) (.bv 683)) (.mul (.bv 683) (.bv 683)))))))) (.mul (.bv 54) (.mul (.mul (.bv 188) (.mul (.bv 188) (.bv 188))) (.add (.sub (.smul 3 (.mul (.sub (.mul (.bv 434) (.bv 434)) (.mul (.bv 490) (.bv 490))) (.sub (.mul (.bv 434) (.bv 434)) (.mul (.bv 490) (.bv 490))))) (.smul 30 (.mul (.mul (.bv 434) (.bv 434)) (.sub (.mul (.bv 434) (.bv 434)) (.mul (.bv 490) (.bv 490)))))) (.smul 35 (.mul (.mul (.bv 434) (.bv 434)) (.mul (.bv 434) (.bv 434))))))))))) (.smul 10 (.mul (.mul (.bv 67) (.mul (.bv 67) (.bv 67))) (.add (.mul (.mul (.bv 46) (.bv 46)) (.mul (.mul (.mul (.bv 198) (.bv 477)) (.mul (.bv 585) (.mul (.bv 585) (.bv 585)))) (.mul (.bv 99) (.bv 99)))) (.mul (.mul (.mul (.bv 46) (.mul (.bv 46) (.bv 46))) (.mul (.bv 46) (.mul (.bv 46) (.bv 46)))) (.add (.mul (.mul (.bv 195) (.mul (.mul (.bv 188) (.bv 188)) (.mul (.add (.bv 434) (.bv 490)) (.mul (.add (.bv 434) (.bv 490)) (.add (.bv 434) (.bv 490)))))) (.mul (.bv 114) (.bv 114))) (.mul (.mul (.mul (.bv 112) (.bv 201)) (.mul (.bv 603) (.mul (.bv 603) (.bv 603)))) (.mul (.bv 101) (.bv 101))))))))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_54 h b l w, Ner_67 h b l w, Ner_90 h b l w, Ner_99 h b l w, Ner_101 h b l w, Ner_112 h b l w, Ner_114 h b l w, Ner_188 h b l w, Ner_195 h b l w, Ner_198 h b l w, Ner_201 h b l w, Ner_434 h b l w, Ner_477 h b l w, Ner_490 h b l w, Ner_503 h b l w, Ner_506 h b l w, Ner_534 h b l w, Ner_537 h b l w, Ner_563 h b l w, Ner_585 h b l w, Ner_603 h b l w, Ner_653 h b l w, Ner_657 h b l w, Ner_680 h b l w, Ner_683 h b l w, fN1 l w, fN4 l w, fN5 l w, fN6 l w, fN7 l w, fy21 l, Int.cast_ofNat]
  try simp only [P32N.q48, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_922 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 922 = P32N.q8 (ndN l w) (n2N l) := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 922, show stopAt NerN (NerP one) 922 = (.sub (.add (.add (.bv 906) (.mul (.bv 477) (.sub (.mul (.bv 439) (.bv 615)) (.mul (.bv 449) (.bv 745))))) (.mul (.mul (.bv 46) (.bv 46)) (.mul (.bv 112) (.sub (.mul (.bv 621) (.bv 708)) (.mul (.bv 626) (.bv 778)))))) (.mul (.bv 54) (.mul (.bv 188) (.mul (.mul (.bv 46) (.bv 46)) (.mul (.fv 24) (.bv 804)))))) from by krefl]
  simp only [SE.eval, Ner_46 h b l w, Ner_54 h b l w, Ner_112 h b l w, Ner_188 h b l w, Ner_439 h b l w, Ner_449 h b l w, Ner_477 h b l w, Ner_615 h b l w, Ner_621 h b l w, Ner_626 h b l w, Ner_708 h b l w, Ner_745 h b l w, Ner_778 h b l w, Ner_804 h b l w, Ner_906 h b l w]
  try simp only [P32N.q8, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_923 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 923 = P32N.q8 (ndN l w) (n2N l) - l.getD 28 0 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 923, show stopAt NerN (NerP one) 923 = (.sub (.bv 922) (.fv 28)) from by krefl]
  simp only [SE.eval, Ner_922 h b l w]
  try simp only [P32N.q8, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem Ner_926 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) 926 = l.getD 22 0 * (w.getD 1 0 * w.getD 1 0) - 1 := by
  rw [semAt_stop SC b l w NerN (NerP one) (Ner_nb one) 926, show stopAt NerN (NerP one) 926 = (.sub (.mul (.fv 22) (.mul (.pv 1) (.pv 1))) (.cst one 0)) from by krefl]
  simp only [SE.eval, c_one h, c_I h, c_mone h, c_k h, c_z]
  try ring

/-- the named nodes of `NerOutP` -/
def NerOutN : List ℕ := [29, 30, 33, 35, 37, 39, 41, 43, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 61, 62, 63, 66, 70, 73, 76, 78, 84, 85, 87, 89, 91, 92, 94, 97, 103, 105, 110, 111, 112, 115, 120, 131, 134, 140, 143, 147, 149, 155, 168, 183, 192, 200, 202, 204]

theorem NerOut_nb (one : ℤ) : noBv (NerOutP one) = true := by krefl

theorem NerOut_29 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 29 = (tlN l w).S := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 29, show stopAt NerOutN (NerOutP one) 29 = (.mul (.pv 0) (.pv 1)) from by krefl]
  simp only [SE.eval]
  try simp only [tlN_S]
  try ring

theorem NerOut_30 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 30 = (tlN l w).v := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 30, show stopAt NerOutN (NerOutP one) 30 = (.mul (.pv 0) (.pv 0)) from by krefl]
  simp only [SE.eval]
  try simp only [tlN_v]
  try ring

theorem NerOut_31 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 31 = 1 := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 31, show stopAt NerOutN (NerOutP one) 31 = (.cst one 0) from by krefl]
  simp only [SE.eval, c_one h, c_I h, c_mone h, c_k h, c_z]
  try ring

theorem NerOut_33 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 33 = (tlN l w).c^3 := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 33, show stopAt NerOutN (NerOutP one) 33 = (.mul (.fv 1) (.mul (.fv 1) (.fv 1))) from by krefl]
  simp only [SE.eval, fN1 l w]
  try ring

theorem NerOut_35 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 35 = (tlN l w).L := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 35, show stopAt NerOutN (NerOutP one) 35 = (.add (.cst one 0) (.mul (.pv 2) (.bv 33))) from by krefl]
  simp only [SE.eval, NerOut_33 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlN, tlR]
  try ring

theorem NerOut_37 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 37 = (tlN l w).R := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 37, show stopAt NerOutN (NerOutP one) 37 = (.add (.cst one 0) (.mul (.pv 3) (.bv 33))) from by krefl]
  simp only [SE.eval, NerOut_33 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlN, tlR]
  try ring

theorem NerOut_39 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 39 = (tlN l w).mu := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 39, show stopAt NerOutN (NerOutP one) 39 = (.add (.cst one 0) (.mul (.pv 4) (.bv 33))) from by krefl]
  simp only [SE.eval, NerOut_33 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlN, tlR]
  try ring

theorem NerOut_41 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 41 = (tlN l w).y0 := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 41, show stopAt NerOutN (NerOutP one) 41 = (.add (.cst one 0) (.mul (.pv 5) (.bv 33))) from by krefl]
  simp only [SE.eval, NerOut_33 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlN, tlR]
  try ring

theorem NerOut_43 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 43 = (tlN l w).y1 := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 43, show stopAt NerOutN (NerOutP one) 43 = (.add (.cst one 0) (.mul (.pv 6) (.bv 33))) from by krefl]
  simp only [SE.eval, NerOut_33 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlN, tlR]
  try ring

theorem NerOut_46 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 46 = (tlN l w).Mp := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 46, show stopAt NerOutN (NerOutP one) 46 = (.add (.cst (PT.imul 2 one) 0) (.mul (.pv 9) (.bv 33))) from by krefl]
  simp only [SE.eval, NerOut_33 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [tlN, tlR]
  try ring

theorem NerOut_47 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 47 = (tlN l w).toPt.rho := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 47, show stopAt NerOutN (NerOutP one) 47 = (.add (.fv 3) (.bv 30)) from by krefl]
  simp only [SE.eval, NerOut_30 h b l w, fN3 l w]
  try simp only [Pt.rho]
  try ring

theorem NerOut_48 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 48 = (tlN l w).x12^2 := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 48, show stopAt NerOutN (NerOutP one) 48 = (.mul (.fv 4) (.fv 4)) from by krefl]
  simp only [SE.eval, fN4 l w]
  try ring

theorem NerOut_49 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 49 = (tlN l w).x12^3 := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 49, show stopAt NerOutN (NerOutP one) 49 = (.mul (.fv 4) (.bv 48)) from by krefl]
  simp only [SE.eval, NerOut_48 h b l w, fN4 l w]
  try ring

theorem NerOut_50 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 50 = (tlN l w).x13^2 := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 50, show stopAt NerOutN (NerOutP one) 50 = (.mul (.fv 5) (.fv 5)) from by krefl]
  simp only [SE.eval, fN5 l w]
  try ring

theorem NerOut_51 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 51 = (tlN l w).x13^3 := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 51, show stopAt NerOutN (NerOutP one) 51 = (.mul (.fv 5) (.bv 50)) from by krefl]
  simp only [SE.eval, NerOut_50 h b l w, fN5 l w]
  try ring

theorem NerOut_52 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 52 = (tlN l w).y2^2 := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 52, show stopAt NerOutN (NerOutP one) 52 = (.mul (.fv 8) (.fv 8)) from by krefl]
  simp only [SE.eval, fN8 l w]
  try ring

theorem NerOut_53 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 53 = (tlN l w).y2^3 := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 53, show stopAt NerOutN (NerOutP one) 53 = (.mul (.fv 8) (.bv 52)) from by krefl]
  simp only [SE.eval, NerOut_52 h b l w, fN8 l w]
  try ring

theorem NerOut_54 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 54 = (tlN l w).y3^2 := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 54, show stopAt NerOutN (NerOutP one) 54 = (.mul (.fv 9) (.fv 9)) from by krefl]
  simp only [SE.eval, fN9 l w]
  try ring

theorem NerOut_55 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 55 = (tlN l w).y3^3 := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 55, show stopAt NerOutN (NerOutP one) 55 = (.mul (.fv 9) (.bv 54)) from by krefl]
  simp only [SE.eval, NerOut_54 h b l w, fN9 l w]
  try ring

theorem NerOut_56 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 56 = (tlN l w).toPt.a12 := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 56, show stopAt NerOutN (NerOutP one) 56 = (.sub (.bv 49) (.bv 35)) from by krefl]
  simp only [SE.eval, NerOut_35 h b l w, NerOut_49 h b l w]
  try simp only [Pt.a12]
  try ring

theorem NerOut_57 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 57 = (tlN l w).toPt.a13 := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 57, show stopAt NerOutN (NerOutP one) 57 = (.sub (.bv 51) (.bv 35)) from by krefl]
  simp only [SE.eval, NerOut_35 h b l w, NerOut_51 h b l w]
  try simp only [Pt.a13]
  try ring

theorem NerOut_59 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 59 = (tlN l w).toPt.ve2 := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 59, show stopAt NerOutN (NerOutP one) 59 = (.mul (.fv 10) (.mul (.bv 30) (.bv 57))) from by krefl]
  simp only [SE.eval, NerOut_30 h b l w, NerOut_57 h b l w, fN10 l w]
  try simp only [Pt.ve2]
  try ring

theorem NerOut_61 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 61 = (tlN l w).toPt.ue3 := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 61, show stopAt NerOutN (NerOutP one) 61 = (.mul (.fv 10) (.mul (.fv 3) (.bv 56))) from by krefl]
  simp only [SE.eval, NerOut_56 h b l w, fN3 l w, fN10 l w]
  try simp only [Pt.ue3]
  try ring

theorem NerOut_62 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 62 = (tlN l w).y0^2 := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 62, show stopAt NerOutN (NerOutP one) 62 = (.mul (.bv 41) (.bv 41)) from by krefl]
  simp only [SE.eval, NerOut_41 h b l w]
  try ring

theorem NerOut_63 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 63 = (tlN l w).y1^2 := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 63, show stopAt NerOutN (NerOutP one) 63 = (.mul (.bv 43) (.bv 43)) from by krefl]
  simp only [SE.eval, NerOut_43 h b l w]
  try ring

theorem NerOut_66 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 66 = (tlN l w).toPt.om := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 66, show stopAt NerOutN (NerOutP one) 66 = (.mul (.bv 33) (.mul (.bv 47) (.bv 47))) from by krefl]
  simp only [SE.eval, NerOut_33 h b l w, NerOut_47 h b l w]
  try simp only [Pt.om]
  try ring

theorem NerOut_70 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 70 = F1 (tlN l w) := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 70, show stopAt NerOutN (NerOutP one) 70 = (.mul (.bv 43) (.mul (.bv 63) (.add (.cst one 0) (.mul (.bv 39) (.cst 0 one))))) from by krefl]
  simp only [SE.eval, NerOut_39 h b l w, NerOut_43 h b l w, NerOut_63 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [F1, f1]
  try ring

theorem NerOut_73 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 73 = F2 (tlN l w) := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 73, show stopAt NerOutN (NerOutP one) 73 = (.mul (.bv 53) (.add (.pv 13) (.mul (.pv 15) (.mul (.bv 39) (.cst 0 one))))) from by krefl]
  simp only [SE.eval, NerOut_39 h b l w, NerOut_53 h b l w, pN13 l w, pN15 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [F2, fk]
  try ring

theorem NerOut_76 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 76 = F3 (tlN l w) := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 76, show stopAt NerOutN (NerOutP one) 76 = (.mul (.bv 55) (.add (.pv 14) (.mul (.pv 16) (.mul (.bv 39) (.cst 0 one))))) from by krefl]
  simp only [SE.eval, NerOut_39 h b l w, NerOut_55 h b l w, pN14 l w, pN16 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [F3, fk]
  try ring

theorem NerOut_78 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 78 = V4 (tlN l w).toPt (xnN l) := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 78, show stopAt NerOutN (NerOutP one) 78 = (.add (.fv 19) (.mul (.fv 21) (.mul (.fv 1) (.fv 1)))) from by krefl]
  simp only [SE.eval, fN1 l w, fy19 l, fy21 l]
  try simp only [V4]
  try ring

theorem NerOut_84 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 84 = Nu2 (tlN l w).toPt (un (tlN l w).toPt (xnN l)) := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 84, show stopAt NerOutN (NerOutP one) 84 = (.add (.mul (.fv 20) (.mul (.bv 29) (.bv 29))) (.mul (.fv 3) (.bv 78))) from by krefl]
  simp only [SE.eval, NerOut_29 h b l w, NerOut_78 h b l w, fN3 l w, fy20 l]
  try simp only [Nu2, Vv, V4, un_W, un_G, un_Q]
  try ring

theorem NerOut_85 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 85 = l.getD 22 0 * (tlN l w).S := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 85, show stopAt NerOutN (NerOutP one) 85 = (.mul (.fv 22) (.bv 29)) from by krefl]
  simp only [SE.eval, NerOut_29 h b l w]
  try ring

theorem NerOut_87 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 87 = (ndN l w).Uh := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 87, show stopAt NerOutN (NerOutP one) 87 = (.add (.fv 15) (.mul (.fv 16) (.bv 85))) from by krefl]
  simp only [SE.eval, NerOut_85 h b l w, fy15 l, fy16 l]
  try simp only [ndN_Uh]
  try ring

theorem NerOut_89 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 89 = (ndN l w).Lh := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 89, show stopAt NerOutN (NerOutP one) 89 = (.add (.fv 17) (.mul (.fv 18) (.bv 85))) from by krefl]
  simp only [SE.eval, NerOut_85 h b l w, fy17 l, fy18 l]
  try simp only [ndN_Lh]
  try ring

theorem NerOut_91 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 91 = P32N.Sg2 (ndN l w) := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 91, show stopAt NerOutN (NerOutP one) 91 = (.add (.mul (.fv 3) (.fv 19)) (.mul (.bv 29) (.bv 87))) from by krefl]
  simp only [SE.eval, NerOut_29 h b l w, NerOut_87 h b l w, fN3 l w, fy19 l]
  try simp only [P32N.Sg2, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem NerOut_92 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 92 = (tlN l w).toPt.l2 := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 92, show stopAt NerOutN (NerOutP one) 92 = (.mul (.bv 59) (.bv 66)) from by krefl]
  simp only [SE.eval, NerOut_59 h b l w, NerOut_66 h b l w]
  try simp only [Pt.l2]
  try ring

theorem NerOut_94 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 94 = (tlN l w).toPt.l3 := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 94, show stopAt NerOutN (NerOutP one) 94 = (.mul (.bv 61) (.bv 66)) from by krefl]
  simp only [SE.eval, NerOut_61 h b l w, NerOut_66 h b l w]
  try simp only [Pt.l3]
  try ring

theorem NerOut_97 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 97 = P32N.e2w (ndN l w) := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 97, show stopAt NerOutN (NerOutP one) 97 = (.mul (.fv 22) (.mul (.fv 10) (.bv 57))) from by krefl]
  simp only [SE.eval, NerOut_57 h b l w, fN10 l w]
  try simp only [P32N.e2w, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem NerOut_103 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 103 = P32N.sg3 (ndN l w) := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 103, show stopAt NerOutN (NerOutP one) 103 = (.sub (.bv 87) (.mul (.fv 19) (.bv 85))) from by krefl]
  simp only [SE.eval, NerOut_85 h b l w, NerOut_87 h b l w, fy19 l]
  try simp only [P32N.sg3, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem NerOut_105 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 105 = P32N.nn3 (ndN l w) := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 105, show stopAt NerOutN (NerOutP one) 105 = (.sub (.fv 20) (.mul (.fv 22) (.bv 78))) from by krefl]
  simp only [SE.eval, NerOut_78 h b l w, fy20 l]
  try simp only [P32N.nn3, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem NerOut_110 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 110 = P32N.tau (ndN l w) := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 110, show stopAt NerOutN (NerOutP one) 110 = (.neg (.mul (.bv 62) (.add (.add (.mul (.bv 89) (.add (.add (.cst one 0) (.bv 92)) (.bv 94))) (.mul (.bv 97) (.add (.bv 84) (.mul (.bv 29) (.bv 91))))) (.mul (.bv 61) (.add (.bv 103) (.bv 105)))))) from by krefl]
  simp only [SE.eval, NerOut_29 h b l w, NerOut_61 h b l w, NerOut_62 h b l w, NerOut_84 h b l w, NerOut_89 h b l w, NerOut_91 h b l w, NerOut_92 h b l w, NerOut_94 h b l w, NerOut_97 h b l w, NerOut_103 h b l w, NerOut_105 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [P32N.tau, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem NerOut_111 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 111 = P32N.th (ndN l w) := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 111, show stopAt NerOutN (NerOutP one) 111 = (.mul (.bv 66) (.bv 110)) from by krefl]
  simp only [SE.eval, NerOut_66 h b l w, NerOut_110 h b l w]
  try simp only [P32N.th, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem NerOut_112 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 112 = P32N.la (ndN l w) := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 112, show stopAt NerOutN (NerOutP one) 112 = (.mul (.bv 66) (.bv 89)) from by krefl]
  simp only [SE.eval, NerOut_66 h b l w, NerOut_89 h b l w]
  try simp only [P32N.la, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem NerOut_115 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 115 = P32N.a2v (ndN l w) := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 115, show stopAt NerOutN (NerOutP one) 115 = (.sub (.fv 2) (.mul (.fv 3) (.add (.bv 29) (.cst one 0)))) from by krefl]
  simp only [SE.eval, NerOut_29 h b l w, fN2 l w, fN3 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [P32N.a2v, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem NerOut_120 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 120 = P32N.A2 (ndN l w) := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 120, show stopAt NerOutN (NerOutP one) 120 = (.add (.add (.bv 84) (.mul (.bv 29) (.bv 91))) (.mul (.mul (.bv 29) (.bv 29)) (.add (.bv 112) (.mul (.bv 111) (.add (.cst one 0) (.bv 115)))))) from by krefl]
  simp only [SE.eval, NerOut_29 h b l w, NerOut_84 h b l w, NerOut_91 h b l w, NerOut_111 h b l w, NerOut_112 h b l w, NerOut_115 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [P32N.A2, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem NerOut_131 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 131 = P32N.a3v (ndN l w) := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 131, show stopAt NerOutN (NerOutP one) 131 = (.add (.fv 2) (.mul (.bv 30) (.add (.bv 29) (.cst one 0)))) from by krefl]
  simp only [SE.eval, NerOut_29 h b l w, NerOut_30 h b l w, fN2 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [P32N.a3v, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem NerOut_134 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 134 = P32N.A3 (ndN l w) := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 134, show stopAt NerOutN (NerOutP one) 134 = (.add (.add (.add (.bv 103) (.bv 105)) (.bv 112)) (.mul (.bv 111) (.add (.cst one 0) (.bv 131)))) from by krefl]
  simp only [SE.eval, NerOut_103 h b l w, NerOut_105 h b l w, NerOut_111 h b l w, NerOut_112 h b l w, NerOut_131 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [P32N.A3, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem NerOut_140 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 140 = P32N.rb1 (ndN l w) := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 140, show stopAt NerOutN (NerOutP one) 140 = (.neg (.smul 3 (.mul (.bv 46) (.add (.add (.mul (.bv 63) (.mul (.bv 70) (.add (.bv 89) (.bv 110)))) (.mul (.bv 52) (.mul (.bv 120) (.mul (.bv 73) (.bv 97))))) (.mul (.bv 54) (.mul (.mul (.bv 61) (.bv 76)) (.bv 134))))))) from by krefl]
  simp only [SE.eval, NerOut_46 h b l w, NerOut_52 h b l w, NerOut_54 h b l w, NerOut_61 h b l w, NerOut_63 h b l w, NerOut_70 h b l w, NerOut_73 h b l w, NerOut_76 h b l w, NerOut_89 h b l w, NerOut_97 h b l w, NerOut_110 h b l w, NerOut_120 h b l w, NerOut_134 h b l w, Int.cast_ofNat]
  try simp only [P32N.rb1, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem NerOut_143 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 143 = P32N.b2v (ndN l w) := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 143, show stopAt NerOutN (NerOutP one) 143 = (.sub (.fv 2) (.mul (.fv 3) (.sub (.cst one 0) (.bv 29)))) from by krefl]
  simp only [SE.eval, NerOut_29 h b l w, fN2 l w, fN3 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [P32N.b2v, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem NerOut_147 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 147 = P32N.b3v (ndN l w) := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 147, show stopAt NerOutN (NerOutP one) 147 = (.add (.fv 2) (.mul (.bv 30) (.sub (.cst one 0) (.bv 29)))) from by krefl]
  simp only [SE.eval, NerOut_29 h b l w, NerOut_30 h b l w, fN2 l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [P32N.b3v, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem NerOut_149 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 149 = P32N.N1b (ndN l w) := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 149, show stopAt NerOutN (NerOutP one) 149 = (.sub (.sub (.bv 37) (.mul (.bv 92) (.bv 143))) (.mul (.bv 94) (.bv 147))) from by krefl]
  simp only [SE.eval, NerOut_37 h b l w, NerOut_92 h b l w, NerOut_94 h b l w, NerOut_143 h b l w, NerOut_147 h b l w]
  try simp only [P32N.N1b, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem NerOut_155 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 155 = P32N.N1a (ndN l w) := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 155, show stopAt NerOutN (NerOutP one) 155 = (.sub (.sub (.bv 37) (.mul (.bv 92) (.bv 115))) (.mul (.bv 94) (.bv 131))) from by krefl]
  simp only [SE.eval, NerOut_37 h b l w, NerOut_92 h b l w, NerOut_94 h b l w, NerOut_115 h b l w, NerOut_131 h b l w]
  try simp only [P32N.N1a, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem NerOut_168 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 168 = P32N.B2 (ndN l w) := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 168, show stopAt NerOutN (NerOutP one) 168 = (.add (.sub (.mul (.bv 29) (.bv 91)) (.bv 84)) (.mul (.mul (.bv 29) (.bv 29)) (.sub (.bv 112) (.mul (.bv 111) (.add (.cst one 0) (.bv 143)))))) from by krefl]
  simp only [SE.eval, NerOut_29 h b l w, NerOut_84 h b l w, NerOut_91 h b l w, NerOut_111 h b l w, NerOut_112 h b l w, NerOut_143 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [P32N.B2, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem NerOut_183 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 183 = P32N.B3 (ndN l w) := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 183, show stopAt NerOutN (NerOutP one) 183 = (.sub (.add (.bv 112) (.sub (.bv 103) (.bv 105))) (.mul (.bv 111) (.add (.cst one 0) (.bv 147)))) from by krefl]
  simp only [SE.eval, NerOut_103 h b l w, NerOut_105 h b l w, NerOut_111 h b l w, NerOut_112 h b l w, NerOut_147 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z]
  try simp only [P32N.B3, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem NerOut_192 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 192 = P32N.e1a (ndN l w) := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 192, show stopAt NerOutN (NerOutP one) 192 = (.smul 2 (.mul (.bv 46) (.add (.add (.mul (.bv 70) (.sub (.mul (.add (.bv 89) (.bv 110)) (.bv 149)) (.smul 2 (.mul (.sub (.bv 89) (.bv 110)) (.bv 155))))) (.mul (.mul (.bv 73) (.bv 97)) (.sub (.mul (.bv 120) (.add (.bv 149) (.mul (.bv 46) (.bv 143)))) (.smul 2 (.mul (.bv 168) (.add (.bv 155) (.mul (.bv 46) (.bv 115)))))))) (.mul (.mul (.bv 61) (.bv 76)) (.sub (.mul (.bv 134) (.add (.bv 149) (.mul (.bv 46) (.bv 147)))) (.smul 2 (.mul (.bv 183) (.add (.bv 155) (.mul (.bv 46) (.bv 131)))))))))) from by krefl]
  simp only [SE.eval, NerOut_46 h b l w, NerOut_61 h b l w, NerOut_70 h b l w, NerOut_73 h b l w, NerOut_76 h b l w, NerOut_89 h b l w, NerOut_97 h b l w, NerOut_110 h b l w, NerOut_115 h b l w, NerOut_120 h b l w, NerOut_131 h b l w, NerOut_134 h b l w, NerOut_143 h b l w, NerOut_147 h b l w, NerOut_149 h b l w, NerOut_155 h b l w, NerOut_168 h b l w, NerOut_183 h b l w, Int.cast_ofNat]
  try simp only [P32N.e1a, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem NerOut_200 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 200 = P32N.e1b (ndN l w) := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 200, show stopAt NerOutN (NerOutP one) 200 = (.smul 8 (.mul (.mul (.bv 37) (.bv 41)) (.add (.add (.sub (.bv 89) (.bv 110)) (.mul (.bv 97) (.bv 168))) (.mul (.bv 61) (.bv 183))))) from by krefl]
  simp only [SE.eval, NerOut_37 h b l w, NerOut_41 h b l w, NerOut_61 h b l w, NerOut_89 h b l w, NerOut_97 h b l w, NerOut_110 h b l w, NerOut_168 h b l w, NerOut_183 h b l w, Int.cast_ofNat]
  try simp only [P32N.e1b, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem NerOut_202 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 202 = P32N.e1a (ndN l w) + (1 + I) * P32N.e1b (ndN l w) := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 202, show stopAt NerOutN (NerOutP one) 202 = (.add (.bv 192) (.mul (.cst one one) (.bv 200))) from by krefl]
  simp only [SE.eval, NerOut_192 h b l w, NerOut_200 h b l w, c_one h, c_I h, c_mone h, c_k h, c_z, c_oI h]
  try simp only [P32N.e1a, P32N.e1b, P32N.a2v, P32N.a3v, P32N.b2v, P32N.b3v, P32N.b1, P32N.b2, P32N.f1, P32N.f2, ndN_pt, ndN_y0, ndN_y1, ndN_y2, ndN_y3, ndN_M, ndN_g0, ndN_g1, ndN_g2, ndN_g3, ndN_Uh, ndN_Lh, ndN_W, ndN_G, ndN_Q, ndN_wo, n2N_U, n2N_L, n2N_W, n2N_G, n2N_Q, P32N.Vn, V4, P32N.Nn2, Nu2, Vv, un_W, un_G, un_Q]
  try ring

theorem NerOut_204 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) 204 = 64 * l.getD 28 0 + 1 := by
  rw [semAt_stop SC b l w NerOutN (NerOutP one) (NerOut_nb one) 204, show stopAt NerOutN (NerOutP one) 204 = (.add (.cst one 0) (.smul 64 (.fv 28))) from by krefl]
  simp only [SE.eval, c_one h, c_I h, c_mone h, c_k h, c_z, Int.cast_ofNat]
  try ring

/-- output 0 of `NerP` -/
theorem Ner_out0 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) (NerO.getD 0 0) = posF (tlN l w) 0 := Ner_119 h b l w

/-- output 1 of `NerP` -/
theorem Ner_out1 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) (NerO.getD 1 0) = posF (tlN l w) 1 := Ner_122 h b l w

/-- output 2 of `NerP` -/
theorem Ner_out2 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) (NerO.getD 2 0) = posF (tlN l w) 2 := Ner_125 h b l w

/-- output 3 of `NerP` -/
theorem Ner_out3 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) (NerO.getD 3 0) = posF (tlN l w) 3 := Ner_128 h b l w

/-- output 4 of `NerP` -/
theorem Ner_out4 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) (NerO.getD 4 0) = posF (tlN l w) 4 := Ner_130 h b l w

/-- output 5 of `NerP` -/
theorem Ner_out5 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) (NerO.getD 5 0) = posF (tlN l w) 5 := Ner_132 h b l w

/-- output 6 of `NerP` -/
theorem Ner_out6 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) (NerO.getD 6 0) = posF (tlN l w) 6 := Ner_134 h b l w

/-- output 7 of `NerP` -/
theorem Ner_out7 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) (NerO.getD 7 0) = posF (tlN l w) 7 := Ner_136 h b l w

/-- output 8 of `NerP` -/
theorem Ner_out8 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) (NerO.getD 8 0) = posF (tlN l w) 8 := Ner_140 h b l w

/-- output 9 of `NerP` -/
theorem Ner_out9 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) (NerO.getD 9 0) = posF (tlN l w) 9 := Ner_144 h b l w

/-- output 10 of `NerP` -/
theorem Ner_out10 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) (NerO.getD 10 0) = posF (tlN l w) 10 := Ner_147 h b l w

/-- output 11 of `NerP` -/
theorem Ner_out11 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) (NerO.getD 11 0) = posF (tlN l w) 11 := Ner_156 h b l w

/-- output 12 of `NerP` -/
theorem Ner_out12 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) (NerO.getD 12 0) = posF (tlN l w) 12 := Ner_164 h b l w

/-- output 13 of `NerP` -/
theorem Ner_out13 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) (NerO.getD 13 0) = posF (tlN l w) 13 := Ner_179 h b l w

/-- output 14 of `NerP` -/
theorem Ner_out14 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) (NerO.getD 14 0) = posF (tlN l w) 14 := Ner_185 h b l w

/-- output 15 of `NerP` -/
theorem Ner_out15 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) (NerO.getD 15 0) = linF (tlN l w).toPt (xnN l) (PH2 (tlN l w) (lt3 l w)) (PH3 (tlN l w) (lt2 l w)) (PH0 (tlN l w)) 0 := Ner_289 h b l w

/-- output 16 of `NerP` -/
theorem Ner_out16 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) (NerO.getD 16 0) = linF (tlN l w).toPt (xnN l) (PH2 (tlN l w) (lt3 l w)) (PH3 (tlN l w) (lt2 l w)) (PH0 (tlN l w)) 1 := Ner_327 h b l w

/-- output 17 of `NerP` -/
theorem Ner_out17 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) (NerO.getD 17 0) = linF (tlN l w).toPt (xnN l) (PH2 (tlN l w) (lt3 l w)) (PH3 (tlN l w) (lt2 l w)) (PH0 (tlN l w)) 2 := Ner_339 h b l w

/-- output 18 of `NerP` -/
theorem Ner_out18 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) (NerO.getD 18 0) = linF (tlN l w).toPt (xnN l) (PH2 (tlN l w) (lt3 l w)) (PH3 (tlN l w) (lt2 l w)) (PH0 (tlN l w)) 3 := Ner_349 h b l w

/-- output 19 of `NerP` -/
theorem Ner_out19 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) (NerO.getD 19 0) = linF (tlN l w).toPt (xnN l) (PH2 (tlN l w) (lt3 l w)) (PH3 (tlN l w) (lt2 l w)) (PH0 (tlN l w)) 4 := Ner_401 h b l w

/-- output 20 of `NerP` -/
theorem Ner_out20 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) (NerO.getD 20 0) = linF (tlN l w).toPt (xnN l) (PH2 (tlN l w) (lt3 l w)) (PH3 (tlN l w) (lt2 l w)) (PH0 (tlN l w)) 5 := Ner_415 h b l w

/-- output 21 of `NerP` -/
theorem Ner_out21 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) (NerO.getD 21 0) = linF (tlN l w).toPt (xnN l) (PH2 (tlN l w) (lt3 l w)) (PH3 (tlN l w) (lt2 l w)) (PH0 (tlN l w)) 6 := Ner_429 h b l w

/-- output 22 of `NerP` -/
theorem Ner_out22 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) (NerO.getD 22 0) = l.getD 22 0 * (w.getD 1 0 * w.getD 1 0) - 1 := Ner_926 h b l w

/-- output 23 of `NerP` -/
theorem Ner_out23 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) (NerO.getD 23 0) = P32N.nearF (ndN l w) (n2N l) 0 := Ner_617 h b l w

/-- output 24 of `NerP` -/
theorem Ner_out24 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) (NerO.getD 24 0) = P32N.nearF (ndN l w) (n2N l) 1 := Ner_710 h b l w

/-- output 25 of `NerP` -/
theorem Ner_out25 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) (NerO.getD 25 0) = P32N.nearF (ndN l w) (n2N l) 2 := Ner_747 h b l w

/-- output 26 of `NerP` -/
theorem Ner_out26 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) (NerO.getD 26 0) = P32N.nearF (ndN l w) (n2N l) 3 := Ner_780 h b l w

/-- output 27 of `NerP` -/
theorem Ner_out27 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) (NerO.getD 27 0) = P32N.nearF (ndN l w) (n2N l) 4 := Ner_805 h b l w

/-- output 28 of `NerP` -/
theorem Ner_out28 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerP one) (NerO.getD 28 0) = P32N.q8 (ndN l w) (n2N l) - l.getD 28 0 := Ner_923 h b l w

/-- output 0 of `NerOutP` -/
theorem NerOut_out0 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) (NerOutO.getD 0 0) = 64 * l.getD 28 0 + 1 := NerOut_204 h b l w

/-- output 1 of `NerOutP` -/
theorem NerOut_out1 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) (NerOutO.getD 1 0) = P32N.rb1 (ndN l w) := NerOut_140 h b l w

/-- output 2 of `NerOutP` -/
theorem NerOut_out2 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) (NerOutO.getD 2 0) = P32N.e1a (ndN l w) + (1 + I) * P32N.e1b (ndN l w) := NerOut_202 h b l w

/-- output 3 of `NerOutP` -/
theorem NerOut_out3 {SC : ℕ} {one : ℤ} (h : (one : ℂ) = 2 ^ SC) (b : ℕ → ℂ) (l w : List ℂ) :
    semAt SC b l w (NerOutP one) (NerOutO.getD 3 0) = 1 := NerOut_31 h b l w

end P32T

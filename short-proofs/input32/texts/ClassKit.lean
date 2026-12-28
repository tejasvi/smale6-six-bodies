import Goal
noncomputable section

set_option autoImplicit false

/-!
# ClassKit (INPUT 32): from the boxes to the leaves of a case tree

`mem_icc`: a rectangle `[a0, a1] x [b0, b1]` (units `2^-40`) inside a box of two parameters. `mem_box`: the same for `covOk`.
`leafC`: one box of a complex class. `leafX`: one box of the cut. The trees are written by a program.
-/

namespace P32T
open GK F7W PTM PT WT

/-- the test of `covOk`, `covOkN` for the box of any tile -/
theorem mem_icc {ly : Lay} (hs : ly.SC = 40) {m : ℕ} {G : GT} {a0 a1 b0 b1 : ℤ}
    (h : and (ile (isub (G.xc.getD 0 0) (G.hw.getD 0 0)) a0) (and (ile a1 (iadd (G.xc.getD 0 0) (G.hw.getD 0 0)))
      (and (ile (isub (G.xc.getD 1 0) (G.hw.getD 1 0)) b0) (ile b1 (iadd (G.xc.getD 1 0) (G.hw.getD 1 0))))) = true) {x y : ℝ}
    (h0 : ((a0 : ℤ) : ℝ) / 2^40 ≤ x) (h1 : x ≤ ((a1 : ℤ) : ℝ) / 2^40) (h2 : ((b0 : ℤ) : ℝ) / 2^40 ≤ y) (h3 : y ≤ ((b1 : ℤ) : ℝ) / 2^40) :
    (![x, y] : Fin 2 → ℝ) ∈ (tG ly 2 m G).box := by
  simp only [Bool.and_eq_true, ile_eq, decide_eq_true_eq, iadd_eq, isub_eq] at h
  obtain ⟨c0, c1, c2, c3⟩ := h
  have key : ∀ {a b : ℤ}, a ≤ b → ((a : ℤ) : ℝ) / 2^40 ≤ ((b : ℤ) : ℝ) / 2^40 := fun {a b} hab =>
    div_le_div_of_nonneg_right (Int.cast_le.mpr hab) (by positivity)
  show (![x, y] : Fin 2 → ℝ) ∈ Set.Icc (gLo ly 2 G) (gHi ly 2 G)
  constructor
  · intro i
    show ((G.xc.getD i 0 - G.hw.getD i 0 : ℤ) : ℝ) / 2 ^ ly.SC ≤ (![x, y] : Fin 2 → ℝ) i
    rw [hs]
    fin_cases i
    · exact (key c0).trans h0
    · exact (key c2).trans h2
  · intro i
    show (![x, y] : Fin 2 → ℝ) i ≤ ((G.xc.getD i 0 + G.hw.getD i 0 : ℤ) : ℝ) / 2 ^ ly.SC
    rw [hs]
    fin_cases i
    · exact h1.trans (key c1)
    · exact h3.trans (key c3)

/-- the rectangle of `covOk` lies in the box -/
theorem mem_box {B : BoxD} {a0 a1 b0 b1 : ℤ} (h : covOk B a0 a1 b0 b1 = true) {q : TL ℝ}
    (h0 : ((a0 : ℤ) : ℝ) / 2^40 ≤ q.T) (h1 : q.T ≤ ((a1 : ℤ) : ℝ) / 2^40) (h2 : ((b0 : ℤ) : ℝ) / 2^40 ≤ q.v)
    (h3 : q.v ≤ ((b1 : ℤ) : ℝ) / 2^40) : pt2 q ∈ (tG LAY 2 15 B.tP).box :=
  mem_icc (G := B.tP) laySC h h0 h1 h2 h3

end P32T

namespace P32F
open P32T P32L

/-- one box of a complex class -/
theorem leafC {cb : Bl} {B : BoxD} (hP : posOk cb B = true) (hR : rspOk cb B = true) {q : TL ℝ} (hQ : InC q) (hc : InB cb (cls q))
    {a0 a1 b0 b1 : ℤ} (h : covOk B a0 a1 b0 b1 = true) (h0 : ((a0 : ℤ) : ℝ) / 2^40 ≤ q.T) (h1 : q.T ≤ ((a1 : ℤ) : ℝ) / 2^40)
    (h2 : ((b0 : ℤ) : ℝ) / 2^40 ≤ q.v) (h3 : q.v ≤ ((b1 : ℤ) : ℝ) / 2^40) : Uq q ∧ ∀ z : Un ℂ, Ls q z → H0 q z ≠ 0 :=
  boxC_sound hP hR hQ.act hc hQ.v0 (mem_box h h0 h1 h2 h3)

/-- one box of the cut -/
theorem leafX {cb : Bl} {B : BoxD} (hP : posOk cb B = true) (hR : ctrOk cb B = true) {q : TL ℝ} (hQ : InC q) (hc : InB cb (cls q))
    {a0 a1 b0 b1 : ℤ} (h : covOk B a0 a1 b0 b1 = true) (h0 : ((a0 : ℤ) : ℝ) / 2^40 ≤ q.T) (h1 : q.T ≤ ((a1 : ℤ) : ℝ) / 2^40)
    (h2 : ((b0 : ℤ) : ℝ) / 2^40 ≤ q.v) (h3 : q.v ≤ ((b1 : ℤ) : ℝ) / 2^40) : 0 < nhv q.toPt :=
  boxX_sound hP hR hQ.act hc (mem_box h h0 h1 h2 h3)

/-! ## The ends of the regions in units `2^-40`: `2^40 = 1099511627776`, `27263/524288 = 57174654976/2^40`, `93009/1048576 = 97527005184/2^40` -/

section
variable {q : TL ℝ}

theorem T_lo (hQ : InC q) : ((-1099511627776 : ℤ) : ℝ) / 2^40 ≤ q.T := by
  have h := hQ.T0
  norm_num
  linarith
theorem T_hi (hQ : InC q) : q.T ≤ ((1099511627776 : ℤ) : ℝ) / 2^40 := by
  have h := hQ.T1
  norm_num
  linarith
theorem v_lo (hQ : InC q) : ((0 : ℤ) : ℝ) / 2^40 ≤ q.v := by
  have h := hQ.v0
  norm_num
  linarith
theorem v_mid (h : q.v ≤ 27263/524288) : q.v ≤ ((57174654976 : ℤ) : ℝ) / 2^40 := by
  norm_num
  linarith
theorem v_mid' (h : 27263/524288 ≤ q.v) : ((57174654976 : ℤ) : ℝ) / 2^40 ≤ q.v := by
  norm_num
  linarith
theorem v_top (h : q.v ≤ 93009/1048576) : q.v ≤ ((97527005184 : ℤ) : ℝ) / 2^40 := by
  norm_num
  linarith

theorem abs_sg {x : ℝ} (h : Sg x) : |x| ≤ 1 := by
  rcases h with h | h <;> rw [h] <;> norm_num

/-- the signs of a class -/
theorem inB_sg (s2 s3 t2 t3 : ℤ) {a b c d : ℝ} (h2 : q.s2c = a) (h3 : q.s3c = b) (h4 : q.t2c = c) (h5 : q.t3c = d)
    (e2 : a = s2) (e3 : b = s3) (e4 : c = t2) (e5 : d = t3) : InB (clB s2 s3 t2 t3) (cls q) :=
  inB_cl s2 s3 t2 t3 (h2.trans e2) (h3.trans e3) (h4.trans e4) (h5.trans e5)
/-- all classes at once -/
theorem inB_cut (hQ : InC q) : InB allB (cls q) := inB_all (abs_sg hQ.s2) (abs_sg hQ.s3) (abs_sg hQ.t2) (abs_sg hQ.t3)
end

end P32F

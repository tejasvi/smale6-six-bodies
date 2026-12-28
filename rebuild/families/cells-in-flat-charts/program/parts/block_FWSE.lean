/-! ### the outside test in natural numbers (c31zbk1, 2026-12-25): the kernel has a fast power there; only the walls that decide a box, the most used one first -/

/-- `FWSG.TreeG.cov` with a stronger outside test -/
theorem cov_mono {o o' : FWSG.Tree.V3 → FWSG.Tree.V3 → Bool} (h : ∀ lo hi, o lo hi = true → o' lo hi = true) {B : ℕ → Option (FWSG.Tree.V3 × FWSG.Tree.V3)} :
    ∀ (t : FWSG.Tree.Tr) (lo hi : FWSG.Tree.V3), FWSG.TreeG.cov o B t lo hi = true → FWSG.TreeG.cov o' B t lo hi = true := by
  intro t
  induction t with
  | lf j => intro lo hi q; simpa only [FWSG.TreeG.cov] using q
  | no => intro lo hi q; exact h _ _ q
  | nd a v l r ihl ihr =>
    intro lo hi q
    simp only [FWSG.TreeG.cov, Bool.and_eq_true] at q ⊢
    exact ⟨⟨q.1.1, ihl _ _ q.1.2⟩, ihr _ _ q.2⟩

/-- the powers of `upN`, `upD` in natural numbers -/
def nN (e : ℤ) (hi : ℕ) : ℕ := match e with
  | .ofNat k => Nat.pow hi k
  | .negSucc k => Nat.pow 18446744073709551616 (Nat.succ k)
def nD (e : ℤ) (lo : ℕ) : ℕ := match e with
  | .ofNat k => Nat.pow 18446744073709551616 k
  | .negSucc k => Nat.pow lo (Nat.succ k)

theorem nN_eq {e lo hi : ℤ} (h : 0 ≤ hi) : ((nN e hi.toNat : ℕ) : ℤ) = FWSE.Z.upN e lo hi := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  cases e with
  | ofNat k => simp [nN, FWSE.Z.upN]
  | negSucc k =>
    have e1 : ¬ (0 : ℤ) ≤ Int.negSucc k := by omega
    have e2 : (-(Int.negSucc k)).toNat = k + 1 := by omega
    simp only [nN, FWSE.Z.upN, e1, ite_false, e2, Nat.pow_eq, Nat.succ_eq_add_one]; push_cast; norm_num
theorem nD_eq {e lo hi : ℤ} (h : 0 ≤ lo) : ((nD e lo.toNat : ℕ) : ℤ) = FWSE.Z.upD e lo hi := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  cases e with
  | ofNat k => simp [nD, FWSE.Z.upD]
  | negSucc k =>
    have e1 : ¬ (0 : ℤ) ≤ Int.negSucc k := by omega
    have e2 : (-(Int.negSucc k)).toNat = k + 1 := by omega
    simp only [nD, FWSE.Z.upD, e1, ite_false, e2, Nat.pow_eq, Nat.succ_eq_add_one]; push_cast; norm_num
/-- the powers of `wpN`, `wpD` in natural numbers -/
def nW (e : ℤ) (x : ℕ) : ℕ := match e with
  | .ofNat k => Nat.pow (Nat.add 340282366920938463463374607431768211456 (Nat.mul x x)) k
  | .negSucc k => Nat.pow 340282366920938463463374607431768211456 (Nat.succ k)
def nV (e : ℤ) (x : ℕ) : ℕ := match e with
  | .ofNat k => Nat.pow 340282366920938463463374607431768211456 k
  | .negSucc k => Nat.pow (Nat.add 340282366920938463463374607431768211456 (Nat.mul x x)) (Nat.succ k)
theorem nW_eq {e lo hi : ℤ} (h : 0 ≤ hi) : ((nW e hi.toNat : ℕ) : ℤ) = FWSE.Z.wpN e lo hi := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  cases e with
  | ofNat k => simp [nW, FWSE.Z.wpN, sq]
  | negSucc k =>
    have e1 : ¬ (0 : ℤ) ≤ Int.negSucc k := by omega
    have e2 : (-(Int.negSucc k)).toNat = k + 1 := by omega
    simp only [nW, FWSE.Z.wpN, e1, ite_false, e2, Nat.pow_eq, Nat.succ_eq_add_one]; push_cast; norm_num
theorem nV_eq {e lo hi : ℤ} (h : 0 ≤ lo) : ((nV e lo.toNat : ℕ) : ℤ) = FWSE.Z.wpD e lo hi := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  cases e with
  | ofNat k => simp [nV, FWSE.Z.wpD]
  | negSucc k =>
    have e1 : ¬ (0 : ℤ) ≤ Int.negSucc k := by omega
    have e2 : (-(Int.negSucc k)).toNat = k + 1 := by omega
    simp only [nV, FWSE.Z.wpD, e1, ite_false, e2, Nat.pow_eq, Nat.succ_eq_add_one, Nat.add_eq, Nat.mul_eq]; push_cast; norm_num [sq]

/-- one wall: false on the whole box -/
def wOut (l0 l1 l2 h0 h1 h2 : ℕ) (w : FWSE.Z.H4) : Bool :=
  Nat.blt (Nat.mul w.q (Nat.mul (Nat.mul (Nat.mul (nN w.n.1 h0) (nN w.n.2.1 h1)) (nN w.n.2.2.1 h2)) (nW w.n.2.2.2 h0)))
    (Nat.mul w.p (Nat.mul (Nat.mul (Nat.mul (nD w.n.1 l0) (nD w.n.2.1 l1)) (nD w.n.2.2.1 l2)) (nV w.n.2.2.2 l0)))
/-- the outside test over a list of walls in natural numbers -/
def outF (W : List FWSE.Z.H4) (lo hi : FWSG.Tree.V3) : Bool :=
  decide ((0 < lo.1 ∧ 0 < lo.2.1 ∧ 0 < lo.2.2) ∧ 0 ≤ hi.1 ∧ 0 ≤ hi.2.1 ∧ 0 ≤ hi.2.2) &&
    W.any (wOut lo.1.toNat lo.2.1.toNat lo.2.2.toNat hi.1.toNat hi.2.1.toNat hi.2.2.toNat)

theorem outF_outM {W : List FWSE.Z.H4} {I : List ℕ} : ∀ lo hi : FWSG.Tree.V3, outF (I.filterMap fun i => W[i]?) lo hi = true → FWSE.Z.outM W lo hi = true := by
  intro lo hi q
  unfold outF at q
  unfold FWSE.Z.outM
  rw [Bool.and_eq_true, decide_eq_true_eq] at q ⊢
  obtain ⟨⟨g, b0, b1, b2⟩, q⟩ := q
  refine ⟨g, ?_⟩
  obtain ⟨w, hw, e⟩ := List.any_eq_true.mp q
  obtain ⟨i, _, hi'⟩ := List.mem_filterMap.mp hw
  refine List.any_eq_true.mpr ⟨w, List.mem_of_getElem? hi', ?_⟩
  rw [decide_eq_true_eq]
  have e' : w.q * (nN w.n.1 hi.1.toNat * nN w.n.2.1 hi.2.1.toNat * nN w.n.2.2.1 hi.2.2.toNat * nW w.n.2.2.2 hi.1.toNat) <
      w.p * (nD w.n.1 lo.1.toNat * nD w.n.2.1 lo.2.1.toNat * nD w.n.2.2.1 lo.2.2.toNat * nV w.n.2.2.2 lo.1.toNat) := by
    simpa only [wOut, Nat.blt_eq, Nat.mul_eq] using e
  have e2 := (Int.ofNat_lt).mpr e'
  simp only [Nat.cast_mul] at e2
  rw [nN_eq (lo := lo.1) b0, nN_eq (lo := lo.2.1) b1, nN_eq (lo := lo.2.2) b2, nW_eq (lo := lo.1) b0,
    nD_eq (hi := hi.1) g.1.le, nD_eq (hi := hi.2.1) g.2.1.le, nD_eq (hi := hi.2.2) g.2.2.le, nV_eq (hi := hi.1) g.1.le] at e2
  exact e2

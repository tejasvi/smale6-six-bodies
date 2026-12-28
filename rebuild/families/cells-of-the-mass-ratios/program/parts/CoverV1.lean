import FWSG.PairW

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # CVN.CoverV1 (esc3Chart1, 2026-12-25): the cover test of `FWSG.X.coverQ` with fast powers

`FWSG.Z.outM` raises whole numbers of `ℤ` to powers by repeated multiplication; in charts with exponents of two digits the products of half-spaces have exponents of some thousand, and the check of
one cover took more than an hour.  Here the same comparison with natural numbers and `Nat.pow` (one step for the kernel), on a list `W` of half-spaces that all stand in the old list (`subL`).
`outN_imp`: the new test implies the old one; `coverQN`: the conclusion of `coverQ`, word for word.  Standard axioms only. -/

namespace CVN

open FWSG.Z

/-- `FWSG.Z.upN`, `upD` in natural numbers -/
def uN (e : ℤ) (hi : ℕ) : ℕ := Int.casesOn (motive := fun _ => ℕ) e (fun n => Nat.pow hi n) (fun n => Nat.pow 18446744073709551616 (Nat.succ n))
def uD (e : ℤ) (lo : ℕ) : ℕ := Int.casesOn (motive := fun _ => ℕ) e (fun n => Nat.pow 18446744073709551616 n) (fun n => Nat.pow lo (Nat.succ n))

theorem uN_eq (e lo hi : ℤ) (h : 0 < hi) : ((uN e hi.toNat : ℕ) : ℤ) = upN e lo hi := by
  have hh : ((hi.toNat : ℕ) : ℤ) = hi := Int.toNat_of_nonneg h.le
  unfold upN
  cases e with
  | ofNat n =>
    rw [ite_eq_left (show (0 : ℤ) ≤ Int.ofNat n from Int.natCast_nonneg n)]
    show ((hi.toNat ^ n : ℕ) : ℤ) = hi ^ n
    rw [Nat.cast_pow, hh]
  | negSucc n =>
    rw [ite_eq_right (by have := Int.negSucc_lt_zero n; omega)]
    show ((18446744073709551616 ^ (n + 1) : ℕ) : ℤ) = (2 ^ 64) ^ (n + 1)
    rw [Nat.cast_pow]; norm_num

theorem uD_eq (e lo hi : ℤ) (h : 0 < lo) : ((uD e lo.toNat : ℕ) : ℤ) = upD e lo hi := by
  have hh : ((lo.toNat : ℕ) : ℤ) = lo := Int.toNat_of_nonneg h.le
  unfold upD
  cases e with
  | ofNat n =>
    rw [ite_eq_left (show (0 : ℤ) ≤ Int.ofNat n from Int.natCast_nonneg n)]
    show ((18446744073709551616 ^ n : ℕ) : ℤ) = (2 ^ 64) ^ n
    rw [Nat.cast_pow]; norm_num
  | negSucc n =>
    rw [ite_eq_right (by have := Int.negSucc_lt_zero n; omega)]
    show ((lo.toNat ^ (n + 1) : ℕ) : ℤ) = lo ^ (n + 1)
    rw [Nat.cast_pow, hh]

/-- one half-space is false on the whole box -/
def tst (w : Hs) (l0 l1 l2 h0 h1 h2 : ℕ) : Bool :=
  Nat.blt (Nat.mul w.q (Nat.mul (Nat.mul (uN w.n.1 h0) (uN w.n.2.1 h1)) (uN w.n.2.2 h2))) (Nat.mul w.p (Nat.mul (Nat.mul (uD w.n.1 l0) (uD w.n.2.1 l1)) (uD w.n.2.2 l2)))

/-- `FWSG.Z.outM` with natural numbers -/
def outN (W : List Hs) (lo hi : FWSG.Tree.V3) : Bool :=
  Bool.and (Bool.and (Bool.and (Nat.blt 0 lo.1.toNat) (Bool.and (Nat.blt 0 lo.2.1.toNat) (Nat.blt 0 lo.2.2.toNat))) (Bool.and (Nat.blt 0 hi.1.toNat) (Bool.and (Nat.blt 0 hi.2.1.toNat) (Nat.blt 0 hi.2.2.toNat))))
    (W.any fun w => tst w lo.1.toNat lo.2.1.toNat lo.2.2.toNat hi.1.toNat hi.2.1.toNat hi.2.2.toNat)

def eqH (a b : Hs) : Bool := Bool.and (Bool.and (Nat.beq a.p b.p) (Nat.beq a.q b.q)) (decide (a.n = b.n))
/-- every half-space of `W` stands in `V` -/
def subL (W V : List Hs) : Bool := W.all fun w => V.any fun v => eqH w v

theorem eqH_eq {a b : Hs} (h : eqH a b = true) : a = b := by
  obtain ⟨p, q, n⟩ := a
  obtain ⟨p', q', n'⟩ := b
  simp only [eqH, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have e1 : p = p' := Nat.eq_of_beq_eq_true h1
  have e2 : q = q' := Nat.eq_of_beq_eq_true h2
  have e3 : n = n' := h3
  rw [e1, e2, e3]

theorem pos_of {x : ℤ} (h : Nat.blt 0 x.toNat = true) : 0 < x := by
  have h' : 0 < x.toNat := by simpa [Nat.blt_eq] using h
  omega

theorem outN_imp {W V : List Hs} (hs : subL W V = true) (lo hi : FWSG.Tree.V3) (h : outN W lo hi = true) : outM V lo hi = true := by
  simp only [outN, Bool.and_eq_true] at h
  obtain ⟨⟨⟨a0, a1, a2⟩, b0, b1, b2⟩, h⟩ := h
  have a0 := pos_of a0; have a1 := pos_of a1; have a2 := pos_of a2; have b0 := pos_of b0; have b1 := pos_of b1; have b2 := pos_of b2
  obtain ⟨w, hw, hd⟩ := List.any_eq_true.mp h
  obtain ⟨v, hv, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp hs w hw)
  have e := eqH_eq he
  subst e
  simp only [outM, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨a0, a1, a2⟩, List.any_eq_true.mpr ⟨w, hv, decide_eq_true ?_⟩⟩
  have hd' : w.q * (uN w.n.1 hi.1.toNat * uN w.n.2.1 hi.2.1.toNat * uN w.n.2.2 hi.2.2.toNat) < w.p * (uD w.n.1 lo.1.toNat * uD w.n.2.1 lo.2.1.toNat * uD w.n.2.2 lo.2.2.toNat) := by
    have := hd
    unfold tst at this
    simpa [Nat.blt_eq] using this
  have k : ((w.q * (uN w.n.1 hi.1.toNat * uN w.n.2.1 hi.2.1.toNat * uN w.n.2.2 hi.2.2.toNat) : ℕ) : ℤ) < ((w.p * (uD w.n.1 lo.1.toNat * uD w.n.2.1 lo.2.1.toNat * uD w.n.2.2 lo.2.2.toNat) : ℕ) : ℤ) := by exact_mod_cast hd'
  push_cast at k
  rw [uN_eq _ lo.1 hi.1 b0, uN_eq _ lo.2.1 hi.2.1 b1, uN_eq _ lo.2.2 hi.2.2 b2, uD_eq _ lo.1 hi.1 a0, uD_eq _ lo.2.1 hi.2.1 a1, uD_eq _ lo.2.2 hi.2.2 a2] at k
  exact k

/-- a stronger test of the boxes outside gives the same cover -/
theorem cov_mono {o1 o2 : FWSG.Tree.V3 → FWSG.Tree.V3 → Bool} (ho : ∀ lo hi, o1 lo hi = true → o2 lo hi = true) {B : ℕ → Option (FWSG.Tree.V3 × FWSG.Tree.V3)} :
    ∀ (t : FWSG.Tree.Tr) (lo hi : FWSG.Tree.V3), FWSG.TreeG.cov o1 B t lo hi = true → FWSG.TreeG.cov o2 B t lo hi = true := by
  intro t
  induction t with
  | lf i => intro lo hi h; exact h
  | no => intro lo hi h; exact ho _ _ h
  | nd a v l r ihl ihr =>
    intro lo hi h
    simp only [FWSG.TreeG.cov, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, ihl _ _ h.1.2⟩, ihr _ _ h.2⟩

end CVN

namespace CVN.X

open Set FWSG FWSG.Z FWSG.K FWSG.X

variable {K : KD} {C : CD} {KL : (Fin 3 → ℝ) × (Fin 10 → ℂ) → Prop}

/-- **`FWSG.X.coverQ` with the fast test**: `W` = the half-spaces (in the parameters of the chart) that shut out the boxes, the most used one first -/
theorem coverQN {R : FWSG.ZU.Tr (PcQ K C KL)} {t : DT} (hfit : fitsQ R t = true) (hC : C.ok) {A D : List Hs} {lo hi : FWSG.Tree.V3} {cb cd : List (List ℕ)} {O : List (FWSG.Tree.V3 × FWSG.Tree.V3)}
    {tr : FWSG.Tree.Tr} {W : List Hs} (h1 : allF (srt ++ A) (bds C lo hi) cb = true) (h2 : (0 ≤ lo.1 ∧ 0 ≤ lo.2.1 ∧ 0 ≤ lo.2.2) ∧ (0 ≤ hi.1 ∧ 0 ≤ hi.2.1 ∧ 0 ≤ hi.2.2))
    (h3 : allF (srt ++ A) D cd = true) (hO : evenO O = true) (hW : CVN.subL W ((srt ++ A ++ D).map (Hs.toP C)) = true) (h4 : FWSG.TreeG.cov (CVN.outN W) (bxC t O) tr lo hi = true) :
    Rg A ⊆ MQ R t ∪ ⋃ b ∈ O, OB C b :=
  coverQ hfit hC h1 h2 h3 hO (CVN.cov_mono (fun lo hi h => CVN.outN_imp hW lo hi h) tr lo hi h4)

end CVN.X

#print axioms CVN.X.coverQN

import K40W.FilV4

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40W.FilV5` (k40Leaf1, 2026-12-23): the evaluation with ANY filter on the squares that are alive; the filter "mixed pair on every square, then the fold"

* `filG c R fl`: a filter `fl` (dead pairs from the registers of a node) on a node; `evwG Lf c R fl`: `evw3`, and from the level `Lf` on the filter for the pairs that are still alive;
* `Kil`: what a filter has to prove for the letters of a pair; `FlOk`: a filter is right at a point; **`evC_evG`**: the conditions of the driver for every right filter;
* `mixA`: the mixed pair test on every square (`K40W.Flt.mixF` runs only next to `u = 0`, `v = 0`); `fil5`: `mixA`, then the fold `folF`; **`fil5_ok`**.
-/

namespace K40W

open K40F K40COV PT PT.L35 K40W.Flt

/-! ## the evaluation with a filter -/

/-- the filter on a node, `none` if its registers can not be made -/
def filG (c : Fin 6) (R : MR2) (fl : ℕ → NR → Option ℕ) (k : ℕ) (x : T1b.T1I) : Option ℕ := nodF x (slp c R) (slq c R) (slj c R) fun N => fl k N

/-- the result of an evaluation with more dead pairs -/
def addG (b : Bool) (c : Fin 6) (R : MR2) (fl : ℕ → NR → Option ℕ) (x : T1b.T1I) (r : Option (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  match r with
  | none => none
  | some (l, k) => bsel (b && (Nat.beq l (T1b.st x) && !(Nat.beq k 15))) (match filG c R fl k x with | none => some (l, k) | some m => some (l, Nat.lor k m)) (some (l, k))

/-- **the evaluation with a filter** from the level `Lf` on -/
def evwG (Lf : ℕ) (c : Fin 6) (R : MR2) (fl : ℕ → NR → Option ℕ) (M : T1b.MB1) (N : T2c.MB2) (n : Nk) (o : Option ℕ) : Option (ℕ × ℕ) :=
  onlyIf (Nat.ble n.k (nat_lit 30)) (fnat (kM n) fun um => onlyIf (Nat.beq (Nat.land um WM) (nat_lit 0)) (fnat (kA n) fun ua => fnat (kB n) fun ub =>
    addG (Nat.ble Lf n.k) c R fl (T2c.T2I.t ⟨⟨M, ua, ub, um, o.getD 0⟩, N⟩) (Miss.ev3 ⟨⟨M, ua, ub, um, o.getD 0⟩, N⟩)))

theorem addG_ok {b : Bool} {c : Fin 6} {R : MR2} {fl : ℕ → NR → Option ℕ} {x : T1b.T1I} {r : Option (ℕ × ℕ)} {l k : ℕ} (h : addG b c R fl x r = some (l, k)) :
    ∃ k0, r = some (l, k0) ∧ (k = k0 ∨ ∃ m, l = T1b.st x ∧ filG c R fl k0 x = some m ∧ k = Nat.lor k0 m) := by
  unfold addG at h
  split at h
  · exact absurd h (by simp)
  · rename_i l0 k0
    cases hb : (b && (Nat.beq l0 (T1b.st x) && !(Nat.beq k0 15))) with
    | false =>
      rw [hb, bsel_f, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨k0, by rw [h.1], Or.inl h.2.symm⟩
    | true =>
      rw [hb, bsel_t] at h
      simp only [Bool.and_eq_true] at hb
      split at h
      · rw [Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨k0, by rw [h.1], Or.inl h.2.symm⟩
      · rename_i m hm
        rw [Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨k0, by rw [h.1], Or.inr ⟨m, by rw [← h.1]; exact Nat.eq_of_beq_eq_true hb.2.1, hm, h.2.symm⟩⟩

section Cx

variable {c : Fin 6} {x y s : ℝ} {b2 b3 : Bool} {A2 A3 w2 w3 z2 z3 L α1 α2 α3 : ℂ}

/-- **what a filter has to prove** for the numbers `u, v` and the letters of a pair -/
def Kil (c : Fin 6) (x y s : ℝ) (b2 b3 : Bool) (A2 A3 w2 w3 L α1 α2 α3 : ℂ) (T : ℂ → ℂ → ℂ → ℂ → ℂ → Prop) : Prop :=
  ∀ {u κ r ρp ρq ρj : ℂ} {σ : Sig} {l : Lam} {i : Fin 4}, Reg c w2 w3 L u κ r → DatO c x y s b2 b3 A2 A3 w2 w3 α1 α2 α3 u (L * r) σ → RootOf l.l1 ((L * r) ^ 2 - u ^ 2) ρp → RootOf l.l2 (1 - (L * r) ^ 2) ρq → RootOf l.l3 (u ^ 2 - 1) ρj →
    T u (L * r) (oI c * oP c α1 α2 α3 * ρp) (sgn (e2of i) * (oI c * oQ c α1 α2 α3 * ρq)) (sgn (e3of i) * (oI c * oJ c α1 α2 α3 * ρj)) → pairOf l σ ≠ i

/-- **a filter is right at the point `μ`** with the statement `T` for the letters -/
def FlOk (μ : ℕ → ℂ) (fl : ℕ → NR → Option ℕ) (T : ℂ → ℂ → ℂ → ℂ → ℂ → Prop) : Prop :=
  ∀ {k : ℕ} {N : NR} {m : ℕ}, fl k N = some m → ∀ {u v hp hq hj : ℂ}, N.Ok (fun _ : Unit => μ) (fun _ => u) (fun _ => v) (fun _ => hp) (fun _ => hq) (fun _ => hj) → u ≠ 0 → v ≠ 0 →
    ∀ i < 4, m.testBit i = true → T u v hp (T2c.e2 i * hq) (T2c.e3 i * hj)

/-- **the evaluation with a right filter satisfies the conditions of the driver** -/
theorem evC_evG {Lf : ℕ} {R : MR2} {fl : ℕ → NR → Option ℕ} {T : ℂ → ℂ → ℂ → ℂ → ℂ → Prop} {M : T1b.MB1} {N : T2c.MB2} {q : ℂ} {κ' : T2c.Scl} {g : ℝ} (hx : 0 < x) (hy : 0 < y) (hz2 : (x : ℂ) * z2 = w2) (hz3 : (y : ℂ) * z3 = w3) (hg : GLow b2 b3 s g)
    {t1 t2 t3 : ℝ} (h1 : |t1| ≤ 1) (h2 : |t2| ≤ 1) (h3 : |t3| ≤ 1) (hM : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → CubOk c M q (L35.mu t1 t2 t3 ζ) A2 A3 w2 w3 α1 α2 α3)
    (hN : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → T2c.InB2 N (L35.mu t1 t2 t3 ζ) (ccOf c x y w2 w3 z2 z3 A2 A3) (oI c * oP c α1 α2 α3) (oI c * oQ c α1 α2 α3) (oI c * oJ c α1 α2 α3) κ' (x + y + x * y) (1 + x + y) g)
    (hR : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → R.Vl (fun _ : Unit => L35.mu t1 t2 t3 ζ) (x : ℂ) (y : ℂ) w2 w3 z2 z3 A2 A3 α1 α2 α3) (hK : Kil c x y s b2 b3 A2 A3 w2 w3 L α1 α2 α3 T) (hF : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → FlOk (L35.mu t1 t2 t3 ζ) fl T)
    (hL : L ^ 3 * wJ c w2 w3 = -wP c w2 w3) (hLc : ‖L - ((((M.lc1 : ℤ) - 8192 : ℤ) : ℂ) + (((M.lc2 : ℤ) - 8192 : ℤ) : ℂ) * Complex.I) / 2 ^ 10‖ ≤ ‖L‖ / 16) :
    EvC (evwG Lf c R fl M N) cpW c x y s b2 b3 A2 A3 w2 w3 L α1 α2 α3 lamW := by
  have E3 := evC_ev3 (L := L) hx hy hz2 hz3 hg h1 h2 h3 hM hN hL hLc
  refine ⟨E3.cp1, E3.cp2, E3.cp3, fun n o l k he u κ r hu hR' σ hσ => ?_⟩
  unfold evwG at he
  obtain ⟨c1, he⟩ := onlyIf_ok he
  rw [fnat_eq] at he
  obtain ⟨c2, he⟩ := onlyIf_ok he
  rw [fnat_eq, fnat_eq] at he
  obtain ⟨k0, he3, hk⟩ := addG_ok he
  have hev : evw3 M N n o = some (l, k0) := by
    unfold evw3
    rw [c1, oi_t, fnat_eq, c2, oi_t, fnat_eq, fnat_eq]; exact he3
  obtain ⟨nr, hd⟩ := E3.ev n o l k0 hev u κ r hu hR' σ hσ
  refine ⟨nr, ?_⟩
  rcases hk with rfl | ⟨m, hl, hm, rfl⟩
  · exact hd
  have e : (k0 ||| m).testBit (pairOf (lamW l) σ).val = false := by
    rw [Nat.testBit_or, show k0.testBit (pairOf (lamW l) σ).val = false from hd, Bool.false_or]
    cases hb : m.testBit (pairOf (lamW l) σ).val with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨ζ, hζ, ru⟩ := nk_point1 h1 h2 h3 hu (Nat.le_of_ble_eq_true c1) (Nat.eq_of_beq_eq_true c2)
      obtain ⟨iB, nJ, nP, -⟩ := hM ζ hζ
      have eG0 : -wP c w2 w3 * (wJ c w2 w3)⁻¹ = L ^ 3 := by rw [← hL]; field_simp
      have eG1 : -wQ c w2 w3 * (wJ c w2 w3)⁻¹ = L ^ 3 * κ := by rw [← hR'.hκ, neg_mul_eq_neg_mul, ← hL]; field_simp
      have hμ := L35.mo h1 h2 h3 hζ
      unfold filG nodF at hm
      obtain ⟨c0, hm⟩ := onlyIf_ok hm
      have hm' := hm
      have hN' : nodF (T2c.T2I.t ⟨⟨M, kA n, kB n, kM n, o.getD 0⟩, N⟩) (slp c R) (slq c R) (slj c R) (fun N => fl k0 N) = some m := by
        unfold nodF; rw [c0, oi_t]; exact hm'
      obtain ⟨NN, hx4, HNR⟩ := nodF_ok hN'
      have HP := Miss.pre_of c0 hμ iB ru eG0 eG1 hLc hR'.g_re hR'.hr hR'.r_re
      have VL := hR ζ hζ
      have hU : ∀ _ : Unit, Mo L35.y ((fun _ : Unit => L35.mu t1 t2 t3 ζ) ()) := fun _ => hμ
      have OK := HNR _ hU _ _ _ _ _ (fun _ => HP) (slp_ok hU VL c) (slq_ok hU VL c) (slj_ok hU VL c)
      have nu : u ≠ 0 := hσ.2.2.2.1
      have nL : L ≠ 0 := fun h0 => nP (by have := hL; rw [h0] at this; linear_combination this)
      have nr0 : r ≠ 0 := fun h0 => by have := hR'.r_re; rw [h0] at this; norm_num at this
      have NA := hF ζ hζ hx4 OK nu (mul_ne_zero nL nr0) (pairOf (lamW l) σ).val (pairOf (lamW l) σ).isLt hb
      rw [e2_sgn, e3_sgn] at NA
      obtain ⟨s0, s1, s2⟩ := T1b.lamS_st (T2c.T2I.t ⟨⟨M, kA n, kB n, kM n, o.getD 0⟩, N⟩)
      rw [← hl] at s0 s1 s2
      rw [← s0, ← s1, ← s2] at NA
      exact hK (l := lamW l) hR' hσ (root_rho nr.1) (root_rho nr.2.1) (root_rho nr.2.2) NA rfl
  exact e

end Cx

/-! ## the filter: mixed pair on every square, then the fold -/

namespace Flt

/-- **the mixed pair on every square**: light mass from the row of `p`; energy from the row of `q` if `|u| <= |v|`, else from the row of `j` -/
def mixA (c : Fin 6) (R : MR2) (H : HNum) (d : ℕ) (N : NR) : Option ℕ :=
  bsel (Nat.ble (tm N.u.m) (tm N.v.m)) (masF c R N fun w fj fq => qhF c R N w fun Q => enQ c R N Q fj fq fun k1 m2 m3 q3 => fouF H d fj fq k1 m2 m3 q3)
    (masF c R N fun w fj fq => qhF c R N w fun Q => enJ c R N Q fj fq fun k1 m2 m3 q3 => fouF H d fj fq k1 m2 m3 q3)

/-- a filter without a result excludes nothing -/
def orZ (o : Option ℕ) : ℕ := match o with | none => 0 | some m => m

/-- **the mixed pair, then the fold** for the classes that are still alive -/
def fil5 (c : Fin 6) (R : MR2) (H : HNum) (F : FC) (d : ℕ) (N : NR) : Option ℕ :=
  frc (orZ (mixA c R H d N)) fun m => bsel (Nat.beq (Nat.lor d m) 15) (some m) (frc (orZ (folF c R F (Nat.lor d m) N)) fun m' => some (Nat.lor m m'))

section Snd

variable {c : Fin 6} {R : MR2} {N : NR} {x y w2 w3 z2 z3 A2 A3 α1 α2 α3 : ℂ}

/-- **the mixed pair test** at a point of a node -/
theorem mixA_ok {H : HNum} {d m : ℕ} (h : mixA c R H d N = some m) {μ : ℕ → ℂ} (hμ : Mo L35.y μ) (hpr : ∀ s, pr s = true → (μ s).im = 0) (V : R.Vl (fun _ : Unit => μ) x y w2 w3 z2 z3 A2 A3 α1 α2 α3) {u v hp hq hj : ℂ}
    (O : N.Ok (fun _ : Unit => μ) (fun _ => u) (fun _ => v) (fun _ => hp) (fun _ => hq) (fun _ => hj)) (nu : u ≠ 0) (nv : v ≠ 0) {S N' g : ℝ} (HO : H.Ok S N' g) :
    ∀ i < 4, m.testBit i = true → (ccOf c x y w2 w3 z2 z3 A2 A3).NoA S N' g u v hp (T2c.e2 i * hq) (T2c.e3 i * hj) := by
  have hU : ∀ _ : Unit, Mo L35.y ((fun _ : Unit => μ) ()) := fun _ => hμ
  have nM : (ccOf c x y w2 w3 z2 z3 A2 A3).M ≠ 0 := mul_ne_zero V.nx V.ny
  have nA : (ccOf c x y w2 w3 z2 z3 A2 A3).Ap ≠ 0 ∧ (ccOf c x y w2 w3 z2 z3 A2 A3).Aq ≠ 0 ∧ (ccOf c x y w2 w3 z2 z3 A2 A3).Aj ≠ 0 := oPQJ_ne V.nA2 V.nA3 c
  unfold mixA at h
  cases h1 : Nat.ble (tm N.u.m) (tm N.v.m) with
  | true =>
    rw [h1, bsel_t] at h
    obtain ⟨w, fj, fq, h, HM⟩ := masF_ok h
    obtain ⟨Q, h, HQ⟩ := qhF_ok h
    obtain ⟨k1, m2, m3, q3, h, HE⟩ := enQ_ok h
    obtain ⟨hw, Fj, Fq, jj, jq, MV⟩ := HM _ hU V _ _ _ _ _ O
    have hQ := HQ _ hU V _ _ _ _ _ O hw
    obtain ⟨a1, a2, a3, a4, j1, j2, j3, j4, EV⟩ := HE _ hU V _ _ _ _ _ _ _ O (fun _ => nu) jj jq hQ
    exact fouF_ok h hμ hpr jj jq j1 j2 j3 j4 nM nA.1 nA.2.1 nA.2.2 (MV ()) (EV ()) HO
  | false =>
    rw [h1, bsel_f] at h
    obtain ⟨w, fj, fq, h, HM⟩ := masF_ok h
    obtain ⟨Q, h, HQ⟩ := qhF_ok h
    obtain ⟨k1, m2, m3, q3, h, HE⟩ := enJ_ok h
    obtain ⟨hw, Fj, Fq, jj, jq, MV⟩ := HM _ hU V _ _ _ _ _ O
    have hQ := HQ _ hU V _ _ _ _ _ O hw
    obtain ⟨a1, a2, a3, a4, j1, j2, j3, j4, EV⟩ := HE _ hU V _ _ _ _ _ _ _ O (fun _ => nv) jj jq hQ
    exact fouF_ok h hμ hpr jj jq j1 j2 j3 j4 nM nA.1 nA.2.1 nA.2.2 (MV ()) (EV ()) HO

theorem orZ_bit {o : Option ℕ} {i : ℕ} (h : (orZ o).testBit i = true) : ∃ m, o = some m ∧ m.testBit i = true := by
  cases o with
  | none => exact absurd h (by unfold orZ; simp)
  | some m => exact ⟨m, rfl, h⟩

/-- the bits of `fil5` come from one of the two tests -/
theorem fil5_bit {H : HNum} {F : FC} {d m i : ℕ} (h : fil5 c R H F d N = some m) (hi : m.testBit i = true) : (∃ m', mixA c R H d N = some m' ∧ m'.testBit i = true) ∨ ∃ d' m', folF c R F d' N = some m' ∧ m'.testBit i = true := by
  unfold fil5 at h
  rw [frc_eq] at h
  cases hb : Nat.beq (Nat.lor d (orZ (mixA c R H d N))) 15 with
  | true =>
    rw [hb, bsel_t, Option.some.injEq] at h
    rw [← h] at hi
    exact Or.inl (orZ_bit hi)
  | false =>
    rw [hb, bsel_f, frc_eq, Option.some.injEq] at h
    rw [← h] at hi
    have e : (orZ (mixA c R H d N) ||| orZ (folF c R F (Nat.lor d (orZ (mixA c R H d N))) N)).testBit i = true := hi
    rw [Nat.testBit_or, Bool.or_eq_true] at e
    rcases e with e | e
    · exact Or.inl (orZ_bit e)
    · obtain ⟨m', h1, h2⟩ := orZ_bit e
      exact Or.inr ⟨_, m', h1, h2⟩

end Snd

end Flt

section Fin5

variable {c : Fin 6} {x y s g : ℝ} {b2 b3 : Bool} {A2 A3 w2 w3 z2 z3 L α1 α2 α3 : ℂ}

/-- the statement of the filter `fil5`: the three letters are excluded together, or the determinant of the fold is not 0 -/
def T5 (c : Fin 6) (x y g : ℝ) (A2 A3 w2 w3 z2 z3 u v hp hq hj : ℂ) : Prop :=
  (ccOf c x y w2 w3 z2 z3 A2 A3).NoA (x + y + x * y) (1 + x + y) g u v hp hq hj ∨ ∃ δ2 δ3 la1 la2 la3 : ℂ, FS (x : ℂ) (y : ℂ) A2 A3 δ2 δ3 la1 la2 la3 ∧
    jC (ccOf c x y w2 w3 z2 z3 A2 A3) (oP c 0 δ2 δ3) (oQ c 0 δ2 δ3) (oJ c 0 δ2 δ3) (oP c la1 la2 la3) (oQ c la1 la2 la3) (oJ c la1 la2 la3) u v hp hq hj ≠ 0

/-- **a pair with the statement `T5` is dead** -/
theorem kil5 (hx : 0 < x) (hy : 0 < y) (hz2 : (x : ℂ) * z2 = w2) (hz3 : (y : ℂ) * z3 = w3) (hg : GLow b2 b3 s g) (k2 : A2 * w2 ^ 2 = (x : ℂ) ^ 2) (k3 : A3 * w3 ^ 2 = (y : ℂ) ^ 2)
    (a1 : α1 ^ 2 * (A2 - A3) ^ 3 = 1) (a2 : α2 ^ 2 * (A3 - 1) ^ 3 = 1) (a3 : α3 ^ 2 * (1 - A2) ^ 3 = 1) (hL : L ^ 3 * wJ c w2 w3 = -wP c w2 w3) :
    Kil c x y s b2 b3 A2 A3 w2 w3 L α1 α2 α3 (T5 c x y g A2 A3 w2 w3 z2 z3) := by
  intro u κ r ρp ρq ρj σ l i G h r1 r2 r3 H
  rcases H with H | ⟨δ2, δ3, la1, la2, la3, F, H⟩
  · exact dead_NoA h hx hy hz2 hz3 hg r1 r2 r3 H
  · have x0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have y0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    have nz {a b m : ℂ} (e : a * b ^ 2 = m ^ 2) (hm : m ≠ 0) : b ≠ 0 := fun h0 => pow_ne_zero 2 hm (by rw [← e, h0, zero_pow two_ne_zero, mul_zero])
    have nP : wP c w2 w3 ≠ 0 := by
      have n2 := nz k2 x0; have n3 := nz k3 y0
      fin_cases c <;> first | exact one_ne_zero | exact n2 | exact n3
    have nL : L ≠ 0 := fun h0 => nP (by have := hL; rw [h0] at this; linear_combination this)
    have nr0 : r ≠ 0 := fun h0 => by have := G.r_re; rw [h0] at this; norm_num at this
    refine dead_NoF h hx hy k2 k3 ?_ (mul_ne_zero nL nr0) a1 a2 a3 F r1 r2 r3 H
    have e1 := G.hκ
    have e2 := G.hr
    linear_combination r ^ 3 * hL - wP c w2 w3 * e2 - u ^ 3 * e1

/-- **`fil5` is right at a point** -/
theorem fil5_ok {R : MR2} {H : HNum} {F : FC} {μ : ℕ → ℂ} (hμ : Mo L35.y μ) (hpr : ∀ s, pr s = true → (μ s).im = 0) (V : R.Vl (fun _ : Unit => μ) (x : ℂ) (y : ℂ) w2 w3 z2 z3 A2 A3 α1 α2 α3) (HO : H.Ok (x + y + x * y) (1 + x + y) g)
    (G : ∃ δ2 δ3 la1 la2 la3 : ℂ, FS (x : ℂ) (y : ℂ) A2 A3 δ2 δ3 la1 la2 la3 ∧ F.Ok μ (ccOf c x y w2 w3 z2 z3 A2 A3) (oP c 0 δ2 δ3) (oQ c 0 δ2 δ3) (oJ c 0 δ2 δ3) (oP c la1 la2 la3) (oQ c la1 la2 la3) (oJ c la1 la2 la3)) :
    FlOk μ (fil5 c R H F) (T5 c x y g A2 A3 w2 w3 z2 z3) := by
  intro k N m h u v hp hq hj O nu nv i hi hb
  rcases fil5_bit h hb with ⟨m', h1, h2⟩ | ⟨d', m', h1, h2⟩
  · exact Or.inl (mixA_ok h1 hμ hpr V O nu nv HO i hi h2)
  · obtain ⟨δ2, δ3, la1, la2, la3, S, G⟩ := G
    exact Or.inr ⟨δ2, δ3, la1, la2, la3, S, folF_ok h1 hμ V O G i hi h2⟩

end Fin5

end K40W

#print axioms K40W.evC_evG
#print axioms K40W.kil5
#print axioms K40W.fil5_ok

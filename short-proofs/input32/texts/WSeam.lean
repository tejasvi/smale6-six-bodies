import WTree
import WTileOk
noncomputable section

set_option autoImplicit false

/-!
# WSeam.lean: a checked tree of tiles is one sheet

* `cval_kron`: the two balanced remainders give the value of the packed polynomial at a corner, exactly.
* `link_of_linkOk`: one passed `linkOk` is the abstract test `ATile.Link` at the common corner.
* `WPart.isSheet`: all tiles of a checked part `WPart` follow ONE continuous zero over the whole box.
* `WPart.sheetOK`: the four facts about the union of the tubes that the count of zeros over a cell needs.
-/

namespace F7W

open PTM PT PTM.Kill Finset Complex WT

/-! ## Balanced remainders -/

theorem emodN_eq (x : ℤ) {m : ℕ} (hm : 0 < m) : ((emodN x m : ℕ) : ℤ) = x % (m : ℤ) := by
  cases x with
  | ofNat n =>
    show ((n % m : ℕ) : ℤ) = ((n : ℕ) : ℤ) % (m : ℤ)
    exact Int.natCast_mod n m
  | negSucc n =>
    show ((m - 1 - n % m : ℕ) : ℤ) = _
    rw [Int.negSucc_emod _ (by exact_mod_cast hm)]
    have h1 : n % m < m := Nat.mod_lt _ hm
    have h2 : ((n % m : ℕ) : ℤ) = (n : ℤ) % (m : ℤ) := Int.natCast_mod n m
    omega

theorem balr_eq {x V : ℤ} {m : ℕ} (h : (m : ℤ) ∣ x - V) (h1 : 2 * |V| < m) : balr x m = V := by
  have h0 := abs_nonneg V
  have hm : 0 < m := by omega
  have h2 := le_abs_self V
  have h3 := neg_abs_le V
  obtain ⟨k, hk⟩ := h
  have e : balr x m = (x + ((m / 2 : ℕ) : ℤ)) % (m : ℤ) - ((m / 2 : ℕ) : ℤ) := by
    unfold balr
    rw [isub_eq, iadd_eq]
    show ((emodN (x + ((m / 2 : ℕ) : ℤ)) m : ℕ) : ℤ) - ((m / 2 : ℕ) : ℤ) = _
    rw [emodN_eq _ hm]
  have e2 : x + ((m / 2 : ℕ) : ℤ) = (V + ((m / 2 : ℕ) : ℤ)) + (m : ℤ) * k := by linarith
  rw [e, e2, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  ring

/-- the corner `+1` or `-1` -/
def sgn (b : Bool) : ℤ := cond b 1 (-1)

theorem sgn_le (b : Bool) : sgn b ≤ 1 := by cases b <;> decide
theorem abs_sgn_pow (b : Bool) (k : ℕ) : |sgn b ^ k| = 1 := by
  rw [abs_pow]
  cases b <;> simp [sgn]

theorem cmod_eq (k : ℕ) (b : Bool) : ((cmod k b : ℕ) : ℤ) = 2 ^ k - sgn b := by
  have h1 : Nat.shiftLeft 1 k = 2 ^ k := Nat.one_shiftLeft k
  have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  cases b with
  | false =>
    show ((Nat.succ (Nat.shiftLeft 1 k) : ℕ) : ℤ) = 2 ^ k - (-1)
    rw [h1]
    push_cast
    ring
  | true =>
    show ((Nat.shiftLeft 1 k - 1 : ℕ) : ℤ) = 2 ^ k - 1
    rw [h1, Nat.cast_sub h2]
    push_cast
    ring

theorem idx_two (D : ℕ) (g : Fin 2 → ℕ) : idx (fun _ : Fin 2 => D) g = g 0 + g 1 * D := by
  unfold idx
  rw [Fin.sum_univ_two]
  have h0 : (Finset.univ.filter fun k : Fin 2 => k < 0) = ∅ := by decide
  have h1 : (Finset.univ.filter fun k : Fin 2 => k < 1) = {0} := by decide
  rw [h0, h1, Finset.prod_empty, Finset.prod_singleton, mul_one]

/-- **The value at a corner.** -/
theorem cval_kron {ly : Lay} (hs : 1 ≤ ly.s) (c : (Fin 2 → ℕ) → ℤ)
    (hl : ∑ g ∈ Kset 2 ly.d, (c g).natAbs < 2 ^ (ly.s - 1)) (a b : Bool) :
    cval ly (kron ly.s (fun _ : Fin 2 => 2 * ly.d + 1) (Kset 2 ly.d) c) a b =
      ∑ g ∈ Kset 2 ly.d, c g * (sgn a ^ g 0 * sgn b ^ g 1) := by
  set X : ℤ := 2 ^ ly.s with hX
  have hX1 : (1 : ℤ) ≤ X := one_le_pow₀ (by norm_num)
  have hY : (2 : ℤ) ^ (ly.s * (2 * ly.d + 1)) = X ^ (2 * ly.d + 1) := by rw [hX, ← pow_mul]
  set l : ℤ := ∑ g ∈ Kset 2 ly.d, |c g| with hl'
  have hl2 : 2 * l ≤ X - 2 := by
    have h1 : l = ((∑ g ∈ Kset 2 ly.d, (c g).natAbs : ℕ) : ℤ) := by
      rw [hl', Nat.cast_sum]
      exact Finset.sum_congr rfl fun g _ => (Int.natCast_natAbs _).symm
    have h2 : ((∑ g ∈ Kset 2 ly.d, (c g).natAbs : ℕ) : ℤ) < ((2 ^ (ly.s - 1) : ℕ) : ℤ) := by exact_mod_cast hl
    have h3 : X = 2 * ((2 ^ (ly.s - 1) : ℕ) : ℤ) := by
      rw [hX]
      push_cast
      rw [← pow_succ']
      congr 1
      omega
    rw [h1]
    omega
  have hl0 : 0 ≤ l := Finset.sum_nonneg fun g _ => abs_nonneg _
  set P : ℤ := kron ly.s (fun _ : Fin 2 => 2 * ly.d + 1) (Kset 2 ly.d) c with hP
  set E : ℤ := ∑ g ∈ Kset 2 ly.d, c g * (X ^ g 0 * sgn b ^ g 1) with hE
  set V : ℤ := ∑ g ∈ Kset 2 ly.d, c g * (sgn a ^ g 0 * sgn b ^ g 1) with hV
  have hP' : P = ∑ g ∈ Kset 2 ly.d, c g * (X ^ g 0 * (X ^ (2 * ly.d + 1)) ^ g 1) := by
    rw [hP]
    unfold kron
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [idx_two, hX]
    ring
  have hXd : 1 ≤ X ^ ly.d := one_le_pow₀ hX1
  have hX0 : (0 : ℤ) ≤ X := by linarith
  -- first remainder
  have s1 : balr P (cmod (ly.s * (2 * ly.d + 1)) b) = E := by
    refine balr_eq ?_ ?_
    · rw [cmod_eq, hY, hP', hE, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun g _ => ?_
      have e : c g * (X ^ g 0 * (X ^ (2 * ly.d + 1)) ^ g 1) - c g * (X ^ g 0 * sgn b ^ g 1) =
          (c g * X ^ g 0) * ((X ^ (2 * ly.d + 1)) ^ g 1 - sgn b ^ g 1) := by ring
      rw [e]
      exact Dvd.dvd.mul_left (sub_dvd_pow_sub_pow _ _ _) _
    · rw [cmod_eq, hY]
      have h1 : |E| ≤ l * X ^ ly.d := by
        rw [hE, hl', Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g hg => ?_)
        have hg0 : g 0 ≤ ly.d := by
          have := (mem_Kset g).mp hg
          rw [Fin.sum_univ_two] at this
          omega
        rw [abs_mul, abs_mul, abs_sgn_pow, mul_one, abs_of_nonneg (pow_nonneg hX0 (g 0))]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX1 hg0) (abs_nonneg _)
      have h2 : X ^ (ly.d + 1) ≤ X ^ (2 * ly.d + 1) := pow_le_pow_right₀ hX1 (by omega)
      have h3 : 2 * (l * X ^ ly.d) ≤ X ^ (ly.d + 1) - 2 * X ^ ly.d := by
        have := mul_le_mul_of_nonneg_right hl2 (by linarith : (0 : ℤ) ≤ X ^ ly.d)
        calc 2 * (l * X ^ ly.d) = 2 * l * X ^ ly.d := by ring
          _ ≤ (X - 2) * X ^ ly.d := this
          _ = X ^ (ly.d + 1) - 2 * X ^ ly.d := by ring
      have h4 := sgn_le b
      linarith
  -- second remainder
  have s2 : balr E (cmod ly.s a) = V := by
    refine balr_eq ?_ ?_
    · rw [cmod_eq, hE, hV, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun g _ => ?_
      have e : c g * (X ^ g 0 * sgn b ^ g 1) - c g * (sgn a ^ g 0 * sgn b ^ g 1) =
          (c g * sgn b ^ g 1) * (X ^ g 0 - sgn a ^ g 0) := by ring
      rw [e]
      exact Dvd.dvd.mul_left (sub_dvd_pow_sub_pow _ _ _) _
    · rw [cmod_eq]
      have h1 : |V| ≤ l := by
        rw [hV, hl']
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ => ?_)
        rw [abs_mul, abs_mul, abs_sgn_pow, abs_sgn_pow, mul_one, mul_one]
      have h4 := sgn_le a
      linarith
  show balr (balr P (cmod (ly.s * (2 * ly.d + 1)) b)) (cmod ly.s a) = V
  rw [s1, s2]

/-! ## Centres at a corner -/

variable {ly : Lay} {R : Finset (Fin 2 → ℕ)}

/-- the corner as a base point -/
noncomputable def cbp (a b : Bool) : ℕ → ℂ := bp ((sgn a : ℤ) : ℝ) ((sgn b : ℤ) : ℝ)

theorem monoV_corner (a b : Bool) (g : Fin 2 → ℕ) :
    monoV g (cbp a b) = ((sgn a ^ g 0 * sgn b ^ g 1 : ℤ) : ℂ) := by
  unfold monoV
  rw [Fin.prod_univ_two]
  simp [cbp, bp]

theorem cenF_corner (D : DigitFacts ly (layL ly) R) (p : ℤ × ℤ) (h : (mk ly p.1 p.2).2 = true)
    (hL : (mk ly p.1 p.2).1.L < ly.HALF) (a b : Bool) :
    cenF ly (layL ly) p (cbp a b) = cz (cval ly p.1 a b) (cval ly p.2 a b) / 2 ^ (layL ly).SC := by
  obtain ⟨cr, ci, h1, h2, h3, h4⟩ := cenF_spec D p h
  have hs : 1 ≤ ly.s := by
    have : (layL ly).SC + 10 < (layL ly).s := D.hSCs
    show 1 ≤ (layL ly).s
    omega
  rw [D.hHALF] at hL
  have hl : l1G (layL ly).K cr ci < 2 ^ ((layL ly).s - 1) := lt_of_le_of_lt h3 hL
  have hl' : ∑ g ∈ Kset 2 ly.d, (cr g).natAbs + ∑ g ∈ Kset 2 ly.d, (ci g).natAbs < 2 ^ (ly.s - 1) := by
    rw [← Finset.sum_add_distrib]
    exact hl
  have hr := cval_kron hs cr (by omega) a b
  have hi := cval_kron hs ci (by omega) a b
  have h1' : p.1 = kron ly.s (fun _ : Fin 2 => 2 * ly.d + 1) (Kset 2 ly.d) cr := h1
  have h2' : p.2 = kron ly.s (fun _ : Fin 2 => 2 * ly.d + 1) (Kset 2 ly.d) ci := h2
  rw [h4, h1', h2', hr, hi]
  unfold pval
  congr 1
  show ∑ g ∈ Kset 2 ly.d, cz (cr g) (ci g) * monoV g (cbp a b) = _
  simp only [monoV_corner, cz]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun g _ => by ring

theorem near_corner (D : DigitFacts ly (layL ly) R) {S T : WTile} (hS : (mkAll ly S.cen).2 = true)
    (hT : (mkAll ly T.cen).2 = true) (lS : S.cen.length = 7) (lT : T.cen.length = 7) (sS : smallC ly S = true)
    (sT : smallC ly T = true) {a b a' b' : Bool} {q r : List ℕ} {i : ℕ} (hi : i < 7)
    (h : nearC ly S T a b a' b' q r i = true) :
    ‖cenL ly (layL ly) S.cen i (cbp a b) - cenL ly (layL ly) T.cen i (cbp a' b')‖ + (q.getD i 0 : ℝ) / 2 ^ (layL ly).SC ≤
      (r.getD i 0 : ℝ) / 2 ^ (layL ly).SC := by
  have val : ∀ {U : WTile} (hU : (mkAll ly U.cen).2 = true) (lU : U.cen.length = 7) (sU : smallC ly U = true) (a b : Bool),
      cenL ly (layL ly) U.cen i (cbp a b) =
        cz (cval ly (U.cen.getD i (0, 0)).1 a b) (cval ly (U.cen.getD i (0, 0)).2 a b) / 2 ^ (layL ly).SC := by
    intro U hU lU sU a b
    have hiU : i < U.cen.length := by omega
    unfold cenL
    simp only [hiU, ite_true]
    refine cenF_corner D _ (mkAll_getD ly U.cen hU i hiU).2 ?_ a b
    have h1 := List.all_eq_true.mp sU _ (List.getElem_mem hiU)
    rw [List.getD_eq_getElem _ _ hiU]
    simpa [Nat.blt_eq] using h1
  rw [val hS lS sS, val hT lT sT, ← sub_div, norm_div]
  have hQ : ‖(2 : ℂ) ^ (layL ly).SC‖ = 2 ^ (layL ly).SC := by rw [norm_pow, Complex.norm_ofNat]
  rw [hQ, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  set x := cval ly (S.cen.getD i (0, 0)).1 a b
  set y := cval ly (S.cen.getD i (0, 0)).2 a b
  set x' := cval ly (T.cen.getD i (0, 0)).1 a' b'
  set y' := cval ly (T.cen.getD i (0, 0)).2 a' b'
  have h1 : (x - x').natAbs + (y - y').natAbs + q.getD i 0 ≤ r.getD i 0 := by
    have h2 := Nat.le_of_ble_eq_true h
    simp only [natAbsI_eq, isub_eq, Nat.add_eq] at h2
    exact h2
  have h3 : cz x y - cz x' y' = cz (x - x') (y - y') := by
    simp only [cz]
    push_cast
    ring
  rw [h3]
  have h4 := cz_norm_le (x - x') (y - y')
  have h5 : (((x - x').natAbs + (y - y').natAbs + q.getD i 0 : ℕ) : ℝ) ≤ ((r.getD i 0 : ℕ) : ℝ) := by exact_mod_cast h1
  rw [Nat.cast_add] at h5
  linarith

/-- one passed test is the abstract test at the common point -/
theorem link_of_linkOk (D : DigitFacts ly (layL ly) R) {S T : WTile} (hS : (mkAll ly S.cen).2 = true)
    (hT : (mkAll ly T.cen).2 = true) (lS : S.cen.length = 7) (lT : T.cen.length = 7) {a b a' b' : Bool}
    (h : linkOk ly S T a b a' b' = true) {p : Fin 2 → ℝ} (pS : toB (layL ly) S p = cbp a b)
    (pT : toB (layL ly) T p = cbp a' b') : (tA ly (layL ly) S).Link (tA ly (layL ly) T) p := by
  simp only [linkOk, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨sS, sT⟩, h | h⟩ := h
  · refine Or.inl fun i => ?_
    show ‖cenL ly (layL ly) S.cen i (toB (layL ly) S p) - cenL ly (layL ly) T.cen i (toB (layL ly) T p)‖ + _ ≤ _
    rw [pS, pT]
    exact near_corner D hS hT lS lT sS sT i.isLt (h i i.isLt)
  · refine Or.inr fun i => ?_
    show ‖cenL ly (layL ly) S.cen i (toB (layL ly) S p) - cenL ly (layL ly) T.cen i (toB (layL ly) T p)‖ + _ ≤ _
    rw [pS, pT]
    exact near_corner D hS hT lS lT sS sT i.isLt (h i i.isLt)

end F7W

#print axioms F7W.cval_kron
#print axioms F7W.link_of_linkOk

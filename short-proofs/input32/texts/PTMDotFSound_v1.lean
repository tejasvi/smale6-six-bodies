import W7
import PTMSemMul_v1
import PTMEvalSoundAxioms_v1
import PTMDiffSpecs_v2
import PTMLeafBridge_v2
import PTMDotF_v1
noncomputable section

set_option autoImplicit false

/-!
# PTM fused dot products: soundness (`PTMDotFSound_v1.lean`)

`HoldsX L P X f`: the exact accumulator `X` holds `f` on `P` through ghost coefficients `cr ci` on the product grid.
* `X.re = kron .. cr` and `X.im = kron .. ci`.
* The l1 norm of each part is at most `X.L`.
* `‖f b - pval (2 SC) b‖ ≤ X.e / 2 ^ (2 SC)` on `P`.

The theorems:
* `holdsX_mul`, `holdsX_add`, `holdsX_del`, `dotX_holds`: the exact accumulators of `PTMDotF_v1` hold the sums of the
  products.
* `xhi_spec`: a passing guard bounds the function by `xhi / 2 ^ SC`.
* `tube_soundF : TubeSoundOKSpecF`: `TubeSoundOKSpec` with `tubeCheckF`, by the Krawczyk step of `t1/W7`.
* `tubeSoundOKF` discharges every hypothesis. `tube_of_leafF` is the leaf bridge.
-/

namespace PTM

open Finset PT

variable {n : ℕ}

/-! ## Exact accumulators -/

/-- the exact accumulator `X` holds the function `f` on the base set `P` -/
def HoldsX (L : SL n) (P : Set (ℕ → ℂ)) (X : XM) (f : (ℕ → ℂ) → ℂ) : Prop :=
  ∃ cr ci : (Fin n → ℕ) → ℤ, X.re = kron L.s L.Dv (Gbox L.Dv) cr ∧ X.im = kron L.s L.Dv (Gbox L.Dv) ci ∧
    ∑ g ∈ Gbox L.Dv, |cr g| ≤ (X.L : ℤ) ∧ ∑ g ∈ Gbox L.Dv, |ci g| ≤ (X.L : ℤ) ∧
    ∀ b ∈ P, ‖f b - pval (2 * L.SC) (Gbox L.Dv) cr ci b‖ ≤ (X.e : ℝ) / 2 ^ (2 * L.SC)

theorem holdsX_congr {L : SL n} {P : Set (ℕ → ℂ)} {X : XM} {f g : (ℕ → ℂ) → ℂ} (h : HoldsX L P X f)
    (e : ∀ b, f b = g b) : HoldsX L P X g := by
  have hfg : f = g := funext e
  rw [← hfg]
  exact h

theorem holdsX_zero (L : SL n) (P : Set (ℕ → ℂ)) : HoldsX L P xzero (fun _ => 0) := by
  refine ⟨fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩
  · simp [xzero, kron]
  · simp [xzero, kron]
  · simp [xzero]
  · simp [xzero]
  · intro b _
    simp [xzero, pval, cz]

theorem holdsX_add {L : SL n} {P : Set (ℕ → ℂ)} {X Y : XM} {f g : (ℕ → ℂ) → ℂ}
    (hX : HoldsX L P X f) (hY : HoldsX L P Y g) : HoldsX L P (xadd X Y) (fun b => f b + g b) := by
  obtain ⟨cr, ci, hr, hi', hlr, hli, he⟩ := hX
  obtain ⟨dr, di, hr2, hi2, hlr2, hli2, he2⟩ := hY
  refine ⟨fun x => cr x + dr x, fun x => ci x + di x, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [xadd, iadd_eq, hr, hr2, kron_add]
  · simp only [xadd, iadd_eq, hi', hi2, kron_add]
  · show ∑ g ∈ Gbox L.Dv, |cr g + dr g| ≤ ((X.L + Y.L : ℕ) : ℤ)
    push_cast
    calc ∑ g ∈ Gbox L.Dv, |cr g + dr g| ≤ ∑ g ∈ Gbox L.Dv, (|cr g| + |dr g|) :=
          Finset.sum_le_sum (fun g _ => abs_add_le _ _)
      _ = ∑ g ∈ Gbox L.Dv, |cr g| + ∑ g ∈ Gbox L.Dv, |dr g| := Finset.sum_add_distrib
      _ ≤ (X.L : ℤ) + Y.L := add_le_add hlr hlr2
  · show ∑ g ∈ Gbox L.Dv, |ci g + di g| ≤ ((X.L + Y.L : ℕ) : ℤ)
    push_cast
    calc ∑ g ∈ Gbox L.Dv, |ci g + di g| ≤ ∑ g ∈ Gbox L.Dv, (|ci g| + |di g|) :=
          Finset.sum_le_sum (fun g _ => abs_add_le _ _)
      _ = ∑ g ∈ Gbox L.Dv, |ci g| + ∑ g ∈ Gbox L.Dv, |di g| := Finset.sum_add_distrib
      _ ≤ (X.L : ℤ) + Y.L := add_le_add hli hli2
  · intro b hb
    rw [← pval_add]
    show ‖f b + g b - _‖ ≤ ((X.e + Y.e : ℕ) : ℝ) / 2 ^ (2 * L.SC)
    calc ‖f b + g b - (pval (2 * L.SC) (Gbox L.Dv) cr ci b + pval (2 * L.SC) (Gbox L.Dv) dr di b)‖
        = ‖(f b - pval (2 * L.SC) (Gbox L.Dv) cr ci b) + (g b - pval (2 * L.SC) (Gbox L.Dv) dr di b)‖ := by
          congr 1
          ring
      _ ≤ ‖f b - pval (2 * L.SC) (Gbox L.Dv) cr ci b‖ + ‖g b - pval (2 * L.SC) (Gbox L.Dv) dr di b‖ :=
          norm_add_le _ _
      _ ≤ (X.e : ℝ) / 2 ^ (2 * L.SC) + (Y.e : ℝ) / 2 ^ (2 * L.SC) := add_le_add (he b hb) (he2 b hb)
      _ = ((X.e + Y.e : ℕ) : ℝ) / 2 ^ (2 * L.SC) := by push_cast; ring

/-- the exact product of two models holds the product of the functions -/
theorem holdsX_mul {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)} (D : DigitFacts ly L R) {P : Set (ℕ → ℂ)}
    (hP : P ⊆ PD n) {A B : CM} {f g : (ℕ → ℂ) → ℂ} (hA : Holds L P A f) (hB : Holds L P B g) :
    HoldsX L P (xmul A B) (fun b => f b * g b) := by
  obtain ⟨ar, ai, hAr, hAi, hlA, heA⟩ := hA
  obtain ⟨br, bi, hBr, hBi, hlB, heB⟩ := hB
  obtain ⟨bR, bI⟩ := conv_bounds (S := Gbox L.Dv) hlA hlB
  refine ⟨fun g => conv L.K ar br g - conv L.K ai bi g, fun g => conv L.K ar bi g + conv L.K ai br g,
    ?_, ?_, ?_, ?_, ?_⟩
  · show isub (imul B.re (iadd A.re A.im)) (imul A.im (iadd B.re B.im)) = _
    rw [isub_eq, imul_eq, imul_eq, iadd_eq, iadd_eq,
      show B.re * (A.re + A.im) - A.im * (B.re + B.im) = A.re * B.re - A.im * B.im by ring,
      hAr, hAi, hBr, hBi, kron_mul_conv _ _ _ D.hK, kron_mul_conv _ _ _ D.hK]
    simp only [kron, sub_mul, Finset.sum_sub_distrib]
  · show iadd (imul B.re (iadd A.re A.im)) (imul A.re (isub B.im B.re)) = _
    rw [iadd_eq, imul_eq, imul_eq, iadd_eq, isub_eq,
      show B.re * (A.re + A.im) + A.re * (B.im - B.re) = A.re * B.im + A.im * B.re by ring,
      hAr, hAi, hBr, hBi, kron_mul_conv _ _ _ D.hK, kron_mul_conv _ _ _ D.hK]
    simp only [kron, add_mul, Finset.sum_add_distrib]
  · show _ ≤ ((A.L * B.L : ℕ) : ℤ)
    push_cast
    exact bR
  · show _ ≤ ((A.L * B.L : ℕ) : ℤ)
    push_cast
    exact bI
  · intro b hb
    show ‖f b * g b - _‖ ≤ ((A.e * (B.L + B.e) + B.e * A.L : ℕ) : ℝ) / 2 ^ (2 * L.SC)
    rw [← pval_mul L.SC D.hK ar ai br bi b]
    have hbD := hP hb
    have hpA : ‖pval L.SC L.K ar ai b‖ ≤ (A.L : ℝ) / 2 ^ L.SC :=
      (pval_norm_le L.SC L.K ar ai hbD).trans (by gcongr)
    have hpB : ‖pval L.SC L.K br bi b‖ ≤ (B.L : ℝ) / 2 ^ L.SC :=
      (pval_norm_le L.SC L.K br bi hbD).trans (by gcongr)
    have e1 := heA b hb
    have e2 := heB b hb
    have hg' : ‖g b‖ ≤ ((B.L : ℝ) + B.e) / 2 ^ L.SC := by
      calc ‖g b‖ ≤ ‖pval L.SC L.K br bi b‖ + ‖g b - pval L.SC L.K br bi b‖ := norm_le_insert' _ _
        _ ≤ (B.L : ℝ) / 2 ^ L.SC + (B.e : ℝ) / 2 ^ L.SC := add_le_add hpB e2
        _ = ((B.L : ℝ) + B.e) / 2 ^ L.SC := by ring
    calc ‖f b * g b - pval L.SC L.K ar ai b * pval L.SC L.K br bi b‖
        = ‖(f b - pval L.SC L.K ar ai b) * g b + pval L.SC L.K ar ai b * (g b - pval L.SC L.K br bi b)‖ := by
          congr 1
          ring
      _ ≤ ‖f b - pval L.SC L.K ar ai b‖ * ‖g b‖ + ‖pval L.SC L.K ar ai b‖ * ‖g b - pval L.SC L.K br bi b‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ (A.e : ℝ) / 2 ^ L.SC * (((B.L : ℝ) + B.e) / 2 ^ L.SC) +
          (A.L : ℝ) / 2 ^ L.SC * ((B.e : ℝ) / 2 ^ L.SC) := by
          gcongr
      _ = ((A.e * (B.L + B.e) + B.e * A.L : ℕ) : ℝ) / 2 ^ (2 * L.SC) := by
          rw [two_mul, pow_add]
          push_cast
          field_simp

/-- `xdel` holds `-delta_ij` -/
theorem holdsX_del {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)} (D : DigitFacts ly L R) (P : Set (ℕ → ℂ))
    (i j : ℕ) : HoldsX L P (xdel ly i j) (fun _ => if i = j then (-1 : ℂ) else 0) := by
  cases hb : Nat.beq i j with
  | false =>
    have hij : i ≠ j := Nat.ne_of_beq_eq_false hb
    have e : xdel ly i j = xzero := by simp only [xdel, hb, Bool.cond_false]
    rw [e]
    exact holdsX_congr (holdsX_zero L P) (fun _ => (ite_eq_right hij).symm)
  | true =>
    have hij : i = j := Nat.eq_of_beq_eq_true hb
    have e : xdel ly i j = ⟨ineg (Int.ofNat (Nat.mul ly.ONE ly.ONE)), 0, Nat.mul ly.ONE ly.ONE, 0⟩ := by
      simp only [xdel, hb, Bool.cond_true]
    rw [e]
    have h0 : (0 : Fin n → ℕ) ∈ Gbox L.Dv := sub_Gbox D.hK D.h0
    have hQ : ((Nat.mul ly.ONE ly.ONE : ℕ) : ℤ) = 2 ^ (2 * L.SC) := by
      rw [Nat.mul_eq, D.hONE, two_mul, pow_add]
      push_cast
      ring
    have hsum : ∀ c : ℤ, ∑ g ∈ Gbox L.Dv, (if g = 0 then c else 0) * (2 : ℤ) ^ (L.s * idx L.Dv g) = c := by
      intro c
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', h0, ↓reduceIte, idx_zero, mul_zero, pow_zero, mul_one]
    refine ⟨fun g => if g = 0 then -(2 : ℤ) ^ (2 * L.SC) else 0, fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩
    · show ineg (Int.ofNat (Nat.mul ly.ONE ly.ONE)) = _
      rw [ineg_eq, Int.ofNat_eq_natCast, hQ]
      unfold kron
      rw [hsum]
    · show (0 : ℤ) = _
      simp [kron]
    · show ∑ g ∈ Gbox L.Dv, |if g = 0 then -(2 : ℤ) ^ (2 * L.SC) else 0| ≤ ((Nat.mul ly.ONE ly.ONE : ℕ) : ℤ)
      rw [hQ]
      simp only [apply_ite (fun x : ℤ => |x|), abs_zero, Finset.sum_ite_eq', h0, ↓reduceIte, abs_neg, abs_pow,
        abs_two, le_refl]
    · show ∑ g ∈ Gbox L.Dv, |(0 : ℤ)| ≤ ((Nat.mul ly.ONE ly.ONE : ℕ) : ℤ)
      simp only [abs_zero, Finset.sum_const_zero]
      exact Nat.cast_nonneg _
    · intro b _
      have ec : ∀ g : Fin n → ℕ, cz (if g = 0 then -(2 : ℤ) ^ (2 * L.SC) else 0) 0 * monoV g b =
          if g = 0 then cz (-(2 : ℤ) ^ (2 * L.SC)) 0 * monoV (0 : Fin n → ℕ) b else 0 := by
        intro g
        by_cases h : g = 0
        · simp only [h, ↓reduceIte]
        · simp [h, cz]
      have hp : pval (2 * L.SC) (Gbox L.Dv) (fun g => if g = 0 then -(2 : ℤ) ^ (2 * L.SC) else 0) (fun _ => 0) b =
          -1 := by
        simp only [pval, ec, Finset.sum_ite_eq', h0, ↓reduceIte, monoV_zero, mul_one]
        unfold cz
        push_cast
        rw [zero_mul, add_zero, neg_div, div_self (pow_ne_zero _ two_ne_zero)]
      show ‖(if i = j then (-1 : ℂ) else 0) - _‖ ≤ ((0 : ℕ) : ℝ) / 2 ^ (2 * L.SC)
      rw [ite_eq_left hij, hp, sub_self, norm_zero, Nat.cast_zero, zero_div]

theorem dotX_cons (x0 : XM) (a c : CM) (row v : List CM) :
    dotX x0 (a :: row) (c :: v) = dotX (xadd x0 (xmul a c)) row v := rfl

theorem dotX_holds {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)} (D : DigitFacts ly L R) {P : Set (ℕ → ℂ)}
    (hP : P ⊆ PD n) :
    ∀ (row v : List CM) (fr fv : ℕ → (ℕ → ℂ) → ℂ),
      (∀ j, j < row.length → j < v.length → Holds L P (row.getD j zero) (fr j)) →
      (∀ j, j < row.length → j < v.length → Holds L P (v.getD j zero) (fv j)) →
      ∀ (x0 : XM) (f0 : (ℕ → ℂ) → ℂ), HoldsX L P x0 f0 →
      HoldsX L P (dotX x0 row v) (fun b => f0 b + ∑ j ∈ range (min row.length v.length), fr j b * fv j b) := by
  intro row
  induction row with
  | nil =>
    intro v fr fv _ _ x0 f0 h0
    exact holdsX_congr h0 (fun b => by simp)
  | cons a row ih =>
    intro v
    cases v with
    | nil =>
      intro fr fv _ _ x0 f0 h0
      exact holdsX_congr h0 (fun b => by simp)
    | cons c v =>
      intro fr fv hr hv x0 f0 h0
      rw [dotX_cons]
      have ha : Holds L P a (fr 0) := by
        simpa using hr 0 (by simp) (by simp)
      have hc : Holds L P c (fv 0) := by
        simpa using hv 0 (by simp) (by simp)
      have h1 := holdsX_add h0 (holdsX_mul D hP ha hc)
      have h2 := ih v (fun j => fr (j + 1)) (fun j => fv (j + 1))
        (fun j h1 h2 => by simpa using hr (j + 1) (by simpa using h1) (by simpa using h2))
        (fun j h1 h2 => by simpa using hv (j + 1) (by simpa using h1) (by simpa using h2)) _ _ h1
      refine holdsX_congr h2 (fun b => ?_)
      rw [List.length_cons, List.length_cons, Nat.succ_min_succ, Finset.sum_range_succ']
      ring

/-- the length-`m` form of `dotX_holds` -/
theorem dotX_holds_m {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)} (D : DigitFacts ly L R) {P : Set (ℕ → ℂ)}
    (hP : P ⊆ PD n) (x0 : XM) (f0 : (ℕ → ℂ) → ℂ) (h0 : HoldsX L P x0 f0) (row v : List CM) (m : ℕ)
    (hrow : row.length = m) (hv : v.length = m) (fr fv : ℕ → (ℕ → ℂ) → ℂ)
    (hr : ∀ j < m, Holds L P (row.getD j zero) (fr j)) (hvv : ∀ j < m, Holds L P (v.getD j zero) (fv j)) :
    HoldsX L P (dotX x0 row v) (fun b => f0 b + ∑ j ∈ range m, fr j b * fv j b) := by
  have h := dotX_holds D hP row v fr fv (fun j h1 _ => hr j (hrow ▸ h1)) (fun j h1 _ => hvv j (hrow ▸ h1)) x0 f0 h0
  refine holdsX_congr h (fun b => ?_)
  rw [hrow, hv, Nat.min_self]

/-- S6 for exact accumulators: `sup |f| ≤ xhi / 2 ^ SC` -/
theorem xhi_spec {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)} (D : DigitFacts ly L R) {P : Set (ℕ → ℂ)}
    (hP : P ⊆ PD n) {X : XM} {f : (ℕ → ℂ) → ℂ} (hX : HoldsX L P X f) (hok : (xhi ly X).2 = true) :
    ∀ b ∈ P, ‖f b‖ ≤ ((xhi ly X).1 : ℝ) / 2 ^ L.SC := by
  obtain ⟨cr, ci, hr, hi', hlr, hli, he⟩ := hX
  have hlt : X.L < 2 ^ (L.s - 1) := by
    have h := hok
    simp only [xhi, Nat.blt_eq, D.hHALF] at h
    exact h
  have hs1 : 1 ≤ L.s := by have := D.hSCs; omega
  have hlt' : (X.L : ℤ) < 2 ^ (L.s - 1) := by exact_mod_cast hlt
  obtain ⟨dR1, dR2⟩ := digits_of_sum hs1 (lt_of_le_of_lt hlr hlt')
  obtain ⟨dI1, dI2⟩ := digits_of_sum hs1 (lt_of_le_of_lt hli hlt')
  obtain ⟨-, kR, drR⟩ := D.part_spec cr dR1 dR2
  obtain ⟨-, kI, drI⟩ := D.part_spec ci dI1 dI2
  have hKG := sub_Gbox D.hK
  have hsR : ∑ g ∈ L.K, (cr g).natAbs + ∑ g ∈ Gbox L.Dv \ L.K, (cr g).natAbs = ∑ g ∈ Gbox L.Dv, (cr g).natAbs := by
    rw [add_comm]
    exact Finset.sum_sdiff hKG
  have hsI : ∑ g ∈ L.K, (ci g).natAbs + ∑ g ∈ Gbox L.Dv \ L.K, (ci g).natAbs = ∑ g ∈ Gbox L.Dv, (ci g).natAbs := by
    rw [add_comm]
    exact Finset.sum_sdiff hKG
  have hval : (xhi ly X).1 = cdivN (l1G (Gbox L.Dv) cr ci + X.e) L.SC := by
    show cdivN ((part ly X.re).ks + (part ly X.re).drop + ((part ly X.im).ks + (part ly X.im).drop) + X.e) ly.SC = _
    rw [hr, hi', kR, drR, kI, drI, hsR, hsI, D.hSC]
    unfold l1G
    rw [Finset.sum_add_distrib]
  intro b hb
  have h1 := pval_norm_le (2 * L.SC) (Gbox L.Dv) cr ci (hP hb)
  have h2 := he b hb
  have hc := cdivN_real (l1G (Gbox L.Dv) cr ci + X.e) L.SC
  rw [hval]
  calc ‖f b‖ ≤ ‖pval (2 * L.SC) (Gbox L.Dv) cr ci b‖ + ‖f b - pval (2 * L.SC) (Gbox L.Dv) cr ci b‖ :=
        norm_le_insert' _ _
    _ ≤ (l1G (Gbox L.Dv) cr ci : ℝ) / 2 ^ (2 * L.SC) + (X.e : ℝ) / 2 ^ (2 * L.SC) := add_le_add h1 h2
    _ = ((l1G (Gbox L.Dv) cr ci + X.e : ℕ) : ℝ) / 2 ^ L.SC / 2 ^ L.SC := by
        rw [two_mul, pow_add]
        push_cast
        field_simp
    _ ≤ (cdivN (l1G (Gbox L.Dv) cr ci + X.e) L.SC : ℝ) / 2 ^ L.SC := by gcongr

/-! ## The fused row check -/

/-- the checker's bound of `B_ij` -/
def bX (ly : Lay) (Jt : List (List CM)) (Yi : List CM) (i j : ℕ) : ℕ × Bool :=
  xhi ly (dotX (xdel ly i j) Yi (colOf Jt j))

theorem rowCheckF_spec (ly : Lay) (Fc : List CM) (Jt : List (List CM)) (rad : List ℕ) (Yi : List CM) (i : ℕ)
    (h : rowCheckF ly Fc Jt rad Yi i = true) :
    (xhi ly (dotX xzero Yi Fc)).2 = true ∧ (∀ j < rad.length, (bX ly Jt Yi i j).2 = true) ∧
      (xhi ly (dotX xzero Yi Fc)).1 * ly.ONE + ∑ j ∈ range rad.length, (bX ly Jt Yi i j).1 * rad.getD j 0 <
        rad.getD i 0 * ly.ONE := by
  have key := rangeFold_spec (fun j => Nat.mul (bX ly Jt Yi i j).1 (rad.getD j 0)) (fun j => (bX ly Jt Yi i j).2)
    rad.length
  have h' : (and (xhi ly (dotX xzero Yi Fc)).2
      (and ((List.range rad.length).foldl (fun (acc : ℕ × Bool) j =>
          (Nat.add acc.1 ((fun j => Nat.mul (bX ly Jt Yi i j).1 (rad.getD j 0)) j),
            and acc.2 ((fun j => (bX ly Jt Yi i j).2) j))) (0, true)).2
        (Nat.blt (Nat.add (Nat.mul (xhi ly (dotX xzero Yi Fc)).1 ly.ONE)
          ((List.range rad.length).foldl (fun (acc : ℕ × Bool) j =>
            (Nat.add acc.1 ((fun j => Nat.mul (bX ly Jt Yi i j).1 (rad.getD j 0)) j),
              and acc.2 ((fun j => (bX ly Jt Yi i j).2) j))) (0, true)).1)
          (Nat.mul (rad.getD i 0) ly.ONE)))) = true := h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h'
  obtain ⟨h1, h3, h4⟩ := h'
  refine ⟨h1, fun j hj => key.2 h3 j hj, ?_⟩
  rw [key.1] at h4
  exact h4

/-- the Krawczyk inequality of one fused row, in real units -/
theorem rowCheckF_real {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)} (D : DigitFacts ly L R)
    (Fc : List CM) (Jt : List (List CM)) (rad : List ℕ) (Yi : List CM) (i m : ℕ) (hrad : rad.length = m)
    (h : rowCheckF ly Fc Jt rad Yi i = true) :
    ((xhi ly (dotX xzero Yi Fc)).1 : ℝ) / 2 ^ L.SC +
        ∑ j : Fin m, ((bX ly Jt Yi i j).1 : ℝ) / 2 ^ L.SC * ((rad.getD j 0 : ℝ) / 2 ^ L.SC) <
      (rad.getD i 0 : ℝ) / 2 ^ L.SC := by
  obtain ⟨-, -, h4⟩ := rowCheckF_spec ly Fc Jt rad Yi i h
  rw [hrad, D.hONE] at h4
  exact kraw_arith L.SC m (xhi ly (dotX xzero Yi Fc)).1 (rad.getD i 0) (fun j => (bX ly Jt Yi i j).1)
    (fun j => rad.getD j 0) h4

/-- the bound `rho` of one fused row: S7 on the function program at the centre polynomials -/
theorem rho_allF (hEval : EvalPSoundSpec) {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)} (D : DigitFacts ly L R)
    {P : Set (ℕ → ℂ)} (hP : P ⊆ PD n) (Fp : List Node) (Fo : List ℕ) (m : ℕ) (cen pins seeds : List CM)
    (pinsF : (ℕ → ℂ) → List ℂ) (hWF : ProgWF n Fp)
    (hpins : ∀ k, Holds L P (pins.getD k zero) (fun b => (pinsF b).getD k 0))
    (hFo : Fo.length = m) (hcenlen : cen.length = m) (cf : ℕ → (ℕ → ℂ) → ℂ)
    (hcf : ∀ j, Holds L P (cen.getD j zero) (cf j))
    (hseedH : ∀ r, ∃ ρ : (ℕ → ℂ) → ℂ, Holds L P (seeds.getD r zero) ρ)
    (hrF : (evalP ly Fp cen pins seeds).2 = true) (Fc : List CM)
    (hFc : Fc = Fo.map (nodeAt (evalP ly Fp cen pins seeds).1))
    (Yi : List CM) (hYi : Yi.length = m) (fy : ℕ → (ℕ → ℂ) → ℂ) (hy : ∀ k, Holds L P (Yi.getD k zero) (fy k))
    (hg : (xhi ly (dotX xzero Yi Fc)).2 = true) (b : ℕ → ℂ) (hb : b ∈ P) :
    ‖∑ j : Fin m, fy j b * sysF L.SC Fp Fo pinsF b (List.ofFn (fun j : Fin m => cf j b)) j‖ ≤
      ((xhi ly (dotX xzero Yi Fc)).1 : ℝ) / 2 ^ L.SC := by
  subst hFc
  have hcenF := holds_getD_ofFn (L := L) (P := P) m cen hcenlen (fun b (j : Fin m) => cf j b) (fun j => hcf j)
  obtain ⟨hFmod, -⟩ := hEval D hP Fp hWF cen pins seeds (fun b => List.ofFn (fun j : Fin m => cf j b)) pinsF
    hcenF hpins hseedH hrF
  have hX := dotX_holds_m D hP xzero (fun _ => 0) (holdsX_zero L P) Yi (Fo.map (nodeAt (evalP ly Fp cen pins seeds).1))
    m hYi (by rw [List.length_map]; exact hFo) fy
    (fun j b => sysF L.SC Fp Fo pinsF b (List.ofFn (fun j : Fin m => cf j b)) j) (fun j _ => hy j)
    (fun j hj => by
      rw [getD_map_nodeAt _ _ (by rw [hFo]; exact hj)]
      exact hFmod _)
  have h : ‖(0 : ℂ) + ∑ j ∈ range m, fy j b * sysF L.SC Fp Fo pinsF b (List.ofFn (fun j : Fin m => cf j b)) j‖ ≤
      ((xhi ly (dotX xzero Yi (Fo.map (nodeAt (evalP ly Fp cen pins seeds).1)))).1 : ℝ) / 2 ^ L.SC :=
    xhi_spec D hP hX hg b hb
  rw [zero_add] at h
  rw [Fin.sum_univ_eq_sum_range (fun j => fy j b * sysF L.SC Fp Fo pinsF b (List.ofFn (fun j : Fin m => cf j b)) j) m]
  exact h

/-- the entry `B i j` of the fused Jacobian enclosure, at a base point `b0` and a fibre point `z0` of the tube -/
theorem jac_allF (hEval : EvalPSoundSpec) {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)} (D : DigitFacts ly L R)
    {P : Set (ℕ → ℂ)} (hP : P ⊆ PD n) (Jp : List Node) (Jo : List (List ℕ)) (m : ℕ) (cen : List CM)
    (rad : List ℕ) (pins seeds : List CM) (pinsF : (ℕ → ℂ) → List ℂ) (hWFJ : ProgWF n Jp)
    (hpins : ∀ k, Holds L P (pins.getD k zero) (fun b => (pinsF b).getD k 0))
    (hJo : Jo.length = m) (hrad : rad.length = m) (hcenlen : cen.length = m) (hJorow : ∀ r ∈ Jo, r.length = m)
    (cf : ℕ → (ℕ → ℂ) → ℂ) (hcf : ∀ j, Holds L P (cen.getD j zero) (cf j))
    (hseedH : ∀ r, ∃ ρ : (ℕ → ℂ) → ℂ, Holds L P (seeds.getD r zero) ρ)
    (hrJ : (evalP ly Jp (List.zipWith adde cen rad) pins seeds).2 = true) (Jt : List (List CM))
    (hJt : Jt = Jo.map (fun row => row.map (nodeAt (evalP ly Jp (List.zipWith adde cen rad) pins seeds).1)))
    (b0 : ℕ → ℂ) (hb0 : b0 ∈ P) (z0 : Fin m → ℂ)
    (hz0 : ∀ j : Fin m, ‖z0 j - cf j b0‖ ≤ (rad.getD j 0 : ℝ) / 2 ^ L.SC)
    (Yi : List CM) (hYi : Yi.length = m) (fy : ℕ → (ℕ → ℂ) → ℂ) (hy : ∀ k, Holds L P (Yi.getD k zero) (fy k))
    (i j : Fin m) (hg : (bX ly Jt Yi i j).2 = true) :
    ‖(if (i : ℕ) = (j : ℕ) then (1 : ℂ) else 0) -
        ∑ k : Fin m, fy k b0 * semAt L.SC b0 (List.ofFn z0) (pinsF b0) Jp ((Jo.getD k []).getD j 0)‖ ≤
      ((bX ly Jt Yi i j).1 : ℝ) / 2 ^ L.SC := by
  obtain ⟨-, g, hgH, hgv⟩ := evalJ_tube hEval D hP Jp m cen rad pins seeds pinsF hWFJ hpins hrad hcenlen cf hcf
    hseedH hrJ b0 hb0 z0 hz0
  have hJtlen : Jt.length = m := by rw [hJt, List.length_map]; exact hJo
  have hcol : ∀ k < m, Holds L P ((colOf Jt j).getD k zero) (g ((Jo.getD k []).getD j 0)) := by
    intro k hk
    have hk' : k < Jo.length := by rw [hJo]; exact hk
    have hrowlen : (Jo.getD k []).length = m := by
      rw [List.getD_eq_getElem _ _ hk']
      exact hJorow _ (List.getElem_mem hk')
    rw [hJt, colOf_getD _ Jo hk' (by rw [hrowlen]; exact j.isLt)]
    exact hgH _
  have hX := dotX_holds_m D hP (xdel ly i j) _ (holdsX_del D P i j) Yi (colOf Jt j) m hYi
    (by rw [colOf_length]; exact hJtlen) fy (fun k => g ((Jo.getD k []).getD j 0)) (fun k _ => hy k) hcol
  have h : ‖(if (i : ℕ) = (j : ℕ) then (-1 : ℂ) else 0) +
      ∑ k ∈ range m, fy k b0 * g ((Jo.getD k []).getD j 0) b0‖ ≤ ((bX ly Jt Yi i j).1 : ℝ) / 2 ^ L.SC :=
    xhi_spec D hP hX hg b0 hb0
  have e : ∑ k : Fin m, fy k b0 * semAt L.SC b0 (List.ofFn z0) (pinsF b0) Jp ((Jo.getD k []).getD j 0) =
      ∑ k ∈ range m, fy k b0 * g ((Jo.getD k []).getD j 0) b0 := by
    rw [Fin.sum_univ_eq_sum_range
      (fun k => fy k b0 * semAt L.SC b0 (List.ofFn z0) (pinsF b0) Jp ((Jo.getD k []).getD j 0)) m]
    exact Finset.sum_congr rfl (fun k _ => by rw [hgv])
  rw [e]
  have e2 : (if (i : ℕ) = (j : ℕ) then (1 : ℂ) else 0) - ∑ k ∈ range m, fy k b0 * g ((Jo.getD k []).getD j 0) b0 =
      -((if (i : ℕ) = (j : ℕ) then (-1 : ℂ) else 0) + ∑ k ∈ range m, fy k b0 * g ((Jo.getD k []).getD j 0) b0) := by
    split_ifs <;> ring
  rw [e2, norm_neg]
  exact h

/-! ## The tube theorem with fused rows -/

theorem tube_innerF (hEval : EvalPSoundSpec) {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)} (D : DigitFacts ly L R)
    {P : Set (ℕ → ℂ)} (hP : P ⊆ PD n) (Fp : List Node) (Fo : List ℕ) (Jp : List Node) (Jo : List (List ℕ)) (m : ℕ)
    (cen : List CM) (rad : List ℕ) (Yr : ℕ → List CM) (pins seeds : List CM) (pinsF : (ℕ → ℂ) → List ℂ)
    (hWF : ProgWF n Fp) (hWFJ : ProgWF n Jp)
    (hpins : ∀ k, Holds L P (pins.getD k zero) (fun b => (pinsF b).getD k 0))
    (hFo : Fo.length = m) (hJo : Jo.length = m) (hrad : rad.length = m) (hcenlen : cen.length = m)
    (hJorow : ∀ r ∈ Jo, r.length = m) (hradpos : ∀ r ∈ rad, 0 < r)
    (cf : ℕ → (ℕ → ℂ) → ℂ) (hcf : ∀ j, Holds L P (cen.getD j zero) (cf j))
    (hseedH : ∀ r, ∃ ρ : (ℕ → ℂ) → ℂ, Holds L P (seeds.getD r zero) ρ)
    (yf : ℕ → ℕ → (ℕ → ℂ) → ℂ) (hYlen : ∀ i < m, (Yr i).length = m)
    (hyf : ∀ i j, Holds L P ((Yr i).getD j zero) (yf i j))
    (hrF : (evalP ly Fp cen pins seeds).2 = true)
    (hrJ : (evalP ly Jp (List.zipWith adde cen rad) pins seeds).2 = true)
    (Fc : List CM) (hFc : Fc = Fo.map (nodeAt (evalP ly Fp cen pins seeds).1)) (Jt : List (List CM))
    (hJt : Jt = Jo.map (fun row => row.map (nodeAt (evalP ly Jp (List.zipWith adde cen rad) pins seeds).1)))
    (hrows : ∀ i < m, rowCheckF ly Fc Jt rad (Yr i) i = true)
    (hJac : ∀ b ∈ P, ∀ z : Fin m → ℂ, RcpNZ L.SC b (List.ofFn z) (pinsF b) Jp → ∀ i : Fin m,
      HasFDerivAt (fun z' : Fin m → ℂ => semAt L.SC b (List.ofFn z') (pinsF b) Fp (Fo.getD i 0))
        (∑ j : Fin m, semAt L.SC b (List.ofFn z) (pinsF b) Jp ((Jo.getD i []).getD j 0) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j) z) :
    TubeZero L.SC P (sysF L.SC Fp Fo pinsF) m (fun b => List.ofFn (fun j : Fin m => cf j b)) rad := by
  refine kraw_lists (m := m) (P := P) (sysF L.SC Fp Fo pinsF) (fun b j => cf j b)
    (fun j => (rad.getD j 0 : ℝ) / 2 ^ L.SC)
    (fun i => ((xhi ly (dotX xzero (Yr i) Fc)).1 : ℝ) / 2 ^ L.SC) (fun b i j => yf i j b)
    (fun b z i j => semAt L.SC b (List.ofFn z) (pinsF b) Jp ((Jo.getD i []).getD j 0))
    (fun i j => ((bX ly Jt (Yr i) i j).1 : ℝ) / 2 ^ L.SC)
    (fun i => rad_pos L.SC rad m hrad hradpos i) ?_ ?_ ?_ ?_
  · intro b hb z hz i
    exact hJac b hb z (evalJ_tube hEval D hP Jp m cen rad pins seeds pinsF hWFJ hpins hrad hcenlen cf hcf hseedH
      hrJ b hb z (fun j => hz j)).1 i
  · intro b hb z hz i j
    obtain ⟨-, h3, -⟩ := rowCheckF_spec ly Fc Jt rad (Yr i) i (hrows i i.isLt)
    exact jac_allF hEval D hP Jp Jo m cen rad pins seeds pinsF hWFJ hpins hJo hrad hcenlen hJorow
      cf hcf hseedH hrJ Jt hJt b hb z (fun j => hz j) (Yr i) (hYlen i i.isLt) (yf i) (hyf i) i j
      (h3 j (by rw [hrad]; exact j.isLt))
  · intro b hb i
    obtain ⟨hg, -, -⟩ := rowCheckF_spec ly Fc Jt rad (Yr i) i (hrows i i.isLt)
    exact rho_allF hEval D hP Fp Fo m cen pins seeds pinsF hWF hpins hFo hcenlen cf hcf hseedH hrF
      Fc hFc (Yr i) (hYlen i i.isLt) (yf i) (hyf i) hg b hb
  · intro i
    exact rowCheckF_real D Fc Jt rad (Yr i) i m hrad (hrows i i.isLt)

theorem tubeCheckF_iff (ly : Lay) (Fp : List Node) (Fo : List ℕ) (Jp : List Node) (Jo : List (List ℕ))
    (cenD : List (Int × Int)) (rad : List ℕ) (YD : List (List (Int × Int))) (pins : List CM)
    (seedD : List (Int × Int)) :
    tubeCheckF ly Fp Fo Jp Jo cenD rad YD pins seedD = true ↔
      shapeOK cenD.length Fo Jo rad YD = true ∧ (mkAll ly cenD).2 = true ∧ (mkAll ly seedD).2 = true ∧
      (∀ r ∈ YD, (mkAll ly r).2 = true) ∧
      (evalP ly Fp (mkAll ly cenD).1 pins (mkAll ly seedD).1).2 = true ∧
      (evalP ly Jp (List.zipWith adde (mkAll ly cenD).1 rad) pins (mkAll ly seedD).1).2 = true ∧
      ∀ i < cenD.length, rowCheckF ly (Fo.map (nodeAt (evalP ly Fp (mkAll ly cenD).1 pins (mkAll ly seedD).1).1))
        (Jo.map (fun row => row.map (nodeAt (evalP ly Jp (List.zipWith adde (mkAll ly cenD).1 rad) pins
          (mkAll ly seedD).1).1))) rad (mkAll ly (YD.getD i [])).1 i = true := by
  simp only [tubeCheckF, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, getD_map_mkAll]

/-- The fused tube theorem for any Jacobian program `(Jp, Jo)` whose entries are the fibre partial derivatives of the
outputs of `Fp` wherever the reciprocals of `Jp` are defined. -/
theorem tube_coreF (hMk : HoldsMkSpec) (hEval : EvalPSoundSpec) {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)}
    (D : DigitFacts ly L R) {P : Set (ℕ → ℂ)} (hP : P ⊆ PD n)
    (Fp : List Node) (Fo : List ℕ) (Jp : List Node) (Jo : List (List ℕ)) (cenD : List (Int × Int)) (rad : List ℕ)
    (YD : List (List (Int × Int))) (pins : List CM) (seedD : List (Int × Int)) (pinsF : (ℕ → ℂ) → List ℂ)
    (hWF : ProgWF n Fp) (hWFJ : ProgWF n Jp)
    (hpins : ∀ k, Holds L P (pins.getD k zero) (fun b => (pinsF b).getD k 0))
    (hJac : ∀ b ∈ P, ∀ z : Fin cenD.length → ℂ, RcpNZ L.SC b (List.ofFn z) (pinsF b) Jp →
      ∀ i : Fin cenD.length,
      HasFDerivAt (fun z' : Fin cenD.length → ℂ => semAt L.SC b (List.ofFn z') (pinsF b) Fp (Fo.getD i 0))
        (∑ j : Fin cenD.length, semAt L.SC b (List.ofFn z) (pinsF b) Jp ((Jo.getD i []).getD j 0) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin cenD.length => ℂ) j) z)
    (hchk : tubeCheckF ly Fp Fo Jp Jo cenD rad YD pins seedD = true) :
    ∃ cenF : (ℕ → ℂ) → List ℂ,
      (∀ j, Holds L P ((mkAll ly cenD).1.getD j zero) (fun b => (cenF b).getD j 0)) ∧
      TubeZero L.SC P (sysF L.SC Fp Fo pinsF) cenD.length cenF rad := by
  obtain ⟨hshape, hcen, hseeds, hYok, hrF, hrJ, hrows⟩ :=
    (tubeCheckF_iff ly Fp Fo Jp Jo cenD rad YD pins seedD).mp hchk
  obtain ⟨-, hFo, hJo, hrad, hYD, hJorow, hYDrow, hradpos⟩ := (shapeOK_iff _ Fo Jo rad YD).mp hshape
  choose cf hcf using mkAll_holds hMk D P cenD hcen
  have hseedH := mkAll_holds hMk D P seedD hseeds
  choose yf hyf using fun i => mkAll_holds hMk D P (YD.getD i []) (mkAll_ok_getD ly YD hYok i)
  have hcenlen := mkAll_length ly cenD
  have hYlen : ∀ i < cenD.length, (mkAll ly (YD.getD i [])).1.length = cenD.length := by
    intro i hi
    have hi' : i < YD.length := by rw [hYD]; exact hi
    rw [mkAll_length, List.getD_eq_getElem _ _ hi']
    exact hYDrow _ (List.getElem_mem hi')
  refine ⟨fun b => List.ofFn (fun j : Fin cenD.length => cf j b), ?_, ?_⟩
  · exact holds_getD_ofFn cenD.length (mkAll ly cenD).1 hcenlen (fun b (j : Fin cenD.length) => cf j b)
      (fun j => hcf j)
  · exact tube_innerF hEval D hP Fp Fo Jp Jo cenD.length (mkAll ly cenD).1 rad
      (fun i => (mkAll ly (YD.getD i [])).1) pins (mkAll ly seedD).1 pinsF hWF hWFJ hpins hFo hJo hrad hcenlen
      hJorow hradpos cf hcf hseedH yf hYlen hyf hrF hrJ _ rfl _ rfl hrows hJac

/-- T1 target with the fused rows: `TubeSoundOKSpec` with `tubeCheckF` -/
def TubeSoundOKSpecF : Prop :=
  ∀ {n : ℕ} {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)}, DigitFacts ly L R →
    ∀ {P : Set (ℕ → ℂ)}, P ⊆ PD n →
    ∀ (Fp : List Node) (Fo : List ℕ) (cenD : List (Int × Int)) (rad : List ℕ) (YD : List (List (Int × Int)))
      (pins : List CM) (seedD : List (Int × Int)) (pinsF : (ℕ → ℂ) → List ℂ),
      ProgWF n Fp → (∀ k ∈ Fo, k < Fp.length) →
      (∀ k, Holds L P (pins.getD k zero) (fun b => (pinsF b).getD k 0)) →
      tubeCheckF ly Fp Fo (diffP (Int.ofNat ly.ONE) cenD.length Fp).1
        (jacOut (diffP (Int.ofNat ly.ONE) cenD.length Fp).2 Fo cenD.length) cenD rad YD pins seedD = true →
      ∃ cenF : (ℕ → ℂ) → List ℂ,
        (∀ j, Holds L P ((mkAll ly cenD).1.getD j zero) (fun b => (cenF b).getD j 0)) ∧
        TubeZero L.SC P (sysF L.SC Fp Fo pinsF) cenD.length cenF rad

/-- **T1 with fused rows.** A passing `tubeCheckF` on a function program and the `diffP` Jacobian program of the
function program gives, at every base point of `P`, exactly one zero of the fibre system in the closed tube of radii
`rad / 2 ^ SC` around the centre polynomials. -/
theorem tube_soundF (hMk : HoldsMkSpec) (hEval : EvalPSoundSpec) (hDiff : DiffPSoundSpec) (hDRcp : DiffPRcpSpec) :
    TubeSoundOKSpecF := by
  intro n ly L R D P hP Fp Fo cenD rad YD pins seedD pinsF hWF hFoR hpins hchk
  have hFo : Fo.length = cenD.length :=
    ((shapeOK_iff _ Fo _ rad YD).mp ((tubeCheckF_iff ly Fp Fo _ _ cenD rad YD pins seedD).mp hchk).1).2.1
  have hone : ((Int.ofNat ly.ONE : ℤ) : ℂ) = 2 ^ L.SC := by
    rw [Int.ofNat_eq_natCast, D.hONE]
    norm_num
  refine tube_coreF hMk hEval D hP Fp Fo _ _ cenD rad YD pins seedD pinsF hWF (diffPWFSpec _ _ _ _ hWF) hpins ?_ hchk
  intro b hb z hnz i
  have hk : Fo.getD i 0 < Fp.length := by
    have hi' : (i : ℕ) < Fo.length := by rw [hFo]; exact i.isLt
    rw [List.getD_eq_getElem _ _ hi']
    exact hFoR _ (List.getElem_mem hi')
  have h := (hDiff L.SC (Int.ofNat ly.ONE) hone cenD.length Fp b (pinsF b) z
    (hDRcp _ _ _ _ _ _ _ hnz) _ hk).2
  have e : ∀ j : Fin cenD.length,
      ((jacOut (diffP (Int.ofNat ly.ONE) cenD.length Fp).2 Fo cenD.length).getD i []).getD j 0 =
        (((diffP (Int.ofNat ly.ONE) cenD.length Fp).2.getD (Fo.getD i 0) ⟨1, []⟩).d.getD j none).getD 1 :=
    fun j => jacOut_getD _ Fo _ (by rw [hFo]; exact i.isLt) j.isLt
  simp only [e]
  exact h

/-- **T1 with fused rows, closed.** Every hypothesis of `tube_soundF` discharged. -/
theorem tubeSoundOKF : TubeSoundOKSpecF :=
  tube_soundF holdsMkSpec evalPSoundSpec_closed diffPSound diffPRcp

/-- a fused v2 leaf gives a unique zero in the tube of the leaf -/
theorem tube_of_leafF {ly : Lay} {L : SL n} {R : Finset (Fin n → ℕ)} (D : DigitFacts ly L R) {P : Set (ℕ → ℂ)}
    (hP : P ⊆ PD n) (Fp : List Node) (Fo : List ℕ) (cenD : List (Int × Int)) (rad : List ℕ)
    (YD : List (List (Int × Int))) (pins : List CM) (pinsF : (ℕ → ℂ) → List ℂ) (hwf : progWFb n Fp = true)
    (hin : outsInb Fo Fp = true) (hpins : ∀ k, Holds L P (pins.getD k zero) (fun b => (pinsF b).getD k 0))
    (hleaf : tubeCheckF ly Fp Fo (diffP (Int.ofNat ly.ONE) cenD.length Fp).1
      (jacOut (diffP (Int.ofNat ly.ONE) cenD.length Fp).2 Fo cenD.length) cenD rad YD pins [] = true) :
    ∃ cenF : (ℕ → ℂ) → List ℂ,
      (∀ j, Holds L P ((mkAll ly cenD).1.getD j zero) (fun b => (cenF b).getD j 0)) ∧
      TubeZero L.SC P (sysF L.SC Fp Fo pinsF) cenD.length cenF rad :=
  tubeSoundOKF D hP Fp Fo cenD rad YD pins [] pinsF (progWF_of_b hwf) (outsIn_of_b hin) hpins hleaf

end PTM

#print axioms PTM.tubeSoundOKF
#print axioms PTM.tube_of_leafF

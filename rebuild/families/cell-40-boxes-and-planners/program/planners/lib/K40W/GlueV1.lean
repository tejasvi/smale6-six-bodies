import K40W.CubCstV2

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40W.GlueV1` (k40Leaf1, 2026-12-23): the evaluation `ev1` of k40Tm4 in the driver, cubic chart, test T1

* `cnt1`: count 1 of a register from its window; `nk_point1`: the register of the unknown on a dyadic square with count 1;
* `lamW`: the three approximations in a state word; `evw M`: `PT.T1b.ev1` on dyadic squares with the record `M` of a mass box;
* **`evC_ev1`**: `EvC` (`K40W.CubOrdV1`) for `evw M` at every point where `M` satisfies `CubOk`;
* `NoUS`: no datum in a list of nodes WITH states; `noUS_nil`, **`noUS_step`** (run of `K40W.AutoV2`), `noUQ_of_noUS` (start: the whole square, no state).
-/

namespace K40W

open K40F K40COV PT PT.L35 K40W.Flt

/-! ## 1. nodes -/

/-- a register whose bounds are inside the window has count 1 -/
theorem cnt1 {μ : ℕ → ℂ} {j q a b M : ℕ} {z : ℂ} (r : Rg L35.y μ j q a b M z) (hj : j ≤ 2 ^ 16) (w : Nat.land M WM = 0) (ha : a < 2 * NN0) (hb : b < 2 * NN0) : Rg L35.y μ 1 q a b M z := by
  obtain ⟨⟨f, g, m, s0, s1, s2, s3, s4, s5, s6⟩, -, -⟩ := r
  have w1 := win_eq (W := L35.y.W) (n := L35.y.D + 2) lc.hk lc.hWM (m := m) (fun d hd => (s4 d hd).trans_le (juF hj)) (by rw [← s3]; exact w)
  refine ⟨⟨f, g, m, s0, s1, s2, s3, fun d hd => ?_, s5, s6⟩, by rw [one_mul, yN]; exact ha, by rw [one_mul, yN]; exact hb⟩
  have h1 := w1 d hd
  calc m d < 2 ^ L35.y.k := h1
    _ ≤ 1 * 2 ^ L35.y.u := by rw [yk, yu, one_mul]; exact Nat.pow_le_pow_right (by norm_num) (by norm_num)

/-- **a point of a square**, count 1 -/
theorem nk_point1 {t1 t2 t3 : ℝ} (h1 : |t1| ≤ 1) (h2 : |t2| ≤ 1) (h3 : |t3| ≤ 1) {n : Nk} {u : ℂ} (hu : regK n u) (hk : n.k ≤ 30) (w : Nat.land (kM n) WM = 0) :
    ∃ ζ : ℂ, ‖ζ‖ ≤ 1 ∧ Rg L35.y (L35.mu t1 t2 t3 ζ) 1 30 (kA n) (kB n) (kM n) u := by
  obtain ⟨ζ, hζ, r⟩ := nk_point h1 h2 h3 hu hk
  have c1 := kc_lt hk hu.1
  have c2 := kc_lt hk hu.2.1
  have hr : kr n.k * 2 ^ 3440 < 2 ^ 3504 := by
    have h0 : kr n.k < 2 ^ 64 := by
      unfold kr rOf
      obtain ⟨q, hq⟩ : ∃ q, q = 2 ^ (30 - n.k) := ⟨_, rfl⟩
      have h0 : q ≤ 1073741824 := by
        have h00 : 2 ^ (30 - n.k) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le 30 n.k)
        rw [hq]; exact h00.trans (by norm_num)
      rw [← hq]
      have : q * 92682 / 65536 + 1 < 2147483648 := by omega
      exact this.trans (by norm_num)
    calc kr n.k * 2 ^ 3440 < 2 ^ 64 * 2 ^ 3440 := Nat.mul_lt_mul_of_pos_right h0 (Nat.two_pow_pos _)
      _ = 2 ^ 3504 := by rw [← pow_add]
  have hN : 2 ^ 3504 + 2 ^ 31 < NN0 := by decide +kernel
  have e31 : (2 : ℕ) ^ 31 = 2147483648 := by norm_num
  refine ⟨ζ, hζ, cnt1 r (by norm_num) w ?_ ?_⟩
  · unfold kA
    generalize kr n.k * 2 ^ 3440 = a at hr ⊢
    generalize kc n.k n.X = b at c1 ⊢
    generalize (2 : ℕ) ^ 3504 = e at hr hN
    omega
  · unfold kB
    generalize kc n.k n.Y = b at c2 ⊢
    generalize (2 : ℕ) ^ 3504 = e at hN
    omega

/-! ## 2. the evaluation -/

/-- the three approximations in a state word -/
noncomputable def lamW (l : ℕ) : Lam := ⟨lamS l 0, lamS l 1, lamS l 2⟩

/-- **the evaluation of k40Tm4 on dyadic squares** with the record of a mass box -/
def evw (M : T1b.MB1) (n : Nk) (o : Option ℕ) : Option (ℕ × ℕ) :=
  onlyIf (Nat.ble n.k (nat_lit 30)) (fnat (kM n) fun um => onlyIf (Nat.beq (Nat.land um WM) (nat_lit 0)) (fnat (kA n) fun ua => fnat (kB n) fun ub => T1b.ev1 ⟨M, ua, ub, um, o.getD 0⟩))

theorem root_rho {lam d : ℂ} (h : ‖lam ^ 2 * d - 1‖ ≤ 3 / 4) : RootOf lam d (T1b.rho lam d) := by
  obtain ⟨η, hη⟩ : ∃ η, η = lam ^ 2 * d - 1 := ⟨_, rfl⟩
  have e1 : lam ^ 2 * d = 1 + η := by rw [hη]; ring
  rw [← hη] at h
  have h1 : 1 + η ≠ 0 := one_add_ne (lt_of_le_of_lt h (by norm_num))
  have r := rootOf_of (r' := ih η ^ 3) e1 h (by
    calc (1 + η) ^ 3 * (ih η ^ 3) ^ 2 = (ih η ^ 2 * (1 + η)) ^ 3 := by ring
      _ = 1 := by rw [ih_sq h1, one_pow]) (ih3_re_pos h)
  have e2 : T1b.rho lam d = lam ^ 3 * ih η ^ 3 := by unfold T1b.rho; rw [← hη, mul_pow]
  rw [e2]; exact r

section Cx

variable {c : Fin 6} {x y s : ℝ} {b2 b3 : Bool} {A2 A3 w2 w3 L α1 α2 α3 : ℂ}

/-- **`ev1` with the record of a mass box satisfies the conditions of the driver** at a point `(t1, t2, t3)` of the box at which `M` is right for every `ζ` -/
theorem evC_ev1 {M : T1b.MB1} {q : ℂ} (hq : q ≠ 0) {t1 t2 t3 : ℝ} (h1 : |t1| ≤ 1) (h2 : |t2| ≤ 1) (h3 : |t3| ≤ 1) (hM : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → CubOk c M q (L35.mu t1 t2 t3 ζ) A2 A3 w2 w3 α1 α2 α3)
    (hL : L ^ 3 * wJ c w2 w3 = -wP c w2 w3) (hLc : ‖L - ((((M.lc1 : ℤ) - 8192 : ℤ) : ℂ) + (((M.lc2 : ℤ) - 8192 : ℤ) : ℂ) * Complex.I) / 2 ^ 10‖ ≤ ‖L‖ / 16) :
    EvC (evw M) cpW c x y s b2 b3 A2 A3 w2 w3 L α1 α2 α3 lamW := by
  refine ⟨fun l l' h => (cpW_ok h).1, fun l l' h => (cpW_ok h).2.1, fun l l' h => (cpW_ok h).2.2, fun n o l k he u κ r hu hR σ hσ => ?_⟩
  unfold evw at he
  obtain ⟨c1, he⟩ := onlyIf_ok he
  rw [fnat_eq] at he
  obtain ⟨c2, he⟩ := onlyIf_ok he
  rw [fnat_eq, fnat_eq] at he
  obtain ⟨ζ, hζ, ru⟩ := nk_point1 h1 h2 h3 hu (Nat.le_of_ble_eq_true c1) (Nat.eq_of_beq_eq_true c2)
  obtain ⟨iB, nJ, nP, hk⟩ := hM ζ hζ
  have eG0 : -wP c w2 w3 * (wJ c w2 w3)⁻¹ = L ^ 3 := by rw [← hL]; field_simp
  have eG1 : -wQ c w2 w3 * (wJ c w2 w3)⁻¹ = L ^ 3 * κ := by
    rw [← hR.hκ, neg_mul_eq_neg_mul, ← hL]; field_simp
  obtain ⟨n1, n2, n3, d0, d1, d2, d3⟩ := T1b.ev1_sound he h1 h2 h3 hζ iB ru eG0 eG1 hLc (hk κ hR.hκ) hR.u_le hR.v_le hR.g_re hR.hr hR.r_re
  refine ⟨⟨n1, n2, n3⟩, ?_⟩
  -- a relation that is not 0 kills the pair
  have rl : ∀ (i : Fin 4), T1b.rel (sgn (e2of i)) (sgn (e3of i)) (-wP c w2 w3 * (wJ c w2 w3)⁻¹) (-wQ c w2 w3 * (wJ c w2 w3)⁻¹) (q * (oP c α1 α2 α3 * oP c 1 A2 A3 * oJ c 1 A2 A3)) (q * (oP c α1 α2 α3 * oP c 1 A2 A3 * oQ c 1 A2 A3))
      (q * (oQ c α1 α2 α3 * oQ c 1 A2 A3 * oP c 1 A2 A3)) (q * (oQ c α1 α2 α3 * oQ c 1 A2 A3 * oJ c 1 A2 A3)) (q * (oJ c α1 α2 α3 * oJ c 1 A2 A3 * oQ c 1 A2 A3)) (q * (oJ c α1 α2 α3 * oJ c 1 A2 A3 * oP c 1 A2 A3))
      u (L * r) (lamS l 0) (lamS l 1) (lamS l 2) ≠ 0 → pairOf (lamW l) σ ≠ i := by
    intro i hi
    refine dead_of_relO (l := lamW l) (ρp := T1b.rho (PT.lamS l 0) ((L * r) ^ 2 - u ^ 2)) (ρq := T1b.rho (PT.lamS l 1) (1 - (L * r) ^ 2)) (ρj := T1b.rho (PT.lamS l 2) (u ^ 2 - 1)) hσ.1 (root_rho n1) (root_rho n2)
      (root_rho n3) fun h0 => hi ?_
    rw [eG0, eG1]
    unfold T1b.rel
    have v3 : L ^ 3 + L ^ 3 * κ * u ^ 3 = (L * r) ^ 3 := by rw [mul_pow, hR.hr]; ring
    rw [v3]
    linear_combination q * h0
  cases hb : k.testBit (pairOf (lamW l) σ) with
  | false => rfl
  | true =>
    exfalso
    have key : ∀ i : Fin 4, pairOf (lamW l) σ = i → k.testBit i = true → False := by
      intro i hi hbit
      refine rl i ?_ hi
      fin_cases i
      · have := d0 hbit; simpa [sgn, e2of, e3of] using this
      · have := d1 hbit; simpa [sgn, e2of, e3of] using this
      · have := d2 hbit; simpa [sgn, e2of, e3of] using this
      · have := d3 hbit; simpa [sgn, e2of, e3of] using this
    exact key _ rfl hb

/-! ## 3. lists with states -/

/-- **no datum in the list**: no letters of a datum at a point of a node of the list with their pair alive -/
def NoUS {S : Type} (lam : S → Lam) (c : Fin 6) (x y s : ℝ) (b2 b3 : Bool) (A2 A3 w2 w3 L α1 α2 α3 : ℂ) (X : List (NS Nk S)) : Prop :=
  ∀ (p : Pt c w2 w3 L) (σ : Sig), DatO c x y s b2 b3 A2 A3 w2 w3 α1 α2 α3 p.1.1 (L * p.1.2.2) σ →
    ¬ Cov (fun n (p : Pt c w2 w3 L) => regK n p.1.1) (fun l p => near (lam l).l1 ((L * p.1.2.2) ^ 2 - p.1.1 ^ 2) ∧ near (lam l).l2 (1 - (L * p.1.2.2) ^ 2) ∧ near (lam l).l3 (p.1.1 ^ 2 - 1))
      (fun l _ σ => pairOf (lam l) σ) X p σ

variable {S : Type} {ev : Nk → Option S → Option (S × ℕ)} {cp : S → S → Bool} {dec : Nk → S → Bool} {stp : Nk → Bool} {lam : S → Lam}

theorem noUS_nil : NoUS lam c x y s b2 b3 A2 A3 w2 w3 L α1 α2 α3 [] := fun _ _ _ h => by
  obtain ⟨n, hn, -⟩ := h
  exact absurd hn (by simp)

/-- **one run**: no datum in the output list gives no datum in the start list -/
theorem noUS_step (H : EvC ev cp c x y s b2 b3 A2 A3 w2 w3 L α1 α2 α3 lam) {m : ℕ} {X : List (NS Nk S)} (h : NoUS lam c x y s b2 b3 A2 A3 w2 w3 L α1 α2 α3 (rundL (drK ev cp dec stp) m X)) :
    NoUS lam c x y s b2 b3 A2 A3 w2 w3 L α1 α2 α3 X :=
  fun p σ hσ hc => h p σ hσ (rundL_sound (H.dr (dec := dec) (stp := stp)) X p σ hσ hc)

/-- the start list -/
def rootS {S : Type} : List (NS Nk S) := [(⟨0, 0, 0⟩, none)]

/-- **no datum in the start list: no datum with the unknown in the unit disc** -/
theorem noUQ_of_noUS (hx : 0 < x) (hy : 0 < y) (a1 : α1 ^ 2 * (A2 - A3) ^ 3 = 1) (a2 : α2 ^ 2 * (A3 - 1) ^ 3 = 1) (a3 : α3 ^ 2 * (1 - A2) ^ 3 = 1)
    (h : NoUS lam c x y s b2 b3 A2 A3 w2 w3 L α1 α2 α3 rootS) : NoUQ c x y s b2 b3 A2 A3 w2 w3 L (fun _ _ => True) {u | ‖u‖ ≤ 1} := by
  intro u hu κ r hR _ φ V t hN P
  obtain ⟨σ1, σ2, σ3, f, hf, g⟩ := P.good hN.φ_pos hx hy a1 a2 a3
  refine h ⟨(u, κ, r), hR⟩ ⟨oI c * oP c σ1 σ2 σ3, oI c * oQ c σ1 σ2 σ3, oI c * oJ c σ1 σ2 σ3, f, φ, V, t⟩ ⟨g.ord, hN, hf, P.u_ne, σ1, σ2, σ3, rfl, rfl, rfl, g⟩ ?_
  exact ⟨(⟨0, 0, 0⟩, none), by simp [rootS], regK_root hu, trivial⟩

end Cx

end K40W

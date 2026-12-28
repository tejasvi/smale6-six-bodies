import K40W.GlueV1
import K40W.ClsV1
import PT.T2es

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40W.GlueV2` (k40Leaf1, 2026-12-23): the full evaluation `ev2` of k40Tm4 (tests T1 and T2) in the driver, cubic chart

* `evw2 M N`: `PT.T2c.ev2` on dyadic squares with the records `M` (T1) and `N` (T2) of a mass box;
* **`evC_ev2`**: `EvC` (`K40W.CubOrdV1`) for `evw2 M N` at every point where `M` satisfies `CubOk` and `N` satisfies `PT.T2c.InB2`, for every `ζ`.
-/

namespace K40W

open K40F K40COV PT PT.L35 K40W.Flt

/-- **the full evaluation on dyadic squares** -/
def evw2 (M : T1b.MB1) (N : T2c.MB2) (n : Nk) (o : Option ℕ) : Option (ℕ × ℕ) :=
  onlyIf (Nat.ble n.k (nat_lit 30)) (fnat (kM n) fun um => onlyIf (Nat.beq (Nat.land um WM) (nat_lit 0)) (fnat (kA n) fun ua => fnat (kB n) fun ub => T2c.ev2 ⟨⟨M, ua, ub, um, o.getD 0⟩, N⟩))

theorem e2_sgn (i : Fin 4) : T2c.e2 i.val = sgn (e2of i) := by fin_cases i <;> simp [T2c.e2, e2of, sgn]
theorem e3_sgn (i : Fin 4) : T2c.e3 i.val = sgn (e3of i) := by fin_cases i <;> simp [T2c.e3, e3of, sgn]
theorem sgn_one (e : Bool) : sgn e = 1 ∨ sgn e = -1 := by cases e <;> simp [sgn]

section Cx

variable {c : Fin 6} {x y s : ℝ} {b2 b3 : Bool} {A2 A3 w2 w3 z2 z3 L α1 α2 α3 : ℂ}

/-- **`ev2` with the records of a mass box satisfies the conditions of the driver** -/
theorem evC_ev2 {M : T1b.MB1} {N : T2c.MB2} {q : ℂ} {κ' : T2c.Scl} {g : ℝ} (hx : 0 < x) (hy : 0 < y) (hz2 : (x : ℂ) * z2 = w2) (hz3 : (y : ℂ) * z3 = w3) (hg : GLow b2 b3 s g)
    {t1 t2 t3 : ℝ} (h1 : |t1| ≤ 1) (h2 : |t2| ≤ 1) (h3 : |t3| ≤ 1) (hM : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → CubOk c M q (L35.mu t1 t2 t3 ζ) A2 A3 w2 w3 α1 α2 α3)
    (hN : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → T2c.InB2 N (L35.mu t1 t2 t3 ζ) (ccOf c x y w2 w3 z2 z3 A2 A3) (oI c * oP c α1 α2 α3) (oI c * oQ c α1 α2 α3) (oI c * oJ c α1 α2 α3) κ' (x + y + x * y) (1 + x + y) g)
    (hL : L ^ 3 * wJ c w2 w3 = -wP c w2 w3) (hLc : ‖L - ((((M.lc1 : ℤ) - 8192 : ℤ) : ℂ) + (((M.lc2 : ℤ) - 8192 : ℤ) : ℂ) * Complex.I) / 2 ^ 10‖ ≤ ‖L‖ / 16) :
    EvC (evw2 M N) cpW c x y s b2 b3 A2 A3 w2 w3 L α1 α2 α3 lamW := by
  refine ⟨fun l l' h => (cpW_ok h).1, fun l l' h => (cpW_ok h).2.1, fun l l' h => (cpW_ok h).2.2, fun n o l k he u κ r hu hR σ hσ => ?_⟩
  unfold evw2 at he
  obtain ⟨c1, he⟩ := onlyIf_ok he
  rw [fnat_eq] at he
  obtain ⟨c2, he⟩ := onlyIf_ok he
  rw [fnat_eq, fnat_eq] at he
  obtain ⟨ζ, hζ, ru⟩ := nk_point1 h1 h2 h3 hu (Nat.le_of_ble_eq_true c1) (Nat.eq_of_beq_eq_true c2)
  obtain ⟨iB, nJ, nP, hk⟩ := hM ζ hζ
  have eG0 : -wP c w2 w3 * (wJ c w2 w3)⁻¹ = L ^ 3 := by rw [← hL]; field_simp
  have eG1 : -wQ c w2 w3 * (wJ c w2 w3)⁻¹ = L ^ 3 * κ := by
    rw [← hR.hκ, neg_mul_eq_neg_mul, ← hL]; field_simp
  have hu0 : u ≠ 0 := hσ.2.2.2.1
  rcases T2c.ev2_sound he h1 h2 h3 hζ iB ru (hN ζ hζ) eG0 eG1 hLc (hk κ hR.hκ) hR.u_le hR.v_le hR.g_re hR.hr hR.r_re hu0 with
    ⟨n1, n2, n3, hd⟩ | ⟨lq, lj, n2, n3, hd⟩ | ⟨lp, lj, n1, n3, hd⟩ | ⟨lp, lq, n1, n2, hd⟩
  · refine ⟨⟨n1, n2, n3⟩, ?_⟩
    cases hb : k.testBit (pairOf (lamW l) σ) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨i, hi⟩ : ∃ i, i = pairOf (lamW l) σ := ⟨_, rfl⟩
      rw [← hi] at hb
      have r1 := root_rho n1
      have r2 := root_rho n2
      have r3 := root_rho n3
      have D := hd i.val i.isLt hb
      unfold T2c.DeadP at D
      rw [e2_sgn, e3_sgn] at D
      rcases D with D | D | D | D
      · refine dead_of_relO (l := lamW l) (ρp := T1b.rho (PT.lamS l 0) ((L * r) ^ 2 - u ^ 2)) (ρq := T1b.rho (PT.lamS l 1) (1 - (L * r) ^ 2)) (ρj := T1b.rho (PT.lamS l 2) (u ^ 2 - 1)) hσ.1 r1 r2 r3 (i := i) (fun h0 => D ?_) hi.symm
        rw [eG0, eG1]
        unfold T1b.rel
        have v3 : L ^ 3 + L ^ 3 * κ * u ^ 3 = (L * r) ^ 3 := by rw [mul_pow, hR.hr]; ring
        rw [v3]
        linear_combination q * h0
      · exact dead_NoP (l := lamW l) hσ hx hy hz2 hz3 hg r2 r3 D hi.symm
      · exact dead_NoQ (l := lamW l) hσ hx hy hz2 hz3 hg r1 r3 D hi.symm
      · exact dead_NoJ (l := lamW l) hσ hx hy hz2 hz3 hg r1 r2 D hi.symm
  · exact (none_NoP (l := ⟨0, lq, lj⟩) hσ hx hy hz2 hz3 hg (root_rho n2) (root_rho n3) fun e => hd _ (sgn_one e)).elim
  · exact (none_NoQ (l := ⟨lp, 0, lj⟩) hσ hx hy hz2 hz3 hg (root_rho n1) (root_rho n3) fun e => hd _ (sgn_one e)).elim
  · exact (none_NoJ (l := ⟨lp, lq, 0⟩) hσ hx hy hz2 hz3 hg (root_rho n1) (root_rho n2) fun e => hd _ (sgn_one e)).elim

end Cx

end K40W

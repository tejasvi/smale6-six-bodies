import K40W.GlueV2
import K40W.MissV2

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40W.GlueV3` (k40Leaf1, 2026-12-23): the evaluation `ev3` (region, size test for a missing letter, T1, T2) in the driver, cubic chart

As `K40W.GlueV2`, with `K40W.Miss.ev3` in place of `PT.T2c.ev2`: `evw3`, **`evC_ev3`**.
-/

namespace K40W

open K40F K40COV PT PT.L35 K40W.Flt

/-- **the evaluation with the size test on dyadic squares** -/
def evw3 (M : T1b.MB1) (N : T2c.MB2) (n : Nk) (o : Option ℕ) : Option (ℕ × ℕ) :=
  onlyIf (Nat.ble n.k (nat_lit 30)) (fnat (kM n) fun um => onlyIf (Nat.beq (Nat.land um WM) (nat_lit 0)) (fnat (kA n) fun ua => fnat (kB n) fun ub => Miss.ev3 ⟨⟨M, ua, ub, um, o.getD 0⟩, N⟩))

theorem sgn_norm (e : Bool) : ‖sgn e‖ = 1 := by rcases sgn_one e with h | h <;> rw [h] <;> simp

section Cx

variable {c : Fin 6} {x y s : ℝ} {b2 b3 : Bool} {A2 A3 w2 w3 z2 z3 L α1 α2 α3 : ℂ}

/-- **`ev3` with the records of a mass box satisfies the conditions of the driver** -/
theorem evC_ev3 {M : T1b.MB1} {N : T2c.MB2} {q : ℂ} {κ' : T2c.Scl} {g : ℝ} (hx : 0 < x) (hy : 0 < y) (hz2 : (x : ℂ) * z2 = w2) (hz3 : (y : ℂ) * z3 = w3) (hg : GLow b2 b3 s g)
    {t1 t2 t3 : ℝ} (h1 : |t1| ≤ 1) (h2 : |t2| ≤ 1) (h3 : |t3| ≤ 1) (hM : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → CubOk c M q (L35.mu t1 t2 t3 ζ) A2 A3 w2 w3 α1 α2 α3)
    (hN : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → T2c.InB2 N (L35.mu t1 t2 t3 ζ) (ccOf c x y w2 w3 z2 z3 A2 A3) (oI c * oP c α1 α2 α3) (oI c * oQ c α1 α2 α3) (oI c * oJ c α1 α2 α3) κ' (x + y + x * y) (1 + x + y) g)
    (hL : L ^ 3 * wJ c w2 w3 = -wP c w2 w3) (hLc : ‖L - ((((M.lc1 : ℤ) - 8192 : ℤ) : ℂ) + (((M.lc2 : ℤ) - 8192 : ℤ) : ℂ) * Complex.I) / 2 ^ 10‖ ≤ ‖L‖ / 16) :
    EvC (evw3 M N) cpW c x y s b2 b3 A2 A3 w2 w3 L α1 α2 α3 lamW := by
  refine ⟨fun l l' h => (cpW_ok h).1, fun l l' h => (cpW_ok h).2.1, fun l l' h => (cpW_ok h).2.2, fun n o l k he u κ r hu hR σ hσ => ?_⟩
  unfold evw3 at he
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
  have v3 : L ^ 3 + L ^ 3 * κ * u ^ 3 = (L * r) ^ 3 := by rw [mul_pow, hR.hr]; ring
  have cube {a d : ℂ} (h : a ^ 2 * d = 1) : (a ^ 3) ^ 2 * d ^ 3 = 1 := by
    calc (a ^ 3) ^ 2 * d ^ 3 = (a ^ 2 * d) ^ 3 := by ring
      _ = 1 := by rw [h, one_pow]
  have G := hσ.1
  rcases Miss.ev3_sound he h1 h2 h3 hζ iB ru (hN ζ hζ) eG0 eG1 hLc (hk κ hR.hκ) hR.u_le hR.v_le hR.g_re hR.hr hR.r_re hu0 with
    (⟨n1, n2, n3, hd⟩ | ⟨lq, lj, n2, n3, hd⟩ | ⟨lp, lj, n1, n3, hd⟩ | ⟨lp, lq, n1, n2, hd⟩) | (⟨lq, lj, n2, n3, hd⟩ | ⟨lp, lj, n1, n3, hd⟩ | ⟨lp, lq, n1, n2, hd⟩)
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
        rw [v3]
        linear_combination q * h0
      · exact dead_NoP (l := lamW l) hσ hx hy hz2 hz3 hg r2 r3 D hi.symm
      · exact dead_NoQ (l := lamW l) hσ hx hy hz2 hz3 hg r1 r3 D hi.symm
      · exact dead_NoJ (l := lamW l) hσ hx hy hz2 hz3 hg r1 r2 D hi.symm
  · exact (none_NoP (l := ⟨0, lq, lj⟩) hσ hx hy hz2 hz3 hg (root_rho n2) (root_rho n3) fun e => hd _ (sgn_one e)).elim
  · exact (none_NoQ (l := ⟨lp, 0, lj⟩) hσ hx hy hz2 hz3 hg (root_rho n1) (root_rho n3) fun e => hd _ (sgn_one e)).elim
  · exact (none_NoJ (l := ⟨lp, lq, 0⟩) hσ hx hy hz2 hz3 hg (root_rho n1) (root_rho n2) fun e => hd _ (sgn_one e)).elim
  · refine (hd (σ.σ1 ^ 3) (sgn (sb lq σ.σ2)) (sgn (sb lj σ.σ3)) (cube G.dp) (sgn_norm _) (sgn_norm _) ?_).elim
    have k := G.row
    rw [root_rho n2 _ G.dq, root_rho n3 _ G.dj] at k
    rw [eG0, eG1, v3]
    linear_combination q * k
  · refine (hd (σ.σ2 ^ 3) (sgn (sb lp σ.σ1)) (sgn (sb lj σ.σ3)) (cube G.dq) (sgn_norm _) (sgn_norm _) ?_).elim
    have k := G.row
    rw [root_rho n1 _ G.dp, root_rho n3 _ G.dj] at k
    rw [eG0, eG1, v3]
    linear_combination q * k
  · refine (hd (σ.σ3 ^ 3) (sgn (sb lp σ.σ1)) (sgn (sb lq σ.σ2)) (cube G.dj) (sgn_norm _) (sgn_norm _) ?_).elim
    have k := G.row
    rw [root_rho n1 _ G.dp, root_rho n2 _ G.dq] at k
    rw [eG0, eG1, v3]
    linear_combination q * k

end Cx

end K40W

#print axioms K40W.evC_ev3

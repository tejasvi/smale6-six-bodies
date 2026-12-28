import K40W.FilV2
import K40W.GlueV3

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40W.FilV3` (k40Leaf1, 2026-12-23): the evaluation with the filter behind it, in the driver

* `dead_NoA`: a pair whose three letters are excluded together is dead;
* `filM`: the filter (mixed pair test) on a node; `evw4 Lf`: `evw3`, and from the level `Lf` on the filter for the pairs that are still alive;
* **`evC_ev4`**.
-/

namespace K40W

open K40F K40COV PT PT.L35 K40W.Flt

theorem oi_t {A : Type} (k : Option A) : onlyIf true k = k := rfl

section Cx

variable {c : Fin 6} {x y s g : ℝ} {b2 b3 : Bool} {A2 A3 w2 w3 z2 z3 L α1 α2 α3 u v ρp ρq ρj : ℂ} {σ : Sig} {l : Lam}

theorem three_sgn (e : Bool) {C : CC} {S M g : ℝ} {u v hp hq hj : ℂ} {f V : ℝ} {th : ℂ} (n : NumF S M g f V) (h1 : C.KP u v hq hj f V th) (h2 : C.KQ u v hj hp f V th) (h3 : C.KJ u v hp hq f V th) :
    ∃ (f' : ℝ) (th' : ℂ), NumF S M g f' V ∧ C.KP u v (sgn e * hq) (sgn e * hj) f' V th' ∧ C.KQ u v (sgn e * hj) (sgn e * hp) f' V th' ∧ C.KJ u v (sgn e * hp) (sgn e * hq) f' V th' := by
  cases e with
  | true => exact ⟨f, th, n, by simpa [sgn] using h1, by simpa [sgn] using h2, by simpa [sgn] using h3⟩
  | false => exact ⟨-f, -th, n.neg, by simpa [sgn] using h1.neg, by simpa [sgn] using h2.neg, by simpa [sgn] using h3.neg⟩

/-- **three letters excluded with the signs of the pair `i`** -/
theorem dead_NoA (h : DatO c x y s b2 b3 A2 A3 w2 w3 α1 α2 α3 u v σ) (hx : 0 < x) (hy : 0 < y) (hz2 : (x : ℂ) * z2 = w2) (hz3 : (y : ℂ) * z3 = w3) (hg : GLow b2 b3 s g)
    (r1 : RootOf l.l1 (v ^ 2 - u ^ 2) ρp) (r2 : RootOf l.l2 (1 - v ^ 2) ρq) (r3 : RootOf l.l3 (u ^ 2 - 1) ρj) {i : Fin 4}
    (H : (ccOf c x y w2 w3 z2 z3 A2 A3).NoA (x + y + x * y) (1 + x + y) g u v (oI c * oP c α1 α2 α3 * ρp) (sgn (e2of i) * (oI c * oQ c α1 α2 α3 * ρq)) (sgn (e3of i) * (oI c * oJ c α1 α2 α3 * ρj))) : pairOf l σ ≠ i := by
  intro hi
  obtain ⟨n, th, h1, h2, h3⟩ := h.three hx hy hz2 hz3 hg
  obtain ⟨f', th', n', k1, k2, k3⟩ := three_sgn (sb l.l1 σ.σ1) n h1 h2 h3
  have ep : sgn (sb l.l1 σ.σ1) * (oI c * oP c α1 α2 α3 * σ.σ1 ^ 3) = oI c * oP c α1 α2 α3 * ρp := by
    rw [r1 _ h.1.dp]; linear_combination (oI c * oP c α1 α2 α3 * ρp) * sgn_sq (sb l.l1 σ.σ1)
  have eq' : sgn (sb l.l1 σ.σ1) * (oI c * oQ c α1 α2 α3 * σ.σ2 ^ 3) = sgn (e2of i) * (oI c * oQ c α1 α2 α3 * ρq) := by
    rw [r2 _ h.1.dq, ← hi, e2_pairOf, ← sgn_mul]; ring
  have ej' : sgn (sb l.l1 σ.σ1) * (oI c * oJ c α1 α2 α3 * σ.σ3 ^ 3) = sgn (e3of i) * (oI c * oJ c α1 α2 α3 * ρj) := by
    rw [r3 _ h.1.dj, ← hi, e3_pairOf, ← sgn_mul]; ring
  rw [eq', ej'] at k1
  rw [ej', ep] at k2
  rw [ep, eq'] at k3
  exact H f' σ.V th' n' k1 k2 k3

end Cx

/-! ## the filter behind the evaluation -/

/-- the filter: more dead pairs at a node, `none` if its registers can not be made -/
def filM (c : Fin 6) (R : MR2) (H : HNum) (k : ℕ) (x : T1b.T1I) : Option ℕ := nodF x (slp c R) (slq c R) (slj c R) fun N => mixF c R H k N

/-- the result of an evaluation with more dead pairs -/
def addK (b : Bool) (c : Fin 6) (R : MR2) (H : HNum) (x : T1b.T1I) (r : Option (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  match r with
  | none => none
  | some (l, k) => bsel (b && (Nat.beq l (T1b.st x) && !(Nat.beq k 15))) (match filM c R H k x with | none => some (l, k) | some m => some (l, Nat.lor k m)) (some (l, k))

/-- **the evaluation with the filter** from the level `Lf` on -/
def evw4 (Lf : ℕ) (c : Fin 6) (R : MR2) (H : HNum) (M : T1b.MB1) (N : T2c.MB2) (n : Nk) (o : Option ℕ) : Option (ℕ × ℕ) :=
  onlyIf (Nat.ble n.k (nat_lit 30)) (fnat (kM n) fun um => onlyIf (Nat.beq (Nat.land um WM) (nat_lit 0)) (fnat (kA n) fun ua => fnat (kB n) fun ub =>
    addK (Nat.ble Lf n.k) c R H (T2c.T2I.t ⟨⟨M, ua, ub, um, o.getD 0⟩, N⟩) (Miss.ev3 ⟨⟨M, ua, ub, um, o.getD 0⟩, N⟩)))

theorem addK_ok {b : Bool} {c : Fin 6} {R : MR2} {H : HNum} {x : T1b.T1I} {r : Option (ℕ × ℕ)} {l k : ℕ} (h : addK b c R H x r = some (l, k)) :
    ∃ k0, r = some (l, k0) ∧ (k = k0 ∨ ∃ m, l = T1b.st x ∧ filM c R H k0 x = some m ∧ k = Nat.lor k0 m) := by
  unfold addK at h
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

section Cx2

variable {c : Fin 6} {x y s : ℝ} {b2 b3 : Bool} {A2 A3 w2 w3 z2 z3 L α1 α2 α3 : ℂ}

/-- **`evw4` satisfies the conditions of the driver** -/
theorem evC_ev4 {Lf : ℕ} {R : MR2} {H : HNum} {M : T1b.MB1} {N : T2c.MB2} {q : ℂ} {κ' : T2c.Scl} {g : ℝ} (hx : 0 < x) (hy : 0 < y) (hz2 : (x : ℂ) * z2 = w2) (hz3 : (y : ℂ) * z3 = w3) (hg : GLow b2 b3 s g)
    {t1 t2 t3 : ℝ} (h1 : |t1| ≤ 1) (h2 : |t2| ≤ 1) (h3 : |t3| ≤ 1) (hM : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → CubOk c M q (L35.mu t1 t2 t3 ζ) A2 A3 w2 w3 α1 α2 α3)
    (hN : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → T2c.InB2 N (L35.mu t1 t2 t3 ζ) (ccOf c x y w2 w3 z2 z3 A2 A3) (oI c * oP c α1 α2 α3) (oI c * oQ c α1 α2 α3) (oI c * oJ c α1 α2 α3) κ' (x + y + x * y) (1 + x + y) g)
    (hR : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → R.Vl (fun _ : Unit => L35.mu t1 t2 t3 ζ) (x : ℂ) (y : ℂ) w2 w3 z2 z3 A2 A3 α1 α2 α3) (hH : H.Ok (x + y + x * y) (1 + x + y) g)
    (hL : L ^ 3 * wJ c w2 w3 = -wP c w2 w3) (hLc : ‖L - ((((M.lc1 : ℤ) - 8192 : ℤ) : ℂ) + (((M.lc2 : ℤ) - 8192 : ℤ) : ℂ) * Complex.I) / 2 ^ 10‖ ≤ ‖L‖ / 16) :
    EvC (evw4 Lf c R H M N) cpW c x y s b2 b3 A2 A3 w2 w3 L α1 α2 α3 lamW := by
  have E3 := evC_ev3 (L := L) hx hy hz2 hz3 hg h1 h2 h3 hM hN hL hLc
  refine ⟨E3.cp1, E3.cp2, E3.cp3, fun n o l k he u κ r hu hR' σ hσ => ?_⟩
  unfold evw4 at he
  obtain ⟨c1, he⟩ := onlyIf_ok he
  rw [fnat_eq] at he
  obtain ⟨c2, he⟩ := onlyIf_ok he
  rw [fnat_eq, fnat_eq] at he
  obtain ⟨k0, he3, hk⟩ := addK_ok he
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
      have hpr := L35.mu_im t1 t2 t3 ζ
      unfold filM nodF at hm
      obtain ⟨c0, hm⟩ := onlyIf_ok hm
      have hm' := hm
      have hN' : nodF (T2c.T2I.t ⟨⟨M, kA n, kB n, kM n, o.getD 0⟩, N⟩) (slp c R) (slq c R) (slj c R) (fun N => mixF c R H k0 N) = some m := by
        unfold nodF; rw [c0, oi_t]; exact hm'
      obtain ⟨NN, hx4, HNR⟩ := nodF_ok hN'
      have HP := Miss.pre_of c0 hμ iB ru eG0 eG1 hLc hR'.g_re hR'.hr hR'.r_re
      have VL := hR ζ hζ
      have hU : ∀ _ : Unit, Mo L35.y ((fun _ : Unit => L35.mu t1 t2 t3 ζ) ()) := fun _ => hμ
      have OK := HNR _ hU _ _ _ _ _ (fun _ => HP) (slp_ok hU VL c) (slq_ok hU VL c) (slj_ok hU VL c)
      have nu : u ≠ 0 := hσ.2.2.2.1
      have nL : L ≠ 0 := fun h0 => nP (by have := hL; rw [h0] at this; linear_combination this)
      have nr0 : r ≠ 0 := fun h0 => by have := hR'.r_re; rw [h0] at this; norm_num at this
      have NA := mixF_ok hx4 hμ hpr VL OK nu (mul_ne_zero nL nr0) hH (pairOf (lamW l) σ).val (pairOf (lamW l) σ).isLt hb
      rw [e2_sgn, e3_sgn] at NA
      obtain ⟨s0, s1, s2⟩ := T1b.lamS_st (T2c.T2I.t ⟨⟨M, kA n, kB n, kM n, o.getD 0⟩, N⟩)
      rw [← hl] at s0 s1 s2
      rw [← s0, ← s1, ← s2] at NA
      exact dead_NoA (l := lamW l) hσ hx hy hz2 hz3 hg (root_rho nr.1) (root_rho nr.2.1) (root_rho nr.2.2) NA rfl
  exact e

end Cx2

end K40W

#print axioms K40W.evC_ev4

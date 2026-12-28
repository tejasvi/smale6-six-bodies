import KES3
import KTRel

set_option autoImplicit false

/-!
# KES4.lean: a passed leaf and a passed tree say what they mean over the real numbers

`Leaf1 rel md T a b`, `LeafC ch ep rel md x y b`: the statements of a leaf at one point. `lf1_sound`, `lfC_sound`: a passed box gives them at each of its points.
`run_sound`: a passed tree gives a leaf statement at every point of its box.
-/

namespace KS

open PTM PT Finset

variable {z : Fin 3 → ℝ}

/-! ## The statements of the leaves -/

/-- chart 1 at `(T, tau2, tau3) = (T, a, b)` -/
def Leaf1 (rel md : ℕ) (T a b : ℝ) : Prop :=
  (md = 0 → test0 numR (T * T) a b) ∧
  (md ≠ 0 → ∀ (x y : SBody ℝ) (c : SChA ℝ), x = body numR (T * T) a → y = body numR (T * T) b → c = chA numR (T * T) a b x y →
    0 < c.c2 ∧ (0 < c.S22 → rest numR rel md false (kit1 numR T (T * T) x y c) (kitE1 numR x y a b)))

/-- charts 3 (`ch = false`: `p = x^2`, `dk = x^2 y`) and 4 (`ch = true`: `p = x^2 y`, `dk = x^2`) -/
def pC (ch : Bool) (x y : ℝ) : ℝ := cond ch (x * x * y) (x * x)
def dC (ch : Bool) (x y : ℝ) : ℝ := cond ch (x * x) (x * x * y)

def LeafC (ch ep : Bool) (rel md : ℕ) (x y b : ℝ) : Prop :=
  ∀ Z : SChZ ℝ, Z = chZ numR (pC ch x y) (dC ch x y) b →
  (md = 0 → (ch = true ∧ 9 / 16 < pC ch x y) ∨ Z.d2 < 0) ∧
  (md ≠ 0 → ∀ (s2 : ℝ) (c : SChC ℝ) (u : SBody ℝ) (d : SChD ℝ), s2 = cond ep (Real.sqrt Z.d2) (-Real.sqrt Z.d2) → c = chC numR Z (pC ch x y) s2 →
    u = body numR c.s b → d = chD numR Z c (dC ch x y) b u → 0 < d.S22 → rest numR rel md ep (kitC numR (pC ch x y) c u d) (kitEC numR Z c u b))

/-! ## Lifts -/

theorem lift_kit {bx by' : ℝ} {k : SKit RM} {q : SKit ℝ} (h : SKit.Rl (Rl z) k q) (h2 : q.S2 = bx) (hq : q.Sq = bx * bx) :
    SKit.Rl (SRl z bx by') k.lift q := by
  refine ⟨SRl.lift h.T, SRl.lift h.s, SRl.lift h.E, SRl.lift h.u, SRl.lift h.v, SRl.lift h.ka, SRl.lift h.B2, SRl.lift h.B3, SRl.lift h.d, SRl.lift h.S22,
    fun _ => ⟨1, Hd.one z, ?_⟩, fun _ => ⟨1, Hd.one z, ?_⟩, SRl.lift h.a2, SRl.lift h.a3⟩
  · show q.S2 = bx ^ (1 : ℤ) * by' ^ (0 : ℤ) * 1
    rw [h2]; simp
  · show q.Sq = bx ^ (2 : ℤ) * by' ^ (0 : ℤ) * 1
    rw [hq]; simp [zpow_ofNat, pow_two]

theorem lift_kitE {bx by' : ℝ} {l : SKitE RM} {q : SKitE ℝ} (h : SKitE.Rl (Rl z) l q) : SKitE.Rl (SRl z bx by') l.lift q :=
  ⟨SRl.lift h.R2, SRl.lift h.L2, SRl.lift h.R3, SRl.lift h.L3, SRl.lift h.et2, SRl.lift h.et3⟩

theorem y0_srl {bx b1 : ℝ} {A : SM} {x : ℝ} (h : SRl z bx 1 A x) : SRl z bx b1 A.y0 x := by
  intro ho
  obtain ⟨u, hu, e⟩ := h ho
  refine ⟨u, hu, ?_⟩
  show x = bx ^ A.k * b1 ^ (0 : ℤ) * u
  rw [e, one_zpow, zpow_zero]

/-- one step into a program: the value is a new variable -/
theorem bnd_t {α : Type} {x : α} {f : α → Bool} (h : bnd x f = true) : ∃ y, y = x ∧ f y = true := ⟨x, rfl, h⟩
theorem beq_t {k n : ℕ} (h : k = n) : Nat.beq k n = true := by rw [beq_iff]; simp [h]
theorem beq_f {k n : ℕ} (h : k ≠ n) : Nat.beq k n = false := by rw [beq_iff]; simp [h]

/-! ## Chart 1 -/

theorem leaf1_sound (hz : ∀ i, |z i| ≤ 1) {T a b : RM} {T' a' b' : ℝ} (hT : Rl z T T') (ha : Rl z a a') (hb : Rl z b b') (rel md : ℕ)
    (h : leaf1 rel md T a b = true) : Leaf1 rel md T' a' b' := by
  have HL := numRM_rl hz
  unfold leaf1 at h
  obtain ⟨s, es, h⟩ := bnd_t h
  have hs : Rl z s (T' * T') := by rw [es]; exact hT.mul hz hT
  refine ⟨fun h0 => ?_, fun h0 x y c ex ey ec => ?_⟩
  · rw [beq_t h0, Bool.cond_true] at h
    exact test0_rl HL hs ha hb h
  · rw [beq_f h0, Bool.cond_false] at h
    obtain ⟨X, eX, h⟩ := bnd_t h
    obtain ⟨Y, eY, h⟩ := bnd_t h
    obtain ⟨C, eC, h⟩ := bnd_t h
    obtain ⟨h1, h⟩ := and_t h
    obtain ⟨k, ek, h⟩ := bnd_t h
    obtain ⟨l, el, h⟩ := bnd_t h
    have hx : SBody.Rl (Rl z) X x := by rw [eX, ex]; exact body_rl HL hs ha
    have hy : SBody.Rl (Rl z) Y y := by rw [eY, ey]; exact body_rl HL hs hb
    have hc : SChA.Rl (Rl z) C c := by rw [eC, ec]; exact chA_rl HL hs ha hb hx hy
    have hk : SKit.Rl (Rl z) k (kit1 numR T' (T' * T') x y c) := by rw [ek]; exact kit1_rl HL hT hs hx hy hc
    have hl : SKitE.Rl (Rl z) l (kitE1 numR x y a' b') := by rw [el]; exact kitE1_rl HL hx hy ha hb
    refine ⟨pos_sound hz hc.c2 h1, fun hS => ?_⟩
    by_cases h3 : rel = 3
    · rw [beq_t h3, Bool.cond_true] at h
      have hβ : 0 < Real.sqrt c.S22 := Real.sqrt_pos.mpr hS
      have e2 : Real.sqrt c.S22 * Real.sqrt c.S22 = c.S22 := Real.mul_self_sqrt hS.le
      have e3 : (kit1 numR T' (T' * T') x y c).S2 = Real.sqrt c.S22 := rfl
      have e4 : (kit1 numR T' (T' * T') x y c).Sq = c.S22 := rfl
      have hX : TbOk z (powL k.S2 C.S22 40) (Real.sqrt c.S22) := TbOk.pow hz (by rw [← e3]; exact hk.S2) (by rw [e2]; exact hc.S22)
      exact rest_rl (numSM_rl hz hβ one_pos hX TbOk.one) rel md false (lift_kit hk e3 (e4.trans e2.symm)) (lift_kitE hl) h
    · rw [beq_f h3, Bool.cond_false] at h
      exact rest_rl HL rel md false hk hl h

/-! ## Charts 3 and 4 -/

theorem leafC_sound (hz : ∀ i, |z i| ≤ 1) (ch ep : Bool) {x y b : RM} {x' y' b' : ℝ} (hx : Rl z x x') (hy : Rl z y y') (hb : Rl z b b') (h0x : 0 < x')
    (h0y : ch = true → 0 < y') (rel md : ℕ) (h : leafC ch ep rel md x y b = true) : LeafC ch ep rel md x' y' b' := by
  -- the bases and their powers
  obtain ⟨by', hby⟩ : ∃ by' : ℝ, by' = cond ch y' 1 := ⟨_, rfl⟩
  have h0b : 0 < by' := by rw [hby]; cases ch; exacts [one_pos, h0y rfl]
  unfold leafC at h
  obtain ⟨t, ht, h⟩ := bnd_t h
  obtain ⟨p, ep', h⟩ := bnd_t h
  obtain ⟨dk, edk, h⟩ := bnd_t h
  obtain ⟨b1, eb1, h⟩ := bnd_t h
  obtain ⟨ZM, eZM, h⟩ := bnd_t h
  have hX : TbOk z t.X x' := by rw [ht]; exact TbOk.pow hz hx (hx.mul hz hx)
  have hY : TbOk z t.Y by' := by
    rw [ht, hby]; cases ch
    · exact TbOk.one
    · exact TbOk.pow hz hy (hy.mul hz hy)
  have HL := numSM_rl hz h0x h0b hX hY
  -- the inputs
  have hp : SRl z x' by' p (pC ch x' y') := by
    rw [ep']
    intro _
    refine ⟨1, Hd.one z, ?_⟩
    show pC ch x' y' = x' ^ (2 : ℤ) * by' ^ (cond ch 1 0 : ℤ) * 1
    rw [hby]; cases ch <;> simp [pC, zpow_ofNat, pow_two]
  have hdk : SRl z x' by' dk (dC ch x' y') := by
    rw [edk]
    intro ho
    cases ch
    · refine ⟨y', hy ho, ?_⟩
      show x' * x' * y' = x' ^ (2 : ℤ) * by' ^ (0 : ℤ) * y'
      simp [zpow_ofNat, pow_two]
    · refine ⟨1, Hd.one z, ?_⟩
      show x' * x' = x' ^ (2 : ℤ) * by' ^ (0 : ℤ) * 1
      simp [zpow_ofNat, pow_two]
  have hb1 : SRl z x' by' b1 b' := by rw [eb1]; exact SRl.lift hb
  intro Z eZ
  have hZ : SChZ.Rl (SRl z x' by') ZM Z := by rw [eZM, eZ]; exact chZ_rl HL hp hdk hb1
  refine ⟨fun h0 => ?_, fun h0 s2 c u d es ec eu ed hS => ?_⟩
  · rw [beq_t h0, Bool.cond_true] at h
    rcases or_t h with h2 | h2
    · obtain ⟨h3, h4⟩ := and_t h2
      left
      refine ⟨h3, ?_⟩
      have h5 := pos_sound hz (((hx.mul hz hx).mul hz hy).sub (Rl.num 9 4)).nrm h4
      rw [h3]
      show 9 / 16 < x' * x' * y'
      norm_num at h5
      linarith
    · right
      exact HL.ng hZ.d2 h2
  · rw [beq_f h0, Bool.cond_false] at h
    obtain ⟨s1, es1, h⟩ := bnd_t h
    obtain ⟨sM, esM, h⟩ := bnd_t h
    obtain ⟨cM, ecM, h⟩ := bnd_t h
    obtain ⟨uM, euM, h⟩ := bnd_t h
    obtain ⟨dM, edM, h⟩ := bnd_t h
    obtain ⟨kM, ekM, h⟩ := bnd_t h
    obtain ⟨lM, elM, h1⟩ := bnd_t h
    have hs1 : SRl z x' by' s1 (Real.sqrt Z.d2) := by rw [es1]; exact HL.sqrt hZ.d2
    have hs2 : SRl z x' by' sM s2 := by
      rw [esM, es]; cases ep
      · exact HL.neg hs1
      · exact hs1
    have hc : SChC.Rl (SRl z x' by') cM c := by rw [ecM, ec]; exact chC_rl HL hZ hp hs2
    have hu : SBody.Rl (SRl z x' by') uM u := by rw [euM, eu]; exact body_rl HL hc.s hb1
    have hd : SChD.Rl (SRl z x' by') dM d := by rw [edM, ed]; exact chD_rl HL hZ hc hdk hb1 hu
    have hk : SKit.Rl (SRl z x' by') kM (kitC numR (pC ch x' y') c u d) := by rw [ekM]; exact kitC_rl HL hp hc hu hd
    have hl : SKitE.Rl (SRl z x' by') lM (kitEC numR Z c u b') := by rw [elM]; exact kitEC_rl HL hZ hc hu hb1
    cases h3 : (and (Nat.beq rel 3) (not ch))
    · rw [h3, Bool.cond_false] at h1
      exact rest_rl HL rel md ep hk hl h1
    · rw [h3, Bool.cond_true] at h1
      obtain ⟨h4, h5⟩ := and_t h1
      have hch : ch = false := by have := (and_t h3).2; cases ch <;> simp_all
      have hb2 : by' = 1 := by rw [hby, hch]; rfl
      rw [hb2] at hk hl
      -- the new base: the square root of the scaled `S2^2`
      obtain ⟨w, hw⟩ : ∃ w : ℝ, w = d.S22 * x' ^ (-kM.S22.k) := ⟨_, rfl⟩
      have hw0 : 0 < w := by rw [hw]; positivity
      have hwR : Rl z kM.S22.h w := by
        intro ho
        obtain ⟨v, hv, e⟩ := hk.S22 ho
        refine hv.congr ?_
        have e' : d.S22 = x' ^ kM.S22.k * (1 : ℝ) ^ kM.S22.l * v := e
        rw [hw, e', one_zpow, mul_one, mul_comm (x' ^ kM.S22.k) v, mul_assoc, ← zpow_add₀ h0x.ne']
        simp
      have hβ : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw0
      have e2 : Real.sqrt w * Real.sqrt w = w := Real.mul_self_sqrt hw0.le
      have hY2 : TbOk z (powL (RM.sqrt kM.S22.h) kM.S22.h 40) (Real.sqrt w) := TbOk.pow hz (sqrt_sound hz hwR) (by rw [e2]; exact hwR)
      have HL2 := numSM_rl (t := ⟨t.X, powL (RM.sqrt kM.S22.h) kM.S22.h 40⟩) hz h0x hβ hX hY2
      have e3 : d.S22 = x' ^ kM.S22.k * w := by
        rw [hw, mul_comm d.S22, ← mul_assoc, ← zpow_add₀ h0x.ne']; simp
      have e4 := dv_spec (k := 2) (by norm_num) h4
      have hk2 : SKit.Rl (SRl z x' (Real.sqrt w)) kM.y0 (kitC numR (pC ch x' y') c u d) := by
        refine ⟨y0_srl hk.T, y0_srl hk.s, y0_srl hk.E, y0_srl hk.u, y0_srl hk.v, y0_srl hk.ka, y0_srl hk.B2, y0_srl hk.B3, y0_srl hk.d, y0_srl hk.S22,
          fun _ => ⟨1, Hd.one z, ?_⟩, fun _ => ⟨1, Hd.one z, ?_⟩, y0_srl hk.a2, y0_srl hk.a3⟩
        · show Real.sqrt d.S22 = x' ^ (ineg (SM.dv 2 kM.S22.k)) * Real.sqrt w ^ (1 : ℤ) * 1
          rw [ineg_eq, zpow_one, mul_one, e3]
          have e5 : x' ^ kM.S22.k = (x' ^ (-SM.dv 2 kM.S22.k)) ^ 2 := by
            rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast at e4 ⊢; linarith
          rw [e5, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        · show d.S22 = x' ^ kM.S22.k * Real.sqrt w ^ (2 : ℤ) * 1
          rw [mul_one, zpow_ofNat, Real.sq_sqrt hw0.le]
          exact e3
      have hl2 : SKitE.Rl (SRl z x' (Real.sqrt w)) lM.y0 (kitEC numR Z c u b') :=
        ⟨y0_srl hl.R2, y0_srl hl.L2, y0_srl hl.R3, y0_srl hl.L3, y0_srl hl.et2, y0_srl hl.et3⟩
      exact rest_rl HL2 rel md ep hk2 hl2 h5

/-! ## Boxes and trees -/

/-- the point `(p0, p1, p2)` lies in the box -/
def InB (b : Bx) (p0 p1 p2 : ℝ) : Prop :=
  |p0 * 2 ^ 40 - (b.c0 : ℝ)| ≤ (b.h0 : ℝ) ∧ |p1 * 2 ^ 40 - (b.c1 : ℝ)| ≤ (b.h1 : ℝ) ∧ |p2 * 2 ^ 40 - (b.c2 : ℝ)| ≤ (b.h2 : ℝ)

theorem coord {p : ℝ} {c : ℤ} {h : ℕ} (hp : |p * 2 ^ 40 - (c : ℝ)| ≤ (h : ℝ)) : ∃ t : ℝ, |t| ≤ 1 ∧ p = ((c : ℝ) + h * t) / 2 ^ 40 := by
  rcases Nat.eq_zero_or_pos h with h0 | h0
  · refine ⟨0, by simp, ?_⟩
    rw [h0, Nat.cast_zero] at hp
    have : p * 2 ^ 40 - (c : ℝ) = 0 := abs_nonpos_iff.mp hp
    field_simp
    linarith
  · have h1 : (0 : ℝ) < h := by exact_mod_cast h0
    refine ⟨(p * 2 ^ 40 - (c : ℝ)) / (h : ℝ), ?_, ?_⟩
    · rw [abs_div, abs_of_pos h1, div_le_one h1]; exact hp
    · field_simp
      ring

theorem InB.pt {b : Bx} {p0 p1 p2 : ℝ} (h : InB b p0 p1 p2) : ∃ z : Fin 3 → ℝ, (∀ i, |z i| ≤ 1) ∧
    Rl z (RM.var 0 b.c0 b.h0) p0 ∧ Rl z (RM.var 1 b.c1 b.h1) p1 ∧ Rl z (RM.var 2 b.c2 b.h2) p2 := by
  obtain ⟨t0, h0, e0⟩ := coord h.1
  obtain ⟨t1, h1, e1⟩ := coord h.2.1
  obtain ⟨t2, h2, e2⟩ := coord h.2.2
  refine ⟨![t0, t1, t2], ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
  · intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · rw [e0]; exact Hd.var _ 0 _ _
  · rw [e1]; exact Hd.var _ 1 _ _
  · rw [e2]; exact Hd.var _ 2 _ _

theorem lf1_sound (rel md : ℕ) {b : Bx} (h : lf1 rel md b = true) {p0 p1 p2 : ℝ} (hp : InB b p0 p1 p2) : md ≤ 5 ∧ Leaf1 rel md p0 p1 p2 := by
  obtain ⟨z, hz, h0, h1, h2⟩ := hp.pt
  have h' := and_t (show (and (Nat.ble md 5) (leaf1 rel md (RM.var 0 b.c0 b.h0) (RM.var 1 b.c1 b.h1) (RM.var 2 b.c2 b.h2))) = true from h)
  exact ⟨Nat.le_of_ble_eq_true h'.1, leaf1_sound hz h0 h1 h2 rel md h'.2⟩

theorem lfC_sound (ch ep : Bool) (rel md : ℕ) {b : Bx} (h : lfC ch ep rel md b = true) {p0 p1 p2 : ℝ} (hp : InB b p0 p1 p2) (h0 : 0 < p0)
    (h1 : ch = true → 0 < p1) : md ≤ 5 ∧ LeafC ch ep rel md p0 p1 p2 := by
  obtain ⟨z, hz, e0, e1, e2⟩ := hp.pt
  have h' := and_t (show (and (Nat.ble md 5) (leafC ch ep rel md (RM.var 0 b.c0 b.h0) (RM.var 1 b.c1 b.h1) (RM.var 2 b.c2 b.h2))) = true from h)
  exact ⟨Nat.le_of_ble_eq_true h'.1, leafC_sound hz ch ep e0 e1 e2 h0 h1 rel md h'.2⟩

theorem half_lo {p : ℝ} {c : ℤ} {h : ℕ} (he : h % 2 = 0) (hp : |p * 2 ^ 40 - (c : ℝ)| ≤ (h : ℝ)) (hc : p * 2 ^ 40 ≤ c) :
    |p * 2 ^ 40 - ((isub c (Int.ofNat (Nat.div h 2)) : ℤ) : ℝ)| ≤ ((Nat.div h 2 : ℕ) : ℝ) := by
  obtain ⟨k, hk⟩ : ∃ k, h = 2 * k := ⟨h / 2, by omega⟩
  have e : Nat.div h 2 = k := by show h / 2 = k; omega
  rw [e, isub_eq, Int.ofNat_eq_natCast]
  rw [hk] at hp
  push_cast at hp ⊢
  have := abs_le.mp hp
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem half_up {p : ℝ} {c : ℤ} {h : ℕ} (he : h % 2 = 0) (hp : |p * 2 ^ 40 - (c : ℝ)| ≤ (h : ℝ)) (hc : c ≤ p * 2 ^ 40) :
    |p * 2 ^ 40 - ((iadd c (Int.ofNat (Nat.div h 2)) : ℤ) : ℝ)| ≤ ((Nat.div h 2 : ℕ) : ℝ) := by
  obtain ⟨k, hk⟩ : ∃ k, h = 2 * k := ⟨h / 2, by omega⟩
  have e : Nat.div h 2 = k := by show h / 2 = k; omega
  rw [e, iadd_eq, Int.ofNat_eq_natCast]
  rw [hk] at hp
  push_cast at hp ⊢
  have := abs_le.mp hp
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- the two halves cover the box -/
theorem InB.cut {b : Bx} {i : ℕ} (he : Bx.ev b i = true) {p0 p1 p2 : ℝ} (h : InB b p0 p1 p2) : InB (b.lo i) p0 p1 p2 ∨ InB (b.up i) p0 p1 p2 := by
  unfold Bx.ev at he
  unfold Bx.lo Bx.up
  obtain ⟨h0, h1, h2⟩ := h
  cases e0 : Nat.beq i 0
  · cases e1 : Nat.beq i 1
    · rw [e0, e1] at he
      have he' : b.h2 % 2 = 0 := Nat.eq_of_beq_eq_true he
      rcases le_total (p2 * 2 ^ 40) (b.c2 : ℝ) with h3 | h3
      · exact Or.inl ⟨h0, h1, half_lo he' h2 h3⟩
      · exact Or.inr ⟨h0, h1, half_up he' h2 h3⟩
    · rw [e0, e1] at he
      have he' : b.h1 % 2 = 0 := Nat.eq_of_beq_eq_true he
      rcases le_total (p1 * 2 ^ 40) (b.c1 : ℝ) with h3 | h3
      · exact Or.inl ⟨h0, half_lo he' h1 h3, h2⟩
      · exact Or.inr ⟨h0, half_up he' h1 h3, h2⟩
  · rw [e0] at he
    have he' : b.h0 % 2 = 0 := Nat.eq_of_beq_eq_true he
    rcases le_total (p0 * 2 ^ 40) (b.c0 : ℝ) with h3 | h3
    · exact Or.inl ⟨half_lo he' h0 h3, h1, h2⟩
    · exact Or.inr ⟨half_up he' h0 h3, h1, h2⟩

/-- a passed tree: every point of its box lies in a passed leaf -/
theorem run_sound (lf : ℕ → Bx → Bool) : ∀ (n x : ℕ) (b : Bx) (y : ℕ), run lf n x b = some y → ∀ p0 p1 p2 : ℝ, InB b p0 p1 p2 →
    ∃ (md : ℕ) (b' : Bx), md < 8 ∧ lf md b' = true ∧ InB b' p0 p1 p2 := by
  intro n
  induction n with
  | zero => intro x b y h; exact absurd h (by simp [run])
  | succ n ih =>
    intro x b y h p0 p1 p2 hp
    have h1 : (cond (Nat.blt (Nat.mod x 16) 8) (cond (lf (Nat.mod x 16) b) (some (Nat.div x 16)) none)
        (cond (Bx.ev b (Nat.sub (Nat.mod x 16) 8))
          (Option.bind (run lf n (Nat.div x 16) (b.lo (Nat.sub (Nat.mod x 16) 8))) fun y => run lf n y (b.up (Nat.sub (Nat.mod x 16) 8)))
          none)) = some y := h
    cases h2 : Nat.blt (Nat.mod x 16) 8
    · rw [h2, Bool.cond_false] at h1
      cases h3 : Bx.ev b (Nat.sub (Nat.mod x 16) 8)
      · rw [h3, Bool.cond_false] at h1; exact absurd h1 (by simp)
      · rw [h3, Bool.cond_true] at h1
        obtain ⟨w, hw, hw2⟩ := Option.bind_eq_some_iff.mp h1
        rcases hp.cut h3 with h4 | h4
        · exact ih _ _ _ hw p0 p1 p2 h4
        · exact ih _ _ _ hw2 p0 p1 p2 h4
    · rw [h2, Bool.cond_true] at h1
      cases h3 : lf (Nat.mod x 16) b
      · rw [h3, Bool.cond_false] at h1; exact absurd h1 (by simp)
      · exact ⟨Nat.mod x 16, b, by simpa using h2, h3, hp⟩

theorem runOk_sound {lf : ℕ → Bx → Bool} {n x : ℕ} {b : Bx} (h : runOk lf n x b = true) {p0 p1 p2 : ℝ} (hp : InB b p0 p1 p2) :
    ∃ (md : ℕ) (b' : Bx), md < 8 ∧ lf md b' = true ∧ InB b' p0 p1 p2 := by
  unfold runOk at h
  cases h1 : run lf n x b with
  | none => rw [h1] at h; exact absurd h (by simp)
  | some y => exact run_sound lf n x b y h1 p0 p1 p2 hp

/-! ## Covers -/

/-- `Q` holds at every point of the box -/
def Cov (Q : ℝ → ℝ → ℝ → Prop) (b : Bx) : Prop := ∀ p0 p1 p2 : ℝ, InB b p0 p1 p2 → Q p0 p1 p2

theorem Cov.cut {Q : ℝ → ℝ → ℝ → Prop} {b : Bx} (i : ℕ) (he : Bx.ev b i = true) (h1 : Cov Q (b.lo i)) (h2 : Cov Q (b.up i)) : Cov Q b :=
  fun p0 p1 p2 hp => (hp.cut he).elim (h1 p0 p1 p2) (h2 p0 p1 p2)

theorem Cov.mono {Q Q' : ℝ → ℝ → ℝ → Prop} (h : ∀ p0 p1 p2, Q p0 p1 p2 → Q' p0 p1 p2) {b : Bx} (hc : Cov Q b) : Cov Q' b :=
  fun p0 p1 p2 hp => h _ _ _ (hc p0 p1 p2 hp)

/-- some leaf of chart 1 holds at the point -/
def At1 (rel : ℕ) (T a b : ℝ) : Prop := ∃ md ≤ 5, Leaf1 rel md T a b
/-- some leaf of chart 3 or 4 holds at the point, if its bases are positive -/
def AtC (ch ep : Bool) (rel : ℕ) (x y b : ℝ) : Prop := 0 < x → (ch = true → 0 < y) → ∃ md ≤ 5, LeafC ch ep rel md x y b

theorem Cov.one {rel n x : ℕ} {b : Bx} (h : runOk (lf1 rel) n x b = true) : Cov (At1 rel) b := by
  intro T a b' hp
  obtain ⟨md, b1, h1, h2, h3⟩ := runOk_sound h hp
  exact ⟨md, lf1_sound rel md h2 h3⟩

theorem Cov.ch {ch ep : Bool} {rel n x : ℕ} {b : Bx} (h : runOk (lfC ch ep rel) n x b = true) : Cov (AtC ch ep rel) b := by
  intro x y b' hp hx hy
  obtain ⟨md, b1, h1, h2, h3⟩ := runOk_sound h hp
  exact ⟨md, lfC_sound ch ep rel md h2 h3 hx hy⟩

end KS

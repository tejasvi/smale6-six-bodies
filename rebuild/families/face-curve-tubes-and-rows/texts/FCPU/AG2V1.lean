import FCPU.RowV1
import OLFP.AG2V2

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 4000000

/-!
# FCPU.AG2V1 (b3Asm2, 2026-12-24): PARTS OF A LEAF OVER A PAIR TUBE OF THE CHART AG2

**`on`** : text of oldL3a's `OLFP.AG2.hit` with the rectangles of the part (`FCPU.part_sound`) in place of those of the whole tube; the hypothesis `KT2 K` is that of the old tube.  Standard axioms only.
-/

namespace FCPU.AG2

open FCF FCF.Rc FCF.R2 FCF.Link.AG2 FCF.ChRow2.AG2 FCPL OLFP MixTMS MixTM5 MixTMKits5 MixHoTM.KG MixHoTM.Eval Filter Topology Asymptotics OLFP.AG2 MixTM5 MixTMS FCF.Rc FCPL OLFP

/-- **a part of a leaf over a pair tube that stands**: the tube theorem `c<i>_tube` as it is, level 1 `L1`, the Boolean of the part, the kill of the old tube -/
theorem on {rc uc vc : List DC} {prog2 : List MixHoTM.V0.Ins} {out2 : List ℕ} (D : PairData rc uc vc FCPL.One.AG2.prog FCPL.One.AG2.out prog2 out2) {KR KC : PK} (hS : KR.S = 64) {pc h : List ℤ} {rR rI : List ℕ} {X : List CT}
    {T : List (ℤ × ℤ × ℤ × ℤ)} {rs : List ℕ} (htube : ∃ f : (Fin 3 → ℝ) → (Fin 11 → ℂ), ZFam (PZ 11 prog2 out2) (boxP KR.S pc h) f ∧
      (∀ p ∈ boxP KR.S pc h, (p, f p) ∈ tubeP KR KC 11 pc h rR rI X) ∧
      (∀ p ∈ boxP KR.S pc h, ∀ x, (p, x) ∈ tubeP KR KC 11 pc h rR rI X → PZ 11 prog2 out2 p x → x = f p) ∧
      ∀ p ∈ boxP KR.S pc h, ∀ v : ℂ, v ^ 2 = f p 0 * v - f p 1 → PZ 6 FCPL.One.AG2.prog FCPL.One.AG2.out (truP rc uc p) (linX vc p (f p) v) ∧ (∀ j : Fin 6, FCPL.InR (tG T j) (linX vc p (f p) v j)) ∧ NZ rs (truP rc uc p) (linX vc p (f p) v))
    {K2 : PK} (hK2 : LOK K2) (hS2 : K2.S = 64) {W : WB} {XL : List CT} (hL : L1 KR KC K2 pc h W rc uc vc rR rI X XL) (hrs : (rs.contains 1 && rs.contains 2) = true) {s : ℕ} {b : SB} {M : MB}
    {rx : RR} {y : Rw} (hc : partB (fun X Q P => frG2 X Q P) K2 s 6 W b M XL y rx = true) {K J : ℝ → ℝ → ℝ → ℂ → Tup → Prop} (hK : KT2 K rc uc vc prog2 out2 KR KC pc h rR rI X) (hJ : JOK true J) :
    OnTube 6 rc uc true K J y rx (pc, h) := by
  rw [FCPL.OneEq.AG2.prog_eq, FCPL.OneEq.AG2.out_eq] at D htube
  obtain ⟨f, h1, h2, -, h4⟩ := htube
  intro σ ρ u hσ a0 a1 r0 r1 u0 u1 hρ hr3 hp0
  have hpt := truP_pF rc uc σ ρ u
  set p := pF rc uc σ ρ u with hpd
  have p0 : p 0 = σ := rfl
  have hp : p ∈ boxP KR.S pc h := by rw [hS]; exact hp0
  have hz := h1.zero p hp
  simp only [Bool.and_eq_true] at hrs
  obtain ⟨w1, w2⟩ := hrs
  obtain ⟨v1, v2, e1, e2, hv⟩ := quad (f p 0) (f p 1)
  have hX := fun v (hv : v ^ 2 = f p 0 * v - f p 1) => part_sound hK2 hS2 hL (by norm_num) hc hσ a0 a1 r0 r1 u0 u1 hp (h2 p hp) hv
  have n1 : ∀ v, v ^ 2 = f p 0 * v - f p 1 → linX vc p (f p) v 1 ≠ 0 := fun v hv => nz_X1 (h4 p hp v hv).2.2 (List.contains_iff_mem.mp w1)
  have n2 : ∀ v, v ^ 2 = f p 0 * v - f p 1 → linX vc p (f p) v 2 ≠ 0 := fun v hv => nz_X2 (h4 p hp v hv).2.2 (List.contains_iff_mem.mp w2)
  have M : ∀ v, v ^ 2 = f p 0 * v - f p 1 → FL true (σ ^ 6) ρ u (Complex.I + ((ρ : ℝ) : ℂ) ^ 2 * f p 2) (z (ptN false σ ρ u) (linX vc p (f p) v)) ∧ rx.mem (Xr ρ (Complex.I + ((ρ : ℝ) : ℂ) ^ 2 * f p 2)) ∧ FCF.R2.InR y ρ (z (ptN false σ ρ u) (linX vc p (f p) v)) ∧
      K (σ ^ 6) ρ u (Complex.I + ((ρ : ℝ) : ℂ) ^ 2 * f p 2) (z (ptN false σ ρ u) (linX vc p (f p) v)) := by
    intro v hv
    have z1 := (h4 p hp v hv).1
    have nn := (h4 p hp v hv).2.2
    rw [hpt] at z1 nn
    obtain ⟨XX, Q, P, hc', hX', hQ, hP⟩ := hX v hv
    obtain ⟨m1, m2, m3⟩ := memb hc' hσ rfl hρ hr3 z1 hX' hQ hP (n1 v hv) (n2 v hv)
    have ea : extE (linX vc p (f p) v) 0 = f p 2 := by simp [extE, linX]
    rw [ea] at m1 m2
    refine ⟨m1, m2, m3, ?_⟩
    exact hK p hp (f p) (h2 p hp) hz v hv σ ρ u hpt hσ hρ hr3
  obtain ⟨a1, a2, a3, a4⟩ := M v1 e1
  obtain ⟨b1, -, b3, b4⟩ := M v2 e2
  refine ⟨_, _, _, a1, b1, a2, a3, b3, a4, b4, ?_⟩
  rcases hv with hv | ⟨hv, hq⟩
  · left
    rw [linX_eq, linX_eq]
    exact dif (p := ptN false σ ρ u) hσ hρ rfl hv
  · right
    subst hv
    refine ⟨rfl, ?_⟩
    have hO : ∀ j < 6, (fun v => (MixHoTM.Chk.progSys 3 6 WCDF1.SEAM.K1.F1AG2t.prog WCDF1.SEAM.K1.F1AG2t.out (parP (ptN false σ ρ u))).F (extE (lin ![f p 2, FCPL.polC vc ((p 0 : ℝ) : ℂ), f p 3, f p 5, f p 7, f p 9] ![0, 1, f p 4, f p 6, f p 8, f p 10] v)) j) =O[𝓝 v1] fun v => (v - v1) ^ 2 := by
      intro j hj
      have k := pair_bigO D hz e1 hj
      rw [hpt] at k
      simp only [hq, linX_eq] at k
      exact k
    have q1 : fam.rho2p (XP (ptN false σ ρ u)) = σ ^ 6 := by
      show (XP (ptN false σ ρ u)) 0 ^ 6 = σ ^ 6
      rw [XP_0]; rfl
    have q3 : fam.rho3p (XP (ptN false σ ρ u)) = rS true (σ ^ 6) ρ u := by
      show r3A 6 (XP (ptN false σ ρ u)) = _
      unfold r3A rS
      rw [XP_0, XP_1, XP_2, ptN_0, ptN_1, ptN_2]
      try simp only [Bool.cond_true, Bool.cond_false]
      try ring
    have q4 : fam.tauOf (XP (ptN false σ ρ u)) = tS true (σ ^ 6) ρ u := by
      show tauA 6 (XP (ptN false σ ρ u)) = _
      unfold tauA tS
      rw [XP_0, XP_1, XP_2, ptN_0, ptN_1, ptN_2]
      try simp only [Bool.cond_true, Bool.cond_false]
      try ring
    have zl := (h4 p hp v1 e1).1
    rw [hpt, linX_eq] at zl
    have nl := n1 v1 e1
    rw [linX_eq] at nl
    have fl := a1.2
    rw [linX_eq] at fl ⊢
    exact jetJ hJ (p := ptN false σ ρ u) q1 q3 q4 rfl hσ hρ (by show 0 < fam.rho3p _; rw [q3]; exact hr3) rfl rfl nl hO zl fl.1 fl.2

end FCPU.AG2

#print axioms FCPU.AG2.on

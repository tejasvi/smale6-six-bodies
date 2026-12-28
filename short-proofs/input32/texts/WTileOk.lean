import WTile1
import WKind12
import PTMDigitFacts_v1
noncomputable section

set_option autoImplicit false

/-!
# WTileOk.lean: one passed tile test `tileOk ly ns T = true`, both flags

The base is `Fin 2 → ℝ` (parameters `x2 = p 0`, `x3 = p 1`), the fibre `Fin 7 → ℂ` holds `(W2, W3, v02, v12, v03, v13, v23)`.

* `ZE`: the closed set of zeros of the seven equations `E7` over real parameters.
* `tA ly L T`: the tile as an abstract tile of `WTile1.lean`: the box `x2c ± hw2`, `x3c ± hw3` in units `2^-SC`, the centre
  polynomials of any degree, outer radii `rad`, inner radii `inr`.
* `tileOk_good`: the tile test gives existence within the inner radii and uniqueness within the outer radii over EVERY point
  of the box, for polynomials of any degree and any layout.
* `tileOk_kill`: every zero in the tube is the collinear one, or the real kite, or has real `W2`, `W3`, or does not come
  from a solution with positive masses in scope.
* `tileOk_nz`: with the flag `ns = true` moreover `d0 ≠ 0` and `d1 ≠ 0` on the whole tube.
-/

namespace F7W

open PTM PT PTM.Kill Finset Complex HpureVirialExterior WT

/-- the zeros of the seven equations over real parameters -/
def ZE : Set (Pt (Fin 2 → ℝ) 7) := {w | ∀ i < 7, E7 ((w.1 0 : ℝ) : ℂ) ((w.1 1 : ℝ) : ℂ) w.2 i = 0}

theorem continuous_E7 (i : ℕ) :
    Continuous fun w : Pt (Fin 2 → ℝ) 7 => E7 ((w.1 0 : ℝ) : ℂ) ((w.1 1 : ℝ) : ℂ) w.2 i := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | i
  · show Continuous fun w : Pt (Fin 2 → ℝ) 7 =>
      w.2 2 ^ 2 * ((I - ((w.1 0 : ℝ) : ℂ)) * (I - w.2 0)) + 4
    fun_prop
  · show Continuous fun w : Pt (Fin 2 → ℝ) 7 =>
      w.2 3 ^ 2 * ((-I - ((w.1 0 : ℝ) : ℂ)) * (-I - w.2 0)) + 4
    fun_prop
  · show Continuous fun w : Pt (Fin 2 → ℝ) 7 =>
      w.2 4 ^ 2 * ((I - ((w.1 1 : ℝ) : ℂ)) * (I - w.2 1)) + 4
    fun_prop
  · show Continuous fun w : Pt (Fin 2 → ℝ) 7 =>
      w.2 5 ^ 2 * ((-I - ((w.1 1 : ℝ) : ℂ)) * (-I - w.2 1)) + 4
    fun_prop
  · show Continuous fun w : Pt (Fin 2 → ℝ) 7 =>
      w.2 6 ^ 2 * ((((w.1 0 : ℝ) : ℂ) - ((w.1 1 : ℝ) : ℂ)) * (w.2 0 - w.2 1)) + 4
    fun_prop
  · show Continuous fun w : Pt (Fin 2 → ℝ) 7 => d1v ((w.1 0 : ℝ) : ℂ) ((w.1 1 : ℝ) : ℂ) w.2 * (w.2 2 ^ 3 - w.2 4 ^ 3) -
      d0v ((w.1 0 : ℝ) : ℂ) ((w.1 1 : ℝ) : ℂ) w.2 * (w.2 3 ^ 3 - w.2 5 ^ 3)
    unfold d1v d0v iBv
    fun_prop
  · show Continuous fun w : Pt (Fin 2 → ℝ) 7 => iBv ((w.1 0 : ℝ) : ℂ) ((w.1 1 : ℝ) : ℂ) w.2 *
      (w.2 2 ^ 3 * w.2 5 ^ 3 - w.2 6 ^ 3) - Nv ((w.1 0 : ℝ) : ℂ) ((w.1 1 : ℝ) : ℂ) w.2 *
      (w.2 2 ^ 3 + w.2 5 ^ 3 - w.2 6 ^ 3 - 1)
    unfold Nv d1v d0v iBv
    fun_prop
  · exact continuous_const

theorem isClosed_ZE : IsClosed ZE := by
  have e : ZE = ⋂ i ∈ {i : ℕ | i < 7}, {w | E7 ((w.1 0 : ℝ) : ℂ) ((w.1 1 : ℝ) : ℂ) w.2 i = 0} := by
    ext w
    simp [ZE]
  rw [e]
  exact isClosed_biInter fun i _ => isClosed_eq (continuous_E7 i) continuous_const

/-- the layout as the semantics reads it: two base variables, total degree `ly.d` -/
def layL (ly : Lay) : SL 2 := ⟨ly.s, ly.SC, fun _ => 2 * ly.d + 1, Kset 2 ly.d⟩
def layR (ly : Lay) : Finset (Fin 2 → ℕ) := dataRange (fun _ : Fin 2 => 2 * ly.d + 1) ly.NKpos

/-- every checked layout with two base variables has the digit facts that the proofs use -/
theorem facts_of_layOK {ly : Lay} (h : layOK ly = true) (hn : ly.n = 2) (hd : 1 ≤ ly.d) (hK : ly.NK ≤ 2 ^ 10) :
    DigitFacts ly (layL ly) (layR ly) := by
  have h1 := digitFacts_of_layOK ly h hK hd
  obtain ⟨n, d, SC, s, NK, NKpos, NFpos, VSH, ONE, HALF, MS, TOPK, ONESF, BIASF, ONESK, BIASKF, KEEPF, BIASK, KEEPALL,
    HIGH, BAD⟩ := ly
  simp only at hn
  subst hn
  exact h1

section two

variable {ly : Lay} {L : SL 2} {R : Finset (Fin 2 → ℕ)}

/-- the base point of the polynomials that belongs to the parameters `p` -/
noncomputable def toB (L : SL 2) (T : WTile) (p : Fin 2 → ℝ) : ℕ → ℂ :=
  bp ((p 0 * 2 ^ L.SC - T.x2c) / T.hw2) ((p 1 * 2 ^ L.SC - T.x3c) / T.hw3)

/-- corners of the box of a tile -/
noncomputable def tLo (L : SL 2) (T : WTile) : Fin 2 → ℝ :=
  ![((T.x2c - T.hw2 : ℤ) : ℝ) / 2 ^ L.SC, ((T.x3c - T.hw3 : ℤ) : ℝ) / 2 ^ L.SC]
noncomputable def tHi (L : SL 2) (T : WTile) : Fin 2 → ℝ :=
  ![((T.x2c + T.hw2 : ℤ) : ℝ) / 2 ^ L.SC, ((T.x3c + T.hw3 : ℤ) : ℝ) / 2 ^ L.SC]

/-- the tile as an abstract tile -/
noncomputable def tA (ly : Lay) (L : SL 2) (T : WTile) : ATile (Fin 2 → ℝ) 7 where
  box := Set.Icc (tLo L T) (tHi L T)
  c := fun p => cenT ly L T (toB L T p)
  r := fun i => (T.rad.getD i 0 : ℝ) / 2 ^ L.SC
  q := fun i => (T.inr.getD i 0 : ℝ) / 2 ^ L.SC

theorem lin_mem {x c h s : ℝ} (hs : 0 < s) (hh : 0 < h) (h1 : (c - h) / s ≤ x) (h2 : x ≤ (c + h) / s) :
    |(x * s - c) / h| ≤ 1 := by
  rw [abs_div, abs_of_pos hh, div_le_one hh, abs_le]
  rw [div_le_iff₀ hs] at h1
  rw [le_div_iff₀ hs] at h2
  constructor <;> linarith

theorem lin_back {x c h s : ℝ} (hs : 0 < s) (hh : 0 < h) : (c + h * ((x * s - c) / h)) / s = x := by
  field_simp
  ring

theorem toB_mem {T : WTile} (h2 : 1 ≤ T.hw2) (h3 : 1 ≤ T.hw3) {p : Fin 2 → ℝ} (hp : p ∈ (tA ly L T).box) :
    toB L T p ∈ PR := by
  have hh2 : (0 : ℝ) < T.hw2 := by exact_mod_cast h2
  have hh3 : (0 : ℝ) < T.hw3 := by exact_mod_cast h3
  have hs : (0 : ℝ) < 2 ^ L.SC := by positivity
  obtain ⟨h4, h5⟩ := hp
  have a0 := h4 0
  have a1 := h4 1
  have b0 := h5 0
  have b1 := h5 1
  simp only [tLo, tHi, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_sub, Int.cast_add] at a0 a1 b0 b1
  exact ⟨_, _, lin_mem hs hh2 a0 b0, lin_mem hs hh3 a1 b1, rfl⟩

theorem X2_toB {T : WTile} (h2 : 1 ≤ T.hw2) (p : Fin 2 → ℝ) : X2 L T (toB L T p) = ((p 0 : ℝ) : ℂ) := by
  have hh2 : (0 : ℝ) < T.hw2 := by exact_mod_cast h2
  rw [toB, X2_bp, lin_back (by positivity) hh2]

theorem X3_toB {T : WTile} (h3 : 1 ≤ T.hw3) (p : Fin 2 → ℝ) : X3 L T (toB L T p) = ((p 1 : ℝ) : ℂ) := by
  have hh3 : (0 : ℝ) < T.hw3 := by exact_mod_cast h3
  rw [toB, X3_bp, lin_back (by positivity) hh3]

theorem continuous_toB (L : SL 2) (T : WTile) (i : ℕ) : Continuous fun p : Fin 2 → ℝ => toB L T p i := by
  unfold toB bp
  split_ifs
  · exact Complex.continuous_ofReal.comp (by fun_prop)
  · exact Complex.continuous_ofReal.comp (by fun_prop)
  · exact continuous_const

/-- **The Krawczyk part**: one zero over every point of the box. -/
theorem tA_good (D : DigitFacts ly L R) {T : WTile} (h2 : 1 ≤ T.hw2) (h3 : 1 ≤ T.hw3)
    (h : tubeOk ly T (pinsOf ly T.x2c T.hw2 T.x3c T.hw3) = true) : (tA ly L T).Good ZE := by
  obtain ⟨hq, hz⟩ := tubeOk_sound D PR_sub T h
  refine ⟨isCompact_Icc, ?_, hq, ?_, ?_⟩
  · exact continuous_pi fun i => continuous_cenL ly L T.cen i (continuous_toB L T)
  · intro p hp
    obtain ⟨z, hz1, hz2, -⟩ := hz _ (toB_mem h2 h3 hp)
    rw [X2_toB h2, X3_toB h3] at hz1
    exact ⟨z, hz1, hz2⟩
  · intro p hp z w hz0 hw0 hzt hwt
    obtain ⟨z', -, -, hu⟩ := hz _ (toB_mem h2 h3 hp)
    rw [X2_toB h2, X3_toB h3] at hu
    rw [hu z hzt hz0, hu w hwt hw0]

/-- what a tile says about a zero `z` over the real parameters `x`, `y` -/
def Kill (x y : ℝ) (z : Fin 7 → ℂ) : Prop :=
  (z 0 = x ∧ z 1 = y) ∨ (z 0 = -x ∧ z 1 = -y) ∨ ((z 0).im = 0 ∧ (z 1).im = 0) ∨
    ∀ s : KiteSol, s.InScope → s.x2 = x → s.x3 = y → kv s ≠ z

theorem tileOk_facts {ns : Bool} {T : WTile} (h : tileOk ly ns T = true) :
    1 ≤ T.hw2 ∧ 1 ≤ T.hw3 ∧ tubeOk ly T (pinsOf ly T.x2c T.hw2 T.x3c T.hw3) = true ∧
      kindOk ly T (pinsOf ly T.x2c T.hw2 T.x3c T.hw3) = true ∧
      (ns = true → nzOk ly T (pinsOf ly T.x2c T.hw2 T.x3c T.hw3) = true) := by
  simp only [tileOk, Bool.and_eq_true, ile_eq, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, h4, fun hns => ?_⟩
  rw [hns] at h5
  exact h5

/-- **One passed tile test: a zero within the inner radii, at most one within the outer radii, over every point of the box.**
Any layout, any degree of the centres and of the matrix, both flags. -/
theorem tileOk_good (D : DigitFacts ly L R) {ns : Bool} {T : WTile} (h : tileOk ly ns T = true) : (tA ly L T).Good ZE := by
  obtain ⟨h2, h3, h4, -, -⟩ := tileOk_facts h
  exact tA_good D h2 h3 h4

theorem tubeOk_len {T : WTile} {pn : List CM} (h : tubeOk ly T pn = true) :
    (mkAll ly T.cen).2 = true ∧ T.cen.length = 7 ∧ T.rad.length = 7 := by
  obtain ⟨h1, h2, h3, -⟩ := tubeOk_facts h
  obtain ⟨-, -, -, hrad, -⟩ := (shapeOK_iff _ F7O F7JO T.rad T.Y).mp h1
  exact ⟨h3, h2, hrad⟩

/-- **The flag `ns`**: `d0 ≠ 0` and `d1 ≠ 0` on the whole tube. -/
theorem tileOk_nz (D : DigitFacts ly L R) {T : WTile} (h : tileOk ly true T = true) {p : Fin 2 → ℝ}
    (hp : p ∈ (tA ly L T).box) {z : Fin 7 → ℂ} (hz : (tA ly L T).InTube p z) :
    d0v ((p 0 : ℝ) : ℂ) ((p 1 : ℝ) : ℂ) z ≠ 0 ∧ d1v ((p 0 : ℝ) : ℂ) ((p 1 : ℝ) : ℂ) z ≠ 0 := by
  obtain ⟨h2, h3, h4, -, h5⟩ := tileOk_facts h
  obtain ⟨c1, c2, c3⟩ := tubeOk_len h4
  have := nzOk_sound D T c1 c2 c3 (h5 rfl) (toB_mem h2 h3 hp) hz
  rwa [X2_toB h2, X3_toB h3] at this

/-- **The exclusion**: what one passed tile test says about every zero in the tube. Both flags, kinds 0, 1, 2, 3, 5. -/
theorem tileOk_kill (D : DigitFacts ly L R) {ns : Bool} {T : WTile} (h : tileOk ly ns T = true) {p : Fin 2 → ℝ}
    (hp : p ∈ (tA ly L T).box) {z : Fin 7 → ℂ} (hz : (p, z) ∈ ZE) (hin : (tA ly L T).InTube p z) :
    Kill (p 0) (p 1) z := by
  have hg := tileOk_good D h
  obtain ⟨h2, h3, h4, h5, -⟩ := tileOk_facts h
  obtain ⟨c1, c2, c3⟩ := tubeOk_len h4
  have hb := toB_mem (ly := ly) h2 h3 hp
  unfold kindOk at h5
  cases k3 : Nat.beq T.kind 3 with
  | true =>
    simp only [k3, cond_true, Bool.and_eq_true] at h5
    obtain ⟨m1, m2⟩ := h5
    have hn := nzOk_sound D T c1 c2 c3 m2 hb hin
    rw [X2_toB h2, X3_toB h3] at hn
    obtain ⟨z', hz', hin'⟩ := hg.ex p hp
    have hzz : z = z' := hg.uniq p hp z z' hz hz' hin (hin'.inTube hg)
    subst hzz
    have hs : (tA ly L T).InTube p (sg z) := mirOk_sound D T c1 m1 hb hin'
    have hsz : (p, sg z) ∈ ZE := E7_sg (p 0) (p 1) z hz hn.1 hn.2
    have e := hg.uniq p hp (sg z) z hsz hz hs hin
    have e0 : (starRingEnd ℂ) (z 0) = z 0 := congrFun e 0
    have e1 : (starRingEnd ℂ) (z 1) = z 1 := congrFun e 1
    exact Or.inr (Or.inr (Or.inl ⟨Complex.conj_eq_iff_im.mp e0, Complex.conj_eq_iff_im.mp e1⟩))
  | false =>
    simp only [k3, cond_false] at h5
    cases k1 : Nat.beq T.kind 1 with
    | true =>
      simp only [k1, cond_true] at h5
      obtain ⟨w, w1, w2, w3, w4⟩ := colOk_sound D T c1 h5 hb
      rw [X2_toB h2, X3_toB h3] at w2
      rw [X2_toB h2] at w3
      rw [X3_toB h3] at w4
      obtain rfl := hg.uniq p hp z w hz w2 hin w1
      exact Or.inl ⟨w3, w4⟩
    | false =>
      simp only [k1, cond_false] at h5
      cases k2 : Nat.beq T.kind 2 with
      | true =>
        simp only [k2, cond_true] at h5
        obtain ⟨w, w1, w2, w3, w4⟩ := kiteOk_sound D T c1 h5 hb
        rw [X2_toB h2, X3_toB h3] at w2
        rw [X2_toB h2] at w3
        rw [X3_toB h3] at w4
        obtain rfl := hg.uniq p hp z w hz w2 hin w1
        exact Or.inr (Or.inl ⟨w3, w4⟩)
      | false =>
        simp only [k2, cond_false, Bool.and_eq_true] at h5
        refine Or.inr (Or.inr (Or.inr fun s hsc hx hy hs => ?_))
        refine killOk_sound D T c1 c2 c3 h5.2 hb hin s hsc ?_ ?_ hs
        · rw [X2_toB h2, hx]
        · rw [X3_toB h3, hy]

end two

end F7W

#print axioms F7W.tileOk_good
#print axioms F7W.tileOk_kill
#print axioms F7W.tileOk_nz

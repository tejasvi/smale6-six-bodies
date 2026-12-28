import GTree
import WSheet
noncomputable section

set_option autoImplicit false

/-!
# GSound.lean: the tile test is sound for ANY system, ANY number of parameters and unknowns, ANY degree

A new customer gives data (programs of the equations and of the exclusions) and proves two things about them:

* `Pins`: the pins (constants and simple functions of the parameters that the programs use) are continuous, and the models that
  the test makes for them over a box are right.
* `Means`: what the outputs of the program of the equations are, as functions `F p z i` (up to factors that are not zero).

Then, for the closed set `ZF F` of zeros:
* `gt_good`: a passed test `tubeOkG` gives over EVERY point of the box a zero within the inner radii and at most one within the
  outer radii.
* `gt_dir`: a passed exclusion `dirOk` gives `Re ((p + i q) n conj e) < 0` on the whole tube, `[n, e]` the outputs of the program.
* `gt_nz`: a passed test `nzAll` says that no output of the program has a zero on the tube.
-/

namespace GK

open PTM PT PTM.Kill Finset Complex F7W WT

/-! ## The base: `n` real parameters -/

section base

variable {n : ℕ}

/-- the base point of the engine that belongs to the real numbers `u i` -/
noncomputable def bpn (u : Fin n → ℝ) : ℕ → ℂ := fun i => if h : i < n then ((u ⟨i, h⟩ : ℝ) : ℂ) else 0

/-- the real base points with `|u i| ≤ 1` -/
def PRn (n : ℕ) : Set (ℕ → ℂ) := {b | ∃ u : Fin n → ℝ, (∀ i, |u i| ≤ 1) ∧ b = bpn u}

theorem bpn_apply (u : Fin n → ℝ) (i : Fin n) : bpn u i = ((u i : ℝ) : ℂ) := by
  unfold bpn
  rw [dite_eq_left i.isLt]

theorem PRn_sub : PRn n ⊆ PD n := by
  rintro b ⟨u, hu, rfl⟩ i hi
  rw [show bpn u i = ((u ⟨i, hi⟩ : ℝ) : ℂ) from bpn_apply u ⟨i, hi⟩, Complex.norm_real]
  exact hu ⟨i, hi⟩

theorem PRn_real : ∀ b ∈ PRn n, ∀ i < n, (b i).im = 0 := by
  rintro b ⟨u, -, rfl⟩ i hi
  rw [show bpn u i = ((u ⟨i, hi⟩ : ℝ) : ℂ) from bpn_apply u ⟨i, hi⟩]
  exact Complex.ofReal_im _

/-- the layout as the semantics reads it: `n` base variables, total degree `ly.d` -/
def layLn (ly : Lay) (n : ℕ) : SL n := ⟨ly.s, ly.SC, fun _ => 2 * ly.d + 1, Kset n ly.d⟩
def layRn (ly : Lay) (n : ℕ) : Finset (Fin n → ℕ) := dataRange (fun _ : Fin n => 2 * ly.d + 1) ly.NKpos

/-- every checked layout has the digit facts that the proofs use -/
theorem factsN {ly : Lay} (h : layOK ly = true) (hn : ly.n = n) (hd : 1 ≤ ly.d) (hK : ly.NK ≤ 2 ^ 10) :
    DigitFacts ly (layLn ly n) (layRn ly n) := by
  have h1 := digitFacts_of_layOK ly h hK hd
  obtain ⟨n', d, SC, s, NK, NKpos, NFpos, VSH, ONE, HALF, MS, TOPK, ONESF, BIASF, ONESK, BIASKF, KEEPF, BIASK, KEEPALL,
    HIGH, BAD⟩ := ly
  simp only at hn
  subst hn
  exact h1

/-- the parameters over the base point `b` of a box `xc ± hw` -/
noncomputable def parOf (ly : Lay) (xc hw : List ℤ) (b : ℕ → ℂ) : Fin n → ℝ :=
  fun i => ((xc.getD i 0 : ℝ) + (hw.getD i 0 : ℝ) * (b i).re) / 2 ^ ly.SC

/-- the base point over the parameters `p` of a box `xc ± hw` -/
noncomputable def toBn (ly : Lay) (xc hw : List ℤ) (p : Fin n → ℝ) : ℕ → ℂ :=
  bpn (fun i => (p i * 2 ^ ly.SC - (xc.getD i 0 : ℝ)) / (hw.getD i 0 : ℝ))

/-- a point in units `2^-SC` -/
noncomputable def corN (ly : Lay) (n : ℕ) (l : List ℤ) : Fin n → ℝ := fun i => (l.getD i 0 : ℝ) / 2 ^ ly.SC

noncomputable def gLo (ly : Lay) (n : ℕ) (T : GT) : Fin n → ℝ :=
  fun i => ((T.xc.getD i 0 - T.hw.getD i 0 : ℤ) : ℝ) / 2 ^ ly.SC
noncomputable def gHi (ly : Lay) (n : ℕ) (T : GT) : Fin n → ℝ :=
  fun i => ((T.xc.getD i 0 + T.hw.getD i 0 : ℤ) : ℝ) / 2 ^ ly.SC

theorem boxOk_iff {T : GT} : boxOk n T = true ↔ T.xc.length = n ∧ T.hw.length = n ∧ ∀ h ∈ T.hw, 1 ≤ h := by
  simp only [boxOk, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, ile_eq, decide_eq_true_eq]

theorem hw_pos {T : GT} (h : boxOk n T = true) (i : Fin n) : (0 : ℝ) < (T.hw.getD i 0 : ℝ) := by
  obtain ⟨-, h2, h3⟩ := boxOk_iff.mp h
  have hi : (i : ℕ) < T.hw.length := by rw [h2]; exact i.isLt
  rw [List.getD_eq_getElem _ _ hi]
  have := h3 _ (List.getElem_mem hi)
  exact_mod_cast this

theorem toBn_mem {ly : Lay} {T : GT} (h : boxOk n T = true) {p : Fin n → ℝ} (hp : p ∈ Set.Icc (gLo ly n T) (gHi ly n T)) :
    toBn ly T.xc T.hw p ∈ PRn n := by
  refine ⟨_, fun i => ?_, rfl⟩
  have h1 := hp.1 i
  have h2 := hp.2 i
  simp only [gLo, gHi, Int.cast_sub, Int.cast_add] at h1 h2
  exact lin_mem (by positivity) (hw_pos h i) h1 h2

theorem parOf_toBn {ly : Lay} {T : GT} (h : boxOk n T = true) (p : Fin n → ℝ) :
    parOf ly T.xc T.hw (toBn ly T.xc T.hw p) = p := by
  funext i
  show ((T.xc.getD i 0 : ℝ) + (T.hw.getD i 0 : ℝ) * (toBn ly T.xc T.hw p i).re) / 2 ^ ly.SC = p i
  rw [toBn, bpn_apply, Complex.ofReal_re]
  exact lin_back (by positivity) (hw_pos h i)

theorem continuous_toBn (ly : Lay) (xc hw : List ℤ) (i : ℕ) : Continuous fun p : Fin n → ℝ => toBn ly xc hw p i := by
  unfold toBn bpn
  split_ifs with h
  · exact Complex.continuous_ofReal.comp (by fun_prop)
  · exact continuous_const

end base

/-! ## What a customer gives -/

variable {n m : ℕ}

/-- the pins: `pins ly xc hw` are the models over the box `xc ± hw` (with a guard), `pv p` the values at the parameters `p` -/
structure Pins (n : ℕ) (pins : Lay → List ℤ → List ℤ → List CM × Bool) (pv : (Fin n → ℝ) → List ℂ) : Prop where
  cont : ∀ k, Continuous fun p => (pv p).getD k 0
  hold : ∀ {ly : Lay} {R : Finset (Fin n → ℕ)}, DigitFacts ly (layLn ly n) R → ∀ xc hw : List ℤ, (pins ly xc hw).2 = true →
    ∀ k, Holds (layLn ly n) (PRn n) ((pins ly xc hw).1.getD k zero) (fun b => (pv (parOf ly xc hw b)).getD k 0)

/-- the outputs of the program of the equations are `F p z i`, up to factors that are not zero -/
def Means (S : Sys) (m : ℕ) (pv : (Fin n → ℝ) → List ℂ) (F : (Fin n → ℝ) → (Fin m → ℂ) → ℕ → ℂ) : Prop :=
  ∀ (SC : ℕ) (one : ℤ), (one : ℂ) = 2 ^ SC → ∀ (b : ℕ → ℂ) (p : Fin n → ℝ) (z : Fin m → ℂ), ∀ i < m,
    ∃ u : ℂ, u ≠ 0 ∧ semAt SC b (List.ofFn z) (pv p) (S.FP one) (S.FO.getD i 0) = u * F p z i

/-- the zeros of the equations over real parameters -/
def ZF (m : ℕ) (F : (Fin n → ℝ) → (Fin m → ℂ) → ℕ → ℂ) : Set (Pt (Fin n → ℝ) m) := {w | ∀ i < m, F w.1 w.2 i = 0}

theorem isClosed_ZF {F : (Fin n → ℝ) → (Fin m → ℂ) → ℕ → ℂ} (h : ∀ i < m, Continuous fun w : Pt (Fin n → ℝ) m => F w.1 w.2 i) :
    IsClosed (ZF m F) := by
  have e : ZF m F = ⋂ i ∈ {i : ℕ | i < m}, {w | F w.1 w.2 i = 0} := by
    ext w
    simp [ZF]
  rw [e]
  exact isClosed_biInter fun i hi => isClosed_eq (h i hi) continuous_const

theorem wf_of {n : ℕ} {prog : List Node}
    (h : (prog.all (fun nd => match nd with | .bv i => Nat.blt i n | _ => true)) = true) : ProgWF n prog := by
  intro nd hnd i e
  have h1 := List.all_eq_true.mp h nd hnd
  rw [e] at h1
  simpa [Nat.blt_eq] using h1

/-! ## The tile -/

variable {ly : Lay} {R : Finset (Fin n → ℕ)}

/-- the tile as an abstract tile with `m` unknowns over `n` parameters -/
noncomputable def tG (ly : Lay) (n m : ℕ) (T : GT) : ATile (Fin n → ℝ) m where
  box := Set.Icc (gLo ly n T) (gHi ly n T)
  c := fun p i => cenL ly (layLn ly n) T.g.cen i (toBn ly T.xc T.hw p)
  r := fun i => (T.g.rad.getD i 0 : ℝ) / 2 ^ ly.SC
  q := fun i => (T.g.inr.getD i 0 : ℝ) / 2 ^ ly.SC

theorem tubeOkG_facts {S : Sys} {T : GTile} {pn : List CM} (h : tubeOkG S ly T pn = true) :
    shapeOK S.m S.FO S.JO T.rad T.Y = true ∧ T.cen.length = S.m ∧ (mkAll ly T.cen).2 = true ∧
      (∀ r ∈ T.Y, (mkAll ly r).2 = true) ∧ (evalP ly (S.FP (Int.ofNat ly.ONE)) (mkAll ly T.cen).1 pn []).2 = true ∧
      (evalP ly (S.JP (Int.ofNat ly.ONE)) (List.zipWith adde (mkAll ly T.cen).1 T.rad) pn []).2 = true ∧
      ∀ i < S.m, rowCheckQ ly (S.FO.map (nodeAt (evalP ly (S.FP (Int.ofNat ly.ONE)) (mkAll ly T.cen).1 pn []).1))
        (S.JO.map (fun row => row.map (nodeAt (evalP ly (S.JP (Int.ofNat ly.ONE))
          (List.zipWith adde (mkAll ly T.cen).1 T.rad) pn []).1))) T.rad (T.inr.getD i 0)
        (mkAll ly (T.Y.getD i [])).1 i = true := by
  simp only [tubeOkG, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, getD_map_mkAll] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1, Nat.eq_of_beq_eq_true h2, h3, h4, h5, h6, h7⟩

theorem tubeOkG_len {S : Sys} {T : GTile} {pn : List CM} (h : tubeOkG S ly T pn = true) :
    (mkAll ly T.cen).2 = true ∧ T.cen.length = S.m ∧ T.rad.length = S.m := by
  obtain ⟨h1, h2, h3, -⟩ := tubeOkG_facts h
  obtain ⟨-, -, -, hrad, -⟩ := (shapeOK_iff _ S.FO S.JO T.rad T.Y).mp h1
  exact ⟨h3, h2, hrad⟩

/-- **The Krawczyk part for any system**, over any set `P` of base points. -/
theorem tubeOkG_sound {L : SL n} (D : DigitFacts ly L R) {P : Set (ℕ → ℂ)} (hP : P ⊆ PD n) {S : Sys} (hS : S.Ok n)
    {T : GTile} {pn : List CM} {pf : (ℕ → ℂ) → List ℂ} (hpn : ∀ k, Holds L P (pn.getD k zero) (fun b => (pf b).getD k 0))
    (h : tubeOkG S ly T pn = true) :
    (∀ i : Fin S.m, (T.inr.getD i 0 : ℝ) / 2 ^ L.SC < (T.rad.getD i 0 : ℝ) / 2 ^ L.SC) ∧
    ∀ b ∈ P, ∃ z : Fin S.m → ℂ,
      (∀ i : Fin S.m, semAt L.SC b (List.ofFn z) (pf b) (S.FP (Int.ofNat ly.ONE)) (S.FO.getD i 0) = 0) ∧
      (∀ i : Fin S.m, ‖z i - cenL ly L T.cen i b‖ ≤ (T.inr.getD i 0 : ℝ) / 2 ^ L.SC) ∧
      ∀ w : Fin S.m → ℂ, (∀ i : Fin S.m, ‖w i - cenL ly L T.cen i b‖ ≤ (T.rad.getD i 0 : ℝ) / 2 ^ L.SC) →
        (∀ i : Fin S.m, semAt L.SC b (List.ofFn w) (pf b) (S.FP (Int.ofNat ly.ONE)) (S.FO.getD i 0) = 0) → w = z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := tubeOkG_facts h
  obtain ⟨-, hFo, hJo, hrad, hYD, hJorow, hYDrow, hradpos⟩ := (shapeOK_iff _ S.FO S.JO T.rad T.Y).mp h1
  have hone : ((Int.ofNat ly.ONE : ℤ) : ℂ) = 2 ^ L.SC := by
    rw [Int.ofNat_eq_natCast, D.hONE]
    norm_num
  have hWF : ProgWF n (S.FP (Int.ofNat ly.ONE)) := wf_of (hS.wf _)
  have hWFJ : ProgWF n (S.JP (Int.ofNat ly.ONE)) := by
    rw [← hS.jp]
    exact diffPWFSpec _ _ _ _ hWF
  have hYlen : ∀ i < S.m, (mkAll ly (T.Y.getD i [])).1.length = S.m := by
    intro i hi
    have hi' : i < T.Y.length := by rw [hYD]; exact hi
    rw [mkAll_length, List.getD_eq_getElem _ _ hi']
    exact hYDrow _ (List.getElem_mem hi')
  constructor
  · intro i
    obtain ⟨-, -, -, h9⟩ := rowCheckQ_spec ly _ _ T.rad _ _ i (h7 i i.isLt)
    have h9' : ((T.inr.getD i 0 : ℕ) : ℝ) < ((T.rad.getD i 0 : ℕ) : ℝ) := by exact_mod_cast h9
    exact div_lt_div_of_pos_right h9' (by positivity)
  · refine tube_innerQ evalPSoundSpec_closed D hP (S.FP (Int.ofNat ly.ONE)) S.FO (S.JP (Int.ofNat ly.ONE)) S.JO S.m
      (mkAll ly T.cen).1 T.rad T.inr (fun i => (mkAll ly (T.Y.getD i [])).1) pn [] pf hWF hWFJ hpn hFo hJo hrad
      (by rw [mkAll_length]; exact h2) hJorow hradpos (cenL ly L T.cen) (cenL_holds D P T.cen h3)
      (fun r => ⟨_, by rw [List.getD_nil]; exact holds_zero L P⟩) (fun i => cenL ly L (T.Y.getD i [])) hYlen
      (fun i => cenL_holds D P _ (mkAll_ok_getD ly T.Y h4 i)) h5 h6 _ rfl _ rfl h7 ?_
    intro b hb z hnz i
    have hiF : (i : ℕ) < S.FO.length := by rw [hFo]; exact i.isLt
    have hk : S.FO.getD i 0 < (S.FP (Int.ofNat ly.ONE)).length := by
      have h8 := List.all_eq_true.mp (hS.out (Int.ofNat ly.ONE)) (S.FO.getD i 0) (by
        rw [List.getD_eq_getElem _ _ hiF]
        exact List.getElem_mem _)
      simpa [Nat.blt_eq] using h8
    have hnz' : RcpNZ L.SC b (List.ofFn z) (pf b) (diffP (Int.ofNat ly.ONE) S.m (S.FP (Int.ofNat ly.ONE))).1 := by
      rw [hS.jp]
      exact hnz
    have h' := (diffPSound L.SC (Int.ofNat ly.ONE) hone S.m (S.FP (Int.ofNat ly.ONE)) b (pf b) z
      (diffPRcp _ _ _ _ _ _ _ hnz') _ hk).2
    have e : ∀ j : Fin S.m, (S.JO.getD i []).getD j 0 =
        (((diffP (Int.ofNat ly.ONE) S.m (S.FP (Int.ofNat ly.ONE))).2.getD (S.FO.getD i 0) ⟨1, []⟩).d.getD j none).getD 1 := by
      intro j
      rw [← hS.jo (Int.ofNat ly.ONE)]
      exact jacOut_getD _ S.FO _ hiF j.isLt
    simp only [e]
    rw [hS.jp] at h'
    exact h'

/-- a program over the tube: models of functions with the values of the nodes at `(b, z)` -/
theorem prog_tubeG {L : SL n} (D : DigitFacts ly L R) {P : Set (ℕ → ℂ)} (hP : P ⊆ PD n) {m : ℕ} {T : GTile}
    (hcen : (mkAll ly T.cen).2 = true) (hlen : T.cen.length = m) (hrad : T.rad.length = m) {pn : List CM}
    {pf : (ℕ → ℂ) → List ℂ} (hpn : ∀ k, Holds L P (pn.getD k zero) (fun b => (pf b).getD k 0)) {K : List Node}
    (hWF : ProgWF n K) (hr : (evalP ly K (List.zipWith adde (mkAll ly T.cen).1 T.rad) pn []).2 = true)
    {b : ℕ → ℂ} (hb : b ∈ P) {z : Fin m → ℂ} (hz : ∀ i : Fin m, ‖z i - cenL ly L T.cen i b‖ ≤ (T.rad.getD i 0 : ℝ) / 2 ^ L.SC) :
    ∃ g : ℕ → (ℕ → ℂ) → ℂ,
      (∀ k, Holds L P (nodeAt (evalP ly K (List.zipWith adde (mkAll ly T.cen).1 T.rad) pn []).1 k) (g k)) ∧
      ∀ k, g k b = semAt L.SC b (List.ofFn z) (pf b) K k :=
  (evalJ_tube evalPSoundSpec_closed D hP K m (mkAll ly T.cen).1 T.rad pn [] pf hWF hpn hrad (by rw [mkAll_length]; exact hlen)
    (cenL ly L T.cen) (cenL_holds D P T.cen hcen) (fun r => ⟨_, by rw [List.getD_nil]; exact holds_zero L P⟩) hr b hb z
    (fun j => hz j)).2

section tile

variable {S : Sys} {pins : Lay → List ℤ → List ℤ → List CM × Bool} {pv : (Fin n → ℝ) → List ℂ}

/-- **The tube of any system**: over every point of the box one zero within the inner radii, at most one within the outer. -/
theorem gt_good (D : DigitFacts ly (layLn ly n) R) (hS : S.Ok n) (hpv : Pins n pins pv)
    {F : (Fin n → ℝ) → (Fin S.m → ℂ) → ℕ → ℂ} (hF : Means S S.m pv F) {T : GT} (hbox : boxOk n T = true)
    (hg : (pins ly T.xc T.hw).2 = true) (h : tubeOkG S ly T.g (pins ly T.xc T.hw).1 = true) :
    (tG ly n S.m T).Good (ZF S.m F) := by
  obtain ⟨hq, hz⟩ := tubeOkG_sound D PRn_sub hS (hpv.hold D T.xc T.hw hg) h
  have hone : ((Int.ofNat ly.ONE : ℤ) : ℂ) = 2 ^ (layLn ly n).SC := by
    rw [Int.ofNat_eq_natCast, D.hONE]
    norm_num
  have conv : ∀ p : Fin n → ℝ, ∀ w : Fin S.m → ℂ, (∀ i : Fin S.m, semAt (layLn ly n).SC (toBn ly T.xc T.hw p) (List.ofFn w)
      (pv (parOf ly T.xc T.hw (toBn ly T.xc T.hw p))) (S.FP (Int.ofNat ly.ONE)) (S.FO.getD i 0) = 0) ↔
      (p, w) ∈ ZF S.m F := by
    intro p w
    rw [parOf_toBn hbox]
    constructor
    · intro h0 i hi
      obtain ⟨u, hu, e⟩ := hF _ _ hone (toBn ly T.xc T.hw p) p w i hi
      have h1 := h0 ⟨i, hi⟩
      rw [e] at h1
      exact (mul_eq_zero.mp h1).resolve_left hu
    · intro h0 i
      obtain ⟨u, hu, e⟩ := hF _ _ hone (toBn ly T.xc T.hw p) p w i i.isLt
      have h1 : F p w i = 0 := h0 i i.isLt
      rw [e, h1, mul_zero]
  refine ⟨isCompact_Icc, ?_, hq, ?_, ?_⟩
  · exact continuous_pi fun i => continuous_cenL ly _ T.g.cen i (continuous_toBn ly T.xc T.hw)
  · intro p hp
    obtain ⟨z, hz1, hz2, -⟩ := hz _ (toBn_mem hbox hp)
    exact ⟨z, (conv p z).mp hz1, hz2⟩
  · intro p hp z w hz0 hw0 hzt hwt
    obtain ⟨z', -, -, hu⟩ := hz _ (toBn_mem hbox hp)
    rw [hu z hzt ((conv p z).mpr hz0), hu w hwt ((conv p w).mpr hw0)]

/-- **An exclusion of any system**: the direction test holds for the values of the program on the whole tube. -/
theorem gt_dir (D : DigitFacts ly (layLn ly n) R) (hpv : Pins n pins pv) {m : ℕ} {T : GT} (hbox : boxOk n T = true)
    (hg : (pins ly T.xc T.hw).2 = true) (hcen : (mkAll ly T.g.cen).2 = true) (hlen : T.g.cen.length = m)
    (hrad : T.g.rad.length = m) {K : List Node} (hK : ProgWF n K) {KO : List ℕ} {p : ℕ} {q : ℤ}
    (h : dirOk ly K KO T.g (pins ly T.xc T.hw).1 p q = true) {x : Fin n → ℝ} (hx : x ∈ (tG ly n m T).box) {z : Fin m → ℂ}
    (hz : (tG ly n m T).InTube x z) :
    (((p : ℂ) + (q : ℂ) * I) * (semAt ly.SC (toBn ly T.xc T.hw x) (List.ofFn z) (pv x) K (KO.getD 0 0) *
      (starRingEnd ℂ) (semAt ly.SC (toBn ly T.xc T.hw x) (List.ofFn z) (pv x) K (KO.getD 1 0)))).re < 0 := by
  simp only [dirOk, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hb := toBn_mem hbox hx
  obtain ⟨g, hg1, hgv⟩ := prog_tubeG D PRn_sub hcen hlen hrad (hpv.hold D T.xc T.hw hg) hK h1 hb hz
  have hm := holds_mul D PRn_sub (hg1 (KO.getD 0 0)) (holds_conjR PRn_real (hg1 (KO.getD 1 0))) h2
  have h4 := reNegR_sound D PRn_sub PRn_real (holds_rot p q hm) h3 _ hb
  rw [hgv, hgv, parOf_toBn hbox] at h4
  exact h4

/-- **No zero of the outputs of a program on the tube.** -/
theorem gt_nz (D : DigitFacts ly (layLn ly n) R) (hpv : Pins n pins pv) {m : ℕ} {T : GT} (hbox : boxOk n T = true)
    (hg : (pins ly T.xc T.hw).2 = true) (hcen : (mkAll ly T.g.cen).2 = true) (hlen : T.g.cen.length = m)
    (hrad : T.g.rad.length = m) {K : List Node} (hK : ProgWF n K) {KO : List ℕ}
    (h : nzAll ly K KO T.g (pins ly T.xc T.hw).1 = true) {x : Fin n → ℝ} (hx : x ∈ (tG ly n m T).box) {z : Fin m → ℂ}
    (hz : (tG ly n m T).InTube x z) :
    ∀ k ∈ KO, semAt ly.SC (toBn ly T.xc T.hw x) (List.ofFn z) (pv x) K k ≠ 0 := by
  simp only [nzAll, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have hb := toBn_mem hbox hx
  obtain ⟨g, hg1, hgv⟩ := prog_tubeG D PRn_sub hcen hlen hrad (hpv.hold D T.xc T.hw hg) hK h1 hb hz
  intro k hk h0
  have l1 := loOk_sound D PRn_sub (hg1 k) (h2 k hk) _ hb
  have h0' : semAt (layLn ly n).SC (toBn ly T.xc T.hw x) (List.ofFn z) (pv x) K k = 0 := h0
  rw [hgv, parOf_toBn hbox, h0', norm_zero] at l1
  have hQ : (0 : ℝ) < ((1 : ℕ) : ℝ) / 2 ^ (layLn ly n).SC := by positivity
  linarith

end tile

/-! ## Pins that are polynomials in the parameters, given by a program -/

/-- the parameters as models hold the parameters -/
theorem parM_hold (D : DigitFacts ly (layLn ly n) R) {xc hw : List ℤ} (hl : xc.length = n) (k : ℕ) :
    Holds (layLn ly n) (PRn n) ((parM ly xc hw).getD k zero)
      (fun b => (List.ofFn (fun i => ((parOf ly xc hw b (n := n) i : ℝ) : ℂ))).getD k 0) := by
  by_cases hk : k < n
  · have e1 : (parM ly xc hw).getD k zero = add (cst (xc.getD k 0) 0) (monoL ly k (hw.getD k 0)) := by
      unfold parM
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range, hl]; exact hk)]
      simp
    rw [e1]
    refine holds_congr (holds_add (holds_cst D (PRn n) (xc.getD k 0) 0) (holds_monoCM D (PRn n) ⟨k, hk⟩ (hw.getD k 0)))
      (fun b hb => ?_)
    have e4 : (List.ofFn (fun i => ((parOf ly xc hw b (n := n) i : ℝ) : ℂ))).getD k 0 =
        ((parOf ly xc hw b (n := n) ⟨k, hk⟩ : ℝ) : ℂ) := by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hk), List.getElem_ofFn]
    rw [e4]
    obtain ⟨u, -, rfl⟩ := hb
    show _ = (((((xc.getD k 0 : ℤ) : ℝ) + ((hw.getD k 0 : ℤ) : ℝ) * (bpn u k).re) / 2 ^ ly.SC : ℝ) : ℂ)
    have e2 : bpn u k = ((u ⟨k, hk⟩ : ℝ) : ℂ) := bpn_apply u ⟨k, hk⟩
    rw [e2, Complex.ofReal_re]
    have e3 : (((xc.getD k 0 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * I) / 2 ^ ly.SC +
        ((hw.getD k 0 : ℤ) : ℂ) / 2 ^ ly.SC * ((u ⟨k, hk⟩ : ℝ) : ℂ) =
        ((((xc.getD k 0 : ℤ) : ℝ) + ((hw.getD k 0 : ℤ) : ℝ) * u ⟨k, hk⟩) / 2 ^ ly.SC : ℝ) := by
      push_cast
      ring
    exact Eq.trans rfl e3
  · have e1 : (parM ly xc hw).getD k zero = zero := by
      unfold parM
      exact List.getD_eq_default _ _ (by rw [List.length_map, List.length_range, hl]; omega)
    rw [e1]
    refine holds_congr (holds_zero _ _) (fun b _ => ?_)
    rw [List.getD_eq_default _ _ (by rw [List.length_ofFn]; omega)]

/-- pins by a program `PP` over the parameters, outputs `PO` -/
def pinsP (n : ℕ) (PP : ℤ → List Node) (PO : List ℕ) (ly : Lay) (xc hw : List ℤ) : List CM × Bool :=
  let r := evalP ly (PP (Int.ofNat ly.ONE)) [] (parM ly xc hw) []
  (PO.map (nodeAt r.1), and (Nat.beq xc.length n) r.2)

/-- pins given by a program are right as soon as the outputs mean `pv` -/
theorem pinsP_ok {PP : ℤ → List Node} {PO : List ℕ} {pv : (Fin n → ℝ) → List ℂ} (hwf : ∀ one, ProgWF n (PP one))
    (hcont : ∀ k, Continuous fun p => (pv p).getD k 0) (hlen : ∀ p, (pv p).length = PO.length)
    (hm : ∀ (SC : ℕ) (one : ℤ), (one : ℂ) = 2 ^ SC → ∀ (b : ℕ → ℂ) (x : Fin n → ℝ), ∀ k < PO.length,
      semAt SC b [] (List.ofFn fun i => ((x i : ℝ) : ℂ)) (PP one) (PO.getD k 0) = (pv x).getD k 0) :
    Pins n (pinsP n PP PO) pv := by
  refine ⟨hcont, ?_⟩
  intro ly R D xc hw hg k
  simp only [pinsP, Bool.and_eq_true, Nat.beq_eq] at hg ⊢
  have hone : ((Int.ofNat ly.ONE : ℤ) : ℂ) = 2 ^ (layLn ly n).SC := by
    rw [Int.ofNat_eq_natCast, D.hONE]
    norm_num
  have h1 := (evalPSoundSpec_closed D PRn_sub (PP (Int.ofNat ly.ONE)) (hwf _) [] (parM ly xc hw) [] (fun _ => [])
    (fun b => List.ofFn fun i => ((parOf ly xc hw b (n := n) i : ℝ) : ℂ))
    (fun j => by simp only [List.getD_nil]; exact holds_zero _ _) (parM_hold D hg.1)
    (fun r => ⟨_, by rw [List.getD_nil]; exact holds_zero _ _⟩) hg.2).1
  by_cases hk : k < PO.length
  · have e : (PO.map (nodeAt (evalP ly (PP (Int.ofNat ly.ONE)) [] (parM ly xc hw) []).1)).getD k zero =
        nodeAt (evalP ly (PP (Int.ofNat ly.ONE)) [] (parM ly xc hw) []).1 (PO.getD k 0) := by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hk), List.getElem_map, List.getD_eq_getElem _ _ hk]
    rw [e]
    exact holds_congr (h1 _) (fun b _ => hm _ _ hone b _ k hk)
  · rw [List.getD_eq_default _ _ (by rw [List.length_map]; omega)]
    refine holds_congr (holds_zero _ _) (fun b _ => ?_)
    rw [List.getD_eq_default _ _ (by rw [hlen]; omega)]

end GK

#print axioms GK.pinsP_ok

#print axioms GK.tubeOkG_sound
#print axioms GK.gt_good
#print axioms GK.gt_dir
#print axioms GK.gt_nz

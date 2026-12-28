import Mathlib

/-!
# WTile1.lean: sheets of tiles, any number of parameters, any number of unknowns, seams by ONE point

The base is a topological space `X` (later `Fin m → ℝ`), the fibre is `Fin n → ℂ`, `Z` is a closed set of zeros.

* `ATile`: a compact set of the base (`box`), a centre `c p` over every base point `p`, outer radii `r`, inner radii `q`.
* `ATile.Good Z`: what a tile test has to prove. The centre is continuous, `q < r`, over every point of the box there is
  a zero within `q` of the centre, and there is at most one zero within `r` of the centre.
* `join_sheets`: two sheets whose common base `B ∩ C` is connected are ONE sheet as soon as ONE inequality holds at ONE
  common point: `|c1 - c2| + q1 ≤ r2` or `|c1 - c2| + q2 ≤ r1`. No polynomial is compared along an edge. The reason: over
  `B ∩ C` the zeros of the two sides are continuous. The set where they agree is closed, and it is open because the common
  zero lies strictly inside the tubes.
* `BTree`: a tree of boxes of `Fin m → ℝ`, cut along `x k = a`. `BTree.Links`: one inequality for every cut, at the corner
  of the cut with the smallest coordinates. `BTree.sheet`: then all tiles follow one zero.
* `sheetOK_of_tree`: the union of the tubes is closed, holds finitely many zeros over every base point, and a zero in the
  union is an interior point of the union relative to the box. These are the facts that the count of zeros over a cell needs.
-/

set_option autoImplicit false

open Set Filter Topology

namespace WT

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- a base point and a point of the fibre -/
abbrev Pt (X : Type*) (n : ℕ) := X × (Fin n → ℂ)

/-- a tile: a set of the base, centres, outer radii `r` and inner radii `q` -/
structure ATile (X : Type*) (n : ℕ) where
  box : Set X
  c : X → Fin n → ℂ
  r : Fin n → ℝ
  q : Fin n → ℝ

namespace ATile

def InTube (T : ATile X n) (p : X) (z : Fin n → ℂ) : Prop := ∀ i, ‖z i - T.c p i‖ ≤ T.r i
def Inner (T : ATile X n) (p : X) (z : Fin n → ℂ) : Prop := ∀ i, ‖z i - T.c p i‖ ≤ T.q i
def tube (T : ATile X n) : Set (Pt X n) := {w | w.1 ∈ T.box ∧ T.InTube w.1 w.2}

/-- what a tile test has to prove -/
structure Good (T : ATile X n) (Z : Set (Pt X n)) : Prop where
  cpt : IsCompact T.box
  cont : Continuous T.c
  qr : ∀ i, T.q i < T.r i
  ex : ∀ p ∈ T.box, ∃ z, (p, z) ∈ Z ∧ T.Inner p z
  uniq : ∀ p ∈ T.box, ∀ z w, (p, z) ∈ Z → (p, w) ∈ Z → T.InTube p z → T.InTube p w → z = w

/-- the test at one common point of two tiles -/
def Link (S T : ATile X n) (p : X) : Prop :=
  (∀ i, ‖S.c p i - T.c p i‖ + S.q i ≤ T.r i) ∨ (∀ i, ‖S.c p i - T.c p i‖ + T.q i ≤ S.r i)

theorem Inner.inTube {T : ATile X n} {Z : Set (Pt X n)} (hT : T.Good Z) {p : X} {z : Fin n → ℂ} (h : T.Inner p z) :
    T.InTube p z := fun i => (h i).trans (hT.qr i).le

theorem isCompact_tube {T : ATile X n} (hb : IsCompact T.box) (hc : Continuous T.c) : IsCompact T.tube := by
  have hK : IsCompact (T.box ×ˢ (Set.univ.pi fun i => Metric.closedBall (0 : ℂ) (T.r i))) :=
    hb.prod (isCompact_univ_pi fun i => isCompact_closedBall _ _)
  have hf : Continuous (fun w : Pt X n => ((w.1, T.c w.1 + w.2) : Pt X n)) :=
    continuous_fst.prodMk ((hc.comp continuous_fst).add continuous_snd)
  have e : T.tube = (fun w : Pt X n => ((w.1, T.c w.1 + w.2) : Pt X n)) ''
      (T.box ×ˢ (Set.univ.pi fun i => Metric.closedBall (0 : ℂ) (T.r i))) := by
    ext ⟨p, z⟩
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(p, z - T.c p), ⟨h1, fun i _ => ?_⟩, ?_⟩
      · rw [mem_closedBall_zero_iff]
        exact h2 i
      · simp
    · rintro ⟨⟨p', d⟩, ⟨h1, h2⟩, h3⟩
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      refine ⟨h1, fun i => ?_⟩
      have h4 := h2 i (mem_univ i)
      rw [mem_closedBall_zero_iff] at h4
      simpa using h4
  rw [e]
  exact hK.image hf

/-- a point strictly inside the tube over `p`, or over no point of the box: near points over the box are in the tube -/
theorem eventually_tube {T : ATile X n} (hb : IsClosed T.box) (hc : Continuous T.c) {p : X} {z : Fin n → ℂ}
    (h : p ∈ T.box → ∀ i, ‖z i - T.c p i‖ < T.r i) : ∀ᶠ w : Pt X n in 𝓝 (p, z), w.1 ∈ T.box → w ∈ T.tube := by
  by_cases hp : p ∈ T.box
  · have h1 : ∀ᶠ w : Pt X n in 𝓝 (p, z), ∀ i, ‖w.2 i - T.c w.1 i‖ < T.r i := by
      rw [eventually_all]
      intro i
      have hg : Continuous (fun w : Pt X n => ‖w.2 i - T.c w.1 i‖) :=
        (((continuous_apply i).comp continuous_snd).sub ((continuous_apply i).comp (hc.comp continuous_fst))).norm
      exact hg.continuousAt.eventually_lt continuousAt_const (h hp i)
    exact h1.mono fun w hw hb => ⟨hb, fun i => (hw i).le⟩
  · have h1 : ∀ᶠ w : Pt X n in 𝓝 (p, z), w.1 ∉ T.box :=
      (continuous_fst.tendsto (p, z)).eventually (hb.isOpen_compl.mem_nhds hp)
    exact h1.mono fun w hw hb => absurd hb hw

end ATile

/-! ## Sheets -/

/-- a function with a compact graph is continuous -/
theorem contOn_of_compact_graph [T2Space X] {B : Set X} {G : Set (Pt X n)} (hG : IsCompact G) {f : X → Fin n → ℂ}
    (h1 : ∀ p ∈ B, (p, f p) ∈ G) (h2 : ∀ w ∈ G, w.1 ∈ B → w.2 = f w.1) : ContinuousOn f B := by
  intro p hp
  have hK := hG.image continuous_snd
  refine hK.tendsto_nhds_of_unique_mapClusterPt ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with p' hp' using ⟨_, h1 p' hp', rfl⟩
  · intro z _ hz
    by_contra hne
    have hnot : (p, z) ∉ G := fun hin => hne (h2 _ hin hp)
    obtain ⟨V, hV, W, hW, hsub⟩ := mem_nhds_prod_iff.mp (hG.isClosed.isOpen_compl.mem_nhds hnot)
    have hfr := mapClusterPt_iff_frequently.mp hz W hW
    have hev : ∀ᶠ p' in 𝓝[B] p, p' ∈ V ∧ p' ∈ B :=
      Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds hV) self_mem_nhdsWithin
    obtain ⟨p', h3, h4, h5⟩ := (hfr.and_eventually hev).exists
    exact hsub (show (p', f p') ∈ V ×ˢ W from ⟨h4, h3⟩) (h1 p' h5)

/-- `f` is the common zero of all tiles of the list `l`, which cover `B` -/
structure IsSheet (Z : Set (Pt X n)) (l : List (ATile X n)) (B : Set X) (f : X → Fin n → ℂ) : Prop where
  zero : ∀ p ∈ B, (p, f p) ∈ Z
  inner : ∀ T ∈ l, ∀ p ∈ T.box, T.Inner p (f p)
  cover : ∀ p ∈ B, ∃ T ∈ l, p ∈ T.box
  sub : ∀ T ∈ l, T.box ⊆ B

/-- the union of the tubes -/
def tubes (l : List (ATile X n)) : Set (Pt X n) := {w | ∃ T ∈ l, w ∈ T.tube}

theorem isCompact_tubes {l : List (ATile X n)} (hc : ∀ T ∈ l, IsCompact T.box ∧ Continuous T.c) :
    IsCompact (tubes l) := by
  have e : tubes l = ⋃ T ∈ {T | T ∈ l}, T.tube := by
    ext w
    simp [tubes]
  rw [e]
  exact (List.finite_toSet l).isCompact_biUnion fun T hT => ATile.isCompact_tube (hc T hT).1 (hc T hT).2

namespace IsSheet

variable {Z : Set (Pt X n)} {l m : List (ATile X n)} {B C : Set X} {f g : X → Fin n → ℂ}

theorem eq_of_mem (h : IsSheet Z l B f) (hl : ∀ T ∈ l, T.Good Z) {w : Pt X n} (hZ : w ∈ Z) (hw : w ∈ tubes l) :
    w.2 = f w.1 := by
  obtain ⟨T, hT, hb, ht⟩ := hw
  exact (hl T hT).uniq w.1 hb _ _ hZ (h.zero _ (h.sub T hT hb)) ht ((h.inner T hT _ hb).inTube (hl T hT))

theorem mem_tubes (h : IsSheet Z l B f) (hl : ∀ T ∈ l, T.Good Z) {p : X} (hp : p ∈ B) : (p, f p) ∈ tubes l := by
  obtain ⟨T, hT, hb⟩ := h.cover p hp
  exact ⟨T, hT, hb, (h.inner T hT p hb).inTube (hl T hT)⟩

variable [T2Space X]

theorem continuousOn (h : IsSheet Z l B f) (hl : ∀ T ∈ l, T.Good Z) (hZ : IsClosed Z) : ContinuousOn f B :=
  contOn_of_compact_graph ((isCompact_tubes fun T hT => ⟨(hl T hT).cpt, (hl T hT).cont⟩).inter_right hZ)
    (fun p hp => ⟨h.mem_tubes hl hp, h.zero p hp⟩) (fun _ hw _ => h.eq_of_mem hl hw.2 hw.1)

/-- the common zero is an interior point of the union of the tubes, relative to `B` -/
theorem eventually_mem (h : IsSheet Z l B f) (hl : ∀ T ∈ l, T.Good Z) (p : X) :
    ∀ᶠ w : Pt X n in 𝓝 (p, f p), w.1 ∈ B → w ∈ tubes l := by
  have h1 : ∀ᶠ w : Pt X n in 𝓝 (p, f p), ∀ T ∈ {T | T ∈ l}, w.1 ∈ T.box → w ∈ T.tube := by
    rw [eventually_all_finite (List.finite_toSet l)]
    intro T hT
    exact ATile.eventually_tube (hl T hT).cpt.isClosed (hl T hT).cont
      fun hp i => (h.inner T hT p hp i).trans_lt ((hl T hT).qr i)
  refine h1.mono fun w hw hB => ?_
  obtain ⟨T, hT, hb⟩ := h.cover _ hB
  exact ⟨T, hT, hw T hT hb⟩

/-- two sheets that agree at one point of a connected common part of the base agree on that part -/
theorem agree_on (hZ : IsClosed Z) (hf : IsSheet Z l B f) (hl : ∀ T ∈ l, T.Good Z) (hg : IsSheet Z m C g)
    (hm : ∀ T ∈ m, T.Good Z) {F : Set X} (hF : IsPreconnected F) (hB : F ⊆ B) (hC : F ⊆ C) {p0 : X} (hp0 : p0 ∈ F)
    (h0 : f p0 = g p0) : ∀ p ∈ F, f p = g p := by
  have cf : Continuous (F.domRestrict f) := continuousOn_iff_continuous_domRestrict.mp ((hf.continuousOn hl hZ).mono hB)
  have cg : Continuous (F.domRestrict g) := continuousOn_iff_continuous_domRestrict.mp ((hg.continuousOn hm hZ).mono hC)
  have : PreconnectedSpace F := isPreconnected_iff_preconnectedSpace.mp hF
  have hcl : IsClosed {p : F | f p = g p} := isClosed_eq cf cg
  have hop : IsOpen {p : F | f p = g p} := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have hp' : f p = g p := hp
    have tf : Tendsto (fun s : F => (((s : X), f s) : Pt X n)) (𝓝 p) (𝓝 ((p : X), g p)) := by
      rw [← hp']
      exact (continuous_subtype_val.prodMk cf).tendsto p
    filter_upwards [tf.eventually (hg.eventually_mem hm (p : X))] with s hs
    exact hg.eq_of_mem hm (hf.zero _ (hB s.2)) (hs (hC s.2))
  have huniv := (IsClopen.eq_univ ⟨hcl, hop⟩ ⟨⟨p0, hp0⟩, h0⟩ : {p : F | f p = g p} = univ)
  intro p hp
  have : (⟨p, hp⟩ : F) ∈ {p : F | f p = g p} := by rw [huniv]; exact mem_univ _
  exact this

omit [T2Space X] in
/-- agreement at one point from the test at that point -/
theorem agree_of_link (hf : IsSheet Z l B f) (hl : ∀ T ∈ l, T.Good Z) (hg : IsSheet Z m C g) (hm : ∀ T ∈ m, T.Good Z)
    {S T : ATile X n} (hS : S ∈ l) (hT : T ∈ m) {p : X} (hpS : p ∈ S.box) (hpT : p ∈ T.box) (hlk : S.Link T p) :
    f p = g p := by
  have hpB := hf.sub S hS hpS
  have hpC := hg.sub T hT hpT
  rcases hlk with h | h
  · refine hg.eq_of_mem hm (w := (p, f p)) (hf.zero p hpB) ⟨T, hT, hpT, fun i => ?_⟩
    calc ‖f p i - T.c p i‖ ≤ ‖f p i - S.c p i‖ + ‖S.c p i - T.c p i‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ S.q i + ‖S.c p i - T.c p i‖ := add_le_add (hf.inner S hS p hpS i) le_rfl
      _ ≤ T.r i := by rw [add_comm]; exact h i
  · refine (hf.eq_of_mem hl (w := (p, g p)) (hg.zero p hpC) ⟨S, hS, hpS, fun i => ?_⟩).symm
    calc ‖g p i - S.c p i‖ ≤ ‖g p i - T.c p i‖ + ‖T.c p i - S.c p i‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ T.q i + ‖S.c p i - T.c p i‖ := add_le_add (hg.inner T hT p hpT i) (by rw [norm_sub_rev])
      _ ≤ S.r i := by rw [add_comm]; exact h i

/-- **Two sheets with a connected common base are one sheet** as soon as one test holds at one common point. -/
theorem join (hZ : IsClosed Z) (hf : IsSheet Z l B f) (hl : ∀ T ∈ l, T.Good Z) (hg : IsSheet Z m C g)
    (hm : ∀ T ∈ m, T.Good Z) (hF : IsPreconnected (B ∩ C)) {S T : ATile X n} (hS : S ∈ l) (hT : T ∈ m) {p : X}
    (hpS : p ∈ S.box) (hpT : p ∈ T.box) (hlk : S.Link T p) : ∃ h, IsSheet Z (l ++ m) (B ∪ C) h := by
  classical
  have hag := agree_on hZ hf hl hg hm hF inter_subset_left inter_subset_right
    ⟨hf.sub S hS hpS, hg.sub T hT hpT⟩ (agree_of_link hf hl hg hm hS hT hpS hpT hlk)
  refine ⟨fun p => if p ∈ B then f p else g p, ?_, ?_, ?_, ?_⟩
  · intro p hp
    by_cases h : p ∈ B
    · simp only [h, ite_true]
      exact hf.zero p h
    · simp only [h, ite_false]
      exact hg.zero p (hp.resolve_left h)
  · intro T hT p hp
    rcases List.mem_append.mp hT with hT | hT
    · simp only [hf.sub T hT hp, ite_true]
      exact hf.inner T hT p hp
    · by_cases h : p ∈ B
      · simp only [h, ite_true]
        rw [hag p ⟨h, hg.sub T hT hp⟩]
        exact hg.inner T hT p hp
      · simp only [h, ite_false]
        exact hg.inner T hT p hp
  · rintro p (hp | hp)
    · obtain ⟨T, hT, hb⟩ := hf.cover p hp
      exact ⟨T, List.mem_append_left _ hT, hb⟩
    · obtain ⟨T, hT, hb⟩ := hg.cover p hp
      exact ⟨T, List.mem_append_right _ hT, hb⟩
  · intro T hT
    rcases List.mem_append.mp hT with hT | hT
    · exact (hf.sub T hT).trans subset_union_left
    · exact (hg.sub T hT).trans subset_union_right

end IsSheet

/-! ## Trees of boxes in `Fin m → ℝ` -/

/-- a tree of tiles, cut along `x k = a` -/
inductive BTree (m n : ℕ) where
  | leaf (T : ATile (Fin m → ℝ) n)
  | cut (k : Fin m) (a : ℝ) (A B : BTree m n)

namespace BTree

variable {m : ℕ}

def leaves : BTree m n → List (ATile (Fin m → ℝ) n)
  | leaf T => [T]
  | cut _ _ A B => A.leaves ++ B.leaves

/-- the tile at the lowest corner -/
def low : BTree m n → ATile (Fin m → ℝ) n
  | leaf T => T
  | cut _ _ A _ => A.low

/-- the tile at the corner that is highest in direction `k` and lowest in all others -/
def face (k : Fin m) : BTree m n → ATile (Fin m → ℝ) n
  | leaf T => T
  | cut j _ A B => if j = k then B.face k else A.face k

/-- the tree cuts the box `Icc lo hi` without a gap -/
def Covers : BTree m n → (Fin m → ℝ) → (Fin m → ℝ) → Prop
  | leaf T, lo, hi => T.box = Icc lo hi ∧ lo ≤ hi
  | cut k a A B, lo, hi => A.Covers lo (Function.update hi k a) ∧ B.Covers (Function.update lo k a) hi

/-- one test for every cut, at the lowest corner of the cut -/
def Links : BTree m n → (Fin m → ℝ) → (Fin m → ℝ) → Prop
  | leaf _, _, _ => True
  | cut k a A B, lo, hi => A.Links lo (Function.update hi k a) ∧ B.Links (Function.update lo k a) hi ∧
      (A.face k).Link B.low (Function.update lo k a)

theorem covers_le {tr : BTree m n} {lo hi : Fin m → ℝ} (h : tr.Covers lo hi) : lo ≤ hi := by
  induction tr generalizing lo hi with
  | leaf T => exact h.2
  | cut k a A B ihA ihB =>
    intro j
    have h1 := ihA h.1 j
    have h2 := ihB h.2 j
    by_cases hj : j = k
    · subst hj
      simp only [Function.update_self] at h1 h2
      exact h1.trans h2
    · simp only [Function.update_of_ne hj] at h1
      exact h1

theorem low_spec {tr : BTree m n} {lo hi : Fin m → ℝ} (h : tr.Covers lo hi) : tr.low ∈ tr.leaves ∧ lo ∈ tr.low.box := by
  induction tr generalizing lo hi with
  | leaf T => exact ⟨by simp [low, leaves], by show lo ∈ T.box; rw [h.1]; exact ⟨le_rfl, h.2⟩⟩
  | cut k a A B ihA ihB => exact ⟨List.mem_append_left _ (ihA h.1).1, (ihA h.1).2⟩

theorem face_spec {tr : BTree m n} {lo hi : Fin m → ℝ} (h : tr.Covers lo hi) (k : Fin m) :
    tr.face k ∈ tr.leaves ∧ Function.update lo k (hi k) ∈ (tr.face k).box := by
  induction tr generalizing lo hi with
  | leaf T =>
    refine ⟨by simp [face, leaves], ?_⟩
    show Function.update lo k (hi k) ∈ T.box
    rw [h.1]
    refine ⟨?_, ?_⟩
    · exact le_update_iff.mpr ⟨h.2 k, fun j _ => le_rfl⟩
    · exact update_le_iff.mpr ⟨le_rfl, fun j _ => h.2 j⟩
  | cut j a A B ihA ihB =>
    by_cases hj : j = k
    · subst hj
      have h1 := ihB h.2
      simp only [Function.update_idem] at h1
      simp only [face, leaves, ite_true]
      exact ⟨List.mem_append_right _ h1.1, h1.2⟩
    · have h1 := ihA h.1
      rw [Function.update_of_ne (Ne.symm hj)] at h1
      simp only [face, leaves, hj, ite_false]
      exact ⟨List.mem_append_left _ h1.1, h1.2⟩

/-- the two halves of a box -/
theorem halves {lo hi : Fin m → ℝ} {k : Fin m} {a : ℝ} (h1 : lo k ≤ a) (h2 : a ≤ hi k) :
    Icc lo (Function.update hi k a) ∪ Icc (Function.update lo k a) hi = Icc lo hi ∧
      Icc lo (Function.update hi k a) ∩ Icc (Function.update lo k a) hi =
        Icc (Function.update lo k a) (Function.update hi k a) := by
  constructor
  · ext p
    constructor
    · rintro (⟨h3, h4⟩ | ⟨h3, h4⟩)
      · refine ⟨h3, fun j => ?_⟩
        obtain ⟨h5, h6⟩ := le_update_iff.mp h4
        by_cases hj : j = k
        · subst hj
          exact h5.trans h2
        · exact h6 j hj
      · refine ⟨fun j => ?_, h4⟩
        obtain ⟨h5, h6⟩ := update_le_iff.mp h3
        by_cases hj : j = k
        · subst hj
          exact h1.trans h5
        · exact h6 j hj
    · rintro ⟨h3, h4⟩
      rcases le_total (p k) a with h | h
      · exact Or.inl ⟨h3, le_update_iff.mpr ⟨h, fun j _ => h4 j⟩⟩
      · exact Or.inr ⟨update_le_iff.mpr ⟨h, fun j _ => h3 j⟩, h4⟩
  · ext p
    constructor
    · rintro ⟨h3, h4⟩
      exact ⟨h4.1, h3.2⟩
    · rintro ⟨h3, h4⟩
      obtain ⟨h5, h6⟩ := update_le_iff.mp h3
      obtain ⟨h7, h8⟩ := le_update_iff.mp h4
      refine ⟨⟨fun j => ?_, h4⟩, ⟨h3, fun j => ?_⟩⟩
      · by_cases hj : j = k
        · subst hj
          exact h1.trans h5
        · exact h6 j hj
      · by_cases hj : j = k
        · subst hj
          exact h7.trans h2
        · exact h8 j hj

/-- **One zero for the whole tree.** All tiles of a tree that covers the box, with one passed test for every cut, follow
the same zero `f p`, and the zero is within the inner radii of every tile over `p`. -/
theorem sheet {Z : Set (Pt (Fin m → ℝ) n)} (hZ : IsClosed Z) {tr : BTree m n} {lo hi : Fin m → ℝ}
    (hc : tr.Covers lo hi) (hg : ∀ T ∈ tr.leaves, T.Good Z) (hk : tr.Links lo hi) :
    ∃ f, IsSheet Z tr.leaves (Icc lo hi) f := by
  induction tr generalizing lo hi with
  | leaf T =>
    have hT := hg T (by simp [leaves])
    choose! f hf using hT.ex
    refine ⟨f, ?_, ?_, ?_, ?_⟩
    · intro p hp
      exact (hf p (by rw [hc.1]; exact hp)).1
    · intro S hS p hp
      obtain rfl : S = T := by simpa [leaves] using hS
      exact (hf p hp).2
    · intro p hp
      exact ⟨T, by simp [leaves], by rw [hc.1]; exact hp⟩
    · intro S hS
      obtain rfl : S = T := by simpa [leaves] using hS
      rw [hc.1]
  | cut k a A B ihA ihB =>
    have gA : ∀ T ∈ A.leaves, T.Good Z := fun T hT => hg T (List.mem_append_left _ hT)
    have gB : ∀ T ∈ B.leaves, T.Good Z := fun T hT => hg T (List.mem_append_right _ hT)
    obtain ⟨f, hf⟩ := ihA hc.1 gA hk.1
    obtain ⟨g, hg'⟩ := ihB hc.2 gB hk.2.1
    have l1 := covers_le hc.1 k
    have l2 := covers_le hc.2 k
    rw [Function.update_self] at l1 l2
    obtain ⟨e1, e2⟩ := halves l1 l2
    have hA := face_spec hc.1 k
    rw [Function.update_self] at hA
    have hB := low_spec hc.2
    have hF : IsPreconnected (Icc lo (Function.update hi k a) ∩ Icc (Function.update lo k a) hi) := by
      rw [e2]
      exact (convex_Icc _ _).isPreconnected
    obtain ⟨h, hh⟩ := hf.join hZ gA hg' gB hF hA.1 hB.1 hA.2 hB.2 hk.2.2
    rw [e1] at hh
    exact ⟨h, hh⟩

end BTree

/-! ## The facts for the count over a cell -/

/-- the four facts about a set `U` over the box `B` that the count of zeros over a cell needs -/
structure SheetOK (Z : Set (Pt X n)) (B : Set X) (U : Set (Pt X n)) (Kill : X → (Fin n → ℂ) → Prop) : Prop where
  closed : IsClosed U
  finite : ∀ p, {z | (p, z) ∈ Z ∧ (p, z) ∈ U}.Finite
  inter : ∀ p ∈ B, ∀ z, (p, z) ∈ Z → (p, z) ∈ U → ∀ᶠ w : Pt X n in 𝓝 (p, z), w.1 ∈ B → w ∈ U
  kill : ∀ p z, (p, z) ∈ Z → (p, z) ∈ U → Kill p z

theorem IsSheet.sheetOK [T2Space X] {Z : Set (Pt X n)} {l : List (ATile X n)} {B : Set X} {f : X → Fin n → ℂ}
    (hf : IsSheet Z l B f) (hg : ∀ T ∈ l, T.Good Z) {Kill : X → (Fin n → ℂ) → Prop}
    (hkill : ∀ T ∈ l, ∀ p ∈ T.box, ∀ z, (p, z) ∈ Z → T.InTube p z → Kill p z) : SheetOK Z B (tubes l) Kill := by
  refine ⟨(isCompact_tubes fun T hT => ⟨(hg T hT).cpt, (hg T hT).cont⟩).isClosed, ?_, ?_, ?_⟩
  · intro p
    refine (Set.subsingleton_of_forall_eq (f p) ?_).finite
    rintro z ⟨h1, h2⟩
    exact hf.eq_of_mem hg h1 h2
  · intro p _ z h1 h2
    obtain rfl : z = f p := hf.eq_of_mem hg h1 h2
    exact hf.eventually_mem hg p
  · rintro p z h1 ⟨T, hT, hb, ht⟩
    exact hkill T hT p hb z h1 ht

theorem sheetOK_of_tree {m : ℕ} {Z : Set (Pt (Fin m → ℝ) n)} (hZ : IsClosed Z) {tr : BTree m n} {lo hi : Fin m → ℝ}
    (hc : tr.Covers lo hi) (hg : ∀ T ∈ tr.leaves, T.Good Z) (hk : tr.Links lo hi)
    {Kill : (Fin m → ℝ) → (Fin n → ℂ) → Prop}
    (hkill : ∀ T ∈ tr.leaves, ∀ p ∈ T.box, ∀ z, (p, z) ∈ Z → T.InTube p z → Kill p z) :
    SheetOK Z (Icc lo hi) (tubes tr.leaves) Kill := by
  obtain ⟨f, hf⟩ := BTree.sheet hZ hc hg hk
  exact hf.sheetOK hg hkill

/-- the facts in other coordinates of the base -/
theorem SheetOK.comap {Y : Type*} [TopologicalSpace Y] (e : Y ≃ₜ X) {Z : Set (Pt X n)} {B : Set X} {U : Set (Pt X n)}
    {Kill : X → (Fin n → ℂ) → Prop} (h : SheetOK Z B U Kill) :
    SheetOK {w : Pt Y n | (e w.1, w.2) ∈ Z} (e ⁻¹' B) {w : Pt Y n | (e w.1, w.2) ∈ U} (fun p z => Kill (e p) z) := by
  have hc : Continuous (fun w : Pt Y n => ((e w.1, w.2) : Pt X n)) := (e.continuous.comp continuous_fst).prodMk continuous_snd
  refine ⟨h.closed.preimage hc, fun p => h.finite (e p), ?_, fun p z h1 h2 => h.kill (e p) z h1 h2⟩
  intro p hp z h1 h2
  exact (hc.tendsto (p, z)).eventually (h.inter (e p) hp z h1 h2)

end WT

#print axioms WT.IsSheet.join
#print axioms WT.BTree.sheet
#print axioms WT.sheetOK_of_tree
#print axioms WT.SheetOK.comap

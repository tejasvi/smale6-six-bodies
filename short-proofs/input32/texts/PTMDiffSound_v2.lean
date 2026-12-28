import Mathlib
import PTMSemDefs_v1
import PTMDiff_v1
noncomputable section

set_option autoImplicit false

/-!
# S8: soundness of forward-mode differentiation (`PTMDiffSound_v2.lean`)

`diffP_sound`: for input node `k` of a program, the entry `(diffP one nf prog).2[k]` names an output node with the
value of node `k`, and per fibre direction an output node (node `1`, the zero, when the derivative is zero) holding the
partial derivative, so that node `k` has the stated `HasFDerivAt` in the fibre variables. Hypothesis: every `rcp`
argument is nonzero at the point.

Proof: one invariant `StOK` along the fold of `dStep`, indexed by newest-first positions, so that back-references and
the defaults (value `0`, entry `⟨1, []⟩`) line up on both sides.
-/

namespace PTM

open Finset

/-! ## The evaluator as a list fold -/

/-- value of one node on top of the newest-first value list `acc` -/
noncomputable def nodeVal (SC : ℕ) (b : ℕ → ℂ) (fins pins acc : List ℂ) (t : Node) : ℂ :=
  (semStep SC b fins pins acc t).headD 0

theorem semStep_eq (SC : ℕ) (b : ℕ → ℂ) (fins pins acc : List ℂ) (t : Node) :
    semStep SC b fins pins acc t = nodeVal SC b fins pins acc t :: acc := by
  cases t <;> rfl

theorem foldl_semStep (SC : ℕ) (b : ℕ → ℂ) (fins pins : List ℂ) (R : List Node) :
    ∀ acc : List ℂ, ∃ L : List ℂ, R.foldl (semStep SC b fins pins) acc = L ++ acc ∧ L.length = R.length := by
  induction R with
  | nil => intro acc; exact ⟨[], rfl, rfl⟩
  | cons t R ih =>
    intro acc
    obtain ⟨L, hL, hlen⟩ := ih (semStep SC b fins pins acc t)
    refine ⟨L ++ [nodeVal SC b fins pins acc t], ?_, ?_⟩
    · rw [List.foldl_cons, hL, semStep_eq, List.append_assoc, List.singleton_append]
    · simp [hlen]

theorem semP_append (SC : ℕ) (b : ℕ → ℂ) (fins pins : List ℂ) (O R : List Node) :
    ∃ L : List ℂ, semP SC b fins pins (O ++ R) = L ++ semP SC b fins pins O ∧ L.length = R.length := by
  unfold semP
  rw [List.foldl_append]
  exact foldl_semStep SC b fins pins R _

theorem dsemP_length (SC : ℕ) (b : ℕ → ℂ) (fins pins : List ℂ) (O : List Node) :
    (semP SC b fins pins O).length = O.length := by
  obtain ⟨L, hL, hlen⟩ := foldl_semStep SC b fins pins O []
  unfold semP
  rw [hL, List.append_nil, hlen]

theorem dsemP_snoc (SC : ℕ) (b : ℕ → ℂ) (fins pins : List ℂ) (l : List Node) (a : Node) :
    semP SC b fins pins (l ++ [a]) = nodeVal SC b fins pins (semP SC b fins pins l) a :: semP SC b fins pins l := by
  unfold semP
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil, semStep_eq]

theorem semP_snoc_head (SC : ℕ) (b : ℕ → ℂ) (fins pins : List ℂ) (l : List Node) (a : Node) :
    (semP SC b fins pins (l ++ [a])).getD 0 0 = nodeVal SC b fins pins (semP SC b fins pins l) a := by
  rw [dsemP_snoc, List.getD_cons_zero]

theorem semAt_eq (SC : ℕ) (b : ℕ → ℂ) (fins pins : List ℂ) (O : List Node) (p : ℕ) :
    semAt SC b fins pins O p = (semP SC b fins pins O).getD (O.length - 1 - p) 0 := by
  show (semP SC b fins pins O).getD ((semP SC b fins pins O).length - 1 - p) 0 = _
  rw [dsemP_length]

theorem semAt_append (SC : ℕ) (b : ℕ → ℂ) (fins pins : List ℂ) (O R : List Node) (p : ℕ) (hp : p < O.length) :
    semAt SC b fins pins (O ++ R) p = semAt SC b fins pins O p := by
  obtain ⟨L, hL, hlen⟩ := semP_append SC b fins pins O R
  rw [semAt_eq, semAt_eq, hL, List.getD_append_right _ _ _ _ (by rw [List.length_append, hlen]; omega)]
  congr 1
  rw [List.length_append, hlen]
  omega

/-! ## Output states -/

/-- value at absolute position `p` of the output program built so far -/
noncomputable def oval (SC : ℕ) (b : ℕ → ℂ) (fins pins : List ℂ) (st : DSt) (p : ℕ) : ℂ :=
  semAt SC b fins pins st.out.reverse p

/-- length counter correct, node `0` is `1`, node `1` is `0` -/
def DWF (SC : ℕ) (b : ℕ → ℂ) (fins pins : List ℂ) (st : DSt) : Prop :=
  st.len = st.out.length ∧ 2 ≤ st.len ∧ oval SC b fins pins st 0 = 1 ∧ oval SC b fins pins st 1 = 0

/-- `st'` appends nodes to the output of `st` -/
def ExtO (st st' : DSt) : Prop := ∃ R : List Node, st'.out = R ++ st.out ∧ st'.len = st.len + R.length

theorem ExtO.refl (st : DSt) : ExtO st st := ⟨[], rfl, rfl⟩

theorem ExtO.trans {s1 s2 s3 : DSt} (h1 : ExtO s1 s2) (h2 : ExtO s2 s3) : ExtO s1 s3 := by
  obtain ⟨R1, ho1, hl1⟩ := h1
  obtain ⟨R2, ho2, hl2⟩ := h2
  exact ⟨R2 ++ R1, by rw [ho2, ho1, List.append_assoc], by rw [hl2, hl1, List.length_append]; omega⟩

theorem ExtO.emit (st : DSt) (t : Node) : ExtO st (st.emit t) := ⟨[t], rfl, rfl⟩

theorem ExtO.len_le {st st' : DSt} (h : ExtO st st') : st.len ≤ st'.len := by
  obtain ⟨R, _, hl⟩ := h
  omega

section States

variable {SC : ℕ} {b : ℕ → ℂ} {fins pins : List ℂ}

theorem oval_ext {st st' : DSt} (hlen : st.len = st.out.length) (h : ExtO st st') {p : ℕ} (hp : p < st.len) :
    oval SC b fins pins st' p = oval SC b fins pins st p := by
  obtain ⟨R, ho, _⟩ := h
  unfold oval
  rw [ho, List.reverse_append]
  exact semAt_append SC b fins pins _ _ p (by rw [List.length_reverse]; omega)

theorem DWF_ext {st st' : DSt} (hw : DWF SC b fins pins st) (h : ExtO st st') : DWF SC b fins pins st' := by
  obtain ⟨hlen, h2, h0, h1⟩ := hw
  obtain ⟨R, ho, hl⟩ := h
  refine ⟨?_, by omega, ?_, ?_⟩
  · rw [hl, ho, List.length_append, hlen]; omega
  · rw [oval_ext hlen ⟨R, ho, hl⟩ (by omega)]; exact h0
  · rw [oval_ext hlen ⟨R, ho, hl⟩ (by omega)]; exact h1

theorem oval_emit {st : DSt} (hlen : st.len = st.out.length) (t : Node) :
    oval SC b fins pins (st.emit t) st.len = nodeVal SC b fins pins (semP SC b fins pins st.out.reverse) t := by
  unfold oval
  show semAt SC b fins pins (t :: st.out).reverse st.len = _
  rw [List.reverse_cons, semAt_eq, dsemP_snoc, List.length_append, List.length_reverse, List.length_singleton,
    show st.out.length + 1 - 1 - st.len = 0 by omega, List.getD_cons_zero]

theorem br_val {st : DSt} (hlen : st.len = st.out.length) {p : ℕ} (hp : p < st.len) :
    (semP SC b fins pins st.out.reverse).getD (st.br p - 1) 0 = oval SC b fins pins st p := by
  unfold oval DSt.br
  rw [semAt_eq, List.length_reverse]
  congr 1
  omega

theorem optpos_lt {st : DSt} (h2 : 2 ≤ st.len) (a : Option ℕ) (ha : ∀ p, a = some p → p < st.len) :
    a.getD 1 < st.len := by
  cases a with
  | none => show 1 < st.len; omega
  | some p => exact ha p rfl

/-! ## One derivative entry: spec of a direction rule -/

/-- the step `r` from `s` appends nodes and leaves at `r.2` (or at node `1`) the value `T` -/
def DSpec (SC : ℕ) (b : ℕ → ℂ) (fins pins : List ℂ) (s : DSt) (r : DSt × Option ℕ) (T : ℂ) : Prop :=
  ExtO s r.1 ∧ r.1.ents = s.ents ∧ (∀ p, r.2 = some p → p < r.1.len) ∧ oval SC b fins pins r.1 (r.2.getD 1) = T

theorem DSpec_none {s : DSt} (hws : DWF SC b fins pins s) : DSpec SC b fins pins s (s, none) 0 :=
  ⟨ExtO.refl s, rfl, fun p hp => (by cases hp), hws.2.2.2⟩

theorem DSpec_some {s : DSt} {p : ℕ} (hp : p < s.len) : DSpec SC b fins pins s (s, some p) (oval SC b fins pins s p) :=
  ⟨ExtO.refl s, rfl, fun p' hp' => by cases hp'; exact hp, rfl⟩

theorem DSpec_emit {s : DSt} (hws : DWF SC b fins pins s) (t : Node) :
    DSpec SC b fins pins s (s.emit t, some s.len) (nodeVal SC b fins pins (semP SC b fins pins s.out.reverse) t) :=
  ⟨ExtO.emit s t, rfl, fun p hp => by cases hp; show s.len < s.len + 1; omega, oval_emit hws.1 t⟩

theorem dAdd_spec {B s : DSt} (hwB : DWF SC b fins pins B) (hws : DWF SC b fins pins s) (hext : ExtO B s)
    (a c : Option ℕ) (ha : ∀ p, a = some p → p < B.len) (hc : ∀ p, c = some p → p < B.len) :
    DSpec SC b fins pins s (dAdd s a c) (oval SC b fins pins B (a.getD 1) + oval SC b fins pins B (c.getD 1)) := by
  have hBs := hext.len_le
  cases a with
  | none =>
    cases c with
    | none =>
      show DSpec SC b fins pins s (s, none) (oval SC b fins pins B 1 + oval SC b fins pins B 1)
      rw [hwB.2.2.2, add_zero]; exact DSpec_none hws
    | some q =>
      have hq := hc q rfl
      show DSpec SC b fins pins s (s, some q) (oval SC b fins pins B 1 + oval SC b fins pins B q)
      rw [hwB.2.2.2, zero_add, ← oval_ext hwB.1 hext hq]; exact DSpec_some (by omega)
  | some p0 =>
    have hp := ha p0 rfl
    cases c with
    | none =>
      show DSpec SC b fins pins s (s, some p0) (oval SC b fins pins B p0 + oval SC b fins pins B 1)
      rw [hwB.2.2.2, add_zero, ← oval_ext hwB.1 hext hp]; exact DSpec_some (by omega)
    | some q =>
      have hq := hc q rfl
      show DSpec SC b fins pins s (s.emit (.add (s.br p0) (s.br q)), some s.len)
        (oval SC b fins pins B p0 + oval SC b fins pins B q)
      convert DSpec_emit hws (.add (s.br p0) (s.br q)) using 1
      show _ = (semP SC b fins pins s.out.reverse).getD (s.br p0 - 1) 0 +
        (semP SC b fins pins s.out.reverse).getD (s.br q - 1) 0
      rw [br_val hws.1 (by omega), br_val hws.1 (by omega), oval_ext hwB.1 hext hp, oval_ext hwB.1 hext hq]

theorem dSub_spec {B s : DSt} (hwB : DWF SC b fins pins B) (hws : DWF SC b fins pins s) (hext : ExtO B s)
    (a c : Option ℕ) (ha : ∀ p, a = some p → p < B.len) (hc : ∀ p, c = some p → p < B.len) :
    DSpec SC b fins pins s (dSub s a c) (oval SC b fins pins B (a.getD 1) - oval SC b fins pins B (c.getD 1)) := by
  have hBs := hext.len_le
  cases a with
  | none =>
    cases c with
    | none =>
      show DSpec SC b fins pins s (s, none) (oval SC b fins pins B 1 - oval SC b fins pins B 1)
      rw [sub_self]; exact DSpec_none hws
    | some q =>
      have hq := hc q rfl
      show DSpec SC b fins pins s (s.emit (.neg (s.br q)), some s.len) (oval SC b fins pins B 1 - oval SC b fins pins B q)
      convert DSpec_emit hws (.neg (s.br q)) using 1
      show _ = -(semP SC b fins pins s.out.reverse).getD (s.br q - 1) 0
      rw [br_val hws.1 (by omega), oval_ext hwB.1 hext hq, hwB.2.2.2, zero_sub]
  | some p0 =>
    have hp := ha p0 rfl
    cases c with
    | none =>
      show DSpec SC b fins pins s (s, some p0) (oval SC b fins pins B p0 - oval SC b fins pins B 1)
      rw [hwB.2.2.2, sub_zero, ← oval_ext hwB.1 hext hp]; exact DSpec_some (by omega)
    | some q =>
      have hq := hc q rfl
      show DSpec SC b fins pins s (s.emit (.sub (s.br p0) (s.br q)), some s.len)
        (oval SC b fins pins B p0 - oval SC b fins pins B q)
      convert DSpec_emit hws (.sub (s.br p0) (s.br q)) using 1
      show _ = (semP SC b fins pins s.out.reverse).getD (s.br p0 - 1) 0 -
        (semP SC b fins pins s.out.reverse).getD (s.br q - 1) 0
      rw [br_val hws.1 (by omega), br_val hws.1 (by omega), oval_ext hwB.1 hext hp, oval_ext hwB.1 hext hq]

theorem dNeg_spec {B s : DSt} (hwB : DWF SC b fins pins B) (hws : DWF SC b fins pins s) (hext : ExtO B s)
    (a : Option ℕ) (ha : ∀ p, a = some p → p < B.len) :
    DSpec SC b fins pins s (dNeg s a) (-oval SC b fins pins B (a.getD 1)) := by
  have hBs := hext.len_le
  cases a with
  | none =>
    show DSpec SC b fins pins s (s, none) (-oval SC b fins pins B 1)
    rw [hwB.2.2.2, neg_zero]; exact DSpec_none hws
  | some p0 =>
    have hp := ha p0 rfl
    show DSpec SC b fins pins s (s.emit (.neg (s.br p0)), some s.len) (-oval SC b fins pins B p0)
    convert DSpec_emit hws (.neg (s.br p0)) using 1
    show _ = -(semP SC b fins pins s.out.reverse).getD (s.br p0 - 1) 0
    rw [br_val hws.1 (by omega), oval_ext hwB.1 hext hp]

theorem dSmul_spec {B s : DSt} (hwB : DWF SC b fins pins B) (hws : DWF SC b fins pins s) (hext : ExtO B s)
    (k : ℤ) (a : Option ℕ) (ha : ∀ p, a = some p → p < B.len) :
    DSpec SC b fins pins s (dSmul s k a) ((k : ℂ) * oval SC b fins pins B (a.getD 1)) := by
  have hBs := hext.len_le
  cases a with
  | none =>
    show DSpec SC b fins pins s (s, none) ((k : ℂ) * oval SC b fins pins B 1)
    rw [hwB.2.2.2, mul_zero]; exact DSpec_none hws
  | some p0 =>
    have hp := ha p0 rfl
    show DSpec SC b fins pins s (s.emit (.smul k (s.br p0)), some s.len) ((k : ℂ) * oval SC b fins pins B p0)
    convert DSpec_emit hws (.smul k (s.br p0)) using 1
    show _ = (k : ℂ) * (semP SC b fins pins s.out.reverse).getD (s.br p0 - 1) 0
    rw [br_val hws.1 (by omega), oval_ext hwB.1 hext hp]

theorem dMul_spec {B s : DSt} (hwB : DWF SC b fins pins B) (hws : DWF SC b fins pins s) (hext : ExtO B s)
    (vx vy : ℕ) (hvx : vx < B.len) (hvy : vy < B.len)
    (a c : Option ℕ) (ha : ∀ p, a = some p → p < B.len) (hc : ∀ p, c = some p → p < B.len) :
    DSpec SC b fins pins s (dMul s vx vy a c)
      (oval SC b fins pins B (a.getD 1) * oval SC b fins pins B vy +
        oval SC b fins pins B vx * oval SC b fins pins B (c.getD 1)) := by
  have hBs := hext.len_le
  cases a with
  | none =>
    cases c with
    | none =>
      show DSpec SC b fins pins s (s, none)
        (oval SC b fins pins B 1 * oval SC b fins pins B vy + oval SC b fins pins B vx * oval SC b fins pins B 1)
      rw [hwB.2.2.2, zero_mul, mul_zero, add_zero]; exact DSpec_none hws
    | some q =>
      have hq := hc q rfl
      show DSpec SC b fins pins s (s.emit (.mul (s.br vx) (s.br q)), some s.len)
        (oval SC b fins pins B 1 * oval SC b fins pins B vy + oval SC b fins pins B vx * oval SC b fins pins B q)
      convert DSpec_emit hws (.mul (s.br vx) (s.br q)) using 1
      show _ = (semP SC b fins pins s.out.reverse).getD (s.br vx - 1) 0 *
        (semP SC b fins pins s.out.reverse).getD (s.br q - 1) 0
      rw [br_val hws.1 (by omega), br_val hws.1 (by omega), oval_ext hwB.1 hext hvx, oval_ext hwB.1 hext hq,
        hwB.2.2.2, zero_mul, zero_add]
  | some p0 =>
    have hp := ha p0 rfl
    cases c with
    | none =>
      show DSpec SC b fins pins s (s.emit (.mul (s.br p0) (s.br vy)), some s.len)
        (oval SC b fins pins B p0 * oval SC b fins pins B vy + oval SC b fins pins B vx * oval SC b fins pins B 1)
      convert DSpec_emit hws (.mul (s.br p0) (s.br vy)) using 1
      show _ = (semP SC b fins pins s.out.reverse).getD (s.br p0 - 1) 0 *
        (semP SC b fins pins s.out.reverse).getD (s.br vy - 1) 0
      rw [br_val hws.1 (by omega), br_val hws.1 (by omega), oval_ext hwB.1 hext hp, oval_ext hwB.1 hext hvy,
        hwB.2.2.2, mul_zero, add_zero]
    | some q =>
      have hq := hc q rfl
      show DSpec SC b fins pins s (dMul s vx vy (some p0) (some q))
        (oval SC b fins pins B p0 * oval SC b fins pins B vy + oval SC b fins pins B vx * oval SC b fins pins B q)
      have hw1 : DWF SC b fins pins (s.emit (.mul (s.br p0) (s.br vy))) := DWF_ext hws (ExtO.emit s _)
      have hw2 : DWF SC b fins pins ((s.emit (.mul (s.br p0) (s.br vy))).emit
          (.mul ((s.emit (.mul (s.br p0) (s.br vy))).br vx) ((s.emit (.mul (s.br p0) (s.br vy))).br q))) :=
        DWF_ext hw1 (ExtO.emit _ _)
      have he1 : ExtO B (s.emit (.mul (s.br p0) (s.br vy))) := hext.trans (ExtO.emit s _)
      have v1 : oval SC b fins pins (s.emit (.mul (s.br p0) (s.br vy))) s.len =
          oval SC b fins pins B p0 * oval SC b fins pins B vy := by
        rw [oval_emit hws.1]
        show (semP SC b fins pins s.out.reverse).getD (s.br p0 - 1) 0 *
          (semP SC b fins pins s.out.reverse).getD (s.br vy - 1) 0 = _
        rw [br_val hws.1 (by omega), br_val hws.1 (by omega), oval_ext hwB.1 hext hp, oval_ext hwB.1 hext hvy]
      have hl1 : (s.emit (.mul (s.br p0) (s.br vy))).len = s.len + 1 := rfl
      have v2 : oval SC b fins pins ((s.emit (.mul (s.br p0) (s.br vy))).emit
          (.mul ((s.emit (.mul (s.br p0) (s.br vy))).br vx) ((s.emit (.mul (s.br p0) (s.br vy))).br q)))
          (s.len + 1) = oval SC b fins pins B vx * oval SC b fins pins B q := by
        rw [← hl1, oval_emit hw1.1]
        show (semP SC b fins pins (s.emit (.mul (s.br p0) (s.br vy))).out.reverse).getD
            ((s.emit (.mul (s.br p0) (s.br vy))).br vx - 1) 0 *
          (semP SC b fins pins (s.emit (.mul (s.br p0) (s.br vy))).out.reverse).getD
            ((s.emit (.mul (s.br p0) (s.br vy))).br q - 1) 0 = _
        rw [br_val hw1.1 (by rw [hl1]; omega), br_val hw1.1 (by rw [hl1]; omega), oval_ext hwB.1 he1 hvx,
          oval_ext hwB.1 he1 hq]
      have hl2 : ((s.emit (.mul (s.br p0) (s.br vy))).emit
          (.mul ((s.emit (.mul (s.br p0) (s.br vy))).br vx) ((s.emit (.mul (s.br p0) (s.br vy))).br q))).len =
          s.len + 1 + 1 := rfl
      refine ⟨(ExtO.emit s _).trans ((ExtO.emit _ _).trans (ExtO.emit _ _)), rfl, ?_, ?_⟩
      · intro p hp'
        cases hp'
        show s.len + 1 + 1 < s.len + 1 + 1 + 1
        omega
      · show oval SC b fins pins (((s.emit (.mul (s.br p0) (s.br vy))).emit
            (.mul ((s.emit (.mul (s.br p0) (s.br vy))).br vx) ((s.emit (.mul (s.br p0) (s.br vy))).br q))).emit
            (.add (((s.emit (.mul (s.br p0) (s.br vy))).emit (.mul ((s.emit (.mul (s.br p0) (s.br vy))).br vx)
              ((s.emit (.mul (s.br p0) (s.br vy))).br q))).br s.len)
              (((s.emit (.mul (s.br p0) (s.br vy))).emit (.mul ((s.emit (.mul (s.br p0) (s.br vy))).br vx)
              ((s.emit (.mul (s.br p0) (s.br vy))).br q))).br (s.len + 1)))) (s.len + 1 + 1) = _
        rw [← hl2, oval_emit hw2.1]
        show (semP SC b fins pins _).getD (_ - 1) 0 + (semP SC b fins pins _).getD (_ - 1) 0 = _
        rw [br_val hw2.1 (by show s.len < s.len + 1 + 1; omega),
          br_val hw2.1 (by show s.len + 1 < s.len + 1 + 1; omega),
          oval_ext hw1.1 (ExtO.emit _ _) (show s.len < s.len + 1 by omega), v1, v2]

theorem dRcp_spec {B s : DSt} (hwB : DWF SC b fins pins B) (hws : DWF SC b fins pins s) (hext : ExtO B s)
    (qp : ℕ) (hqp : qp < B.len) (a : Option ℕ) (ha : ∀ p, a = some p → p < B.len) :
    DSpec SC b fins pins s (dRcp s qp a) (-(oval SC b fins pins B qp * oval SC b fins pins B (a.getD 1))) := by
  have hBs := hext.len_le
  cases a with
  | none =>
    show DSpec SC b fins pins s (s, none) (-(oval SC b fins pins B qp * oval SC b fins pins B 1))
    rw [hwB.2.2.2, mul_zero, neg_zero]; exact DSpec_none hws
  | some p0 =>
    have hp := ha p0 rfl
    show DSpec SC b fins pins s (dRcp s qp (some p0)) (-(oval SC b fins pins B qp * oval SC b fins pins B p0))
    have hw1 : DWF SC b fins pins (s.emit (.mul (s.br qp) (s.br p0))) := DWF_ext hws (ExtO.emit s _)
    have v1 : oval SC b fins pins (s.emit (.mul (s.br qp) (s.br p0))) s.len =
        oval SC b fins pins B qp * oval SC b fins pins B p0 := by
      rw [oval_emit hws.1]
      show (semP SC b fins pins s.out.reverse).getD (s.br qp - 1) 0 *
        (semP SC b fins pins s.out.reverse).getD (s.br p0 - 1) 0 = _
      rw [br_val hws.1 (by omega), br_val hws.1 (by omega), oval_ext hwB.1 hext hqp, oval_ext hwB.1 hext hp]
    refine ⟨(ExtO.emit s _).trans (ExtO.emit _ _), rfl, ?_, ?_⟩
    · intro p hp'
      cases hp'
      show s.len + 1 < s.len + 1 + 1
      omega
    · show oval SC b fins pins ((s.emit (.mul (s.br qp) (s.br p0))).emit
          (.neg ((s.emit (.mul (s.br qp) (s.br p0))).br s.len))) (s.len + 1) = _
      rw [show s.len + 1 = (s.emit (.mul (s.br qp) (s.br p0))).len from rfl, oval_emit hw1.1]
      show -(semP SC b fins pins _).getD (_ - 1) 0 = _
      rw [br_val hw1.1 (by show s.len < s.len + 1; omega), v1]

/-- `dMap` threads the state through the directions `j0, j0 + 1, ...` -/
theorem dMap_spec (s0 : DSt) (f : DSt → ℕ → DSt × Option ℕ) (T : ℕ → ℂ)
    (hf : ∀ s j, DWF SC b fins pins s → ExtO s0 s → DSpec SC b fins pins s (f s j) (T j)) :
    ∀ (k j0 : ℕ) (s : DSt), DWF SC b fins pins s → ExtO s0 s →
      ∃ s' L, dMap s f k j0 = (s', L) ∧ ExtO s s' ∧ s'.ents = s.ents ∧ L.length = k ∧
        ∀ i < k, (∀ p, L.getD i none = some p → p < s'.len) ∧
          oval SC b fins pins s' ((L.getD i none).getD 1) = T (j0 + i) := by
  intro k
  induction k with
  | zero =>
    intro j0 s _ _
    exact ⟨s, [], rfl, ExtO.refl s, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ k ih =>
    intro j0 s hs hs0
    obtain ⟨he1, hen1, hp1, hv1⟩ := hf s j0 hs hs0
    have hw1 : DWF SC b fins pins (f s j0).1 := DWF_ext hs he1
    obtain ⟨s2, L2, hdm2, he2, hen2, hlen2, hall2⟩ := ih (j0 + 1) (f s j0).1 hw1 (hs0.trans he1)
    refine ⟨s2, (f s j0).2 :: L2, ?_, he1.trans he2, by rw [hen2, hen1], by rw [List.length_cons, hlen2], ?_⟩
    · show ((dMap (f s j0).1 f k (j0 + 1)).1, (f s j0).2 :: (dMap (f s j0).1 f k (j0 + 1)).2) = _
      rw [hdm2]
    · intro i hi
      cases i with
      | zero =>
        rw [List.getD_cons_zero, Nat.add_zero]
        have hlt : ((f s j0).2.getD 1) < (f s j0).1.len := optpos_lt hw1.2.1 _ hp1
        refine ⟨fun p hp => lt_of_lt_of_le (hp1 p hp) he2.len_le, ?_⟩
        rw [oval_ext hw1.1 he2 hlt, hv1]
      | succ i =>
        rw [List.getD_cons_succ]
        obtain ⟨hp, hv⟩ := hall2 i (by omega)
        refine ⟨hp, ?_⟩
        rw [hv]
        congr 1
        omega

end States

/-! ## Derivative operators -/

/-- `∑_j c j • proj j` -/
noncomputable def sproj (nf : ℕ) (c : Fin nf → ℂ) : (Fin nf → ℂ) →L[ℂ] ℂ :=
  ∑ j : Fin nf, c j • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin nf => ℂ) j

theorem sproj_apply (nf : ℕ) (c v : Fin nf → ℂ) : sproj nf c v = ∑ j, c j * v j := by
  simp [sproj]

theorem sproj_ext (nf : ℕ) (c c' : Fin nf → ℂ) (h : ∀ j, c j = c' j) : sproj nf c = sproj nf c' :=
  congrArg (sproj nf) (funext h)

theorem sproj_add (nf : ℕ) (a c : Fin nf → ℂ) : sproj nf a + sproj nf c = sproj nf (fun j => a j + c j) := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp [sproj_apply, Finset.sum_add_distrib, add_mul]

theorem sproj_sub (nf : ℕ) (a c : Fin nf → ℂ) : sproj nf a - sproj nf c = sproj nf (fun j => a j - c j) := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp [sproj_apply, Finset.sum_sub_distrib, sub_mul]

theorem sproj_neg (nf : ℕ) (a : Fin nf → ℂ) : -sproj nf a = sproj nf (fun j => -a j) := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp [sproj_apply, Finset.sum_neg_distrib, neg_mul]

theorem sproj_smul (nf : ℕ) (r : ℂ) (a : Fin nf → ℂ) : r • sproj nf a = sproj nf (fun j => r * a j) := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp [sproj_apply, Finset.mul_sum, mul_assoc]

theorem sproj_zero (nf : ℕ) : sproj nf (fun _ => 0) = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp [sproj_apply]

/-! ## The invariant -/

/-- the derivative operator of an entry, read from the output values -/
noncomputable def dop (SC : ℕ) (b : ℕ → ℂ) (fins pins : List ℂ) (nf : ℕ) (st : DSt) (E : DEnt) :
    (Fin nf → ℂ) →L[ℂ] ℂ :=
  sproj nf (fun j => oval SC b fins pins st ((E.d.getD (j : ℕ) none).getD 1))

/-- entry `E` describes the newest-first input node `m` of `l` at the fibre point `z` -/
def EntOK (SC : ℕ) (b : ℕ → ℂ) (pins : List ℂ) (nf : ℕ) (z : Fin nf → ℂ) (st : DSt) (l : List Node) (E : DEnt)
    (m : ℕ) : Prop :=
  E.v < st.len ∧ oval SC b (List.ofFn z) pins st E.v = (semP SC b (List.ofFn z) pins l).getD m 0 ∧
    (∀ j p, E.d.getD j none = some p → p < st.len) ∧
    HasFDerivAt (fun w : Fin nf → ℂ => (semP SC b (List.ofFn w) pins l).getD m 0)
      (dop SC b (List.ofFn z) pins nf st E) z

/-- the state after the prefix `l` describes every node of `l` -/
def StOK (SC : ℕ) (b : ℕ → ℂ) (pins : List ℂ) (nf : ℕ) (z : Fin nf → ℂ) (st : DSt) (l : List Node) : Prop :=
  DWF SC b (List.ofFn z) pins st ∧ st.ents.length = l.length ∧
    ∀ m, EntOK SC b pins nf z st l (st.ents.getD m ⟨1, []⟩) m

section Inv

variable {SC : ℕ} {b : ℕ → ℂ} {pins : List ℂ} {nf : ℕ} {z : Fin nf → ℂ}

theorem dop_ext {fins : List ℂ} {st st' : DSt} (hw : DWF SC b fins pins st) (h : ExtO st st') (E : DEnt)
    (hE : ∀ j p, E.d.getD j none = some p → p < st.len) :
    dop SC b fins pins nf st' E = dop SC b fins pins nf st E := by
  unfold dop
  apply sproj_ext
  intro j
  rw [oval_ext hw.1 h (optpos_lt hw.2.1 _ (hE j))]

theorem dop_zero {fins : List ℂ} {st : DSt} (hw : DWF SC b fins pins st) (E : DEnt)
    (hE : ∀ j : ℕ, E.d.getD j none = none) : dop SC b fins pins nf st E = 0 := by
  unfold dop
  refine (sproj_ext nf _ (fun _ => 0) (fun j => ?_)).trans (sproj_zero nf)
  simp only [hE, Option.getD_none, hw.2.2.2]

theorem EntOK_ext {st st' : DSt} (hw : DWF SC b (List.ofFn z) pins st) (h : ExtO st st') {l : List Node}
    {E : DEnt} {m : ℕ} (hE : EntOK SC b pins nf z st l E m) : EntOK SC b pins nf z st' l E m := by
  obtain ⟨hv, hval, hpos, hder⟩ := hE
  have hle := h.len_le
  refine ⟨by omega, ?_, fun j p hj => lt_of_lt_of_le (hpos j p hj) hle, ?_⟩
  · rw [oval_ext hw.1 h hv]; exact hval
  · rw [dop_ext hw h E hpos]; exact hder

theorem EntOK_shift {st : DSt} {l : List Node} {E : DEnt} {m : ℕ} (a : Node)
    (hE : EntOK SC b pins nf z st l E m) : EntOK SC b pins nf z st (l ++ [a]) E (m + 1) := by
  obtain ⟨hv, hval, hpos, hder⟩ := hE
  refine ⟨hv, ?_, hpos, ?_⟩
  · rw [dsemP_snoc, List.getD_cons_succ]; exact hval
  · simp only [dsemP_snoc, List.getD_cons_succ]; exact hder

theorem EntOK_default {st : DSt} (hw : DWF SC b (List.ofFn z) pins st) {l : List Node} {m : ℕ}
    (hm : l.length ≤ m) : EntOK SC b pins nf z st l ⟨1, []⟩ m := by
  have h0 : ∀ w : Fin nf → ℂ, (semP SC b (List.ofFn w) pins l).getD m 0 = 0 :=
    fun w => List.getD_eq_default _ _ (by rw [dsemP_length]; exact hm)
  refine ⟨by show 1 < st.len; have := hw.2.1; omega, by rw [h0 z]; exact hw.2.2.2,
    fun j p hj => by simp at hj, ?_⟩
  rw [dop_zero hw ⟨1, []⟩ (fun j => by simp)]
  simp only [h0]
  exact hasFDerivAt_const 0 z

theorem stOK_push {st st' : DSt} {l : List Node} {a : Node} {newE : DEnt}
    (h : StOK SC b pins nf z st l) (hext : ExtO st st') (hents : st'.ents = newE :: st.ents)
    (hnew : EntOK SC b pins nf z st' (l ++ [a]) newE 0) : StOK SC b pins nf z st' (l ++ [a]) := by
  obtain ⟨hw, hlen, hall⟩ := h
  refine ⟨DWF_ext hw hext, by rw [hents, List.length_cons, hlen, List.length_append, List.length_singleton], ?_⟩
  intro m
  cases m with
  | zero => rw [hents, List.getD_cons_zero]; exact hnew
  | succ m =>
    rw [hents, List.getD_cons_succ]
    exact EntOK_shift a (EntOK_ext hw hext (hall m))

/-- a node whose derivative entries come from `dMap` over the state `s0` -/
theorem stOK_dmap {st : DSt} {l : List Node} {a : Node} (h : StOK SC b pins nf z st l)
    (s0 : DSt) (hw0 : DWF SC b (List.ofFn z) pins s0) (hext0 : ExtO st s0) (hlt : st.len < s0.len)
    (f : DSt → ℕ → DSt × Option ℕ) (T : ℕ → ℂ)
    (hf : ∀ s j, DWF SC b (List.ofFn z) pins s → ExtO s0 s → DSpec SC b (List.ofFn z) pins s (f s j) (T j))
    (uval : (Fin nf → ℂ) → ℂ) (hu : ∀ w, (semP SC b (List.ofFn w) pins (l ++ [a])).getD 0 0 = uval w)
    (hv : oval SC b (List.ofFn z) pins s0 st.len = uval z)
    (hd : HasFDerivAt uval (sproj nf (fun j => T j)) z)
    (hstep : dStep nf st a =
      ⟨(dMap s0 f nf 0).1.out, (dMap s0 f nf 0).1.len, ⟨st.len, (dMap s0 f nf 0).2⟩ :: st.ents⟩) :
    StOK SC b pins nf z (dStep nf st a) (l ++ [a]) := by
  obtain ⟨s', L, hdm, he, _, hlenL, hall⟩ := dMap_spec s0 f T hf nf 0 s0 hw0 (ExtO.refl s0)
  rw [hstep, hdm]
  have hlt' : st.len < s'.len := lt_of_lt_of_le hlt he.len_le
  refine stOK_push (st' := ⟨s'.out, s'.len, ⟨st.len, L⟩ :: st.ents⟩) (newE := ⟨st.len, L⟩) h ?_ rfl ?_
  · obtain ⟨R0, ho0, hl0⟩ := hext0
    obtain ⟨R, ho, hl⟩ := he
    exact ⟨R ++ R0, by show s'.out = _; rw [ho, ho0, List.append_assoc],
      by show s'.len = _; rw [hl, hl0, List.length_append]; omega⟩
  · refine ⟨hlt', ?_, ?_, ?_⟩
    · show oval SC b (List.ofFn z) pins s' st.len = _
      rw [oval_ext hw0.1 he hlt, hv, hu]
    · intro j p hj
      by_cases hjL : j < nf
      · exact (hall j hjL).1 p hj
      · change L.getD j none = some p at hj
        rw [List.getD_eq_default L none (by rw [hlenL]; omega)] at hj
        exact absurd hj (by simp)
    · rw [show (fun w : Fin nf → ℂ => (semP SC b (List.ofFn w) pins (l ++ [a])).getD 0 0) = uval from funext hu]
      refine hd.congr_fderiv ?_
      unfold dop
      apply sproj_ext
      intro j
      have hj := (hall j j.isLt).2
      rw [Nat.zero_add] at hj
      exact hj.symm

/-- a node with one emitted output node and given derivative entries -/
theorem stOK_simple {st : DSt} {l : List Node} {a : Node} (h : StOK SC b pins nf z st l) (t : Node)
    (d : List (Option ℕ)) (hd : ∀ j p, d.getD j none = some p → p < st.len + 1)
    (uval : (Fin nf → ℂ) → ℂ) (hu : ∀ w, (semP SC b (List.ofFn w) pins (l ++ [a])).getD 0 0 = uval w)
    (hv : nodeVal SC b (List.ofFn z) pins (semP SC b (List.ofFn z) pins st.out.reverse) t = uval z)
    (hder : HasFDerivAt uval (dop SC b (List.ofFn z) pins nf (st.emit t) ⟨st.len, d⟩) z)
    (hstep : dStep nf st a = ⟨(st.emit t).out, (st.emit t).len, ⟨st.len, d⟩ :: st.ents⟩) :
    StOK SC b pins nf z (dStep nf st a) (l ++ [a]) := by
  rw [hstep]
  refine stOK_push (st' := ⟨(st.emit t).out, (st.emit t).len, ⟨st.len, d⟩ :: st.ents⟩) (newE := ⟨st.len, d⟩) h
    ⟨[t], rfl, rfl⟩ rfl ⟨by show st.len < st.len + 1; omega, ?_, hd, ?_⟩
  · show oval SC b (List.ofFn z) pins (st.emit t) st.len = _
    rw [oval_emit h.1.1, hv, hu]
  · rw [show (fun w : Fin nf → ℂ => (semP SC b (List.ofFn w) pins (l ++ [a])).getD 0 0) = uval from funext hu]
    exact hder

theorem getD_replicate_none (n j : ℕ) : (List.replicate n (none : Option ℕ)).getD j none = none := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

theorem getD_fv (n k j : ℕ) :
    ((List.range n).map (fun j => if j = k then some 0 else none)).getD j none =
      if j < n ∧ j = k then some 0 else none := by
  by_cases hj : j < n
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
    by_cases hjk : j = k
    · subst hjk; simp [hj]
    · simp [hj, hjk]
  · rw [List.getD_eq_default _ _ (by rw [List.length_map, List.length_range]; omega)]
    simp [hj]

/-- a node without derivative (`bv`, `pv`, `cst`) -/
theorem stOK_const {st : DSt} {l : List Node} {a : Node} (h : StOK SC b pins nf z st l) (t : Node) (c : ℂ)
    (hu : ∀ w : Fin nf → ℂ, (semP SC b (List.ofFn w) pins (l ++ [a])).getD 0 0 = c)
    (hv : nodeVal SC b (List.ofFn z) pins (semP SC b (List.ofFn z) pins st.out.reverse) t = c)
    (hstep : dStep nf st a = ⟨(st.emit t).out, (st.emit t).len, ⟨st.len, List.replicate nf none⟩ :: st.ents⟩) :
    StOK SC b pins nf z (dStep nf st a) (l ++ [a]) := by
  have hw1 := DWF_ext h.1 (ExtO.emit st t)
  refine stOK_simple h t (List.replicate nf none) (fun j p hj => by rw [getD_replicate_none] at hj; cases hj)
    (fun _ => c) hu hv ?_ hstep
  rw [dop_zero hw1 _ (fun j => getD_replicate_none nf j)]
  exact hasFDerivAt_const c z

/-- one step of the fold -/
theorem step_ok {st : DSt} {l : List Node} (a : Node) (h : StOK SC b pins nf z st l)
    (hrcp_l : ∀ x r, a = .rcp x r → x - 1 < l.length → (semP SC b (List.ofFn z) pins l).getD (x - 1) 0 ≠ 0) :
    StOK SC b pins nf z (dStep nf st a) (l ++ [a]) := by
  have hw := h.1
  have hlen := hw.1
  have hents := h.2.2
  cases a with
  | bv i =>
    exact stOK_const h (.bv i) (b i) (fun w => (semP_snoc_head SC b (List.ofFn w) pins l _).trans rfl) rfl rfl
  | pv k =>
    exact stOK_const h (.pv k) (pins.getD k 0)
      (fun w => (semP_snoc_head SC b (List.ofFn w) pins l _).trans rfl) rfl rfl
  | cst ca cc =>
    exact stOK_const h (.cst ca cc) (((ca : ℂ) + (cc : ℂ) * Complex.I) / 2 ^ SC)
      (fun w => (semP_snoc_head SC b (List.ofFn w) pins l _).trans rfl) rfl rfl
  | fv k =>
    have hw1 := DWF_ext hw (ExtO.emit st (.fv k))
    refine stOK_simple h (.fv k) ((List.range nf).map (fun j => if j = k then some 0 else none)) ?_
      (fun w => (List.ofFn w).getD k 0) (fun w => (semP_snoc_head SC b (List.ofFn w) pins l _).trans rfl)
      rfl ?_ rfl
    · intro j p hj
      rw [getD_fv] at hj
      split_ifs at hj
      cases hj
      omega
    · by_cases hk : k < nf
      · have hfun : (fun w : Fin nf → ℂ => (List.ofFn w).getD k 0) = fun w => w ⟨k, hk⟩ := by
          funext w
          simp [List.getD_eq_getElem?_getD, hk]
        rw [hfun]
        refine (hasFDerivAt_apply (𝕜 := ℂ) (⟨k, hk⟩ : Fin nf) z).congr_fderiv ?_
        refine ContinuousLinearMap.ext fun v => ?_
        unfold dop
        rw [sproj_apply, Finset.sum_eq_single (⟨k, hk⟩ : Fin nf)]
        · simp [hk, hw1.2.2.1]
        · intro j _ hj
          have hne : ¬ ((j : ℕ) < nf ∧ (j : ℕ) = k) := fun h' => hj (Fin.ext h'.2)
          simp only [getD_fv, hne, ↓reduceIte, Option.getD_none, hw1.2.2.2, zero_mul]
        · intro h'
          exact absurd (Finset.mem_univ _) h'
      · have hfun : (fun w : Fin nf → ℂ => (List.ofFn w).getD k 0) = fun _ => 0 := by
          funext w
          exact List.getD_eq_default _ _ (by rw [List.length_ofFn]; omega)
        rw [hfun, dop_zero hw1]
        · exact hasFDerivAt_const 0 z
        · intro j
          rw [getD_fv]
          have hne : ¬ (j < nf ∧ j = k) := fun h' => hk (h'.2 ▸ h'.1)
          simp only [hne, ↓reduceIte]
  | norm x =>
    obtain ⟨hv, hval, hpos, hder⟩ := hents (x - 1)
    refine stOK_simple h (.norm (st.br (st.ents.getD (x - 1) ⟨1, []⟩).v)) (st.ents.getD (x - 1) ⟨1, []⟩).d
      (fun j p hj => by have := hpos j p hj; omega)
      (fun w => (semP SC b (List.ofFn w) pins l).getD (x - 1) 0)
      (fun w => (semP_snoc_head SC b (List.ofFn w) pins l _).trans rfl) ?_ ?_ rfl
    · show (semP SC b (List.ofFn z) pins st.out.reverse).getD (st.br (st.ents.getD (x - 1) ⟨1, []⟩).v - 1) 0 = _
      rw [br_val hlen hv]; exact hval
    · have e := dop_ext (nf := nf) hw (ExtO.emit st (.norm (st.br (st.ents.getD (x - 1) ⟨1, []⟩).v)))
        ⟨st.len, (st.ents.getD (x - 1) ⟨1, []⟩).d⟩ hpos
      rw [e]
      exact hder
  | add x y =>
    obtain ⟨hvx, hvalx, hposx, hderx⟩ := hents (x - 1)
    obtain ⟨hvy, hvaly, hposy, hdery⟩ := hents (y - 1)
    refine stOK_dmap h _ (DWF_ext hw (ExtO.emit st _)) (ExtO.emit st _) (by show st.len < st.len + 1; omega)
      (fun s j => dAdd s (dGet (st.ents.getD (x - 1) ⟨1, []⟩) j) (dGet (st.ents.getD (y - 1) ⟨1, []⟩) j))
      (fun j => oval SC b (List.ofFn z) pins st ((dGet (st.ents.getD (x - 1) ⟨1, []⟩) j).getD 1) +
        oval SC b (List.ofFn z) pins st ((dGet (st.ents.getD (y - 1) ⟨1, []⟩) j).getD 1))
      (fun s j hs hs0 => dAdd_spec hw hs ((ExtO.emit st _).trans hs0) _ _ (hposx j) (hposy j))
      (fun w => (semP SC b (List.ofFn w) pins l).getD (x - 1) 0 + (semP SC b (List.ofFn w) pins l).getD (y - 1) 0)
      (fun w => (semP_snoc_head SC b (List.ofFn w) pins l _).trans rfl) ?_ ?_ rfl
    · rw [oval_emit hlen]
      show (semP SC b (List.ofFn z) pins st.out.reverse).getD (st.br (st.ents.getD (x - 1) ⟨1, []⟩).v - 1) 0 +
        (semP SC b (List.ofFn z) pins st.out.reverse).getD (st.br (st.ents.getD (y - 1) ⟨1, []⟩).v - 1) 0 = _
      rw [br_val hlen hvx, br_val hlen hvy, hvalx, hvaly]
    · refine (hderx.fun_add hdery).congr_fderiv ?_
      unfold dop
      rw [sproj_add]
      apply sproj_ext
      intro j
      rfl
  | sub x y =>
    obtain ⟨hvx, hvalx, hposx, hderx⟩ := hents (x - 1)
    obtain ⟨hvy, hvaly, hposy, hdery⟩ := hents (y - 1)
    refine stOK_dmap h _ (DWF_ext hw (ExtO.emit st _)) (ExtO.emit st _) (by show st.len < st.len + 1; omega)
      (fun s j => dSub s (dGet (st.ents.getD (x - 1) ⟨1, []⟩) j) (dGet (st.ents.getD (y - 1) ⟨1, []⟩) j))
      (fun j => oval SC b (List.ofFn z) pins st ((dGet (st.ents.getD (x - 1) ⟨1, []⟩) j).getD 1) -
        oval SC b (List.ofFn z) pins st ((dGet (st.ents.getD (y - 1) ⟨1, []⟩) j).getD 1))
      (fun s j hs hs0 => dSub_spec hw hs ((ExtO.emit st _).trans hs0) _ _ (hposx j) (hposy j))
      (fun w => (semP SC b (List.ofFn w) pins l).getD (x - 1) 0 - (semP SC b (List.ofFn w) pins l).getD (y - 1) 0)
      (fun w => (semP_snoc_head SC b (List.ofFn w) pins l _).trans rfl) ?_ ?_ rfl
    · rw [oval_emit hlen]
      show (semP SC b (List.ofFn z) pins st.out.reverse).getD (st.br (st.ents.getD (x - 1) ⟨1, []⟩).v - 1) 0 -
        (semP SC b (List.ofFn z) pins st.out.reverse).getD (st.br (st.ents.getD (y - 1) ⟨1, []⟩).v - 1) 0 = _
      rw [br_val hlen hvx, br_val hlen hvy, hvalx, hvaly]
    · refine (hderx.fun_sub hdery).congr_fderiv ?_
      unfold dop
      rw [sproj_sub]
      apply sproj_ext
      intro j
      rfl
  | neg x =>
    obtain ⟨hvx, hvalx, hposx, hderx⟩ := hents (x - 1)
    refine stOK_dmap h _ (DWF_ext hw (ExtO.emit st _)) (ExtO.emit st _) (by show st.len < st.len + 1; omega)
      (fun s j => dNeg s (dGet (st.ents.getD (x - 1) ⟨1, []⟩) j))
      (fun j => -oval SC b (List.ofFn z) pins st ((dGet (st.ents.getD (x - 1) ⟨1, []⟩) j).getD 1))
      (fun s j hs hs0 => dNeg_spec hw hs ((ExtO.emit st _).trans hs0) _ (hposx j))
      (fun w => -(semP SC b (List.ofFn w) pins l).getD (x - 1) 0)
      (fun w => (semP_snoc_head SC b (List.ofFn w) pins l _).trans rfl) ?_ ?_ rfl
    · rw [oval_emit hlen]
      show -(semP SC b (List.ofFn z) pins st.out.reverse).getD (st.br (st.ents.getD (x - 1) ⟨1, []⟩).v - 1) 0 = _
      rw [br_val hlen hvx, hvalx]
    · refine hderx.fun_neg.congr_fderiv ?_
      unfold dop
      rw [sproj_neg]
      apply sproj_ext
      intro j
      rfl
  | smul k x =>
    obtain ⟨hvx, hvalx, hposx, hderx⟩ := hents (x - 1)
    refine stOK_dmap h _ (DWF_ext hw (ExtO.emit st _)) (ExtO.emit st _) (by show st.len < st.len + 1; omega)
      (fun s j => dSmul s k (dGet (st.ents.getD (x - 1) ⟨1, []⟩) j))
      (fun j => (k : ℂ) * oval SC b (List.ofFn z) pins st ((dGet (st.ents.getD (x - 1) ⟨1, []⟩) j).getD 1))
      (fun s j hs hs0 => dSmul_spec hw hs ((ExtO.emit st _).trans hs0) k _ (hposx j))
      (fun w => (k : ℂ) * (semP SC b (List.ofFn w) pins l).getD (x - 1) 0)
      (fun w => (semP_snoc_head SC b (List.ofFn w) pins l _).trans rfl) ?_ ?_ rfl
    · rw [oval_emit hlen]
      show (k : ℂ) * (semP SC b (List.ofFn z) pins st.out.reverse).getD
        (st.br (st.ents.getD (x - 1) ⟨1, []⟩).v - 1) 0 = _
      rw [br_val hlen hvx, hvalx]
    · refine (hderx.const_mul (k : ℂ)).congr_fderiv ?_
      unfold dop
      rw [sproj_smul]
      apply sproj_ext
      intro j
      rfl
  | mul x y =>
    obtain ⟨hvx, hvalx, hposx, hderx⟩ := hents (x - 1)
    obtain ⟨hvy, hvaly, hposy, hdery⟩ := hents (y - 1)
    refine stOK_dmap h _ (DWF_ext hw (ExtO.emit st _)) (ExtO.emit st _) (by show st.len < st.len + 1; omega)
      (fun s j => dMul s (st.ents.getD (x - 1) ⟨1, []⟩).v (st.ents.getD (y - 1) ⟨1, []⟩).v
        (dGet (st.ents.getD (x - 1) ⟨1, []⟩) j) (dGet (st.ents.getD (y - 1) ⟨1, []⟩) j))
      (fun j => oval SC b (List.ofFn z) pins st ((dGet (st.ents.getD (x - 1) ⟨1, []⟩) j).getD 1) *
          oval SC b (List.ofFn z) pins st (st.ents.getD (y - 1) ⟨1, []⟩).v +
        oval SC b (List.ofFn z) pins st (st.ents.getD (x - 1) ⟨1, []⟩).v *
          oval SC b (List.ofFn z) pins st ((dGet (st.ents.getD (y - 1) ⟨1, []⟩) j).getD 1))
      (fun s j hs hs0 => dMul_spec hw hs ((ExtO.emit st _).trans hs0) _ _ hvx hvy _ _ (hposx j) (hposy j))
      (fun w => (semP SC b (List.ofFn w) pins l).getD (x - 1) 0 * (semP SC b (List.ofFn w) pins l).getD (y - 1) 0)
      (fun w => (semP_snoc_head SC b (List.ofFn w) pins l _).trans rfl) ?_ ?_ rfl
    · rw [oval_emit hlen]
      show (semP SC b (List.ofFn z) pins st.out.reverse).getD (st.br (st.ents.getD (x - 1) ⟨1, []⟩).v - 1) 0 *
        (semP SC b (List.ofFn z) pins st.out.reverse).getD (st.br (st.ents.getD (y - 1) ⟨1, []⟩).v - 1) 0 = _
      rw [br_val hlen hvx, br_val hlen hvy, hvalx, hvaly]
    · refine (hderx.fun_mul hdery).congr_fderiv ?_
      rw [← hvalx, ← hvaly]
      unfold dop
      rw [sproj_smul, sproj_smul, sproj_add]
      apply sproj_ext
      intro j
      simp only [dGet]
      ring
  | rcp x rr =>
    obtain ⟨hvx, hvalx, hposx, hderx⟩ := hents (x - 1)
    have hw1 := DWF_ext hw (ExtO.emit st (.rcp (st.br (st.ents.getD (x - 1) ⟨1, []⟩).v) rr))
    have hw2 := DWF_ext hw1 (ExtO.emit (st.emit (.rcp (st.br (st.ents.getD (x - 1) ⟨1, []⟩).v) rr)) (.mul 1 1))
    have he2 : ExtO st ((st.emit (.rcp (st.br (st.ents.getD (x - 1) ⟨1, []⟩).v) rr)).emit (.mul 1 1)) :=
      (ExtO.emit st _).trans (ExtO.emit _ _)
    have vr : oval SC b (List.ofFn z) pins (st.emit (.rcp (st.br (st.ents.getD (x - 1) ⟨1, []⟩).v) rr)) st.len =
        ((semP SC b (List.ofFn z) pins l).getD (x - 1) 0)⁻¹ := by
      rw [oval_emit hlen]
      show ((semP SC b (List.ofFn z) pins st.out.reverse).getD
        (st.br (st.ents.getD (x - 1) ⟨1, []⟩).v - 1) 0)⁻¹ = _
      rw [br_val hlen hvx, hvalx]
    have vq : oval SC b (List.ofFn z) pins ((st.emit (.rcp (st.br (st.ents.getD (x - 1) ⟨1, []⟩).v) rr)).emit
        (.mul 1 1)) (st.len + 1) =
        ((semP SC b (List.ofFn z) pins l).getD (x - 1) 0)⁻¹ *
          ((semP SC b (List.ofFn z) pins l).getD (x - 1) 0)⁻¹ := by
      have key := br_val (SC := SC) (b := b) (fins := List.ofFn z) (pins := pins) hw1.1
        (show st.len < (st.emit (.rcp (st.br (st.ents.getD (x - 1) ⟨1, []⟩).v) rr)).len by
          show st.len < st.len + 1; omega)
      rw [show (st.emit (.rcp (st.br (st.ents.getD (x - 1) ⟨1, []⟩).v) rr)).br st.len - 1 = 1 - 1 by
        show st.len + 1 - st.len - 1 = 1 - 1; omega, vr] at key
      rw [show st.len + 1 = (st.emit (.rcp (st.br (st.ents.getD (x - 1) ⟨1, []⟩).v) rr)).len from rfl,
        oval_emit hw1.1]
      show (semP SC b (List.ofFn z) pins _).getD (1 - 1) 0 * (semP SC b (List.ofFn z) pins _).getD (1 - 1) 0 = _
      rw [key]
    have vr2 : oval SC b (List.ofFn z) pins ((st.emit (.rcp (st.br (st.ents.getD (x - 1) ⟨1, []⟩).v) rr)).emit
        (.mul 1 1)) st.len = ((semP SC b (List.ofFn z) pins l).getD (x - 1) 0)⁻¹ := by
      rw [oval_ext hw1.1 (ExtO.emit _ _) (show st.len < st.len + 1 by omega), vr]
    refine stOK_dmap h _ hw2 he2 (by show st.len < st.len + 1 + 1; omega)
      (fun s j => dRcp s (st.len + 1) (dGet (st.ents.getD (x - 1) ⟨1, []⟩) j))
      (fun j => -(((semP SC b (List.ofFn z) pins l).getD (x - 1) 0)⁻¹ *
          ((semP SC b (List.ofFn z) pins l).getD (x - 1) 0)⁻¹ *
        oval SC b (List.ofFn z) pins st ((dGet (st.ents.getD (x - 1) ⟨1, []⟩) j).getD 1)))
      ?_ (fun w => ((semP SC b (List.ofFn w) pins l).getD (x - 1) 0)⁻¹)
      (fun w => (semP_snoc_head SC b (List.ofFn w) pins l _).trans rfl) vr2 ?_ rfl
    · intro s j hs hs0
      have hsp := dRcp_spec hw2 hs hs0 (st.len + 1) (show st.len + 1 < st.len + 1 + 1 by omega)
        (dGet (st.ents.getD (x - 1) ⟨1, []⟩) j)
        (fun p hp => lt_of_lt_of_le (hposx j p hp) (by show st.len ≤ st.len + 1 + 1; omega))
      rw [vq, oval_ext hlen he2 (optpos_lt hw.2.1 (dGet (st.ents.getD (x - 1) ⟨1, []⟩) j) (hposx j))] at hsp
      exact hsp
    · by_cases hin : x - 1 < l.length
      · have hne := hrcp_l x rr rfl hin
        refine ((hasDerivAt_inv hne).comp_hasFDerivAt z hderx).congr_fderiv ?_
        unfold dop
        rw [sproj_smul]
        apply sproj_ext
        intro j
        simp only [dGet]
        ring
      · have hl0 : ∀ w : Fin nf → ℂ, (semP SC b (List.ofFn w) pins l).getD (x - 1) 0 = 0 :=
          fun w => List.getD_eq_default _ _ (by rw [dsemP_length]; omega)
        refine HasFDerivAt.congr_fderiv (f' := 0) ?_ ?_
        · simp only [hl0, inv_zero]
          exact hasFDerivAt_const 0 z
        · symm
          refine (sproj_ext nf _ (fun _ => 0) (fun j => ?_)).trans (sproj_zero nf)
          simp only [hl0, inv_zero, zero_mul, neg_zero]

end Inv

/-! ## The theorem -/

theorem stOK_base {SC : ℕ} {one : ℤ} (hone : (one : ℂ) = 2 ^ SC) {b : ℕ → ℂ} {pins : List ℂ} {nf : ℕ}
    {z : Fin nf → ℂ} : StOK SC b pins nf z ⟨[.cst 0 0, .cst one 0], 2, []⟩ [] := by
  have hw : DWF SC b (List.ofFn z) pins ⟨[.cst 0 0, .cst one 0], 2, []⟩ := by
    refine ⟨rfl, le_refl 2, ?_, ?_⟩
    · show (((one : ℂ) + ((0 : ℤ) : ℂ) * Complex.I) / 2 ^ SC) = 1
      rw [hone]
      simp
    · show ((((0 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * Complex.I) / 2 ^ SC) = 0
      simp
  exact ⟨hw, rfl, fun m => EntOK_default hw (Nat.zero_le m)⟩

theorem stOK_prefix (SC : ℕ) (one : ℤ) (hone : (one : ℂ) = 2 ^ SC) (nf : ℕ) (prog : List Node) (b : ℕ → ℂ)
    (pins : List ℂ) (z : Fin nf → ℂ)
    (hrcp : ∀ k < prog.length, ∀ x r, prog[k]? = some (.rcp x r) →
      semAt SC b (List.ofFn z) pins prog (k - x) ≠ 0) :
    ∀ l : List Node, l <+: prog → StOK SC b pins nf z (l.foldl (dStep nf) ⟨[.cst 0 0, .cst one 0], 2, []⟩) l := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro _; exact stOK_base hone
  | append_singleton l a ih =>
    intro hpre
    obtain ⟨t, ht⟩ := hpre
    have hl : l <+: prog := ⟨[a] ++ t, by rw [← ht, List.append_assoc]⟩
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine step_ok a (ih hl) ?_
    intro x r ha hx
    subst ha
    have hk : l.length < prog.length := by
      rw [← ht, List.length_append, List.length_append, List.length_singleton]; omega
    have hget : prog[l.length]? = some (Node.rcp x r) := by
      rw [← ht, List.getElem?_append_left (by rw [List.length_append, List.length_singleton]; omega),
        List.getElem?_append_right (le_refl _), Nat.sub_self]
      rfl
    have h1 := hrcp l.length hk x r hget
    rw [← ht, semAt_append SC b (List.ofFn z) pins (l ++ [Node.rcp x r]) t (l.length - x)
      (by rw [List.length_append, List.length_singleton]; omega), semAt_eq, dsemP_snoc, List.length_append,
      List.length_singleton] at h1
    rcases Nat.eq_zero_or_pos x with hx0 | hxpos
    · subst hx0
      rw [show l.length + 1 - 1 - (l.length - 0) = 0 by omega, List.getD_cons_zero] at h1
      intro h0
      apply h1
      show ((semP SC b (List.ofFn z) pins l).getD (0 - 1) 0)⁻¹ = 0
      rw [h0, inv_zero]
    · rw [show l.length + 1 - 1 - (l.length - x) = (x - 1) + 1 by omega, List.getD_cons_succ] at h1
      exact h1

/-- S8 `diffP_sound`: value and fibre derivative of every input node, read from the differentiated program. -/
theorem diffP_sound (SC : ℕ) (one : ℤ) (hone : (one : ℂ) = 2 ^ SC) (nf : ℕ) (prog : List Node) (b : ℕ → ℂ)
    (pins : List ℂ) (z : Fin nf → ℂ)
    (hrcp : ∀ k < prog.length, ∀ x r, prog[k]? = some (.rcp x r) →
      semAt SC b (List.ofFn z) pins prog (k - x) ≠ 0)
    (k : ℕ) (hk : k < prog.length) :
    let D := diffP one nf prog
    let e := D.2.getD k ⟨1, []⟩
    semAt SC b (List.ofFn z) pins D.1 e.v = semAt SC b (List.ofFn z) pins prog k ∧
    HasFDerivAt (fun z' : Fin nf → ℂ => semAt SC b (List.ofFn z') pins prog k)
      (∑ j : Fin nf, semAt SC b (List.ofFn z) pins D.1 ((e.d.getD j none).getD 1) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin nf => ℂ) j : (Fin nf → ℂ) →L[ℂ] ℂ) z := by
  intro D e
  have hst := stOK_prefix SC one hone nf prog b pins z hrcp prog (List.prefix_refl prog)
  obtain ⟨_, hlen, hall⟩ := hst
  have he : e = (prog.foldl (dStep nf) ⟨[.cst 0 0, .cst one 0], 2, []⟩).ents.getD (prog.length - 1 - k) ⟨1, []⟩ := by
    show (prog.foldl (dStep nf) ⟨[.cst 0 0, .cst one 0], 2, []⟩).ents.reverse.getD k ⟨1, []⟩ = _
    rw [List.getD_reverse k (by rw [hlen]; exact hk), hlen]
  obtain ⟨_, hval, _, hder⟩ := hall (prog.length - 1 - k)
  rw [← he] at hval hder
  have hfun : (fun z' : Fin nf → ℂ => semAt SC b (List.ofFn z') pins prog k) =
      fun w => (semP SC b (List.ofFn w) pins prog).getD (prog.length - 1 - k) 0 := by
    funext w
    rw [semAt_eq]
  refine ⟨?_, ?_⟩
  · show oval SC b (List.ofFn z) pins (prog.foldl (dStep nf) ⟨[.cst 0 0, .cst one 0], 2, []⟩) e.v = _
    rw [hval, semAt_eq]
  · rw [hfun]
    exact hder

end PTM

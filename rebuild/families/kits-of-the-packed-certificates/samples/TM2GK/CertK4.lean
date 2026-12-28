import TM2GK.CertK3
import TM2GK.ChecksK2b

set_option autoImplicit false

/-! # TM2GK.CertK4 (tm2gk1, 2026-12-11): two-kill production certificates whose Krawczyk test is the packed engine v1 `kcheckK`
OR the packed engine v2 `kcheckK2` (exact bounds; for ResGen records whose v1 guards trip, as in cells c17_61_b0 .. c22_62_b0).

Kill codes exactly as TM2GK.CertK3 (`killK3`: 0..3 packed v1, 4..7 order-2 TM, 8 = none, 12..15 packed v2). Every kill lemma is
re-keyed on `kcheckK2` with the same proofs (`kcheckK2_KOK`, `kcheckK2_k2`, `valQ_mem2` of TM2GK.ChecksK2b, and
`kcheckQ_parts 3 (kcheckK2_sound _)` for the order-2 values) in place of their `kcheckK` versions.
* `certK4 cA cB TA TB = (kcheckK || kcheckK2) && killK3 cA TA && killK3 cB TB`; `certK4_sound`: the same conclusion as
  `certK3_sound` (unique zero in the box + both kill properties at every point of the box). `certK4_KOK`: `KOK` either way.
-/

namespace HA1.GK.TM2

open HA1.GK L8B.F1.Iv

namespace KDataT

open HA1.GK.TM2.K

variable (D : KDataT)

/-! ## packed v1 kills under a v2 Krawczyk test -/

theorem posKre_sound4 (hok : D.kcheckK2 = true) (e : CE) (hp : D.posKre e = true) (q : Nat → ℝ) (hq : qOK D.k D.h q)
    (z : Nat → ℂ) (hz : ∀ j < D.n, D.toKDataA.inX q j (z j)) : 0 < (e.eval (D.toKDataA.envR q z)).re := by
  have ok := D.kcheckK2_KOK hok
  have hq2 : qOK 2 D.h q := by rw [← D.kcheckK2_k2 hok]; exact hq
  exact memQ3_pos D.h q hq2 _ _ (D.valQ_mem2 hok q hq z hz e).1
    (kpz_sound D.h D.kh0 D.kh1 ok.hh0 ok.hh1 (D.valK_rel ok e).1 hp)

theorem negKre_sound4 (hok : D.kcheckK2 = true) (e : CE) (hp : D.negKre e = true) (q : Nat → ℝ) (hq : qOK D.k D.h q)
    (z : Nat → ℂ) (hz : ∀ j < D.n, D.toKDataA.inX q j (z j)) : (e.eval (D.toKDataA.envR q z)).re < 0 := by
  have ok := D.kcheckK2_KOK hok
  have hq2 : qOK 2 D.h q := by rw [← D.kcheckK2_k2 hok]; exact hq
  exact memQ3_neg D.h q hq2 _ _ (D.valQ_mem2 hok q hq z hz e).1
    (kng_sound D.h D.kh0 D.kh1 ok.hh0 ok.hh1 (D.valK_rel ok e).1 hp)

theorem posKim_sound4 (hok : D.kcheckK2 = true) (e : CE) (hp : D.posKim e = true) (q : Nat → ℝ) (hq : qOK D.k D.h q)
    (z : Nat → ℂ) (hz : ∀ j < D.n, D.toKDataA.inX q j (z j)) : 0 < (e.eval (D.toKDataA.envR q z)).im := by
  have ok := D.kcheckK2_KOK hok
  have hq2 : qOK 2 D.h q := by rw [← D.kcheckK2_k2 hok]; exact hq
  exact memQ3_pos D.h q hq2 _ _ (D.valQ_mem2 hok q hq z hz e).2
    (kpz_sound D.h D.kh0 D.kh1 ok.hh0 ok.hh1 (D.valK_rel ok e).2 hp)

theorem negKim_sound4 (hok : D.kcheckK2 = true) (e : CE) (hp : D.negKim e = true) (q : Nat → ℝ) (hq : qOK D.k D.h q)
    (z : Nat → ℂ) (hz : ∀ j < D.n, D.toKDataA.inX q j (z j)) : (e.eval (D.toKDataA.envR q z)).im < 0 := by
  have ok := D.kcheckK2_KOK hok
  have hq2 : qOK 2 D.h q := by rw [← D.kcheckK2_k2 hok]; exact hq
  exact memQ3_neg D.h q hq2 _ _ (D.valQ_mem2 hok q hq z hz e).2
    (kng_sound D.h D.kh0 D.kh1 ok.hh0 ok.hh1 (D.valK_rel ok e).2 hp)

theorem nzKim_sound4 (hok : D.kcheckK2 = true) (e : CE) (hp : D.nzKim e = true) (q : Nat → ℝ) (hq : qOK D.k D.h q)
    (z : Nat → ℂ) (hz : ∀ j < D.n, D.toKDataA.inX q j (z j)) : (e.eval (D.toKDataA.envR q z)).im ≠ 0 := by
  unfold nzKim knz at hp
  simp only [Bool.or_eq_true] at hp
  rcases hp with h1 | h1
  · exact ne_of_gt (D.posKim_sound4 hok e h1 q hq z hz)
  · exact ne_of_lt (D.negKim_sound4 hok e h1 q hq z hz)

/-! ## order-2 TM kills under a v2 Krawczyk test -/

theorem valT_mem4 (hok : D.kcheckK2 = true) (q : Nat → ℝ) (hq : qOK D.k D.h q) (z : Nat → ℂ)
    (hz : ∀ j < D.n, D.toKDataA.inX q j (z j)) (e : CE) : cmemT D.k (D.valT e) q (e.eval (D.toKDataA.envR q z)) := by
  obtain ⟨_, _, hh, _, _, _⟩ := D.kcheckQ_parts 3 (D.kcheckK2_sound hok)
  exact cteval_sound D.k D.h q hq hh D.envX _ (D.envX_mem q z hz) e

theorem nzTim_sound4 (hok : D.kcheckK2 = true) (e : CE) (hp : D.nzTim e = true) (q : Nat → ℝ) (hq : qOK D.k D.h q)
    (z : Nat → ℂ) (hz : ∀ j < D.n, D.toKDataA.inX q j (z j)) : (e.eval (D.toKDataA.envR q z)).im ≠ 0 :=
  tnz_sound D.k D.h q hq _ _ (D.valT_mem4 hok q hq z hz e).2 hp

theorem posTre_sound4 (hok : D.kcheckK2 = true) (e : CE) (hp : D.posTre e = true) (q : Nat → ℝ) (hq : qOK D.k D.h q)
    (z : Nat → ℂ) (hz : ∀ j < D.n, D.toKDataA.inX q j (z j)) : 0 < (e.eval (D.toKDataA.envR q z)).re := by
  have hSC := SC_pos
  have hn := memT_dev D.k D.h q hq _ _ (D.valT_mem4 hok q hq z hz e).1
  unfold posTre at hp
  simp only [decide_eq_true_eq] at hp
  have hp' : ((tdev D.k D.h (D.valT e).1 : Int) : ℝ) < (((D.valT e).1.c : Int) : ℝ) := by exact_mod_cast hp
  have h1 : ((tdev D.k D.h (D.valT e).1 : Int) : ℝ) / ((SC : Int) : ℝ) < (((D.valT e).1.c : Int) : ℝ) / ((SC : Int) : ℝ) :=
    (div_lt_div_iff_of_pos_right hSC).mpr hp'
  rw [abs_le] at hn
  linarith [hn.1]

theorem negTre_sound4 (hok : D.kcheckK2 = true) (e : CE) (hp : D.negTre e = true) (q : Nat → ℝ) (hq : qOK D.k D.h q)
    (z : Nat → ℂ) (hz : ∀ j < D.n, D.toKDataA.inX q j (z j)) : (e.eval (D.toKDataA.envR q z)).re < 0 := by
  have hSC := SC_pos
  have hn := memT_dev D.k D.h q hq _ _ (D.valT_mem4 hok q hq z hz e).1
  unfold negTre at hp
  simp only [decide_eq_true_eq] at hp
  have hp' : ((((D.valT e).1.c + tdev D.k D.h (D.valT e).1 : Int)) : ℝ) < 0 := by exact_mod_cast hp
  have h1 : ((((D.valT e).1.c + tdev D.k D.h (D.valT e).1 : Int)) : ℝ) / ((SC : Int) : ℝ) < 0 :=
    div_neg_of_neg_of_pos hp' hSC
  simp only [Int.cast_add, add_div] at h1
  rw [abs_le] at hn
  linarith [hn.2]

/-! ## the kill tests of CertK2 / CertK3 under a v2 Krawczyk test -/

theorem killK2_sound4 (hok : D.kcheckK2 = true) {c : Nat} {T : KTrees} (hc : D.killK2 c T = true) (q : Nat → ℝ)
    (hq : qOK D.k D.h q) (z : Nat → ℂ) (hz : ∀ j < D.n, D.toKDataA.inX q j (z j)) :
    killProp2 c T (D.toKDataA.envR q z) := by
  unfold killK2 at hc
  rcases Nat.lt_or_ge c 9 with hlt | hge
  · interval_cases c
    · exact D.nzKim_sound4 hok T.t1 hc q hq z hz
    · exact D.nzKim_sound4 hok T.phi hc q hq z hz
    · exact D.negKre_sound4 hok T.r hc q hq z hz
    · exact D.posKre_sound4 hok T.hold hc q hq z hz
    · exact D.nzTim_sound4 hok T.t1 hc q hq z hz
    · exact D.nzTim_sound4 hok T.phi hc q hq z hz
    · exact D.negTre_sound4 hok T.r hc q hq z hz
    · exact D.posTre_sound4 hok T.hold hc q hq z hz
    · exact True.intro
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hc
    exact absurd hc Bool.false_ne_true

theorem killK3_sound4 (hok : D.kcheckK2 = true) {c : Nat} {T : KTrees} (hc : D.killK3 c T = true) (q : Nat → ℝ)
    (hq : qOK D.k D.h q) (z : Nat → ℂ) (hz : ∀ j < D.n, D.toKDataA.inX q j (z j)) :
    killProp2 c T (D.toKDataA.envR q z) := by
  unfold killK3 at hc
  by_cases h12 : c = 12
  · subst h12
    rw [if_pos rfl] at hc
    unfold killProp2
    rw [if_neg (by norm_num), if_pos (by norm_num)]
    exact D.nzKim2_sound2 hok T.t1 hc q hq z hz
  by_cases h13 : c = 13
  · subst h13
    rw [if_neg (by norm_num), if_pos rfl] at hc
    unfold killProp2
    rw [if_neg (by norm_num), if_neg (by norm_num), if_pos (by norm_num)]
    exact D.nzKim2_sound2 hok T.phi hc q hq z hz
  by_cases h14 : c = 14
  · subst h14
    rw [if_neg (by norm_num), if_neg (by norm_num), if_pos rfl] at hc
    unfold killProp2
    rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num), if_pos (by norm_num)]
    exact D.negKre2_sound2 hok T.r hc q hq z hz
  by_cases h15 : c = 15
  · subst h15
    rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num), if_pos rfl] at hc
    unfold killProp2
    rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num)]
    exact D.posKre2_sound2 hok T.hold hc q hq z hz
  rw [if_neg h12, if_neg h13, if_neg h14, if_neg h15] at hc
  exact D.killK2_sound4 hok hc q hq z hz

/-! ## certificates with a v1-or-v2 Krawczyk test -/

/-- a production certificate with two kills (CertK3 codes), Krawczyk test packed v1 or packed v2 -/
def certK4 (cA cB : Nat) (TA TB : KTrees) : Bool :=
  (D.kcheckK || D.kcheckK2) && D.killK3 cA TA && D.killK3 cB TB

/-- **soundness of a two-kill production certificate (v1-or-v2 Krawczyk test, CertK3 codes)** -/
theorem certK4_sound {cA cB : Nat} {TA TB : KTrees} (hc : D.certK4 cA cB TA TB = true) (q : Nat → ℝ)
    (hq : qOK D.k D.h q) :
    (∃ z : Nat → ℂ, (∀ j < D.n, D.toKDataA.inX q j (z j)) ∧ (∀ i < D.n, (D.F i).eval (D.toKDataA.envR q z) = 0) ∧
      ∀ z' : Nat → ℂ, (∀ j < D.n, D.toKDataA.inX q j (z' j)) →
        (∀ i < D.n, (D.F i).eval (D.toKDataA.envR q z') = 0) → ∀ j < D.n, z' j = z j) ∧
    (∀ z : Nat → ℂ, (∀ j < D.n, D.toKDataA.inX q j (z j)) →
      killProp2 cA TA (D.toKDataA.envR q z) ∧ killProp2 cB TB (D.toKDataA.envR q z)) := by
  unfold certK4 at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
  obtain ⟨⟨hk, hA⟩, hB⟩ := hc
  rcases hk with hk1 | hk2
  · exact ⟨D.kcheckK_exists_unique hk1 q hq, fun z hz =>
      ⟨D.killK3_sound hk1 hA q hq z hz, D.killK3_sound hk1 hB q hq z hz⟩⟩
  · exact ⟨D.kcheckK2_exists_unique hk2 q hq, fun z hz =>
      ⟨D.killK3_sound4 hk2 hA q hq z hz, D.killK3_sound4 hk2 hB q hq z hz⟩⟩

theorem certK4_kcheck {cA cB : Nat} {TA TB : KTrees} (hc : D.certK4 cA cB TA TB = true) :
    (D.kcheckK || D.kcheckK2) = true := by
  unfold certK4 at hc
  simp only [Bool.and_eq_true] at hc
  exact hc.1.1

theorem certK4_KOK {cA cB : Nat} {TA TB : KTrees} (hc : D.certK4 cA cB TA TB = true) : D.KOK := by
  have h := D.certK4_kcheck hc
  simp only [Bool.or_eq_true] at h
  rcases h with h1 | h2
  · exact D.kcheckK_KOK h1
  · exact D.kcheckK2_KOK h2

end KDataT

end HA1.GK.TM2

#print axioms HA1.GK.TM2.KDataT.killK3_sound4
#print axioms HA1.GK.TM2.KDataT.certK4_sound
#print axioms HA1.GK.TM2.KDataT.certK4_KOK

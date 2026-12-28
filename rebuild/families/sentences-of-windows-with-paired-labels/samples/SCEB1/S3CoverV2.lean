import SCEB1.S3CoverV1
import SCEB1.S3KitV2

set_option autoImplicit false

/-!
# SCEB1.S3CoverV2 (sce1EB1 2026-12-18): cover lemmas in generator form for K4 <- K8 / K16 band assemblies

`SCEB1.S3CoverV1`'s `split1` / `shrink0L` / `shrink0R` restated with the cell half-widths given by EQUATIONS, so generated join proofs
apply them to the literal TightBK4 / TightBK8 / TightBK16 constants and close every integer side condition by `decide +kernel`:
* `split1'` / `shrink0L'` / `shrink0R'`: one halving step (coordinate 1 split into two full-v halves; coordinate 0 u-strip into a half);
* `split4`: coordinate 1 (full v) of a cell into its four quarters (two `split1'` steps), union `((Q0 ∪ Q1) ∪ Q2) ∪ Q3`;
* `shrinkQ_LL` / `_LR` / `_RL` / `_RR`: a u-strip inside quarter `a = 0 / 1 / 2 / 3` of coordinate 0 into that quarter (two shrink steps;
  `qa' = qa + (2a - 3) h`, `cu' = 4 cu - (2a - 3) SC`, `hu' = 4 hu`);
* `cover8L` / `cover8R`: one u halving + one v split (the K8 sub-windows `a`, `b = 0, 1`);
* `labRegion_set_mono`, `labKill_union`: label regions are monotone in the base set; kills of the label regions of `A` and `B` give the
  kill of the label region of `A ∪ B`.
Standard axioms only.
-/

namespace SCEB1.S3Cover

theorem split1' (c : K03HGB.CB.CertB2) (qc0 hq0 qc1 hq1 h1 cu cv hu hv sc sr : ℤ) (Rg : Set RG.GPt) (h1pos : 0 < h1)
    (hh : hq1 = 2 * h1) (hcv : cv = 0) (hhv : hv = 1208925819614629174706176) :
    SCE1.S3ConsTN.S3SetTSN c qc0 hq0 qc1 hq1 cu cv hu hv sc sr Rg ⊆
      SCE1.S3ConsTN.S3SetTSN c qc0 hq0 (qc1 - h1) h1 cu cv hu hv sc sr Rg ∪
      SCE1.S3ConsTN.S3SetTSN c qc0 hq0 (qc1 + h1) h1 cu cv hu hv sc sr Rg := by
  subst hh hcv hhv
  exact split1 c qc0 hq0 qc1 h1 cu hu sc sr Rg h1pos

theorem shrink0L' (c : K03HGB.CB.CertB2) (qc0 hq0 h0 qc1 hq1 cu cv hu hv cu' hu' sc sr : ℤ) (Rg : Set RG.GPt) (h0pos : 0 < h0)
    (hh : hq0 = 2 * h0) (hstrip : cu + hu ≤ 0) (hcu : cu' = 2 * cu + 1208925819614629174706176) (hhu : hu' = 2 * hu) :
    SCE1.S3ConsTN.S3SetTSN c qc0 hq0 qc1 hq1 cu cv hu hv sc sr Rg ⊆
      SCE1.S3ConsTN.S3SetTSN c (qc0 - h0) h0 qc1 hq1 cu' cv hu' hv sc sr Rg := by
  subst hh
  exact shrink0L c qc0 h0 qc1 hq1 cu cv hu hv cu' hu' sc sr Rg h0pos hstrip hcu hhu

theorem shrink0R' (c : K03HGB.CB.CertB2) (qc0 hq0 h0 qc1 hq1 cu cv hu hv cu' hu' sc sr : ℤ) (Rg : Set RG.GPt) (h0pos : 0 < h0)
    (hh : hq0 = 2 * h0) (hstrip : 0 ≤ cu - hu) (hcu : cu' = 2 * cu - 1208925819614629174706176) (hhu : hu' = 2 * hu) :
    SCE1.S3ConsTN.S3SetTSN c qc0 hq0 qc1 hq1 cu cv hu hv sc sr Rg ⊆
      SCE1.S3ConsTN.S3SetTSN c (qc0 + h0) h0 qc1 hq1 cu' cv hu' hv sc sr Rg := by
  subst hh
  exact shrink0R c qc0 h0 qc1 hq1 cu cv hu hv cu' hu' sc sr Rg h0pos hstrip hcu hhu

/-- coordinate 1 (full v) of a cell lies in the union of its four full-v quarters -/
theorem split4 (c : K03HGB.CB.CertB2) (qc0 hq0 qc1 hq1 h2 cu cv hu hv sc sr qb0 qb1 qb2 qb3 : ℤ) (Rg : Set RG.GPt)
    (h2pos : 0 < h2) (hh : hq1 = 4 * h2) (e0 : qb0 = qc1 - 3 * h2) (e1 : qb1 = qc1 - h2) (e2 : qb2 = qc1 + h2)
    (e3 : qb3 = qc1 + 3 * h2) (hcv : cv = 0) (hhv : hv = 1208925819614629174706176) :
    SCE1.S3ConsTN.S3SetTSN c qc0 hq0 qc1 hq1 cu cv hu hv sc sr Rg ⊆
      SCE1.S3ConsTN.S3SetTSN c qc0 hq0 qb0 h2 cu cv hu hv sc sr Rg ∪
      SCE1.S3ConsTN.S3SetTSN c qc0 hq0 qb1 h2 cu cv hu hv sc sr Rg ∪
      SCE1.S3ConsTN.S3SetTSN c qc0 hq0 qb2 h2 cu cv hu hv sc sr Rg ∪
      SCE1.S3ConsTN.S3SetTSN c qc0 hq0 qb3 h2 cu cv hu hv sc sr Rg := by
  intro p hp
  have hA := split1' c qc0 hq0 qc1 hq1 (2 * h2) cu cv hu hv sc sr Rg (by omega) (by omega) hcv hhv hp
  rcases hA with hA | hA
  · have hB := split1' c qc0 hq0 (qc1 - 2 * h2) (2 * h2) h2 cu cv hu hv sc sr Rg h2pos rfl hcv hhv hA
    have f0 : qc1 - 2 * h2 - h2 = qb0 := by omega
    have f1 : qc1 - 2 * h2 + h2 = qb1 := by omega
    rw [f0, f1] at hB
    rcases hB with hB | hB
    · exact Or.inl (Or.inl (Or.inl hB))
    · exact Or.inl (Or.inl (Or.inr hB))
  · have hB := split1' c qc0 hq0 (qc1 + 2 * h2) (2 * h2) h2 cu cv hu hv sc sr Rg h2pos rfl hcv hhv hA
    have f2 : qc1 + 2 * h2 - h2 = qb2 := by omega
    have f3 : qc1 + 2 * h2 + h2 = qb3 := by omega
    rw [f2, f3] at hB
    rcases hB with hB | hB
    · exact Or.inl (Or.inr hB)
    · exact Or.inr hB

/-- coordinate 0: a u-strip inside quarter 0 of a cell lies in that quarter -/
theorem shrinkQ_LL (c : K03HGB.CB.CertB2) (qc0 hq0 h2 qc1 hq1 cu cv hu hv cu2 hu2 qa2 sc sr : ℤ) (Rg : Set RG.GPt)
    (h2pos : 0 < h2) (hh : hq0 = 4 * h2) (hq : qa2 = qc0 - 3 * h2)
    (hs1 : cu + hu ≤ 0) (hs2 : 2 * cu + 1208925819614629174706176 + 2 * hu ≤ 0)
    (hcu : cu2 = 4 * cu + 3 * 1208925819614629174706176) (hhu : hu2 = 4 * hu) :
    SCE1.S3ConsTN.S3SetTSN c qc0 hq0 qc1 hq1 cu cv hu hv sc sr Rg ⊆
      SCE1.S3ConsTN.S3SetTSN c qa2 h2 qc1 hq1 cu2 cv hu2 hv sc sr Rg := by
  intro p hp
  have h1 := shrink0L' c qc0 hq0 (2 * h2) qc1 hq1 cu cv hu hv (2 * cu + 1208925819614629174706176) (2 * hu) sc sr Rg
    (by omega) (by omega) hs1 rfl rfl hp
  have h3 := shrink0L' c (qc0 - 2 * h2) (2 * h2) h2 qc1 hq1 (2 * cu + 1208925819614629174706176) cv (2 * hu) hv cu2 hu2 sc sr Rg
    h2pos rfl (by omega) (by omega) (by omega) h1
  have f : qc0 - 2 * h2 - h2 = qa2 := by omega
  rw [f] at h3
  exact h3

/-- coordinate 0: a u-strip inside quarter 1 of a cell lies in that quarter -/
theorem shrinkQ_LR (c : K03HGB.CB.CertB2) (qc0 hq0 h2 qc1 hq1 cu cv hu hv cu2 hu2 qa2 sc sr : ℤ) (Rg : Set RG.GPt)
    (h2pos : 0 < h2) (hh : hq0 = 4 * h2) (hq : qa2 = qc0 - h2)
    (hs1 : cu + hu ≤ 0) (hs2 : 0 ≤ 2 * cu + 1208925819614629174706176 - 2 * hu)
    (hcu : cu2 = 4 * cu + 1208925819614629174706176) (hhu : hu2 = 4 * hu) :
    SCE1.S3ConsTN.S3SetTSN c qc0 hq0 qc1 hq1 cu cv hu hv sc sr Rg ⊆
      SCE1.S3ConsTN.S3SetTSN c qa2 h2 qc1 hq1 cu2 cv hu2 hv sc sr Rg := by
  intro p hp
  have h1 := shrink0L' c qc0 hq0 (2 * h2) qc1 hq1 cu cv hu hv (2 * cu + 1208925819614629174706176) (2 * hu) sc sr Rg
    (by omega) (by omega) hs1 rfl rfl hp
  have h3 := shrink0R' c (qc0 - 2 * h2) (2 * h2) h2 qc1 hq1 (2 * cu + 1208925819614629174706176) cv (2 * hu) hv cu2 hu2 sc sr Rg
    h2pos rfl (by omega) (by omega) (by omega) h1
  have f : qc0 - 2 * h2 + h2 = qa2 := by omega
  rw [f] at h3
  exact h3

/-- coordinate 0: a u-strip inside quarter 2 of a cell lies in that quarter -/
theorem shrinkQ_RL (c : K03HGB.CB.CertB2) (qc0 hq0 h2 qc1 hq1 cu cv hu hv cu2 hu2 qa2 sc sr : ℤ) (Rg : Set RG.GPt)
    (h2pos : 0 < h2) (hh : hq0 = 4 * h2) (hq : qa2 = qc0 + h2)
    (hs1 : 0 ≤ cu - hu) (hs2 : 2 * cu - 1208925819614629174706176 + 2 * hu ≤ 0)
    (hcu : cu2 = 4 * cu - 1208925819614629174706176) (hhu : hu2 = 4 * hu) :
    SCE1.S3ConsTN.S3SetTSN c qc0 hq0 qc1 hq1 cu cv hu hv sc sr Rg ⊆
      SCE1.S3ConsTN.S3SetTSN c qa2 h2 qc1 hq1 cu2 cv hu2 hv sc sr Rg := by
  intro p hp
  have h1 := shrink0R' c qc0 hq0 (2 * h2) qc1 hq1 cu cv hu hv (2 * cu - 1208925819614629174706176) (2 * hu) sc sr Rg
    (by omega) (by omega) hs1 rfl rfl hp
  have h3 := shrink0L' c (qc0 + 2 * h2) (2 * h2) h2 qc1 hq1 (2 * cu - 1208925819614629174706176) cv (2 * hu) hv cu2 hu2 sc sr Rg
    h2pos rfl (by omega) (by omega) (by omega) h1
  have f : qc0 + 2 * h2 - h2 = qa2 := by omega
  rw [f] at h3
  exact h3

/-- coordinate 0: a u-strip inside quarter 3 of a cell lies in that quarter -/
theorem shrinkQ_RR (c : K03HGB.CB.CertB2) (qc0 hq0 h2 qc1 hq1 cu cv hu hv cu2 hu2 qa2 sc sr : ℤ) (Rg : Set RG.GPt)
    (h2pos : 0 < h2) (hh : hq0 = 4 * h2) (hq : qa2 = qc0 + 3 * h2)
    (hs1 : 0 ≤ cu - hu) (hs2 : 0 ≤ 2 * cu - 1208925819614629174706176 - 2 * hu)
    (hcu : cu2 = 4 * cu - 3 * 1208925819614629174706176) (hhu : hu2 = 4 * hu) :
    SCE1.S3ConsTN.S3SetTSN c qc0 hq0 qc1 hq1 cu cv hu hv sc sr Rg ⊆
      SCE1.S3ConsTN.S3SetTSN c qa2 h2 qc1 hq1 cu2 cv hu2 hv sc sr Rg := by
  intro p hp
  have h1 := shrink0R' c qc0 hq0 (2 * h2) qc1 hq1 cu cv hu hv (2 * cu - 1208925819614629174706176) (2 * hu) sc sr Rg
    (by omega) (by omega) hs1 rfl rfl hp
  have h3 := shrink0R' c (qc0 + 2 * h2) (2 * h2) h2 qc1 hq1 (2 * cu - 1208925819614629174706176) cv (2 * hu) hv cu2 hu2 sc sr Rg
    h2pos rfl (by omega) (by omega) (by omega) h1
  have f : qc0 + 2 * h2 + h2 = qa2 := by omega
  rw [f] at h3
  exact h3

/-- K8: a u-strip in the lower half (coordinate 0) with full v lies in the two lower-half full-v halves of coordinate 1 -/
theorem cover8L (c : K03HGB.CB.CertB2) (qc0 hq0 h2 qc1 hq1 hb cu cv hu hv cu2 hu2 qa2 qb0 qb1 sc sr : ℤ) (Rg : Set RG.GPt)
    (h2pos : 0 < h2) (hbpos : 0 < hb) (hh : hq0 = 2 * h2) (hq : qa2 = qc0 - h2) (hs : cu + hu ≤ 0)
    (hcu : cu2 = 2 * cu + 1208925819614629174706176) (hhu : hu2 = 2 * hu)
    (hhb : hq1 = 2 * hb) (e0 : qb0 = qc1 - hb) (e1 : qb1 = qc1 + hb) (hcv : cv = 0) (hhv : hv = 1208925819614629174706176) :
    SCE1.S3ConsTN.S3SetTSN c qc0 hq0 qc1 hq1 cu cv hu hv sc sr Rg ⊆
      SCE1.S3ConsTN.S3SetTSN c qa2 h2 qb0 hb cu2 cv hu2 hv sc sr Rg ∪
      SCE1.S3ConsTN.S3SetTSN c qa2 h2 qb1 hb cu2 cv hu2 hv sc sr Rg := by
  intro p hp
  have h1 := shrink0L' c qc0 hq0 h2 qc1 hq1 cu cv hu hv cu2 hu2 sc sr Rg h2pos hh hs hcu hhu hp
  have h3 := split1' c (qc0 - h2) h2 qc1 hq1 hb cu2 cv hu2 hv sc sr Rg hbpos hhb hcv hhv h1
  rw [← hq, ← e0, ← e1] at h3
  exact h3

/-- K8: a u-strip in the upper half (coordinate 0) with full v lies in the two upper-half full-v halves of coordinate 1 -/
theorem cover8R (c : K03HGB.CB.CertB2) (qc0 hq0 h2 qc1 hq1 hb cu cv hu hv cu2 hu2 qa2 qb0 qb1 sc sr : ℤ) (Rg : Set RG.GPt)
    (h2pos : 0 < h2) (hbpos : 0 < hb) (hh : hq0 = 2 * h2) (hq : qa2 = qc0 + h2) (hs : 0 ≤ cu - hu)
    (hcu : cu2 = 2 * cu - 1208925819614629174706176) (hhu : hu2 = 2 * hu)
    (hhb : hq1 = 2 * hb) (e0 : qb0 = qc1 - hb) (e1 : qb1 = qc1 + hb) (hcv : cv = 0) (hhv : hv = 1208925819614629174706176) :
    SCE1.S3ConsTN.S3SetTSN c qc0 hq0 qc1 hq1 cu cv hu hv sc sr Rg ⊆
      SCE1.S3ConsTN.S3SetTSN c qa2 h2 qb0 hb cu2 cv hu2 hv sc sr Rg ∪
      SCE1.S3ConsTN.S3SetTSN c qa2 h2 qb1 hb cu2 cv hu2 hv sc sr Rg := by
  intro p hp
  have h1 := shrink0R' c qc0 hq0 h2 qc1 hq1 cu cv hu hv cu2 hu2 sc sr Rg h2pos hh hs hcu hhu hp
  have h3 := split1' c (qc0 + h2) h2 qc1 hq1 hb cu2 cv hu2 hv sc sr Rg hbpos hhb hcv hhv h1
  rw [← hq, ← e0, ← e1] at h3
  exact h3

/-- label regions are monotone in the base set -/
theorem labRegion_set_mono {A B : Set RG.GPt} {L : List Nat} (h : A ⊆ B) :
    E1Leaf.LabelPart.LabRegion A L ⊆ E1Leaf.LabelPart.LabRegion B L := by
  intro p hp
  simp only [E1Leaf.LabelPart.LabRegion, Set.mem_setOf_eq] at hp ⊢
  exact ⟨h hp.1, hp.2⟩

/-- kills of the label regions of `A` and `B` give the kill of the label region of `A ∪ B` -/
theorem labKill_union {A B : Set RG.GPt} {L : List Nat}
    (hA : RG.RestBoxKillAll (E1Leaf.LabelPart.LabRegion A L)) (hB : RG.RestBoxKillAll (E1Leaf.LabelPart.LabRegion B L)) :
    RG.RestBoxKillAll (E1Leaf.LabelPart.LabRegion (A ∪ B) L) := by
  refine SCEB1.S3Join.restBoxKillAll_mono ?_ (SCEB1.S3Kit.restBoxKillAll_union hA hB)
  intro p hp
  simp only [E1Leaf.LabelPart.LabRegion, Set.mem_setOf_eq, Set.mem_union] at hp ⊢
  rcases hp.1 with h | h
  · exact Or.inl ⟨h, hp.2⟩
  · exact Or.inr ⟨h, hp.2⟩

end SCEB1.S3Cover

#print axioms SCEB1.S3Cover.split1'
#print axioms SCEB1.S3Cover.shrink0L'
#print axioms SCEB1.S3Cover.shrink0R'
#print axioms SCEB1.S3Cover.split4
#print axioms SCEB1.S3Cover.shrinkQ_LL
#print axioms SCEB1.S3Cover.shrinkQ_LR
#print axioms SCEB1.S3Cover.shrinkQ_RL
#print axioms SCEB1.S3Cover.shrinkQ_RR
#print axioms SCEB1.S3Cover.cover8L
#print axioms SCEB1.S3Cover.cover8R
#print axioms SCEB1.S3Cover.labRegion_set_mono
#print axioms SCEB1.S3Cover.labKill_union

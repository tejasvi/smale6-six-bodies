import SCEB1.S3CoverV3
import SCEB1.S3ChainV1

set_option autoImplicit false

/-!
# SCEB1.S3CoverV4 (sce1EB1 2026-12-22): u- / v-CHAIN kills and sub-box monotonicity for per-pair cover manifests

* `killChainU_TSN` / `killChainV_TSN`: the u-strip / v-strip `[c - h, c + h]` of a cell covered by a `SCEB1.S3Chain.chainB` list of
  integer entries `(c_i, h_i)` (same cell, other coordinates unchanged); entry kills with the same label list give the kill
  (same shape as `SCEB1.S3Chain.killChain_TSN` for s).
* `monoU` / `monoV` / `monoS`: a smaller sub-box / slab of the same cell lies in a larger one (from `splitU` / `splitV` / `splitS`).
Standard axioms only.
-/

namespace SCEB1.S3Cover

theorem S3SetTSN_coverChainU (c : K03HGB.CB.CertB2) (qc0 hq0 qc1 hq1 cv hv sc sr : Int) {cu hu : Int} (Rg : Set RG.GPt)
    (es : List (Int × Int)) (hch : SCEB1.S3Chain.chainB (cu - hu) (cu + hu) es = true) :
    ∀ p ∈ SCE1.S3ConsTN.S3SetTSN c qc0 hq0 qc1 hq1 cu cv hu hv sc sr Rg,
      ∃ e ∈ es, p ∈ SCE1.S3ConsTN.S3SetTSN c qc0 hq0 qc1 hq1 e.1 cv e.2 hv sc sr Rg := by
  intro p hp
  obtain ⟨⟨q, hqOK, hpa0, hpa1, hc0, hc1, hu0, hv0, z, hz⟩, hs, hR⟩ := hp
  obtain ⟨hl, hr⟩ := SCEB1.S3Chain.ends_of_slab hu0
  obtain ⟨e, he, hx⟩ := SCEB1.S3Chain.chain_cover es (cu - hu) (cu + hu) _ hch (by push_cast; exact hl) (by push_cast; exact hr)
  exact ⟨e, he, ⟨q, hqOK, hpa0, hpa1, hc0, hc1, hx, hv0, z, hz⟩, hs, hR⟩

theorem S3SetTSN_coverChainV (c : K03HGB.CB.CertB2) (qc0 hq0 qc1 hq1 cu hu sc sr : Int) {cv hv : Int} (Rg : Set RG.GPt)
    (es : List (Int × Int)) (hch : SCEB1.S3Chain.chainB (cv - hv) (cv + hv) es = true) :
    ∀ p ∈ SCE1.S3ConsTN.S3SetTSN c qc0 hq0 qc1 hq1 cu cv hu hv sc sr Rg,
      ∃ e ∈ es, p ∈ SCE1.S3ConsTN.S3SetTSN c qc0 hq0 qc1 hq1 cu e.1 hu e.2 sc sr Rg := by
  intro p hp
  obtain ⟨⟨q, hqOK, hpa0, hpa1, hc0, hc1, hu0, hv0, z, hz⟩, hs, hR⟩ := hp
  obtain ⟨hl, hr⟩ := SCEB1.S3Chain.ends_of_slab hv0
  obtain ⟨e, he, hx⟩ := SCEB1.S3Chain.chain_cover es (cv - hv) (cv + hv) _ hch (by push_cast; exact hl) (by push_cast; exact hr)
  exact ⟨e, he, ⟨q, hqOK, hpa0, hpa1, hc0, hc1, hu0, hx, z, hz⟩, hs, hR⟩

/-- **u-chain kill**: entry kills (same label list `S`) give the kill of the u-strip -/
theorem killChainU_TSN (c : K03HGB.CB.CertB2) (qc0 hq0 qc1 hq1 cv hv sc sr : Int) {cu hu : Int} (Rg : Set RG.GPt)
    {S : List Nat} (es : List (Int × Int)) (hch : SCEB1.S3Chain.chainB (cu - hu) (cu + hu) es = true)
    (hk : ∀ e ∈ es, RG.RestBoxKillAll (E1Leaf.LabelPart.LabRegion
      (SCE1.S3ConsTN.S3SetTSN c qc0 hq0 qc1 hq1 e.1 cv e.2 hv sc sr Rg) S)) :
    RG.RestBoxKillAll (E1Leaf.LabelPart.LabRegion (SCE1.S3ConsTN.S3SetTSN c qc0 hq0 qc1 hq1 cu cv hu hv sc sr Rg) S) :=
  SCEB1.S3Chain.restBoxKillAll_of_cover
    (F := fun e => E1Leaf.LabelPart.LabRegion (SCE1.S3ConsTN.S3SetTSN c qc0 hq0 qc1 hq1 e.1 cv e.2 hv sc sr Rg) S)
    (SCEB1.S3Chain.labRegion_cover (F := fun e => SCE1.S3ConsTN.S3SetTSN c qc0 hq0 qc1 hq1 e.1 cv e.2 hv sc sr Rg)
      (S3SetTSN_coverChainU c qc0 hq0 qc1 hq1 cv hv sc sr Rg es hch)) hk

/-- **v-chain kill**: entry kills (same label list `S`) give the kill of the v-strip -/
theorem killChainV_TSN (c : K03HGB.CB.CertB2) (qc0 hq0 qc1 hq1 cu hu sc sr : Int) {cv hv : Int} (Rg : Set RG.GPt)
    {S : List Nat} (es : List (Int × Int)) (hch : SCEB1.S3Chain.chainB (cv - hv) (cv + hv) es = true)
    (hk : ∀ e ∈ es, RG.RestBoxKillAll (E1Leaf.LabelPart.LabRegion
      (SCE1.S3ConsTN.S3SetTSN c qc0 hq0 qc1 hq1 cu e.1 hu e.2 sc sr Rg) S)) :
    RG.RestBoxKillAll (E1Leaf.LabelPart.LabRegion (SCE1.S3ConsTN.S3SetTSN c qc0 hq0 qc1 hq1 cu cv hu hv sc sr Rg) S) :=
  SCEB1.S3Chain.restBoxKillAll_of_cover
    (F := fun e => E1Leaf.LabelPart.LabRegion (SCE1.S3ConsTN.S3SetTSN c qc0 hq0 qc1 hq1 cu e.1 hu e.2 sc sr Rg) S)
    (SCEB1.S3Chain.labRegion_cover (F := fun e => SCE1.S3ConsTN.S3SetTSN c qc0 hq0 qc1 hq1 cu e.1 hu e.2 sc sr Rg)
      (S3SetTSN_coverChainV c qc0 hq0 qc1 hq1 cu hu sc sr Rg es hch)) hk

theorem monoU (c : K03HGB.CB.CertB2) (qc0 hq0 qc1 hq1 cu cv hu hv sc sr cu' hu' : ℤ) (Rg : Set RG.GPt)
    (h1 : cu' - hu' ≤ cu - hu) (h2 : cu + hu ≤ cu' + hu') (h0 : 0 ≤ hu') :
    SCE1.S3ConsTN.S3SetTSN c qc0 hq0 qc1 hq1 cu cv hu hv sc sr Rg ⊆
      SCE1.S3ConsTN.S3SetTSN c qc0 hq0 qc1 hq1 cu' cv hu' hv sc sr Rg := by
  have h := splitU c qc0 hq0 qc1 hq1 cu cv hu hv sc sr cu' hu' cu' hu' Rg h1 h2 (by omega)
  rwa [Set.union_self] at h

theorem monoV (c : K03HGB.CB.CertB2) (qc0 hq0 qc1 hq1 cu cv hu hv sc sr cv' hv' : ℤ) (Rg : Set RG.GPt)
    (h1 : cv' - hv' ≤ cv - hv) (h2 : cv + hv ≤ cv' + hv') (h0 : 0 ≤ hv') :
    SCE1.S3ConsTN.S3SetTSN c qc0 hq0 qc1 hq1 cu cv hu hv sc sr Rg ⊆
      SCE1.S3ConsTN.S3SetTSN c qc0 hq0 qc1 hq1 cu cv' hu hv' sc sr Rg := by
  have h := splitV c qc0 hq0 qc1 hq1 cu cv hu hv sc sr cv' hv' cv' hv' Rg h1 h2 (by omega)
  rwa [Set.union_self] at h

theorem monoS (c : K03HGB.CB.CertB2) (qc0 hq0 qc1 hq1 cu cv hu hv sc sr sc' sr' : ℤ) (Rg : Set RG.GPt)
    (h1 : sc' - sr' ≤ sc - sr) (h2 : sc + sr ≤ sc' + sr') (h0 : 0 ≤ sr') :
    SCE1.S3ConsTN.S3SetTSN c qc0 hq0 qc1 hq1 cu cv hu hv sc sr Rg ⊆
      SCE1.S3ConsTN.S3SetTSN c qc0 hq0 qc1 hq1 cu cv hu hv sc' sr' Rg := by
  have h := splitS c qc0 hq0 qc1 hq1 cu cv hu hv sc sr sc' sr' sc' sr' Rg h1 h2 (by omega)
  rwa [Set.union_self] at h

end SCEB1.S3Cover

#print axioms SCEB1.S3Cover.killChainU_TSN
#print axioms SCEB1.S3Cover.killChainV_TSN
#print axioms SCEB1.S3Cover.monoU
#print axioms SCEB1.S3Cover.monoV
#print axioms SCEB1.S3Cover.monoS

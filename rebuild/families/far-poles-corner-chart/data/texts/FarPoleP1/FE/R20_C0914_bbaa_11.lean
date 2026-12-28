import FarPoleP1.FoldEscAtV1
import FarPoleP1.FB.R20_C0914_bbaa_11

set_option autoImplicit false
set_option maxRecDepth 100000

/-! # FarPoleP1.FE.R20_C0914_bbaa_11 (farPoleP1 escat_gen_v1): escaper enumeration (FarPoleP1.FoldEscAtV1.classEscAt_poleFX2_box) for the
class-11 escaper box module FarPoleP1.FB.R20_C0914_bbaa_11: every nonzero class-11 solution with gE = 0 at a box point lies in the Krawczyk box of
an escaper P record of that module, named by index (escAtP). Theorem: FarPoleP1.FB.R20_C0914_bbaa_11.escAt. -/

namespace FarPoleP1.FB.R20_C0914_bbaa_11

open FarPoleP1.Fold FarPole1.Pole RegMhR1.Mix RegMhR1.Mix31 P1CN.B4 P1CN.B4.Cert HA1.GK L8B.F1.Iv FarPoleE1.Gen

theorem escAt (p K η : ℝ) (hp : (5/32 : ℝ) ≤ p ∧ p ≤ (21/128 : ℝ)) (hpos : 0 < p) (hK : (39/32 : ℝ) ≤ K ∧ K ≤ (79/64 : ℝ)) (hη : (7/16 : ℝ) ≤ η ∧ η ≤ (29/64 : ℝ)) (hηpos : 0 < η) :
    ClassEscAt (ofR ![p ^ 2, p ^ 2 * (1 - p * K), p ^ 3 * η]) (1) (1) (escAtP cOne cOne pcP hP recsM recsP p K η) :=
  classEscAt_poleFX2_box (esc := true) (a := 1) (b := 1) (A := cOne) (B := cOne) (hAB := hAB_11M) (pcA := pcA) (hA := hA) (pcP := pcP) (hP := hP)
    (rsA := recsA) (rsB := recsB) (rsM := recsM) (rsP := recsP) (clsM := clsM) (clsP := clsP)
    (sRR := sRR) (sRC := sRC) (sCR := sCR) (sCC := sCC) (K2 := K2) (b2 := b2) (thrA := thrA) (thrPB := thrPB)
    (thrY2 := thrY2) (hgA := gA) (hgB := gB) (hgM := gM) (hgP := gP) (hlen := (by left; simp [recsA, recsB, recsM, recsP, clsM, clsP]))
    (hs3A := (by simpa [pcA, hA, S3Cm, S3Hm] using hs3M)) (hs3P := (by simpa [pcP, hP, S3Cm, S3Hm] using hs3M))
    (p0 := (5/32 : ℝ)) (p1 := (21/128 : ℝ)) (K0 := (39/32 : ℝ)) (K1 := (79/64 : ℝ)) (η0 := (7/16 : ℝ)) (η1 := (29/64 : ℝ))
    (hp0 := by norm_num) (hK0 := by norm_num) (hη0 := by norm_num) (hdd := by norm_num)
    (hK2 := (by norm_num [pcA, hA, pcP, hP, K2, b2, thrA, thrPB, thrY2, L8B.F1.Iv.SC])) (hY2 := (by norm_num [pcA, hA, pcP, hP, K2, b2, thrA, thrPB, thrY2, L8B.F1.Iv.SC])) (hc := (by norm_num [pcA, hA, pcP, hP, K2, b2, thrA, thrPB, thrY2, L8B.F1.Iv.SC])) (hdh := (by norm_num [pcA, hA, pcP, hP, K2, b2, thrA, thrPB, thrY2, L8B.F1.Iv.SC])) (heh := (by norm_num [pcA, hA, pcP, hP, K2, b2, thrA, thrPB, thrY2, L8B.F1.Iv.SC]))
    (hpP := (by norm_num [pcA, hA, pcP, hP, K2, b2, thrA, thrPB, thrY2, L8B.F1.Iv.SC])) (hKP := (by norm_num [pcA, hA, pcP, hP, K2, b2, thrA, thrPB, thrY2, L8B.F1.Iv.SC])) (hηP := (by norm_num [pcA, hA, pcP, hP, K2, b2, thrA, thrPB, thrY2, L8B.F1.Iv.SC])) (hsAB := (by norm_num [pcA, hA, pcP, hP, K2, b2, thrA, thrPB, thrY2, L8B.F1.Iv.SC])) (hsAP := (by norm_num [pcA, hA, pcP, hP, K2, b2, thrA, thrPB, thrY2, L8B.F1.Iv.SC])) (hsBP := (by norm_num [pcA, hA, pcP, hP, K2, b2, thrA, thrPB, thrY2, L8B.F1.Iv.SC]))
    (p := p) (K := K) (η := η) (hp := hp) (hpos := hpos) (hK := hK) (hη := hη) (hηpos := hηpos) (hok := ok)

end FarPoleP1.FB.R20_C0914_bbaa_11

#print axioms FarPoleP1.FB.R20_C0914_bbaa_11.escAt

import NPAMC1.B.W938Q86T59w0N2.UD
import NPAMC1L.B_W938Q86T59w0N2K
import NPAMC1L.B_W938Q86T59w0N2R0
import NPAMC1L.B_W938Q86T59w0N2R1
import NPAMC1L.B_W938Q86T59w0N2R2
import NPAMC1L.B_W938Q86T59w0N2R3
import NPAMC1L.B_W938Q86T59w0N2R4
import NPAMC1L.B_W938Q86T59w0N2R5
import KT4Y.AllX1
import KT4B.LightV1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! # NPAMC1.B.W938Q86T59w0N2.E (npaP1Prod1 hjoin_v3): the light keys of NPAMC1L.B_W938Q86T59w0N2K are the kinds of NPAMH1.FQI2.kfQI2, kills and phase tests (once per cell) -/

namespace NPAMC1.B.W938Q86T59w0N2.E

open HA1.GK L8B.F1.Iv CHTail.LC D3Mult.D3Inst CHTail.URoot D3TH2.Fibre2 CHTail.GK HRA1.RA NPAL1.RA HAL1.LP1 NPTL1.TU
  NPTL1.TRQ NPTL1.RGE2 NPTL1.PT NPTL1.PT2
open KT4B (toCE toD Facts vf)
open NPAMC1.B.W938Q86T59w0N2

/-- the light key is the kind (copy of KT4B.RecV1.KeyEq) -/
structure KeyEq {base : (Nat → ℝ) → Prop} {OKp : ℝ → ChartKindB → Prop} (Kd : KindNGE base OKp) (K : KT4L.Key) : Prop where
  k : Kd.k = 3
  n : Kd.kd.n = 7
  F : ∀ r < 7, toCE (KT4L.acc (KT4L.LE.cst 0 0) K.F r) = Kd.F r
  ex : toCE K.ex = Kd.ex
  ey : toCE K.ey = Kd.ey
  eL : toCE K.eL = Kd.eL

theorem shape_toD (K : KT4L.Key) (R : KT4L.Rec) : shapeOK (toD K R).toKDataT.toKDataA 3 (toD K R).pc (toD K R).h = true := by
  have k3 : (toD K R).toKDataT.toKDataA.k = 3 := rfl
  unfold shapeOK
  simp [k3, KT4F.allB_intro]

/-- RecOK4C from the light check (copy of KT4B.RecV1.recOK4C) -/
theorem recOK4C {base : (Nat → ℝ) → Prop} {OKp : ℝ → ChartKindB → Prop} {Kd : KindNGE base OKp} {K : KT4L.Key} {R : KT4L.Rec} {c kc : Nat} (E : KeyEq Kd K)
    (hc : toCE (KT4L.acc (KT4L.LE.cst 0 0) K.K c) = Kd.kill kc) (h : Facts K R c) : HKD.PTC.RecOK4C Kd (toD K R).pc (toD K R).h kc (toD K R) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rw [E.ex] at h2
  rw [E.ey] at h3
  rw [E.eL] at h4
  rw [hc] at h5
  exact ⟨h1, E.k, rfl, shape_toD K R, E.n.symm, fun r hr => E.F r hr, ⟨h2, h3⟩, h4, h5⟩

/-- the packed rectangle, all seven unknowns on (copy of KT4Y.RecA1.rcZ) -/
noncomputable def rcZ (rc : Nat) : RectZ := ⟨fun _ => true, fun c => vf rc c, fun c => vf rc (7 + c), fun c => vf rc (14 + c), fun c => vf rc (21 + c)⟩

/-- copy of KT4Y.RecA1.rect_of_slots -/
theorem rect_of_slots {base : (Nat → ℝ) → Prop} {OKp : ℝ → ChartKindB → Prop} {Kd : KindNGE base OKp} {K : KT4L.Key} {R : KT4L.Rec} {rc : Nat}
    (hn : Kd.kd.n = 7) (h : KT4Y.Slots (toD K R) rc) : HKD.PTC.rectOKC (toD K R) Kd.kd.n (rcZ rc) = true := by
  rw [hn]
  unfold HKD.PTC.rectOKC
  refine KT4F.allB_intro 7 _ fun c hc => ?_
  show (!true || HKD.T43KC.slotOKC (toD K R) c (vf rc c) (vf rc (7 + c)) (vf rc (14 + c)) (vf rc (21 + c))) = true
  rw [h c hc]; rfl

theorem E0 : KeyEq (NPAMH1.FQI2.kfQI2 ⟨0, by decide⟩) NPAMC1L.B_W938Q86T59w0N2K.k0 :=
  ⟨rfl, rfl, NPTL1.CEQ.rows_eq_of_all 7 (fun r => KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) NPAMC1L.B_W938Q86T59w0N2K.k0.F r)) (fun r => (NPAMH1.FQI2.kfQI2 ⟨0, by decide⟩).F r) (by decide +kernel),
   NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel), NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel), NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)⟩

theorem E1 : KeyEq (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩) NPAMC1L.B_W938Q86T59w0N2K.k1 :=
  ⟨rfl, rfl, NPTL1.CEQ.rows_eq_of_all 7 (fun r => KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) NPAMC1L.B_W938Q86T59w0N2K.k1.F r)) (fun r => (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).F r) (by decide +kernel),
   NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel), NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel), NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)⟩

theorem E2 : KeyEq (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩) NPAMC1L.B_W938Q86T59w0N2K.k2 :=
  ⟨rfl, rfl, NPTL1.CEQ.rows_eq_of_all 7 (fun r => KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) NPAMC1L.B_W938Q86T59w0N2K.k2.F r)) (fun r => (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).F r) (by decide +kernel),
   NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel), NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel), NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)⟩

theorem E3 : KeyEq (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩) NPAMC1L.B_W938Q86T59w0N2K.k3 :=
  ⟨rfl, rfl, NPTL1.CEQ.rows_eq_of_all 7 (fun r => KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) NPAMC1L.B_W938Q86T59w0N2K.k3.F r)) (fun r => (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).F r) (by decide +kernel),
   NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel), NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel), NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)⟩

theorem E4 : KeyEq (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩) NPAMC1L.B_W938Q86T59w0N2K.k4 :=
  ⟨rfl, rfl, NPTL1.CEQ.rows_eq_of_all 7 (fun r => KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) NPAMC1L.B_W938Q86T59w0N2K.k4.F r)) (fun r => (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).F r) (by decide +kernel),
   NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel), NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel), NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)⟩

theorem PH0_0 : KT4B.toCE NPAMC1L.B_W938Q86T59w0N2R0.ph0 = (NPAMMF1.UFV.ePhG (NPAMH1.UFN4.eW4K ⟨0, by decide⟩) (NPAMH1.UFN4.eCW4K D4.toKDataA cs ⟨0, by decide⟩) aU) :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)

theorem PH1_0 : KT4B.toCE NPAMC1L.B_W938Q86T59w0N2R0.ph1 = (NPAMMF1.UFV.ePhG (NPAMH1.UFN4.eW4K ⟨1, by decide⟩) (NPAMH1.UFN4.eCW4K D4.toKDataA cs ⟨1, by decide⟩) aU) :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)

theorem PH1_1 : KT4B.toCE NPAMC1L.B_W938Q86T59w0N2R1.ph1 = (NPAMMF1.UFV.ePhG (NPAMH1.UFN4.eW4K ⟨1, by decide⟩) (NPAMH1.UFN4.eCW4K D4.toKDataA cs ⟨1, by decide⟩) aU) :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)

theorem PH1_2 : KT4B.toCE NPAMC1L.B_W938Q86T59w0N2R2.ph1 = (NPAMMF1.UFV.ePhG (NPAMH1.UFN4.eW4K ⟨1, by decide⟩) (NPAMH1.UFN4.eCW4K D4.toKDataA cs ⟨1, by decide⟩) aU) :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)

theorem PH2_2 : KT4B.toCE NPAMC1L.B_W938Q86T59w0N2R2.ph2 = (NPAMMF1.UFV.ePhG (NPAMH1.UFN4.eW4K ⟨2, by decide⟩) (NPAMH1.UFN4.eCW4K D4.toKDataA cs ⟨2, by decide⟩) aU) :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)

theorem PH2_3 : KT4B.toCE NPAMC1L.B_W938Q86T59w0N2R3.ph2 = (NPAMMF1.UFV.ePhG (NPAMH1.UFN4.eW4K ⟨2, by decide⟩) (NPAMH1.UFN4.eCW4K D4.toKDataA cs ⟨2, by decide⟩) aU) :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)

theorem PH3_3 : KT4B.toCE NPAMC1L.B_W938Q86T59w0N2R3.ph3 = (NPAMMF1.UFV.ePhG (NPAMH1.UFN4.eW4K ⟨3, by decide⟩) (NPAMH1.UFN4.eCW4K D4.toKDataA cs ⟨3, by decide⟩) aU) :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)

theorem PH3_4 : KT4B.toCE NPAMC1L.B_W938Q86T59w0N2R4.ph3 = (NPAMMF1.UFV.ePhG (NPAMH1.UFN4.eW4K ⟨3, by decide⟩) (NPAMH1.UFN4.eCW4K D4.toKDataA cs ⟨3, by decide⟩) aU) :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)

theorem PH4_4 : KT4B.toCE NPAMC1L.B_W938Q86T59w0N2R4.ph4 = (NPAMMF1.UFV.ePhG (NPAMH1.UFN4.eW4K ⟨4, by decide⟩) (NPAMH1.UFN4.eCW4K D4.toKDataA cs ⟨4, by decide⟩) aU) :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)

theorem PH4_5 : KT4B.toCE NPAMC1L.B_W938Q86T59w0N2R5.ph4 = (NPAMMF1.UFV.ePhG (NPAMH1.UFN4.eW4K ⟨4, by decide⟩) (NPAMH1.UFN4.eCW4K D4.toKDataA cs ⟨4, by decide⟩) aU) :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)

theorem K0_2 : KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) NPAMC1L.B_W938Q86T59w0N2K.k0.K 2) = (NPAMH1.FQI2.kfQI2 ⟨0, by decide⟩).kill 2 :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)

theorem K0_3 : KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) NPAMC1L.B_W938Q86T59w0N2K.k0.K 3) = (NPAMH1.FQI2.kfQI2 ⟨0, by decide⟩).kill 3 :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)

theorem K0_4 : KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) NPAMC1L.B_W938Q86T59w0N2K.k0.K 4) = (NPAMH1.FQI2.kfQI2 ⟨0, by decide⟩).kill 4 :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)

theorem K0_6 : KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) NPAMC1L.B_W938Q86T59w0N2K.k0.K 6) = (NPAMH1.FQI2.kfQI2 ⟨0, by decide⟩).kill 6 :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)

theorem K1_2 : KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) NPAMC1L.B_W938Q86T59w0N2K.k1.K 2) = (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).kill 2 :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)

theorem K1_3 : KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) NPAMC1L.B_W938Q86T59w0N2K.k1.K 3) = (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).kill 3 :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)

theorem K1_6 : KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) NPAMC1L.B_W938Q86T59w0N2K.k1.K 6) = (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).kill 6 :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)

theorem K2_2 : KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) NPAMC1L.B_W938Q86T59w0N2K.k2.K 2) = (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).kill 2 :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)

theorem K2_3 : KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) NPAMC1L.B_W938Q86T59w0N2K.k2.K 3) = (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).kill 3 :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)

theorem K2_6 : KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) NPAMC1L.B_W938Q86T59w0N2K.k2.K 6) = (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).kill 6 :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)

theorem K3_2 : KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) NPAMC1L.B_W938Q86T59w0N2K.k3.K 2) = (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).kill 2 :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)

theorem K3_3 : KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) NPAMC1L.B_W938Q86T59w0N2K.k3.K 3) = (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).kill 3 :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)

theorem K3_6 : KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) NPAMC1L.B_W938Q86T59w0N2K.k3.K 6) = (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).kill 6 :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)

theorem K4_2 : KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) NPAMC1L.B_W938Q86T59w0N2K.k4.K 2) = (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).kill 2 :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)

theorem K4_3 : KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) NPAMC1L.B_W938Q86T59w0N2K.k4.K 3) = (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).kill 3 :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)

end NPAMC1.B.W938Q86T59w0N2.E

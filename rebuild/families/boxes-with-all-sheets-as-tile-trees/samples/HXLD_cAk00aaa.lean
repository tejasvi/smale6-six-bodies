import HpureHRParSound_v1
import HpureFaceABridge_v2
import HXLC_cAk00aaa_Tree
import HXLH_cAk00aaa

set_option autoImplicit false

/-! # HXLD_cAk00aaa (hpH1x1L, 2026-12-10): left-column box [1/16, 3/32] x [23/16, 93/64].
(1) `HXLR_cAk00aaa.cell_hR`: hR over the box from 4 x2-strip HRPar certificates (`HXLH_cAk00aaa`).
(2) `HXLD_cAk00aaa.cell_of_seam`: stage-2 master discharge (`HpureFaceABridgeV2.hpure_faceA_master_cell_discharge_v2`,
R3 sheet trees of `HXLC_cAk00aaa_Tree`), CONDITIONAL on the seam `hseam` (all F7 zeros at one base point of the box lie in the tube union). -/

namespace HXLR_cAk00aaa

open HpureHRParDefsV1 HpureHRParSoundV1 HpureHRProjLimitV1 HpureTM3SoundV3

theorem strip_all7 (C : ParBandHRCert) (hC : checkParBandHR C = true) (a b ta tb : Real)
    (ha : (C.xLo : Real) / scR = a) (hb : (C.xHi : Real) / scR = b)
    (hta : (C.tLo : Real) / scR = ta) (htb : (C.tHi : Real) / scR = tb)
    (x y : Real) (hx1 : a <= x) (hx2 : x <= b) (ht1 : ta <= y - x) (ht2 : y - x <= tb) : All7HR x y := by
  have h := (checkParBandHR_all7 C hC).2 x (y - x) (And.intro (by rw [ha]; exact hx1) (by rw [hb]; exact hx2))
    (And.intro (by rw [hta]; exact ht1) (by rw [htb]; exact ht2))
  have e : x + (y - x) = y := by ring
  rw [e] at h
  exact h

theorem s0_all7 (x y : Real) (hx1 : (1 / 16 : Real) <= x) (hx2 : x <= (9 / 128 : Real)) (ht1 : (175 / 128 : Real) <= y - x) (ht2 : y - x <= (89 / 64 : Real)) : All7HR x y :=
  strip_all7 HRPar_HXLcAk00aaas0_Band.cert HRPar_HXLcAk00aaas0_Band.cert_ok (1 / 16 : Real) (9 / 128 : Real) (175 / 128 : Real) (89 / 64 : Real)
    (by show ((75557863725914323419136 : Int) : Real) / scR = (1 / 16 : Real); norm_num [scR, L8B.F1.Iv.SC])
    (by show ((85002596691653613846528 : Int) : Real) / scR = (9 / 128 : Real); norm_num [scR, L8B.F1.Iv.SC])
    (by show ((1652828269004375824793600 : Int) : Real) / scR = (175 / 128 : Real); norm_num [scR, L8B.F1.Iv.SC])
    (by show ((1681162467901593696075776 : Int) : Real) / scR = (89 / 64 : Real); norm_num [scR, L8B.F1.Iv.SC])
    x y hx1 hx2 ht1 ht2

theorem s1_all7 (x y : Real) (hx1 : (9 / 128 : Real) <= x) (hx2 : x <= (5 / 64 : Real)) (ht1 : (87 / 64 : Real) <= y - x) (ht2 : y - x <= (177 / 128 : Real)) : All7HR x y :=
  strip_all7 HRPar_HXLcAk00aaas1_Band.cert HRPar_HXLcAk00aaas1_Band.cert_ok (9 / 128 : Real) (5 / 64 : Real) (87 / 64 : Real) (177 / 128 : Real)
    (by show ((85002596691653613846528 : Int) : Real) / scR = (9 / 128 : Real); norm_num [scR, L8B.F1.Iv.SC])
    (by show ((94447329657392904273920 : Int) : Real) / scR = (5 / 64 : Real); norm_num [scR, L8B.F1.Iv.SC])
    (by show ((1643383536038636534366208 : Int) : Real) / scR = (87 / 64 : Real); norm_num [scR, L8B.F1.Iv.SC])
    (by show ((1671717734935854405648384 : Int) : Real) / scR = (177 / 128 : Real); norm_num [scR, L8B.F1.Iv.SC])
    x y hx1 hx2 ht1 ht2

theorem s2_all7 (x y : Real) (hx1 : (5 / 64 : Real) <= x) (hx2 : x <= (11 / 128 : Real)) (ht1 : (173 / 128 : Real) <= y - x) (ht2 : y - x <= (11 / 8 : Real)) : All7HR x y :=
  strip_all7 HRPar_HXLcAk00aaas2_Band.cert HRPar_HXLcAk00aaas2_Band.cert_ok (5 / 64 : Real) (11 / 128 : Real) (173 / 128 : Real) (11 / 8 : Real)
    (by show ((94447329657392904273920 : Int) : Real) / scR = (5 / 64 : Real); norm_num [scR, L8B.F1.Iv.SC])
    (by show ((103892062623132194701312 : Int) : Real) / scR = (11 / 128 : Real); norm_num [scR, L8B.F1.Iv.SC])
    (by show ((1633938803072897243938816 : Int) : Real) / scR = (173 / 128 : Real); norm_num [scR, L8B.F1.Iv.SC])
    (by show ((1662273001970115115220992 : Int) : Real) / scR = (11 / 8 : Real); norm_num [scR, L8B.F1.Iv.SC])
    x y hx1 hx2 ht1 ht2

theorem s3_all7 (x y : Real) (hx1 : (11 / 128 : Real) <= x) (hx2 : x <= (3 / 32 : Real)) (ht1 : (43 / 32 : Real) <= y - x) (ht2 : y - x <= (175 / 128 : Real)) : All7HR x y :=
  strip_all7 HRPar_HXLcAk00aaas3_Band.cert HRPar_HXLcAk00aaas3_Band.cert_ok (11 / 128 : Real) (3 / 32 : Real) (43 / 32 : Real) (175 / 128 : Real)
    (by show ((103892062623132194701312 : Int) : Real) / scR = (11 / 128 : Real); norm_num [scR, L8B.F1.Iv.SC])
    (by show ((113336795588871485128704 : Int) : Real) / scR = (3 / 32 : Real); norm_num [scR, L8B.F1.Iv.SC])
    (by show ((1624494070107157953511424 : Int) : Real) / scR = (43 / 32 : Real); norm_num [scR, L8B.F1.Iv.SC])
    (by show ((1652828269004375824793600 : Int) : Real) / scR = (175 / 128 : Real); norm_num [scR, L8B.F1.Iv.SC])
    x y hx1 hx2 ht1 ht2

theorem cell_all7 (x y : Real) (hx : Membership.mem (Set.Icc (1 / 16 : Real) (3 / 32 : Real)) x) (hy : Membership.mem (Set.Icc (23 / 16 : Real) (93 / 64 : Real)) y) : All7HR x y := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  by_cases h0 : x <= (9 / 128 : Real)
  · exact s0_all7 x y (by linarith) h0 (by linarith) (by linarith)
  have h0' : (9 / 128 : Real) < x := lt_of_not_ge h0
  by_cases h1 : x <= (5 / 64 : Real)
  · exact s1_all7 x y (by linarith) h1 (by linarith) (by linarith)
  have h1' : (5 / 64 : Real) < x := lt_of_not_ge h1
  by_cases h2 : x <= (11 / 128 : Real)
  · exact s2_all7 x y (by linarith) h2 (by linarith) (by linarith)
  have h2' : (11 / 128 : Real) < x := lt_of_not_ge h2
  exact s3_all7 x y (by linarith) hx2 (by linarith) (by linarith)

/-- **hR over the box**: every zero of `F7_poly` over the closed box is bounded. -/
theorem cell_hR : exists R : Real, forall x, Membership.mem (Set.Icc (1 / 16 : Real) (3 / 32 : Real)) x -> forall y, Membership.mem (Set.Icc (23 / 16 : Real) (93 / 64 : Real)) y ->
    forall z : Fin 7 -> Complex, L8B.Persist.IsZero2 HpureF7PersistBridge.F7_poly (x : Complex) (y : Complex) z -> norm z <= R :=
  hpure_hR_of_all7 (1 / 16 : Real) (3 / 32 : Real) (23 / 16 : Real) (93 / 64 : Real) (by norm_num) (fun x y hx hy => cell_all7 x y hx hy)

end HXLR_cAk00aaa

noncomputable section

namespace HXLD_cAk00aaa

open Complex Real Set L8B.F1.Iv L8B.F1.Geo L8B.Persist
open HpureVirialExterior HpureCoreBridge HpureF7PersistBridge
open HpureTM3ProtoV3 HpureTM3SoundV3 HpureTM3ChainV1
open HpureFaceABridgeV2 HXLC_cAk00aaa_Tree

def tubeUnion : Set (Prod (Prod Real Real) (Fin 7 -> Complex)) := tubeListUnion (faceACellTubeList regSheets symSheets [] [] [] [] [] [])

theorem xLo_eq : ((xLo : Real) / scR) = (1 / 16 : Real) := by unfold xLo scR SC; norm_num
theorem xHi_eq : ((xHi : Real) / scR) = (3 / 32 : Real) := by unfold xHi scR SC; norm_num
theorem yLo_eq : ((yLo : Real) / scR) = (23 / 16 : Real) := by unfold yLo scR SC; norm_num
theorem yHi_eq : ((yHi : Real) / scR) = (93 / 64 : Real) := by unfold yHi scR SC; norm_num

/-- The box, conditional on the seam only. -/
theorem cell_of_seam (x0 y0 : Real) (hx0 : (1 / 16 : Real) <= x0 /\ x0 <= (3 / 32 : Real)) (hy0 : (23 / 16 : Real) <= y0 /\ y0 <= (93 / 64 : Real))
    (hseam : forall z, IsZero2 HpureF7PersistBridgeRealW.F7_poly (x0 : Complex) (y0 : Complex) z ->
      Membership.mem tubeUnion (Prod.mk (Prod.mk x0 y0) z)) :
    forall (s : KiteSol) (p01 : Complex), s.InScope -> s.CapHolds p01 ->
      (1 / 16 : Real) <= s.x2 -> s.x2 <= (3 / 32 : Real) -> (23 / 16 : Real) <= s.x3 -> s.x3 <= (93 / 64 : Real) -> s.W2.im = 0 /\ s.W3.im = 0 := by
  have hx0' : Membership.mem (Set.Icc ((xLo : Real) / scR) ((xHi : Real) / scR)) x0 := by
    rw [xLo_eq, xHi_eq]; exact hx0
  have hy0' : Membership.mem (Set.Icc ((yLo : Real) / scR) ((yHi : Real) / scR)) y0 := by
    rw [yLo_eq, yHi_eq]; exact hy0
  obtain ⟨R, hR⟩ := HXLR_cAk00aaa.cell_hR
  have hR' : exists R : Real,
      forall x, Membership.mem (Set.Icc ((xLo : Real) / scR) ((xHi : Real) / scR)) x ->
      forall y, Membership.mem (Set.Icc ((yLo : Real) / scR) ((yHi : Real) / scR)) y ->
      forall z, IsZero2 HpureF7PersistBridgeRealW.F7_poly (x : Complex) (y : Complex) z ->
      Not (Membership.mem (tubeListUnion (faceACellTubeList regSheets symSheets [] [] [] [] [] [])) (Prod.mk (Prod.mk x y) z)) -> norm z <= R := by
    refine ⟨R, fun x hx y hy z hz _ => ?_⟩
    rw [xLo_eq, xHi_eq] at hx
    rw [yLo_eq, yHi_eq] at hy
    rw [HpureTM3CellBridgeV3.F7_poly_bridge_eq] at hz
    exact hR x hx y hy z hz
  have hmain := hpure_faceA_master_cell_discharge_v2 xLo xHi yLo yHi x0 y0 hx0' hy0'
    regSheets symSheets [] [] [] [] [] []
    all_reg_ok all_sym_ok
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ h => False.elim (List.not_mem_nil h))
    hR' hseam
  intro s p01 hsc hcap hx1 hx2 hy1 hy2
  have hx' : Membership.mem (Set.Icc ((xLo : Real) / scR) ((xHi : Real) / scR)) s.x2 := by
    rw [xLo_eq, xHi_eq]; exact And.intro hx1 hx2
  have hy' : Membership.mem (Set.Icc ((yLo : Real) / scR) ((yHi : Real) / scR)) s.x3 := by
    rw [yLo_eq, yHi_eq]; exact And.intro hy1 hy2
  exact hmain s hsc p01 hcap hx' hy'

end HXLD_cAk00aaa

end

#print axioms HXLR_cAk00aaa.cell_hR
#print axioms HXLD_cAk00aaa.cell_of_seam

import NECK1.CellUGlueV2
import SPSP4.D3PTMSubDiscKV1
import UREC.TinSubV2
import NECK1.LayP1d9
import K1RB.RS22V00ah12g8.U
import K1RB.RS22V00ah12g8.UFacts

set_option autoImplicit false
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! # K1RB.RS22V00ah12g8.UReg (dapT1b1; py/gen_urec_region_v1.py): region U tube (memU, hUuniq_cell2), per-base slice trees (Bool-checked halvings), region-centre mk / subDisc facts per slice -/

namespace K1RB.RS22V00ah12g8.UReg

open PTM PTMCore1 CHTail.LC CHTail.GK NECK1.P1.Kinds9V5 NECK1.UUniqLN

theorem hLR : LayOK NECK1.LAY_n3d9sc96s256 := ⟨NECK1.LAY_n3d9sc96s256_ok, by decide, by decide⟩
noncomputable abbrev CSR : List ℤ := [(5725472681694883771408449536 : ℤ), (20973416318801236307753304064 : ℤ), (-78678101266339681319052640256 : ℤ)]
noncomputable abbrev HSR : List ℕ := [(1624796301562061610805100544 : ℕ), (2130474753767472365568 : ℕ), (78580178274950896355901440 : ℕ)]
noncomputable abbrev tUc : Tube := decTubeS NECK1.LAY_n3d9sc96s256 (K1RB.RS22V00ah12g8.U.TS.getD 0 default)
noncomputable abbrev KUc : Kind := KT.getD (K1RB.RS22V00ah12g8.U.TS.getD 0 default).kind default
theorem hFc : TubeFactsC NECK1.LAY_n3d9sc96s256 CSR HSR KUc tUc :=
  K1RB.RS22V00ah12g8.UF.facts hLR (i := 0) (by decide) (by decide)
theorem hmc : tUc.cen.length = 2 := by decide +kernel
theorem hokb2 : NECK1.CellU2.boxOKB2 CSR HSR = true := by decide +kernel
theorem hIn2 : ∀ P, NECK1H.Cell.cellBase CSR HSR P → InBox NECK1.LAY_n3d9sc96s256.SC CSR HSR P ∧ NECK1.CellU2.BoxOK2 P :=
  fun P hP => NECK1.CellU2.inBox_boxOK2_of_cellBase hokb2 hP

noncomputable def memU : (ℕ → ℝ) → ℂ × ℂ → Prop := memUL NECK1.LAY_n3d9sc96s256 CSR HSR tUc

theorem hUuniq : ∀ (P : ℕ → ℝ) (delta sgm : ℝ) (p : LPt), NECK1H.Cell.cellBase CSR HSR P → LeadChartSU delta 0 sgm p →
    CHTail.LN.Rel_LN P p.base → memU P (p.u2, p.u3) → ∀ rt : ℂ × ℂ, IsURootP p rt → memU P rt → rt = (p.u2, p.u3) :=
  NECK1.CellU2.hUuniq_cell2 (ly := NECK1.LAY_n3d9sc96s256) rfl (by decide) rfl rfl rfl hmc hFc hIn2

theorem mkc_0 : (mk NECK1.LAY_n3d9sc96s256 (tUc.cen.getD 0 (0, 0)).1 (tUc.cen.getD 0 (0, 0)).2).2 = true := by decide +kernel
theorem mkc_1 : (mk NECK1.LAY_n3d9sc96s256 (tUc.cen.getD 1 (0, 0)).1 (tUc.cen.getD 1 (0, 0)).2).2 = true := by decide +kernel
noncomputable abbrev CSB0 : List ℤ := [(5725472681694883771408449536 : ℤ), (20973416318801236307753304064 : ℤ), (-78678101266339681319052640256 : ℤ)]
noncomputable abbrev HSB0 : List ℕ := [(1624796301562061610805100544 : ℕ), (2130474753767472365568 : ℕ), (78580178274950896355901440 : ℕ)]
theorem hbox_B0 : boxB NECK1.LAY_n3d9sc96s256 CSB0 HSB0 = true := by decide +kernel
theorem sdkc_B0_0 : SPSP1.D3PTM.subDiscK NECK1.LAY_n3d9sc96s256 (tUc.cen.getD 0 (0, 0)) CSR HSR CSB0 HSB0 (432010488229342118924161758, 39612675824510864805657668577) 63491629563285452232833704 = true := by decide +kernel
theorem sdc_B0_0 : SPSP1.D3PTM.subDiscB NECK1.LAY_n3d9sc96s256 (tUc.cen.getD 0 (0, 0)) CSR HSR CSB0 HSB0 (432010488229342118924161758, 39612675824510864805657668577) 63491629563285452232833704 = true := SPSP1.D3PTM.subDiscK_imp sdkc_B0_0
theorem sdkc_B0_1 : SPSP1.D3PTM.subDiscK NECK1.LAY_n3d9sc96s256 (tUc.cen.getD 1 (0, 0)) CSR HSR CSB0 HSB0 (-52815010506979429879143827027, 576074889915436221916008514) 87140824947387713383110273 = true := by decide +kernel
theorem sdc_B0_1 : SPSP1.D3PTM.subDiscB NECK1.LAY_n3d9sc96s256 (tUc.cen.getD 1 (0, 0)) CSR HSR CSB0 HSB0 (-52815010506979429879143827027, 576074889915436221916008514) 87140824947387713383110273 = true := SPSP1.D3PTM.subDiscK_imp sdkc_B0_1
noncomputable abbrev CSB1 : List ℤ := [(4951760157141521099596496896 : ℤ), (20973416318801236307753304064 : ℤ), (-78678101266339681319052640256 : ℤ)]
noncomputable abbrev HSB1 : List ℕ := [(851083777008698938993147904 : ℕ), (2130474753767472365568 : ℕ), (78580178274950896355901440 : ℕ)]
theorem hbox_B1 : boxB NECK1.LAY_n3d9sc96s256 CSB1 HSB1 = true := by decide +kernel
theorem sdkc_B1_0 : SPSP1.D3PTM.subDiscK NECK1.LAY_n3d9sc96s256 (tUc.cen.getD 0 (0, 0)) CSR HSR CSB1 HSB1 (432027812836777461247099361, 39613070717424631200386693943) 62646486209033177624398688 = true := by decide +kernel
theorem sdc_B1_0 : SPSP1.D3PTM.subDiscB NECK1.LAY_n3d9sc96s256 (tUc.cen.getD 0 (0, 0)) CSR HSR CSB1 HSB1 (432027812836777461247099361, 39613070717424631200386693943) 62646486209033177624398688 = true := SPSP1.D3PTM.subDiscK_imp sdkc_B1_0
theorem sdkc_B1_1 : SPSP1.D3PTM.subDiscK NECK1.LAY_n3d9sc96s256 (tUc.cen.getD 1 (0, 0)) CSR HSR CSB1 HSB1 (-52814119141149748568454689998, 576053742322321759201506204) 85258246624507232587339898 = true := by decide +kernel
theorem sdc_B1_1 : SPSP1.D3PTM.subDiscB NECK1.LAY_n3d9sc96s256 (tUc.cen.getD 1 (0, 0)) CSR HSR CSB1 HSB1 (-52814119141149748568454689998, 576053742322321759201506204) 85258246624507232587339898 = true := SPSP1.D3PTM.subDiscK_imp sdkc_B1_1
noncomputable abbrev CSB2 : List ℤ := [(6576556458703582710401597440 : ℤ), (20973416318801236307753304064 : ℤ), (-78678101266339681319052640256 : ℤ)]
noncomputable abbrev HSB2 : List ℕ := [(773712524553362671811952640 : ℕ), (2130474753767472365568 : ℕ), (78580178274950896355901440 : ℕ)]
theorem hbox_B2 : boxB NECK1.LAY_n3d9sc96s256 CSB2 HSB2 = true := by decide +kernel
theorem sdkc_B2_0 : SPSP1.D3PTM.subDiscK NECK1.LAY_n3d9sc96s256 (tUc.cen.getD 0 (0, 0)) CSR HSR CSB2 HSB2 (431985174793244037400210322, 39612099295069560997425569846) 62882263210590382300177327 = true := by decide +kernel
theorem sdc_B2_0 : SPSP1.D3PTM.subDiscB NECK1.LAY_n3d9sc96s256 (tUc.cen.getD 0 (0, 0)) CSR HSR CSB2 HSB2 (431985174793244037400210322, 39612099295069560997425569846) 62882263210590382300177327 = true := SPSP1.D3PTM.subDiscK_imp sdkc_B2_0
theorem sdkc_B2_1 : SPSP1.D3PTM.subDiscK NECK1.LAY_n3d9sc96s256 (tUc.cen.getD 1 (0, 0)) CSR HSR CSB2 HSB2 (-52816314459535873824505303342, 576105760890013704928298147) 85805995039106876206712851 = true := by decide +kernel
theorem sdc_B2_1 : SPSP1.D3PTM.subDiscB NECK1.LAY_n3d9sc96s256 (tUc.cen.getD 1 (0, 0)) CSR HSR CSB2 HSB2 (-52816314459535873824505303342, 576105760890013704928298147) 85805995039106876206712851 = true := SPSP1.D3PTM.subDiscK_imp sdkc_B2_1

end K1RB.RS22V00ah12g8.UReg

#print axioms K1RB.RS22V00ah12g8.UReg.hUuniq

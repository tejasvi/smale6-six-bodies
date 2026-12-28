import PKL.CertFS
import MixTMKitLok192V1
import MACW1K.CE
import MACW1K.Ch8H
import MACW1K.Ch8J_ok
import MACWR.A2U_W1898Q172T56N1.UD
import MACWR.A2U_W1898Q172T56N1.L14

set_option autoImplicit false
set_option linter.all false
set_option maxRecDepth 1000000

namespace MACWR.A2U_W1898Q172T56N1.H14
open MixTM5 MixTMS MixTMKitsW192 MixHoTM.Sem MixHoTM.KG MixHoTM.Chk

/-! class PNf_48 in kind PNf_B2U -/
/-- hypothesis `htube` of `NPAPK.exF_of_pk2G` -/
theorem htube114 : ∀ u : ℕ → ℝ, ∃ y : ℕ → ℂ,
    (∀ i < 7, PK2.chartRow 7 MACW1K.Ch8.body MACW1K.Ch8.outB (PK2.Xv1 7 (PK2.tenv1 K8 96 (monos 8) (monos 5) MACWR.A2U_W1898Q172T56N1.L14.C114.pcs MACWR.A2U_W1898Q172T56N1.L14.C114.parSt MACWR.A2U_W1898Q172T56N1.L14.C114.lamSt 7 u y)) (PK2.tenv1 K8 96 (monos 8) (monos 5) MACWR.A2U_W1898Q172T56N1.L14.C114.pcs MACWR.A2U_W1898Q172T56N1.L14.C114.parSt MACWR.A2U_W1898Q172T56N1.L14.C114.lamSt 7 u y) i = 0) ∧
    (∀ a < 2 * 7, |zr (progSys (7 + 3) 7 (PK2.buildProg1 7 MACW1K.Ch8.body) (PK2.buildOut1 7 MACW1K.Ch8.outB) (PK2.parV2 K8 96 (monos 8) (monos 5) MACWR.A2U_W1898Q172T56N1.L14.C114.pcs MACWR.A2U_W1898Q172T56N1.L14.C114.parSt MACWR.A2U_W1898Q172T56N1.L14.C114.lamSt u)) y a - zr (progSys (7 + 3) 7 (PK2.buildProg1 7 MACW1K.Ch8.body) (PK2.buildOut1 7 MACW1K.Ch8.outB) (PK2.parV2 K8 96 (monos 8) (monos 5) MACWR.A2U_W1898Q172T56N1.L14.C114.pcs MACWR.A2U_W1898Q172T56N1.L14.C114.parSt MACWR.A2U_W1898Q172T56N1.L14.C114.lamSt u)) (PK2.cenV K8 96 (monos 8) MACWR.A2U_W1898Q172T56N1.L14.C114.cenSt u) a| ≤ (MACWR.A2U_W1898Q172T56N1.L14.C114.rinN.getD a 0 : ℝ) / 2 ^ K8.S) :=
  PKL.cert_htube K8_lok K5_lok rfl rfl MACW1K.Ch8H.hwf MACW1K.Ch8H.hout (PKL.Fast.certOK_of_F PKL.Fast.kitF_K8 PKL.Fast.kitF_K5 MACW1K.Ch8J.cse MACWR.A2U_W1898Q172T56N1.L14.C114.ok)

namespace R114
noncomputable def D : O3P1.TM4.KDataTC := KT4B.toD MACW1K.K.k8 MACWR.A2U_W1898Q172T56N1.L14.R114.r
theorem tst : PKL.Tst MACW1K.K.k8 MACWR.A2U_W1898Q172T56N1.L14.R114.r [KT4X.kill MACW1K.K.k8 3, MACWR.A2U_W1898Q172T56N1.P.ph4] MACWR.A2U_W1898Q172T56N1.L14.R114.b := PKL.tstA_facts MACWR.A2U_W1898Q172T56N1.L14.R114.ts
theorem ex : PKL.EncS MACW1K.K.k8 MACWR.A2U_W1898Q172T56N1.L14.R114.r := MACW1.FD.encS_fold MACW1K.CE.FD8 (PKL.exS_of_cert MACW1K.K.j8 MACWR.A2U_W1898Q172T56N1.L14.R114.r K8_lok MACW1K.CE.rows8 htube114 MACWR.A2U_W1898Q172T56N1.L14.R114.cv)
theorem ga : MACW1.RK.RecGA (NPAMH1.BNRU.kfQI2BU ⟨8, by decide⟩) D.pc D.h D := MACW1.GL.recGA_of_tst MACW1K.CE.E8 (List.Mem.head _) (MACW1K.CE.KX8 3 (by decide)) ex tst
noncomputable def e : MACW1.GL.Ent MACWR.A2U_W1898Q172T56N1.ud := MACW1.GL.Ent.ofGA MACWR.A2U_W1898Q172T56N1.ud ⟨8, by decide⟩ (NPAMH1.BNRU.kfQI2BU ⟨8, by decide⟩) rfl rfl rfl rfl ga
  (by show KT4Y.PosP D (MACWR.A2U_W1898Q172T56N1.ud.ph 4); rw [← MACWR.A2U_W1898Q172T56N1.PH4]; exact tst.pos _ (List.Mem.tail _ (List.Mem.head _))) (KT4Y.rcZ MACWR.A2U_W1898Q172T56N1.L14.R114.b) (PKL.rect_X MACW1K.CE.E8 tst) (by decide +kernel)
end R114

/-! class PNf_49 in kind PNf_B2U -/
/-- hypothesis `htube` of `NPAPK.exF_of_pk2G` -/
theorem htube115 : ∀ u : ℕ → ℝ, ∃ y : ℕ → ℂ,
    (∀ i < 7, PK2.chartRow 7 MACW1K.Ch8.body MACW1K.Ch8.outB (PK2.Xv1 7 (PK2.tenv1 K8 96 (monos 8) (monos 5) MACWR.A2U_W1898Q172T56N1.L14.C115.pcs MACWR.A2U_W1898Q172T56N1.L14.C115.parSt MACWR.A2U_W1898Q172T56N1.L14.C115.lamSt 7 u y)) (PK2.tenv1 K8 96 (monos 8) (monos 5) MACWR.A2U_W1898Q172T56N1.L14.C115.pcs MACWR.A2U_W1898Q172T56N1.L14.C115.parSt MACWR.A2U_W1898Q172T56N1.L14.C115.lamSt 7 u y) i = 0) ∧
    (∀ a < 2 * 7, |zr (progSys (7 + 3) 7 (PK2.buildProg1 7 MACW1K.Ch8.body) (PK2.buildOut1 7 MACW1K.Ch8.outB) (PK2.parV2 K8 96 (monos 8) (monos 5) MACWR.A2U_W1898Q172T56N1.L14.C115.pcs MACWR.A2U_W1898Q172T56N1.L14.C115.parSt MACWR.A2U_W1898Q172T56N1.L14.C115.lamSt u)) y a - zr (progSys (7 + 3) 7 (PK2.buildProg1 7 MACW1K.Ch8.body) (PK2.buildOut1 7 MACW1K.Ch8.outB) (PK2.parV2 K8 96 (monos 8) (monos 5) MACWR.A2U_W1898Q172T56N1.L14.C115.pcs MACWR.A2U_W1898Q172T56N1.L14.C115.parSt MACWR.A2U_W1898Q172T56N1.L14.C115.lamSt u)) (PK2.cenV K8 96 (monos 8) MACWR.A2U_W1898Q172T56N1.L14.C115.cenSt u) a| ≤ (MACWR.A2U_W1898Q172T56N1.L14.C115.rinN.getD a 0 : ℝ) / 2 ^ K8.S) :=
  PKL.cert_htube K8_lok K5_lok rfl rfl MACW1K.Ch8H.hwf MACW1K.Ch8H.hout (PKL.Fast.certOK_of_F PKL.Fast.kitF_K8 PKL.Fast.kitF_K5 MACW1K.Ch8J.cse MACWR.A2U_W1898Q172T56N1.L14.C115.ok)

namespace R115
noncomputable def D : O3P1.TM4.KDataTC := KT4B.toD MACW1K.K.k8 MACWR.A2U_W1898Q172T56N1.L14.R115.r
theorem tst : PKL.Tst MACW1K.K.k8 MACWR.A2U_W1898Q172T56N1.L14.R115.r [KT4X.kill MACW1K.K.k8 3, MACWR.A2U_W1898Q172T56N1.P.ph4] MACWR.A2U_W1898Q172T56N1.L14.R115.b := PKL.tstA_facts MACWR.A2U_W1898Q172T56N1.L14.R115.ts
theorem ex : PKL.EncS MACW1K.K.k8 MACWR.A2U_W1898Q172T56N1.L14.R115.r := MACW1.FD.encS_fold MACW1K.CE.FD8 (PKL.exS_of_cert MACW1K.K.j8 MACWR.A2U_W1898Q172T56N1.L14.R115.r K8_lok MACW1K.CE.rows8 htube115 MACWR.A2U_W1898Q172T56N1.L14.R115.cv)
theorem ga : MACW1.RK.RecGA (NPAMH1.BNRU.kfQI2BU ⟨8, by decide⟩) D.pc D.h D := MACW1.GL.recGA_of_tst MACW1K.CE.E8 (List.Mem.head _) (MACW1K.CE.KX8 3 (by decide)) ex tst
noncomputable def e : MACW1.GL.Ent MACWR.A2U_W1898Q172T56N1.ud := MACW1.GL.Ent.ofGA MACWR.A2U_W1898Q172T56N1.ud ⟨8, by decide⟩ (NPAMH1.BNRU.kfQI2BU ⟨8, by decide⟩) rfl rfl rfl rfl ga
  (by show KT4Y.PosP D (MACWR.A2U_W1898Q172T56N1.ud.ph 4); rw [← MACWR.A2U_W1898Q172T56N1.PH4]; exact tst.pos _ (List.Mem.tail _ (List.Mem.head _))) (KT4Y.rcZ MACWR.A2U_W1898Q172T56N1.L14.R115.b) (PKL.rect_X MACW1K.CE.E8 tst) (by decide +kernel)
end R115

/-! class PNf_50 in kind PNf_B2U -/
/-- hypothesis `htube` of `NPAPK.exF_of_pk2G` -/
theorem htube116 : ∀ u : ℕ → ℝ, ∃ y : ℕ → ℂ,
    (∀ i < 7, PK2.chartRow 7 MACW1K.Ch8.body MACW1K.Ch8.outB (PK2.Xv1 7 (PK2.tenv1 K8 96 (monos 8) (monos 5) MACWR.A2U_W1898Q172T56N1.L14.C116.pcs MACWR.A2U_W1898Q172T56N1.L14.C116.parSt MACWR.A2U_W1898Q172T56N1.L14.C116.lamSt 7 u y)) (PK2.tenv1 K8 96 (monos 8) (monos 5) MACWR.A2U_W1898Q172T56N1.L14.C116.pcs MACWR.A2U_W1898Q172T56N1.L14.C116.parSt MACWR.A2U_W1898Q172T56N1.L14.C116.lamSt 7 u y) i = 0) ∧
    (∀ a < 2 * 7, |zr (progSys (7 + 3) 7 (PK2.buildProg1 7 MACW1K.Ch8.body) (PK2.buildOut1 7 MACW1K.Ch8.outB) (PK2.parV2 K8 96 (monos 8) (monos 5) MACWR.A2U_W1898Q172T56N1.L14.C116.pcs MACWR.A2U_W1898Q172T56N1.L14.C116.parSt MACWR.A2U_W1898Q172T56N1.L14.C116.lamSt u)) y a - zr (progSys (7 + 3) 7 (PK2.buildProg1 7 MACW1K.Ch8.body) (PK2.buildOut1 7 MACW1K.Ch8.outB) (PK2.parV2 K8 96 (monos 8) (monos 5) MACWR.A2U_W1898Q172T56N1.L14.C116.pcs MACWR.A2U_W1898Q172T56N1.L14.C116.parSt MACWR.A2U_W1898Q172T56N1.L14.C116.lamSt u)) (PK2.cenV K8 96 (monos 8) MACWR.A2U_W1898Q172T56N1.L14.C116.cenSt u) a| ≤ (MACWR.A2U_W1898Q172T56N1.L14.C116.rinN.getD a 0 : ℝ) / 2 ^ K8.S) :=
  PKL.cert_htube K8_lok K5_lok rfl rfl MACW1K.Ch8H.hwf MACW1K.Ch8H.hout (PKL.Fast.certOK_of_F PKL.Fast.kitF_K8 PKL.Fast.kitF_K5 MACW1K.Ch8J.cse MACWR.A2U_W1898Q172T56N1.L14.C116.ok)

namespace R116
noncomputable def D : O3P1.TM4.KDataTC := KT4B.toD MACW1K.K.k8 MACWR.A2U_W1898Q172T56N1.L14.R116.r
theorem tst : PKL.Tst MACW1K.K.k8 MACWR.A2U_W1898Q172T56N1.L14.R116.r [KT4X.kill MACW1K.K.k8 3, MACWR.A2U_W1898Q172T56N1.P.ph4] MACWR.A2U_W1898Q172T56N1.L14.R116.b := PKL.tstA_facts MACWR.A2U_W1898Q172T56N1.L14.R116.ts
theorem ex : PKL.EncS MACW1K.K.k8 MACWR.A2U_W1898Q172T56N1.L14.R116.r := MACW1.FD.encS_fold MACW1K.CE.FD8 (PKL.exS_of_cert MACW1K.K.j8 MACWR.A2U_W1898Q172T56N1.L14.R116.r K8_lok MACW1K.CE.rows8 htube116 MACWR.A2U_W1898Q172T56N1.L14.R116.cv)
theorem ga : MACW1.RK.RecGA (NPAMH1.BNRU.kfQI2BU ⟨8, by decide⟩) D.pc D.h D := MACW1.GL.recGA_of_tst MACW1K.CE.E8 (List.Mem.head _) (MACW1K.CE.KX8 3 (by decide)) ex tst
noncomputable def e : MACW1.GL.Ent MACWR.A2U_W1898Q172T56N1.ud := MACW1.GL.Ent.ofGA MACWR.A2U_W1898Q172T56N1.ud ⟨8, by decide⟩ (NPAMH1.BNRU.kfQI2BU ⟨8, by decide⟩) rfl rfl rfl rfl ga
  (by show KT4Y.PosP D (MACWR.A2U_W1898Q172T56N1.ud.ph 4); rw [← MACWR.A2U_W1898Q172T56N1.PH4]; exact tst.pos _ (List.Mem.tail _ (List.Mem.head _))) (KT4Y.rcZ MACWR.A2U_W1898Q172T56N1.L14.R116.b) (PKL.rect_X MACW1K.CE.E8 tst) (by decide +kernel)
end R116

/-! class PNf_51 in kind PNf_B2U -/
/-- hypothesis `htube` of `NPAPK.exF_of_pk2G` -/
theorem htube117 : ∀ u : ℕ → ℝ, ∃ y : ℕ → ℂ,
    (∀ i < 7, PK2.chartRow 7 MACW1K.Ch8.body MACW1K.Ch8.outB (PK2.Xv1 7 (PK2.tenv1 K8 96 (monos 8) (monos 5) MACWR.A2U_W1898Q172T56N1.L14.C117.pcs MACWR.A2U_W1898Q172T56N1.L14.C117.parSt MACWR.A2U_W1898Q172T56N1.L14.C117.lamSt 7 u y)) (PK2.tenv1 K8 96 (monos 8) (monos 5) MACWR.A2U_W1898Q172T56N1.L14.C117.pcs MACWR.A2U_W1898Q172T56N1.L14.C117.parSt MACWR.A2U_W1898Q172T56N1.L14.C117.lamSt 7 u y) i = 0) ∧
    (∀ a < 2 * 7, |zr (progSys (7 + 3) 7 (PK2.buildProg1 7 MACW1K.Ch8.body) (PK2.buildOut1 7 MACW1K.Ch8.outB) (PK2.parV2 K8 96 (monos 8) (monos 5) MACWR.A2U_W1898Q172T56N1.L14.C117.pcs MACWR.A2U_W1898Q172T56N1.L14.C117.parSt MACWR.A2U_W1898Q172T56N1.L14.C117.lamSt u)) y a - zr (progSys (7 + 3) 7 (PK2.buildProg1 7 MACW1K.Ch8.body) (PK2.buildOut1 7 MACW1K.Ch8.outB) (PK2.parV2 K8 96 (monos 8) (monos 5) MACWR.A2U_W1898Q172T56N1.L14.C117.pcs MACWR.A2U_W1898Q172T56N1.L14.C117.parSt MACWR.A2U_W1898Q172T56N1.L14.C117.lamSt u)) (PK2.cenV K8 96 (monos 8) MACWR.A2U_W1898Q172T56N1.L14.C117.cenSt u) a| ≤ (MACWR.A2U_W1898Q172T56N1.L14.C117.rinN.getD a 0 : ℝ) / 2 ^ K8.S) :=
  PKL.cert_htube K8_lok K5_lok rfl rfl MACW1K.Ch8H.hwf MACW1K.Ch8H.hout (PKL.Fast.certOK_of_F PKL.Fast.kitF_K8 PKL.Fast.kitF_K5 MACW1K.Ch8J.cse MACWR.A2U_W1898Q172T56N1.L14.C117.ok)

namespace R117
noncomputable def D : O3P1.TM4.KDataTC := KT4B.toD MACW1K.K.k8 MACWR.A2U_W1898Q172T56N1.L14.R117.r
theorem tst : PKL.Tst MACW1K.K.k8 MACWR.A2U_W1898Q172T56N1.L14.R117.r [KT4X.kill MACW1K.K.k8 3, MACWR.A2U_W1898Q172T56N1.P.ph4] MACWR.A2U_W1898Q172T56N1.L14.R117.b := PKL.tstA_facts MACWR.A2U_W1898Q172T56N1.L14.R117.ts
theorem ex : PKL.EncS MACW1K.K.k8 MACWR.A2U_W1898Q172T56N1.L14.R117.r := MACW1.FD.encS_fold MACW1K.CE.FD8 (PKL.exS_of_cert MACW1K.K.j8 MACWR.A2U_W1898Q172T56N1.L14.R117.r K8_lok MACW1K.CE.rows8 htube117 MACWR.A2U_W1898Q172T56N1.L14.R117.cv)
theorem ga : MACW1.RK.RecGA (NPAMH1.BNRU.kfQI2BU ⟨8, by decide⟩) D.pc D.h D := MACW1.GL.recGA_of_tst MACW1K.CE.E8 (List.Mem.head _) (MACW1K.CE.KX8 3 (by decide)) ex tst
noncomputable def e : MACW1.GL.Ent MACWR.A2U_W1898Q172T56N1.ud := MACW1.GL.Ent.ofGA MACWR.A2U_W1898Q172T56N1.ud ⟨8, by decide⟩ (NPAMH1.BNRU.kfQI2BU ⟨8, by decide⟩) rfl rfl rfl rfl ga
  (by show KT4Y.PosP D (MACWR.A2U_W1898Q172T56N1.ud.ph 4); rw [← MACWR.A2U_W1898Q172T56N1.PH4]; exact tst.pos _ (List.Mem.tail _ (List.Mem.head _))) (KT4Y.rcZ MACWR.A2U_W1898Q172T56N1.L14.R117.b) (PKL.rect_X MACW1K.CE.E8 tst) (by decide +kernel)
end R117

/-! class PNf_52 in kind PNf_B2U -/
/-- hypothesis `htube` of `NPAPK.exF_of_pk2G` -/
theorem htube118 : ∀ u : ℕ → ℝ, ∃ y : ℕ → ℂ,
    (∀ i < 7, PK2.chartRow 7 MACW1K.Ch8.body MACW1K.Ch8.outB (PK2.Xv1 7 (PK2.tenv1 K8 96 (monos 8) (monos 5) MACWR.A2U_W1898Q172T56N1.L14.C118.pcs MACWR.A2U_W1898Q172T56N1.L14.C118.parSt MACWR.A2U_W1898Q172T56N1.L14.C118.lamSt 7 u y)) (PK2.tenv1 K8 96 (monos 8) (monos 5) MACWR.A2U_W1898Q172T56N1.L14.C118.pcs MACWR.A2U_W1898Q172T56N1.L14.C118.parSt MACWR.A2U_W1898Q172T56N1.L14.C118.lamSt 7 u y) i = 0) ∧
    (∀ a < 2 * 7, |zr (progSys (7 + 3) 7 (PK2.buildProg1 7 MACW1K.Ch8.body) (PK2.buildOut1 7 MACW1K.Ch8.outB) (PK2.parV2 K8 96 (monos 8) (monos 5) MACWR.A2U_W1898Q172T56N1.L14.C118.pcs MACWR.A2U_W1898Q172T56N1.L14.C118.parSt MACWR.A2U_W1898Q172T56N1.L14.C118.lamSt u)) y a - zr (progSys (7 + 3) 7 (PK2.buildProg1 7 MACW1K.Ch8.body) (PK2.buildOut1 7 MACW1K.Ch8.outB) (PK2.parV2 K8 96 (monos 8) (monos 5) MACWR.A2U_W1898Q172T56N1.L14.C118.pcs MACWR.A2U_W1898Q172T56N1.L14.C118.parSt MACWR.A2U_W1898Q172T56N1.L14.C118.lamSt u)) (PK2.cenV K8 96 (monos 8) MACWR.A2U_W1898Q172T56N1.L14.C118.cenSt u) a| ≤ (MACWR.A2U_W1898Q172T56N1.L14.C118.rinN.getD a 0 : ℝ) / 2 ^ K8.S) :=
  PKL.cert_htube K8_lok K5_lok rfl rfl MACW1K.Ch8H.hwf MACW1K.Ch8H.hout (PKL.Fast.certOK_of_F PKL.Fast.kitF_K8 PKL.Fast.kitF_K5 MACW1K.Ch8J.cse MACWR.A2U_W1898Q172T56N1.L14.C118.ok)

namespace R118
noncomputable def D : O3P1.TM4.KDataTC := KT4B.toD MACW1K.K.k8 MACWR.A2U_W1898Q172T56N1.L14.R118.r
theorem tst : PKL.Tst MACW1K.K.k8 MACWR.A2U_W1898Q172T56N1.L14.R118.r [KT4X.kill MACW1K.K.k8 3, MACWR.A2U_W1898Q172T56N1.P.ph4] MACWR.A2U_W1898Q172T56N1.L14.R118.b := PKL.tstA_facts MACWR.A2U_W1898Q172T56N1.L14.R118.ts
theorem ex : PKL.EncS MACW1K.K.k8 MACWR.A2U_W1898Q172T56N1.L14.R118.r := MACW1.FD.encS_fold MACW1K.CE.FD8 (PKL.exS_of_cert MACW1K.K.j8 MACWR.A2U_W1898Q172T56N1.L14.R118.r K8_lok MACW1K.CE.rows8 htube118 MACWR.A2U_W1898Q172T56N1.L14.R118.cv)
theorem ga : MACW1.RK.RecGA (NPAMH1.BNRU.kfQI2BU ⟨8, by decide⟩) D.pc D.h D := MACW1.GL.recGA_of_tst MACW1K.CE.E8 (List.Mem.head _) (MACW1K.CE.KX8 3 (by decide)) ex tst
noncomputable def e : MACW1.GL.Ent MACWR.A2U_W1898Q172T56N1.ud := MACW1.GL.Ent.ofGA MACWR.A2U_W1898Q172T56N1.ud ⟨8, by decide⟩ (NPAMH1.BNRU.kfQI2BU ⟨8, by decide⟩) rfl rfl rfl rfl ga
  (by show KT4Y.PosP D (MACWR.A2U_W1898Q172T56N1.ud.ph 4); rw [← MACWR.A2U_W1898Q172T56N1.PH4]; exact tst.pos _ (List.Mem.tail _ (List.Mem.head _))) (KT4Y.rcZ MACWR.A2U_W1898Q172T56N1.L14.R118.b) (PKL.rect_X MACW1K.CE.E8 tst) (by decide +kernel)
end R118

/-! class PNf_53 in kind PNf_B2U -/
/-- hypothesis `htube` of `NPAPK.exF_of_pk2G` -/
theorem htube119 : ∀ u : ℕ → ℝ, ∃ y : ℕ → ℂ,
    (∀ i < 7, PK2.chartRow 7 MACW1K.Ch8.body MACW1K.Ch8.outB (PK2.Xv1 7 (PK2.tenv1 K8 96 (monos 8) (monos 5) MACWR.A2U_W1898Q172T56N1.L14.C119.pcs MACWR.A2U_W1898Q172T56N1.L14.C119.parSt MACWR.A2U_W1898Q172T56N1.L14.C119.lamSt 7 u y)) (PK2.tenv1 K8 96 (monos 8) (monos 5) MACWR.A2U_W1898Q172T56N1.L14.C119.pcs MACWR.A2U_W1898Q172T56N1.L14.C119.parSt MACWR.A2U_W1898Q172T56N1.L14.C119.lamSt 7 u y) i = 0) ∧
    (∀ a < 2 * 7, |zr (progSys (7 + 3) 7 (PK2.buildProg1 7 MACW1K.Ch8.body) (PK2.buildOut1 7 MACW1K.Ch8.outB) (PK2.parV2 K8 96 (monos 8) (monos 5) MACWR.A2U_W1898Q172T56N1.L14.C119.pcs MACWR.A2U_W1898Q172T56N1.L14.C119.parSt MACWR.A2U_W1898Q172T56N1.L14.C119.lamSt u)) y a - zr (progSys (7 + 3) 7 (PK2.buildProg1 7 MACW1K.Ch8.body) (PK2.buildOut1 7 MACW1K.Ch8.outB) (PK2.parV2 K8 96 (monos 8) (monos 5) MACWR.A2U_W1898Q172T56N1.L14.C119.pcs MACWR.A2U_W1898Q172T56N1.L14.C119.parSt MACWR.A2U_W1898Q172T56N1.L14.C119.lamSt u)) (PK2.cenV K8 96 (monos 8) MACWR.A2U_W1898Q172T56N1.L14.C119.cenSt u) a| ≤ (MACWR.A2U_W1898Q172T56N1.L14.C119.rinN.getD a 0 : ℝ) / 2 ^ K8.S) :=
  PKL.cert_htube K8_lok K5_lok rfl rfl MACW1K.Ch8H.hwf MACW1K.Ch8H.hout (PKL.Fast.certOK_of_F PKL.Fast.kitF_K8 PKL.Fast.kitF_K5 MACW1K.Ch8J.cse MACWR.A2U_W1898Q172T56N1.L14.C119.ok)

namespace R119
noncomputable def D : O3P1.TM4.KDataTC := KT4B.toD MACW1K.K.k8 MACWR.A2U_W1898Q172T56N1.L14.R119.r
theorem tst : PKL.Tst MACW1K.K.k8 MACWR.A2U_W1898Q172T56N1.L14.R119.r [KT4X.kill MACW1K.K.k8 3, MACWR.A2U_W1898Q172T56N1.P.ph4] MACWR.A2U_W1898Q172T56N1.L14.R119.b := PKL.tstA_facts MACWR.A2U_W1898Q172T56N1.L14.R119.ts
theorem ex : PKL.EncS MACW1K.K.k8 MACWR.A2U_W1898Q172T56N1.L14.R119.r := MACW1.FD.encS_fold MACW1K.CE.FD8 (PKL.exS_of_cert MACW1K.K.j8 MACWR.A2U_W1898Q172T56N1.L14.R119.r K8_lok MACW1K.CE.rows8 htube119 MACWR.A2U_W1898Q172T56N1.L14.R119.cv)
theorem ga : MACW1.RK.RecGA (NPAMH1.BNRU.kfQI2BU ⟨8, by decide⟩) D.pc D.h D := MACW1.GL.recGA_of_tst MACW1K.CE.E8 (List.Mem.head _) (MACW1K.CE.KX8 3 (by decide)) ex tst
noncomputable def e : MACW1.GL.Ent MACWR.A2U_W1898Q172T56N1.ud := MACW1.GL.Ent.ofGA MACWR.A2U_W1898Q172T56N1.ud ⟨8, by decide⟩ (NPAMH1.BNRU.kfQI2BU ⟨8, by decide⟩) rfl rfl rfl rfl ga
  (by show KT4Y.PosP D (MACWR.A2U_W1898Q172T56N1.ud.ph 4); rw [← MACWR.A2U_W1898Q172T56N1.PH4]; exact tst.pos _ (List.Mem.tail _ (List.Mem.head _))) (KT4Y.rcZ MACWR.A2U_W1898Q172T56N1.L14.R119.b) (PKL.rect_X MACW1K.CE.E8 tst) (by decide +kernel)
end R119

end MACWR.A2U_W1898Q172T56N1.H14

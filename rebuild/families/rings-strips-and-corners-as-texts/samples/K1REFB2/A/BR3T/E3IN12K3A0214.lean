import K1REFB2.R03Q.AsmE3IN12K3T3V1
import K1REHB2.BR3T.E3IN12K3H0214
import K1REHB2.BR3T.E3IN12K3D0214
import K1RE1.BR3T.E3IN12K3H0214

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-! # K1REFB2.A.BR3T.E3IN12K3A0214 (k1band1b emit_b2_hdsa_L_v1 = k1band1 emit_b2_hdsa_v3 + band-limited goods above the split): big-r slot parts (T3+DOMQ) of `K1RE1.BR3T.E3IN12K3L0214` (8 records).
Standard axioms only. -/

namespace K1REFB2.A.BR3T.E3IN12K3A0214

open PTM PTM.KQ PTMCore1 K1RE1.BR3T.E3IN12K3L0214

noncomputable def M0 : (ℕ → ℝ) → (ℕ → ℂ) → Prop :=
  K1REFB2.R03.AsmE3.Mrec (fun g => K1REH3.KitE3IN12K3.memT1R K1RE1.BRX21TT3.E3IN12K3Kinds.K_P4 CS0 HS0 PC0 PG0 XR0 R0 g (K1REFB2.R03Q.AsmE3IN12K3.kf R0 g)) 3

def b0 : K1REF.Cov.RBox := ⟨(Int.negSucc (nat_lit 1706864258773417983)), (((nat_lit 4503599627370496) : ℕ) : ℤ), (Int.ofNat (nat_lit 103582791429521408)), (((nat_lit 4503599627370496) : ℕ) : ℤ)⟩

theorem good0 (inBase : (ℕ → ℝ) → Prop) (hIn : ∀ P, inBase P → K1REFB2.InBand (1 / 8 : ℝ) (5 / 32 : ℝ) P) (hUS : K1REFB2.R03.AsmE3.HUS) :
    K1REF.Asm.Good inBase K1RE.E3.RelE23 K1REF.E3.memU03 K1RE.E3.w12ZOf 3 K1REFB2.R03Q.AsmE3IN12K3.KP b0 M0 :=
  K1REFB2.R03Q.AsmE3IN12K3T3.good_T3 (1 / 8 : ℝ) (5 / 32 : ℝ) (by norm_num) inBase hIn CS0 HS0 PC0 PG0 XR0 R0
    (Int.ofNat (nat_lit 162129586585337856)) (Int.negSucc (nat_lit 1706864258773417983)) (Int.ofNat (nat_lit 103582791429521408)) (nat_lit 18014398509481984) (nat_lit 4503599627370496) (nat_lit 4503599627370496) rfl rfl (by norm_num) (by norm_num)
    (K1REFB2.R03.AsmE3.recbox_S CS0 HS0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) hUS
    (fun g hg => match g, hg with
    | 0, _ => K1REHB2.BR3T.E3IN12K3H0214.hcert0_0
    | 1, _ => K1REHB2.BR3T.E3IN12K3H0214.hcert0_1
    | 2, _ => K1REHB2.BR3T.E3IN12K3H0214.hcert0_2
    | n + 3, h => absurd h (by omega))
    K1REHB2.BR3T.E3IN12K3D0214.hdisj0
    (fun g hg => match g, hg with
    | 0, _ => K1RE1.BR3T.E3IN12K3H0214.hk0_0
    | 1, _ => K1RE1.BR3T.E3IN12K3H0214.hk0_1
    | 2, _ => K1RE1.BR3T.E3IN12K3H0214.hk0_2
    | n + 3, h => absurd h (by omega))

noncomputable def M1 : (ℕ → ℝ) → (ℕ → ℂ) → Prop :=
  K1REFB2.R03.AsmE3.Mrec (fun g => K1REH3.KitE3IN12K3.memT1R K1RE1.BRX21TT3.E3IN12K3Kinds.K_P4 CS1 HS1 PC1 PG1 XR1 R1 g (K1REFB2.R03Q.AsmE3IN12K3.kf R1 g)) 3

def b1 : K1REF.Cov.RBox := ⟨(Int.negSucc (nat_lit 1706864258773417983)), (((nat_lit 4503599627370496) : ℕ) : ℤ), (Int.ofNat (nat_lit 94575592174780416)), (((nat_lit 4503599627370496) : ℕ) : ℤ)⟩

theorem good1 (inBase : (ℕ → ℝ) → Prop) (hIn : ∀ P, inBase P → K1REFB2.InBand (1 / 8 : ℝ) (9 / 64 : ℝ) P) (hUS : K1REFB2.R03.AsmE3.HUS) :
    K1REF.Asm.Good inBase K1RE.E3.RelE23 K1REF.E3.memU03 K1RE.E3.w12ZOf 3 K1REFB2.R03Q.AsmE3IN12K3.KP b1 M1 :=
  K1REFB2.R03Q.AsmE3IN12K3T3.good_T3 (1 / 8 : ℝ) (9 / 64 : ℝ) (by norm_num) inBase hIn CS1 HS1 PC1 PG1 XR1 R1
    (Int.ofNat (nat_lit 153122387330596864)) (Int.negSucc (nat_lit 1706864258773417983)) (Int.ofNat (nat_lit 94575592174780416)) (nat_lit 9007199254740992) (nat_lit 4503599627370496) (nat_lit 4503599627370496) rfl rfl (by norm_num) (by norm_num)
    (K1REFB2.R03.AsmE3.recbox_S CS1 HS1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) hUS
    (fun g hg => match g, hg with
    | 0, _ => K1REHB2.BR3T.E3IN12K3H0214.hcert1_0
    | 1, _ => K1REHB2.BR3T.E3IN12K3H0214.hcert1_1
    | 2, _ => K1REHB2.BR3T.E3IN12K3H0214.hcert1_2
    | n + 3, h => absurd h (by omega))
    K1REHB2.BR3T.E3IN12K3D0214.hdisj1
    (fun g hg => match g, hg with
    | 0, _ => K1RE1.BR3T.E3IN12K3H0214.hk1_0
    | 1, _ => K1RE1.BR3T.E3IN12K3H0214.hk1_1
    | 2, _ => K1RE1.BR3T.E3IN12K3H0214.hk1_2
    | n + 3, h => absurd h (by omega))

noncomputable def M2 : (ℕ → ℝ) → (ℕ → ℂ) → Prop :=
  K1REFB2.R03.AsmE3.Mrec (fun g => K1REH3.KitE3IN12K3.memT1R K1RE1.BRX21TT3.E3IN12K3Kinds.K_P4 CS2 HS2 PC2 PG2 XR2 R2 g (K1REFB2.R03Q.AsmE3IN12K3.kf R2 g)) 3

def b2 : K1REF.Cov.RBox := ⟨(Int.negSucc (nat_lit 1706864258773417983)), (((nat_lit 4503599627370496) : ℕ) : ℤ), (Int.ofNat (nat_lit 76561193665298432)), (((nat_lit 4503599627370496) : ℕ) : ℤ)⟩

theorem good2 (inBase : (ℕ → ℝ) → Prop) (hIn : ∀ P, inBase P → K1REFB2.InBand (1 / 8 : ℝ) (5 / 32 : ℝ) P) (hUS : K1REFB2.R03.AsmE3.HUS) :
    K1REF.Asm.Good inBase K1RE.E3.RelE23 K1REF.E3.memU03 K1RE.E3.w12ZOf 3 K1REFB2.R03Q.AsmE3IN12K3.KP b2 M2 :=
  K1REFB2.R03Q.AsmE3IN12K3T3.good_T3 (1 / 8 : ℝ) (5 / 32 : ℝ) (by norm_num) inBase hIn CS2 HS2 PC2 PG2 XR2 R2
    (Int.ofNat (nat_lit 162129586585337856)) (Int.negSucc (nat_lit 1706864258773417983)) (Int.ofNat (nat_lit 76561193665298432)) (nat_lit 18014398509481984) (nat_lit 4503599627370496) (nat_lit 4503599627370496) rfl rfl (by norm_num) (by norm_num)
    (K1REFB2.R03.AsmE3.recbox_S CS2 HS2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) hUS
    (fun g hg => match g, hg with
    | 0, _ => K1REHB2.BR3T.E3IN12K3H0214.hcert2_0
    | 1, _ => K1REHB2.BR3T.E3IN12K3H0214.hcert2_1
    | 2, _ => K1REHB2.BR3T.E3IN12K3H0214.hcert2_2
    | n + 3, h => absurd h (by omega))
    K1REHB2.BR3T.E3IN12K3D0214.hdisj2
    (fun g hg => match g, hg with
    | 0, _ => K1RE1.BR3T.E3IN12K3H0214.hk2_0
    | 1, _ => K1RE1.BR3T.E3IN12K3H0214.hk2_1
    | 2, _ => K1RE1.BR3T.E3IN12K3H0214.hk2_2
    | n + 3, h => absurd h (by omega))

noncomputable def M3 : (ℕ → ℝ) → (ℕ → ℂ) → Prop :=
  K1REFB2.R03.AsmE3.Mrec (fun g => K1REH3.KitE3IN12K3.memT1R K1RE1.BRX21TT3.E3IN12K3Kinds.K_P4 CS3 HS3 PC3 PG3 XR3 R3 g (K1REFB2.R03Q.AsmE3IN12K3.kf R3 g)) 3

def b3 : K1REF.Cov.RBox := ⟨(Int.negSucc (nat_lit 1706864258773417983)), (((nat_lit 4503599627370496) : ℕ) : ℤ), (Int.ofNat (nat_lit 85568392920039424)), (((nat_lit 4503599627370496) : ℕ) : ℤ)⟩

theorem good3 (inBase : (ℕ → ℝ) → Prop) (hIn : ∀ P, inBase P → K1REFB2.InBand (1 / 8 : ℝ) (5 / 32 : ℝ) P) (hUS : K1REFB2.R03.AsmE3.HUS) :
    K1REF.Asm.Good inBase K1RE.E3.RelE23 K1REF.E3.memU03 K1RE.E3.w12ZOf 3 K1REFB2.R03Q.AsmE3IN12K3.KP b3 M3 :=
  K1REFB2.R03Q.AsmE3IN12K3T3.good_T3 (1 / 8 : ℝ) (5 / 32 : ℝ) (by norm_num) inBase hIn CS3 HS3 PC3 PG3 XR3 R3
    (Int.ofNat (nat_lit 162129586585337856)) (Int.negSucc (nat_lit 1706864258773417983)) (Int.ofNat (nat_lit 85568392920039424)) (nat_lit 18014398509481984) (nat_lit 4503599627370496) (nat_lit 4503599627370496) rfl rfl (by norm_num) (by norm_num)
    (K1REFB2.R03.AsmE3.recbox_S CS3 HS3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) hUS
    (fun g hg => match g, hg with
    | 0, _ => K1REHB2.BR3T.E3IN12K3H0214.hcert3_0
    | 1, _ => K1REHB2.BR3T.E3IN12K3H0214.hcert3_1
    | 2, _ => K1REHB2.BR3T.E3IN12K3H0214.hcert3_2
    | n + 3, h => absurd h (by omega))
    K1REHB2.BR3T.E3IN12K3D0214.hdisj3
    (fun g hg => match g, hg with
    | 0, _ => K1RE1.BR3T.E3IN12K3H0214.hk3_0
    | 1, _ => K1RE1.BR3T.E3IN12K3H0214.hk3_1
    | 2, _ => K1RE1.BR3T.E3IN12K3H0214.hk3_2
    | n + 3, h => absurd h (by omega))

noncomputable def M4 : (ℕ → ℝ) → (ℕ → ℂ) → Prop :=
  K1REFB2.R03.AsmE3.Mrec (fun g => K1REH3.KitE3IN12K3.memT1R K1RE1.BRX21TT3.E3IN12K3Kinds.K_P4 CS4 HS4 PC4 PG4 XR4 R4 g (K1REFB2.R03Q.AsmE3IN12K3.kf R4 g)) 3

def b4 : K1REF.Cov.RBox := ⟨(Int.negSucc (nat_lit 1697857059518676991)), (((nat_lit 4503599627370496) : ℕ) : ℤ), (Int.ofNat (nat_lit 76561193665298432)), (((nat_lit 4503599627370496) : ℕ) : ℤ)⟩

theorem good4 (inBase : (ℕ → ℝ) → Prop) (hIn : ∀ P, inBase P → K1REFB2.InBand (1 / 8 : ℝ) (5 / 32 : ℝ) P) (hUS : K1REFB2.R03.AsmE3.HUS) :
    K1REF.Asm.Good inBase K1RE.E3.RelE23 K1REF.E3.memU03 K1RE.E3.w12ZOf 3 K1REFB2.R03Q.AsmE3IN12K3.KP b4 M4 :=
  K1REFB2.R03Q.AsmE3IN12K3T3.good_T3 (1 / 8 : ℝ) (5 / 32 : ℝ) (by norm_num) inBase hIn CS4 HS4 PC4 PG4 XR4 R4
    (Int.ofNat (nat_lit 162129586585337856)) (Int.negSucc (nat_lit 1697857059518676991)) (Int.ofNat (nat_lit 76561193665298432)) (nat_lit 18014398509481984) (nat_lit 4503599627370496) (nat_lit 4503599627370496) rfl rfl (by norm_num) (by norm_num)
    (K1REFB2.R03.AsmE3.recbox_S CS4 HS4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) hUS
    (fun g hg => match g, hg with
    | 0, _ => K1REHB2.BR3T.E3IN12K3H0214.hcert4_0
    | 1, _ => K1REHB2.BR3T.E3IN12K3H0214.hcert4_1
    | 2, _ => K1REHB2.BR3T.E3IN12K3H0214.hcert4_2
    | n + 3, h => absurd h (by omega))
    K1REHB2.BR3T.E3IN12K3D0214.hdisj4
    (fun g hg => match g, hg with
    | 0, _ => K1RE1.BR3T.E3IN12K3H0214.hk4_0
    | 1, _ => K1RE1.BR3T.E3IN12K3H0214.hk4_1
    | 2, _ => K1RE1.BR3T.E3IN12K3H0214.hk4_2
    | n + 3, h => absurd h (by omega))

noncomputable def M5 : (ℕ → ℝ) → (ℕ → ℂ) → Prop :=
  K1REFB2.R03.AsmE3.Mrec (fun g => K1REH3.KitE3IN12K3.memT1R K1RE1.BRX21TT3.E3IN12K3Kinds.K_P4 CS5 HS5 PC5 PG5 XR5 R5 g (K1REFB2.R03Q.AsmE3IN12K3.kf R5 g)) 3

def b5 : K1REF.Cov.RBox := ⟨(Int.negSucc (nat_lit 1697857059518676991)), (((nat_lit 4503599627370496) : ℕ) : ℤ), (Int.ofNat (nat_lit 85568392920039424)), (((nat_lit 4503599627370496) : ℕ) : ℤ)⟩

theorem good5 (inBase : (ℕ → ℝ) → Prop) (hIn : ∀ P, inBase P → K1REFB2.InBand (1 / 8 : ℝ) (5 / 32 : ℝ) P) (hUS : K1REFB2.R03.AsmE3.HUS) :
    K1REF.Asm.Good inBase K1RE.E3.RelE23 K1REF.E3.memU03 K1RE.E3.w12ZOf 3 K1REFB2.R03Q.AsmE3IN12K3.KP b5 M5 :=
  K1REFB2.R03Q.AsmE3IN12K3T3.good_T3 (1 / 8 : ℝ) (5 / 32 : ℝ) (by norm_num) inBase hIn CS5 HS5 PC5 PG5 XR5 R5
    (Int.ofNat (nat_lit 162129586585337856)) (Int.negSucc (nat_lit 1697857059518676991)) (Int.ofNat (nat_lit 85568392920039424)) (nat_lit 18014398509481984) (nat_lit 4503599627370496) (nat_lit 4503599627370496) rfl rfl (by norm_num) (by norm_num)
    (K1REFB2.R03.AsmE3.recbox_S CS5 HS5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) hUS
    (fun g hg => match g, hg with
    | 0, _ => K1REHB2.BR3T.E3IN12K3H0214.hcert5_0
    | 1, _ => K1REHB2.BR3T.E3IN12K3H0214.hcert5_1
    | 2, _ => K1REHB2.BR3T.E3IN12K3H0214.hcert5_2
    | n + 3, h => absurd h (by omega))
    K1REHB2.BR3T.E3IN12K3D0214.hdisj5
    (fun g hg => match g, hg with
    | 0, _ => K1RE1.BR3T.E3IN12K3H0214.hk5_0
    | 1, _ => K1RE1.BR3T.E3IN12K3H0214.hk5_1
    | 2, _ => K1RE1.BR3T.E3IN12K3H0214.hk5_2
    | n + 3, h => absurd h (by omega))

noncomputable def M6 : (ℕ → ℝ) → (ℕ → ℂ) → Prop :=
  K1REFB2.R03.AsmE3.Mrec (fun g => K1REH3.KitE3IN12K3.memT1R K1RE1.BRX21TT3.E3IN12K3Kinds.K_P4 CS6 HS6 PC6 PG6 XR6 R6 g (K1REFB2.R03Q.AsmE3IN12K3.kf R6 g)) 3

def b6 : K1REF.Cov.RBox := ⟨(Int.negSucc (nat_lit 1702360659146047487)), (((nat_lit 9007199254740992) : ℕ) : ℤ), (Int.ofNat (nat_lit 81064793292668928)), (((nat_lit 9007199254740992) : ℕ) : ℤ)⟩

theorem good6 (inBase : (ℕ → ℝ) → Prop) (hIn : ∀ P, inBase P → K1REFB2.InBand (13 / 64 : ℝ) (7 / 32 : ℝ) P) (hUS : K1REFB2.R03.AsmE3.HUS) :
    K1REF.Asm.Good inBase K1RE.E3.RelE23 K1REF.E3.memU03 K1RE.E3.w12ZOf 3 K1REFB2.R03Q.AsmE3IN12K3.KP b6 M6 :=
  K1REFB2.R03Q.AsmE3IN12K3T3.good_T3 (13 / 64 : ℝ) (7 / 32 : ℝ) (by norm_num) inBase hIn CS6 HS6 PC6 PG6 XR6 R6
    (Int.ofNat (nat_lit 243194379878006784)) (Int.negSucc (nat_lit 1702360659146047487)) (Int.ofNat (nat_lit 81064793292668928)) (nat_lit 9007199254740992) (nat_lit 9007199254740992) (nat_lit 9007199254740992) rfl rfl (by norm_num) (by norm_num)
    (K1REFB2.R03.AsmE3.recbox_S CS6 HS6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) hUS
    (fun g hg => match g, hg with
    | 0, _ => K1REHB2.BR3T.E3IN12K3H0214.hcert6_0
    | 1, _ => K1REHB2.BR3T.E3IN12K3H0214.hcert6_1
    | 2, _ => K1REHB2.BR3T.E3IN12K3H0214.hcert6_2
    | n + 3, h => absurd h (by omega))
    K1REHB2.BR3T.E3IN12K3D0214.hdisj6
    (fun g hg => match g, hg with
    | 0, _ => K1RE1.BR3T.E3IN12K3H0214.hk6_0
    | 1, _ => K1RE1.BR3T.E3IN12K3H0214.hk6_1
    | 2, _ => K1RE1.BR3T.E3IN12K3H0214.hk6_2
    | n + 3, h => absurd h (by omega))

noncomputable def M7 : (ℕ → ℝ) → (ℕ → ℂ) → Prop :=
  K1REFB2.R03.AsmE3.Mrec (fun g => K1REH3.KitE3IN12K3.memT1R K1RE1.BRX21TT3.E3IN12K3Kinds.K_P4 CS7 HS7 PC7 PG7 XR7 R7 g (K1REFB2.R03Q.AsmE3IN12K3.kf R7 g)) 3

def b7 : K1REF.Cov.RBox := ⟨(Int.negSucc (nat_lit 1702360659146047487)), (((nat_lit 9007199254740992) : ℕ) : ℤ), (Int.ofNat (nat_lit 81064793292668928)), (((nat_lit 9007199254740992) : ℕ) : ℤ)⟩

theorem good7 (inBase : (ℕ → ℝ) → Prop) (hIn : ∀ P, inBase P → K1REFB2.InBand (3 / 16 : ℝ) (13 / 64 : ℝ) P) (hUS : K1REFB2.R03.AsmE3.HUS) :
    K1REF.Asm.Good inBase K1RE.E3.RelE23 K1REF.E3.memU03 K1RE.E3.w12ZOf 3 K1REFB2.R03Q.AsmE3IN12K3.KP b7 M7 :=
  K1REFB2.R03Q.AsmE3IN12K3T3.good_T3 (3 / 16 : ℝ) (13 / 64 : ℝ) (by norm_num) inBase hIn CS7 HS7 PC7 PG7 XR7 R7
    (Int.ofNat (nat_lit 225179981368524800)) (Int.negSucc (nat_lit 1702360659146047487)) (Int.ofNat (nat_lit 81064793292668928)) (nat_lit 9007199254740992) (nat_lit 9007199254740992) (nat_lit 9007199254740992) rfl rfl (by norm_num) (by norm_num)
    (K1REFB2.R03.AsmE3.recbox_S CS7 HS7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) hUS
    (fun g hg => match g, hg with
    | 0, _ => K1REHB2.BR3T.E3IN12K3H0214.hcert7_0
    | 1, _ => K1REHB2.BR3T.E3IN12K3H0214.hcert7_1
    | 2, _ => K1REHB2.BR3T.E3IN12K3H0214.hcert7_2
    | n + 3, h => absurd h (by omega))
    K1REHB2.BR3T.E3IN12K3D0214.hdisj7
    (fun g hg => match g, hg with
    | 0, _ => K1RE1.BR3T.E3IN12K3H0214.hk7_0
    | 1, _ => K1RE1.BR3T.E3IN12K3H0214.hk7_1
    | 2, _ => K1RE1.BR3T.E3IN12K3H0214.hk7_2
    | n + 3, h => absurd h (by omega))

end K1REFB2.A.BR3T.E3IN12K3A0214

#print axioms K1REFB2.A.BR3T.E3IN12K3A0214.good0
#print axioms K1REFB2.A.BR3T.E3IN12K3A0214.good1
#print axioms K1REFB2.A.BR3T.E3IN12K3A0214.good2
#print axioms K1REFB2.A.BR3T.E3IN12K3A0214.good3
#print axioms K1REFB2.A.BR3T.E3IN12K3A0214.good4
#print axioms K1REFB2.A.BR3T.E3IN12K3A0214.good5
#print axioms K1REFB2.A.BR3T.E3IN12K3A0214.good6
#print axioms K1REFB2.A.BR3T.E3IN12K3A0214.good7

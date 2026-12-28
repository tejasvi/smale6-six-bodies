import MixTMKitLok192V1
import P1H3K35.CHZ1q64f5d83d
import PK2.XGLocS1
import PK2.XGMixV1
import PK2.XGSingleV1
import PKL.Bridge2
import PKLF.KitsV1
import P1H3K35L.ChZ1q64f5d83d
import P1H3K35L.CseZ1q64f5d83d_ok
import P1H3K35L.LZ1b02s00r2018A

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

/-! # P1H3K35L.HZ1b02s00r2018A: the cell P1H3K35.CZ1b02s00r2018A: the declarations of its modules data / K / R / T (pair495 emit_pb_v1 texts, copied), check_row_rin from the light form -/

section
namespace P1H3K35.CZ1b02s00r2018A

open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2
open P1H3K35.CHZ1q64f5d83d

def wd : ℕ := 96

noncomputable def prog : List Ins := buildProg1 NX body

noncomputable def out : List ℕ := buildOut1 NX outB

noncomputable def ts6 : List (ℕ × ℕ × ℕ) := P1H3K35L.CZ1b02s00r2018A.ts6

noncomputable def tsY : List (ℕ × ℕ × ℕ) := P1H3K35L.CZ1b02s00r2018A.tsY

noncomputable def radN : List ℕ := P1H3K35L.CZ1b02s00r2018A.radN

noncomputable def rinN : List ℕ := P1H3K35L.CZ1b02s00r2018A.rinN

noncomputable def pcs : List (List ((ℕ × ℕ × ℕ) × ℤ)) := P1H3K35L.CZ1b02s00r2018A.pcs

noncomputable def parSt : List (List (ℕ × ℕ)) := P1H3K35L.CZ1b02s00r2018A.parSt

noncomputable def lamSt : List (List (ℕ × ℕ)) := P1H3K35L.CZ1b02s00r2018A.lamSt

noncomputable def cenSt : List (List (ℕ × ℕ)) := P1H3K35L.CZ1b02s00r2018A.cenSt

noncomputable def ySt : List (List (List (ℕ × ℕ))) := P1H3K35L.CZ1b02s00r2018A.ySt

noncomputable def envR : List (XG CT) := genvR2 K10 wd ts6 tsY pcs parSt lamSt cenSt
noncomputable def envM : List (XG CT) := genvM2 K10 K6 K6_lok wd ts6 tsY pcs parSt lamSt cenSt radN 10
noncomputable def YR : List (List (XG CT)) := gYR K10 wd tsY ySt
noncomputable def YM : List (List (XG CT)) := gYM K10 K6 wd tsY ySt

def insOKb : Ins → Bool
  | .pow _ m => decide (2 ≤ m)
  | _ => true

theorem progOK_of_b (p : List Ins) (h : p.all insOKb = true) : ProgOK p := by
  intro ins hins
  have := List.all_eq_true.mp h ins hins
  cases ins <;> simp_all [insOKb, InsOK]

end P1H3K35.CZ1b02s00r2018A
end

section
namespace P1H3K35.CZ1b02s00r2018A

open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2
open P1H3K35.CHZ1q64f5d83d

theorem prog_ok : ProgOK prog := progOK_of_b prog (by decide +kernel)

theorem hpcs : ∀ i < pcs.length, inMF K10 (pcs.getD i []) = true := by decide +kernel

theorem out_len : out.length = 10 := by decide +kernel

end P1H3K35.CZ1b02s00r2018A
end

section
namespace P1H3K35.CZ1b02s00r2018A

open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2
open P1H3K35.CHZ1q64f5d83d

theorem check_row_rin : rowRinTestG (imix K10 K10_lok).S 10
    (ANg (imix K10 K10_lok) 10 10 YR (resOuts (xopsG (imix K10 K10_lok) 10) envR prog out))
    (BNg (imix K6 K6_lok) 6 10 YM (slopeOuts (xopsG (imix K6 K6_lok) 6) 13 10 envM prog out)) radN rinN = true :=
  (PKL.rowRinL_eq K10 K6 K10_lok K6_lok 10 6 96 P1H3K35L.CZ1b02s00r2018A.ts6 P1H3K35L.CZ1b02s00r2018A.tsY P1H3K35L.CZ1b02s00r2018A.pcs P1H3K35L.CZ1b02s00r2018A.parSt P1H3K35L.CZ1b02s00r2018A.lamSt P1H3K35L.CZ1b02s00r2018A.cenSt P1H3K35L.CZ1b02s00r2018A.ySt P1H3K35L.CZ1b02s00r2018A.radN P1H3K35L.CZ1b02s00r2018A.rinN 10 P1H3K35L.ChZ1q64f5d83d.body P1H3K35L.ChZ1q64f5d83d.outB).symm.trans
    (PKL.Fast.rowRinL_of_F 10 6 96 P1H3K35L.CZ1b02s00r2018A.ts6 P1H3K35L.CZ1b02s00r2018A.tsY P1H3K35L.CZ1b02s00r2018A.pcs P1H3K35L.CZ1b02s00r2018A.parSt P1H3K35L.CZ1b02s00r2018A.lamSt P1H3K35L.CZ1b02s00r2018A.cenSt P1H3K35L.CZ1b02s00r2018A.ySt P1H3K35L.CZ1b02s00r2018A.radN P1H3K35L.CZ1b02s00r2018A.rinN 10 PKL.Fast.kitF_K10 PKL.Fast.kitF_K6 P1H3K35L.CseZ1q64f5d83d.cse P1H3K35L.CZ1b02s00r2018A.ok)

end P1H3K35.CZ1b02s00r2018A
end

section
namespace P1H3K35.CZ1b02s00r2018A

open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2
open P1H3K35.CHZ1q64f5d83d

theorem envR_eq : envR = genvR2 K10 wd ts6 tsY pcs parSt lamSt cenSt := rfl
theorem envM_eq : envM = genvM2 K10 K6 K6_lok wd ts6 tsY pcs parSt lamSt cenSt radN NX := rfl
theorem YR_eq : YR = gYR K10 wd tsY ySt := rfl
theorem YM_eq : YM = gYM K10 K6 wd tsY ySt := rfl

theorem hcen : cenSt.length = NX := by decide +kernel
theorem hk : pcs.length + parSt.length + lamSt.length = NX + 3 := by decide +kernel

/-- **the single-zero tube theorem in chart terms** -/
theorem tube (q : ℕ → ℝ) :
    ∃ y : ℕ → ℂ,
      (∀ j < NX, inX (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K10 wd ts6 tsY pcs parSt lamSt q)) (radR K10 radN) (cenV K10 wd ts6 cenSt q) j (y j)) ∧
      (∀ i < NX, chartRow NX body outB (Xv1 NX (tenv1 K10 wd ts6 tsY pcs parSt lamSt NX q y)) (tenv1 K10 wd ts6 tsY pcs parSt lamSt NX q y) i = 0) ∧
      (∀ y' : ℕ → ℂ, (∀ j < NX, inX (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K10 wd ts6 tsY pcs parSt lamSt q)) (radR K10 radN) (cenV K10 wd ts6 cenSt q) j (y' j)) →
        (∀ i < NX, chartRow NX body outB (Xv1 NX (tenv1 K10 wd ts6 tsY pcs parSt lamSt NX q y')) (tenv1 K10 wd ts6 tsY pcs parSt lamSt NX q y') i = 0) → ∀ j < NX, y' j = y j) ∧
      (∀ a < 2 * NX, |zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K10 wd ts6 tsY pcs parSt lamSt q)) y a - zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K10 wd ts6 tsY pcs parSt lamSt q)) (cenV K10 wd ts6 cenSt q) a| < radR K10 radN a) := by
  have h := (rowRin_split check_row_rin).1
  rw [envR_eq, envM_eq, YR_eq, YM_eq] at h
  exact chart_tube1 K10 K6 K10_lok K6_lok wd ts6 tsY pcs parSt lamSt cenSt ySt radN NX body outB rfl rfl hcen hpcs hk
    10 6 hwf hout prog_ok out_len h q

/-- **inner location: every box zero of ALL chart rows lies in the inner box `rinN`** -/
theorem loc (q : ℕ → ℝ) (y : ℕ → ℂ)
    (hy : ∀ j < NX, inX (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K10 wd ts6 tsY pcs parSt lamSt q)) (radR K10 radN) (cenV K10 wd ts6 cenSt q) j (y j))
    (hz : ∀ i < NX, chartRow NX body outB (Xv1 NX (tenv1 K10 wd ts6 tsY pcs parSt lamSt NX q y)) (tenv1 K10 wd ts6 tsY pcs parSt lamSt NX q y) i = 0) :
    ∀ a < 2 * NX, |zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K10 wd ts6 tsY pcs parSt lamSt q)) y a - zr (progSys (NX + 3) NX (buildProg1 NX body) (buildOut1 NX outB) (parV2 K10 wd ts6 tsY pcs parSt lamSt q)) (cenV K10 wd ts6 cenSt q) a| ≤ (rinN.getD a 0 : ℝ) / 2 ^ K10.S := by
  have h := (rowRin_split check_row_rin).1
  have h2 := (rowRin_split check_row_rin).2
  rw [envR_eq, envM_eq, YR_eq, YM_eq] at h h2
  exact chart_loc1 K10 K6 K10_lok K6_lok wd ts6 tsY pcs parSt lamSt cenSt ySt radN NX body outB rfl rfl hcen hpcs hk
    10 6 hwf hout prog_ok out_len h rinN h2 q y hy hz

end P1H3K35.CZ1b02s00r2018A
end

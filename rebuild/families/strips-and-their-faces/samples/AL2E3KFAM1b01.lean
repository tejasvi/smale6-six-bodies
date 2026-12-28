import AL2E3KFAM1b01P0
import AL2E3KFAM1b01P1
import AL2E3KFAM1b01P2
import AL2E3KFAM1b01P3
import AL2E3KFAM1b01P4

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 200000
set_option Elab.async false

/-! AL2E3KFAM1b01 (hpAL2, e3lim/py/e3_kfaces_emit_v2.py): Krawczyk face exclusions (h4s2port WallGenPIntK) for the pinned E3 strip `WE3PAM1b01.P0`:
every chart zero (h in hB, Y in K) at a strip point has `h ∈ interior (rect hB)` and `Y ∈ interior Kset` (`hint`); the face decides
are split into 10 parts (AL2E3KFSplitV1).  Std axioms only. -/

namespace AL2E3KFAM1b01
open HpureE3Zone2 Complex WallCE WallE1 WallGen WallGenP WallGenPInt WallTube WallTube2 WallTube1D WallTubeLoc WallGenPIntK

theorem KF_x2_0 : chkX2 WallTubeE3AL2.TE3 WE3PAM1b01.P0.S KF 0 = true :=
  AL2E3KFSplit.chkX2_of_split _ _ _ _ KF_hre_0 KF_him_0
    (fun a ha => by
      have hn : nOf KF.hre = 4 := rfl
      rw [hn] at ha
      interval_cases a
      exacts [KF_ure_0_0, KF_ure_0_1, KF_ure_0_2, KF_ure_0_3])
    (fun a ha => by
      have hn : nOf KF.hre = 4 := rfl
      rw [hn] at ha
      interval_cases a
      exacts [KF_uim_0_0, KF_uim_0_1, KF_uim_0_2, KF_uim_0_3])

theorem KF_ok : chkKFaces WallTubeE3AL2.TE3 WE3PAM1b01.P0.S KF = true :=
  chkKFaces_of_parts WallTubeE3AL2.TE3 WE3PAM1b01.P0.S KF 1 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (fun a2 ha2 => by
      interval_cases a2
      · exact KF_x2_0)

/-- **interior of every chart zero of the strip** (PieceFacts.int input) -/
theorem hint (x2 x3 : ℝ) (hx2 : CBMem WE3PAM1b01.P0.S.x2B (x2 : ℂ))
    (hx3lo : (WE3PAM1b01.P0.S.cuts3.getD 0 0 : ℝ) / scR ≤ x3) (hx3hi : x3 ≤ (WE3PAM1b01.P0.S.cuts3.getD (WE3PAM1b01.P0.S.cuts3.length - 1) 0 : ℝ) / scR)
    (h : ℂ) (Y : Fin 6 → ℂ) (hh : CBMem WE3PAM1b01.P0.S.hB h) (hY : WE3PAM1b01.P0.S.inK Y) (hG : ∀ r, WallE3PAL2.C3P.G x2 x3 h Y r = 0) :
    h ∈ interior (rect WE3PAM1b01.P0.S.hB) ∧ Y ∈ interior WE3PAM1b01.P0.S.Kset :=
  pstrip2_hintK WallE3PAL2.C3P WallE3PAL2.C3P_good WallTubeE3AL2.TE3 WallTubeE3AL2.TE3_good WallTubeE3AL2.TE3_F WE3PAM1b01.P0 WE3PAM1b01.P0_ok WE3PAM1b01.P0_int KF KF_ok
    x2 x3 hx2 hx3lo hx3hi h Y hh hY hG

end AL2E3KFAM1b01

#print axioms AL2E3KFAM1b01.hint

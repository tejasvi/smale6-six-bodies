import PZPB.w2m0s0Pacecacac
import PZPB.w2m0s0Pacecacad
import PZPB.w2m0s0Pacecacbc
import PZPB.w2m0s0Pacecacbd
import PZPB.w2m0s0Pacecadaca
import PZPB.w2m0s0Pacecadacb
import PZPB.LinkJ0V3
import PZPB.HoldJ0V1
import PZPB.CertV2
import PZPB.CountV1
import PZFP.PairRFK0FamKitV1

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # PZPB.Factw2m0s0Pk00V1: facts of 6 pair boxes in chart R (w2m0s0Pacecacac w2m0s0Pacecacad w2m0s0Pacecacbc w2m0s0Pacecacbd w2m0s0Pacecadaca w2m0s0Pacecadacb): tube of the pair with TubeFactsPB, at most two zeros,
hold kill (`Z10 -> TriHoldQ`).  Standard axioms only. -/

namespace PZPB.w2m0s0Pacecacac

open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2
open PZPB.ChartR20J0 C13P1.XGRegionCV1 GBC127A1.TP PZFP.PairRFK0Core PZFP.PairRFK0TubePB PZPB.Double PairBoxL NKTube.DC10

theorem shape : C13P1.XGParInvV1.parShape pcs = true := by decide +kernel
theorem pc : pcs.length = 3 := by decide +kernel
theorem ps : ∀ i, parSt.getD i [] = [] := PZPB.Inv.nil_getD parSt (by decide +kernel)
theorem lam0 : lamSt = [] := rfl
theorem hk23 : pcs.length + parSt.length + lamSt.length = 23 := by decide +kernel

/-- exactly one solution `(c, w, D)` of the 20 rows in the box, over every parameter point -/
theorem clean : PZPB.Box.Tube K10 wd ts6 pcs cenSt radN 0 :=
  PZPB.Cert.tube_clean (K := K10) (wd := wd) (tsP := ts6) (tsL := tsY) (pcs := pcs) (parSt := parSt) (lamSt := lamSt) (cenSt := cenSt) (radN := radN) (body := body) (outB := outB) 0 hwf pc ps lam0
    PZPB.LinkJ0.link (fun q => tube q)

theorem region : ∃ T : Set ((Fin 3 → ℝ) × (Fin 10 → ℂ)), TubeFactsPB T (MRp (Mc K10 pcs)) ∧
    (∀ x, x ∈ T → Z10 x.1 x.2 → (psiP x.1, PZPB.Cert.res (psiX x.1 x.2)) ∈ pairSet (Mc K10 pcs) E0 O0 (PZPB.Box.ell 0 (by norm_num)) (PZPB.Box.TT K10 wd ts6 pcs cenSt radN 0 (by norm_num) (C13P1.XGParInvV1.Pinv K10 pcs))) ∧
    (∀ x : (Fin 3 → ℝ) × (Fin 10 → ℂ), x.1 ∈ MRp (Mc K10 pcs) →
      (psiP x.1, PZPB.Cert.res (psiX x.1 x.2)) ∈ pairSet (Mc K10 pcs) E0 O0 (PZPB.Box.ell 0 (by norm_num)) (PZPB.Box.TT K10 wd ts6 pcs cenSt radN 0 (by norm_num) (C13P1.XGParInvV1.Pinv K10 pcs)) → x ∈ T) ∧
    ∃ C : ℝ, ∀ x ∈ T, ‖PZPB.Cert.res (psiX x.1 x.2)‖ ≤ C :=
  PZPB.Cert.pair_region_bdd (by norm_num) clean (PZPB.Inv.cont0 K10 pcs) (PZPB.Inv.inv0 K10 pcs shape)

/-- **the tube of the pair** -/
noncomputable def T : Set ((Fin 3 → ℝ) × (Fin 10 → ℂ)) := Classical.choose region

/-- **TubeFactsPB** over the masses of the box -/
theorem pb : TubeFactsPB T (MRp (Mc K10 pcs)) := (Classical.choose_spec region).1

/-- the zeros of `T` are the pair -/
theorem zeros : ∀ x, x ∈ T → Z10 x.1 x.2 → (psiP x.1, PZPB.Cert.res (psiX x.1 x.2)) ∈ pairSet (Mc K10 pcs) E0 O0 (PZPB.Box.ell 0 (by norm_num)) (PZPB.Box.TT K10 wd ts6 pcs cenSt radN 0 (by norm_num) (C13P1.XGParInvV1.Pinv K10 pcs)) :=
  (Classical.choose_spec region).2.1

theorem mem_T : ∀ x : (Fin 3 → ℝ) × (Fin 10 → ℂ), x.1 ∈ MRp (Mc K10 pcs) → (psiP x.1, PZPB.Cert.res (psiX x.1 x.2)) ∈ pairSet (Mc K10 pcs) E0 O0 (PZPB.Box.ell 0 (by norm_num)) (PZPB.Box.TT K10 wd ts6 pcs cenSt radN 0 (by norm_num) (C13P1.XGParInvV1.Pinv K10 pcs)) → x ∈ T :=
  (Classical.choose_spec region).2.2.1

/-- one bound for all chart unknowns over the whole mass set -/
theorem bdd : ∃ C : ℝ, ∀ x ∈ T, ‖PZPB.Cert.res (psiX x.1 x.2)‖ ≤ C := (Classical.choose_spec region).2.2.2

/-- at most two zeros over every mass point -/
theorem two (ρ : Fin 3 → ℝ) (u1 u2 u3 : Fin 10 → ℂ) (h1 : (ρ, u1) ∈ T) (z1 : Z10 ρ u1) (h2 : (ρ, u2) ∈ T) (z2 : Z10 ρ u2) (h3 : (ρ, u3) ∈ T) (z3 : Z10 ρ u3) : u1 = u2 ∨ u1 = u3 ∨ u2 = u3 :=
  PZPB.Inv.at_most_two (PZPB.Box.pairBox (by norm_num) clean (PZPB.Inv.cont0 K10 pcs) (PZPB.Inv.inv0 K10 pcs shape)) T zeros ρ u1 u2 u3 h1 z1 h2 z2 h3 z3

/-- at most two zeros over every mass point, as a number -/
theorem count (ρ : Fin 3 → ℝ) : {u | Z10 ρ u ∧ (ρ, u) ∈ T}.ncard ≤ 2 ∧ {u | Z10 ρ u ∧ (ρ, u) ∈ T}.Finite := PZPB.Count.ncard_two (two ρ)

/-- the box itself as a record: `v`, `rr`, `s` in these intervals -/
noncomputable def d : PZFP.O96RBox.RBox := ⟨3910440 / 1073741824, 4140535 / 1073741824, 431376591 / 1073741824, 435962638 / 1073741824, 1554531258 / 1073741824, 1565365458 / 1073741824, 0, 1⟩

theorem box : PZFP.O96RBox.RB d ⊆ MRp (Mc K10 pcs) := PZFP.PairRFK0FamKit.rb_sub_MRp0 K10 pcs d (by decide +kernel)

theorem hold_prog : ProgOK (buildProg1 20 (PZPB.HoldJ0.hB (4399846) (-7122279) 24)) := progOK_of_b _ (by decide +kernel)

theorem hold_ok : PZPB.Kill.holdTest K10 K2 K2_lok wd ts6 tsY pcs parSt lamSt cenSt radN 6 (PZPB.HoldJ0.hB (4399846) (-7122279) 24) PZPB.HoldJ0.hO 457783915264291885 347008691490176 3289584785366137869524 = true := by decide +kernel

theorem hold_chk : (decide (0 ≤ (246337428427792740649 / 18446744073709551616 : ℚ)) && decide (((3289584785366137869524 : ℕ) : ℚ) / 2 ^ K2.S ≤ (246337428427792740649 / 18446744073709551616 : ℚ) * (246337428427792740649 / 18446744073709551616 : ℚ)) &&
    PZPB.Kill.chkP K10 pcs (4399846) (-7122279) 24 (2194593149401 / 4398046511104) (((457783915264291885 : ℕ) : ℚ) / 2 ^ K2.S + (246337428427792740649 / 18446744073709551616 : ℚ) * (((347008691490176 : ℕ) : ℚ) / 2 ^ K2.S))) = true := by decide +kernel

/-- **the hold kill for both zeros** -/
theorem hold_kill : ∀ x ∈ T, Z10 x.1 x.2 → GBC127A1.TP.TriHoldQ x :=
  PZPB.Kill.hold_box K10 K2 K10_lok K2_lok rfl rfl wd ts6 tsY pcs parSt lamSt cenSt radN hpcs pc ps lam0 hk23 0 (by norm_num) (C13P1.XGParInvV1.Pinv K10 pcs) (PZPB.Inv.inv0 K10 pcs shape)
    (PZPB.HoldJ0.hB (4399846) (-7122279) 24) PZPB.HoldJ0.hO (PZPB.HoldJ0.hwf _ _ _) (PZPB.HoldJ0.hlen _ _ _) (4399846) (-7122279) 24 (PZPB.HoldJ0.hrow _ _ _) 6 hold_prog 457783915264291885 347008691490176 3289584785366137869524 hold_ok
    (2194593149401 / 4398046511104) (246337428427792740649 / 18446744073709551616) hold_chk T pb.proj zeros

end PZPB.w2m0s0Pacecacac

namespace PZPB.w2m0s0Pacecacad

open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2
open PZPB.ChartR20J0 C13P1.XGRegionCV1 GBC127A1.TP PZFP.PairRFK0Core PZFP.PairRFK0TubePB PZPB.Double PairBoxL NKTube.DC10

theorem shape : C13P1.XGParInvV1.parShape pcs = true := by decide +kernel
theorem pc : pcs.length = 3 := by decide +kernel
theorem ps : ∀ i, parSt.getD i [] = [] := PZPB.Inv.nil_getD parSt (by decide +kernel)
theorem lam0 : lamSt = [] := rfl
theorem hk23 : pcs.length + parSt.length + lamSt.length = 23 := by decide +kernel

/-- exactly one solution `(c, w, D)` of the 20 rows in the box, over every parameter point -/
theorem clean : PZPB.Box.Tube K10 wd ts6 pcs cenSt radN 0 :=
  PZPB.Cert.tube_clean (K := K10) (wd := wd) (tsP := ts6) (tsL := tsY) (pcs := pcs) (parSt := parSt) (lamSt := lamSt) (cenSt := cenSt) (radN := radN) (body := body) (outB := outB) 0 hwf pc ps lam0
    PZPB.LinkJ0.link (fun q => tube q)

theorem region : ∃ T : Set ((Fin 3 → ℝ) × (Fin 10 → ℂ)), TubeFactsPB T (MRp (Mc K10 pcs)) ∧
    (∀ x, x ∈ T → Z10 x.1 x.2 → (psiP x.1, PZPB.Cert.res (psiX x.1 x.2)) ∈ pairSet (Mc K10 pcs) E0 O0 (PZPB.Box.ell 0 (by norm_num)) (PZPB.Box.TT K10 wd ts6 pcs cenSt radN 0 (by norm_num) (C13P1.XGParInvV1.Pinv K10 pcs))) ∧
    (∀ x : (Fin 3 → ℝ) × (Fin 10 → ℂ), x.1 ∈ MRp (Mc K10 pcs) →
      (psiP x.1, PZPB.Cert.res (psiX x.1 x.2)) ∈ pairSet (Mc K10 pcs) E0 O0 (PZPB.Box.ell 0 (by norm_num)) (PZPB.Box.TT K10 wd ts6 pcs cenSt radN 0 (by norm_num) (C13P1.XGParInvV1.Pinv K10 pcs)) → x ∈ T) ∧
    ∃ C : ℝ, ∀ x ∈ T, ‖PZPB.Cert.res (psiX x.1 x.2)‖ ≤ C :=
  PZPB.Cert.pair_region_bdd (by norm_num) clean (PZPB.Inv.cont0 K10 pcs) (PZPB.Inv.inv0 K10 pcs shape)

/-- **the tube of the pair** -/
noncomputable def T : Set ((Fin 3 → ℝ) × (Fin 10 → ℂ)) := Classical.choose region

/-- **TubeFactsPB** over the masses of the box -/
theorem pb : TubeFactsPB T (MRp (Mc K10 pcs)) := (Classical.choose_spec region).1

/-- the zeros of `T` are the pair -/
theorem zeros : ∀ x, x ∈ T → Z10 x.1 x.2 → (psiP x.1, PZPB.Cert.res (psiX x.1 x.2)) ∈ pairSet (Mc K10 pcs) E0 O0 (PZPB.Box.ell 0 (by norm_num)) (PZPB.Box.TT K10 wd ts6 pcs cenSt radN 0 (by norm_num) (C13P1.XGParInvV1.Pinv K10 pcs)) :=
  (Classical.choose_spec region).2.1

theorem mem_T : ∀ x : (Fin 3 → ℝ) × (Fin 10 → ℂ), x.1 ∈ MRp (Mc K10 pcs) → (psiP x.1, PZPB.Cert.res (psiX x.1 x.2)) ∈ pairSet (Mc K10 pcs) E0 O0 (PZPB.Box.ell 0 (by norm_num)) (PZPB.Box.TT K10 wd ts6 pcs cenSt radN 0 (by norm_num) (C13P1.XGParInvV1.Pinv K10 pcs)) → x ∈ T :=
  (Classical.choose_spec region).2.2.1

/-- one bound for all chart unknowns over the whole mass set -/
theorem bdd : ∃ C : ℝ, ∀ x ∈ T, ‖PZPB.Cert.res (psiX x.1 x.2)‖ ≤ C := (Classical.choose_spec region).2.2.2

/-- at most two zeros over every mass point -/
theorem two (ρ : Fin 3 → ℝ) (u1 u2 u3 : Fin 10 → ℂ) (h1 : (ρ, u1) ∈ T) (z1 : Z10 ρ u1) (h2 : (ρ, u2) ∈ T) (z2 : Z10 ρ u2) (h3 : (ρ, u3) ∈ T) (z3 : Z10 ρ u3) : u1 = u2 ∨ u1 = u3 ∨ u2 = u3 :=
  PZPB.Inv.at_most_two (PZPB.Box.pairBox (by norm_num) clean (PZPB.Inv.cont0 K10 pcs) (PZPB.Inv.inv0 K10 pcs shape)) T zeros ρ u1 u2 u3 h1 z1 h2 z2 h3 z3

/-- at most two zeros over every mass point, as a number -/
theorem count (ρ : Fin 3 → ℝ) : {u | Z10 ρ u ∧ (ρ, u) ∈ T}.ncard ≤ 2 ∧ {u | Z10 ρ u ∧ (ρ, u) ∈ T}.Finite := PZPB.Count.ncard_two (two ρ)

/-- the box itself as a record: `v`, `rr`, `s` in these intervals -/
noncomputable def d : PZFP.O96RBox.RBox := ⟨3910440 / 1073741824, 4140535 / 1073741824, 431376591 / 1073741824, 435962638 / 1073741824, 1565365458 / 1073741824, 1576199659 / 1073741824, 0, 1⟩

theorem box : PZFP.O96RBox.RB d ⊆ MRp (Mc K10 pcs) := PZFP.PairRFK0FamKit.rb_sub_MRp0 K10 pcs d (by decide +kernel)

theorem hold_prog : ProgOK (buildProg1 20 (PZPB.HoldJ0.hB (4443283) (-7097124) 24)) := progOK_of_b _ (by decide +kernel)

theorem hold_ok : PZPB.Kill.holdTest K10 K2 K2_lok wd ts6 tsY pcs parSt lamSt cenSt radN 6 (PZPB.HoldJ0.hB (4443283) (-7097124) 24) PZPB.HoldJ0.hO 460425000434290031 404464377385012 2881394861968921506486 = true := by decide +kernel

theorem hold_chk : (decide (0 ≤ (28818492759110629549 / 2305843009213693952 : ℚ)) && decide (((2881394861968921506486 : ℕ) : ℚ) / 2 ^ K2.S ≤ (28818492759110629549 / 2305843009213693952 : ℚ) * (28818492759110629549 / 2305843009213693952 : ℚ)) &&
    PZPB.Kill.chkP K10 pcs (4443283) (-7097124) 24 (8780027645619 / 17592186044416) (((460425000434290031 : ℕ) : ℚ) / 2 ^ K2.S + (28818492759110629549 / 2305843009213693952 : ℚ) * (((404464377385012 : ℕ) : ℚ) / 2 ^ K2.S))) = true := by decide +kernel

/-- **the hold kill for both zeros** -/
theorem hold_kill : ∀ x ∈ T, Z10 x.1 x.2 → GBC127A1.TP.TriHoldQ x :=
  PZPB.Kill.hold_box K10 K2 K10_lok K2_lok rfl rfl wd ts6 tsY pcs parSt lamSt cenSt radN hpcs pc ps lam0 hk23 0 (by norm_num) (C13P1.XGParInvV1.Pinv K10 pcs) (PZPB.Inv.inv0 K10 pcs shape)
    (PZPB.HoldJ0.hB (4443283) (-7097124) 24) PZPB.HoldJ0.hO (PZPB.HoldJ0.hwf _ _ _) (PZPB.HoldJ0.hlen _ _ _) (4443283) (-7097124) 24 (PZPB.HoldJ0.hrow _ _ _) 6 hold_prog 460425000434290031 404464377385012 2881394861968921506486 hold_ok
    (8780027645619 / 17592186044416) (28818492759110629549 / 2305843009213693952) hold_chk T pb.proj zeros

end PZPB.w2m0s0Pacecacad

namespace PZPB.w2m0s0Pacecacbc

open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2
open PZPB.ChartR20J0 C13P1.XGRegionCV1 GBC127A1.TP PZFP.PairRFK0Core PZFP.PairRFK0TubePB PZPB.Double PairBoxL NKTube.DC10

theorem shape : C13P1.XGParInvV1.parShape pcs = true := by decide +kernel
theorem pc : pcs.length = 3 := by decide +kernel
theorem ps : ∀ i, parSt.getD i [] = [] := PZPB.Inv.nil_getD parSt (by decide +kernel)
theorem lam0 : lamSt = [] := rfl
theorem hk23 : pcs.length + parSt.length + lamSt.length = 23 := by decide +kernel

/-- exactly one solution `(c, w, D)` of the 20 rows in the box, over every parameter point -/
theorem clean : PZPB.Box.Tube K10 wd ts6 pcs cenSt radN 0 :=
  PZPB.Cert.tube_clean (K := K10) (wd := wd) (tsP := ts6) (tsL := tsY) (pcs := pcs) (parSt := parSt) (lamSt := lamSt) (cenSt := cenSt) (radN := radN) (body := body) (outB := outB) 0 hwf pc ps lam0
    PZPB.LinkJ0.link (fun q => tube q)

theorem region : ∃ T : Set ((Fin 3 → ℝ) × (Fin 10 → ℂ)), TubeFactsPB T (MRp (Mc K10 pcs)) ∧
    (∀ x, x ∈ T → Z10 x.1 x.2 → (psiP x.1, PZPB.Cert.res (psiX x.1 x.2)) ∈ pairSet (Mc K10 pcs) E0 O0 (PZPB.Box.ell 0 (by norm_num)) (PZPB.Box.TT K10 wd ts6 pcs cenSt radN 0 (by norm_num) (C13P1.XGParInvV1.Pinv K10 pcs))) ∧
    (∀ x : (Fin 3 → ℝ) × (Fin 10 → ℂ), x.1 ∈ MRp (Mc K10 pcs) →
      (psiP x.1, PZPB.Cert.res (psiX x.1 x.2)) ∈ pairSet (Mc K10 pcs) E0 O0 (PZPB.Box.ell 0 (by norm_num)) (PZPB.Box.TT K10 wd ts6 pcs cenSt radN 0 (by norm_num) (C13P1.XGParInvV1.Pinv K10 pcs)) → x ∈ T) ∧
    ∃ C : ℝ, ∀ x ∈ T, ‖PZPB.Cert.res (psiX x.1 x.2)‖ ≤ C :=
  PZPB.Cert.pair_region_bdd (by norm_num) clean (PZPB.Inv.cont0 K10 pcs) (PZPB.Inv.inv0 K10 pcs shape)

/-- **the tube of the pair** -/
noncomputable def T : Set ((Fin 3 → ℝ) × (Fin 10 → ℂ)) := Classical.choose region

/-- **TubeFactsPB** over the masses of the box -/
theorem pb : TubeFactsPB T (MRp (Mc K10 pcs)) := (Classical.choose_spec region).1

/-- the zeros of `T` are the pair -/
theorem zeros : ∀ x, x ∈ T → Z10 x.1 x.2 → (psiP x.1, PZPB.Cert.res (psiX x.1 x.2)) ∈ pairSet (Mc K10 pcs) E0 O0 (PZPB.Box.ell 0 (by norm_num)) (PZPB.Box.TT K10 wd ts6 pcs cenSt radN 0 (by norm_num) (C13P1.XGParInvV1.Pinv K10 pcs)) :=
  (Classical.choose_spec region).2.1

theorem mem_T : ∀ x : (Fin 3 → ℝ) × (Fin 10 → ℂ), x.1 ∈ MRp (Mc K10 pcs) → (psiP x.1, PZPB.Cert.res (psiX x.1 x.2)) ∈ pairSet (Mc K10 pcs) E0 O0 (PZPB.Box.ell 0 (by norm_num)) (PZPB.Box.TT K10 wd ts6 pcs cenSt radN 0 (by norm_num) (C13P1.XGParInvV1.Pinv K10 pcs)) → x ∈ T :=
  (Classical.choose_spec region).2.2.1

/-- one bound for all chart unknowns over the whole mass set -/
theorem bdd : ∃ C : ℝ, ∀ x ∈ T, ‖PZPB.Cert.res (psiX x.1 x.2)‖ ≤ C := (Classical.choose_spec region).2.2.2

/-- at most two zeros over every mass point -/
theorem two (ρ : Fin 3 → ℝ) (u1 u2 u3 : Fin 10 → ℂ) (h1 : (ρ, u1) ∈ T) (z1 : Z10 ρ u1) (h2 : (ρ, u2) ∈ T) (z2 : Z10 ρ u2) (h3 : (ρ, u3) ∈ T) (z3 : Z10 ρ u3) : u1 = u2 ∨ u1 = u3 ∨ u2 = u3 :=
  PZPB.Inv.at_most_two (PZPB.Box.pairBox (by norm_num) clean (PZPB.Inv.cont0 K10 pcs) (PZPB.Inv.inv0 K10 pcs shape)) T zeros ρ u1 u2 u3 h1 z1 h2 z2 h3 z3

/-- at most two zeros over every mass point, as a number -/
theorem count (ρ : Fin 3 → ℝ) : {u | Z10 ρ u ∧ (ρ, u) ∈ T}.ncard ≤ 2 ∧ {u | Z10 ρ u ∧ (ρ, u) ∈ T}.Finite := PZPB.Count.ncard_two (two ρ)

/-- the box itself as a record: `v`, `rr`, `s` in these intervals -/
noncomputable def d : PZFP.O96RBox.RBox := ⟨3910440 / 1073741824, 4140535 / 1073741824, 435962638 / 1073741824, 440548686 / 1073741824, 1554531258 / 1073741824, 1565365458 / 1073741824, 0, 1⟩

theorem box : PZFP.O96RBox.RB d ⊆ MRp (Mc K10 pcs) := PZFP.PairRFK0FamKit.rb_sub_MRp0 K10 pcs d (by decide +kernel)

theorem hold_prog : ProgOK (buildProg1 20 (PZPB.HoldJ0.hB (4380849) (-7133322) 24)) := progOK_of_b _ (by decide +kernel)

theorem hold_ok : PZPB.Kill.holdTest K10 K2 K2_lok wd ts6 tsY pcs parSt lamSt cenSt radN 6 (PZPB.HoldJ0.hB (4380849) (-7133322) 24) PZPB.HoldJ0.hO 458127278723069248 349409095231285 3540130945039804711140 = true := by decide +kernel

theorem hold_chk : (decide (0 ≤ (127773128562472802059 / 9223372036854775808 : ℚ)) && decide (((3540130945039804711140 : ℕ) : ℚ) / 2 ^ K2.S ≤ (127773128562472802059 / 9223372036854775808 : ℚ) * (127773128562472802059 / 9223372036854775808 : ℚ)) &&
    PZPB.Kill.chkP K10 pcs (4380849) (-7133322) 24 (8777785002905 / 17592186044416) (((458127278723069248 : ℕ) : ℚ) / 2 ^ K2.S + (127773128562472802059 / 9223372036854775808 : ℚ) * (((349409095231285 : ℕ) : ℚ) / 2 ^ K2.S))) = true := by decide +kernel

/-- **the hold kill for both zeros** -/
theorem hold_kill : ∀ x ∈ T, Z10 x.1 x.2 → GBC127A1.TP.TriHoldQ x :=
  PZPB.Kill.hold_box K10 K2 K10_lok K2_lok rfl rfl wd ts6 tsY pcs parSt lamSt cenSt radN hpcs pc ps lam0 hk23 0 (by norm_num) (C13P1.XGParInvV1.Pinv K10 pcs) (PZPB.Inv.inv0 K10 pcs shape)
    (PZPB.HoldJ0.hB (4380849) (-7133322) 24) PZPB.HoldJ0.hO (PZPB.HoldJ0.hwf _ _ _) (PZPB.HoldJ0.hlen _ _ _) (4380849) (-7133322) 24 (PZPB.HoldJ0.hrow _ _ _) 6 hold_prog 458127278723069248 349409095231285 3540130945039804711140 hold_ok
    (8777785002905 / 17592186044416) (127773128562472802059 / 9223372036854775808) hold_chk T pb.proj zeros

end PZPB.w2m0s0Pacecacbc

namespace PZPB.w2m0s0Pacecacbd

open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2
open PZPB.ChartR20J0 C13P1.XGRegionCV1 GBC127A1.TP PZFP.PairRFK0Core PZFP.PairRFK0TubePB PZPB.Double PairBoxL NKTube.DC10

theorem shape : C13P1.XGParInvV1.parShape pcs = true := by decide +kernel
theorem pc : pcs.length = 3 := by decide +kernel
theorem ps : ∀ i, parSt.getD i [] = [] := PZPB.Inv.nil_getD parSt (by decide +kernel)
theorem lam0 : lamSt = [] := rfl
theorem hk23 : pcs.length + parSt.length + lamSt.length = 23 := by decide +kernel

/-- exactly one solution `(c, w, D)` of the 20 rows in the box, over every parameter point -/
theorem clean : PZPB.Box.Tube K10 wd ts6 pcs cenSt radN 0 :=
  PZPB.Cert.tube_clean (K := K10) (wd := wd) (tsP := ts6) (tsL := tsY) (pcs := pcs) (parSt := parSt) (lamSt := lamSt) (cenSt := cenSt) (radN := radN) (body := body) (outB := outB) 0 hwf pc ps lam0
    PZPB.LinkJ0.link (fun q => tube q)

theorem region : ∃ T : Set ((Fin 3 → ℝ) × (Fin 10 → ℂ)), TubeFactsPB T (MRp (Mc K10 pcs)) ∧
    (∀ x, x ∈ T → Z10 x.1 x.2 → (psiP x.1, PZPB.Cert.res (psiX x.1 x.2)) ∈ pairSet (Mc K10 pcs) E0 O0 (PZPB.Box.ell 0 (by norm_num)) (PZPB.Box.TT K10 wd ts6 pcs cenSt radN 0 (by norm_num) (C13P1.XGParInvV1.Pinv K10 pcs))) ∧
    (∀ x : (Fin 3 → ℝ) × (Fin 10 → ℂ), x.1 ∈ MRp (Mc K10 pcs) →
      (psiP x.1, PZPB.Cert.res (psiX x.1 x.2)) ∈ pairSet (Mc K10 pcs) E0 O0 (PZPB.Box.ell 0 (by norm_num)) (PZPB.Box.TT K10 wd ts6 pcs cenSt radN 0 (by norm_num) (C13P1.XGParInvV1.Pinv K10 pcs)) → x ∈ T) ∧
    ∃ C : ℝ, ∀ x ∈ T, ‖PZPB.Cert.res (psiX x.1 x.2)‖ ≤ C :=
  PZPB.Cert.pair_region_bdd (by norm_num) clean (PZPB.Inv.cont0 K10 pcs) (PZPB.Inv.inv0 K10 pcs shape)

/-- **the tube of the pair** -/
noncomputable def T : Set ((Fin 3 → ℝ) × (Fin 10 → ℂ)) := Classical.choose region

/-- **TubeFactsPB** over the masses of the box -/
theorem pb : TubeFactsPB T (MRp (Mc K10 pcs)) := (Classical.choose_spec region).1

/-- the zeros of `T` are the pair -/
theorem zeros : ∀ x, x ∈ T → Z10 x.1 x.2 → (psiP x.1, PZPB.Cert.res (psiX x.1 x.2)) ∈ pairSet (Mc K10 pcs) E0 O0 (PZPB.Box.ell 0 (by norm_num)) (PZPB.Box.TT K10 wd ts6 pcs cenSt radN 0 (by norm_num) (C13P1.XGParInvV1.Pinv K10 pcs)) :=
  (Classical.choose_spec region).2.1

theorem mem_T : ∀ x : (Fin 3 → ℝ) × (Fin 10 → ℂ), x.1 ∈ MRp (Mc K10 pcs) → (psiP x.1, PZPB.Cert.res (psiX x.1 x.2)) ∈ pairSet (Mc K10 pcs) E0 O0 (PZPB.Box.ell 0 (by norm_num)) (PZPB.Box.TT K10 wd ts6 pcs cenSt radN 0 (by norm_num) (C13P1.XGParInvV1.Pinv K10 pcs)) → x ∈ T :=
  (Classical.choose_spec region).2.2.1

/-- one bound for all chart unknowns over the whole mass set -/
theorem bdd : ∃ C : ℝ, ∀ x ∈ T, ‖PZPB.Cert.res (psiX x.1 x.2)‖ ≤ C := (Classical.choose_spec region).2.2.2

/-- at most two zeros over every mass point -/
theorem two (ρ : Fin 3 → ℝ) (u1 u2 u3 : Fin 10 → ℂ) (h1 : (ρ, u1) ∈ T) (z1 : Z10 ρ u1) (h2 : (ρ, u2) ∈ T) (z2 : Z10 ρ u2) (h3 : (ρ, u3) ∈ T) (z3 : Z10 ρ u3) : u1 = u2 ∨ u1 = u3 ∨ u2 = u3 :=
  PZPB.Inv.at_most_two (PZPB.Box.pairBox (by norm_num) clean (PZPB.Inv.cont0 K10 pcs) (PZPB.Inv.inv0 K10 pcs shape)) T zeros ρ u1 u2 u3 h1 z1 h2 z2 h3 z3

/-- at most two zeros over every mass point, as a number -/
theorem count (ρ : Fin 3 → ℝ) : {u | Z10 ρ u ∧ (ρ, u) ∈ T}.ncard ≤ 2 ∧ {u | Z10 ρ u ∧ (ρ, u) ∈ T}.Finite := PZPB.Count.ncard_two (two ρ)

/-- the box itself as a record: `v`, `rr`, `s` in these intervals -/
noncomputable def d : PZFP.O96RBox.RBox := ⟨3910440 / 1073741824, 4140535 / 1073741824, 435962638 / 1073741824, 440548686 / 1073741824, 1565365458 / 1073741824, 1576199659 / 1073741824, 0, 1⟩

theorem box : PZFP.O96RBox.RB d ⊆ MRp (Mc K10 pcs) := PZFP.PairRFK0FamKit.rb_sub_MRp0 K10 pcs d (by decide +kernel)

theorem hold_prog : ProgOK (buildProg1 20 (PZPB.HoldJ0.hB (4424288) (-7108166) 24)) := progOK_of_b _ (by decide +kernel)

theorem hold_ok : PZPB.Kill.holdTest K10 K2 K2_lok wd ts6 tsY pcs parSt lamSt cenSt radN 6 (PZPB.HoldJ0.hB (4424288) (-7108166) 24) PZPB.HoldJ0.hO 460543108825090996 396379673060097 3143422879376968945910 = true := by decide +kernel

theorem hold_chk : (decide (0 ≤ (240802652334458551785 / 18446744073709551616 : ℚ)) && decide (((3143422879376968945910 : ℕ) : ℚ) / 2 ^ K2.S ≤ (240802652334458551785 / 18446744073709551616 : ℚ) * (240802652334458551785 / 18446744073709551616 : ℚ)) &&
    PZPB.Kill.chkP K10 pcs (4424288) (-7108166) 24 (4389651123569 / 8796093022208) (((460543108825090996 : ℕ) : ℚ) / 2 ^ K2.S + (240802652334458551785 / 18446744073709551616 : ℚ) * (((396379673060097 : ℕ) : ℚ) / 2 ^ K2.S))) = true := by decide +kernel

/-- **the hold kill for both zeros** -/
theorem hold_kill : ∀ x ∈ T, Z10 x.1 x.2 → GBC127A1.TP.TriHoldQ x :=
  PZPB.Kill.hold_box K10 K2 K10_lok K2_lok rfl rfl wd ts6 tsY pcs parSt lamSt cenSt radN hpcs pc ps lam0 hk23 0 (by norm_num) (C13P1.XGParInvV1.Pinv K10 pcs) (PZPB.Inv.inv0 K10 pcs shape)
    (PZPB.HoldJ0.hB (4424288) (-7108166) 24) PZPB.HoldJ0.hO (PZPB.HoldJ0.hwf _ _ _) (PZPB.HoldJ0.hlen _ _ _) (4424288) (-7108166) 24 (PZPB.HoldJ0.hrow _ _ _) 6 hold_prog 460543108825090996 396379673060097 3143422879376968945910 hold_ok
    (4389651123569 / 8796093022208) (240802652334458551785 / 18446744073709551616) hold_chk T pb.proj zeros

end PZPB.w2m0s0Pacecacbd

namespace PZPB.w2m0s0Pacecadaca

open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2
open PZPB.ChartR20J0 C13P1.XGRegionCV1 GBC127A1.TP PZFP.PairRFK0Core PZFP.PairRFK0TubePB PZPB.Double PairBoxL NKTube.DC10

theorem shape : C13P1.XGParInvV1.parShape pcs = true := by decide +kernel
theorem pc : pcs.length = 3 := by decide +kernel
theorem ps : ∀ i, parSt.getD i [] = [] := PZPB.Inv.nil_getD parSt (by decide +kernel)
theorem lam0 : lamSt = [] := rfl
theorem hk23 : pcs.length + parSt.length + lamSt.length = 23 := by decide +kernel

/-- exactly one solution `(c, w, D)` of the 20 rows in the box, over every parameter point -/
theorem clean : PZPB.Box.Tube K10 wd ts6 pcs cenSt radN 0 :=
  PZPB.Cert.tube_clean (K := K10) (wd := wd) (tsP := ts6) (tsL := tsY) (pcs := pcs) (parSt := parSt) (lamSt := lamSt) (cenSt := cenSt) (radN := radN) (body := body) (outB := outB) 0 hwf pc ps lam0
    PZPB.LinkJ0.link (fun q => tube q)

theorem region : ∃ T : Set ((Fin 3 → ℝ) × (Fin 10 → ℂ)), TubeFactsPB T (MRp (Mc K10 pcs)) ∧
    (∀ x, x ∈ T → Z10 x.1 x.2 → (psiP x.1, PZPB.Cert.res (psiX x.1 x.2)) ∈ pairSet (Mc K10 pcs) E0 O0 (PZPB.Box.ell 0 (by norm_num)) (PZPB.Box.TT K10 wd ts6 pcs cenSt radN 0 (by norm_num) (C13P1.XGParInvV1.Pinv K10 pcs))) ∧
    (∀ x : (Fin 3 → ℝ) × (Fin 10 → ℂ), x.1 ∈ MRp (Mc K10 pcs) →
      (psiP x.1, PZPB.Cert.res (psiX x.1 x.2)) ∈ pairSet (Mc K10 pcs) E0 O0 (PZPB.Box.ell 0 (by norm_num)) (PZPB.Box.TT K10 wd ts6 pcs cenSt radN 0 (by norm_num) (C13P1.XGParInvV1.Pinv K10 pcs)) → x ∈ T) ∧
    ∃ C : ℝ, ∀ x ∈ T, ‖PZPB.Cert.res (psiX x.1 x.2)‖ ≤ C :=
  PZPB.Cert.pair_region_bdd (by norm_num) clean (PZPB.Inv.cont0 K10 pcs) (PZPB.Inv.inv0 K10 pcs shape)

/-- **the tube of the pair** -/
noncomputable def T : Set ((Fin 3 → ℝ) × (Fin 10 → ℂ)) := Classical.choose region

/-- **TubeFactsPB** over the masses of the box -/
theorem pb : TubeFactsPB T (MRp (Mc K10 pcs)) := (Classical.choose_spec region).1

/-- the zeros of `T` are the pair -/
theorem zeros : ∀ x, x ∈ T → Z10 x.1 x.2 → (psiP x.1, PZPB.Cert.res (psiX x.1 x.2)) ∈ pairSet (Mc K10 pcs) E0 O0 (PZPB.Box.ell 0 (by norm_num)) (PZPB.Box.TT K10 wd ts6 pcs cenSt radN 0 (by norm_num) (C13P1.XGParInvV1.Pinv K10 pcs)) :=
  (Classical.choose_spec region).2.1

theorem mem_T : ∀ x : (Fin 3 → ℝ) × (Fin 10 → ℂ), x.1 ∈ MRp (Mc K10 pcs) → (psiP x.1, PZPB.Cert.res (psiX x.1 x.2)) ∈ pairSet (Mc K10 pcs) E0 O0 (PZPB.Box.ell 0 (by norm_num)) (PZPB.Box.TT K10 wd ts6 pcs cenSt radN 0 (by norm_num) (C13P1.XGParInvV1.Pinv K10 pcs)) → x ∈ T :=
  (Classical.choose_spec region).2.2.1

/-- one bound for all chart unknowns over the whole mass set -/
theorem bdd : ∃ C : ℝ, ∀ x ∈ T, ‖PZPB.Cert.res (psiX x.1 x.2)‖ ≤ C := (Classical.choose_spec region).2.2.2

/-- at most two zeros over every mass point -/
theorem two (ρ : Fin 3 → ℝ) (u1 u2 u3 : Fin 10 → ℂ) (h1 : (ρ, u1) ∈ T) (z1 : Z10 ρ u1) (h2 : (ρ, u2) ∈ T) (z2 : Z10 ρ u2) (h3 : (ρ, u3) ∈ T) (z3 : Z10 ρ u3) : u1 = u2 ∨ u1 = u3 ∨ u2 = u3 :=
  PZPB.Inv.at_most_two (PZPB.Box.pairBox (by norm_num) clean (PZPB.Inv.cont0 K10 pcs) (PZPB.Inv.inv0 K10 pcs shape)) T zeros ρ u1 u2 u3 h1 z1 h2 z2 h3 z3

/-- at most two zeros over every mass point, as a number -/
theorem count (ρ : Fin 3 → ℝ) : {u | Z10 ρ u ∧ (ρ, u) ∈ T}.ncard ≤ 2 ∧ {u | Z10 ρ u ∧ (ρ, u) ∈ T}.Finite := PZPB.Count.ncard_two (two ρ)

/-- the box itself as a record: `v`, `rr`, `s` in these intervals -/
noncomputable def d : PZFP.O96RBox.RBox := ⟨3910440 / 1073741824, 4140535 / 1073741824, 431376591 / 1073741824, 433669614 / 1073741824, 1576199659 / 1073741824, 1587033860 / 1073741824, 0, 1⟩

theorem box : PZFP.O96RBox.RB d ⊆ MRp (Mc K10 pcs) := PZFP.PairRFK0FamKit.rb_sub_MRp0 K10 pcs d (by decide +kernel)

theorem hold_prog : ProgOK (buildProg1 20 (PZPB.HoldJ0.hB (4491175) (-7069382) 24)) := progOK_of_b _ (by decide +kernel)

theorem hold_ok : PZPB.Kill.holdTest K10 K2 K2_lok wd ts6 tsY pcs parSt lamSt cenSt radN 6 (PZPB.HoldJ0.hB (4491175) (-7069382) 24) PZPB.HoldJ0.hO 390166074600620016 280462120310715 2248203620477133654538 = true := by decide +kernel

theorem hold_chk : (decide (0 ≤ (203646843365000193135 / 18446744073709551616 : ℚ)) && decide (((2248203620477133654538 : ℕ) : ℚ) / 2 ^ K2.S ≤ (203646843365000193135 / 18446744073709551616 : ℚ) * (203646843365000193135 / 18446744073709551616 : ℚ)) &&
    PZPB.Kill.chkP K10 pcs (4491175) (-7069382) 24 (274444108717 / 549755813888) (((390166074600620016 : ℕ) : ℚ) / 2 ^ K2.S + (203646843365000193135 / 18446744073709551616 : ℚ) * (((280462120310715 : ℕ) : ℚ) / 2 ^ K2.S))) = true := by decide +kernel

/-- **the hold kill for both zeros** -/
theorem hold_kill : ∀ x ∈ T, Z10 x.1 x.2 → GBC127A1.TP.TriHoldQ x :=
  PZPB.Kill.hold_box K10 K2 K10_lok K2_lok rfl rfl wd ts6 tsY pcs parSt lamSt cenSt radN hpcs pc ps lam0 hk23 0 (by norm_num) (C13P1.XGParInvV1.Pinv K10 pcs) (PZPB.Inv.inv0 K10 pcs shape)
    (PZPB.HoldJ0.hB (4491175) (-7069382) 24) PZPB.HoldJ0.hO (PZPB.HoldJ0.hwf _ _ _) (PZPB.HoldJ0.hlen _ _ _) (4491175) (-7069382) 24 (PZPB.HoldJ0.hrow _ _ _) 6 hold_prog 390166074600620016 280462120310715 2248203620477133654538 hold_ok
    (274444108717 / 549755813888) (203646843365000193135 / 18446744073709551616) hold_chk T pb.proj zeros

end PZPB.w2m0s0Pacecadaca

namespace PZPB.w2m0s0Pacecadacb

open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2
open PZPB.ChartR20J0 C13P1.XGRegionCV1 GBC127A1.TP PZFP.PairRFK0Core PZFP.PairRFK0TubePB PZPB.Double PairBoxL NKTube.DC10

theorem shape : C13P1.XGParInvV1.parShape pcs = true := by decide +kernel
theorem pc : pcs.length = 3 := by decide +kernel
theorem ps : ∀ i, parSt.getD i [] = [] := PZPB.Inv.nil_getD parSt (by decide +kernel)
theorem lam0 : lamSt = [] := rfl
theorem hk23 : pcs.length + parSt.length + lamSt.length = 23 := by decide +kernel

/-- exactly one solution `(c, w, D)` of the 20 rows in the box, over every parameter point -/
theorem clean : PZPB.Box.Tube K10 wd ts6 pcs cenSt radN 0 :=
  PZPB.Cert.tube_clean (K := K10) (wd := wd) (tsP := ts6) (tsL := tsY) (pcs := pcs) (parSt := parSt) (lamSt := lamSt) (cenSt := cenSt) (radN := radN) (body := body) (outB := outB) 0 hwf pc ps lam0
    PZPB.LinkJ0.link (fun q => tube q)

theorem region : ∃ T : Set ((Fin 3 → ℝ) × (Fin 10 → ℂ)), TubeFactsPB T (MRp (Mc K10 pcs)) ∧
    (∀ x, x ∈ T → Z10 x.1 x.2 → (psiP x.1, PZPB.Cert.res (psiX x.1 x.2)) ∈ pairSet (Mc K10 pcs) E0 O0 (PZPB.Box.ell 0 (by norm_num)) (PZPB.Box.TT K10 wd ts6 pcs cenSt radN 0 (by norm_num) (C13P1.XGParInvV1.Pinv K10 pcs))) ∧
    (∀ x : (Fin 3 → ℝ) × (Fin 10 → ℂ), x.1 ∈ MRp (Mc K10 pcs) →
      (psiP x.1, PZPB.Cert.res (psiX x.1 x.2)) ∈ pairSet (Mc K10 pcs) E0 O0 (PZPB.Box.ell 0 (by norm_num)) (PZPB.Box.TT K10 wd ts6 pcs cenSt radN 0 (by norm_num) (C13P1.XGParInvV1.Pinv K10 pcs)) → x ∈ T) ∧
    ∃ C : ℝ, ∀ x ∈ T, ‖PZPB.Cert.res (psiX x.1 x.2)‖ ≤ C :=
  PZPB.Cert.pair_region_bdd (by norm_num) clean (PZPB.Inv.cont0 K10 pcs) (PZPB.Inv.inv0 K10 pcs shape)

/-- **the tube of the pair** -/
noncomputable def T : Set ((Fin 3 → ℝ) × (Fin 10 → ℂ)) := Classical.choose region

/-- **TubeFactsPB** over the masses of the box -/
theorem pb : TubeFactsPB T (MRp (Mc K10 pcs)) := (Classical.choose_spec region).1

/-- the zeros of `T` are the pair -/
theorem zeros : ∀ x, x ∈ T → Z10 x.1 x.2 → (psiP x.1, PZPB.Cert.res (psiX x.1 x.2)) ∈ pairSet (Mc K10 pcs) E0 O0 (PZPB.Box.ell 0 (by norm_num)) (PZPB.Box.TT K10 wd ts6 pcs cenSt radN 0 (by norm_num) (C13P1.XGParInvV1.Pinv K10 pcs)) :=
  (Classical.choose_spec region).2.1

theorem mem_T : ∀ x : (Fin 3 → ℝ) × (Fin 10 → ℂ), x.1 ∈ MRp (Mc K10 pcs) → (psiP x.1, PZPB.Cert.res (psiX x.1 x.2)) ∈ pairSet (Mc K10 pcs) E0 O0 (PZPB.Box.ell 0 (by norm_num)) (PZPB.Box.TT K10 wd ts6 pcs cenSt radN 0 (by norm_num) (C13P1.XGParInvV1.Pinv K10 pcs)) → x ∈ T :=
  (Classical.choose_spec region).2.2.1

/-- one bound for all chart unknowns over the whole mass set -/
theorem bdd : ∃ C : ℝ, ∀ x ∈ T, ‖PZPB.Cert.res (psiX x.1 x.2)‖ ≤ C := (Classical.choose_spec region).2.2.2

/-- at most two zeros over every mass point -/
theorem two (ρ : Fin 3 → ℝ) (u1 u2 u3 : Fin 10 → ℂ) (h1 : (ρ, u1) ∈ T) (z1 : Z10 ρ u1) (h2 : (ρ, u2) ∈ T) (z2 : Z10 ρ u2) (h3 : (ρ, u3) ∈ T) (z3 : Z10 ρ u3) : u1 = u2 ∨ u1 = u3 ∨ u2 = u3 :=
  PZPB.Inv.at_most_two (PZPB.Box.pairBox (by norm_num) clean (PZPB.Inv.cont0 K10 pcs) (PZPB.Inv.inv0 K10 pcs shape)) T zeros ρ u1 u2 u3 h1 z1 h2 z2 h3 z3

/-- at most two zeros over every mass point, as a number -/
theorem count (ρ : Fin 3 → ℝ) : {u | Z10 ρ u ∧ (ρ, u) ∈ T}.ncard ≤ 2 ∧ {u | Z10 ρ u ∧ (ρ, u) ∈ T}.Finite := PZPB.Count.ncard_two (two ρ)

/-- the box itself as a record: `v`, `rr`, `s` in these intervals -/
noncomputable def d : PZFP.O96RBox.RBox := ⟨3910440 / 1073741824, 4140535 / 1073741824, 433669614 / 1073741824, 435962638 / 1073741824, 1576199659 / 1073741824, 1587033860 / 1073741824, 0, 1⟩

theorem box : PZFP.O96RBox.RB d ⊆ MRp (Mc K10 pcs) := PZFP.PairRFK0FamKit.rb_sub_MRp0 K10 pcs d (by decide +kernel)

theorem hold_prog : ProgOK (buildProg1 20 (PZPB.HoldJ0.hB (4481664) (-7074911) 24)) := progOK_of_b _ (by decide +kernel)

theorem hold_ok : PZPB.Kill.holdTest K10 K2 K2_lok wd ts6 tsY pcs parSt lamSt cenSt radN 6 (PZPB.HoldJ0.hB (4481664) (-7074911) 24) PZPB.HoldJ0.hO 390655838751711633 285478573364340 2392339475509519441098 = true := by decide +kernel

theorem hold_chk : (decide (0 ≤ (210073496762815477123 / 18446744073709551616 : ℚ)) && decide (((2392339475509519441098 : ℕ) : ℚ) / 2 ^ K2.S ≤ (210073496762815477123 / 18446744073709551616 : ℚ) * (210073496762815477123 / 18446744073709551616 : ℚ)) &&
    PZPB.Kill.chkP K10 pcs (4481664) (-7074911) 24 (8781764707793 / 17592186044416) (((390655838751711633 : ℕ) : ℚ) / 2 ^ K2.S + (210073496762815477123 / 18446744073709551616 : ℚ) * (((285478573364340 : ℕ) : ℚ) / 2 ^ K2.S))) = true := by decide +kernel

/-- **the hold kill for both zeros** -/
theorem hold_kill : ∀ x ∈ T, Z10 x.1 x.2 → GBC127A1.TP.TriHoldQ x :=
  PZPB.Kill.hold_box K10 K2 K10_lok K2_lok rfl rfl wd ts6 tsY pcs parSt lamSt cenSt radN hpcs pc ps lam0 hk23 0 (by norm_num) (C13P1.XGParInvV1.Pinv K10 pcs) (PZPB.Inv.inv0 K10 pcs shape)
    (PZPB.HoldJ0.hB (4481664) (-7074911) 24) PZPB.HoldJ0.hO (PZPB.HoldJ0.hwf _ _ _) (PZPB.HoldJ0.hlen _ _ _) (4481664) (-7074911) 24 (PZPB.HoldJ0.hrow _ _ _) 6 hold_prog 390655838751711633 285478573364340 2392339475509519441098 hold_ok
    (8781764707793 / 17592186044416) (210073496762815477123 / 18446744073709551616) hold_chk T pb.proj zeros

end PZPB.w2m0s0Pacecadacb

#print axioms PZPB.w2m0s0Pacecacac.pb
#print axioms PZPB.w2m0s0Pacecacac.bdd
#print axioms PZPB.w2m0s0Pacecacac.count
#print axioms PZPB.w2m0s0Pacecacac.box
#print axioms PZPB.w2m0s0Pacecacac.hold_kill
#print axioms PZPB.w2m0s0Pacecacad.pb
#print axioms PZPB.w2m0s0Pacecacad.bdd
#print axioms PZPB.w2m0s0Pacecacad.count
#print axioms PZPB.w2m0s0Pacecacad.box
#print axioms PZPB.w2m0s0Pacecacad.hold_kill
#print axioms PZPB.w2m0s0Pacecacbc.pb
#print axioms PZPB.w2m0s0Pacecacbc.bdd
#print axioms PZPB.w2m0s0Pacecacbc.count
#print axioms PZPB.w2m0s0Pacecacbc.box
#print axioms PZPB.w2m0s0Pacecacbc.hold_kill
#print axioms PZPB.w2m0s0Pacecacbd.pb
#print axioms PZPB.w2m0s0Pacecacbd.bdd
#print axioms PZPB.w2m0s0Pacecacbd.count
#print axioms PZPB.w2m0s0Pacecacbd.box
#print axioms PZPB.w2m0s0Pacecacbd.hold_kill
#print axioms PZPB.w2m0s0Pacecadaca.pb
#print axioms PZPB.w2m0s0Pacecadaca.bdd
#print axioms PZPB.w2m0s0Pacecadaca.count
#print axioms PZPB.w2m0s0Pacecadaca.box
#print axioms PZPB.w2m0s0Pacecadaca.hold_kill
#print axioms PZPB.w2m0s0Pacecadacb.pb
#print axioms PZPB.w2m0s0Pacecadacb.bdd
#print axioms PZPB.w2m0s0Pacecadacb.count
#print axioms PZPB.w2m0s0Pacecadacb.box
#print axioms PZPB.w2m0s0Pacecadacb.hold_kill

import NPRLC9.PieceC0FPMK45V1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! # NPAMMF2P.C9_PM_Fp_p0_q8800_c3_r.UD (npaMMF2 npa_kt4_emit_fconepm_v1): the ORDER-4 router tube of the PM C0F piece (slopes in s_r, rho, T; rowF2 true false) -/

namespace NPAMMF2P.C9_PM_Fp_p0_q8800_c3_r

open HA1.GK L8B.F1.Iv

noncomputable def u4pcL : List Int := [1681668808258077184, 2298467830220707107700736, 730881529445021515776]
noncomputable def u4hL : List Int := [1681668808258077186, 304708700775057590212575, 692457302808989743362]
noncomputable def u4VL : List (List Int) := [[-7017825084053, 0, 2417848988181021631447040], [0, 0, 2923546793007581233152]]
noncomputable def u4YL : List (List Int) := [[1461760921817090359296, -604460921419522484731904], [604460921419522484731904, 1461760921817090359296]]
noncomputable def u4Y1L : List (List (List Int)) := [[[0, 0], [0, 0]], [[0, 0], [0, 0]], [[0, 0], [0, 0]]]

noncomputable def D4 : HA1.GK.TM2.KDataT :=
  { k := 3, n := 1, F := fun _ => NPAL1.UT.rowF2 true false,
    pc := fun t => u4pcL.getD t 0, h := fun t => u4hL.getD t 0,
    cR := fun j => ([1461762524587294982144] : List Int).getD j 0, cI := fun j => ([-1208924935859159605182464] : List Int).getD j 0,
    V := fun a t => (u4VL.getD a []).getD t 0,
    rR := fun j => ([6044629098073145999360] : List Int).getD j 0, rI := fun j => ([6044629098073145999360] : List Int).getD j 0,
    Y := fun a c => (u4YL.getD a []).getD c 0,
    Y1 := fun t a c => ((u4Y1L.getD t []).getD a []).getD c 0 }

noncomputable def ellL : List Int := [321769990109815010129, 322559620489883788083]
noncomputable def ell : Nat → Int := fun a => ellL.getD a 0

theorem hok : HKD.P43C.ellOK4PPE D4 ell = true := by decide +kernel

noncomputable def aU : Int := 30223145490365730625

end NPAMMF2P.C9_PM_Fp_p0_q8800_c3_r

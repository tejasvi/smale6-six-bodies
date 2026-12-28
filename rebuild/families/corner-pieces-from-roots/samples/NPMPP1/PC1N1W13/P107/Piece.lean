import NPMPP1.PC1N1W13.P107.R0
import NPMPP1.PC1N1W13.P107.R1
import NPMPP1.PC1N1W13.P107.R2
import NPMPP1.PC1N1W13.P107.R3

set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false

/-! # NPMPP1.PC1N1W13.P107.Piece (npaRLMP1 npa_emit_piece_mp_v1): the MP t-base piece (KillK menus, T-affine U, lower w bound) over w [19/32, 39/64], q [22/25, 23/25], t [27/32, 7/8] -/

namespace NPMPP1.PC1N1W13.P107

open HA1.GK L8B.F1.Iv HA1.GK.TM2 HRA1.RA NPAL1.RAG NPAL1.FNR

noncomputable def TL : List KDataT := [T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, T20, T21, T22, T23, T24, T25, T26, T27, T28, T29, T30, T31, T32, T33, T34, T35, T36, T37, T38, T39, T40, T41, T42, T43, T44, T45, T46, T47, T48, T49, T50, T51, T52, T53, T54, T55, T56, T57, T58, T59, T60, T61, T62, T63, T64, T65, T66, T67, T68, T69, T70, T71, T72, T73, T74, T75, T76, T77, T78, T79, T80, T81, T82, T83, T84, T85, T86, T87, T88, T89, T90, T91, T92, T93, T94, T95, T96, T97, T98, T99, T100, T101, T102, T103, T104, T105, T106, T107, T108, T109, T110, T111, T112, T113, T114, T115, T116, T117, T118, T119]
noncomputable def tagL : List (Fin 9) := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]
noncomputable def kcL : List Nat := [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 6, 6, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]
noncomputable def T : Fin 120 → KDataT := fun i => TL.getD i.val T0
noncomputable def tag : Fin 120 → Fin 9 := fun i => tagL.getD i.val 0
noncomputable def kc : Fin 120 → Nat := fun i => kcL.getD i.val 0

theorem okAll : ∀ i : Fin 120, NPRLMP1.FNM.RecOKMP U aU cenK widK (tag i) (kc i) (T i) := fun i =>
  match i with
  | ⟨0, _⟩ => ok0
  | ⟨1, _⟩ => ok1
  | ⟨2, _⟩ => ok2
  | ⟨3, _⟩ => ok3
  | ⟨4, _⟩ => ok4
  | ⟨5, _⟩ => ok5
  | ⟨6, _⟩ => ok6
  | ⟨7, _⟩ => ok7
  | ⟨8, _⟩ => ok8
  | ⟨9, _⟩ => ok9
  | ⟨10, _⟩ => ok10
  | ⟨11, _⟩ => ok11
  | ⟨12, _⟩ => ok12
  | ⟨13, _⟩ => ok13
  | ⟨14, _⟩ => ok14
  | ⟨15, _⟩ => ok15
  | ⟨16, _⟩ => ok16
  | ⟨17, _⟩ => ok17
  | ⟨18, _⟩ => ok18
  | ⟨19, _⟩ => ok19
  | ⟨20, _⟩ => ok20
  | ⟨21, _⟩ => ok21
  | ⟨22, _⟩ => ok22
  | ⟨23, _⟩ => ok23
  | ⟨24, _⟩ => ok24
  | ⟨25, _⟩ => ok25
  | ⟨26, _⟩ => ok26
  | ⟨27, _⟩ => ok27
  | ⟨28, _⟩ => ok28
  | ⟨29, _⟩ => ok29
  | ⟨30, _⟩ => ok30
  | ⟨31, _⟩ => ok31
  | ⟨32, _⟩ => ok32
  | ⟨33, _⟩ => ok33
  | ⟨34, _⟩ => ok34
  | ⟨35, _⟩ => ok35
  | ⟨36, _⟩ => ok36
  | ⟨37, _⟩ => ok37
  | ⟨38, _⟩ => ok38
  | ⟨39, _⟩ => ok39
  | ⟨40, _⟩ => ok40
  | ⟨41, _⟩ => ok41
  | ⟨42, _⟩ => ok42
  | ⟨43, _⟩ => ok43
  | ⟨44, _⟩ => ok44
  | ⟨45, _⟩ => ok45
  | ⟨46, _⟩ => ok46
  | ⟨47, _⟩ => ok47
  | ⟨48, _⟩ => ok48
  | ⟨49, _⟩ => ok49
  | ⟨50, _⟩ => ok50
  | ⟨51, _⟩ => ok51
  | ⟨52, _⟩ => ok52
  | ⟨53, _⟩ => ok53
  | ⟨54, _⟩ => ok54
  | ⟨55, _⟩ => ok55
  | ⟨56, _⟩ => ok56
  | ⟨57, _⟩ => ok57
  | ⟨58, _⟩ => ok58
  | ⟨59, _⟩ => ok59
  | ⟨60, _⟩ => ok60
  | ⟨61, _⟩ => ok61
  | ⟨62, _⟩ => ok62
  | ⟨63, _⟩ => ok63
  | ⟨64, _⟩ => ok64
  | ⟨65, _⟩ => ok65
  | ⟨66, _⟩ => ok66
  | ⟨67, _⟩ => ok67
  | ⟨68, _⟩ => ok68
  | ⟨69, _⟩ => ok69
  | ⟨70, _⟩ => ok70
  | ⟨71, _⟩ => ok71
  | ⟨72, _⟩ => ok72
  | ⟨73, _⟩ => ok73
  | ⟨74, _⟩ => ok74
  | ⟨75, _⟩ => ok75
  | ⟨76, _⟩ => ok76
  | ⟨77, _⟩ => ok77
  | ⟨78, _⟩ => ok78
  | ⟨79, _⟩ => ok79
  | ⟨80, _⟩ => ok80
  | ⟨81, _⟩ => ok81
  | ⟨82, _⟩ => ok82
  | ⟨83, _⟩ => ok83
  | ⟨84, _⟩ => ok84
  | ⟨85, _⟩ => ok85
  | ⟨86, _⟩ => ok86
  | ⟨87, _⟩ => ok87
  | ⟨88, _⟩ => ok88
  | ⟨89, _⟩ => ok89
  | ⟨90, _⟩ => ok90
  | ⟨91, _⟩ => ok91
  | ⟨92, _⟩ => ok92
  | ⟨93, _⟩ => ok93
  | ⟨94, _⟩ => ok94
  | ⟨95, _⟩ => ok95
  | ⟨96, _⟩ => ok96
  | ⟨97, _⟩ => ok97
  | ⟨98, _⟩ => ok98
  | ⟨99, _⟩ => ok99
  | ⟨100, _⟩ => ok100
  | ⟨101, _⟩ => ok101
  | ⟨102, _⟩ => ok102
  | ⟨103, _⟩ => ok103
  | ⟨104, _⟩ => ok104
  | ⟨105, _⟩ => ok105
  | ⟨106, _⟩ => ok106
  | ⟨107, _⟩ => ok107
  | ⟨108, _⟩ => ok108
  | ⟨109, _⟩ => ok109
  | ⟨110, _⟩ => ok110
  | ⟨111, _⟩ => ok111
  | ⟨112, _⟩ => ok112
  | ⟨113, _⟩ => ok113
  | ⟨114, _⟩ => ok114
  | ⟨115, _⟩ => ok115
  | ⟨116, _⟩ => ok116
  | ⟨117, _⟩ => ok117
  | ⟨118, _⟩ => ok118
  | ⟨119, _⟩ => ok119
  | ⟨n + 120, h⟩ => absurd h (by omega)

noncomputable def check (i j : Nat) : Bool :=
  pairOK (TL.getD i T0).toKDataA (TL.getD j T0).toKDataA (decide (tagL.getD i 0 = tagL.getD j 0))
      (NPRLMP1.FNM.commMP (tagL.getD i 0) (tagL.getD j 0)) 7 GBC146C1.NPAK.sgC ||
    magPair (NPRLMP1.FNM.tieMP 1 19 (tagL.getD i 0) (tagL.getD j 0)) (TL.getD i T0).toKDataA (TL.getD j T0).toKDataA ||
    addPair (NPRLMP1.FNM.tieAMP 922176503091695480707940079 (tagL.getD i 0) (tagL.getD j 0)) (TL.getD i T0).toKDataA (TL.getD j T0).toKDataA

theorem pairsOK : pairsB 120 check = true := by decide +kernel

/-- **the piece** (S form, PieceC (LeadCoreS 1)) -/
noncomputable def piece :=
  NPRLMP1.FNM.pieceMP5kT (19 / 32 : ℚ) (39 / 64 : ℚ) (22 / 25 : ℚ) (23 / 25 : ℚ) (27 / 32 : ℚ) (7 / 8 : ℚ) (by decide +kernel) cenK widK (by decide +kernel)
    U (by decide +kernel) U_ok (by decide +kernel) rfl rfl aU (by decide) rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 1 19 (by decide)
    (by decide +kernel) 922176503091695480707940079 (by decide +kernel) 120 tag kc T okAll (pairs_of_pairsB 120 check pairsOK) (by norm_num)

end NPMPP1.PC1N1W13.P107

#print axioms NPMPP1.PC1N1W13.P107.piece

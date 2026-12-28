import NPAMMF1.CFmW0.P000.R0
import NPAMMF1.CFmW0.P000.R1
import NPAMMF1.CFmW0.P000.R2
import NPAMMF1.CFmW0.P000.R3
import NPAMMF1.CFmW0.P000.R4

set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false

/-! # NPAMMF1.CFmW0.P000.Piece (npaMMF1 npa_emit_fmcomplete_v2): the complete MM far (batch FP) piece over the PFa (b) table, w [0, 3/8], q [21/25, 109/125], t [31/50, 33/50] -/

namespace NPAMMF1.CFmW0.P000

open HA1.GK L8B.F1.Iv HA1.GK.TM2 HRA1.RA NPAL1.RAG NPAMMF1.FFM

def TL : List KDataT := [T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, T20, T21, T22, T23, T24, T25, T26, T27, T28, T29, T30, T31, T32, T33, T34, T35, T36, T37, T38, T39, T40, T41, T42, T43, T44, T45, T46, T47, T48, T49, T50, T51, T52, T53, T54, T55, T56, T57, T58, T59, T60, T61, T62, T63, T64, T65, T66, T67, T68, T69, T70, T71, T72, T73, T74, T75, T76, T77, T78, T79, T80, T81, T82, T83, T84, T85, T86, T87, T88, T89, T90, T91, T92, T93, T94, T95, T96, T97, T98, T99, T100, T101, T102, T103, T104, T105, T106, T107, T108, T109, T110, T111, T112, T113, T114, T115, T116, T117, T118, T119]
def tagL : List (Fin 10) := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7]
def kcL : List Nat := [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 11, 11]
def T : Fin 120 → KDataT := fun i => TL.getD i.val T0
def tag : Fin 120 → Fin 10 := fun i => tagL.getD i.val 0
def kc : Fin 120 → Nat := fun i => kcL.getD i.val 0

theorem okAll : ∀ i : Fin 120, RecOKFMT2 U aU cenK widK (tag i) (kc i) (T i) := fun i =>
  match i with
  | ⟨0, _⟩ => RecOKFMT2_of_V1 (a := 0) (kc := 6) (D := T0) ⟨by decide, by decide⟩ ok0
  | ⟨1, _⟩ => RecOKFMT2_of_V1 (a := 0) (kc := 6) (D := T1) ⟨by decide, by decide⟩ ok1
  | ⟨2, _⟩ => RecOKFMT2_of_V1 (a := 0) (kc := 6) (D := T2) ⟨by decide, by decide⟩ ok2
  | ⟨3, _⟩ => RecOKFMT2_of_V1 (a := 0) (kc := 6) (D := T3) ⟨by decide, by decide⟩ ok3
  | ⟨4, _⟩ => RecOKFMT2_of_V1 (a := 0) (kc := 6) (D := T4) ⟨by decide, by decide⟩ ok4
  | ⟨5, _⟩ => RecOKFMT2_of_V1 (a := 0) (kc := 6) (D := T5) ⟨by decide, by decide⟩ ok5
  | ⟨6, _⟩ => RecOKFMT2_of_V1 (a := 0) (kc := 6) (D := T6) ⟨by decide, by decide⟩ ok6
  | ⟨7, _⟩ => RecOKFMT2_of_V1 (a := 0) (kc := 6) (D := T7) ⟨by decide, by decide⟩ ok7
  | ⟨8, _⟩ => RecOKFMT2_of_V1 (a := 0) (kc := 6) (D := T8) ⟨by decide, by decide⟩ ok8
  | ⟨9, _⟩ => RecOKFMT2_of_V1 (a := 0) (kc := 6) (D := T9) ⟨by decide, by decide⟩ ok9
  | ⟨10, _⟩ => RecOKFMT2_of_V1 (a := 0) (kc := 6) (D := T10) ⟨by decide, by decide⟩ ok10
  | ⟨11, _⟩ => RecOKFMT2_of_V1 (a := 0) (kc := 6) (D := T11) ⟨by decide, by decide⟩ ok11
  | ⟨12, _⟩ => RecOKFMT2_of_V1 (a := 1) (kc := 6) (D := T12) ⟨by decide, by decide⟩ ok12
  | ⟨13, _⟩ => RecOKFMT2_of_V1 (a := 1) (kc := 6) (D := T13) ⟨by decide, by decide⟩ ok13
  | ⟨14, _⟩ => RecOKFMT2_of_V1 (a := 1) (kc := 6) (D := T14) ⟨by decide, by decide⟩ ok14
  | ⟨15, _⟩ => RecOKFMT2_of_V1 (a := 1) (kc := 6) (D := T15) ⟨by decide, by decide⟩ ok15
  | ⟨16, _⟩ => RecOKFMT2_of_V1 (a := 1) (kc := 6) (D := T16) ⟨by decide, by decide⟩ ok16
  | ⟨17, _⟩ => RecOKFMT2_of_V1 (a := 1) (kc := 6) (D := T17) ⟨by decide, by decide⟩ ok17
  | ⟨18, _⟩ => RecOKFMT2_of_V1 (a := 1) (kc := 6) (D := T18) ⟨by decide, by decide⟩ ok18
  | ⟨19, _⟩ => RecOKFMT2_of_V1 (a := 1) (kc := 6) (D := T19) ⟨by decide, by decide⟩ ok19
  | ⟨20, _⟩ => RecOKFMT2_of_V1 (a := 1) (kc := 6) (D := T20) ⟨by decide, by decide⟩ ok20
  | ⟨21, _⟩ => RecOKFMT2_of_V1 (a := 1) (kc := 6) (D := T21) ⟨by decide, by decide⟩ ok21
  | ⟨22, _⟩ => RecOKFMT2_of_V1 (a := 1) (kc := 6) (D := T22) ⟨by decide, by decide⟩ ok22
  | ⟨23, _⟩ => RecOKFMT2_of_V1 (a := 1) (kc := 6) (D := T23) ⟨by decide, by decide⟩ ok23
  | ⟨24, _⟩ => RecOKFMT2_of_V1 (a := 2) (kc := 4) (D := T24) ⟨by decide, by decide⟩ ok24
  | ⟨25, _⟩ => RecOKFMT2_of_V1 (a := 2) (kc := 4) (D := T25) ⟨by decide, by decide⟩ ok25
  | ⟨26, _⟩ => RecOKFMT2_of_V1 (a := 2) (kc := 4) (D := T26) ⟨by decide, by decide⟩ ok26
  | ⟨27, _⟩ => RecOKFMT2_of_V1 (a := 2) (kc := 4) (D := T27) ⟨by decide, by decide⟩ ok27
  | ⟨28, _⟩ => RecOKFMT2_of_V1 (a := 2) (kc := 4) (D := T28) ⟨by decide, by decide⟩ ok28
  | ⟨29, _⟩ => RecOKFMT2_of_V1 (a := 2) (kc := 4) (D := T29) ⟨by decide, by decide⟩ ok29
  | ⟨30, _⟩ => RecOKFMT2_of_V1 (a := 2) (kc := 4) (D := T30) ⟨by decide, by decide⟩ ok30
  | ⟨31, _⟩ => RecOKFMT2_of_V1 (a := 2) (kc := 4) (D := T31) ⟨by decide, by decide⟩ ok31
  | ⟨32, _⟩ => RecOKFMT2_of_V1 (a := 2) (kc := 4) (D := T32) ⟨by decide, by decide⟩ ok32
  | ⟨33, _⟩ => RecOKFMT2_of_V1 (a := 2) (kc := 4) (D := T33) ⟨by decide, by decide⟩ ok33
  | ⟨34, _⟩ => RecOKFMT2_of_V1 (a := 2) (kc := 4) (D := T34) ⟨by decide, by decide⟩ ok34
  | ⟨35, _⟩ => RecOKFMT2_of_V1 (a := 2) (kc := 4) (D := T35) ⟨by decide, by decide⟩ ok35
  | ⟨36, _⟩ => RecOKFMT2_of_V1 (a := 3) (kc := 4) (D := T36) ⟨by decide, by decide⟩ ok36
  | ⟨37, _⟩ => RecOKFMT2_of_V1 (a := 3) (kc := 4) (D := T37) ⟨by decide, by decide⟩ ok37
  | ⟨38, _⟩ => RecOKFMT2_of_V1 (a := 3) (kc := 4) (D := T38) ⟨by decide, by decide⟩ ok38
  | ⟨39, _⟩ => RecOKFMT2_of_V1 (a := 3) (kc := 4) (D := T39) ⟨by decide, by decide⟩ ok39
  | ⟨40, _⟩ => RecOKFMT2_of_V1 (a := 3) (kc := 4) (D := T40) ⟨by decide, by decide⟩ ok40
  | ⟨41, _⟩ => RecOKFMT2_of_V1 (a := 3) (kc := 4) (D := T41) ⟨by decide, by decide⟩ ok41
  | ⟨42, _⟩ => RecOKFMT2_of_V1 (a := 3) (kc := 4) (D := T42) ⟨by decide, by decide⟩ ok42
  | ⟨43, _⟩ => RecOKFMT2_of_V1 (a := 3) (kc := 4) (D := T43) ⟨by decide, by decide⟩ ok43
  | ⟨44, _⟩ => RecOKFMT2_of_V1 (a := 3) (kc := 4) (D := T44) ⟨by decide, by decide⟩ ok44
  | ⟨45, _⟩ => RecOKFMT2_of_V1 (a := 3) (kc := 4) (D := T45) ⟨by decide, by decide⟩ ok45
  | ⟨46, _⟩ => RecOKFMT2_of_V1 (a := 3) (kc := 4) (D := T46) ⟨by decide, by decide⟩ ok46
  | ⟨47, _⟩ => RecOKFMT2_of_V1 (a := 3) (kc := 4) (D := T47) ⟨by decide, by decide⟩ ok47
  | ⟨48, _⟩ => RecOKFMT2_of_V1 (a := 4) (kc := 6) (D := T48) ⟨by decide, by decide⟩ ok48
  | ⟨49, _⟩ => RecOKFMT2_of_V1 (a := 4) (kc := 6) (D := T49) ⟨by decide, by decide⟩ ok49
  | ⟨50, _⟩ => RecOKFMT2_of_V1 (a := 4) (kc := 6) (D := T50) ⟨by decide, by decide⟩ ok50
  | ⟨51, _⟩ => RecOKFMT2_of_V1 (a := 4) (kc := 6) (D := T51) ⟨by decide, by decide⟩ ok51
  | ⟨52, _⟩ => RecOKFMT2_of_V1 (a := 4) (kc := 6) (D := T52) ⟨by decide, by decide⟩ ok52
  | ⟨53, _⟩ => RecOKFMT2_of_V1 (a := 4) (kc := 6) (D := T53) ⟨by decide, by decide⟩ ok53
  | ⟨54, _⟩ => RecOKFMT2_of_V1 (a := 4) (kc := 6) (D := T54) ⟨by decide, by decide⟩ ok54
  | ⟨55, _⟩ => RecOKFMT2_of_V1 (a := 4) (kc := 6) (D := T55) ⟨by decide, by decide⟩ ok55
  | ⟨56, _⟩ => RecOKFMT2_of_V1 (a := 4) (kc := 6) (D := T56) ⟨by decide, by decide⟩ ok56
  | ⟨57, _⟩ => RecOKFMT2_of_V1 (a := 4) (kc := 6) (D := T57) ⟨by decide, by decide⟩ ok57
  | ⟨58, _⟩ => RecOKFMT2_of_V1 (a := 4) (kc := 6) (D := T58) ⟨by decide, by decide⟩ ok58
  | ⟨59, _⟩ => RecOKFMT2_of_V1 (a := 4) (kc := 6) (D := T59) ⟨by decide, by decide⟩ ok59
  | ⟨60, _⟩ => RecOKFMT2_of_V1 (a := 4) (kc := 6) (D := T60) ⟨by decide, by decide⟩ ok60
  | ⟨61, _⟩ => RecOKFMT2_of_V1 (a := 4) (kc := 6) (D := T61) ⟨by decide, by decide⟩ ok61
  | ⟨62, _⟩ => RecOKFMT2_of_V1 (a := 4) (kc := 6) (D := T62) ⟨by decide, by decide⟩ ok62
  | ⟨63, _⟩ => RecOKFMT2_of_V1 (a := 4) (kc := 6) (D := T63) ⟨by decide, by decide⟩ ok63
  | ⟨64, _⟩ => RecOKFMT2_of_V1 (a := 4) (kc := 6) (D := T64) ⟨by decide, by decide⟩ ok64
  | ⟨65, _⟩ => RecOKFMT2_of_V1 (a := 4) (kc := 6) (D := T65) ⟨by decide, by decide⟩ ok65
  | ⟨66, _⟩ => RecOKFMT2_of_V1 (a := 4) (kc := 6) (D := T66) ⟨by decide, by decide⟩ ok66
  | ⟨67, _⟩ => RecOKFMT2_of_V1 (a := 4) (kc := 6) (D := T67) ⟨by decide, by decide⟩ ok67
  | ⟨68, _⟩ => RecOKFMT2_of_V1 (a := 4) (kc := 6) (D := T68) ⟨by decide, by decide⟩ ok68
  | ⟨69, _⟩ => RecOKFMT2_of_V1 (a := 4) (kc := 6) (D := T69) ⟨by decide, by decide⟩ ok69
  | ⟨70, _⟩ => RecOKFMT2_of_V1 (a := 4) (kc := 6) (D := T70) ⟨by decide, by decide⟩ ok70
  | ⟨71, _⟩ => RecOKFMT2_of_V1 (a := 4) (kc := 6) (D := T71) ⟨by decide, by decide⟩ ok71
  | ⟨72, _⟩ => RecOKFMT2_of_V1 (a := 4) (kc := 6) (D := T72) ⟨by decide, by decide⟩ ok72
  | ⟨73, _⟩ => RecOKFMT2_of_V1 (a := 4) (kc := 6) (D := T73) ⟨by decide, by decide⟩ ok73
  | ⟨74, _⟩ => RecOKFMT2_of_V1 (a := 4) (kc := 6) (D := T74) ⟨by decide, by decide⟩ ok74
  | ⟨75, _⟩ => RecOKFMT2_of_V1 (a := 4) (kc := 6) (D := T75) ⟨by decide, by decide⟩ ok75
  | ⟨76, _⟩ => RecOKFMT2_of_V1 (a := 4) (kc := 6) (D := T76) ⟨by decide, by decide⟩ ok76
  | ⟨77, _⟩ => RecOKFMT2_of_V1 (a := 4) (kc := 6) (D := T77) ⟨by decide, by decide⟩ ok77
  | ⟨78, _⟩ => RecOKFMT2_of_V1 (a := 4) (kc := 6) (D := T78) ⟨by decide, by decide⟩ ok78
  | ⟨79, _⟩ => RecOKFMT2_of_V1 (a := 4) (kc := 6) (D := T79) ⟨by decide, by decide⟩ ok79
  | ⟨80, _⟩ => RecOKFMT2_of_V1 (a := 4) (kc := 6) (D := T80) ⟨by decide, by decide⟩ ok80
  | ⟨81, _⟩ => RecOKFMT2_of_V1 (a := 4) (kc := 6) (D := T81) ⟨by decide, by decide⟩ ok81
  | ⟨82, _⟩ => RecOKFMT2_of_V1 (a := 4) (kc := 6) (D := T82) ⟨by decide, by decide⟩ ok82
  | ⟨83, _⟩ => RecOKFMT2_of_V1 (a := 4) (kc := 6) (D := T83) ⟨by decide, by decide⟩ ok83
  | ⟨84, _⟩ => RecOKFMT2_of_V1 (a := 5) (kc := 6) (D := T84) ⟨by decide, by decide⟩ ok84
  | ⟨85, _⟩ => RecOKFMT2_of_V1 (a := 5) (kc := 6) (D := T85) ⟨by decide, by decide⟩ ok85
  | ⟨86, _⟩ => RecOKFMT2_of_V1 (a := 5) (kc := 6) (D := T86) ⟨by decide, by decide⟩ ok86
  | ⟨87, _⟩ => RecOKFMT2_of_V1 (a := 5) (kc := 6) (D := T87) ⟨by decide, by decide⟩ ok87
  | ⟨88, _⟩ => RecOKFMT2_of_V1 (a := 5) (kc := 6) (D := T88) ⟨by decide, by decide⟩ ok88
  | ⟨89, _⟩ => RecOKFMT2_of_V1 (a := 5) (kc := 6) (D := T89) ⟨by decide, by decide⟩ ok89
  | ⟨90, _⟩ => RecOKFMT2_of_V1 (a := 5) (kc := 6) (D := T90) ⟨by decide, by decide⟩ ok90
  | ⟨91, _⟩ => RecOKFMT2_of_V1 (a := 5) (kc := 6) (D := T91) ⟨by decide, by decide⟩ ok91
  | ⟨92, _⟩ => RecOKFMT2_of_V1 (a := 5) (kc := 6) (D := T92) ⟨by decide, by decide⟩ ok92
  | ⟨93, _⟩ => RecOKFMT2_of_V1 (a := 5) (kc := 6) (D := T93) ⟨by decide, by decide⟩ ok93
  | ⟨94, _⟩ => RecOKFMT2_of_V1 (a := 5) (kc := 6) (D := T94) ⟨by decide, by decide⟩ ok94
  | ⟨95, _⟩ => RecOKFMT2_of_V1 (a := 5) (kc := 6) (D := T95) ⟨by decide, by decide⟩ ok95
  | ⟨96, _⟩ => RecOKFMT2_of_V1 (a := 8) (kc := 4) (D := T96) ⟨by decide, by decide⟩ ok96
  | ⟨97, _⟩ => RecOKFMT2_of_V1 (a := 8) (kc := 4) (D := T97) ⟨by decide, by decide⟩ ok97
  | ⟨98, _⟩ => RecOKFMT2_of_V1 (a := 8) (kc := 4) (D := T98) ⟨by decide, by decide⟩ ok98
  | ⟨99, _⟩ => RecOKFMT2_of_V1 (a := 8) (kc := 4) (D := T99) ⟨by decide, by decide⟩ ok99
  | ⟨100, _⟩ => RecOKFMT2_of_V1 (a := 8) (kc := 4) (D := T100) ⟨by decide, by decide⟩ ok100
  | ⟨101, _⟩ => RecOKFMT2_of_V1 (a := 8) (kc := 4) (D := T101) ⟨by decide, by decide⟩ ok101
  | ⟨102, _⟩ => RecOKFMT2_of_V1 (a := 9) (kc := 4) (D := T102) ⟨by decide, by decide⟩ ok102
  | ⟨103, _⟩ => RecOKFMT2_of_V1 (a := 9) (kc := 4) (D := T103) ⟨by decide, by decide⟩ ok103
  | ⟨104, _⟩ => RecOKFMT2_of_V1 (a := 9) (kc := 4) (D := T104) ⟨by decide, by decide⟩ ok104
  | ⟨105, _⟩ => RecOKFMT2_of_V1 (a := 9) (kc := 4) (D := T105) ⟨by decide, by decide⟩ ok105
  | ⟨106, _⟩ => RecOKFMT2_of_V1 (a := 9) (kc := 4) (D := T106) ⟨by decide, by decide⟩ ok106
  | ⟨107, _⟩ => RecOKFMT2_of_V1 (a := 9) (kc := 4) (D := T107) ⟨by decide, by decide⟩ ok107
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

def check (i j : Nat) : Bool :=
  pairOK (TL.getD i T0).toKDataA (TL.getD j T0).toKDataA (decide (tagL.getD i 0 = tagL.getD j 0))
      (commF (tagL.getD i 0) (tagL.getD j 0)) 7 GBC146C1.NPAK.sgC ||
    magPair (tieF 1 23392 (tagL.getD i 0) (tagL.getD j 0)) (TL.getD i T0).toKDataA (TL.getD j T0).toKDataA ||
    addPair (tieAF 1617545913647743839363387378902 10576849706448383802524897626045516274 885109636261489267345998125478051196034 1323031245590040381917424809773081 (tagL.getD i 0) (tagL.getD j 0)) (TL.getD i T0).toKDataA (TL.getD j T0).toKDataA

theorem pairsOK : NPAMM1.FNR.pairsB 120 check = true := by decide +kernel

/-- **the piece** -/
noncomputable def piece : RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1) :=
  pieceFM5kT2 (0 : ℚ) (3 / 8 : ℚ) (21 / 25 : ℚ) (109 / 125 : ℚ) (31 / 50 : ℚ) (33 / 50 : ℚ) (by decide +kernel) cenK widK (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    U (by decide +kernel) U_ok (by decide +kernel) rfl rfl aU (by decide) rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 1 23392 (by decide)
    (by decide +kernel) 1617545913647743839363387378902 10576849706448383802524897626045516274 885109636261489267345998125478051196034 1323031245590040381917424809773081 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    120 tag kc T okAll (NPAMM1.FNR.pairs_of_pairsB 120 check pairsOK) (by norm_num)

end NPAMMF1.CFmW0.P000

#print axioms NPAMMF1.CFmW0.P000.piece

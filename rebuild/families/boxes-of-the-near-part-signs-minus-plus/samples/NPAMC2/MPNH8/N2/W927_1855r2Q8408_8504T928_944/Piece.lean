import NPRLMP1.KeyMPN3LV1
import NPRLMP1.PieceNRM5M3LV1
import NPAMC2.MPNH8.N2.W927_1855r2Q8408_8504T928_944.UD
import NPAMC2.MPNH8.N2.W927_1855r2Q8408_8504T928_944.L0
import NPAMC2.MPNH8.N2.W927_1855r2Q8408_8504T928_944.L1
import NPAMC2.MPNH8.N2.W927_1855r2Q8408_8504T928_944.L2
import NPAMC2.MPNH8.N2.W927_1855r2Q8408_8504T928_944.L3
import NPAMC2.MPNH8.N2.W927_1855r2Q8408_8504T928_944.L4
import NPAMC2.MPNH8.N2.W927_1855r2Q8408_8504T928_944.L5
import NPAMC2.MPNH8.N2.W927_1855r2Q8408_8504T928_944.L6
import NPAMC2.MPNH8.N2.W927_1855r2Q8408_8504T928_944.L7
import NPAMC2.MPNH8.N2.W927_1855r2Q8408_8504T928_944.L8
import NPAMC2.MPNH8.N2.W927_1855r2Q8408_8504T928_944.L9

set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! # NPAMC2.MPNH8.N2.W927_1855r2Q8408_8504T928_944.Piece (npaRL1 npa_light_v3): the MP N piece from light records over w [927/1024, 1855/2048], q [1051/1250, 1063/1250], t [29/32, 59/64] -/

namespace NPAMC2.MPNH8.N2.W927_1855r2Q8408_8504T928_944

open HA1.GK CHTail.GK CHTail.LC L8B.F1.Iv HA1.GK.TM2 HRA1.RA NPAL1.RAG NPAL1.FNR
open KT4B (toCE toD)
open NPASUB NPASUB.SC

noncomputable section

noncomputable def RcL : List KT4X.CRec := [r000, r001, r002, r003, r004, r005, r006, r007, r008, r009, r010, r011, r012, r013, r014, r015, r016, r017, r018, r019, r020, r021, r022, r023, r024, r025, r026, r027, r028, r029, r030, r031, r032, r033, r034, r035, r036, r037, r038, r039, r040, r041, r042, r043, r044, r045, r046, r047, r048, r049, r050, r051, r052, r053, r054, r055, r056, r057, r058, r059, r060, r061, r062, r063, r064, r065, r066, r067, r068, r069, r070, r071, r072, r073, r074, r075, r076, r077, r078, r079, r080, r081, r082, r083, r084, r085, r086, r087, r088, r089, r090, r091, r092, r093, r094, r095, r096, r097, r098, r099, r100, r101, r102, r103, r104, r105, r106, r107, r108, r109, r110, r111, r112, r113, r114, r115, r116, r117, r118, r119]
noncomputable def tagL : List (Fin 9) := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]
noncomputable def kcL : List Nat := [2, 3, 3, 2, 3, 2, 2, 3, 2, 2, 3, 3, 3, 2, 2, 3, 3, 2, 2, 3, 3, 2, 2, 3, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 6, 3, 2, 3, 2, 2, 3, 2, 3, 6, 2, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 3, 2, 3, 6, 3, 6, 3, 2, 3, 2, 2, 3, 3, 2, 3, 3, 3, 3, 3, 2, 3, 2, 2, 3, 3, 2, 2, 3, 3, 2, 3, 2, 2, 3, 3, 2, 2, 3, 3, 2, 2, 3, 2, 3, 3, 2, 2, 3]
noncomputable def onL : List (List Bool) := [[false, false, true, false, false, false, true], [false, false, false, false, true, false, true], [false, false, false, false, true, false, true], [false, false, false, false, true, false, true], [false, false, false, false, true, false, true], [false, false, false, false, true, false, true], [false, false, false, false, true, false, true], [false, false, false, false, true, false, true], [false, false, false, false, true, false, true]]
noncomputable def rec (i : Fin 120) : KT4L.Rec := KT4X.ofC (RcL.getD i.val r000)
noncomputable def rcF (i : Fin 120) : Nat := KT4X.rcC (RcL.getD i.val r000)
noncomputable def tag (i : Fin 120) : Fin 9 := tagL.getD i.val 0
noncomputable def kcN (i : Fin 120) : Nat := kcL.getD i.val 0
noncomputable def phL (a : Fin 9) : KT4L.LE := match a with
  | ⟨0, _⟩ => ph0
  | ⟨1, _⟩ => ph1
  | ⟨2, _⟩ => ph2
  | ⟨3, _⟩ => ph3
  | ⟨4, _⟩ => ph4
  | ⟨5, _⟩ => ph5
  | ⟨6, _⟩ => ph6
  | ⟨7, _⟩ => ph7
  | ⟨8, _⟩ => ph8
  | ⟨n + 9, h⟩ => absurd h (by omega)
noncomputable def es (i : Fin 120) : List KT4L.LE := [KT4X.kill (NPRLMP1.KeyMPN3LV1.KL (tag i)) (kcN i), phL (tag i)]
noncomputable def on (a : Fin 9) : Nat → Bool := fun c => (onL.getD a.val []).getD c false
noncomputable def T (i : Fin 120) : KDataT := twin (toD (NPRLMP1.KeyMPN3LV1.KL (tag i)) (rec i))
noncomputable def Qs (i : Fin 120) : Nat → CE := QsC (toD (NPRLMP1.KeyMPN3LV1.KL (tag i)) (rec i))
noncomputable def cenT (i : Fin 120) : Nat → Int := (toD (NPRLMP1.KeyMPN3LV1.KL (tag i)) (rec i)).pc
noncomputable def widT (i : Fin 120) : Nat → Int := (toD (NPRLMP1.KeyMPN3LV1.KL (tag i)) (rec i)).h
noncomputable def kc (i : Fin 120) : NPRL1.CUT.KTree := NPRL1.CUT.KTree.leaf (kcN i)
noncomputable def R (i : Fin 120) : NPTL1.PT2.RectZ := NPRL1.LGT.rectOf (on (tag i)) (rcF i)

theorem facts : ∀ i : Fin 120, KT4Y.FactsA (NPRLMP1.KeyMPN3LV1.KL (tag i)) (rec i) (es i) (rcF i) := fun i => match i with
  | ⟨0, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok0 ok000
  | ⟨1, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok0 ok001
  | ⟨2, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok0 ok002
  | ⟨3, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok0 ok003
  | ⟨4, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok0 ok004
  | ⟨5, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok0 ok005
  | ⟨6, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok0 ok006
  | ⟨7, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok0 ok007
  | ⟨8, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok0 ok008
  | ⟨9, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok0 ok009
  | ⟨10, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok0 ok010
  | ⟨11, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok0 ok011
  | ⟨12, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok1 ok012
  | ⟨13, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok1 ok013
  | ⟨14, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok1 ok014
  | ⟨15, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok1 ok015
  | ⟨16, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok1 ok016
  | ⟨17, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok1 ok017
  | ⟨18, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok1 ok018
  | ⟨19, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok1 ok019
  | ⟨20, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok1 ok020
  | ⟨21, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok1 ok021
  | ⟨22, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok1 ok022
  | ⟨23, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok1 ok023
  | ⟨24, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok1 ok024
  | ⟨25, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok1 ok025
  | ⟨26, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok1 ok026
  | ⟨27, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok1 ok027
  | ⟨28, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok1 ok028
  | ⟨29, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok1 ok029
  | ⟨30, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok1 ok030
  | ⟨31, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok1 ok031
  | ⟨32, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok1 ok032
  | ⟨33, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok1 ok033
  | ⟨34, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok1 ok034
  | ⟨35, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok1 ok035
  | ⟨36, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok1 ok036
  | ⟨37, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok1 ok037
  | ⟨38, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok1 ok038
  | ⟨39, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok1 ok039
  | ⟨40, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok1 ok040
  | ⟨41, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok1 ok041
  | ⟨42, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok1 ok042
  | ⟨43, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok1 ok043
  | ⟨44, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok1 ok044
  | ⟨45, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok1 ok045
  | ⟨46, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok1 ok046
  | ⟨47, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok1 ok047
  | ⟨48, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok2 ok048
  | ⟨49, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok2 ok049
  | ⟨50, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok2 ok050
  | ⟨51, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok2 ok051
  | ⟨52, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok2 ok052
  | ⟨53, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok2 ok053
  | ⟨54, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok3 ok054
  | ⟨55, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok3 ok055
  | ⟨56, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok3 ok056
  | ⟨57, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok3 ok057
  | ⟨58, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok3 ok058
  | ⟨59, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok3 ok059
  | ⟨60, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok4 ok060
  | ⟨61, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok4 ok061
  | ⟨62, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok4 ok062
  | ⟨63, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok4 ok063
  | ⟨64, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok4 ok064
  | ⟨65, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok4 ok065
  | ⟨66, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok5 ok066
  | ⟨67, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok5 ok067
  | ⟨68, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok5 ok068
  | ⟨69, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok5 ok069
  | ⟨70, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok5 ok070
  | ⟨71, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok5 ok071
  | ⟨72, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok6 ok072
  | ⟨73, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok6 ok073
  | ⟨74, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok6 ok074
  | ⟨75, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok6 ok075
  | ⟨76, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok6 ok076
  | ⟨77, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok6 ok077
  | ⟨78, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok6 ok078
  | ⟨79, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok6 ok079
  | ⟨80, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok6 ok080
  | ⟨81, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok6 ok081
  | ⟨82, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok6 ok082
  | ⟨83, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok6 ok083
  | ⟨84, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok7 ok084
  | ⟨85, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok7 ok085
  | ⟨86, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok7 ok086
  | ⟨87, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok7 ok087
  | ⟨88, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok7 ok088
  | ⟨89, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok7 ok089
  | ⟨90, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok7 ok090
  | ⟨91, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok7 ok091
  | ⟨92, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok7 ok092
  | ⟨93, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok7 ok093
  | ⟨94, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok7 ok094
  | ⟨95, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok7 ok095
  | ⟨96, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok8 ok096
  | ⟨97, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok8 ok097
  | ⟨98, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok8 ok098
  | ⟨99, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok8 ok099
  | ⟨100, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok8 ok100
  | ⟨101, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok8 ok101
  | ⟨102, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok8 ok102
  | ⟨103, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok8 ok103
  | ⟨104, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok8 ok104
  | ⟨105, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok8 ok105
  | ⟨106, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok8 ok106
  | ⟨107, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok8 ok107
  | ⟨108, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok8 ok108
  | ⟨109, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok8 ok109
  | ⟨110, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok8 ok110
  | ⟨111, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok8 ok111
  | ⟨112, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok8 ok112
  | ⟨113, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok8 ok113
  | ⟨114, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok8 ok114
  | ⟨115, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok8 ok115
  | ⟨116, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok8 ok116
  | ⟨117, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok8 ok117
  | ⟨118, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok8 ok118
  | ⟨119, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok8 ok119
  | ⟨n + 120, h⟩ => absurd h (by omega)

theorem kcLt : ∀ i : Fin 120, kcN i < NPRLMP1.KeyMPN3LV1.nk (tag i) := by decide +kernel

theorem phEq0 : toCE (phL ⟨0, by decide⟩) = NPAL1.FUV.ePhGM (NPRLMP1.FU4.eMM4 ⟨0, by decide⟩) (NPRLMP1.FU4.eWM4 ⟨0, by decide⟩) (NPRLMP1.FU4.eCWM4 D4.toKDataA cs ⟨0, by decide⟩) aU :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)
theorem phEq1 : toCE (phL ⟨1, by decide⟩) = NPAL1.FUV.ePhGM (NPRLMP1.FU4.eMM4 ⟨1, by decide⟩) (NPRLMP1.FU4.eWM4 ⟨1, by decide⟩) (NPRLMP1.FU4.eCWM4 D4.toKDataA cs ⟨1, by decide⟩) aU :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)
theorem phEq2 : toCE (phL ⟨2, by decide⟩) = NPAL1.FUV.ePhGM (NPRLMP1.FU4.eMM4 ⟨2, by decide⟩) (NPRLMP1.FU4.eWM4 ⟨2, by decide⟩) (NPRLMP1.FU4.eCWM4 D4.toKDataA cs ⟨2, by decide⟩) aU :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)
theorem phEq3 : toCE (phL ⟨3, by decide⟩) = NPAL1.FUV.ePhGM (NPRLMP1.FU4.eMM4 ⟨3, by decide⟩) (NPRLMP1.FU4.eWM4 ⟨3, by decide⟩) (NPRLMP1.FU4.eCWM4 D4.toKDataA cs ⟨3, by decide⟩) aU :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)
theorem phEq4 : toCE (phL ⟨4, by decide⟩) = NPAL1.FUV.ePhGM (NPRLMP1.FU4.eMM4 ⟨4, by decide⟩) (NPRLMP1.FU4.eWM4 ⟨4, by decide⟩) (NPRLMP1.FU4.eCWM4 D4.toKDataA cs ⟨4, by decide⟩) aU :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)
theorem phEq5 : toCE (phL ⟨5, by decide⟩) = NPAL1.FUV.ePhGM (NPRLMP1.FU4.eMM4 ⟨5, by decide⟩) (NPRLMP1.FU4.eWM4 ⟨5, by decide⟩) (NPRLMP1.FU4.eCWM4 D4.toKDataA cs ⟨5, by decide⟩) aU :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)
theorem phEq6 : toCE (phL ⟨6, by decide⟩) = NPAL1.FUV.ePhGM (NPRLMP1.FU4.eMM4 ⟨6, by decide⟩) (NPRLMP1.FU4.eWM4 ⟨6, by decide⟩) (NPRLMP1.FU4.eCWM4 D4.toKDataA cs ⟨6, by decide⟩) aU :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)
theorem phEq7 : toCE (phL ⟨7, by decide⟩) = NPAL1.FUV.ePhGM (NPRLMP1.FU4.eMM4 ⟨7, by decide⟩) (NPRLMP1.FU4.eWM4 ⟨7, by decide⟩) (NPRLMP1.FU4.eCWM4 D4.toKDataA cs ⟨7, by decide⟩) aU :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)
theorem phEq8 : toCE (phL ⟨8, by decide⟩) = NPAL1.FUV.ePhGM (NPRLMP1.FU4.eMM4 ⟨8, by decide⟩) (NPRLMP1.FU4.eWM4 ⟨8, by decide⟩) (NPRLMP1.FU4.eCWM4 D4.toKDataA cs ⟨8, by decide⟩) aU :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)

theorem phEq : ∀ a : Fin 9, toCE (phL a) = NPAL1.FUV.ePhGM (NPRLMP1.FU4.eMM4 a) (NPRLMP1.FU4.eWM4 a) (NPRLMP1.FU4.eCWM4 D4.toKDataA cs a) aU := fun a => match a with
  | ⟨0, _⟩ => phEq0
  | ⟨1, _⟩ => phEq1
  | ⟨2, _⟩ => phEq2
  | ⟨3, _⟩ => phEq3
  | ⟨4, _⟩ => phEq4
  | ⟨5, _⟩ => phEq5
  | ⟨6, _⟩ => phEq6
  | ⟨7, _⟩ => phEq7
  | ⟨8, _⟩ => phEq8
  | ⟨n + 9, h⟩ => absurd h (by omega)

theorem okAll : ∀ i : Fin 120, NPRL1.CUT.RecOK4NGT certAny (NPRLMP1.T2M.kfMPT (tag i)) 3 (Qs i) (cenT i) (widT i) (kc i) (T i) := fun i =>
  NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag i)) (NPRLMP1.KeyMPN3LV1.keyAll (tag i)) (facts i) (kcN i) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag i) (kcN i) (kcLt i))

theorem cPhAll : ∀ i : Fin 120, certAny.pos (T i) (CHTail.GK.csubst (NPTL1.PT2.shF 3 7 3 (Qs i)) (NPAL1.FUV.ePhGM (NPRLMP1.FU4.eMM4 (tag i)) (NPRLMP1.FU4.eWM4 (tag i)) (NPRLMP1.FU4.eCWM4 D4.toKDataA cs (tag i)) aU)) = true := fun i =>
  NPRL1.LGT.posOf (facts i) (phL (tag i)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag i))

theorem cRAll : ∀ i : Fin 120, NPTL1.PT2.rectOK certAny (T i) (NPTL1.PT2.shF (NPRLMP1.T2M.kfMPT (tag i)).k (NPRLMP1.T2M.kfMPT (tag i)).kd.n 3 (Qs i)) (NPRLMP1.T2M.kfMPT (tag i)).k (NPRLMP1.T2M.kfMPT (tag i)).kd.n (R i) = true := fun i =>
  NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag i)) (NPRLMP1.KeyMPN3LV1.keyAll (tag i)) (facts i) (on (tag i))

theorem hqTAll : ∀ i : Fin 120, NPTL1.PT.qchkK 3 (cenT i) (widT i) (NPRLMP1.FNM.LK (927 / 1024 : ℚ) (1051 / 1250 : ℚ) (29 / 32 : ℚ) (tag i)) (NPRLMP1.FNM.HK (1855 / 2048 : ℚ) (1063 / 1250 : ℚ) (59 / 64 : ℚ) (tag i)) = true := by decide +kernel

noncomputable def Rj (i : Nat) : NPTL1.PT2.RectZ := NPRL1.LGT.rectOf (on (tagL.getD i 0)) (KT4X.rcC (RcL.getD i r000))
noncomputable def LNL : List Int := [(1048576), (1048576), (1048576), (1048576), (1048576), (1048576), (1048576), (1048576), (1048576), (1048576), (1048576), (1048576)]
noncomputable def LDL : List Int := [(5928867133), (1343325140), (91909968), (3273825203), (223994297), (4627969), (67640843), (1898961), (27754580), (15325633), (2555490), (37350187)]
noncomputable def LNg : Nat → Int := fun g => LNL.getD g 0
noncomputable def LDg : Nat → Int := fun g => LDL.getD g 0
noncomputable def M0L : List Int := [(1048576), (250), (137), (577136), (235665), (428171), (612), (9874), (4031), (14613), (35787), (317656), (65021), (174838), (159235), (777927), (26550)]
noncomputable def M1L : List Int := [(1048576), (336), (186), (579007), (237580), (430255), (819), (11963), (4909), (16256), (39616), (319719), (71744), (176544), (174847), (779188), (29438)]
noncomputable def M0g : Nat → Int := fun k => M0L.getD k 0
noncomputable def M1g : Nat → Int := fun k => M1L.getD k 0

noncomputable def check (i j : Nat) : Bool :=
  NPRL1.PSC.pairM3 (Rj i) (Rj j) (decide (tagL.getD i 0 = tagL.getD j 0))
    (NPRLMP1.FNM.commMP (tagL.getD i 0) (tagL.getD j 0)) GBC146C1.NPAK.sgC (NPRLMP1.T2M.kfMPT (tagL.getD j 0)).kd.n
    (NPRLMP1.FNM.tieMPg LNg LDg (tagL.getD i 0) (tagL.getD j 0)) (NPRLMP1.FNM.tieAMP 7929797718319934378579260 (tagL.getD i 0) (tagL.getD j 0))
    (NPRL1.PSC.NPF.tieSF M0g M1g (tagL.getD i 0) (tagL.getD j 0))

theorem pairsOK : pairsB 120 check = true := by decide +kernel

/-- **the MP order-4 N piece** from light records (kt4Fast1), pairM3 -/
noncomputable def piece : RGK1.D3G.PieceC (LeadCoreS 1) :=
  NPRLMP1.PieceNRM5M3LV1.pieceMP5kU43M3L certAny (927 / 1024 : ℚ) (1855 / 2048 : ℚ) (1051 / 1250 : ℚ) (1063 / 1250 : ℚ) (29 / 32 : ℚ) (59 / 64 : ℚ) (by decide +kernel)
    D4 cs hcs rfl rfl hUq (by decide +kernel) aU (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) LNg LDg (by decide +kernel)
    (by decide +kernel) 7929797718319934378579260 (by decide +kernel) M0g M1g (by decide +kernel) 120 tag kc T Qs cenT widT hqTAll okAll cPhAll R cRAll
    (fun i j h => pairs_of_pairsB 120 check pairsOK i j h) (by norm_num)

end

end NPAMC2.MPNH8.N2.W927_1855r2Q8408_8504T928_944

#print axioms NPAMC2.MPNH8.N2.W927_1855r2Q8408_8504T928_944.piece

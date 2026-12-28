import NPPR1.KeyPMLV1
import NPPR1.PieceNPair2TV1
import NPPC1.c2.w3681d4096q345d400t404d500.UD
import NPPC1.c2.w3681d4096q345d400t404d500.L0
import NPPC1.c2.w3681d4096q345d400t404d500.L1
import NPPC1.c2.w3681d4096q345d400t404d500.L2
import NPPC1.c2.w3681d4096q345d400t404d500.L3
import NPPC1.c2.w3681d4096q345d400t404d500.L4
import NPPC1.c2.w3681d4096q345d400t404d500.P00
import NPPC1.c2.w3681d4096q345d400t404d500.P01
import NPPR1.TieRevV1
import NPPR1.PairQXV1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

set_option linter.all false

/-! # NPPC1.c2.w3681d4096q345d400t404d500.Piece (npaPairPM1 npp_emit_v8): the PM N-slot MIXED piece (116 LIGHT single records weight 1 + 2 PNb pair records weight 2) over w [3681/4096, 7363/8192], q [69/80, 173/200], t [101/125, 809/1000]; pair test m2x -/

namespace NPPC1.c2.w3681d4096q345d400t404d500

open HA1.GK CHTail.GK L8B.F1.Iv HA1.GK.TM2 HRA1.RA NPAL1.RAG NPAL1.FNR
open KT4B (toCE toD)
open NPASUB NPASUB.SC

noncomputable section

noncomputable def RcL : List KT4X.CRec := [r000, r001, r002, r003, r004, r005, r006, r007, r008, r009, r010, r011, r012, r013, r014, r015, r016, r017, r018, r019, r020, r021, r022, r023, r024, r025, r026, r027, r028, r029, r030, r031, r032, r033, r034, r035, r036, r037, r038, r039, r040, r041, r042, r043, r044, r045, r046, r047, r048, r049, r050, r051, r052, r053, r054, r055, r056, r057, r058, r059, r060, r061, r062, r063, r064, r065, r066, r067, r068, r069, r070, r071, r072, r073, r074, r075, r076, r077, r078, r079, r080, r081, r082, r083, r084, r085, r086, r087, r088, r089, r090, r091, r092, r093, r094, r095, r096, r097, r098, r099, r100, r101, r102, r103, r104, r105, r106, r107, r108, r109, r110, r111, r112, r113, r114, r115]
noncomputable def tagL : List (Fin 5) := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]
noncomputable def kcL : List Nat := [3, 2, 2, 3, 2, 2, 3, 3, 2, 3, 3, 2, 3, 2, 3, 2, 6, 2, 6, 2, 2, 3, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 2, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 3, 3, 2, 3, 3, 3, 3, 2, 2, 3, 2, 3, 2, 3, 2, 3, 6, 3, 3, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 3, 2, 2, 3, 2, 3, 3, 2, 2, 3, 2, 3, 3, 2, 2, 3, 2, 3, 3, 2, 2, 3, 2, 3, 3, 2, 2, 3, 2, 2, 2, 2, 2, 2]
noncomputable def onL : List (List Bool) := [[true, true, true, true, true, true, true], [true, true, true, true, true, true, true], [true, true, true, true, true, true, true], [true, true, true, true, true, true, true], [true, true, true, true, true, true, true]]
noncomputable def rec (i : Fin 116) : KT4L.Rec := KT4X.ofC (RcL.getD i.val r000)
noncomputable def rcF (i : Fin 116) : Nat := KT4X.rcC (RcL.getD i.val r000)
noncomputable def tag (i : Fin 116) : Fin 5 := tagL.getD i.val 0
noncomputable def kcN (i : Fin 116) : Nat := kcL.getD i.val 0
noncomputable def phL (a : Fin 5) : KT4L.LE := match a with
  | ⟨0, _⟩ => phA
  | ⟨1, _⟩ => phA
  | ⟨2, _⟩ => phA
  | ⟨3, _⟩ => phA
  | ⟨4, _⟩ => phB
  | ⟨n + 5, h⟩ => absurd h (by omega)
noncomputable def es (i : Fin 116) : List KT4L.LE := [KT4X.kill (NPPR1.KeyPML.KL (tag i)) (kcN i), phL (tag i)]
noncomputable def on (a : Fin 5) : Nat → Bool := fun c => (onL.getD a.val []).getD c false
noncomputable def T (i : Fin 116) : KDataT := twin (toD (NPPR1.KeyPML.KL (tag i)) (rec i))
noncomputable def Qs (i : Fin 116) : Nat → CE := QsC (toD (NPPR1.KeyPML.KL (tag i)) (rec i))
noncomputable def cenT (i : Fin 116) : Nat → Int := (toD (NPPR1.KeyPML.KL (tag i)) (rec i)).pc
noncomputable def widT (i : Fin 116) : Nat → Int := (toD (NPPR1.KeyPML.KL (tag i)) (rec i)).h
noncomputable def kt (i : Fin 116) : NPRL1.CUT.KTree := NPRL1.CUT.KTree.leaf (kcN i)
noncomputable def R (i : Fin 116) : NPTL1.PT2.RectZ := NPRL1.LGT.rectOf (on (tag i)) (rcF i)
noncomputable def Rj (i : Nat) : NPTL1.PT2.RectZ := NPRL1.LGT.rectOf (on (tagL.getD i 0)) (KT4X.rcC (RcL.getD i r000))

theorem facts : ∀ i : Fin 116, KT4Y.FactsA (NPPR1.KeyPML.KL (tag i)) (rec i) (es i) (rcF i) := fun i => match i with
  | ⟨0, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok0 ok000
  | ⟨1, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok0 ok001
  | ⟨2, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok0 ok002
  | ⟨3, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok0 ok003
  | ⟨4, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok0 ok004
  | ⟨5, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok0 ok005
  | ⟨6, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok0 ok006
  | ⟨7, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok0 ok007
  | ⟨8, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok0 ok008
  | ⟨9, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok0 ok009
  | ⟨10, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok0 ok010
  | ⟨11, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok0 ok011
  | ⟨12, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok1 ok012
  | ⟨13, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok1 ok013
  | ⟨14, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok1 ok014
  | ⟨15, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok1 ok015
  | ⟨16, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok1 ok016
  | ⟨17, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok1 ok017
  | ⟨18, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok1 ok018
  | ⟨19, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok1 ok019
  | ⟨20, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok1 ok020
  | ⟨21, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok1 ok021
  | ⟨22, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok1 ok022
  | ⟨23, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok1 ok023
  | ⟨24, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok1 ok024
  | ⟨25, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok1 ok025
  | ⟨26, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok1 ok026
  | ⟨27, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok1 ok027
  | ⟨28, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok1 ok028
  | ⟨29, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok1 ok029
  | ⟨30, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok1 ok030
  | ⟨31, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok1 ok031
  | ⟨32, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok1 ok032
  | ⟨33, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok1 ok033
  | ⟨34, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok1 ok034
  | ⟨35, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok1 ok035
  | ⟨36, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok1 ok036
  | ⟨37, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok1 ok037
  | ⟨38, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok1 ok038
  | ⟨39, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok1 ok039
  | ⟨40, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok1 ok040
  | ⟨41, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok1 ok041
  | ⟨42, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok1 ok042
  | ⟨43, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok1 ok043
  | ⟨44, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok1 ok044
  | ⟨45, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok1 ok045
  | ⟨46, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok2 ok046
  | ⟨47, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok2 ok047
  | ⟨48, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok2 ok048
  | ⟨49, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok2 ok049
  | ⟨50, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok2 ok050
  | ⟨51, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok2 ok051
  | ⟨52, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok2 ok052
  | ⟨53, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok2 ok053
  | ⟨54, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok2 ok054
  | ⟨55, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok2 ok055
  | ⟨56, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok2 ok056
  | ⟨57, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok2 ok057
  | ⟨58, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok2 ok058
  | ⟨59, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok2 ok059
  | ⟨60, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok2 ok060
  | ⟨61, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok2 ok061
  | ⟨62, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok2 ok062
  | ⟨63, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok2 ok063
  | ⟨64, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok3 ok064
  | ⟨65, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok3 ok065
  | ⟨66, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok3 ok066
  | ⟨67, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok3 ok067
  | ⟨68, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok3 ok068
  | ⟨69, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok3 ok069
  | ⟨70, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok3 ok070
  | ⟨71, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok3 ok071
  | ⟨72, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok3 ok072
  | ⟨73, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok3 ok073
  | ⟨74, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok3 ok074
  | ⟨75, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok3 ok075
  | ⟨76, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok3 ok076
  | ⟨77, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok3 ok077
  | ⟨78, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok3 ok078
  | ⟨79, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok3 ok079
  | ⟨80, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok4 ok080
  | ⟨81, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok4 ok081
  | ⟨82, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok4 ok082
  | ⟨83, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok4 ok083
  | ⟨84, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok4 ok084
  | ⟨85, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok4 ok085
  | ⟨86, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok4 ok086
  | ⟨87, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok4 ok087
  | ⟨88, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok4 ok088
  | ⟨89, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok4 ok089
  | ⟨90, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok4 ok090
  | ⟨91, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok4 ok091
  | ⟨92, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok4 ok092
  | ⟨93, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok4 ok093
  | ⟨94, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok4 ok094
  | ⟨95, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok4 ok095
  | ⟨96, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok4 ok096
  | ⟨97, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok4 ok097
  | ⟨98, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok4 ok098
  | ⟨99, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok4 ok099
  | ⟨100, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok4 ok100
  | ⟨101, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok4 ok101
  | ⟨102, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok4 ok102
  | ⟨103, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok4 ok103
  | ⟨104, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok4 ok104
  | ⟨105, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok4 ok105
  | ⟨106, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok4 ok106
  | ⟨107, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok4 ok107
  | ⟨108, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok4 ok108
  | ⟨109, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok4 ok109
  | ⟨110, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok4 ok110
  | ⟨111, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok4 ok111
  | ⟨112, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok4 ok112
  | ⟨113, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok4 ok113
  | ⟨114, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok4 ok114
  | ⟨115, _⟩ => KT4Y.cA_facts NPRL1L.KeyPM.ok4 ok115
  | ⟨n + 116, h⟩ => absurd h (by omega)

theorem kcLt : ∀ i : Fin 116, kcN i < 8 := by decide +kernel

theorem phEq0 : toCE (phL ⟨0, by decide⟩) = NPAL1.FUV.ePhGM (NPAL1.FUV.eMF (NPAL1.FUV.keyFam ⟨0, by decide⟩)) (NPAL1.FUV.eWF (NPAL1.FUV.keyFam ⟨0, by decide⟩)) (NPAL1.FUV.eCWF U (NPAL1.FUV.keyFam ⟨0, by decide⟩)) aU :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)
theorem phEq1 : toCE (phL ⟨1, by decide⟩) = NPAL1.FUV.ePhGM (NPAL1.FUV.eMF (NPAL1.FUV.keyFam ⟨1, by decide⟩)) (NPAL1.FUV.eWF (NPAL1.FUV.keyFam ⟨1, by decide⟩)) (NPAL1.FUV.eCWF U (NPAL1.FUV.keyFam ⟨1, by decide⟩)) aU :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)
theorem phEq2 : toCE (phL ⟨2, by decide⟩) = NPAL1.FUV.ePhGM (NPAL1.FUV.eMF (NPAL1.FUV.keyFam ⟨2, by decide⟩)) (NPAL1.FUV.eWF (NPAL1.FUV.keyFam ⟨2, by decide⟩)) (NPAL1.FUV.eCWF U (NPAL1.FUV.keyFam ⟨2, by decide⟩)) aU :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)
theorem phEq3 : toCE (phL ⟨3, by decide⟩) = NPAL1.FUV.ePhGM (NPAL1.FUV.eMF (NPAL1.FUV.keyFam ⟨3, by decide⟩)) (NPAL1.FUV.eWF (NPAL1.FUV.keyFam ⟨3, by decide⟩)) (NPAL1.FUV.eCWF U (NPAL1.FUV.keyFam ⟨3, by decide⟩)) aU :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)
theorem phEq4 : toCE (phL ⟨4, by decide⟩) = NPAL1.FUV.ePhGM (NPAL1.FUV.eMF (NPAL1.FUV.keyFam ⟨4, by decide⟩)) (NPAL1.FUV.eWF (NPAL1.FUV.keyFam ⟨4, by decide⟩)) (NPAL1.FUV.eCWF U (NPAL1.FUV.keyFam ⟨4, by decide⟩)) aU :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)

theorem phEq : ∀ a : Fin 5, toCE (phL a) = NPAL1.FUV.ePhGM (NPAL1.FUV.eMF (NPAL1.FUV.keyFam a)) (NPAL1.FUV.eWF (NPAL1.FUV.keyFam a)) (NPAL1.FUV.eCWF U (NPAL1.FUV.keyFam a)) aU := fun a => match a with
  | ⟨0, _⟩ => phEq0
  | ⟨1, _⟩ => phEq1
  | ⟨2, _⟩ => phEq2
  | ⟨3, _⟩ => phEq3
  | ⟨4, _⟩ => phEq4
  | ⟨n + 5, h⟩ => absurd h (by omega)

theorem okAll : ∀ i : Fin 116, NPRL1.CUT.RecOK4NGT certAny (NPAL1.FNR.kfQK2 (tag i)) 3 (Qs i) (cenT i) (widT i) (kt i) (T i) := fun i =>
  NPRL1.LGT.recOK (NPAL1.FNR.kfQK2 (tag i)) (NPPR1.KeyPML.keyAll (tag i)) (facts i) (kcN i) _ (List.mem_cons_self) (NPPR1.KeyPML.killAll (tag i) (kcN i) (kcLt i))

theorem cPhAll : ∀ i : Fin 116, certAny.pos (T i) (csubst (NPTL1.PT2.shF 3 7 3 (Qs i)) (NPAL1.FUV.ePhGM (NPAL1.FUV.eMF (NPAL1.FUV.keyFam (tag i))) (NPAL1.FUV.eWF (NPAL1.FUV.keyFam (tag i))) (NPAL1.FUV.eCWF U (NPAL1.FUV.keyFam (tag i))) aU)) = true := fun i =>
  NPRL1.LGT.posOf (facts i) (phL (tag i)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag i))

theorem cRAll : ∀ i : Fin 116, NPTL1.PT2.rectOK certAny (T i) (NPTL1.PT2.shF (NPAL1.FNR.kfQK2 (tag i)).k (NPAL1.FNR.kfQK2 (tag i)).kd.n 3 (Qs i))
    (NPAL1.FNR.kfQK2 (tag i)).k (NPAL1.FNR.kfQK2 (tag i)).kd.n (R i) = true := fun i =>
  NPRL1.LGT.rectOKK (NPAL1.FNR.kfQK2 (tag i)) (NPPR1.KeyPML.keyAll (tag i)) (facts i) (on (tag i))

theorem hqTAll : ∀ i : Fin 116, NPTL1.PT.qchkK 3 (cenT i) (widT i) (NPAL1.FNR4.LKQ (3681 / 4096 : ℚ) (7363 / 8192 : ℚ) (69 / 80 : ℚ) (173 / 200 : ℚ) (101 / 125 : ℚ) (809 / 1000 : ℚ) (tag i))
    (NPAL1.FNR4.HKQ (7363 / 8192 : ℚ) (69 / 80 : ℚ) (173 / 200 : ℚ) (101 / 125 : ℚ) (809 / 1000 : ℚ) (tag i)) = true := by decide +kernel

noncomputable def TPL : List KDataT := [P00.D, P01.D]
noncomputable def MPL : List KDataT := [P00.D13, P01.D13]
noncomputable def QsPL : List (Nat → CE) := [P00.Qs, P01.Qs]
noncomputable def cTL : List CE := [P00.cT, P01.cT]
noncomputable def rhoSL : List Int := [P00.rhoS, P01.rhoS]
noncomputable def d2L : List Int := [P00.d2, P01.d2]
noncomputable def m2L : List Int := [P00.m2, P01.m2]
noncomputable def aCL : List Int := [P00.aC, P01.aC]
noncomputable def bCL : List Int := [P00.bC, P01.bC]
noncomputable def kcPL : List Nat := [P00.kcP, P01.kcP]
noncomputable def kcML : List Nat := [P00.kcM, P01.kcM]
noncomputable def RPL : List NPTL1.PT2.RectZ := [P00.RP, P01.RP]
noncomputable def RML : List NPTL1.PT2.RectZ := [P00.RM, P01.RM]
noncomputable def TP : Fin 2 → KDataT := fun j => TPL.getD j.val P00.D
noncomputable def MPp : Fin 2 → KDataT := fun j => MPL.getD j.val P00.D13
noncomputable def QsP : Fin 2 → Nat → CE := fun j => QsPL.getD j.val P00.Qs
noncomputable def cenP : Fin 2 → Nat → Int := fun j => (TP j).pc
noncomputable def widP : Fin 2 → Nat → Int := fun j => (TP j).h
noncomputable def cTp : Fin 2 → CE := fun j => cTL.getD j.val P00.cT
noncomputable def rhoSp : Fin 2 → Int := fun j => rhoSL.getD j.val 0
noncomputable def d2p : Fin 2 → Int := fun j => d2L.getD j.val 0
noncomputable def m2p : Fin 2 → Int := fun j => m2L.getD j.val 0
noncomputable def aCp : Fin 2 → Int := fun j => aCL.getD j.val 0
noncomputable def bCp : Fin 2 → Int := fun j => bCL.getD j.val 0
noncomputable def kcPp : Fin 2 → Nat := fun j => kcPL.getD j.val 0
noncomputable def kcMp : Fin 2 → Nat := fun j => kcML.getD j.val 0
noncomputable def RPp : Fin 2 → NPTL1.PT2.RectZ := fun j => RPL.getD j.val P00.RP
noncomputable def RMp : Fin 2 → NPTL1.PT2.RectZ := fun j => RML.getD j.val P00.RM
noncomputable def axPL : List (List (Int × Int)) := [P00.axP, P01.axP]
noncomputable def axML : List (List (Int × Int)) := [P00.axM, P01.axM]
noncomputable def axPp : Fin 2 → List (Int × Int) := fun j => axPL.getD j.val []
noncomputable def axMp : Fin 2 → List (Int × Int) := fun j => axML.getD j.val []

theorem okPAll : ∀ j : Fin 2, NPPR1.PRB2.RecPairB2 NPTL1.CO43E.certO43E 3 (QsP j) (cenP j) (widP j) (TP j) (MPp j) (MPp j)
    (cTp j) (rhoSp j) (d2p j) (m2p j) (aCp j) (bCp j) (kcPp j) (kcMp j) (RPp j) (RMp j) (axPp j) (axPp j) (axMp j) (axMp j) :=
  fun j => match j with
  | ⟨0, _⟩ => P00.rec
  | ⟨1, _⟩ => P01.rec
  | ⟨n + 2, h⟩ => absurd h (by omega)

theorem cPhPAll : ∀ j : Fin 2, NPTL1.CO43E.certO43E.pos (TP j) (csubst (NPTL1.PT2.shF 3 12 3 (QsP j))
    (NPAL1.FUV.ePhGM (NPAL1.FUV.eMF (NPAL1.FUV.keyFam 1)) (NPAL1.FUV.eWF (NPAL1.FUV.keyFam 1))
      (NPAL1.FUV.eCWF U (NPAL1.FUV.keyFam 1)) aU)) = true :=
  fun j => match j with
  | ⟨0, _⟩ => P00.cPhP
  | ⟨1, _⟩ => P01.cPhP
  | ⟨n + 2, h⟩ => absurd h (by omega)

theorem hqPAll : ∀ j : Fin 2, NPTL1.PT.qchkK 3 (cenP j) (widP j) (NPAL1.FNR4.LKQ (3681 / 4096 : ℚ) (7363 / 8192 : ℚ) (69 / 80 : ℚ) (173 / 200 : ℚ) (101 / 125 : ℚ) (809 / 1000 : ℚ) 1)
    (NPAL1.FNR4.HKQ (7363 / 8192 : ℚ) (69 / 80 : ℚ) (173 / 200 : ℚ) (101 / 125 : ℚ) (809 / 1000 : ℚ) 1) = true :=
  fun j => match j with
  | ⟨0, _⟩ => P00.qP
  | ⟨1, _⟩ => P01.qP
  | ⟨n + 2, h⟩ => absurd h (by omega)

noncomputable def LFL : List Int := [(1048576), (1048576), (1048576), (1048576), (1048576), (1048576)]
noncomputable def DFL : List Int := [(5705585339), (3008079754), (211702605), (1988890), (28260114), (14899203)]
noncomputable def LF : Nat → Int := fun k => LFL.getD k 0
noncomputable def DF : Nat → Int := fun k => DFL.getD k 0
noncomputable def LRFL : List Int := [(1048576), (1048576), (1048576), (1048576), (1048576), (1048576)]
noncomputable def DRFL : List Int := [(178), (339), (4939), (552376), (37913), (71970)]
noncomputable def LRF : Nat → Int := fun k => LRFL.getD k 0
noncomputable def DRF : Nat → Int := fun k => DRFL.getD k 0

noncomputable def rectAllN (i : Nat) : List NPTL1.PT2.RectZ :=
  if i < 116 then [Rj i] else [RPL.getD (i - 116) P00.RP, RML.getD (i - 116) P00.RM]
noncomputable def tagAllN (i : Nat) : Fin 5 := if i < 116 then tagL.getD i 0 else 1
noncomputable def check (i j : Nat) : Bool :=
  (rectAllN i).all (fun ra => (rectAllN j).all (fun rb => NPPR1.QX.pairQX LF DF LRF DRF 8698640181135387494767453 579208655825 579680868849 1099511627776 (tagAllN i) (tagAllN j) ra rb))

theorem pairsOK : pairsB 118 check = true := by decide +kernel

theorem eRect (i : Fin (116 + 2)) : NPPR1.PNP.rectAll R RPp RMp i = rectAllN i.val := by
  unfold NPPR1.PNP.rectAll rectAllN
  split_ifs <;> rfl

theorem eTag (i : Fin (116 + 2)) : NPPR1.PNP.tagAll tag i = tagAllN i.val := by
  unfold NPPR1.PNP.tagAll tagAllN
  split_ifs <;> rfl

abbrev inBox := inBoxQ2 (3681 / 4096 : ℚ) (7363 / 8192 : ℚ) (69 / 80 : ℚ) (173 / 200 : ℚ) (101 / 125 : ℚ) (809 / 1000 : ℚ)
theorem hB : boxOK2 (3681 / 4096 : ℚ) (7363 / 8192 : ℚ) (69 / 80 : ℚ) (173 / 200 : ℚ) (101 / 125 : ℚ) (809 / 1000 : ℚ) = true := by decide +kernel

/-- **the PM N-slot mixed piece** -/
noncomputable def piece : RGK1.D3G.PieceC (D3ASM1.Core.LeadCoreSU 1) :=
  NPPR1.PNP2T.pieceNPairX2T NPASUB.certAny NPTL1.CO43E.certO43E (3681 / 4096 : ℚ) (7363 / 8192 : ℚ) (69 / 80 : ℚ) (173 / 200 : ℚ) (101 / 125 : ℚ) (809 / 1000 : ℚ) hB
    U (by decide +kernel) U_ok (by decide +kernel) rfl rfl aU (by decide) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (NPPR1.QX.pairQX LF DF LRF DRF 8698640181135387494767453 579208655825 579680868849 1099511627776)
    (NPPR1.QX.hpairQX hB (by norm_num) LF DF (by decide +kernel) (by decide +kernel) LRF DRF (by decide +kernel)
      (by decide +kernel) 8698640181135387494767453 (by decide +kernel) 579208655825 579680868849 1099511627776 (by decide) (by decide) (by decide +kernel)
      (by decide +kernel))
    116 tag kt T Qs cenT widT hqTAll okAll cPhAll R cRAll
    2 TP MPp MPp QsP cenP widP cTp rhoSp d2p m2p aCp bCp kcPp kcMp RPp RMp axPp axPp axMp axMp hqPAll okPAll cPhPAll
    (fun i j h => by rw [eRect i, eRect j, eTag i, eTag j]; exact pairs_of_pairsB 118 check pairsOK i j h)
    (by norm_num)

end

end NPPC1.c2.w3681d4096q345d400t404d500

#print axioms NPPC1.c2.w3681d4096q345d400t404d500.piece

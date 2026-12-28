import NPRLMP1.KeyMPN3LV1
import NPRLMP1.PieceNRM5M3LV1
import NPMPP1.FarRecMPV1
import NPAMC2.MPN11.N2.W14881r16_7441r8Q8504_8528T1008_1012.UD
import NPAMC2.MPN11.N2.W14881r16_7441r8Q8504_8528T1008_1012.L0
import NPAMC2.MPN11.N2.W14881r16_7441r8Q8504_8528T1008_1012.L1
import NPAMC2.MPN11.N2.W14881r16_7441r8Q8504_8528T1008_1012.L2
import NPAMC2.MPN11.N2.W14881r16_7441r8Q8504_8528T1008_1012.L3
import NPAMC2.MPN11.N2.W14881r16_7441r8Q8504_8528T1008_1012.L4
import NPAMC2.MPN11.N2.W14881r16_7441r8Q8504_8528T1008_1012.L5
import NPAMC2.MPN11.N2.W14881r16_7441r8Q8504_8528T1008_1012.L6
import NPAMC2.MPN11.N2.W14881r16_7441r8Q8504_8528T1008_1012.L7
import NPAMC2.MPN11.N2.W14881r16_7441r8Q8504_8528T1008_1012.L8
import NPAMC2.MPN11.N2.W14881r16_7441r8Q8504_8528T1008_1012.L9
import NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNbX0
import NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNcMPX0
import NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNcPPX0

set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! # NPAMC2.MPN11.N2.W14881r16_7441r8Q8504_8528T1008_1012.Piece (npaMMC2 npa_light_mp_v2b): the MP N piece from 112 light records of mine and 8 records of npaMMPair1's pair kit (NPMPP1.FarRecMPV1) over w [14881/16384, 7441/8192], q [1063/1250, 533/625], t [63/64, 253/256] -/

namespace NPAMC2.MPN11.N2.W14881r16_7441r8Q8504_8528T1008_1012

open HA1.GK CHTail.GK CHTail.LC L8B.F1.Iv HA1.GK.TM2 HRA1.RA NPAL1.RAG NPAL1.FNR
open KT4B (toCE toD)
open NPASUB NPASUB.SC

noncomputable section

noncomputable def RcL : List KT4X.CRec := [r000, r001, r002, r003, r004, r005, r006, r007, r008, r009, r010, r011, r012, r013, r014, r015, r016, r017, r018, r019, r020, r021, r022, r023, r024, r025, r026, r027, r028, r029, r030, r031, r032, r033, r034, r035, r036, r037, r038, r039, r040, r041, r042, r043, r044, r045, r046, r047, r048, r049, r050, r051, r052, r053, r054, r055, r056, r057, r058, r059, r060, r061, r062, r063, r064, r065, r066, r067, r068, r069, r070, r071, r072, r073, r074, r075, r076, r077, r078, r079, r080, r081, r082, r083, r084, r085, r086, r087, r088, r089, r090, r091, r092, r093, r094, r095, r096, r097, r098, r099, r100, r101, r102, r103, r104, r105, r106, r107, r108, r109, r110, r111]
noncomputable def extR : List KT4L.Rec := [NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNbR0P.r, NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNbR0M.r, NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNbR1P.r, NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNbR1M.r, NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNcMPR0P.r, NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNcMPR0M.r, NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNcPPR0P.r, NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNcPPR0M.r]
noncomputable def extB : List Nat := [NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNbR0P.b, NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNbR0M.b, NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNbR1P.b, NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNbR1M.b, NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNcMPR0P.b, NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNcMPR0M.b, NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNcPPR0P.b, NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNcPPR0M.b]
noncomputable def tagL : List (Fin 9) := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 1, 1, 1, 1, 3, 3, 2, 2]
noncomputable def kcL : List Nat := [2, 3, 3, 2, 3, 2, 2, 3, 2, 2, 3, 3, 3, 2, 2, 3, 3, 2, 2, 3, 3, 2, 2, 3, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 6, 2, 3, 2, 3, 3, 3, 2, 3, 2, 2, 3, 3, 2, 3, 3, 2, 3, 3, 2, 3, 2, 2, 3, 3, 2, 2, 3, 3, 2, 3, 2, 2, 3, 3, 2, 2, 3, 3, 2, 2, 3, 2, 3, 3, 2, 2, 3, 6, 6, 6, 6, 0, 1, 3, 3]
noncomputable def onL : List (List Bool) := [[false, false, true, false, false, false, true], [false, false, false, false, true, false, true], [false, false, false, false, true, false, true], [false, false, false, false, true, false, true], [false, false, false, false, true, false, true], [false, false, false, false, true, false, true], [false, false, false, false, true, false, true], [false, false, false, false, true, false, true], [false, false, false, false, true, false, true]]
noncomputable def rec (i : Fin 120) : KT4L.Rec := if i.val < 112 then KT4X.ofC (RcL.getD i.val r000) else extR.getD (i.val - 112) (KT4X.ofC r000)
noncomputable def rcF (i : Fin 120) : Nat := if i.val < 112 then KT4X.rcC (RcL.getD i.val r000) else extB.getD (i.val - 112) 0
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

theorem factsO (j : Fin 112) : KT4Y.FactsA (NPRLMP1.KeyMPN3LV1.KL (tag ⟨j.val, by omega⟩)) (rec ⟨j.val, by omega⟩) (es ⟨j.val, by omega⟩) (rcF ⟨j.val, by omega⟩) := match j with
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
  | ⟨44, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok2 ok044
  | ⟨45, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok2 ok045
  | ⟨46, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok2 ok046
  | ⟨47, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok2 ok047
  | ⟨48, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok3 ok048
  | ⟨49, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok3 ok049
  | ⟨50, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok3 ok050
  | ⟨51, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok3 ok051
  | ⟨52, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok4 ok052
  | ⟨53, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok4 ok053
  | ⟨54, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok4 ok054
  | ⟨55, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok4 ok055
  | ⟨56, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok4 ok056
  | ⟨57, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok4 ok057
  | ⟨58, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok5 ok058
  | ⟨59, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok5 ok059
  | ⟨60, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok5 ok060
  | ⟨61, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok5 ok061
  | ⟨62, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok5 ok062
  | ⟨63, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok5 ok063
  | ⟨64, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok6 ok064
  | ⟨65, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok6 ok065
  | ⟨66, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok6 ok066
  | ⟨67, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok6 ok067
  | ⟨68, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok6 ok068
  | ⟨69, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok6 ok069
  | ⟨70, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok6 ok070
  | ⟨71, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok6 ok071
  | ⟨72, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok6 ok072
  | ⟨73, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok6 ok073
  | ⟨74, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok6 ok074
  | ⟨75, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok6 ok075
  | ⟨76, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok7 ok076
  | ⟨77, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok7 ok077
  | ⟨78, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok7 ok078
  | ⟨79, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok7 ok079
  | ⟨80, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok7 ok080
  | ⟨81, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok7 ok081
  | ⟨82, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok7 ok082
  | ⟨83, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok7 ok083
  | ⟨84, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok7 ok084
  | ⟨85, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok7 ok085
  | ⟨86, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok7 ok086
  | ⟨87, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok7 ok087
  | ⟨88, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok8 ok088
  | ⟨89, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok8 ok089
  | ⟨90, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok8 ok090
  | ⟨91, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok8 ok091
  | ⟨92, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok8 ok092
  | ⟨93, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok8 ok093
  | ⟨94, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok8 ok094
  | ⟨95, _⟩ => KT4Y.cA2_facts NPRLMPL.KeyMPN3.ok8 ok095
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
  | ⟨n + 112, h⟩ => absurd h (by omega)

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

theorem okAll : ∀ i : Fin 120, NPRL1.CUT.RecOK4NGT certAny (NPRLMP1.T2M.kfMPT (tag i)) 3 (Qs i) (cenT i) (widT i) (kc i) (T i) := fun i => match i with
  | ⟨0, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨0, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨0, by decide⟩)) (factsO ⟨0, by decide⟩) (kcN ⟨0, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨0, by decide⟩) (kcN ⟨0, by decide⟩) (kcLt ⟨0, by decide⟩))
  | ⟨1, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨1, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨1, by decide⟩)) (factsO ⟨1, by decide⟩) (kcN ⟨1, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨1, by decide⟩) (kcN ⟨1, by decide⟩) (kcLt ⟨1, by decide⟩))
  | ⟨2, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨2, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨2, by decide⟩)) (factsO ⟨2, by decide⟩) (kcN ⟨2, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨2, by decide⟩) (kcN ⟨2, by decide⟩) (kcLt ⟨2, by decide⟩))
  | ⟨3, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨3, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨3, by decide⟩)) (factsO ⟨3, by decide⟩) (kcN ⟨3, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨3, by decide⟩) (kcN ⟨3, by decide⟩) (kcLt ⟨3, by decide⟩))
  | ⟨4, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨4, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨4, by decide⟩)) (factsO ⟨4, by decide⟩) (kcN ⟨4, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨4, by decide⟩) (kcN ⟨4, by decide⟩) (kcLt ⟨4, by decide⟩))
  | ⟨5, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨5, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨5, by decide⟩)) (factsO ⟨5, by decide⟩) (kcN ⟨5, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨5, by decide⟩) (kcN ⟨5, by decide⟩) (kcLt ⟨5, by decide⟩))
  | ⟨6, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨6, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨6, by decide⟩)) (factsO ⟨6, by decide⟩) (kcN ⟨6, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨6, by decide⟩) (kcN ⟨6, by decide⟩) (kcLt ⟨6, by decide⟩))
  | ⟨7, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨7, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨7, by decide⟩)) (factsO ⟨7, by decide⟩) (kcN ⟨7, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨7, by decide⟩) (kcN ⟨7, by decide⟩) (kcLt ⟨7, by decide⟩))
  | ⟨8, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨8, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨8, by decide⟩)) (factsO ⟨8, by decide⟩) (kcN ⟨8, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨8, by decide⟩) (kcN ⟨8, by decide⟩) (kcLt ⟨8, by decide⟩))
  | ⟨9, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨9, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨9, by decide⟩)) (factsO ⟨9, by decide⟩) (kcN ⟨9, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨9, by decide⟩) (kcN ⟨9, by decide⟩) (kcLt ⟨9, by decide⟩))
  | ⟨10, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨10, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨10, by decide⟩)) (factsO ⟨10, by decide⟩) (kcN ⟨10, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨10, by decide⟩) (kcN ⟨10, by decide⟩) (kcLt ⟨10, by decide⟩))
  | ⟨11, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨11, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨11, by decide⟩)) (factsO ⟨11, by decide⟩) (kcN ⟨11, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨11, by decide⟩) (kcN ⟨11, by decide⟩) (kcLt ⟨11, by decide⟩))
  | ⟨12, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨12, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨12, by decide⟩)) (factsO ⟨12, by decide⟩) (kcN ⟨12, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨12, by decide⟩) (kcN ⟨12, by decide⟩) (kcLt ⟨12, by decide⟩))
  | ⟨13, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨13, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨13, by decide⟩)) (factsO ⟨13, by decide⟩) (kcN ⟨13, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨13, by decide⟩) (kcN ⟨13, by decide⟩) (kcLt ⟨13, by decide⟩))
  | ⟨14, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨14, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨14, by decide⟩)) (factsO ⟨14, by decide⟩) (kcN ⟨14, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨14, by decide⟩) (kcN ⟨14, by decide⟩) (kcLt ⟨14, by decide⟩))
  | ⟨15, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨15, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨15, by decide⟩)) (factsO ⟨15, by decide⟩) (kcN ⟨15, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨15, by decide⟩) (kcN ⟨15, by decide⟩) (kcLt ⟨15, by decide⟩))
  | ⟨16, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨16, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨16, by decide⟩)) (factsO ⟨16, by decide⟩) (kcN ⟨16, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨16, by decide⟩) (kcN ⟨16, by decide⟩) (kcLt ⟨16, by decide⟩))
  | ⟨17, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨17, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨17, by decide⟩)) (factsO ⟨17, by decide⟩) (kcN ⟨17, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨17, by decide⟩) (kcN ⟨17, by decide⟩) (kcLt ⟨17, by decide⟩))
  | ⟨18, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨18, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨18, by decide⟩)) (factsO ⟨18, by decide⟩) (kcN ⟨18, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨18, by decide⟩) (kcN ⟨18, by decide⟩) (kcLt ⟨18, by decide⟩))
  | ⟨19, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨19, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨19, by decide⟩)) (factsO ⟨19, by decide⟩) (kcN ⟨19, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨19, by decide⟩) (kcN ⟨19, by decide⟩) (kcLt ⟨19, by decide⟩))
  | ⟨20, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨20, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨20, by decide⟩)) (factsO ⟨20, by decide⟩) (kcN ⟨20, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨20, by decide⟩) (kcN ⟨20, by decide⟩) (kcLt ⟨20, by decide⟩))
  | ⟨21, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨21, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨21, by decide⟩)) (factsO ⟨21, by decide⟩) (kcN ⟨21, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨21, by decide⟩) (kcN ⟨21, by decide⟩) (kcLt ⟨21, by decide⟩))
  | ⟨22, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨22, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨22, by decide⟩)) (factsO ⟨22, by decide⟩) (kcN ⟨22, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨22, by decide⟩) (kcN ⟨22, by decide⟩) (kcLt ⟨22, by decide⟩))
  | ⟨23, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨23, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨23, by decide⟩)) (factsO ⟨23, by decide⟩) (kcN ⟨23, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨23, by decide⟩) (kcN ⟨23, by decide⟩) (kcLt ⟨23, by decide⟩))
  | ⟨24, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨24, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨24, by decide⟩)) (factsO ⟨24, by decide⟩) (kcN ⟨24, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨24, by decide⟩) (kcN ⟨24, by decide⟩) (kcLt ⟨24, by decide⟩))
  | ⟨25, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨25, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨25, by decide⟩)) (factsO ⟨25, by decide⟩) (kcN ⟨25, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨25, by decide⟩) (kcN ⟨25, by decide⟩) (kcLt ⟨25, by decide⟩))
  | ⟨26, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨26, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨26, by decide⟩)) (factsO ⟨26, by decide⟩) (kcN ⟨26, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨26, by decide⟩) (kcN ⟨26, by decide⟩) (kcLt ⟨26, by decide⟩))
  | ⟨27, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨27, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨27, by decide⟩)) (factsO ⟨27, by decide⟩) (kcN ⟨27, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨27, by decide⟩) (kcN ⟨27, by decide⟩) (kcLt ⟨27, by decide⟩))
  | ⟨28, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨28, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨28, by decide⟩)) (factsO ⟨28, by decide⟩) (kcN ⟨28, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨28, by decide⟩) (kcN ⟨28, by decide⟩) (kcLt ⟨28, by decide⟩))
  | ⟨29, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨29, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨29, by decide⟩)) (factsO ⟨29, by decide⟩) (kcN ⟨29, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨29, by decide⟩) (kcN ⟨29, by decide⟩) (kcLt ⟨29, by decide⟩))
  | ⟨30, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨30, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨30, by decide⟩)) (factsO ⟨30, by decide⟩) (kcN ⟨30, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨30, by decide⟩) (kcN ⟨30, by decide⟩) (kcLt ⟨30, by decide⟩))
  | ⟨31, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨31, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨31, by decide⟩)) (factsO ⟨31, by decide⟩) (kcN ⟨31, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨31, by decide⟩) (kcN ⟨31, by decide⟩) (kcLt ⟨31, by decide⟩))
  | ⟨32, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨32, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨32, by decide⟩)) (factsO ⟨32, by decide⟩) (kcN ⟨32, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨32, by decide⟩) (kcN ⟨32, by decide⟩) (kcLt ⟨32, by decide⟩))
  | ⟨33, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨33, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨33, by decide⟩)) (factsO ⟨33, by decide⟩) (kcN ⟨33, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨33, by decide⟩) (kcN ⟨33, by decide⟩) (kcLt ⟨33, by decide⟩))
  | ⟨34, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨34, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨34, by decide⟩)) (factsO ⟨34, by decide⟩) (kcN ⟨34, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨34, by decide⟩) (kcN ⟨34, by decide⟩) (kcLt ⟨34, by decide⟩))
  | ⟨35, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨35, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨35, by decide⟩)) (factsO ⟨35, by decide⟩) (kcN ⟨35, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨35, by decide⟩) (kcN ⟨35, by decide⟩) (kcLt ⟨35, by decide⟩))
  | ⟨36, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨36, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨36, by decide⟩)) (factsO ⟨36, by decide⟩) (kcN ⟨36, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨36, by decide⟩) (kcN ⟨36, by decide⟩) (kcLt ⟨36, by decide⟩))
  | ⟨37, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨37, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨37, by decide⟩)) (factsO ⟨37, by decide⟩) (kcN ⟨37, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨37, by decide⟩) (kcN ⟨37, by decide⟩) (kcLt ⟨37, by decide⟩))
  | ⟨38, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨38, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨38, by decide⟩)) (factsO ⟨38, by decide⟩) (kcN ⟨38, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨38, by decide⟩) (kcN ⟨38, by decide⟩) (kcLt ⟨38, by decide⟩))
  | ⟨39, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨39, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨39, by decide⟩)) (factsO ⟨39, by decide⟩) (kcN ⟨39, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨39, by decide⟩) (kcN ⟨39, by decide⟩) (kcLt ⟨39, by decide⟩))
  | ⟨40, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨40, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨40, by decide⟩)) (factsO ⟨40, by decide⟩) (kcN ⟨40, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨40, by decide⟩) (kcN ⟨40, by decide⟩) (kcLt ⟨40, by decide⟩))
  | ⟨41, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨41, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨41, by decide⟩)) (factsO ⟨41, by decide⟩) (kcN ⟨41, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨41, by decide⟩) (kcN ⟨41, by decide⟩) (kcLt ⟨41, by decide⟩))
  | ⟨42, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨42, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨42, by decide⟩)) (factsO ⟨42, by decide⟩) (kcN ⟨42, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨42, by decide⟩) (kcN ⟨42, by decide⟩) (kcLt ⟨42, by decide⟩))
  | ⟨43, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨43, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨43, by decide⟩)) (factsO ⟨43, by decide⟩) (kcN ⟨43, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨43, by decide⟩) (kcN ⟨43, by decide⟩) (kcLt ⟨43, by decide⟩))
  | ⟨44, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨44, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨44, by decide⟩)) (factsO ⟨44, by decide⟩) (kcN ⟨44, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨44, by decide⟩) (kcN ⟨44, by decide⟩) (kcLt ⟨44, by decide⟩))
  | ⟨45, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨45, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨45, by decide⟩)) (factsO ⟨45, by decide⟩) (kcN ⟨45, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨45, by decide⟩) (kcN ⟨45, by decide⟩) (kcLt ⟨45, by decide⟩))
  | ⟨46, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨46, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨46, by decide⟩)) (factsO ⟨46, by decide⟩) (kcN ⟨46, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨46, by decide⟩) (kcN ⟨46, by decide⟩) (kcLt ⟨46, by decide⟩))
  | ⟨47, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨47, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨47, by decide⟩)) (factsO ⟨47, by decide⟩) (kcN ⟨47, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨47, by decide⟩) (kcN ⟨47, by decide⟩) (kcLt ⟨47, by decide⟩))
  | ⟨48, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨48, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨48, by decide⟩)) (factsO ⟨48, by decide⟩) (kcN ⟨48, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨48, by decide⟩) (kcN ⟨48, by decide⟩) (kcLt ⟨48, by decide⟩))
  | ⟨49, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨49, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨49, by decide⟩)) (factsO ⟨49, by decide⟩) (kcN ⟨49, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨49, by decide⟩) (kcN ⟨49, by decide⟩) (kcLt ⟨49, by decide⟩))
  | ⟨50, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨50, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨50, by decide⟩)) (factsO ⟨50, by decide⟩) (kcN ⟨50, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨50, by decide⟩) (kcN ⟨50, by decide⟩) (kcLt ⟨50, by decide⟩))
  | ⟨51, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨51, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨51, by decide⟩)) (factsO ⟨51, by decide⟩) (kcN ⟨51, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨51, by decide⟩) (kcN ⟨51, by decide⟩) (kcLt ⟨51, by decide⟩))
  | ⟨52, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨52, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨52, by decide⟩)) (factsO ⟨52, by decide⟩) (kcN ⟨52, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨52, by decide⟩) (kcN ⟨52, by decide⟩) (kcLt ⟨52, by decide⟩))
  | ⟨53, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨53, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨53, by decide⟩)) (factsO ⟨53, by decide⟩) (kcN ⟨53, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨53, by decide⟩) (kcN ⟨53, by decide⟩) (kcLt ⟨53, by decide⟩))
  | ⟨54, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨54, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨54, by decide⟩)) (factsO ⟨54, by decide⟩) (kcN ⟨54, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨54, by decide⟩) (kcN ⟨54, by decide⟩) (kcLt ⟨54, by decide⟩))
  | ⟨55, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨55, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨55, by decide⟩)) (factsO ⟨55, by decide⟩) (kcN ⟨55, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨55, by decide⟩) (kcN ⟨55, by decide⟩) (kcLt ⟨55, by decide⟩))
  | ⟨56, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨56, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨56, by decide⟩)) (factsO ⟨56, by decide⟩) (kcN ⟨56, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨56, by decide⟩) (kcN ⟨56, by decide⟩) (kcLt ⟨56, by decide⟩))
  | ⟨57, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨57, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨57, by decide⟩)) (factsO ⟨57, by decide⟩) (kcN ⟨57, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨57, by decide⟩) (kcN ⟨57, by decide⟩) (kcLt ⟨57, by decide⟩))
  | ⟨58, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨58, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨58, by decide⟩)) (factsO ⟨58, by decide⟩) (kcN ⟨58, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨58, by decide⟩) (kcN ⟨58, by decide⟩) (kcLt ⟨58, by decide⟩))
  | ⟨59, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨59, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨59, by decide⟩)) (factsO ⟨59, by decide⟩) (kcN ⟨59, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨59, by decide⟩) (kcN ⟨59, by decide⟩) (kcLt ⟨59, by decide⟩))
  | ⟨60, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨60, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨60, by decide⟩)) (factsO ⟨60, by decide⟩) (kcN ⟨60, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨60, by decide⟩) (kcN ⟨60, by decide⟩) (kcLt ⟨60, by decide⟩))
  | ⟨61, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨61, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨61, by decide⟩)) (factsO ⟨61, by decide⟩) (kcN ⟨61, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨61, by decide⟩) (kcN ⟨61, by decide⟩) (kcLt ⟨61, by decide⟩))
  | ⟨62, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨62, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨62, by decide⟩)) (factsO ⟨62, by decide⟩) (kcN ⟨62, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨62, by decide⟩) (kcN ⟨62, by decide⟩) (kcLt ⟨62, by decide⟩))
  | ⟨63, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨63, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨63, by decide⟩)) (factsO ⟨63, by decide⟩) (kcN ⟨63, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨63, by decide⟩) (kcN ⟨63, by decide⟩) (kcLt ⟨63, by decide⟩))
  | ⟨64, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨64, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨64, by decide⟩)) (factsO ⟨64, by decide⟩) (kcN ⟨64, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨64, by decide⟩) (kcN ⟨64, by decide⟩) (kcLt ⟨64, by decide⟩))
  | ⟨65, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨65, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨65, by decide⟩)) (factsO ⟨65, by decide⟩) (kcN ⟨65, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨65, by decide⟩) (kcN ⟨65, by decide⟩) (kcLt ⟨65, by decide⟩))
  | ⟨66, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨66, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨66, by decide⟩)) (factsO ⟨66, by decide⟩) (kcN ⟨66, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨66, by decide⟩) (kcN ⟨66, by decide⟩) (kcLt ⟨66, by decide⟩))
  | ⟨67, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨67, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨67, by decide⟩)) (factsO ⟨67, by decide⟩) (kcN ⟨67, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨67, by decide⟩) (kcN ⟨67, by decide⟩) (kcLt ⟨67, by decide⟩))
  | ⟨68, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨68, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨68, by decide⟩)) (factsO ⟨68, by decide⟩) (kcN ⟨68, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨68, by decide⟩) (kcN ⟨68, by decide⟩) (kcLt ⟨68, by decide⟩))
  | ⟨69, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨69, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨69, by decide⟩)) (factsO ⟨69, by decide⟩) (kcN ⟨69, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨69, by decide⟩) (kcN ⟨69, by decide⟩) (kcLt ⟨69, by decide⟩))
  | ⟨70, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨70, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨70, by decide⟩)) (factsO ⟨70, by decide⟩) (kcN ⟨70, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨70, by decide⟩) (kcN ⟨70, by decide⟩) (kcLt ⟨70, by decide⟩))
  | ⟨71, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨71, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨71, by decide⟩)) (factsO ⟨71, by decide⟩) (kcN ⟨71, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨71, by decide⟩) (kcN ⟨71, by decide⟩) (kcLt ⟨71, by decide⟩))
  | ⟨72, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨72, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨72, by decide⟩)) (factsO ⟨72, by decide⟩) (kcN ⟨72, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨72, by decide⟩) (kcN ⟨72, by decide⟩) (kcLt ⟨72, by decide⟩))
  | ⟨73, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨73, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨73, by decide⟩)) (factsO ⟨73, by decide⟩) (kcN ⟨73, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨73, by decide⟩) (kcN ⟨73, by decide⟩) (kcLt ⟨73, by decide⟩))
  | ⟨74, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨74, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨74, by decide⟩)) (factsO ⟨74, by decide⟩) (kcN ⟨74, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨74, by decide⟩) (kcN ⟨74, by decide⟩) (kcLt ⟨74, by decide⟩))
  | ⟨75, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨75, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨75, by decide⟩)) (factsO ⟨75, by decide⟩) (kcN ⟨75, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨75, by decide⟩) (kcN ⟨75, by decide⟩) (kcLt ⟨75, by decide⟩))
  | ⟨76, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨76, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨76, by decide⟩)) (factsO ⟨76, by decide⟩) (kcN ⟨76, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨76, by decide⟩) (kcN ⟨76, by decide⟩) (kcLt ⟨76, by decide⟩))
  | ⟨77, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨77, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨77, by decide⟩)) (factsO ⟨77, by decide⟩) (kcN ⟨77, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨77, by decide⟩) (kcN ⟨77, by decide⟩) (kcLt ⟨77, by decide⟩))
  | ⟨78, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨78, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨78, by decide⟩)) (factsO ⟨78, by decide⟩) (kcN ⟨78, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨78, by decide⟩) (kcN ⟨78, by decide⟩) (kcLt ⟨78, by decide⟩))
  | ⟨79, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨79, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨79, by decide⟩)) (factsO ⟨79, by decide⟩) (kcN ⟨79, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨79, by decide⟩) (kcN ⟨79, by decide⟩) (kcLt ⟨79, by decide⟩))
  | ⟨80, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨80, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨80, by decide⟩)) (factsO ⟨80, by decide⟩) (kcN ⟨80, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨80, by decide⟩) (kcN ⟨80, by decide⟩) (kcLt ⟨80, by decide⟩))
  | ⟨81, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨81, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨81, by decide⟩)) (factsO ⟨81, by decide⟩) (kcN ⟨81, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨81, by decide⟩) (kcN ⟨81, by decide⟩) (kcLt ⟨81, by decide⟩))
  | ⟨82, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨82, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨82, by decide⟩)) (factsO ⟨82, by decide⟩) (kcN ⟨82, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨82, by decide⟩) (kcN ⟨82, by decide⟩) (kcLt ⟨82, by decide⟩))
  | ⟨83, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨83, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨83, by decide⟩)) (factsO ⟨83, by decide⟩) (kcN ⟨83, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨83, by decide⟩) (kcN ⟨83, by decide⟩) (kcLt ⟨83, by decide⟩))
  | ⟨84, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨84, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨84, by decide⟩)) (factsO ⟨84, by decide⟩) (kcN ⟨84, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨84, by decide⟩) (kcN ⟨84, by decide⟩) (kcLt ⟨84, by decide⟩))
  | ⟨85, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨85, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨85, by decide⟩)) (factsO ⟨85, by decide⟩) (kcN ⟨85, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨85, by decide⟩) (kcN ⟨85, by decide⟩) (kcLt ⟨85, by decide⟩))
  | ⟨86, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨86, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨86, by decide⟩)) (factsO ⟨86, by decide⟩) (kcN ⟨86, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨86, by decide⟩) (kcN ⟨86, by decide⟩) (kcLt ⟨86, by decide⟩))
  | ⟨87, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨87, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨87, by decide⟩)) (factsO ⟨87, by decide⟩) (kcN ⟨87, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨87, by decide⟩) (kcN ⟨87, by decide⟩) (kcLt ⟨87, by decide⟩))
  | ⟨88, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨88, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨88, by decide⟩)) (factsO ⟨88, by decide⟩) (kcN ⟨88, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨88, by decide⟩) (kcN ⟨88, by decide⟩) (kcLt ⟨88, by decide⟩))
  | ⟨89, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨89, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨89, by decide⟩)) (factsO ⟨89, by decide⟩) (kcN ⟨89, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨89, by decide⟩) (kcN ⟨89, by decide⟩) (kcLt ⟨89, by decide⟩))
  | ⟨90, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨90, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨90, by decide⟩)) (factsO ⟨90, by decide⟩) (kcN ⟨90, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨90, by decide⟩) (kcN ⟨90, by decide⟩) (kcLt ⟨90, by decide⟩))
  | ⟨91, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨91, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨91, by decide⟩)) (factsO ⟨91, by decide⟩) (kcN ⟨91, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨91, by decide⟩) (kcN ⟨91, by decide⟩) (kcLt ⟨91, by decide⟩))
  | ⟨92, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨92, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨92, by decide⟩)) (factsO ⟨92, by decide⟩) (kcN ⟨92, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨92, by decide⟩) (kcN ⟨92, by decide⟩) (kcLt ⟨92, by decide⟩))
  | ⟨93, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨93, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨93, by decide⟩)) (factsO ⟨93, by decide⟩) (kcN ⟨93, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨93, by decide⟩) (kcN ⟨93, by decide⟩) (kcLt ⟨93, by decide⟩))
  | ⟨94, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨94, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨94, by decide⟩)) (factsO ⟨94, by decide⟩) (kcN ⟨94, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨94, by decide⟩) (kcN ⟨94, by decide⟩) (kcLt ⟨94, by decide⟩))
  | ⟨95, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨95, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨95, by decide⟩)) (factsO ⟨95, by decide⟩) (kcN ⟨95, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨95, by decide⟩) (kcN ⟨95, by decide⟩) (kcLt ⟨95, by decide⟩))
  | ⟨96, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨96, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨96, by decide⟩)) (factsO ⟨96, by decide⟩) (kcN ⟨96, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨96, by decide⟩) (kcN ⟨96, by decide⟩) (kcLt ⟨96, by decide⟩))
  | ⟨97, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨97, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨97, by decide⟩)) (factsO ⟨97, by decide⟩) (kcN ⟨97, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨97, by decide⟩) (kcN ⟨97, by decide⟩) (kcLt ⟨97, by decide⟩))
  | ⟨98, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨98, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨98, by decide⟩)) (factsO ⟨98, by decide⟩) (kcN ⟨98, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨98, by decide⟩) (kcN ⟨98, by decide⟩) (kcLt ⟨98, by decide⟩))
  | ⟨99, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨99, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨99, by decide⟩)) (factsO ⟨99, by decide⟩) (kcN ⟨99, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨99, by decide⟩) (kcN ⟨99, by decide⟩) (kcLt ⟨99, by decide⟩))
  | ⟨100, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨100, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨100, by decide⟩)) (factsO ⟨100, by decide⟩) (kcN ⟨100, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨100, by decide⟩) (kcN ⟨100, by decide⟩) (kcLt ⟨100, by decide⟩))
  | ⟨101, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨101, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨101, by decide⟩)) (factsO ⟨101, by decide⟩) (kcN ⟨101, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨101, by decide⟩) (kcN ⟨101, by decide⟩) (kcLt ⟨101, by decide⟩))
  | ⟨102, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨102, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨102, by decide⟩)) (factsO ⟨102, by decide⟩) (kcN ⟨102, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨102, by decide⟩) (kcN ⟨102, by decide⟩) (kcLt ⟨102, by decide⟩))
  | ⟨103, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨103, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨103, by decide⟩)) (factsO ⟨103, by decide⟩) (kcN ⟨103, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨103, by decide⟩) (kcN ⟨103, by decide⟩) (kcLt ⟨103, by decide⟩))
  | ⟨104, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨104, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨104, by decide⟩)) (factsO ⟨104, by decide⟩) (kcN ⟨104, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨104, by decide⟩) (kcN ⟨104, by decide⟩) (kcLt ⟨104, by decide⟩))
  | ⟨105, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨105, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨105, by decide⟩)) (factsO ⟨105, by decide⟩) (kcN ⟨105, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨105, by decide⟩) (kcN ⟨105, by decide⟩) (kcLt ⟨105, by decide⟩))
  | ⟨106, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨106, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨106, by decide⟩)) (factsO ⟨106, by decide⟩) (kcN ⟨106, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨106, by decide⟩) (kcN ⟨106, by decide⟩) (kcLt ⟨106, by decide⟩))
  | ⟨107, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨107, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨107, by decide⟩)) (factsO ⟨107, by decide⟩) (kcN ⟨107, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨107, by decide⟩) (kcN ⟨107, by decide⟩) (kcLt ⟨107, by decide⟩))
  | ⟨108, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨108, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨108, by decide⟩)) (factsO ⟨108, by decide⟩) (kcN ⟨108, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨108, by decide⟩) (kcN ⟨108, by decide⟩) (kcLt ⟨108, by decide⟩))
  | ⟨109, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨109, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨109, by decide⟩)) (factsO ⟨109, by decide⟩) (kcN ⟨109, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨109, by decide⟩) (kcN ⟨109, by decide⟩) (kcLt ⟨109, by decide⟩))
  | ⟨110, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨110, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨110, by decide⟩)) (factsO ⟨110, by decide⟩) (kcN ⟨110, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨110, by decide⟩) (kcN ⟨110, by decide⟩) (kcLt ⟨110, by decide⟩))
  | ⟨111, _⟩ => NPRL1.LGT.recOK (NPRLMP1.T2M.kfMPT (tag ⟨111, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨111, by decide⟩)) (factsO ⟨111, by decide⟩) (kcN ⟨111, by decide⟩) _ (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨111, by decide⟩) (kcN ⟨111, by decide⟩) (kcLt ⟨111, by decide⟩))
  | ⟨112, _⟩ => NPMPP1.FAR.recOK_X (NPRLMP1.T2M.kfMPT (tag ⟨112, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨112, by decide⟩)) (NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNbX0.exs0).1 NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNbX0.factsP0 (kcN ⟨112, by decide⟩) (KT4X.kill (NPRLMP1.KeyMPN3LV1.KL (tag ⟨112, by decide⟩)) (kcN ⟨112, by decide⟩)) (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨112, by decide⟩) (kcN ⟨112, by decide⟩) (kcLt ⟨112, by decide⟩))
  | ⟨113, _⟩ => NPMPP1.FAR.recOK_X (NPRLMP1.T2M.kfMPT (tag ⟨113, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨113, by decide⟩)) (NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNbX0.exs0).2 NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNbX0.factsM0 (kcN ⟨113, by decide⟩) (KT4X.kill (NPRLMP1.KeyMPN3LV1.KL (tag ⟨113, by decide⟩)) (kcN ⟨113, by decide⟩)) (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨113, by decide⟩) (kcN ⟨113, by decide⟩) (kcLt ⟨113, by decide⟩))
  | ⟨114, _⟩ => NPMPP1.FAR.recOK_X (NPRLMP1.T2M.kfMPT (tag ⟨114, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨114, by decide⟩)) (NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNbX0.exs1).1 NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNbX0.factsP1 (kcN ⟨114, by decide⟩) (KT4X.kill (NPRLMP1.KeyMPN3LV1.KL (tag ⟨114, by decide⟩)) (kcN ⟨114, by decide⟩)) (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨114, by decide⟩) (kcN ⟨114, by decide⟩) (kcLt ⟨114, by decide⟩))
  | ⟨115, _⟩ => NPMPP1.FAR.recOK_X (NPRLMP1.T2M.kfMPT (tag ⟨115, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨115, by decide⟩)) (NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNbX0.exs1).2 NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNbX0.factsM1 (kcN ⟨115, by decide⟩) (KT4X.kill (NPRLMP1.KeyMPN3LV1.KL (tag ⟨115, by decide⟩)) (kcN ⟨115, by decide⟩)) (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨115, by decide⟩) (kcN ⟨115, by decide⟩) (kcLt ⟨115, by decide⟩))
  | ⟨116, _⟩ => NPMPP1.FAR.recOK_X (NPRLMP1.T2M.kfMPT (tag ⟨116, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨116, by decide⟩)) (NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNcMPX0.exs0).1 NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNcMPX0.factsP0 (kcN ⟨116, by decide⟩) (KT4X.kill (NPRLMP1.KeyMPN3LV1.KL (tag ⟨116, by decide⟩)) (kcN ⟨116, by decide⟩)) (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨116, by decide⟩) (kcN ⟨116, by decide⟩) (kcLt ⟨116, by decide⟩))
  | ⟨117, _⟩ => NPMPP1.FAR.recOK_X (NPRLMP1.T2M.kfMPT (tag ⟨117, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨117, by decide⟩)) (NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNcMPX0.exs0).2 NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNcMPX0.factsM0 (kcN ⟨117, by decide⟩) (KT4X.kill (NPRLMP1.KeyMPN3LV1.KL (tag ⟨117, by decide⟩)) (kcN ⟨117, by decide⟩)) (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨117, by decide⟩) (kcN ⟨117, by decide⟩) (kcLt ⟨117, by decide⟩))
  | ⟨118, _⟩ => NPMPP1.FAR.recOK_X (NPRLMP1.T2M.kfMPT (tag ⟨118, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨118, by decide⟩)) (NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNcPPX0.exs0).1 NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNcPPX0.factsP0 (kcN ⟨118, by decide⟩) (KT4X.kill (NPRLMP1.KeyMPN3LV1.KL (tag ⟨118, by decide⟩)) (kcN ⟨118, by decide⟩)) (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨118, by decide⟩) (kcN ⟨118, by decide⟩) (kcLt ⟨118, by decide⟩))
  | ⟨119, _⟩ => NPMPP1.FAR.recOK_X (NPRLMP1.T2M.kfMPT (tag ⟨119, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨119, by decide⟩)) (NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNcPPX0.exs0).2 NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNcPPX0.factsM0 (kcN ⟨119, by decide⟩) (KT4X.kill (NPRLMP1.KeyMPN3LV1.KL (tag ⟨119, by decide⟩)) (kcN ⟨119, by decide⟩)) (List.mem_cons_self) (NPRLMP1.KeyMPN3LV1.killAll (tag ⟨119, by decide⟩) (kcN ⟨119, by decide⟩) (kcLt ⟨119, by decide⟩))
  | ⟨n + 120, h⟩ => absurd h (by omega)

theorem cPhAll : ∀ i : Fin 120, certAny.pos (T i) (CHTail.GK.csubst (NPTL1.PT2.shF 3 7 3 (Qs i)) (NPAL1.FUV.ePhGM (NPRLMP1.FU4.eMM4 (tag i)) (NPRLMP1.FU4.eWM4 (tag i)) (NPRLMP1.FU4.eCWM4 D4.toKDataA cs (tag i)) aU)) = true := fun i => match i with
  | ⟨0, _⟩ => NPRL1.LGT.posOf (factsO ⟨0, by decide⟩) (phL (tag ⟨0, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨0, by decide⟩))
  | ⟨1, _⟩ => NPRL1.LGT.posOf (factsO ⟨1, by decide⟩) (phL (tag ⟨1, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨1, by decide⟩))
  | ⟨2, _⟩ => NPRL1.LGT.posOf (factsO ⟨2, by decide⟩) (phL (tag ⟨2, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨2, by decide⟩))
  | ⟨3, _⟩ => NPRL1.LGT.posOf (factsO ⟨3, by decide⟩) (phL (tag ⟨3, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨3, by decide⟩))
  | ⟨4, _⟩ => NPRL1.LGT.posOf (factsO ⟨4, by decide⟩) (phL (tag ⟨4, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨4, by decide⟩))
  | ⟨5, _⟩ => NPRL1.LGT.posOf (factsO ⟨5, by decide⟩) (phL (tag ⟨5, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨5, by decide⟩))
  | ⟨6, _⟩ => NPRL1.LGT.posOf (factsO ⟨6, by decide⟩) (phL (tag ⟨6, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨6, by decide⟩))
  | ⟨7, _⟩ => NPRL1.LGT.posOf (factsO ⟨7, by decide⟩) (phL (tag ⟨7, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨7, by decide⟩))
  | ⟨8, _⟩ => NPRL1.LGT.posOf (factsO ⟨8, by decide⟩) (phL (tag ⟨8, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨8, by decide⟩))
  | ⟨9, _⟩ => NPRL1.LGT.posOf (factsO ⟨9, by decide⟩) (phL (tag ⟨9, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨9, by decide⟩))
  | ⟨10, _⟩ => NPRL1.LGT.posOf (factsO ⟨10, by decide⟩) (phL (tag ⟨10, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨10, by decide⟩))
  | ⟨11, _⟩ => NPRL1.LGT.posOf (factsO ⟨11, by decide⟩) (phL (tag ⟨11, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨11, by decide⟩))
  | ⟨12, _⟩ => NPRL1.LGT.posOf (factsO ⟨12, by decide⟩) (phL (tag ⟨12, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨12, by decide⟩))
  | ⟨13, _⟩ => NPRL1.LGT.posOf (factsO ⟨13, by decide⟩) (phL (tag ⟨13, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨13, by decide⟩))
  | ⟨14, _⟩ => NPRL1.LGT.posOf (factsO ⟨14, by decide⟩) (phL (tag ⟨14, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨14, by decide⟩))
  | ⟨15, _⟩ => NPRL1.LGT.posOf (factsO ⟨15, by decide⟩) (phL (tag ⟨15, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨15, by decide⟩))
  | ⟨16, _⟩ => NPRL1.LGT.posOf (factsO ⟨16, by decide⟩) (phL (tag ⟨16, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨16, by decide⟩))
  | ⟨17, _⟩ => NPRL1.LGT.posOf (factsO ⟨17, by decide⟩) (phL (tag ⟨17, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨17, by decide⟩))
  | ⟨18, _⟩ => NPRL1.LGT.posOf (factsO ⟨18, by decide⟩) (phL (tag ⟨18, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨18, by decide⟩))
  | ⟨19, _⟩ => NPRL1.LGT.posOf (factsO ⟨19, by decide⟩) (phL (tag ⟨19, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨19, by decide⟩))
  | ⟨20, _⟩ => NPRL1.LGT.posOf (factsO ⟨20, by decide⟩) (phL (tag ⟨20, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨20, by decide⟩))
  | ⟨21, _⟩ => NPRL1.LGT.posOf (factsO ⟨21, by decide⟩) (phL (tag ⟨21, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨21, by decide⟩))
  | ⟨22, _⟩ => NPRL1.LGT.posOf (factsO ⟨22, by decide⟩) (phL (tag ⟨22, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨22, by decide⟩))
  | ⟨23, _⟩ => NPRL1.LGT.posOf (factsO ⟨23, by decide⟩) (phL (tag ⟨23, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨23, by decide⟩))
  | ⟨24, _⟩ => NPRL1.LGT.posOf (factsO ⟨24, by decide⟩) (phL (tag ⟨24, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨24, by decide⟩))
  | ⟨25, _⟩ => NPRL1.LGT.posOf (factsO ⟨25, by decide⟩) (phL (tag ⟨25, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨25, by decide⟩))
  | ⟨26, _⟩ => NPRL1.LGT.posOf (factsO ⟨26, by decide⟩) (phL (tag ⟨26, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨26, by decide⟩))
  | ⟨27, _⟩ => NPRL1.LGT.posOf (factsO ⟨27, by decide⟩) (phL (tag ⟨27, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨27, by decide⟩))
  | ⟨28, _⟩ => NPRL1.LGT.posOf (factsO ⟨28, by decide⟩) (phL (tag ⟨28, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨28, by decide⟩))
  | ⟨29, _⟩ => NPRL1.LGT.posOf (factsO ⟨29, by decide⟩) (phL (tag ⟨29, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨29, by decide⟩))
  | ⟨30, _⟩ => NPRL1.LGT.posOf (factsO ⟨30, by decide⟩) (phL (tag ⟨30, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨30, by decide⟩))
  | ⟨31, _⟩ => NPRL1.LGT.posOf (factsO ⟨31, by decide⟩) (phL (tag ⟨31, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨31, by decide⟩))
  | ⟨32, _⟩ => NPRL1.LGT.posOf (factsO ⟨32, by decide⟩) (phL (tag ⟨32, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨32, by decide⟩))
  | ⟨33, _⟩ => NPRL1.LGT.posOf (factsO ⟨33, by decide⟩) (phL (tag ⟨33, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨33, by decide⟩))
  | ⟨34, _⟩ => NPRL1.LGT.posOf (factsO ⟨34, by decide⟩) (phL (tag ⟨34, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨34, by decide⟩))
  | ⟨35, _⟩ => NPRL1.LGT.posOf (factsO ⟨35, by decide⟩) (phL (tag ⟨35, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨35, by decide⟩))
  | ⟨36, _⟩ => NPRL1.LGT.posOf (factsO ⟨36, by decide⟩) (phL (tag ⟨36, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨36, by decide⟩))
  | ⟨37, _⟩ => NPRL1.LGT.posOf (factsO ⟨37, by decide⟩) (phL (tag ⟨37, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨37, by decide⟩))
  | ⟨38, _⟩ => NPRL1.LGT.posOf (factsO ⟨38, by decide⟩) (phL (tag ⟨38, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨38, by decide⟩))
  | ⟨39, _⟩ => NPRL1.LGT.posOf (factsO ⟨39, by decide⟩) (phL (tag ⟨39, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨39, by decide⟩))
  | ⟨40, _⟩ => NPRL1.LGT.posOf (factsO ⟨40, by decide⟩) (phL (tag ⟨40, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨40, by decide⟩))
  | ⟨41, _⟩ => NPRL1.LGT.posOf (factsO ⟨41, by decide⟩) (phL (tag ⟨41, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨41, by decide⟩))
  | ⟨42, _⟩ => NPRL1.LGT.posOf (factsO ⟨42, by decide⟩) (phL (tag ⟨42, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨42, by decide⟩))
  | ⟨43, _⟩ => NPRL1.LGT.posOf (factsO ⟨43, by decide⟩) (phL (tag ⟨43, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨43, by decide⟩))
  | ⟨44, _⟩ => NPRL1.LGT.posOf (factsO ⟨44, by decide⟩) (phL (tag ⟨44, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨44, by decide⟩))
  | ⟨45, _⟩ => NPRL1.LGT.posOf (factsO ⟨45, by decide⟩) (phL (tag ⟨45, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨45, by decide⟩))
  | ⟨46, _⟩ => NPRL1.LGT.posOf (factsO ⟨46, by decide⟩) (phL (tag ⟨46, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨46, by decide⟩))
  | ⟨47, _⟩ => NPRL1.LGT.posOf (factsO ⟨47, by decide⟩) (phL (tag ⟨47, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨47, by decide⟩))
  | ⟨48, _⟩ => NPRL1.LGT.posOf (factsO ⟨48, by decide⟩) (phL (tag ⟨48, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨48, by decide⟩))
  | ⟨49, _⟩ => NPRL1.LGT.posOf (factsO ⟨49, by decide⟩) (phL (tag ⟨49, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨49, by decide⟩))
  | ⟨50, _⟩ => NPRL1.LGT.posOf (factsO ⟨50, by decide⟩) (phL (tag ⟨50, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨50, by decide⟩))
  | ⟨51, _⟩ => NPRL1.LGT.posOf (factsO ⟨51, by decide⟩) (phL (tag ⟨51, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨51, by decide⟩))
  | ⟨52, _⟩ => NPRL1.LGT.posOf (factsO ⟨52, by decide⟩) (phL (tag ⟨52, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨52, by decide⟩))
  | ⟨53, _⟩ => NPRL1.LGT.posOf (factsO ⟨53, by decide⟩) (phL (tag ⟨53, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨53, by decide⟩))
  | ⟨54, _⟩ => NPRL1.LGT.posOf (factsO ⟨54, by decide⟩) (phL (tag ⟨54, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨54, by decide⟩))
  | ⟨55, _⟩ => NPRL1.LGT.posOf (factsO ⟨55, by decide⟩) (phL (tag ⟨55, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨55, by decide⟩))
  | ⟨56, _⟩ => NPRL1.LGT.posOf (factsO ⟨56, by decide⟩) (phL (tag ⟨56, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨56, by decide⟩))
  | ⟨57, _⟩ => NPRL1.LGT.posOf (factsO ⟨57, by decide⟩) (phL (tag ⟨57, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨57, by decide⟩))
  | ⟨58, _⟩ => NPRL1.LGT.posOf (factsO ⟨58, by decide⟩) (phL (tag ⟨58, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨58, by decide⟩))
  | ⟨59, _⟩ => NPRL1.LGT.posOf (factsO ⟨59, by decide⟩) (phL (tag ⟨59, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨59, by decide⟩))
  | ⟨60, _⟩ => NPRL1.LGT.posOf (factsO ⟨60, by decide⟩) (phL (tag ⟨60, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨60, by decide⟩))
  | ⟨61, _⟩ => NPRL1.LGT.posOf (factsO ⟨61, by decide⟩) (phL (tag ⟨61, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨61, by decide⟩))
  | ⟨62, _⟩ => NPRL1.LGT.posOf (factsO ⟨62, by decide⟩) (phL (tag ⟨62, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨62, by decide⟩))
  | ⟨63, _⟩ => NPRL1.LGT.posOf (factsO ⟨63, by decide⟩) (phL (tag ⟨63, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨63, by decide⟩))
  | ⟨64, _⟩ => NPRL1.LGT.posOf (factsO ⟨64, by decide⟩) (phL (tag ⟨64, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨64, by decide⟩))
  | ⟨65, _⟩ => NPRL1.LGT.posOf (factsO ⟨65, by decide⟩) (phL (tag ⟨65, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨65, by decide⟩))
  | ⟨66, _⟩ => NPRL1.LGT.posOf (factsO ⟨66, by decide⟩) (phL (tag ⟨66, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨66, by decide⟩))
  | ⟨67, _⟩ => NPRL1.LGT.posOf (factsO ⟨67, by decide⟩) (phL (tag ⟨67, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨67, by decide⟩))
  | ⟨68, _⟩ => NPRL1.LGT.posOf (factsO ⟨68, by decide⟩) (phL (tag ⟨68, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨68, by decide⟩))
  | ⟨69, _⟩ => NPRL1.LGT.posOf (factsO ⟨69, by decide⟩) (phL (tag ⟨69, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨69, by decide⟩))
  | ⟨70, _⟩ => NPRL1.LGT.posOf (factsO ⟨70, by decide⟩) (phL (tag ⟨70, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨70, by decide⟩))
  | ⟨71, _⟩ => NPRL1.LGT.posOf (factsO ⟨71, by decide⟩) (phL (tag ⟨71, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨71, by decide⟩))
  | ⟨72, _⟩ => NPRL1.LGT.posOf (factsO ⟨72, by decide⟩) (phL (tag ⟨72, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨72, by decide⟩))
  | ⟨73, _⟩ => NPRL1.LGT.posOf (factsO ⟨73, by decide⟩) (phL (tag ⟨73, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨73, by decide⟩))
  | ⟨74, _⟩ => NPRL1.LGT.posOf (factsO ⟨74, by decide⟩) (phL (tag ⟨74, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨74, by decide⟩))
  | ⟨75, _⟩ => NPRL1.LGT.posOf (factsO ⟨75, by decide⟩) (phL (tag ⟨75, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨75, by decide⟩))
  | ⟨76, _⟩ => NPRL1.LGT.posOf (factsO ⟨76, by decide⟩) (phL (tag ⟨76, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨76, by decide⟩))
  | ⟨77, _⟩ => NPRL1.LGT.posOf (factsO ⟨77, by decide⟩) (phL (tag ⟨77, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨77, by decide⟩))
  | ⟨78, _⟩ => NPRL1.LGT.posOf (factsO ⟨78, by decide⟩) (phL (tag ⟨78, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨78, by decide⟩))
  | ⟨79, _⟩ => NPRL1.LGT.posOf (factsO ⟨79, by decide⟩) (phL (tag ⟨79, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨79, by decide⟩))
  | ⟨80, _⟩ => NPRL1.LGT.posOf (factsO ⟨80, by decide⟩) (phL (tag ⟨80, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨80, by decide⟩))
  | ⟨81, _⟩ => NPRL1.LGT.posOf (factsO ⟨81, by decide⟩) (phL (tag ⟨81, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨81, by decide⟩))
  | ⟨82, _⟩ => NPRL1.LGT.posOf (factsO ⟨82, by decide⟩) (phL (tag ⟨82, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨82, by decide⟩))
  | ⟨83, _⟩ => NPRL1.LGT.posOf (factsO ⟨83, by decide⟩) (phL (tag ⟨83, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨83, by decide⟩))
  | ⟨84, _⟩ => NPRL1.LGT.posOf (factsO ⟨84, by decide⟩) (phL (tag ⟨84, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨84, by decide⟩))
  | ⟨85, _⟩ => NPRL1.LGT.posOf (factsO ⟨85, by decide⟩) (phL (tag ⟨85, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨85, by decide⟩))
  | ⟨86, _⟩ => NPRL1.LGT.posOf (factsO ⟨86, by decide⟩) (phL (tag ⟨86, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨86, by decide⟩))
  | ⟨87, _⟩ => NPRL1.LGT.posOf (factsO ⟨87, by decide⟩) (phL (tag ⟨87, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨87, by decide⟩))
  | ⟨88, _⟩ => NPRL1.LGT.posOf (factsO ⟨88, by decide⟩) (phL (tag ⟨88, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨88, by decide⟩))
  | ⟨89, _⟩ => NPRL1.LGT.posOf (factsO ⟨89, by decide⟩) (phL (tag ⟨89, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨89, by decide⟩))
  | ⟨90, _⟩ => NPRL1.LGT.posOf (factsO ⟨90, by decide⟩) (phL (tag ⟨90, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨90, by decide⟩))
  | ⟨91, _⟩ => NPRL1.LGT.posOf (factsO ⟨91, by decide⟩) (phL (tag ⟨91, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨91, by decide⟩))
  | ⟨92, _⟩ => NPRL1.LGT.posOf (factsO ⟨92, by decide⟩) (phL (tag ⟨92, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨92, by decide⟩))
  | ⟨93, _⟩ => NPRL1.LGT.posOf (factsO ⟨93, by decide⟩) (phL (tag ⟨93, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨93, by decide⟩))
  | ⟨94, _⟩ => NPRL1.LGT.posOf (factsO ⟨94, by decide⟩) (phL (tag ⟨94, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨94, by decide⟩))
  | ⟨95, _⟩ => NPRL1.LGT.posOf (factsO ⟨95, by decide⟩) (phL (tag ⟨95, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨95, by decide⟩))
  | ⟨96, _⟩ => NPRL1.LGT.posOf (factsO ⟨96, by decide⟩) (phL (tag ⟨96, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨96, by decide⟩))
  | ⟨97, _⟩ => NPRL1.LGT.posOf (factsO ⟨97, by decide⟩) (phL (tag ⟨97, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨97, by decide⟩))
  | ⟨98, _⟩ => NPRL1.LGT.posOf (factsO ⟨98, by decide⟩) (phL (tag ⟨98, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨98, by decide⟩))
  | ⟨99, _⟩ => NPRL1.LGT.posOf (factsO ⟨99, by decide⟩) (phL (tag ⟨99, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨99, by decide⟩))
  | ⟨100, _⟩ => NPRL1.LGT.posOf (factsO ⟨100, by decide⟩) (phL (tag ⟨100, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨100, by decide⟩))
  | ⟨101, _⟩ => NPRL1.LGT.posOf (factsO ⟨101, by decide⟩) (phL (tag ⟨101, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨101, by decide⟩))
  | ⟨102, _⟩ => NPRL1.LGT.posOf (factsO ⟨102, by decide⟩) (phL (tag ⟨102, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨102, by decide⟩))
  | ⟨103, _⟩ => NPRL1.LGT.posOf (factsO ⟨103, by decide⟩) (phL (tag ⟨103, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨103, by decide⟩))
  | ⟨104, _⟩ => NPRL1.LGT.posOf (factsO ⟨104, by decide⟩) (phL (tag ⟨104, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨104, by decide⟩))
  | ⟨105, _⟩ => NPRL1.LGT.posOf (factsO ⟨105, by decide⟩) (phL (tag ⟨105, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨105, by decide⟩))
  | ⟨106, _⟩ => NPRL1.LGT.posOf (factsO ⟨106, by decide⟩) (phL (tag ⟨106, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨106, by decide⟩))
  | ⟨107, _⟩ => NPRL1.LGT.posOf (factsO ⟨107, by decide⟩) (phL (tag ⟨107, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨107, by decide⟩))
  | ⟨108, _⟩ => NPRL1.LGT.posOf (factsO ⟨108, by decide⟩) (phL (tag ⟨108, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨108, by decide⟩))
  | ⟨109, _⟩ => NPRL1.LGT.posOf (factsO ⟨109, by decide⟩) (phL (tag ⟨109, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨109, by decide⟩))
  | ⟨110, _⟩ => NPRL1.LGT.posOf (factsO ⟨110, by decide⟩) (phL (tag ⟨110, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨110, by decide⟩))
  | ⟨111, _⟩ => NPRL1.LGT.posOf (factsO ⟨111, by decide⟩) (phL (tag ⟨111, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨111, by decide⟩))
  | ⟨112, _⟩ => NPMPP1.FAR.posOf_X NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNbX0.factsP0 (phL (tag ⟨112, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨112, by decide⟩))
  | ⟨113, _⟩ => NPMPP1.FAR.posOf_X NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNbX0.factsM0 (phL (tag ⟨113, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨113, by decide⟩))
  | ⟨114, _⟩ => NPMPP1.FAR.posOf_X NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNbX0.factsP1 (phL (tag ⟨114, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨114, by decide⟩))
  | ⟨115, _⟩ => NPMPP1.FAR.posOf_X NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNbX0.factsM1 (phL (tag ⟨115, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨115, by decide⟩))
  | ⟨116, _⟩ => NPMPP1.FAR.posOf_X NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNcMPX0.factsP0 (phL (tag ⟨116, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨116, by decide⟩))
  | ⟨117, _⟩ => NPMPP1.FAR.posOf_X NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNcMPX0.factsM0 (phL (tag ⟨117, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨117, by decide⟩))
  | ⟨118, _⟩ => NPMPP1.FAR.posOf_X NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNcPPX0.factsP0 (phL (tag ⟨118, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨118, by decide⟩))
  | ⟨119, _⟩ => NPMPP1.FAR.posOf_X NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNcPPX0.factsM0 (phL (tag ⟨119, by decide⟩)) (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (phEq (tag ⟨119, by decide⟩))
  | ⟨n + 120, h⟩ => absurd h (by omega)

theorem cRAll : ∀ i : Fin 120, NPTL1.PT2.rectOK certAny (T i) (NPTL1.PT2.shF (NPRLMP1.T2M.kfMPT (tag i)).k (NPRLMP1.T2M.kfMPT (tag i)).kd.n 3 (Qs i)) (NPRLMP1.T2M.kfMPT (tag i)).k (NPRLMP1.T2M.kfMPT (tag i)).kd.n (R i) = true := fun i => match i with
  | ⟨0, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨0, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨0, by decide⟩)) (factsO ⟨0, by decide⟩) (on (tag ⟨0, by decide⟩))
  | ⟨1, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨1, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨1, by decide⟩)) (factsO ⟨1, by decide⟩) (on (tag ⟨1, by decide⟩))
  | ⟨2, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨2, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨2, by decide⟩)) (factsO ⟨2, by decide⟩) (on (tag ⟨2, by decide⟩))
  | ⟨3, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨3, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨3, by decide⟩)) (factsO ⟨3, by decide⟩) (on (tag ⟨3, by decide⟩))
  | ⟨4, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨4, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨4, by decide⟩)) (factsO ⟨4, by decide⟩) (on (tag ⟨4, by decide⟩))
  | ⟨5, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨5, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨5, by decide⟩)) (factsO ⟨5, by decide⟩) (on (tag ⟨5, by decide⟩))
  | ⟨6, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨6, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨6, by decide⟩)) (factsO ⟨6, by decide⟩) (on (tag ⟨6, by decide⟩))
  | ⟨7, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨7, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨7, by decide⟩)) (factsO ⟨7, by decide⟩) (on (tag ⟨7, by decide⟩))
  | ⟨8, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨8, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨8, by decide⟩)) (factsO ⟨8, by decide⟩) (on (tag ⟨8, by decide⟩))
  | ⟨9, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨9, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨9, by decide⟩)) (factsO ⟨9, by decide⟩) (on (tag ⟨9, by decide⟩))
  | ⟨10, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨10, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨10, by decide⟩)) (factsO ⟨10, by decide⟩) (on (tag ⟨10, by decide⟩))
  | ⟨11, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨11, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨11, by decide⟩)) (factsO ⟨11, by decide⟩) (on (tag ⟨11, by decide⟩))
  | ⟨12, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨12, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨12, by decide⟩)) (factsO ⟨12, by decide⟩) (on (tag ⟨12, by decide⟩))
  | ⟨13, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨13, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨13, by decide⟩)) (factsO ⟨13, by decide⟩) (on (tag ⟨13, by decide⟩))
  | ⟨14, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨14, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨14, by decide⟩)) (factsO ⟨14, by decide⟩) (on (tag ⟨14, by decide⟩))
  | ⟨15, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨15, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨15, by decide⟩)) (factsO ⟨15, by decide⟩) (on (tag ⟨15, by decide⟩))
  | ⟨16, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨16, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨16, by decide⟩)) (factsO ⟨16, by decide⟩) (on (tag ⟨16, by decide⟩))
  | ⟨17, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨17, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨17, by decide⟩)) (factsO ⟨17, by decide⟩) (on (tag ⟨17, by decide⟩))
  | ⟨18, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨18, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨18, by decide⟩)) (factsO ⟨18, by decide⟩) (on (tag ⟨18, by decide⟩))
  | ⟨19, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨19, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨19, by decide⟩)) (factsO ⟨19, by decide⟩) (on (tag ⟨19, by decide⟩))
  | ⟨20, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨20, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨20, by decide⟩)) (factsO ⟨20, by decide⟩) (on (tag ⟨20, by decide⟩))
  | ⟨21, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨21, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨21, by decide⟩)) (factsO ⟨21, by decide⟩) (on (tag ⟨21, by decide⟩))
  | ⟨22, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨22, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨22, by decide⟩)) (factsO ⟨22, by decide⟩) (on (tag ⟨22, by decide⟩))
  | ⟨23, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨23, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨23, by decide⟩)) (factsO ⟨23, by decide⟩) (on (tag ⟨23, by decide⟩))
  | ⟨24, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨24, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨24, by decide⟩)) (factsO ⟨24, by decide⟩) (on (tag ⟨24, by decide⟩))
  | ⟨25, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨25, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨25, by decide⟩)) (factsO ⟨25, by decide⟩) (on (tag ⟨25, by decide⟩))
  | ⟨26, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨26, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨26, by decide⟩)) (factsO ⟨26, by decide⟩) (on (tag ⟨26, by decide⟩))
  | ⟨27, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨27, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨27, by decide⟩)) (factsO ⟨27, by decide⟩) (on (tag ⟨27, by decide⟩))
  | ⟨28, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨28, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨28, by decide⟩)) (factsO ⟨28, by decide⟩) (on (tag ⟨28, by decide⟩))
  | ⟨29, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨29, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨29, by decide⟩)) (factsO ⟨29, by decide⟩) (on (tag ⟨29, by decide⟩))
  | ⟨30, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨30, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨30, by decide⟩)) (factsO ⟨30, by decide⟩) (on (tag ⟨30, by decide⟩))
  | ⟨31, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨31, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨31, by decide⟩)) (factsO ⟨31, by decide⟩) (on (tag ⟨31, by decide⟩))
  | ⟨32, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨32, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨32, by decide⟩)) (factsO ⟨32, by decide⟩) (on (tag ⟨32, by decide⟩))
  | ⟨33, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨33, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨33, by decide⟩)) (factsO ⟨33, by decide⟩) (on (tag ⟨33, by decide⟩))
  | ⟨34, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨34, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨34, by decide⟩)) (factsO ⟨34, by decide⟩) (on (tag ⟨34, by decide⟩))
  | ⟨35, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨35, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨35, by decide⟩)) (factsO ⟨35, by decide⟩) (on (tag ⟨35, by decide⟩))
  | ⟨36, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨36, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨36, by decide⟩)) (factsO ⟨36, by decide⟩) (on (tag ⟨36, by decide⟩))
  | ⟨37, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨37, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨37, by decide⟩)) (factsO ⟨37, by decide⟩) (on (tag ⟨37, by decide⟩))
  | ⟨38, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨38, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨38, by decide⟩)) (factsO ⟨38, by decide⟩) (on (tag ⟨38, by decide⟩))
  | ⟨39, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨39, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨39, by decide⟩)) (factsO ⟨39, by decide⟩) (on (tag ⟨39, by decide⟩))
  | ⟨40, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨40, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨40, by decide⟩)) (factsO ⟨40, by decide⟩) (on (tag ⟨40, by decide⟩))
  | ⟨41, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨41, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨41, by decide⟩)) (factsO ⟨41, by decide⟩) (on (tag ⟨41, by decide⟩))
  | ⟨42, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨42, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨42, by decide⟩)) (factsO ⟨42, by decide⟩) (on (tag ⟨42, by decide⟩))
  | ⟨43, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨43, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨43, by decide⟩)) (factsO ⟨43, by decide⟩) (on (tag ⟨43, by decide⟩))
  | ⟨44, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨44, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨44, by decide⟩)) (factsO ⟨44, by decide⟩) (on (tag ⟨44, by decide⟩))
  | ⟨45, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨45, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨45, by decide⟩)) (factsO ⟨45, by decide⟩) (on (tag ⟨45, by decide⟩))
  | ⟨46, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨46, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨46, by decide⟩)) (factsO ⟨46, by decide⟩) (on (tag ⟨46, by decide⟩))
  | ⟨47, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨47, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨47, by decide⟩)) (factsO ⟨47, by decide⟩) (on (tag ⟨47, by decide⟩))
  | ⟨48, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨48, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨48, by decide⟩)) (factsO ⟨48, by decide⟩) (on (tag ⟨48, by decide⟩))
  | ⟨49, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨49, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨49, by decide⟩)) (factsO ⟨49, by decide⟩) (on (tag ⟨49, by decide⟩))
  | ⟨50, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨50, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨50, by decide⟩)) (factsO ⟨50, by decide⟩) (on (tag ⟨50, by decide⟩))
  | ⟨51, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨51, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨51, by decide⟩)) (factsO ⟨51, by decide⟩) (on (tag ⟨51, by decide⟩))
  | ⟨52, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨52, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨52, by decide⟩)) (factsO ⟨52, by decide⟩) (on (tag ⟨52, by decide⟩))
  | ⟨53, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨53, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨53, by decide⟩)) (factsO ⟨53, by decide⟩) (on (tag ⟨53, by decide⟩))
  | ⟨54, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨54, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨54, by decide⟩)) (factsO ⟨54, by decide⟩) (on (tag ⟨54, by decide⟩))
  | ⟨55, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨55, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨55, by decide⟩)) (factsO ⟨55, by decide⟩) (on (tag ⟨55, by decide⟩))
  | ⟨56, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨56, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨56, by decide⟩)) (factsO ⟨56, by decide⟩) (on (tag ⟨56, by decide⟩))
  | ⟨57, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨57, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨57, by decide⟩)) (factsO ⟨57, by decide⟩) (on (tag ⟨57, by decide⟩))
  | ⟨58, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨58, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨58, by decide⟩)) (factsO ⟨58, by decide⟩) (on (tag ⟨58, by decide⟩))
  | ⟨59, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨59, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨59, by decide⟩)) (factsO ⟨59, by decide⟩) (on (tag ⟨59, by decide⟩))
  | ⟨60, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨60, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨60, by decide⟩)) (factsO ⟨60, by decide⟩) (on (tag ⟨60, by decide⟩))
  | ⟨61, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨61, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨61, by decide⟩)) (factsO ⟨61, by decide⟩) (on (tag ⟨61, by decide⟩))
  | ⟨62, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨62, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨62, by decide⟩)) (factsO ⟨62, by decide⟩) (on (tag ⟨62, by decide⟩))
  | ⟨63, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨63, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨63, by decide⟩)) (factsO ⟨63, by decide⟩) (on (tag ⟨63, by decide⟩))
  | ⟨64, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨64, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨64, by decide⟩)) (factsO ⟨64, by decide⟩) (on (tag ⟨64, by decide⟩))
  | ⟨65, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨65, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨65, by decide⟩)) (factsO ⟨65, by decide⟩) (on (tag ⟨65, by decide⟩))
  | ⟨66, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨66, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨66, by decide⟩)) (factsO ⟨66, by decide⟩) (on (tag ⟨66, by decide⟩))
  | ⟨67, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨67, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨67, by decide⟩)) (factsO ⟨67, by decide⟩) (on (tag ⟨67, by decide⟩))
  | ⟨68, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨68, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨68, by decide⟩)) (factsO ⟨68, by decide⟩) (on (tag ⟨68, by decide⟩))
  | ⟨69, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨69, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨69, by decide⟩)) (factsO ⟨69, by decide⟩) (on (tag ⟨69, by decide⟩))
  | ⟨70, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨70, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨70, by decide⟩)) (factsO ⟨70, by decide⟩) (on (tag ⟨70, by decide⟩))
  | ⟨71, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨71, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨71, by decide⟩)) (factsO ⟨71, by decide⟩) (on (tag ⟨71, by decide⟩))
  | ⟨72, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨72, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨72, by decide⟩)) (factsO ⟨72, by decide⟩) (on (tag ⟨72, by decide⟩))
  | ⟨73, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨73, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨73, by decide⟩)) (factsO ⟨73, by decide⟩) (on (tag ⟨73, by decide⟩))
  | ⟨74, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨74, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨74, by decide⟩)) (factsO ⟨74, by decide⟩) (on (tag ⟨74, by decide⟩))
  | ⟨75, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨75, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨75, by decide⟩)) (factsO ⟨75, by decide⟩) (on (tag ⟨75, by decide⟩))
  | ⟨76, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨76, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨76, by decide⟩)) (factsO ⟨76, by decide⟩) (on (tag ⟨76, by decide⟩))
  | ⟨77, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨77, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨77, by decide⟩)) (factsO ⟨77, by decide⟩) (on (tag ⟨77, by decide⟩))
  | ⟨78, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨78, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨78, by decide⟩)) (factsO ⟨78, by decide⟩) (on (tag ⟨78, by decide⟩))
  | ⟨79, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨79, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨79, by decide⟩)) (factsO ⟨79, by decide⟩) (on (tag ⟨79, by decide⟩))
  | ⟨80, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨80, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨80, by decide⟩)) (factsO ⟨80, by decide⟩) (on (tag ⟨80, by decide⟩))
  | ⟨81, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨81, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨81, by decide⟩)) (factsO ⟨81, by decide⟩) (on (tag ⟨81, by decide⟩))
  | ⟨82, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨82, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨82, by decide⟩)) (factsO ⟨82, by decide⟩) (on (tag ⟨82, by decide⟩))
  | ⟨83, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨83, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨83, by decide⟩)) (factsO ⟨83, by decide⟩) (on (tag ⟨83, by decide⟩))
  | ⟨84, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨84, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨84, by decide⟩)) (factsO ⟨84, by decide⟩) (on (tag ⟨84, by decide⟩))
  | ⟨85, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨85, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨85, by decide⟩)) (factsO ⟨85, by decide⟩) (on (tag ⟨85, by decide⟩))
  | ⟨86, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨86, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨86, by decide⟩)) (factsO ⟨86, by decide⟩) (on (tag ⟨86, by decide⟩))
  | ⟨87, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨87, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨87, by decide⟩)) (factsO ⟨87, by decide⟩) (on (tag ⟨87, by decide⟩))
  | ⟨88, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨88, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨88, by decide⟩)) (factsO ⟨88, by decide⟩) (on (tag ⟨88, by decide⟩))
  | ⟨89, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨89, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨89, by decide⟩)) (factsO ⟨89, by decide⟩) (on (tag ⟨89, by decide⟩))
  | ⟨90, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨90, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨90, by decide⟩)) (factsO ⟨90, by decide⟩) (on (tag ⟨90, by decide⟩))
  | ⟨91, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨91, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨91, by decide⟩)) (factsO ⟨91, by decide⟩) (on (tag ⟨91, by decide⟩))
  | ⟨92, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨92, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨92, by decide⟩)) (factsO ⟨92, by decide⟩) (on (tag ⟨92, by decide⟩))
  | ⟨93, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨93, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨93, by decide⟩)) (factsO ⟨93, by decide⟩) (on (tag ⟨93, by decide⟩))
  | ⟨94, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨94, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨94, by decide⟩)) (factsO ⟨94, by decide⟩) (on (tag ⟨94, by decide⟩))
  | ⟨95, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨95, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨95, by decide⟩)) (factsO ⟨95, by decide⟩) (on (tag ⟨95, by decide⟩))
  | ⟨96, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨96, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨96, by decide⟩)) (factsO ⟨96, by decide⟩) (on (tag ⟨96, by decide⟩))
  | ⟨97, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨97, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨97, by decide⟩)) (factsO ⟨97, by decide⟩) (on (tag ⟨97, by decide⟩))
  | ⟨98, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨98, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨98, by decide⟩)) (factsO ⟨98, by decide⟩) (on (tag ⟨98, by decide⟩))
  | ⟨99, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨99, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨99, by decide⟩)) (factsO ⟨99, by decide⟩) (on (tag ⟨99, by decide⟩))
  | ⟨100, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨100, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨100, by decide⟩)) (factsO ⟨100, by decide⟩) (on (tag ⟨100, by decide⟩))
  | ⟨101, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨101, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨101, by decide⟩)) (factsO ⟨101, by decide⟩) (on (tag ⟨101, by decide⟩))
  | ⟨102, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨102, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨102, by decide⟩)) (factsO ⟨102, by decide⟩) (on (tag ⟨102, by decide⟩))
  | ⟨103, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨103, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨103, by decide⟩)) (factsO ⟨103, by decide⟩) (on (tag ⟨103, by decide⟩))
  | ⟨104, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨104, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨104, by decide⟩)) (factsO ⟨104, by decide⟩) (on (tag ⟨104, by decide⟩))
  | ⟨105, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨105, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨105, by decide⟩)) (factsO ⟨105, by decide⟩) (on (tag ⟨105, by decide⟩))
  | ⟨106, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨106, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨106, by decide⟩)) (factsO ⟨106, by decide⟩) (on (tag ⟨106, by decide⟩))
  | ⟨107, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨107, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨107, by decide⟩)) (factsO ⟨107, by decide⟩) (on (tag ⟨107, by decide⟩))
  | ⟨108, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨108, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨108, by decide⟩)) (factsO ⟨108, by decide⟩) (on (tag ⟨108, by decide⟩))
  | ⟨109, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨109, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨109, by decide⟩)) (factsO ⟨109, by decide⟩) (on (tag ⟨109, by decide⟩))
  | ⟨110, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨110, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨110, by decide⟩)) (factsO ⟨110, by decide⟩) (on (tag ⟨110, by decide⟩))
  | ⟨111, _⟩ => NPRL1.LGT.rectOKK (NPRLMP1.T2M.kfMPT (tag ⟨111, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨111, by decide⟩)) (factsO ⟨111, by decide⟩) (on (tag ⟨111, by decide⟩))
  | ⟨112, _⟩ => NPMPP1.FAR.rectOKK_X (NPRLMP1.T2M.kfMPT (tag ⟨112, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨112, by decide⟩)) NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNbX0.factsP0 (on (tag ⟨112, by decide⟩))
  | ⟨113, _⟩ => NPMPP1.FAR.rectOKK_X (NPRLMP1.T2M.kfMPT (tag ⟨113, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨113, by decide⟩)) NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNbX0.factsM0 (on (tag ⟨113, by decide⟩))
  | ⟨114, _⟩ => NPMPP1.FAR.rectOKK_X (NPRLMP1.T2M.kfMPT (tag ⟨114, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨114, by decide⟩)) NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNbX0.factsP1 (on (tag ⟨114, by decide⟩))
  | ⟨115, _⟩ => NPMPP1.FAR.rectOKK_X (NPRLMP1.T2M.kfMPT (tag ⟨115, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨115, by decide⟩)) NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNbX0.factsM1 (on (tag ⟨115, by decide⟩))
  | ⟨116, _⟩ => NPMPP1.FAR.rectOKK_X (NPRLMP1.T2M.kfMPT (tag ⟨116, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨116, by decide⟩)) NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNcMPX0.factsP0 (on (tag ⟨116, by decide⟩))
  | ⟨117, _⟩ => NPMPP1.FAR.rectOKK_X (NPRLMP1.T2M.kfMPT (tag ⟨117, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨117, by decide⟩)) NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNcMPX0.factsM0 (on (tag ⟨117, by decide⟩))
  | ⟨118, _⟩ => NPMPP1.FAR.rectOKK_X (NPRLMP1.T2M.kfMPT (tag ⟨118, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨118, by decide⟩)) NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNcPPX0.factsP0 (on (tag ⟨118, by decide⟩))
  | ⟨119, _⟩ => NPMPP1.FAR.rectOKK_X (NPRLMP1.T2M.kfMPT (tag ⟨119, by decide⟩)) (NPRLMP1.KeyMPN3LV1.keyAll (tag ⟨119, by decide⟩)) NPMPY.W14881r16_7441r8Q8504_8528T1008_1012_PNcPPX0.factsM0 (on (tag ⟨119, by decide⟩))
  | ⟨n + 120, h⟩ => absurd h (by omega)

theorem hqTAll : ∀ i : Fin 120, NPTL1.PT.qchkK 3 (cenT i) (widT i) (NPRLMP1.FNM.LK (14881 / 16384 : ℚ) (1063 / 1250 : ℚ) (63 / 64 : ℚ) (tag i)) (NPRLMP1.FNM.HK (7441 / 8192 : ℚ) (533 / 625 : ℚ) (253 / 256 : ℚ) (tag i)) = true := by decide +kernel

noncomputable def Rj (i : Nat) : NPTL1.PT2.RectZ := NPRL1.LGT.rectOf (on (tagL.getD i 0)) (if i < 112 then KT4X.rcC (RcL.getD i r000) else extB.getD (i - 112) 0)
noncomputable def LNL : List Int := [(1048576), (1048576), (1048576), (1048576), (1048576), (1048576), (1048576), (1048576), (1048576), (1048576), (1048576), (1048576)]
noncomputable def LDL : List Int := [(4838179638), (1143674407), (83264329), (2717253487), (197827535), (4435877), (60928840), (1867031), (25644554), (14402680), (2491309), (34219296)]
noncomputable def LNg : Nat → Int := fun g => LNL.getD g 0
noncomputable def LDg : Nat → Int := fun g => LDL.getD g 0
noncomputable def M0L : List Int := [(1048576), (377), (211), (588671), (247618), (441072), (896), (12606), (5302), (17609), (41862), (330480), (74568), (185532), (177274), (785663), (31366)]
noncomputable def M1L : List Int := [(1048576), (405), (228), (588909), (247868), (441339), (962), (13206), (5558), (18046), (42876), (330748), (76341), (185757), (181378), (785822), (32132)]
noncomputable def M0g : Nat → Int := fun k => M0L.getD k 0
noncomputable def M1g : Nat → Int := fun k => M1L.getD k 0

noncomputable def check (i j : Nat) : Bool :=
  NPRL1.PSC.pairM3 (Rj i) (Rj j) (decide (tagL.getD i 0 = tagL.getD j 0))
    (NPRLMP1.FNM.commMP (tagL.getD i 0) (tagL.getD j 0)) GBC146C1.NPAK.sgC (NPRLMP1.T2M.kfMPT (tagL.getD j 0)).kd.n
    (NPRLMP1.FNM.tieMPg LNg LDg (tagL.getD i 0) (tagL.getD j 0)) (NPRLMP1.FNM.tieAMP 7665373446049989296239618 (tagL.getD i 0) (tagL.getD j 0))
    (NPRL1.PSC.NPF.tieSF M0g M1g (tagL.getD i 0) (tagL.getD j 0))

theorem pairsOK : pairsB 120 check = true := by decide +kernel

/-- **the MP order-4 N piece** from light records (kt4Fast1), pairM3 -/
noncomputable def piece : RGK1.D3G.PieceC (LeadCoreS 1) :=
  NPRLMP1.PieceNRM5M3LV1.pieceMP5kU43M3L certAny (14881 / 16384 : ℚ) (7441 / 8192 : ℚ) (1063 / 1250 : ℚ) (533 / 625 : ℚ) (63 / 64 : ℚ) (253 / 256 : ℚ) (by decide +kernel)
    D4 cs hcs rfl rfl hUq (by decide +kernel) aU (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) LNg LDg (by decide +kernel)
    (by decide +kernel) 7665373446049989296239618 (by decide +kernel) M0g M1g (by decide +kernel) 120 tag kc T Qs cenT widT hqTAll okAll cPhAll R cRAll
    (fun i j h => pairs_of_pairsB 120 check pairsOK i j h) (by norm_num)

end

end NPAMC2.MPN11.N2.W14881r16_7441r8Q8504_8528T1008_1012

#print axioms NPAMC2.MPN11.N2.W14881r16_7441r8Q8504_8528T1008_1012.piece

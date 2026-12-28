import LK1EF.KillV1
import LK1EF.GlueYKV1
import LK1EF.Tab.T6_0
import LK1EF.Tab.T7_0
import LK1EF.Tab.T7_1
import LK1EF.Tab.T8_0
import LK1EF.Tab.T9_0
import MinkACoreK1AtomsQV1
import MinkACoreK1Gen2SH2T0V1
import MinkACoreK1LGV1
import MinkACoreK1LGPV1
import MinkACoreK1LGP2SH2V1
import MinkACoreK1AtomsR5hkV1
import MinkACoreK1HS1PGV1
import MinkACoreK1Gen2SH2V1
import LK1Real.RealFilterV1

section

set_option autoImplicit false
set_option maxRecDepth 100000

/-! # LK1RN.R104191r14 (arcProd1 mk_ebp_v2): stage-1 producer of a zeta-1 corner sub-record for the E_B residual (ebEng1 EBGTPS
via ssgc3's EBD1.Arc.hS1_arcPlC): record dP, sc, slab box B0, stage-1 tree t1, literal outs (slots 0-7, 50-52, 54, 86, 91-93), hok1, h11.
Standard axioms only. -/

namespace LK1RN.R104191r14

open HA1.GK HA1.GK.TM2 L8B.F1.Iv MinkALeaf MinkA.CoreK1.R5 RCF2.EC

/-- the tight record (original lift; the leaves use `RCF2.EP.dS dP sigma`) -/
noncomputable def dP : RG.Eng.PCert where
  pc := fun t => if t = 0 then 8620195796526504506720681 else 8916092580627127434601167
  h := fun t => if t = 0 then 5384254409524118457747 else 5576039983694455833099
  P := fun a => if a = 0 then [(0, 0, (-89065480154384241287725)), (0, 1, (-17218316215829127085893)), (0, 2, 1349932374848511617055), (1, 0, 30302565834189473423084), (1, 1, 2045901520425812481564), (2, 0, (-5313084199438571350580))] else if a = 1 then [(0, 0, 105459450260232197325179), (0, 1, 29361154810472904021341), (0, 2, 771891490464556232685), (1, 0, (-46862201514759675515424)), (1, 1, (-9256081221082294410613)), (2, 0, 11307820838490485737503)] else if a = 2 then [(0, 0, 3955471022301943173154111), (0, 1, (-60557585262464265419685)), (0, 2, 44853975932629646636100), (1, 0, 333323173684388527153817), (1, 1, (-95800299228329648421994)), (2, 0, 42149992519254687993957)] else if a = 3 then [(0, 0, 11378197747808553436814896), (0, 1, (-3825220437351707777325293)), (0, 2, (-20985324260512309355774813)), (1, 0, 5750208599245681789469585), (1, 1, 40163808377408440825948714), (2, 0, (-19158365671417972829770657))] else if a = 4 then [(0, 0, (-854832583435972413200135)), (0, 1, (-3816946630765469538143)), (0, 2, (-192679117910301706468)), (1, 0, (-678082232584283387116)), (1, 1, 1466111781098566542798), (2, 0, (-663366880736351295199))] else if a = 5 then [(0, 0, 8778082151612331400764621), (0, 1, (-554524123334120959097041)), (0, 2, (-21943603904565279368419840)), (1, 0, 2021973220588876337286361), (1, 1, 42869898942684434566011842), (2, 0, (-20907904651595898880523396))] else if a = 6 then [(0, 0, (-4683081450062226735453100)), (0, 1, (-500858446690771977359964)), (0, 2, (-41212246697973043190908)), (1, 0, 188698426440056869531205), (1, 1, 120498421132699250767606), (2, 0, (-68827403754621906416251))] else if a = 7 then [(0, 0, 4692738548117641383292223), (0, 1, 552593561309168058250944), (0, 2, 43153820965506212491154), (1, 0, (-242107893077216875679011)), (1, 1, (-135043050501963162592295)), (2, 0, 81661061875861814683870)] else if a = 8 then [(0, 0, 2229679832709906552371633), (0, 1, (-57678980513387047238787)), (0, 2, 27901288040633723895463), (1, 0, 225335192210263823196706), (1, 1, (-54346718310722400003565)), (2, 0, 19612344772672503517215)] else if a = 9 then [(0, 0, 6304043032190015530602743), (0, 1, (-17162718330178662335121826)), (0, 2, 30603567612387361721760940), (1, 0, 17965995232843128418639614), (1, 1, (-64429978790934508224793843)), (2, 0, 33811502237767287624746117)] else if a = 10 then [(0, 0, (-216878869339363166116636)), (0, 1, 1536150624999574522729), (0, 2, (-102307235626956737681)), (1, 0, (-5288222861790606245872)), (1, 1, (-72219057548620033100)), (2, 0, 779967426755102412120)] else if a = 11 then [(0, 0, 6748464916696408612874395), (0, 1, (-14837499645906893236221539)), (0, 2, 22481216405739573405038192), (1, 0, 15781892408325625075915727), (1, 1, (-47885554954087935840411140)), (2, 0, 25394458685634527804838132)] else []
  rR := fun j => if j = 0 then 243508294642365 else if j = 1 then 109834260376555534 else if j = 2 then 158721974379772321 else if j = 3 then 90935983852036352843 else if j = 4 then 32075472494008111 else if j = 5 then 73134374845872285017 else 0
  rI := fun j => if j = 0 then 3913905771635776 else if j = 1 then 296440923862846857 else if j = 2 then 183366268020870608 else if j = 3 then 25059507159976749007 else if j = 4 then 75401218238714849 else if j = 5 then 5015035178771980863 else 0

noncomputable def sc : Int × Int × Int := (4835703278458516698824704, 1208925819614629174706176, 1208925819614629174706176)
noncomputable def Tn : Int := 138699935160625299940442112
noncomputable def t0n : Int := 6044629098073145873530
noncomputable def Un : Int := 10537147228211537980574
noncomputable def B0 : BoxL := ([8620195796526504506720681, 8916092580627127434601167, 350225809942358071912379, 0], [5384254409524118457747, 5576039983694455833099, 72898226922762139234784, 0])
noncomputable def t1 : Tr := Tr.lf

-- stage-1 literals per stage-1 leaf
set_option maxHeartbeats 0 in
noncomputable def outsL : List (List (Nat × CTM)) := [
  [(0, ((⟨8620195796526504506720681, fun t => if t = 0 then 1208925819614629174706176 else if t = 1 then 0 else 0, fun s t => if s = 0 ∧ t = 0 then 0 else if s = 0 ∧ t = 1 then 0 else if s = 1 ∧ t = 1 then 0 else 0, 1024⟩ : TM),
     (⟨0, fun t => if t = 0 then 0 else if t = 1 then 0 else 0, fun s t => if s = 0 ∧ t = 0 then 0 else if s = 0 ∧ t = 1 then 0 else if s = 1 ∧ t = 1 then 0 else 0, 1024⟩ : TM))),
   (1, ((⟨8916092580627127434601167, fun t => if t = 0 then 0 else if t = 1 then 1208925819614629174706176 else 0, fun s t => if s = 0 ∧ t = 0 then 0 else if s = 0 ∧ t = 1 then 0 else if s = 1 ∧ t = 1 then 0 else 0, 1024⟩ : TM),
     (⟨0, fun t => if t = 0 then 0 else if t = 1 then 0 else 0, fun s t => if s = 0 ∧ t = 0 then 0 else if s = 0 ∧ t = 1 then 0 else if s = 1 ∧ t = 1 then 0 else 0, 1024⟩ : TM))),
   (2, ((⟨(-89065480154384241287725), fun t => if t = 0 then 30302565834189473423084 else if t = 1 then (-17218316215829127085893) else 0, fun s t => if s = 0 ∧ t = 0 then (-5313084199438571350580) else if s = 0 ∧ t = 1 then 2045901520425812481564 else if s = 1 ∧ t = 1 then 1349932374848511617055 else 0, 243508294643393⟩ : TM),
     (⟨(-4683081450062226735453100), fun t => if t = 0 then 188698426440056869531205 else if t = 1 then (-500858446690771977359964) else 0, fun s t => if s = 0 ∧ t = 0 then (-68827403754621906416251) else if s = 0 ∧ t = 1 then 120498421132699250767606 else if s = 1 ∧ t = 1 then (-41212246697973043190908) else 0, 3913905771636804⟩ : TM))),
   (3, ((⟨105459450260232197325179, fun t => if t = 0 then (-46862201514759675515424) else if t = 1 then 29361154810472904021341 else 0, fun s t => if s = 0 ∧ t = 0 then 11307820838490485737503 else if s = 0 ∧ t = 1 then (-9256081221082294410613) else if s = 1 ∧ t = 1 then 771891490464556232685 else 0, 109834260376556562⟩ : TM),
     (⟨4692738548117641383292223, fun t => if t = 0 then (-242107893077216875679011) else if t = 1 then 552593561309168058250944 else 0, fun s t => if s = 0 ∧ t = 0 then 81661061875861814683870 else if s = 0 ∧ t = 1 then (-135043050501963162592295) else if s = 1 ∧ t = 1 then 43153820965506212491154 else 0, 296440923862847885⟩ : TM))),
   (4, ((⟨3955471022301943173154111, fun t => if t = 0 then 333323173684388527153817 else if t = 1 then (-60557585262464265419685) else 0, fun s t => if s = 0 ∧ t = 0 then 42149992519254687993957 else if s = 0 ∧ t = 1 then (-95800299228329648421994) else if s = 1 ∧ t = 1 then 44853975932629646636100 else 0, 158721974379773349⟩ : TM),
     (⟨2229679832709906552371633, fun t => if t = 0 then 225335192210263823196706 else if t = 1 then (-57678980513387047238787) else 0, fun s t => if s = 0 ∧ t = 0 then 19612344772672503517215 else if s = 0 ∧ t = 1 then (-54346718310722400003565) else if s = 1 ∧ t = 1 then 27901288040633723895463 else 0, 183366268020871636⟩ : TM))),
   (5, ((⟨11378197747808553436814896, fun t => if t = 0 then 5750208599245681789469585 else if t = 1 then (-3825220437351707777325293) else 0, fun s t => if s = 0 ∧ t = 0 then (-19158365671417972829770657) else if s = 0 ∧ t = 1 then 40163808377408440825948714 else if s = 1 ∧ t = 1 then (-20985324260512309355774813) else 0, 90935983852036353871⟩ : TM),
     (⟨6304043032190015530602743, fun t => if t = 0 then 17965995232843128418639614 else if t = 1 then (-17162718330178662335121826) else 0, fun s t => if s = 0 ∧ t = 0 then 33811502237767287624746117 else if s = 0 ∧ t = 1 then (-64429978790934508224793843) else if s = 1 ∧ t = 1 then 30603567612387361721760940 else 0, 25059507159976750035⟩ : TM))),
   (6, ((⟨(-854832583435972413200135), fun t => if t = 0 then (-678082232584283387116) else if t = 1 then (-3816946630765469538143) else 0, fun s t => if s = 0 ∧ t = 0 then (-663366880736351295199) else if s = 0 ∧ t = 1 then 1466111781098566542798 else if s = 1 ∧ t = 1 then (-192679117910301706468) else 0, 32075472494009139⟩ : TM),
     (⟨(-216878869339363166116636), fun t => if t = 0 then (-5288222861790606245872) else if t = 1 then 1536150624999574522729 else 0, fun s t => if s = 0 ∧ t = 0 then 779967426755102412120 else if s = 0 ∧ t = 1 then (-72219057548620033100) else if s = 1 ∧ t = 1 then (-102307235626956737681) else 0, 75401218238715877⟩ : TM))),
   (7, ((⟨8778082151612331400764621, fun t => if t = 0 then 2021973220588876337286361 else if t = 1 then (-554524123334120959097041) else 0, fun s t => if s = 0 ∧ t = 0 then (-20907904651595898880523396) else if s = 0 ∧ t = 1 then 42869898942684434566011842 else if s = 1 ∧ t = 1 then (-21943603904565279368419840) else 0, 73134374845872286045⟩ : TM),
     (⟨6748464916696408612874395, fun t => if t = 0 then 15781892408325625075915727 else if t = 1 then (-14837499645906893236221539) else 0, fun s t => if s = 0 ∧ t = 0 then 25394458685634527804838132 else if s = 0 ∧ t = 1 then (-47885554954087935840411140) else if s = 1 ∧ t = 1 then 22481216405739573405038192 else 0, 5015035178771981891⟩ : TM))),
   (50, ((⟨8698000480391258665, fun t => if t = 0 then (-408454795023429827859) else if t = 1 then 409564566397260614263 else 0, fun s t => if s = 0 ∧ t = 0 then 530526121628065656072 else if s = 0 ∧ t = 1 then (-835559866027922623307) else if s = 1 ∧ t = 1 then 302750518554449704782 else 0, 45466456322318024⟩ : TM),
     (⟨(-127248288638188851074), fun t => if t = 0 then 395960304373001283203 else if t = 1 then (-317923589467378299686) else 0, fun s t => if s = 0 ∧ t = 0 then (-134581052802084102232) else if s = 0 ∧ t = 1 then 26030070365834602960 else if s = 1 ∧ t = 1 then 79170910002818033772 else 0, 45736589172303913⟩ : TM))),
   (51, ((⟨62020734409622607312, fun t => if t = 0 then (-2903772103148006570957) else if t = 1 then 2920383282730529255159 else 0, fun s t => if s = 0 ∧ t = 0 then 3374439878417805698368 else if s = 0 ∧ t = 1 then (-5548360666084049459025) else if s = 1 ∧ t = 1 then 2158750111128577075651 else 0, 324551192227938422⟩ : TM),
     (⟨(-907338684505695108896), fun t => if t = 0 then 2696130363689336690127 else if t = 1 then (-2266941068738961544634) else 0, fun s t => if s = 0 ∧ t = 0 then (-563664353181627068744) else if s = 0 ∧ t = 1 then (-132317244139768499522) else if s = 1 ∧ t = 1 then 564524915044846702175 else 0, 326348338308585954⟩ : TM))),
   (52, ((⟨64149657730222933073, fun t => if t = 0 then (-3012443533211065566143) else if t = 1 then 3029326340527296624036 else 0, fun s t => if s = 0 ∧ t = 0 then 3912746291070811498473 else if s = 0 ∧ t = 1 then (-6570891729769501259342) else if s = 1 ∧ t = 1 then 2642415919613308447175 else 0, 335692192931451440⟩ : TM),
     (⟨(-938483986210269841703), fun t => if t = 0 then 2920293929339992047677 else if t = 1 then (-2472004361562528408882) else 0, fun s t => if s = 0 ∧ t = 0 then (-992564727225492818844) else if s = 0 ∧ t = 1 then 587937771887097785256 else if s = 1 ∧ t = 1 then 265979204090826124415 else 0, 337550860914878112⟩ : TM))),
   (54, ((⟨1056497073849543046804, fun t => if t = 0 then 897351431904722667371 else if t = 1 then (-1395330779280282945673) else 0, fun s t => if s = 0 ∧ t = 0 then (-135187124975634490345) else if s = 0 ∧ t = 1 then 129207329837753317489 else if s = 1 ∧ t = 1 then 155996306363982513384 else 0, 10389971204282495177⟩ : TM),
     (⟨(-21606662523379512106028), fun t => if t = 0 then 2658341698609888445398 else if t = 1 then 1714613014999026892022 else 0, fun s t => if s = 0 ∧ t = 0 then 712889064811818654601 else if s = 0 ∧ t = 1 then (-2188287444795677898969) else if s = 1 ∧ t = 1 then 745709654380099114311 else 0, 10565589852056918831⟩ : TM))),
   (86, ((⟨(-480722035805768607888810589336), fun t => if t = 0 then (-5434069846625146679574206358134) else if t = 1 then 5106387483236359920957120392404 else 0, fun s t => if s = 0 ∧ t = 0 then (-19898131334627716839984461265892) else if s = 0 ∧ t = 1 then 35468600278516052736248741757301 else if s = 1 ∧ t = 1 then (-15654179221191417754328273135249) else 0, 6814496310037381310189830317⟩ : TM),
     (⟨625055790704860935162980614949, fun t => if t = 0 then 501855108226849469908711811153 else if t = 1 then 10620278833595468846241341376 else 0, fun s t => if s = 0 ∧ t = 0 then (-17543632469175711528166250109420) else if s = 0 ∧ t = 1 then 36050071323106697618363022754279 else if s = 1 ∧ t = 1 then (-18334059464214454546481485738199) else 0, 6831100023860586757858062703⟩ : TM))),
   (91, ((⟨(-1564598685328661235330), fun t => if t = 0 then (-710790996099936190419) else if t = 1 then 1426353702732816969364 else 0, fun s t => if s = 0 ∧ t = 0 then 98562035338298225530 else if s = 0 ∧ t = 1 then (-142032167947667235150) else if s = 1 ∧ t = 1 then (-167605970347633931533) else 0, 21581891656886151773⟩ : TM),
     (⟨21477538854187865376703, fun t => if t = 0 then (-2257565771004589266309) else if t = 1 then (-2046762722943065192654) else 0, fun s t => if s = 0 ∧ t = 0 then (-790034501916755708605) else if s = 0 ∧ t = 1 then 2153395234472459852455 else if s = 1 ∧ t = 1 then (-657294941946363443905) else 0, 21898756707987417227⟩ : TM))),
   (92, ((⟨(-922381912227368146732), fun t => if t = 0 then 1643722407848910082670 else if t = 1 then (-1291093744300608077281) else 0, fun s t => if s = 0 ∧ t = 0 then (-5163966043512698383906) else if s = 0 ∧ t = 1 then 9461869079260000258971 else if s = 1 ∧ t = 1 then (-4386222218480861118265) else 0, 23017442985065572161⟩ : TM),
     (⟨22971460966135417767177, fun t => if t = 0 then (-9104808661840460211147) else if t = 1 then 4118636644929598965158 else 0, fun s t => if s = 0 ∧ t = 0 then 3669945814226391530089 else if s = 0 ∧ t = 1 then (-3673539525717244218656) else if s = 1 ∧ t = 1 then 914892392328446046739 else 0, 23349885498107544030⟩ : TM))),
   (93, ((⟨(-52677525506601753464), fun t => if t = 0 then (-132013888391918866757) else if t = 1 then 170118593000667490998 else 0, fun s t => if s = 0 ∧ t = 0 then 398975202026600827441 else if s = 0 ∧ t = 1 then (-738078128042110699568) else if s = 1 ∧ t = 1 then 322964943590674113523 else 0, 57902023516194092⟩ : TM),
     (⟨(-105641446128297394992), fun t => if t = 0 then 529709603279057962469 else if t = 1 then (-466887582519104650455) else 0, fun s t => if s = 0 ∧ t = 0 then (-456349213507747987532) else if s = 0 ∧ t = 1 then 591005210924168829658 else if s = 1 ∧ t = 1 then (-157816366800931595788) else 0, 57972224151398749⟩ : TM)))]]
noncomputable def outsOf (i : Nat) : List (Nat × CTM) := outsL.getD i []
set_option maxHeartbeats 0 in
theorem len1 : (leafBoxes t1 B0).length = 1 := by rfl
set_option maxHeartbeats 0 in
theorem s1_0 : Rcp2.stage1P2 false (RCF2.EP.dS dP false) 2 (oOf (kdOfP (RCF2.EP.dS dP false)) ((leafBoxes t1 B0).getD 0 ([], []))) (hbOf ((leafBoxes t1 B0).getD 0 ([], []))) (rest1K1 sc ((leafBoxes t1 B0).getD 0 ([], []))) 24
    LK1EF.atqYKGc.ps (outsOf 0) = true := by decide +kernel

theorem hok1 : ∀ i < (leafBoxes t1 B0).length,
    Rcp2.stage1P2 false (RCF2.EP.dS dP false) 2 (oOf (kdOfP (RCF2.EP.dS dP false)) ((leafBoxes t1 B0).getD i ([], [])))
      (hbOf ((leafBoxes t1 B0).getD i ([], []))) (rest1K1 sc ((leafBoxes t1 B0).getD i ([], []))) 24
      LK1EF.atqYKGc.ps (outsOf i) = true := by
  intro i hi
  rw [len1] at hi
  interval_cases i
  · exact s1_0


theorem h11 : ∀ i < (leafBoxes t1 B0).length, ∀ sL ∈ outsOf i, sL.1 ≠ 11 := by
  intro i hi
  rw [len1] at hi
  interval_cases i <;> decide +kernel

end LK1RN.R104191r14


end

section

/-! mass-reality leaf filter for `LK1RN.R104191r14` (lamK1EB1 keep_mod_v1.py): 1 of 1 stage-1 leaves can hold a real m5 / m1 -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace LK1RN.R104191r14K

open HA1.GK HA1.GK.TM2 L8B.F1.Iv MinkALeaf

def keep : List Nat := [0]
noncomputable def b1 (j : Nat) : BoxL := (leafBoxes LK1RN.R104191r14.t1 LK1RN.R104191r14.B0).getD (keep.getD j 0) ([], [])
noncomputable def outs (j : Nat) : List (Nat × CTM) := LK1RN.R104191r14.outsOf (keep.getD j 0)

theorem hdead : ∀ i < (leafBoxes LK1RN.R104191r14.t1 LK1RN.R104191r14.B0).length, i ∉ keep →
    LK1Real.leafDead ((leafBoxes LK1RN.R104191r14.t1 LK1RN.R104191r14.B0).getD i ([], [])) (LK1RN.R104191r14.outsOf i) = true := by
  intro i hi hk
  rw [LK1RN.R104191r14.len1] at hi
  interval_cases i <;> first | exact absurd (by decide) hk | decide +kernel

end LK1RN.R104191r14K


end

section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
/-! row R104191r14: B01835.jsonl line 10, sigma 0, s in [0.2294, 0.35]; fast E_A leaf (lamK1EB1 ef_row_v1.py) -/
namespace LK1EN.R104191r14
open HA1.GK HA1.GK.TM2 L8B.F1.Iv MinkALeaf MinkALeaf.Rcp2 MinkA.CoreK1 MinkA.CoreK1.R5 RCF2.EC E1D.EBC RK1.F3D LK1EF
noncomputable def L0 : LD := ⟨5384254409524118457747, 5576039983694455833099, (⟨⟨0, 1564598685328661235330⟩, ⟨0, 710790996099936190419⟩, ⟨1426353702732816969364, 0⟩, zz, ⟨98562035338298225530, 0⟩, ⟨0, 142032167947667235150⟩, zz, ⟨0, 167605970347633931533⟩, zz, zz, 21581891656886151773⟩, ⟨⟨21477538854187865376703, 0⟩, ⟨0, 2257565771004589266309⟩, ⟨0, 2046762722943065192654⟩, zz, ⟨0, 790034501916755708605⟩, ⟨2153395234472459852455, 0⟩, zz, ⟨0, 657294941946363443905⟩, zz, zz, 21898756707987417227⟩), (⟨⟨0, 922381912227368146732⟩, ⟨1643722407848910082670, 0⟩, ⟨0, 1291093744300608077281⟩, zz, ⟨0, 5163966043512698383906⟩, ⟨9461869079260000258971, 0⟩, zz, ⟨0, 4386222218480861118265⟩, zz, zz, 23017442985065572161⟩, ⟨⟨22971460966135417767177, 0⟩, ⟨0, 9104808661840460211147⟩, ⟨4118636644929598965158, 0⟩, zz, ⟨3669945814226391530089, 0⟩, ⟨0, 3673539525717244218656⟩, zz, ⟨914892392328446046739, 0⟩, zz, zz, 23349885498107544030⟩), (⟨⟨0, 76875893587673130570029068289456798969⟩, ⟨0, 638546032540050615830394187042328360408⟩, ⟨483913373375651382835603406759924693100, 0⟩, zz, ⟨8959492471607961772515242535296072947233, 0⟩, ⟨0, 19551318916795418867734840401389013997904⟩, zz, ⟨10449078096692201762281248917493084803371, 0⟩, zz, zz, 5143970951615761896705812730259947916⟩, ⟨⟨0, 36172425998439856875450057254182384925⟩, ⟨0, 1701284592009544534167642188627727421401⟩, ⟨1647347861860013441107485151664328416270, 0⟩, zz, ⟨0, 19982917457975343224923618198352612599811⟩, ⟨36791053349371857796620901879070786463494, 0⟩, zz, ⟨0, 16839760681962759098007373471187055412017⟩, zz, zz, 5111419691231864436916344813079699382⟩)⟩
theorem lo0 : LeafOK (LK1RN.R104191r14K.b1 0) (LK1RN.R104191r14K.outs 0) L0 := chkLeaf_sound (hq := 15) (g := (⟨⟨0, 305870535668030855515⟩, ⟨0, 373830695034430845658⟩, ⟨492627510662439170396, 0⟩, zz, ⟨0, 185582307230338753508⟩, ⟨563931011818951337256, 0⟩, zz, ⟨0, 409489431419619592806⟩, zz, zz, 0⟩, ⟨⟨0, 13398413403196917191⟩, ⟨77078985052771367997, 0⟩, ⟨0, 71860612427843399696⟩, zz, ⟨101644959306152854016, 0⟩, ⟨0, 243659509338601672670⟩, zz, ⟨140913040325732253973, 0⟩, zz, zz, 0⟩)) (by decide +kernel)
theorem c0_000 : CaseOK L0 false false false 277327583019595932677595 423124036865120211147163 := caseOK_of _ _ _ _ _ _ [(LK1EF.Tab.e7_29, 19), (LK1EF.Tab.e7_30, 19), (LK1EF.Tab.e7_31, 19), (LK1EF.Tab.e7_32, 19), (LK1EF.Tab.e7_33, 19), (LK1EF.Tab.e7_34, 19), (LK1EF.Tab.e7_35, 19), (LK1EF.Tab.e6_18, 19), (LK1EF.Tab.e6_19, 19), (LK1EF.Tab.e6_20, 19), (LK1EF.Tab.e6_21, 19), (LK1EF.Tab.e6_22, 19)] (by decide +kernel) (List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_29, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_30, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_31, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_32, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_33, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_34, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_35, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok6_18, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok6_19, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok6_20, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok6_21, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok6_22, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
theorem c0_001 : CaseOK L0 false false true 277327583019595932677595 423124036865120211147163 := caseOK_of _ _ _ _ _ _ [(LK1EF.Tab.e7_29, 19), (LK1EF.Tab.e7_30, 19), (LK1EF.Tab.e7_31, 19), (LK1EF.Tab.e7_32, 19), (LK1EF.Tab.e7_33, 19), (LK1EF.Tab.e7_34, 19), (LK1EF.Tab.e7_35, 19), (LK1EF.Tab.e7_36, 19), (LK1EF.Tab.e7_37, 19), (LK1EF.Tab.e6_19, 19), (LK1EF.Tab.e6_20, 19), (LK1EF.Tab.e6_21, 19), (LK1EF.Tab.e6_22, 19)] (by decide +kernel) (List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_29, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_30, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_31, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_32, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_33, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_34, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_35, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_36, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_37, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok6_19, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok6_20, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok6_21, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok6_22, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
theorem c0_010 : CaseOK L0 false true false 277327583019595932677595 423124036865120211147163 := caseOK_of _ _ _ _ _ _ [(LK1EF.Tab.e7_29, 19), (LK1EF.Tab.e7_30, 19), (LK1EF.Tab.e7_31, 19), (LK1EF.Tab.e7_32, 19), (LK1EF.Tab.e7_33, 19), (LK1EF.Tab.e7_34, 19), (LK1EF.Tab.e7_35, 19), (LK1EF.Tab.e7_36, 19), (LK1EF.Tab.e7_37, 19), (LK1EF.Tab.e7_38, 19), (LK1EF.Tab.e7_39, 19), (LK1EF.Tab.e6_20, 19), (LK1EF.Tab.e6_21, 19), (LK1EF.Tab.e6_22, 19)] (by decide +kernel) (List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_29, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_30, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_31, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_32, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_33, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_34, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_35, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_36, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_37, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_38, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_39, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok6_20, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok6_21, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok6_22, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
theorem c0_011 : CaseOK L0 false true true 277327583019595932677595 423124036865120211147163 := caseOK_of _ _ _ _ _ _ [(LK1EF.Tab.e7_29, 19), (LK1EF.Tab.e7_30, 19), (LK1EF.Tab.e7_31, 19), (LK1EF.Tab.e7_32, 19), (LK1EF.Tab.e7_33, 19), (LK1EF.Tab.e7_34, 19), (LK1EF.Tab.e7_35, 19), (LK1EF.Tab.e7_36, 19), (LK1EF.Tab.e7_37, 19), (LK1EF.Tab.e7_38, 19), (LK1EF.Tab.e7_39, 19), (LK1EF.Tab.e7_40, 19), (LK1EF.Tab.e7_41, 19), (LK1EF.Tab.e6_21, 19), (LK1EF.Tab.e6_22, 19)] (by decide +kernel) (List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_29, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_30, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_31, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_32, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_33, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_34, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_35, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_36, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_37, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_38, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_39, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_40, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_41, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok6_21, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok6_22, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
theorem c0_100 : CaseOK L0 true false false 277327583019595932677595 423124036865120211147163 := caseOK_of _ _ _ _ _ _ [(LK1EF.Tab.e9_117, 19), (LK1EF.Tab.e8_59, 19), (LK1EF.Tab.e8_60, 19), (LK1EF.Tab.e8_61, 19), (LK1EF.Tab.e8_62, 19), (LK1EF.Tab.e8_63, 19), (LK1EF.Tab.e8_64, 19), (LK1EF.Tab.e8_65, 19), (LK1EF.Tab.e8_66, 19), (LK1EF.Tab.e8_67, 19), (LK1EF.Tab.e8_68, 19), (LK1EF.Tab.e8_69, 19), (LK1EF.Tab.e8_70, 19), (LK1EF.Tab.e8_71, 19), (LK1EF.Tab.e8_72, 19), (LK1EF.Tab.e8_73, 19), (LK1EF.Tab.e8_74, 19), (LK1EF.Tab.e8_75, 19), (LK1EF.Tab.e8_76, 19), (LK1EF.Tab.e8_77, 19), (LK1EF.Tab.e8_78, 19), (LK1EF.Tab.e8_79, 19), (LK1EF.Tab.e8_80, 19), (LK1EF.Tab.e8_81, 19), (LK1EF.Tab.e8_82, 19), (LK1EF.Tab.e8_83, 19), (LK1EF.Tab.e8_84, 19), (LK1EF.Tab.e8_85, 19), (LK1EF.Tab.e8_86, 19), (LK1EF.Tab.e8_87, 19), (LK1EF.Tab.e8_88, 19), (LK1EF.Tab.e8_89, 19)] (by decide +kernel) (List.forall_mem_cons.2 ⟨LK1EF.Tab.ok9_117, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_59, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_60, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_61, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_62, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_63, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_64, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_65, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_66, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_67, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_68, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_69, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_70, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_71, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_72, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_73, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_74, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_75, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_76, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_77, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_78, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_79, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_80, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_81, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_82, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_83, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_84, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_85, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_86, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_87, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_88, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_89, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
theorem c0_101 : CaseOK L0 true false true 277327583019595932677595 423124036865120211147163 := caseOK_of _ _ _ _ _ _ [(LK1EF.Tab.e7_29, 19), (LK1EF.Tab.e7_30, 19), (LK1EF.Tab.e7_31, 19), (LK1EF.Tab.e7_32, 19), (LK1EF.Tab.e7_33, 19), (LK1EF.Tab.e7_34, 19), (LK1EF.Tab.e7_35, 19), (LK1EF.Tab.e7_36, 19), (LK1EF.Tab.e7_37, 19), (LK1EF.Tab.e7_38, 19), (LK1EF.Tab.e7_39, 19), (LK1EF.Tab.e7_40, 19), (LK1EF.Tab.e7_41, 19), (LK1EF.Tab.e7_42, 19), (LK1EF.Tab.e7_43, 19), (LK1EF.Tab.e7_44, 19)] (by decide +kernel) (List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_29, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_30, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_31, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_32, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_33, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_34, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_35, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_36, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_37, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_38, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_39, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_40, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_41, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_42, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_43, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_44, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
theorem c0_110 : CaseOK L0 true true false 277327583019595932677595 423124036865120211147163 := caseOK_of _ _ _ _ _ _ [(LK1EF.Tab.e8_58, 19), (LK1EF.Tab.e8_59, 19), (LK1EF.Tab.e8_60, 19), (LK1EF.Tab.e8_61, 19), (LK1EF.Tab.e8_62, 19), (LK1EF.Tab.e8_63, 19), (LK1EF.Tab.e8_64, 19), (LK1EF.Tab.e8_65, 19), (LK1EF.Tab.e8_66, 19), (LK1EF.Tab.e8_67, 19), (LK1EF.Tab.e8_68, 19), (LK1EF.Tab.e8_69, 19), (LK1EF.Tab.e8_70, 19), (LK1EF.Tab.e8_71, 19), (LK1EF.Tab.e8_72, 19), (LK1EF.Tab.e8_73, 19), (LK1EF.Tab.e8_74, 19), (LK1EF.Tab.e8_75, 19), (LK1EF.Tab.e8_76, 19), (LK1EF.Tab.e8_77, 19), (LK1EF.Tab.e8_78, 19), (LK1EF.Tab.e8_79, 19), (LK1EF.Tab.e8_80, 19), (LK1EF.Tab.e8_81, 19), (LK1EF.Tab.e8_82, 19), (LK1EF.Tab.e8_83, 19), (LK1EF.Tab.e8_84, 19), (LK1EF.Tab.e8_85, 19), (LK1EF.Tab.e8_86, 19), (LK1EF.Tab.e8_87, 19), (LK1EF.Tab.e8_88, 19), (LK1EF.Tab.e8_89, 19)] (by decide +kernel) (List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_58, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_59, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_60, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_61, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_62, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_63, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_64, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_65, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_66, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_67, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_68, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_69, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_70, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_71, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_72, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_73, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_74, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_75, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_76, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_77, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_78, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_79, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_80, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_81, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_82, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_83, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_84, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_85, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_86, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_87, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_88, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_89, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
theorem c0_111 : CaseOK L0 true true true 277327583019595932677595 423124036865120211147163 := caseOK_of _ _ _ _ _ _ [(LK1EF.Tab.e7_29, 19), (LK1EF.Tab.e7_30, 19), (LK1EF.Tab.e7_31, 19), (LK1EF.Tab.e7_32, 19), (LK1EF.Tab.e7_33, 19), (LK1EF.Tab.e7_34, 19), (LK1EF.Tab.e7_35, 19), (LK1EF.Tab.e7_36, 19), (LK1EF.Tab.e7_37, 19), (LK1EF.Tab.e7_38, 19), (LK1EF.Tab.e7_39, 19), (LK1EF.Tab.e6_20, 19), (LK1EF.Tab.e6_21, 19), (LK1EF.Tab.e6_22, 19)] (by decide +kernel) (List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_29, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_30, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_31, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_32, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_33, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_34, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_35, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_36, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_37, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_38, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_39, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok6_20, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok6_21, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok6_22, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
noncomputable def Ls (i : Nat) : LD := ([L0] : List LD).getD i L0
theorem hL : ∀ i < LK1RN.R104191r14K.keep.length, LeafOK (LK1RN.R104191r14K.b1 i) (LK1RN.R104191r14K.outs i) (Ls i) := by
  intro i hi
  have hi' : i < 1 := hi
  clear hi
  interval_cases i
  · exact lo0
theorem hsl : ∀ i < LK1RN.R104191r14K.keep.length, ((277327583019595932677595 : Nat) : Int) ≤ (LK1RN.R104191r14K.b1 i).1.getD 2 0 - (LK1RN.R104191r14K.b1 i).2.getD 2 0 ∧ (LK1RN.R104191r14K.b1 i).1.getD 2 0 + (LK1RN.R104191r14K.b1 i).2.getD 2 0 ≤ ((423124036865120211147163 : Nat) : Int) := by
  intro i hi
  have hi' : i < 1 := hi
  clear hi
  interval_cases i <;> decide +kernel
theorem hC : ∀ i < LK1RN.R104191r14K.keep.length, ∀ cj rs sg : Bool, CaseOK (Ls i) cj rs sg 277327583019595932677595 423124036865120211147163 := by
  intro i hi
  have hi' : i < 1 := hi
  clear hi
  interval_cases i <;> intro cj rs sg <;> cases cj <;> cases rs <;> cases sg
  · exact c0_000
  · exact c0_001
  · exact c0_010
  · exact c0_011
  · exact c0_100
  · exact c0_101
  · exact c0_110
  · exact c0_111
theorem h11 : ∀ i < (leafBoxes LK1RN.R104191r14.t1 LK1RN.R104191r14.B0).length, ∀ sL ∈ LK1RN.R104191r14.outsOf i, sL.1 ≠ 11 := by
  intro i hi
  rw [LK1RN.R104191r14.len1] at hi
  interval_cases i <;> decide +kernel
theorem h27 : ∀ i < (leafBoxes LK1RN.R104191r14.t1 LK1RN.R104191r14.B0).length, ∀ sL ∈ LK1RN.R104191r14.outsOf i, sL.1 ≠ 27 := by
  intro i hi
  rw [LK1RN.R104191r14.len1] at hi
  interval_cases i <;> decide +kernel
noncomputable abbrev dP : RG.Eng.PCert := LK1RN.R104191r14.dP
noncomputable abbrev B0 : BoxL := LK1RN.R104191r14.B0
/-- **every point of the row with `zetap ≠ 1`**, slab box `B0` = [0.2294, 0.35]; the monotone law is the only extra hypothesis -/
theorem killNe (c : RG.Eng.Cert) (hc : c.huge = false) (hT : RG.Eng.TightOK c dP) (hnd : RG.Eng.ndOK c = true)
    (hpos : ∀ r2 r3 : ℝ, c.prect.memR r2 r3 → 0 < r2 ∧ 0 < r3)
    (Rg : Set RG.GPt) (hRg : ∀ p ∈ Rg, ∃ r : ℝ, 0 < r ∧ p.2.2.2.2 = (r : ℂ))
    (hMonoR : ∀ p ∈ Rg, ∀ rho eps eps3 : ℂ, RCF2.BaseRel3B p rho eps eps3 → eps = 1 ∧ eps3 = 1 ∧ PlcAdapt1.MonoLawGP p) :
    RG.RestBoxKillAll (RCF2.EP.cellGPP c dP false B0 chartK1 (Rg ∩ {p | RCF2.zetap p ≠ 1})) :=
  killNe_of_cell (fun R => RCF2.EP.cellGPP c dP false B0 chartK1 R) (fun R p => cellGPP_iff c dP false B0 chartK1 R p) Rg hMonoR LK1RN.R104191r14K.keep.length LK1RN.R104191r14K.b1 LK1RN.R104191r14K.outs
    (LK1Real.hS1_filter _ _ _ _ (LK1EF.hS1_EBGT_YK c dP false hT LK1RN.R104191r14.sc hnd hpos LK1RN.R104191r14.t1 LK1RN.R104191r14.B0 LK1RN.R104191r14.outsOf _ (fun p hp => hRg p hp.1.1)
      (by rw [hc]; exact LK1RN.R104191r14.hok1) h11 h27 (fun p hp => hp.2)) LK1RN.R104191r14K.keep LK1RN.R104191r14K.hdead)
    277327583019595932677595 423124036865120211147163 hsl Ls hL hC
/-- the same for every slab box `B'` inside `B0` -/
theorem killNeW (c : RG.Eng.Cert) (hc : c.huge = false) (hT : RG.Eng.TightOK c dP) (hnd : RG.Eng.ndOK c = true)
    (hpos : ∀ r2 r3 : ℝ, c.prect.memR r2 r3 → 0 < r2 ∧ 0 < r3)
    (B' : BoxL) (hB : LK1EA.GlueN.subBox B' B0 = true) (Rg : Set RG.GPt) (hRg : ∀ p ∈ Rg, ∃ r : ℝ, 0 < r ∧ p.2.2.2.2 = (r : ℂ))
    (hMonoR : ∀ p ∈ Rg, ∀ rho eps eps3 : ℂ, RCF2.BaseRel3B p rho eps eps3 → eps = 1 ∧ eps3 = 1 ∧ PlcAdapt1.MonoLawGP p) :
    RG.RestBoxKillAll (RCF2.EP.cellGPP c dP false B' chartK1 (Rg ∩ {p | RCF2.zetap p ≠ 1})) :=
  LK1EA.GlueN.subCell c dP false B' B0 hB chartK1 _ (killNe c hc hT hnd hpos Rg hRg hMonoR)
end LK1EN.R104191r14
end

section

set_option autoImplicit false
set_option maxRecDepth 100000

/-! # LK1RN.R104193r22 (arcProd1 mk_ebp_v2): stage-1 producer of a zeta-1 corner sub-record for the E_B residual (ebEng1 EBGTPS
via ssgc3's EBD1.Arc.hS1_arcPlC): record dP, sc, slab box B0, stage-1 tree t1, literal outs (slots 0-7, 50-52, 54, 86, 91-93), hok1, h11.
Standard axioms only. -/

namespace LK1RN.R104193r22

open HA1.GK HA1.GK.TM2 L8B.F1.Iv MinkALeaf MinkA.CoreK1.R5 RCF2.EC

/-- the tight record (original lift; the leaves use `RCF2.EP.dS dP sigma`) -/
noncomputable def dP : RG.Eng.PCert where
  pc := fun t => if t = 0 then 8598672222712649549939869 else 8893830188760388070885359
  h := fun t => if t = 0 then 5370810585282601407571 else 5562117294348302627570
  P := fun a => if a = 0 then [(0, 0, (-89288464848285003530496)), (0, 1, (-17304783981019144615561)), (0, 2, 1360149309722345235116), (1, 0, 30454648119236653103167), (1, 1, 2061304116305744943078), (2, 0, (-5353149431754710645530))] else if a = 1 then [(0, 0, 105753906815211433607759), (0, 1, 29498020835051588895687), (0, 2, 771169618750903290522), (1, 0, (-47095289379328651419262)), (1, 1, (-9310919980165971266426)), (2, 0, 11386399570458894007817)] else if a = 2 then [(0, 0, 3950648903627123181854572), (0, 1, (-60503607161347311563330)), (0, 2, 45008890831681525488589), (1, 0, 333586663973099826473972), (1, 1, (-96158396221032669348097)), (2, 0, 42324352095911668072278)] else if a = 3 then [(0, 0, 11346242121802690985399976), (0, 1, (-3767392985852939133430070)), (0, 2, (-21103962117129420708222147)), (1, 0, 5692763920412503693753186), (1, 1, 40408254281494092977186209), (2, 0, (-19284011026257408198601197))] else if a = 4 then [(0, 0, (-854750016226438017043037)), (0, 1, (-3836023458133792618390)), (0, 2, (-194112387701114037676)), (1, 0, (-681471446526306483332)), (1, 1, 1477034552175257233107), (2, 0, (-668354823515798822547))] else if a = 5 then [(0, 0, 8752281345738353395423357), (0, 1, (-509609212436793961212753)), (0, 2, (-22022520934334041578851600)), (1, 0, 1977020457717224297201107), (1, 1, 43035217312443074132006134), (2, 0, (-20994168668942662274406369))] else if a = 6 then [(0, 0, (-4677213978101444357254916)), (0, 1, (-501487125106060471913107)), (0, 2, (-41367689582843009928538)), (1, 0, 188930654226442753324414), (1, 1, 120953487512008845042722), (2, 0, (-69086271081161794212704))] else if a = 7 then [(0, 0, 4686869226554323862420573), (0, 1, 553410251447851891161418), (0, 2, 43321973694849138863802), (1, 0, (-242529814266411520946149)), (1, 1, (-135588429902973232487874)), (2, 0, 81997858614127832469955)] else if a = 8 then [(0, 0, 2226728007856251494117677), (0, 1, (-57739097723712198800614)), (0, 2, 28009502808378698036738), (1, 0, 225638290722242373544041), (1, 1, (-54559972287857491109436)), (2, 0, 19685827425757893882779)] else if a = 9 then [(0, 0, 6300201917068541186141374), (0, 1, (-17142562201015729015516767)), (0, 2, 30461204195122388660338915), (1, 0, 17948343312081284525149607), (1, 1, (-64156034133669610990970172)), (2, 0, 33679896193560632836281959)] else if a = 10 then [(0, 0, (-216812817298931221419852)), (0, 1, 1541214490920087577457), (0, 2, (-103201516682210114616)), (1, 0, (-5314764163423150063091)), (1, 1, (-71504820827992477945)), (2, 0, 785129454723889749466)] else if a = 11 then [(0, 0, 6740692202134572201924549), (0, 1, (-14812782063529860128877647)), (0, 2, 22346706039202700898230112), (1, 0, 15759315473801144473404323), (1, 1, (-47624472784100301828291770)), (2, 0, 25267887214293023625096074)] else []
  rR := fun j => if j = 0 then 244129301776753 else if j = 1 then 106066585218805710 else if j = 2 then 157763450087707909 else if j = 3 then 90192188866425049615 else if j = 4 then 31685424782692451 else if j = 5 then 72508043070670214299 else 0
  rI := fun j => if j = 0 then 3909093079156209 else if j = 1 then 296270604331368350 else if j = 2 then 163572735682048664 else if j = 3 then 24324742331056960435 else if j = 4 then 74817835877076036 else if j = 5 then 4833418871960589074 else 0

noncomputable def sc : Int × Int × Int := (4835703278458516698824704, 1208925819614629174706176, 1208925819614629174706176)
noncomputable def Tn : Int := 138699935160625299940442112
noncomputable def t0n : Int := 6044629098073145873530
noncomputable def Un : Int := 10537147228211537980574
noncomputable def B0 : BoxL := ([8598672222712649549939869, 8893830188760388070885359, 350225809942358071912379, 0], [5370810585282601407571, 5562117294348302627570, 72898226922762139234784, 0])
noncomputable def t1 : Tr := Tr.lf

-- stage-1 literals per stage-1 leaf
set_option maxHeartbeats 0 in
noncomputable def outsL : List (List (Nat × CTM)) := [
  [(0, ((⟨8598672222712649549939869, fun t => if t = 0 then 1208925819614629174706176 else if t = 1 then 0 else 0, fun s t => if s = 0 ∧ t = 0 then 0 else if s = 0 ∧ t = 1 then 0 else if s = 1 ∧ t = 1 then 0 else 0, 1024⟩ : TM),
     (⟨0, fun t => if t = 0 then 0 else if t = 1 then 0 else 0, fun s t => if s = 0 ∧ t = 0 then 0 else if s = 0 ∧ t = 1 then 0 else if s = 1 ∧ t = 1 then 0 else 0, 1024⟩ : TM))),
   (1, ((⟨8893830188760388070885359, fun t => if t = 0 then 0 else if t = 1 then 1208925819614629174706176 else 0, fun s t => if s = 0 ∧ t = 0 then 0 else if s = 0 ∧ t = 1 then 0 else if s = 1 ∧ t = 1 then 0 else 0, 1024⟩ : TM),
     (⟨0, fun t => if t = 0 then 0 else if t = 1 then 0 else 0, fun s t => if s = 0 ∧ t = 0 then 0 else if s = 0 ∧ t = 1 then 0 else if s = 1 ∧ t = 1 then 0 else 0, 1024⟩ : TM))),
   (2, ((⟨(-89288464848285003530496), fun t => if t = 0 then 30454648119236653103167 else if t = 1 then (-17304783981019144615561) else 0, fun s t => if s = 0 ∧ t = 0 then (-5353149431754710645530) else if s = 0 ∧ t = 1 then 2061304116305744943078 else if s = 1 ∧ t = 1 then 1360149309722345235116 else 0, 244129301777781⟩ : TM),
     (⟨(-4677213978101444357254916), fun t => if t = 0 then 188930654226442753324414 else if t = 1 then (-501487125106060471913107) else 0, fun s t => if s = 0 ∧ t = 0 then (-69086271081161794212704) else if s = 0 ∧ t = 1 then 120953487512008845042722 else if s = 1 ∧ t = 1 then (-41367689582843009928538) else 0, 3909093079157237⟩ : TM))),
   (3, ((⟨105753906815211433607759, fun t => if t = 0 then (-47095289379328651419262) else if t = 1 then 29498020835051588895687 else 0, fun s t => if s = 0 ∧ t = 0 then 11386399570458894007817 else if s = 0 ∧ t = 1 then (-9310919980165971266426) else if s = 1 ∧ t = 1 then 771169618750903290522 else 0, 106066585218806738⟩ : TM),
     (⟨4686869226554323862420573, fun t => if t = 0 then (-242529814266411520946149) else if t = 1 then 553410251447851891161418 else 0, fun s t => if s = 0 ∧ t = 0 then 81997858614127832469955 else if s = 0 ∧ t = 1 then (-135588429902973232487874) else if s = 1 ∧ t = 1 then 43321973694849138863802 else 0, 296270604331369378⟩ : TM))),
   (4, ((⟨3950648903627123181854572, fun t => if t = 0 then 333586663973099826473972 else if t = 1 then (-60503607161347311563330) else 0, fun s t => if s = 0 ∧ t = 0 then 42324352095911668072278 else if s = 0 ∧ t = 1 then (-96158396221032669348097) else if s = 1 ∧ t = 1 then 45008890831681525488589 else 0, 157763450087708937⟩ : TM),
     (⟨2226728007856251494117677, fun t => if t = 0 then 225638290722242373544041 else if t = 1 then (-57739097723712198800614) else 0, fun s t => if s = 0 ∧ t = 0 then 19685827425757893882779 else if s = 0 ∧ t = 1 then (-54559972287857491109436) else if s = 1 ∧ t = 1 then 28009502808378698036738 else 0, 163572735682049692⟩ : TM))),
   (5, ((⟨11346242121802690985399976, fun t => if t = 0 then 5692763920412503693753186 else if t = 1 then (-3767392985852939133430070) else 0, fun s t => if s = 0 ∧ t = 0 then (-19284011026257408198601197) else if s = 0 ∧ t = 1 then 40408254281494092977186209 else if s = 1 ∧ t = 1 then (-21103962117129420708222147) else 0, 90192188866425050643⟩ : TM),
     (⟨6300201917068541186141374, fun t => if t = 0 then 17948343312081284525149607 else if t = 1 then (-17142562201015729015516767) else 0, fun s t => if s = 0 ∧ t = 0 then 33679896193560632836281959 else if s = 0 ∧ t = 1 then (-64156034133669610990970172) else if s = 1 ∧ t = 1 then 30461204195122388660338915 else 0, 24324742331056961463⟩ : TM))),
   (6, ((⟨(-854750016226438017043037), fun t => if t = 0 then (-681471446526306483332) else if t = 1 then (-3836023458133792618390) else 0, fun s t => if s = 0 ∧ t = 0 then (-668354823515798822547) else if s = 0 ∧ t = 1 then 1477034552175257233107 else if s = 1 ∧ t = 1 then (-194112387701114037676) else 0, 31685424782693479⟩ : TM),
     (⟨(-216812817298931221419852), fun t => if t = 0 then (-5314764163423150063091) else if t = 1 then 1541214490920087577457 else 0, fun s t => if s = 0 ∧ t = 0 then 785129454723889749466 else if s = 0 ∧ t = 1 then (-71504820827992477945) else if s = 1 ∧ t = 1 then (-103201516682210114616) else 0, 74817835877077064⟩ : TM))),
   (7, ((⟨8752281345738353395423357, fun t => if t = 0 then 1977020457717224297201107 else if t = 1 then (-509609212436793961212753) else 0, fun s t => if s = 0 ∧ t = 0 then (-20994168668942662274406369) else if s = 0 ∧ t = 1 then 43035217312443074132006134 else if s = 1 ∧ t = 1 then (-22022520934334041578851600) else 0, 72508043070670215327⟩ : TM),
     (⟨6740692202134572201924549, fun t => if t = 0 then 15759315473801144473404323 else if t = 1 then (-14812782063529860128877647) else 0, fun s t => if s = 0 ∧ t = 0 then 25267887214293023625096074 else if s = 0 ∧ t = 1 then (-47624472784100301828291770) else if s = 1 ∧ t = 1 then 22346706039202700898230112 else 0, 4833418871960590102⟩ : TM))),
   (50, ((⟨8424807657030926174, fun t => if t = 0 then (-411978424154053491730) else if t = 1 then 413312886912335871190 else 0, fun s t => if s = 0 ∧ t = 0 then 536082734976013820588 else if s = 0 ∧ t = 1 then (-844167431001881873416) else if s = 1 ∧ t = 1 then 305690761205098169472 else 0, 45477427660936003⟩ : TM),
     (⟨(-128450664192457508361), fun t => if t = 0 then 400302382163653979797 else if t = 1 then (-321325281094337743474) else 0, fun s t => if s = 0 ∧ t = 0 then (-136074576728168756027) else if s = 0 ∧ t = 1 then 25728191007149826688 else if s = 1 ∧ t = 1 then 80535749145905670132 else 0, 45783863926745046⟩ : TM))),
   (51, ((⟨59922749937875545473, fun t => if t = 0 then (-2921835572801735938234) else if t = 1 then 2939751953610496700368 else 0, fun s t => if s = 0 ∧ t = 0 then 3400993097773970989885 else if s = 0 ∧ t = 1 then (-5590958775172315410517) else if s = 1 ∧ t = 1 then 2174272907788556127375 else 0, 323819700861675645⟩ : TM),
     (⟨(-913625253311869263380), fun t => if t = 0 then 2718762058333021981568 else if t = 1 then (-2285475853168535807249) else 0, fun s t => if s = 0 ∧ t = 0 then (-567549130431938981740) else if s = 0 ∧ t = 1 then (-138329535810027558701) else if s = 1 ∧ t = 1 then 572822995324065745104 else 0, 325870069071013385⟩ : TM))),
   (52, ((⟨61979657857325337627, fun t => if t = 0 then (-3030844478966667967023) else if t = 1 then 3049086667452881295128 else 0, fun s t => if s = 0 ∧ t = 0 then 3943855557260538087502 else if s = 0 ∧ t = 1 then (-6622352675740586721436) else if s = 1 ∧ t = 1 then 2662219872204211023864 else 0, 334935592336249906⟩ : TM),
     (⟨(-944986347735853429978), fun t => if t = 0 then 2944946127674483780747 else if t = 1 then (-2492377746434548375453) else 0, fun s t => if s = 0 ∧ t = 0 then (-1001073977238374925267) else if s = 0 ∧ t = 1 then 589579638194569585793 else if s = 1 ∧ t = 1 then 271160432592062135890 else 0, 337056174313865372⟩ : TM))),
   (54, ((⟨1066268415745795038162, fun t => if t = 0 then 899781461258470154891 else if t = 1 then (-1403409577492777607007) else 0, fun s t => if s = 0 ∧ t = 0 then (-135858636965307467875) else if s = 0 ∧ t = 1 then 130979784480770050012 else if s = 1 ∧ t = 1 then 156937782616185169159 else 0, 10310919609988290236⟩ : TM),
     (⟨(-21685805228201009866637), fun t => if t = 0 then 2673312437943819972051 else if t = 1 then 1726161889417553755021 else 0, fun s t => if s = 0 ∧ t = 0 then 719365644203772578183 else if s = 0 ∧ t = 1 then (-2207095244296830575302) else if s = 1 ∧ t = 1 then 751897277650593961276 else 0, 10495232595851467560⟩ : TM))),
   (86, ((⟨(-477995928606258567999908156478), fun t => if t = 0 then (-5378737964085215872467545200816) else if t = 1 then 5051508643849615083999988126269 else 0, fun s t => if s = 0 ∧ t = 0 then (-19553443185627348589424233727693) else if s = 0 ∧ t = 1 then 34806631287549365427400830614120 else if s = 1 ∧ t = 1 then (-15337245365380746000758856565087) else 0, 6664605275893064629100326107⟩ : TM),
     (⟨615966302711876339980462064434, fun t => if t = 0 then 463017440023265189635057277823 else if t = 1 then 43711042031136611764903945278 else 0, fun s t => if s = 0 ∧ t = 0 then (-17522285028156175080973711939097) else if s = 0 ∧ t = 1 then 35972374410810626441214960060949 else if s = 1 ∧ t = 1 then (-18279021161833416597365808565341) else 0, 6680887262562114219923990675⟩ : TM))),
   (91, ((⟨(-1578282649295577360395), fun t => if t = 0 then (-711672787495552826099) else if t = 1 then 1435094304656252364516 else 0, fun s t => if s = 0 ∧ t = 0 then 99015652256949870149 else if s = 0 ∧ t = 1 then (-144246355974440423360) else if s = 1 ∧ t = 1 then (-168654620318226517326) else 0, 21422547692379976107⟩ : TM),
     (⟨21555656794066962891711, fun t => if t = 0 then (-2269128142634821251177) else if t = 1 then (-2060960057272473748286) else 0, fun s t => if s = 0 ∧ t = 0 then (-797330751428789731450) else if s = 0 ∧ t = 1 then 2171735978765098736076 else if s = 1 ∧ t = 1 then (-662529845146115473361) else 0, 21755596205660115864⟩ : TM))),
   (92, ((⟨(-927893241128365071160), fun t => if t = 0 then 1653404489675168188424 else if t = 1 then (-1298039203579135118120) else 0, fun s t => if s = 0 ∧ t = 0 then (-5206081177120006314930) else if s = 0 ∧ t = 1 then 9538374625048951678525 else if s = 1 ∧ t = 1 then (-4421453792152329554745) else 0, 22854341347968098189⟩ : TM),
     (⟨23057987068797890046440, fun t => if t = 0 then (-9168145607264245011005) else if t = 1 then 4150513016653990065264 else 0, fun s t => if s = 0 ∧ t = 0 then 3697400296217475822171 else if s = 0 ∧ t = 1 then (-3693250455505241338901) else if s = 1 ∧ t = 1 then 915243556428401699148 else 0, 23203842808083007306⟩ : TM))),
   (93, ((⟨(-53465934963369741771), fun t => if t = 0 then (-132629157320619448097) else if t = 1 then 171370475803516287178 else 0, fun s t => if s = 0 ∧ t = 0 then 403113770072590068001 else if s = 0 ∧ t = 1 then (-746040425009673009905) else if s = 1 ∧ t = 1 then 326485446149631168798 else 0, 57936947502908344⟩ : TM),
     (⟨(-106479013739976414545), fun t => if t = 0 then 535110581648915038182 else if t = 1 then (-471627836408799196830) else 0, fun s t => if s = 0 ∧ t = 0 then (-461463414438839865961) else if s = 0 ∧ t = 1 then 597107556942833861401 else if s = 1 ∧ t = 1 then (-159108485928943196145) else 0, 58019156952887598⟩ : TM)))]]
noncomputable def outsOf (i : Nat) : List (Nat × CTM) := outsL.getD i []
set_option maxHeartbeats 0 in
theorem len1 : (leafBoxes t1 B0).length = 1 := by rfl
set_option maxHeartbeats 0 in
theorem s1_0 : Rcp2.stage1P2 false (RCF2.EP.dS dP false) 2 (oOf (kdOfP (RCF2.EP.dS dP false)) ((leafBoxes t1 B0).getD 0 ([], []))) (hbOf ((leafBoxes t1 B0).getD 0 ([], []))) (rest1K1 sc ((leafBoxes t1 B0).getD 0 ([], []))) 24
    LK1EF.atqYKGc.ps (outsOf 0) = true := by decide +kernel

theorem hok1 : ∀ i < (leafBoxes t1 B0).length,
    Rcp2.stage1P2 false (RCF2.EP.dS dP false) 2 (oOf (kdOfP (RCF2.EP.dS dP false)) ((leafBoxes t1 B0).getD i ([], [])))
      (hbOf ((leafBoxes t1 B0).getD i ([], []))) (rest1K1 sc ((leafBoxes t1 B0).getD i ([], []))) 24
      LK1EF.atqYKGc.ps (outsOf i) = true := by
  intro i hi
  rw [len1] at hi
  interval_cases i
  · exact s1_0


theorem h11 : ∀ i < (leafBoxes t1 B0).length, ∀ sL ∈ outsOf i, sL.1 ≠ 11 := by
  intro i hi
  rw [len1] at hi
  interval_cases i <;> decide +kernel

end LK1RN.R104193r22


end

section

/-! mass-reality leaf filter for `LK1RN.R104193r22` (lamK1EB1 keep_mod_v1.py): 1 of 1 stage-1 leaves can hold a real m5 / m1 -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace LK1RN.R104193r22K

open HA1.GK HA1.GK.TM2 L8B.F1.Iv MinkALeaf

def keep : List Nat := [0]
noncomputable def b1 (j : Nat) : BoxL := (leafBoxes LK1RN.R104193r22.t1 LK1RN.R104193r22.B0).getD (keep.getD j 0) ([], [])
noncomputable def outs (j : Nat) : List (Nat × CTM) := LK1RN.R104193r22.outsOf (keep.getD j 0)

theorem hdead : ∀ i < (leafBoxes LK1RN.R104193r22.t1 LK1RN.R104193r22.B0).length, i ∉ keep →
    LK1Real.leafDead ((leafBoxes LK1RN.R104193r22.t1 LK1RN.R104193r22.B0).getD i ([], [])) (LK1RN.R104193r22.outsOf i) = true := by
  intro i hi hk
  rw [LK1RN.R104193r22.len1] at hi
  interval_cases i <;> first | exact absurd (by decide) hk | decide +kernel

end LK1RN.R104193r22K


end

section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
/-! row R104193r22: B01835.jsonl line 18, sigma 0, s in [0.2294, 0.35]; fast E_A leaf (lamK1EB1 ef_row_v1.py) -/
namespace LK1EN.R104193r22
open HA1.GK HA1.GK.TM2 L8B.F1.Iv MinkALeaf MinkALeaf.Rcp2 MinkA.CoreK1 MinkA.CoreK1.R5 RCF2.EC E1D.EBC RK1.F3D LK1EF
noncomputable def L0 : LD := ⟨5370810585282601407571, 5562117294348302627570, (⟨⟨0, 1578282649295577360395⟩, ⟨0, 711672787495552826099⟩, ⟨1435094304656252364516, 0⟩, zz, ⟨99015652256949870149, 0⟩, ⟨0, 144246355974440423360⟩, zz, ⟨0, 168654620318226517326⟩, zz, zz, 21422547692379976107⟩, ⟨⟨21555656794066962891711, 0⟩, ⟨0, 2269128142634821251177⟩, ⟨0, 2060960057272473748286⟩, zz, ⟨0, 797330751428789731450⟩, ⟨2171735978765098736076, 0⟩, zz, ⟨0, 662529845146115473361⟩, zz, zz, 21755596205660115864⟩), (⟨⟨0, 927893241128365071160⟩, ⟨1653404489675168188424, 0⟩, ⟨0, 1298039203579135118120⟩, zz, ⟨0, 5206081177120006314930⟩, ⟨9538374625048951678525, 0⟩, zz, ⟨0, 4421453792152329554745⟩, zz, zz, 22854341347968098189⟩, ⟨⟨23057987068797890046440, 0⟩, ⟨0, 9168145607264245011005⟩, ⟨4150513016653990065264, 0⟩, zz, ⟨3697400296217475822171, 0⟩, ⟨0, 3693250455505241338901⟩, zz, ⟨915243556428401699148, 0⟩, zz, zz, 23203842808083007306⟩), (⟨⟨0, 74445189888257237547710006680174536974⟩, ⟨0, 598239517491317321599799927853333788607⟩, ⟨447831912053402251221426617338832254061, 0⟩, zz, ⟨9054643930628431978446646526094729241096, 0⟩, ⟨0, 19659092577432877273274684704762191043829⟩, zz, ⟨10464959960603860869796738742985821162271, 0⟩, zz, zz, 4955454594596026513057277136558514499⟩, ⟨⟨0, 36201592800295155100819259142745852259⟩, ⟨0, 1667289489743812163541016058236496593865⟩, ⟨1612614533341057790300705230695100831032, 0⟩, zz, ⟨0, 19343195174968870992652938223454055515529⟩, ⟨35559055999401842536781664739835414620108, 0⟩, zz, ⟨0, 16248711484150293724949280300926514316858⟩, zz, zz, 4922942564505506599282581136499936756⟩)⟩
theorem lo0 : LeafOK (LK1RN.R104193r22K.b1 0) (LK1RN.R104193r22K.outs 0) L0 := chkLeaf_sound (hq := 15) (g := (⟨⟨0, 308299498655013515564⟩, ⟨0, 377631364867977869136⟩, ⟨497701409608911588623, 0⟩, zz, ⟨0, 187869098779565117979⟩, ⟨570970484193620286016, 0⟩, zz, ⟨0, 414664483707327490086⟩, zz, zz, 0⟩, ⟨⟨0, 13447282805218361005⟩, ⟨77952857739001857116, 0⟩, ⟨0, 72718795758249037224⟩, zz, ⟨102969829518499182862, 0⟩, ⟨0, 246899690406325351993⟩, zz, ⟨142829930249222712241, 0⟩, zz, zz, 0⟩)) (by decide +kernel)
theorem c0_000 : CaseOK L0 false false false 277327583019595932677595 423124036865120211147163 := caseOK_of _ _ _ _ _ _ [(LK1EF.Tab.e7_29, 19), (LK1EF.Tab.e7_30, 19), (LK1EF.Tab.e7_31, 19), (LK1EF.Tab.e7_32, 19), (LK1EF.Tab.e7_33, 19), (LK1EF.Tab.e7_34, 19), (LK1EF.Tab.e7_35, 19), (LK1EF.Tab.e6_18, 19), (LK1EF.Tab.e6_19, 19), (LK1EF.Tab.e6_20, 19), (LK1EF.Tab.e6_21, 19), (LK1EF.Tab.e6_22, 19)] (by decide +kernel) (List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_29, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_30, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_31, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_32, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_33, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_34, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_35, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok6_18, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok6_19, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok6_20, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok6_21, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok6_22, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
theorem c0_001 : CaseOK L0 false false true 277327583019595932677595 423124036865120211147163 := caseOK_of _ _ _ _ _ _ [(LK1EF.Tab.e7_29, 19), (LK1EF.Tab.e7_30, 19), (LK1EF.Tab.e7_31, 19), (LK1EF.Tab.e7_32, 19), (LK1EF.Tab.e7_33, 19), (LK1EF.Tab.e7_34, 19), (LK1EF.Tab.e7_35, 19), (LK1EF.Tab.e7_36, 19), (LK1EF.Tab.e7_37, 19), (LK1EF.Tab.e6_19, 19), (LK1EF.Tab.e6_20, 19), (LK1EF.Tab.e6_21, 19), (LK1EF.Tab.e6_22, 19)] (by decide +kernel) (List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_29, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_30, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_31, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_32, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_33, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_34, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_35, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_36, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_37, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok6_19, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok6_20, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok6_21, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok6_22, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
theorem c0_010 : CaseOK L0 false true false 277327583019595932677595 423124036865120211147163 := caseOK_of _ _ _ _ _ _ [(LK1EF.Tab.e7_29, 19), (LK1EF.Tab.e7_30, 19), (LK1EF.Tab.e7_31, 19), (LK1EF.Tab.e7_32, 19), (LK1EF.Tab.e7_33, 19), (LK1EF.Tab.e7_34, 19), (LK1EF.Tab.e7_35, 19), (LK1EF.Tab.e7_36, 19), (LK1EF.Tab.e7_37, 19), (LK1EF.Tab.e7_38, 19), (LK1EF.Tab.e7_39, 19), (LK1EF.Tab.e6_20, 19), (LK1EF.Tab.e6_21, 19), (LK1EF.Tab.e6_22, 19)] (by decide +kernel) (List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_29, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_30, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_31, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_32, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_33, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_34, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_35, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_36, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_37, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_38, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_39, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok6_20, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok6_21, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok6_22, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
theorem c0_011 : CaseOK L0 false true true 277327583019595932677595 423124036865120211147163 := caseOK_of _ _ _ _ _ _ [(LK1EF.Tab.e7_29, 19), (LK1EF.Tab.e7_30, 19), (LK1EF.Tab.e7_31, 19), (LK1EF.Tab.e7_32, 19), (LK1EF.Tab.e7_33, 19), (LK1EF.Tab.e7_34, 19), (LK1EF.Tab.e7_35, 19), (LK1EF.Tab.e7_36, 19), (LK1EF.Tab.e7_37, 19), (LK1EF.Tab.e7_38, 19), (LK1EF.Tab.e7_39, 19), (LK1EF.Tab.e7_40, 19), (LK1EF.Tab.e7_41, 19), (LK1EF.Tab.e7_42, 19), (LK1EF.Tab.e7_43, 19), (LK1EF.Tab.e7_44, 19)] (by decide +kernel) (List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_29, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_30, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_31, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_32, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_33, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_34, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_35, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_36, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_37, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_38, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_39, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_40, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_41, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_42, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_43, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_44, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
theorem c0_100 : CaseOK L0 true false false 277327583019595932677595 423124036865120211147163 := caseOK_of _ _ _ _ _ _ [(LK1EF.Tab.e8_58, 19), (LK1EF.Tab.e8_59, 19), (LK1EF.Tab.e8_60, 19), (LK1EF.Tab.e8_61, 19), (LK1EF.Tab.e8_62, 19), (LK1EF.Tab.e8_63, 19), (LK1EF.Tab.e8_64, 19), (LK1EF.Tab.e8_65, 19), (LK1EF.Tab.e8_66, 19), (LK1EF.Tab.e8_67, 19), (LK1EF.Tab.e8_68, 19), (LK1EF.Tab.e8_69, 19), (LK1EF.Tab.e8_70, 19), (LK1EF.Tab.e8_71, 19), (LK1EF.Tab.e8_72, 19), (LK1EF.Tab.e8_73, 19), (LK1EF.Tab.e8_74, 19), (LK1EF.Tab.e8_75, 19), (LK1EF.Tab.e8_76, 19), (LK1EF.Tab.e8_77, 19), (LK1EF.Tab.e8_78, 19), (LK1EF.Tab.e8_79, 19), (LK1EF.Tab.e8_80, 19), (LK1EF.Tab.e8_81, 19), (LK1EF.Tab.e8_82, 19), (LK1EF.Tab.e8_83, 19), (LK1EF.Tab.e8_84, 19), (LK1EF.Tab.e8_85, 19), (LK1EF.Tab.e8_86, 19), (LK1EF.Tab.e8_87, 19), (LK1EF.Tab.e8_88, 19), (LK1EF.Tab.e8_89, 19)] (by decide +kernel) (List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_58, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_59, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_60, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_61, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_62, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_63, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_64, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_65, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_66, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_67, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_68, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_69, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_70, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_71, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_72, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_73, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_74, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_75, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_76, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_77, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_78, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_79, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_80, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_81, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_82, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_83, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_84, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_85, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_86, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_87, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_88, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_89, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
theorem c0_101 : CaseOK L0 true false true 277327583019595932677595 423124036865120211147163 := caseOK_of _ _ _ _ _ _ [(LK1EF.Tab.e7_29, 19), (LK1EF.Tab.e7_30, 19), (LK1EF.Tab.e7_31, 19), (LK1EF.Tab.e7_32, 19), (LK1EF.Tab.e7_33, 19), (LK1EF.Tab.e7_34, 19), (LK1EF.Tab.e7_35, 19), (LK1EF.Tab.e7_36, 19), (LK1EF.Tab.e7_37, 19), (LK1EF.Tab.e7_38, 19), (LK1EF.Tab.e7_39, 19), (LK1EF.Tab.e7_40, 19), (LK1EF.Tab.e7_41, 19), (LK1EF.Tab.e7_42, 19), (LK1EF.Tab.e7_43, 19), (LK1EF.Tab.e7_44, 19)] (by decide +kernel) (List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_29, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_30, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_31, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_32, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_33, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_34, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_35, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_36, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_37, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_38, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_39, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_40, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_41, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_42, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_43, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_44, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
theorem c0_110 : CaseOK L0 true true false 277327583019595932677595 423124036865120211147163 := caseOK_of _ _ _ _ _ _ [(LK1EF.Tab.e8_58, 19), (LK1EF.Tab.e8_59, 19), (LK1EF.Tab.e8_60, 19), (LK1EF.Tab.e8_61, 19), (LK1EF.Tab.e8_62, 19), (LK1EF.Tab.e8_63, 19), (LK1EF.Tab.e8_64, 19), (LK1EF.Tab.e8_65, 19), (LK1EF.Tab.e8_66, 19), (LK1EF.Tab.e8_67, 19), (LK1EF.Tab.e8_68, 19), (LK1EF.Tab.e8_69, 19), (LK1EF.Tab.e8_70, 19), (LK1EF.Tab.e8_71, 19), (LK1EF.Tab.e8_72, 19), (LK1EF.Tab.e8_73, 19), (LK1EF.Tab.e8_74, 19), (LK1EF.Tab.e8_75, 19), (LK1EF.Tab.e8_76, 19), (LK1EF.Tab.e8_77, 19), (LK1EF.Tab.e8_78, 19), (LK1EF.Tab.e8_79, 19), (LK1EF.Tab.e8_80, 19), (LK1EF.Tab.e8_81, 19), (LK1EF.Tab.e8_82, 19), (LK1EF.Tab.e8_83, 19), (LK1EF.Tab.e8_84, 19), (LK1EF.Tab.e8_85, 19), (LK1EF.Tab.e8_86, 19), (LK1EF.Tab.e8_87, 19), (LK1EF.Tab.e8_88, 19), (LK1EF.Tab.e8_89, 19)] (by decide +kernel) (List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_58, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_59, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_60, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_61, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_62, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_63, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_64, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_65, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_66, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_67, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_68, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_69, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_70, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_71, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_72, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_73, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_74, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_75, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_76, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_77, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_78, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_79, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_80, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_81, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_82, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_83, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_84, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_85, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_86, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_87, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_88, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok8_89, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
theorem c0_111 : CaseOK L0 true true true 277327583019595932677595 423124036865120211147163 := caseOK_of _ _ _ _ _ _ [(LK1EF.Tab.e7_29, 19), (LK1EF.Tab.e7_30, 19), (LK1EF.Tab.e7_31, 19), (LK1EF.Tab.e7_32, 19), (LK1EF.Tab.e7_33, 19), (LK1EF.Tab.e7_34, 19), (LK1EF.Tab.e7_35, 19), (LK1EF.Tab.e7_36, 19), (LK1EF.Tab.e7_37, 19), (LK1EF.Tab.e7_38, 19), (LK1EF.Tab.e7_39, 19), (LK1EF.Tab.e6_20, 19), (LK1EF.Tab.e6_21, 19), (LK1EF.Tab.e6_22, 19)] (by decide +kernel) (List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_29, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_30, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_31, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_32, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_33, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_34, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_35, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_36, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_37, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_38, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok7_39, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok6_20, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok6_21, List.forall_mem_cons.2 ⟨LK1EF.Tab.ok6_22, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
noncomputable def Ls (i : Nat) : LD := ([L0] : List LD).getD i L0
theorem hL : ∀ i < LK1RN.R104193r22K.keep.length, LeafOK (LK1RN.R104193r22K.b1 i) (LK1RN.R104193r22K.outs i) (Ls i) := by
  intro i hi
  have hi' : i < 1 := hi
  clear hi
  interval_cases i
  · exact lo0
theorem hsl : ∀ i < LK1RN.R104193r22K.keep.length, ((277327583019595932677595 : Nat) : Int) ≤ (LK1RN.R104193r22K.b1 i).1.getD 2 0 - (LK1RN.R104193r22K.b1 i).2.getD 2 0 ∧ (LK1RN.R104193r22K.b1 i).1.getD 2 0 + (LK1RN.R104193r22K.b1 i).2.getD 2 0 ≤ ((423124036865120211147163 : Nat) : Int) := by
  intro i hi
  have hi' : i < 1 := hi
  clear hi
  interval_cases i <;> decide +kernel
theorem hC : ∀ i < LK1RN.R104193r22K.keep.length, ∀ cj rs sg : Bool, CaseOK (Ls i) cj rs sg 277327583019595932677595 423124036865120211147163 := by
  intro i hi
  have hi' : i < 1 := hi
  clear hi
  interval_cases i <;> intro cj rs sg <;> cases cj <;> cases rs <;> cases sg
  · exact c0_000
  · exact c0_001
  · exact c0_010
  · exact c0_011
  · exact c0_100
  · exact c0_101
  · exact c0_110
  · exact c0_111
theorem h11 : ∀ i < (leafBoxes LK1RN.R104193r22.t1 LK1RN.R104193r22.B0).length, ∀ sL ∈ LK1RN.R104193r22.outsOf i, sL.1 ≠ 11 := by
  intro i hi
  rw [LK1RN.R104193r22.len1] at hi
  interval_cases i <;> decide +kernel
theorem h27 : ∀ i < (leafBoxes LK1RN.R104193r22.t1 LK1RN.R104193r22.B0).length, ∀ sL ∈ LK1RN.R104193r22.outsOf i, sL.1 ≠ 27 := by
  intro i hi
  rw [LK1RN.R104193r22.len1] at hi
  interval_cases i <;> decide +kernel
noncomputable abbrev dP : RG.Eng.PCert := LK1RN.R104193r22.dP
noncomputable abbrev B0 : BoxL := LK1RN.R104193r22.B0
/-- **every point of the row with `zetap ≠ 1`**, slab box `B0` = [0.2294, 0.35]; the monotone law is the only extra hypothesis -/
theorem killNe (c : RG.Eng.Cert) (hc : c.huge = false) (hT : RG.Eng.TightOK c dP) (hnd : RG.Eng.ndOK c = true)
    (hpos : ∀ r2 r3 : ℝ, c.prect.memR r2 r3 → 0 < r2 ∧ 0 < r3)
    (Rg : Set RG.GPt) (hRg : ∀ p ∈ Rg, ∃ r : ℝ, 0 < r ∧ p.2.2.2.2 = (r : ℂ))
    (hMonoR : ∀ p ∈ Rg, ∀ rho eps eps3 : ℂ, RCF2.BaseRel3B p rho eps eps3 → eps = 1 ∧ eps3 = 1 ∧ PlcAdapt1.MonoLawGP p) :
    RG.RestBoxKillAll (RCF2.EP.cellGPP c dP false B0 chartK1 (Rg ∩ {p | RCF2.zetap p ≠ 1})) :=
  killNe_of_cell (fun R => RCF2.EP.cellGPP c dP false B0 chartK1 R) (fun R p => cellGPP_iff c dP false B0 chartK1 R p) Rg hMonoR LK1RN.R104193r22K.keep.length LK1RN.R104193r22K.b1 LK1RN.R104193r22K.outs
    (LK1Real.hS1_filter _ _ _ _ (LK1EF.hS1_EBGT_YK c dP false hT LK1RN.R104193r22.sc hnd hpos LK1RN.R104193r22.t1 LK1RN.R104193r22.B0 LK1RN.R104193r22.outsOf _ (fun p hp => hRg p hp.1.1)
      (by rw [hc]; exact LK1RN.R104193r22.hok1) h11 h27 (fun p hp => hp.2)) LK1RN.R104193r22K.keep LK1RN.R104193r22K.hdead)
    277327583019595932677595 423124036865120211147163 hsl Ls hL hC
/-- the same for every slab box `B'` inside `B0` -/
theorem killNeW (c : RG.Eng.Cert) (hc : c.huge = false) (hT : RG.Eng.TightOK c dP) (hnd : RG.Eng.ndOK c = true)
    (hpos : ∀ r2 r3 : ℝ, c.prect.memR r2 r3 → 0 < r2 ∧ 0 < r3)
    (B' : BoxL) (hB : LK1EA.GlueN.subBox B' B0 = true) (Rg : Set RG.GPt) (hRg : ∀ p ∈ Rg, ∃ r : ℝ, 0 < r ∧ p.2.2.2.2 = (r : ℂ))
    (hMonoR : ∀ p ∈ Rg, ∀ rho eps eps3 : ℂ, RCF2.BaseRel3B p rho eps eps3 → eps = 1 ∧ eps3 = 1 ∧ PlcAdapt1.MonoLawGP p) :
    RG.RestBoxKillAll (RCF2.EP.cellGPP c dP false B' chartK1 (Rg ∩ {p | RCF2.zetap p ≠ 1})) :=
  LK1EA.GlueN.subCell c dP false B' B0 hB chartK1 _ (killNe c hc hT hnd hpos Rg hRg hMonoR)
end LK1EN.R104193r22
end

#print axioms LK1EN.R104191r14.killNe
#print axioms LK1EN.R104191r14.killNeW
#print axioms LK1EN.R104193r22.killNe
#print axioms LK1EN.R104193r22.killNeW

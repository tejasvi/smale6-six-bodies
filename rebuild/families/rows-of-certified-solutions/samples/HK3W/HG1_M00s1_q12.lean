import MinkACoreK1AtomsQV1
import MinkACoreK1Gen2SH2T0V1
import MPBR.StageR
import MinkACoreK1LGV1
import MinkACoreK1LGPV1
import MinkACoreK1LGP2SH2V1
import MinkACoreK1AtomsR5hkV1
import MinkACoreK1HS1PGV1
import MinkACoreK1Gen2SH2V1
import LK1Real.RealFilterV1
import LK1EF.GlueYKRV1
import LK1EF.KillV1
import LK1EF.DeadV1
import C3V3B.E1S.KillV6
import C3V3B.E1S.X5.KillX5V6

section

set_option autoImplicit false
set_option maxRecDepth 100000

/-! # C3V3B.E1S.X5W.HG1_M00s1_q12 (arcProd1 mk_ebp_v2): stage-1 producer of a zeta-1 corner sub-record for the E_B residual (ebEng1 EBGTPS
via ssgc3's EBD1.Arc.hS1_arcPlC): record dP, sc, slab box B0, stage-1 tree t1, literal outs (slots 0-7, 50-52, 54, 86, 91-93), hok1, h11.
Standard axioms only. -/

namespace C3V3B.E1S.X5W.HG1_M00s1_q12

open HA1.GK HA1.GK.TM2 L8B.F1.Iv MinkALeaf MinkA.CoreK1.R5 RCF2.EC

/-- the tight record (original lift; the leaves use `RCF2.EP.dS dP sigma`) -/
noncomputable def dP : RG.Eng.PCert where
  pc := fun t => if t = 0 then 51548476055785826546553873 else 38879650557574936551257
  h := fun t => if t = 0 then 96472280405247408141553 else 257481129520363818221
  P := fun a => if a = 0 then [(0, 0, (-14218793212494067776252)), (1, 0, 334466698695325684525), (0, 1, (-1331843759158585786465)), (2, 0, (-7867561134170469008)), (1, 1, 62516758288873464617), (0, 2, (-31117011963455586917))] else if a = 1 then [(0, 0, (-602714572660948355796699)), (1, 0, (-72234750193614267599)), (0, 1, (-28332816284252006366494)), (2, 0, 2244160740190459499), (1, 1, 663303335351827400333), (0, 2, (-668611163600914504841))] else if a = 2 then [(0, 0, (-606208611672809218133795)), (1, 0, 72064117072511820171), (0, 1, 28371990557869481121375), (2, 0, (-2236779701638329084)), (1, 1, (-666603105142860001136)), (0, 2, (-661212793085802515100))] else if a = 3 then [(0, 0, (-65748830343111896599709)), (1, 0, 776265614454858774390), (0, 1, (-1608062994163949743367)), (2, 0, (-13719573969419167394)), (1, 1, 58436712920678494915), (0, 2, 52959182833983012030)] else if a = 4 then [(0, 0, (-65935522668253737908145)), (1, 0, 786166476430155141870), (0, 1, 1588323650071914311881), (2, 0, (-14087967700548050679)), (1, 1, (-56974730841712506973)), (0, 2, 53967971854977162447)] else if a = 5 then [(0, 0, (-204624023963601382058368760)), (1, 0, (-6559469836875475728309403)), (0, 1, 1693988445184596758334149466), (2, 0, (-20046497331439427051808)), (1, 1, 97649064722345008466128241), (0, 2, 24122400462629533085501909780)] else if a = 6 then [(0, 0, 11172484054467343287961081), (1, 0, 130813416244072651719941), (0, 1, 262810127664597029572788), (2, 0, (-765850847502932406544)), (1, 1, (-3104904412871818042216)), (0, 2, 15385682604586018425516)] else if a = 7 then [(0, 0, (-1050077224253961118746368)), (1, 0, 91165278322180677841), (0, 1, (-49217554349439760352634)), (2, 0, (-2456557233859024250)), (1, 1, 1157291218109024835890), (0, 2, (-1153009357428131619225))] else if a = 8 then [(0, 0, (-1043848415855946098234953)), (1, 0, (-90917769855445578142)), (0, 1, 48997400393889458717701), (2, 0, 2447054256204902500), (1, 1, (-1146120807494446727656)), (0, 2, (-1150331132008195649287))] else if a = 9 then [(0, 0, (-112880186761293594873018)), (1, 0, 1313213789176726175599), (0, 1, (-2659630486545167964677)), (2, 0, (-22936037583149268799)), (1, 1, 93466114321018758434), (0, 2, 92166443784593875648)] else if a = 10 then [(0, 0, (-112535176029476699326459)), (1, 0, 1298866923718292724278), (0, 1, 2687044156425691314424), (2, 0, (-22460718111378956717)), (1, 1, (-95251800707506254575)), (0, 2, 90935760114546380197)] else if a = 11 then [(0, 0, (-2534410955456254270579416)), (1, 0, (-1134951807879904926553827)), (0, 1, (-2773076089854102448073776643)), (2, 0, (-24692421363163269965167)), (1, 1, (-95665044153046334140400866)), (0, 2, 45615260050431403380786786463)] else []
  rR := fun j => if j = 0 then 123992310398142 else if j = 1 then 217434000754049 else if j = 2 then 217901187487141 else if j = 3 then 193129900193154 else if j = 4 then 214707129826799 else if j = 5 then 20362831933747280150 else 0
  rI := fun j => if j = 0 then 5971782404390897 else if j = 1 then 218605235096673 else if j = 2 then 218325871180786 else if j = 3 then 305171831512611 else if j = 4 then 308372135914108 else if j = 5 then 21267887629055814127 else 0

noncomputable def sc : Int × Int × Int := (154742504910672534362390528, 1208925819614629174706176, 1208925819614629174706176)
noncomputable def Tn : Int := -2669983794901137602993777132711940143253380652945815962433802009777774657225800687528702608670720
noncomputable def t0n : Int := 6044629098073145873530
noncomputable def Un : Int := 0
noncomputable def B0 : BoxL := ([51548476055785826546553873, 38879650557574936551257, 135218352923896273190886, 0], [96472280405247408141553, 257481129520363818221, 135218352923896273190887, 0])
noncomputable def t1 : Tr := Tr.lf

-- stage-1 literals per stage-1 leaf
set_option maxHeartbeats 0 in
noncomputable def outsL : List (List (Nat × CTM)) := [
  [(0, ((⟨51509596405228251610002616, fun t => if t = 0 then 1208925819614629174706176 else if t = 1 then (-1208925819614629174706176) else 0, fun s t => if s = 0 ∧ t = 0 then 0 else if s = 0 ∧ t = 1 then 0 else if s = 1 ∧ t = 1 then 0 else 0, 1024⟩ : TM),
     (⟨0, fun t => if t = 0 then 0 else if t = 1 then 0 else 0, fun s t => if s = 0 ∧ t = 0 then 0 else if s = 0 ∧ t = 1 then 0 else if s = 1 ∧ t = 1 then 0 else 0, 1024⟩ : TM))),
   (1, ((⟨51587355706343401483105130, fun t => if t = 0 then 1208925819614629174706176 else if t = 1 then 1208925819614629174706176 else 0, fun s t => if s = 0 ∧ t = 0 then 0 else if s = 0 ∧ t = 1 then 0 else if s = 1 ∧ t = 1 then 0 else 0, 1024⟩ : TM),
     (⟨0, fun t => if t = 0 then 0 else if t = 1 then 0 else 0, fun s t => if s = 0 ∧ t = 0 then 0 else if s = 0 ∧ t = 1 then 0 else if s = 1 ∧ t = 1 then 0 else 0, 1024⟩ : TM))),
   (2, ((⟨(-14218793212494067776252), fun t => if t = 0 then 334466698695325684525 else if t = 1 then (-1331843759158585786465) else 0, fun s t => if s = 0 ∧ t = 0 then (-7867561134170469008) else if s = 0 ∧ t = 1 then 62516758288873464617 else if s = 1 ∧ t = 1 then (-31117011963455586917) else 0, 123992310399170⟩ : TM),
     (⟨11172484054467343287961081, fun t => if t = 0 then 130813416244072651719941 else if t = 1 then 262810127664597029572788 else 0, fun s t => if s = 0 ∧ t = 0 then (-765850847502932406544) else if s = 0 ∧ t = 1 then (-3104904412871818042216) else if s = 1 ∧ t = 1 then 15385682604586018425516 else 0, 5971782404391925⟩ : TM))),
   (3, ((⟨(-602714572660948355796699), fun t => if t = 0 then (-72234750193614267599) else if t = 1 then (-28332816284252006366494) else 0, fun s t => if s = 0 ∧ t = 0 then 2244160740190459499 else if s = 0 ∧ t = 1 then 663303335351827400333 else if s = 1 ∧ t = 1 then (-668611163600914504841) else 0, 217434000755077⟩ : TM),
     (⟨(-1050077224253961118746368), fun t => if t = 0 then 91165278322180677841 else if t = 1 then (-49217554349439760352634) else 0, fun s t => if s = 0 ∧ t = 0 then (-2456557233859024250) else if s = 0 ∧ t = 1 then 1157291218109024835890 else if s = 1 ∧ t = 1 then (-1153009357428131619225) else 0, 218605235097701⟩ : TM))),
   (4, ((⟨(-606208611672809218133795), fun t => if t = 0 then 72064117072511820171 else if t = 1 then 28371990557869481121375 else 0, fun s t => if s = 0 ∧ t = 0 then (-2236779701638329084) else if s = 0 ∧ t = 1 then (-666603105142860001136) else if s = 1 ∧ t = 1 then (-661212793085802515100) else 0, 217901187488169⟩ : TM),
     (⟨(-1043848415855946098234953), fun t => if t = 0 then (-90917769855445578142) else if t = 1 then 48997400393889458717701 else 0, fun s t => if s = 0 ∧ t = 0 then 2447054256204902500 else if s = 0 ∧ t = 1 then (-1146120807494446727656) else if s = 1 ∧ t = 1 then (-1150331132008195649287) else 0, 218325871181814⟩ : TM))),
   (5, ((⟨65748830343111896599709, fun t => if t = 0 then (-776265614454858774390) else if t = 1 then 1608062994163949743367 else 0, fun s t => if s = 0 ∧ t = 0 then 13719573969419167394 else if s = 0 ∧ t = 1 then (-58436712920678494915) else if s = 1 ∧ t = 1 then (-52959182833983012030) else 0, 193129900194182⟩ : TM),
     (⟨112880186761293594873018, fun t => if t = 0 then (-1313213789176726175599) else if t = 1 then 2659630486545167964677 else 0, fun s t => if s = 0 ∧ t = 0 then 22936037583149268799 else if s = 0 ∧ t = 1 then (-93466114321018758434) else if s = 1 ∧ t = 1 then (-92166443784593875648) else 0, 305171831513639⟩ : TM))),
   (6, ((⟨65935522668253737908145, fun t => if t = 0 then (-786166476430155141870) else if t = 1 then (-1588323650071914311881) else 0, fun s t => if s = 0 ∧ t = 0 then 14087967700548050679 else if s = 0 ∧ t = 1 then 56974730841712506973 else if s = 1 ∧ t = 1 then (-53967971854977162447) else 0, 214707129827827⟩ : TM),
     (⟨112535176029476699326459, fun t => if t = 0 then (-1298866923718292724278) else if t = 1 then (-2687044156425691314424) else 0, fun s t => if s = 0 ∧ t = 0 then 22460718111378956717 else if s = 0 ∧ t = 1 then 95251800707506254575 else if s = 1 ∧ t = 1 then (-90935760114546380197) else 0, 308372135915136⟩ : TM))),
   (7, ((⟨204624023963601382058368760, fun t => if t = 0 then 6559469836875475728309403 else if t = 1 then (-1693988445184596758334149466) else 0, fun s t => if s = 0 ∧ t = 0 then 20046497331439427051808 else if s = 0 ∧ t = 1 then (-97649064722345008466128241) else if s = 1 ∧ t = 1 then (-24122400462629533085501909780) else 0, 20362831933747281178⟩ : TM),
     (⟨2534410955456254270579416, fun t => if t = 0 then 1134951807879904926553827 else if t = 1 then 2773076089854102448073776643 else 0, fun s t => if s = 0 ∧ t = 0 then 24692421363163269965167 else if s = 0 ∧ t = 1 then 95665044153046334140400866 else if s = 1 ∧ t = 1 then (-45615260050431403380786786463) else 0, 21267887629055815155⟩ : TM))),
   (50, ((⟨8762060308430885, fun t => if t = 0 then (-1054835194196635) else if t = 1 then 199826202386500158 else 0, fun s t => if s = 0 ∧ t = 0 then 75499136038111 else if s = 0 ∧ t = 1 then (-25986720258672169) else if s = 1 ∧ t = 1 then (-3387167408983450228) else 0, 317559548620⟩ : TM),
     (⟨(-325717098007076), fun t => if t = 0 then (-96313886442045) else if t = 1 then (-366796510148805497) else 0, fun s t => if s = 0 ∧ t = 0 then 14640229719328 else if s = 0 ∧ t = 1 then 38709691231109381 else if s = 1 ∧ t = 1 then (-5702664555599929533) else 0, 320148140407⟩ : TM))),
   (51, ((⟨373331583164809698, fun t => if t = 0 then (-36182082868542039) else if t = 1 then 8505380717615845594 else 0, fun s t => if s = 0 ∧ t = 0 then 2162012327106367 else if s = 0 ∧ t = 1 then (-906354369837823196) else if s = 1 ∧ t = 1 then (-144519372830397771994) else 0, 13642005518321⟩ : TM),
     (⟨(-13878069264808046), fun t => if t = 0 then (-4429434082420707) else if t = 1 then (-15628044439338801795) else 0, fun s t => if s = 0 ∧ t = 0 then 527473207759320 else if s = 0 ∧ t = 1 then 1282632244102796379 else if s = 1 ∧ t = 1 then (-242610849369719316749) else 0, 13747203746250⟩ : TM))),
   (52, ((⟨373895167526114488, fun t => if t = 0 then (-36249930908646386) else if t = 1 then 8535757856664410580 else 0, fun s t => if s = 0 ∧ t = 0 then 2166868506003260 else if s = 0 ∧ t = 1 then (-910135531704687327) else if s = 1 ∧ t = 1 then (-144337586374229066761) else 0, 13662431261640⟩ : TM),
     (⟨(-13899019709815795), fun t => if t = 0 then (-4435629086593755) else if t = 1 then (-15652288586849301229) else 0, fun s t => if s = 0 ∧ t = 0 then 528414881774937 else if s = 0 ∧ t = 1 then 1284929461850354416 else if s = 1 ∧ t = 1 then (-243711243398931553840) else 0, 13767795990346⟩ : TM))),
   (54, ((⟨1208925820565566254965094, fun t => if t = 0 then (-125903393075510) else if t = 1 then 21088460183613395 else 0, fun s t => if s = 0 ∧ t = 0 then 9776634589053 else if s = 0 ∧ t = 1 then (-2991638314630301) else if s = 1 ∧ t = 1 then (-377325827575046284) else 0, 59743192628261982548⟩ : TM),
     (⟨(-49957637136898), fun t => if t = 0 then (-7769250727679) else if t = 1 then (-40163666894447222) else 0, fun s t => if s = 0 ∧ t = 0 then 1502619368587 else if s = 0 ∧ t = 1 then 4728165599051920 else if s = 1 ∧ t = 1 then (-613617095801817005) else 0, 62509552082516755654⟩ : TM))),
   (86, ((⟨(-59498364346223169499997632876756501), fun t => if t = 0 then (-6778705020462870184456364963336311) else if t = 1 then 6104618270726026444034988001334752619 else 0, fun s t => if s = 0 ∧ t = 0 then (-264363876071532128112776929520318) else if s = 0 ∧ t = 1 then 920531922969126549434429743110960412 else if s = 1 ∧ t = 1 then (-107413306798359375934609333909908057025) else 0, 88309231364487228627198716069423⟩ : TM),
     (⟨(-113909809038057761810425613493657897), fun t => if t = 0 then (-17215539793746542559105698041550507) else if t = 1 then 318250585712559911536238973228049286 else 0, fun s t => if s = 0 ∧ t = 0 then (-1075999105272001310195729412690400) else if s = 0 ∧ t = 1 then 173505885854090606987591301378666218 else if s = 1 ∧ t = 1 then 161540377410620226350191860293206181497 else 0, 88291898961838014852694507475747⟩ : TM))),
   (91, ((⟨43735413643903711, fun t => if t = 0 then (-3703470836815747) else if t = 1 then 3820906213112010510 else 0, fun s t => if s = 0 ∧ t = 0 then 190073096454050 else if s = 0 ∧ t = 1 then (-380629544375972829) else if s = 1 ∧ t = 1 then 28886536050641114195 else 0, 9909716263060⟩ : TM),
     (⟨67310903907409321, fun t => if t = 0 then (-7921368658480782) else if t = 1 then (-153741390133823442) else 0, fun s t => if s = 0 ∧ t = 0 then 551221268674269 else if s = 0 ∧ t = 1 then (-22688206867129978) else if s = 1 ∧ t = 1 then (-53411902341148692825) else 0, 9850185943649⟩ : TM))),
   (92, ((⟨33964523104993153830, fun t => if t = 0 then (-1643035394705390515) else if t = 1 then 3040805369091571729074 else 0, fun s t => if s = 0 ∧ t = 0 then 49777016631059475 else if s = 0 ∧ t = 1 then (-196260416997975270141) else if s = 1 ∧ t = 1 then 23627221747660799333129 else 0, 7762610634391462⟩ : TM),
     (⟨54068679852169473514, fun t => if t = 0 then (-4468974567562345047) else if t = 1 then (-75667893228718753571) else 0, fun s t => if s = 0 ∧ t = 0 then 230971616166924550 else if s = 0 ∧ t = 1 then (-26432792726024535905) else if s = 1 ∧ t = 1 then (-42126842580247678463106) else 0, 7708439861050655⟩ : TM))),
   (93, ((⟨(-388887445275919710), fun t => if t = 0 then 27480633358744463 else if t = 1 then (-35409596739276249458) else 0, fun s t => if s = 0 ∧ t = 0 then (-1174225260303567) else if s = 0 ∧ t = 1 then 3105695640727482432 else if s = 1 ∧ t = 1 then (-280152220483336212286) else 0, 37242448949711⟩ : TM),
     (⟨(-633555732364050496), fun t => if t = 0 then 67063873324248023 else if t = 1 then 513928502818163307 else 0, fun s t => if s = 0 ∧ t = 0 then (-4262156997882093) else if s = 0 ∧ t = 1 then 328250688650008821 else if s = 1 ∧ t = 1 then 487574052706625357413 else 0, 37172577125616⟩ : TM)))]]
noncomputable def outsOf (i : Nat) : List (Nat × CTM) := outsL.getD i []
set_option maxHeartbeats 0 in
theorem len1 : (leafBoxes t1 B0).length = 1 := by rfl
set_option maxHeartbeats 0 in
theorem s1_0 : MPBR.StageR.stage1P2R false (RCF2.EP.dS dP true) 2 (oOf (kdOfP (RCF2.EP.dS dP true)) ((leafBoxes t1 B0).getD 0 ([], []))) (hbOf ((leafBoxes t1 B0).getD 0 ([], []))) (rest1K1 sc ((leafBoxes t1 B0).getD 0 ([], []))) 24
    LK1EF.atqYKGc.ps (outsOf 0) = true := by decide +kernel

theorem hok1 : ∀ i < (leafBoxes t1 B0).length,
    MPBR.StageR.stage1P2R false (RCF2.EP.dS dP true) 2 (oOf (kdOfP (RCF2.EP.dS dP true)) ((leafBoxes t1 B0).getD i ([], [])))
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

end C3V3B.E1S.X5W.HG1_M00s1_q12


end

section

/-! mass-reality leaf filter for `C3V3B.E1S.X5W.HG1_M00s1_q12` (lamK1EB1 keep_mod_v1.py): 0 of 1 stage-1 leaves can hold a real m5 / m1 -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace C3V3B.E1S.X5W.HG1_M00s1_q12K

open HA1.GK HA1.GK.TM2 L8B.F1.Iv MinkALeaf

def keep : List Nat := []
noncomputable def b1 (j : Nat) : BoxL := (leafBoxes C3V3B.E1S.X5W.HG1_M00s1_q12.t1 C3V3B.E1S.X5W.HG1_M00s1_q12.B0).getD (keep.getD j 0) ([], [])
noncomputable def outs (j : Nat) : List (Nat × CTM) := C3V3B.E1S.X5W.HG1_M00s1_q12.outsOf (keep.getD j 0)

theorem hdead : ∀ i < (leafBoxes C3V3B.E1S.X5W.HG1_M00s1_q12.t1 C3V3B.E1S.X5W.HG1_M00s1_q12.B0).length, i ∉ keep →
    LK1Real.leafDead ((leafBoxes C3V3B.E1S.X5W.HG1_M00s1_q12.t1 C3V3B.E1S.X5W.HG1_M00s1_q12.B0).getD i ([], [])) (C3V3B.E1S.X5W.HG1_M00s1_q12.outsOf i) = true := by
  intro i hi hk
  rw [C3V3B.E1S.X5W.HG1_M00s1_q12.len1] at hi
  interval_cases i <;> first | exact absurd (by decide) hk | decide +kernel

end C3V3B.E1S.X5W.HG1_M00s1_q12K


end

section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-! line 207 record HG1_M00s1_q12 (c3aRibV3b e1s_emit_x5.py): X5 cells (zeta != 1), capped leaf; stage 1 = lamK1EB1 rotated R5hkYKGc (LK1EF.hS1_EBGT_YKR) -/
namespace C3V3B.E1S.X5W.HG1_M00s1_q12.Cap
open HA1.GK HA1.GK.TM2 L8B.F1.Iv MinkALeaf MinkALeaf.Rcp2 MinkA.CoreK1 MinkA.CoreK1.R5 RCF2.EC E1D.EBC C3V3B.E1S C3V3B.E1S.CxIv
theorem h27 : ∀ i < (leafBoxes C3V3B.E1S.X5W.HG1_M00s1_q12.t1 C3V3B.E1S.X5W.HG1_M00s1_q12.B0).length, ∀ sL ∈ C3V3B.E1S.X5W.HG1_M00s1_q12.outsOf i, sL.1 ≠ 27 := by
  intro i hi
  rw [C3V3B.E1S.X5W.HG1_M00s1_q12.len1] at hi
  interval_cases i <;> decide +kernel
noncomputable abbrev dP : RG.Eng.PCert := C3V3B.E1S.X5W.HG1_M00s1_q12.dP
noncomputable abbrev B0 : BoxL := C3V3B.E1S.X5W.HG1_M00s1_q12.B0
/-- **line 207 with the X5 cells: every point of the record's cell on the slab `B0` with `CapPt` and every label with `zetap ≠ 1`** (`hZ`);
the monotone law is the only other extra hypothesis; every stage-1 piece is dead by the mass ratio -/
theorem killCap (c : RG.Eng.Cert) (hc : c.huge = false) (hT : MPBR.TightR.TightOKR c dP) (hnd : RG.Eng.ndOK c = true)
    (hpos : ∀ r2 r3 : ℝ, c.prect.memR (RGC1H4.EngR.sOf r2 r3) (RGC1H4.EngR.dOf r2 r3) → 0 < r2 ∧ 0 < r3)
    (Rg : Set RG.GPt) (hRg : ∀ p ∈ Rg, ∃ r : ℝ, 0 < r ∧ p.2.2.2.2 = (r : ℂ))
    (hMonoR : ∀ p ∈ Rg, ∀ rho eps eps3 : ℂ, RCF2.BaseRel3B p rho eps eps3 → eps = 1 ∧ eps3 = 1 ∧ PlcAdapt1.MonoLawGP p)
    (hZ : ∀ p ∈ Rg, RCF2.zetap p ≠ 1) :
    RG.RestBoxKillAll (MPBR.StageR.cellGPPR c dP true B0 chartK1 (Rg ∩ {p | CapPt p})) :=
  LK1EF.cell_mono (fun R => MPBR.StageR.cellGPPR c dP true B0 chartK1 R) (fun R p => LK1EF.cellGPPR_iff c dP true B0 chartK1 R p) (fun p hp => hp.1)
    (LK1EF.kill_dead_of_cell (fun R => MPBR.StageR.cellGPPR c dP true B0 chartK1 R) (fun R p => LK1EF.cellGPPR_iff c dP true B0 chartK1 R p) Rg hMonoR C3V3B.E1S.X5W.HG1_M00s1_q12K.keep.length rfl C3V3B.E1S.X5W.HG1_M00s1_q12K.b1 C3V3B.E1S.X5W.HG1_M00s1_q12K.outs
      (LK1Real.hS1_filter _ _ _ _ (LK1EF.hS1_EBGT_YKR c dP true hT C3V3B.E1S.X5W.HG1_M00s1_q12.sc hnd hpos C3V3B.E1S.X5W.HG1_M00s1_q12.t1 C3V3B.E1S.X5W.HG1_M00s1_q12.B0 C3V3B.E1S.X5W.HG1_M00s1_q12.outsOf _ (fun p hp => hRg p hp.1)
      (by rw [hc]; exact C3V3B.E1S.X5W.HG1_M00s1_q12.hok1) C3V3B.E1S.X5W.HG1_M00s1_q12.h11 h27 (fun p hp => hp.2)) C3V3B.E1S.X5W.HG1_M00s1_q12K.keep C3V3B.E1S.X5W.HG1_M00s1_q12K.hdead))
end C3V3B.E1S.X5W.HG1_M00s1_q12.Cap
end

#print axioms C3V3B.E1S.X5W.HG1_M00s1_q12.Cap.killCap

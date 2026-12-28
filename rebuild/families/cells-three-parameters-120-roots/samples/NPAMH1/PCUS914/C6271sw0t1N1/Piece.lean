import NPAMH1.PCUS914.C6271sw0t1N1.B0
import NPAMH1.PCUS914.C6271sw0t1N1.B1
import NPAMH1.PCUS914.C6271sw0t1N1.B2
import NPAMH1.PCUS914.C6271sw0t1N1.B3
import NPAMH1.PCUS914.C6271sw0t1N1.B4
import NPAMH1.PCUS914.C6271sw0t1N1.B5

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! # NPAMH1.PCUS914.C6271sw0t1N1.Piece (npaMMHi1 npamh_emit_b2u_v1): route (c) U-chart mixed piece over w [469/512, 1877/2048], q [169/200, 17/20], t [187/250, 94/125] -/

namespace NPAMH1.PCUS914.C6271sw0t1N1

open HA1.GK L8B.F1.Iv HA1.GK.TM2 HRA1.RA NPAL1.RAG NPAMM1.FNR NPAMH1.BNR NPAMH1.BNRU NPAMH1.PBL NPAMH1.PBLU

noncomputable section

noncomputable def TL : List KDataT := [R000.D, R001.D, R002.D, R003.D, R004.D, R005.D, R006.D, R007.D, R008.D, R009.D, R010.D, R011.D, R012.D, R013.D, R014.D, R015.D, R016.D, R017.D, R018.D, R019.D, R020.D, R021.D, R022.D, R023.D, R024.D, R025.D, R026.D, R027.D, R028.D, R029.D, R030.D, R031.D, R032.D, R033.D, R034.D, R035.D, R036.D, R037.D, R038.D, R039.D, R040.D, R041.D, R042.D, R043.D, R044.D, R045.D, R046.D, R047.D, R048.D, R049.D, R050.D, R051.D, R052.D, R053.D, R054.D, R055.D, R056.D, R057.D, R058.D, R059.D, R060.D, R061.D, R062.D, R063.D, R064.D, R065.D, R066.D, R067.D, R068.D, R069.D, R070.D, R071.D, R072.D, R073.D, R074.D, R075.D, R076.D, R077.D, R078.D, R079.D, R080.D, R081.D, R082.D, R083.D, R084.D, R085.D, R086.D, R087.D, R088.D, R089.D, R090.D, R091.D, R092.D, R093.D, R094.D, R095.D, R096.D, R097.D, R098.D, R099.D, R100.D, R101.D, R102.D, R103.D, R104.D, R105.D, R106.D, R107.D, R108.D, R109.D, R110.D, R111.D, R112.D, R113.D, R114.D, R115.D, R116.D, R117.D, R118.D, R119.D]
noncomputable def QsL : List (Nat → CE) := [R000.Qs, R001.Qs, R002.Qs, R003.Qs, R004.Qs, R005.Qs, R006.Qs, R007.Qs, R008.Qs, R009.Qs, R010.Qs, R011.Qs, R012.Qs, R013.Qs, R014.Qs, R015.Qs, R016.Qs, R017.Qs, R018.Qs, R019.Qs, R020.Qs, R021.Qs, R022.Qs, R023.Qs, R024.Qs, R025.Qs, R026.Qs, R027.Qs, R028.Qs, R029.Qs, R030.Qs, R031.Qs, R032.Qs, R033.Qs, R034.Qs, R035.Qs, R036.Qs, R037.Qs, R038.Qs, R039.Qs, R040.Qs, R041.Qs, R042.Qs, R043.Qs, R044.Qs, R045.Qs, R046.Qs, R047.Qs, R048.Qs, R049.Qs, R050.Qs, R051.Qs, R052.Qs, R053.Qs, R054.Qs, R055.Qs, R056.Qs, R057.Qs, R058.Qs, R059.Qs, R060.Qs, R061.Qs, R062.Qs, R063.Qs, R064.Qs, R065.Qs, R066.Qs, R067.Qs, R068.Qs, R069.Qs, R070.Qs, R071.Qs, R072.Qs, R073.Qs, R074.Qs, R075.Qs, R076.Qs, R077.Qs, R078.Qs, R079.Qs, R080.Qs, R081.Qs, R082.Qs, R083.Qs, R084.Qs, R085.Qs, R086.Qs, R087.Qs, R088.Qs, R089.Qs, R090.Qs, R091.Qs, R092.Qs, R093.Qs, R094.Qs, R095.Qs, R096.Qs, R097.Qs, R098.Qs, R099.Qs, R100.Qs, R101.Qs, R102.Qs, R103.Qs, R104.Qs, R105.Qs, R106.Qs, R107.Qs, R108.Qs, R109.Qs, R110.Qs, R111.Qs, R112.Qs, R113.Qs, R114.Qs, R115.Qs, R116.Qs, R117.Qs, R118.Qs, R119.Qs]
noncomputable def RL : List NPTL1.PT2.RectZ := [R000.R, R001.R, R002.R, R003.R, R004.R, R005.R, R006.R, R007.R, R008.R, R009.R, R010.R, R011.R, R012.R, R013.R, R014.R, R015.R, R016.R, R017.R, R018.R, R019.R, R020.R, R021.R, R022.R, R023.R, R024.R, R025.R, R026.R, R027.R, R028.R, R029.R, R030.R, R031.R, R032.R, R033.R, R034.R, R035.R, R036.R, R037.R, R038.R, R039.R, R040.R, R041.R, R042.R, R043.R, R044.R, R045.R, R046.R, R047.R, R048.R, R049.R, R050.R, R051.R, R052.R, R053.R, R054.R, R055.R, R056.R, R057.R, R058.R, R059.R, R060.R, R061.R, R062.R, R063.R, R064.R, R065.R, R066.R, R067.R, R068.R, R069.R, R070.R, R071.R, R072.R, R073.R, R074.R, R075.R, R076.R, R077.R, R078.R, R079.R, R080.R, R081.R, R082.R, R083.R, R084.R, R085.R, R086.R, R087.R, R088.R, R089.R, R090.R, R091.R, R092.R, R093.R, R094.R, R095.R, R096.R, R097.R, R098.R, R099.R, R100.R, R101.R, R102.R, R103.R, R104.R, R105.R, R106.R, R107.R, R108.R, R109.R, R110.R, R111.R, R112.R, R113.R, R114.R, R115.R, R116.R, R117.R, R118.R, R119.R]
noncomputable def tagL : List (Fin 9) := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 5, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 7, 8, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 7, 8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 7, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 7, 8]
noncomputable def kcL : List Nat := [3, 2, 2, 3, 2, 2, 3, 3, 2, 3, 3, 2, 2, 2, 3, 2, 2, 3, 3, 2, 3, 2, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 2, 2, 3, 2, 3, 2, 3, 3, 2, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 2, 2, 2, 3, 2, 2, 2, 3, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 2, 2, 3, 2, 2, 2, 2, 3, 2, 3, 3, 2, 2, 3, 2, 3, 3, 2, 2, 3, 2, 2, 2, 3, 3, 2, 2, 3, 2, 3, 3, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2]
noncomputable def T : Fin 120 → KDataT := fun i => TL.getD i.val R000.D
noncomputable def Qs : Fin 120 → Nat → CE := fun i => QsL.getD i.val R000.Qs
noncomputable def R : Fin 120 → NPTL1.PT2.RectZ := fun i => RL.getD i.val R000.R
noncomputable def tag : Fin 120 → Fin 9 := fun i => tagL.getD i.val 0
noncomputable def kc : Fin 120 → Nat := fun i => kcL.getD i.val 0
noncomputable def cenT : Fin 120 → Nat → Int := fun i => (T i).pc
noncomputable def widT : Fin 120 → Nat → Int := fun i => (T i).h

theorem okAll : ∀ i : Fin 120, NPTL1.PT2.RecOK4 NPTL1.CO43E.certO43E (NPAMH1.BNRU.kfQI2BU (tag i)) 3 (Qs i) (cenT i) (widT i) (kc i) (T i) := fun i => match i with
  | ⟨0, _⟩ => R000.ok
  | ⟨1, _⟩ => R001.ok
  | ⟨2, _⟩ => R002.ok
  | ⟨3, _⟩ => R003.ok
  | ⟨4, _⟩ => R004.ok
  | ⟨5, _⟩ => R005.ok
  | ⟨6, _⟩ => R006.ok
  | ⟨7, _⟩ => R007.ok
  | ⟨8, _⟩ => R008.ok
  | ⟨9, _⟩ => R009.ok
  | ⟨10, _⟩ => R010.ok
  | ⟨11, _⟩ => R011.ok
  | ⟨12, _⟩ => R012.ok
  | ⟨13, _⟩ => R013.ok
  | ⟨14, _⟩ => R014.ok
  | ⟨15, _⟩ => R015.ok
  | ⟨16, _⟩ => R016.ok
  | ⟨17, _⟩ => R017.ok
  | ⟨18, _⟩ => R018.ok
  | ⟨19, _⟩ => R019.ok
  | ⟨20, _⟩ => R020.ok
  | ⟨21, _⟩ => R021.ok
  | ⟨22, _⟩ => R022.ok
  | ⟨23, _⟩ => R023.ok
  | ⟨24, _⟩ => R024.ok
  | ⟨25, _⟩ => R025.ok
  | ⟨26, _⟩ => R026.ok
  | ⟨27, _⟩ => R027.ok
  | ⟨28, _⟩ => R028.ok
  | ⟨29, _⟩ => R029.ok
  | ⟨30, _⟩ => R030.ok
  | ⟨31, _⟩ => R031.ok
  | ⟨32, _⟩ => R032.ok
  | ⟨33, _⟩ => R033.ok
  | ⟨34, _⟩ => R034.ok
  | ⟨35, _⟩ => R035.ok
  | ⟨36, _⟩ => R036.ok
  | ⟨37, _⟩ => R037.ok
  | ⟨38, _⟩ => R038.ok
  | ⟨39, _⟩ => R039.ok
  | ⟨40, _⟩ => R040.ok
  | ⟨41, _⟩ => R041.ok
  | ⟨42, _⟩ => R042.ok
  | ⟨43, _⟩ => R043.ok
  | ⟨44, _⟩ => R044.ok
  | ⟨45, _⟩ => R045.ok
  | ⟨46, _⟩ => R046.ok
  | ⟨47, _⟩ => R047.ok
  | ⟨48, _⟩ => R048.ok
  | ⟨49, _⟩ => R049.ok
  | ⟨50, _⟩ => R050.ok
  | ⟨51, _⟩ => R051.ok
  | ⟨52, _⟩ => R052.ok
  | ⟨53, _⟩ => R053.ok
  | ⟨54, _⟩ => R054.ok
  | ⟨55, _⟩ => R055.ok
  | ⟨56, _⟩ => R056.ok
  | ⟨57, _⟩ => R057.ok
  | ⟨58, _⟩ => R058.ok
  | ⟨59, _⟩ => R059.ok
  | ⟨60, _⟩ => R060.ok
  | ⟨61, _⟩ => R061.ok
  | ⟨62, _⟩ => R062.ok
  | ⟨63, _⟩ => R063.ok
  | ⟨64, _⟩ => R064.ok
  | ⟨65, _⟩ => R065.ok
  | ⟨66, _⟩ => R066.ok
  | ⟨67, _⟩ => R067.ok
  | ⟨68, _⟩ => R068.ok
  | ⟨69, _⟩ => R069.ok
  | ⟨70, _⟩ => R070.ok
  | ⟨71, _⟩ => R071.ok
  | ⟨72, _⟩ => R072.ok
  | ⟨73, _⟩ => R073.ok
  | ⟨74, _⟩ => R074.ok
  | ⟨75, _⟩ => R075.ok
  | ⟨76, _⟩ => R076.ok
  | ⟨77, _⟩ => R077.ok
  | ⟨78, _⟩ => R078.ok
  | ⟨79, _⟩ => R079.ok
  | ⟨80, _⟩ => R080.ok
  | ⟨81, _⟩ => R081.ok
  | ⟨82, _⟩ => R082.ok
  | ⟨83, _⟩ => R083.ok
  | ⟨84, _⟩ => R084.ok
  | ⟨85, _⟩ => R085.ok
  | ⟨86, _⟩ => R086.ok
  | ⟨87, _⟩ => R087.ok
  | ⟨88, _⟩ => R088.ok
  | ⟨89, _⟩ => R089.ok
  | ⟨90, _⟩ => R090.ok
  | ⟨91, _⟩ => R091.ok
  | ⟨92, _⟩ => R092.ok
  | ⟨93, _⟩ => R093.ok
  | ⟨94, _⟩ => R094.ok
  | ⟨95, _⟩ => R095.ok
  | ⟨96, _⟩ => R096.ok
  | ⟨97, _⟩ => R097.ok
  | ⟨98, _⟩ => R098.ok
  | ⟨99, _⟩ => R099.ok
  | ⟨100, _⟩ => R100.ok
  | ⟨101, _⟩ => R101.ok
  | ⟨102, _⟩ => R102.ok
  | ⟨103, _⟩ => R103.ok
  | ⟨104, _⟩ => R104.ok
  | ⟨105, _⟩ => R105.ok
  | ⟨106, _⟩ => R106.ok
  | ⟨107, _⟩ => R107.ok
  | ⟨108, _⟩ => R108.ok
  | ⟨109, _⟩ => R109.ok
  | ⟨110, _⟩ => R110.ok
  | ⟨111, _⟩ => R111.ok
  | ⟨112, _⟩ => R112.ok
  | ⟨113, _⟩ => R113.ok
  | ⟨114, _⟩ => R114.ok
  | ⟨115, _⟩ => R115.ok
  | ⟨116, _⟩ => R116.ok
  | ⟨117, _⟩ => R117.ok
  | ⟨118, _⟩ => R118.ok
  | ⟨119, _⟩ => R119.ok
  | ⟨n + 120, h⟩ => absurd h (by omega)

theorem cPhAll : ∀ i : Fin 120, NPTL1.CO43E.certO43E.pos (T i) (CHTail.GK.csubst (NPTL1.PT2.shF 3 7 3 (Qs i))
    (NPAMMF1.UFV.ePhG (NPAMH1.UFN4.eW4K (base5U (tag i))) (NPAMH1.UFN4.eCW4K D4.toKDataA cs (base5U (tag i))) aU)) = true := fun i => match i with
  | ⟨0, _⟩ => R000.cPh
  | ⟨1, _⟩ => R001.cPh
  | ⟨2, _⟩ => R002.cPh
  | ⟨3, _⟩ => R003.cPh
  | ⟨4, _⟩ => R004.cPh
  | ⟨5, _⟩ => R005.cPh
  | ⟨6, _⟩ => R006.cPh
  | ⟨7, _⟩ => R007.cPh
  | ⟨8, _⟩ => R008.cPh
  | ⟨9, _⟩ => R009.cPh
  | ⟨10, _⟩ => R010.cPh
  | ⟨11, _⟩ => R011.cPh
  | ⟨12, _⟩ => R012.cPh
  | ⟨13, _⟩ => R013.cPh
  | ⟨14, _⟩ => R014.cPh
  | ⟨15, _⟩ => R015.cPh
  | ⟨16, _⟩ => R016.cPh
  | ⟨17, _⟩ => R017.cPh
  | ⟨18, _⟩ => R018.cPh
  | ⟨19, _⟩ => R019.cPh
  | ⟨20, _⟩ => R020.cPh
  | ⟨21, _⟩ => R021.cPh
  | ⟨22, _⟩ => R022.cPh
  | ⟨23, _⟩ => R023.cPh
  | ⟨24, _⟩ => R024.cPh
  | ⟨25, _⟩ => R025.cPh
  | ⟨26, _⟩ => R026.cPh
  | ⟨27, _⟩ => R027.cPh
  | ⟨28, _⟩ => R028.cPh
  | ⟨29, _⟩ => R029.cPh
  | ⟨30, _⟩ => R030.cPh
  | ⟨31, _⟩ => R031.cPh
  | ⟨32, _⟩ => R032.cPh
  | ⟨33, _⟩ => R033.cPh
  | ⟨34, _⟩ => R034.cPh
  | ⟨35, _⟩ => R035.cPh
  | ⟨36, _⟩ => R036.cPh
  | ⟨37, _⟩ => R037.cPh
  | ⟨38, _⟩ => R038.cPh
  | ⟨39, _⟩ => R039.cPh
  | ⟨40, _⟩ => R040.cPh
  | ⟨41, _⟩ => R041.cPh
  | ⟨42, _⟩ => R042.cPh
  | ⟨43, _⟩ => R043.cPh
  | ⟨44, _⟩ => R044.cPh
  | ⟨45, _⟩ => R045.cPh
  | ⟨46, _⟩ => R046.cPh
  | ⟨47, _⟩ => R047.cPh
  | ⟨48, _⟩ => R048.cPh
  | ⟨49, _⟩ => R049.cPh
  | ⟨50, _⟩ => R050.cPh
  | ⟨51, _⟩ => R051.cPh
  | ⟨52, _⟩ => R052.cPh
  | ⟨53, _⟩ => R053.cPh
  | ⟨54, _⟩ => R054.cPh
  | ⟨55, _⟩ => R055.cPh
  | ⟨56, _⟩ => R056.cPh
  | ⟨57, _⟩ => R057.cPh
  | ⟨58, _⟩ => R058.cPh
  | ⟨59, _⟩ => R059.cPh
  | ⟨60, _⟩ => R060.cPh
  | ⟨61, _⟩ => R061.cPh
  | ⟨62, _⟩ => R062.cPh
  | ⟨63, _⟩ => R063.cPh
  | ⟨64, _⟩ => R064.cPh
  | ⟨65, _⟩ => R065.cPh
  | ⟨66, _⟩ => R066.cPh
  | ⟨67, _⟩ => R067.cPh
  | ⟨68, _⟩ => R068.cPh
  | ⟨69, _⟩ => R069.cPh
  | ⟨70, _⟩ => R070.cPh
  | ⟨71, _⟩ => R071.cPh
  | ⟨72, _⟩ => R072.cPh
  | ⟨73, _⟩ => R073.cPh
  | ⟨74, _⟩ => R074.cPh
  | ⟨75, _⟩ => R075.cPh
  | ⟨76, _⟩ => R076.cPh
  | ⟨77, _⟩ => R077.cPh
  | ⟨78, _⟩ => R078.cPh
  | ⟨79, _⟩ => R079.cPh
  | ⟨80, _⟩ => R080.cPh
  | ⟨81, _⟩ => R081.cPh
  | ⟨82, _⟩ => R082.cPh
  | ⟨83, _⟩ => R083.cPh
  | ⟨84, _⟩ => R084.cPh
  | ⟨85, _⟩ => R085.cPh
  | ⟨86, _⟩ => R086.cPh
  | ⟨87, _⟩ => R087.cPh
  | ⟨88, _⟩ => R088.cPh
  | ⟨89, _⟩ => R089.cPh
  | ⟨90, _⟩ => R090.cPh
  | ⟨91, _⟩ => R091.cPh
  | ⟨92, _⟩ => R092.cPh
  | ⟨93, _⟩ => R093.cPh
  | ⟨94, _⟩ => R094.cPh
  | ⟨95, _⟩ => R095.cPh
  | ⟨96, _⟩ => R096.cPh
  | ⟨97, _⟩ => R097.cPh
  | ⟨98, _⟩ => R098.cPh
  | ⟨99, _⟩ => R099.cPh
  | ⟨100, _⟩ => R100.cPh
  | ⟨101, _⟩ => R101.cPh
  | ⟨102, _⟩ => R102.cPh
  | ⟨103, _⟩ => R103.cPh
  | ⟨104, _⟩ => R104.cPh
  | ⟨105, _⟩ => R105.cPh
  | ⟨106, _⟩ => R106.cPh
  | ⟨107, _⟩ => R107.cPh
  | ⟨108, _⟩ => R108.cPh
  | ⟨109, _⟩ => R109.cPh
  | ⟨110, _⟩ => R110.cPh
  | ⟨111, _⟩ => R111.cPh
  | ⟨112, _⟩ => R112.cPh
  | ⟨113, _⟩ => R113.cPh
  | ⟨114, _⟩ => R114.cPh
  | ⟨115, _⟩ => R115.cPh
  | ⟨116, _⟩ => R116.cPh
  | ⟨117, _⟩ => R117.cPh
  | ⟨118, _⟩ => R118.cPh
  | ⟨119, _⟩ => R119.cPh
  | ⟨n + 120, h⟩ => absurd h (by omega)

theorem cRAll : ∀ i : Fin 120, HKD.RectP2.rectOK2 (T i) (NPTL1.PT2.shF (NPAMH1.BNRU.kfQI2BU (tag i)).k (NPAMH1.BNRU.kfQI2BU (tag i)).kd.n 3 (Qs i)) (NPAMH1.BNRU.kfQI2BU (tag i)).k (NPAMH1.BNRU.kfQI2BU (tag i)).kd.n (R i) = true := fun i => match i with
  | ⟨0, _⟩ => R000.rect
  | ⟨1, _⟩ => R001.rect
  | ⟨2, _⟩ => R002.rect
  | ⟨3, _⟩ => R003.rect
  | ⟨4, _⟩ => R004.rect
  | ⟨5, _⟩ => R005.rect
  | ⟨6, _⟩ => R006.rect
  | ⟨7, _⟩ => R007.rect
  | ⟨8, _⟩ => R008.rect
  | ⟨9, _⟩ => R009.rect
  | ⟨10, _⟩ => R010.rect
  | ⟨11, _⟩ => R011.rect
  | ⟨12, _⟩ => R012.rect
  | ⟨13, _⟩ => R013.rect
  | ⟨14, _⟩ => R014.rect
  | ⟨15, _⟩ => R015.rect
  | ⟨16, _⟩ => R016.rect
  | ⟨17, _⟩ => R017.rect
  | ⟨18, _⟩ => R018.rect
  | ⟨19, _⟩ => R019.rect
  | ⟨20, _⟩ => R020.rect
  | ⟨21, _⟩ => R021.rect
  | ⟨22, _⟩ => R022.rect
  | ⟨23, _⟩ => R023.rect
  | ⟨24, _⟩ => R024.rect
  | ⟨25, _⟩ => R025.rect
  | ⟨26, _⟩ => R026.rect
  | ⟨27, _⟩ => R027.rect
  | ⟨28, _⟩ => R028.rect
  | ⟨29, _⟩ => R029.rect
  | ⟨30, _⟩ => R030.rect
  | ⟨31, _⟩ => R031.rect
  | ⟨32, _⟩ => R032.rect
  | ⟨33, _⟩ => R033.rect
  | ⟨34, _⟩ => R034.rect
  | ⟨35, _⟩ => R035.rect
  | ⟨36, _⟩ => R036.rect
  | ⟨37, _⟩ => R037.rect
  | ⟨38, _⟩ => R038.rect
  | ⟨39, _⟩ => R039.rect
  | ⟨40, _⟩ => R040.rect
  | ⟨41, _⟩ => R041.rect
  | ⟨42, _⟩ => R042.rect
  | ⟨43, _⟩ => R043.rect
  | ⟨44, _⟩ => R044.rect
  | ⟨45, _⟩ => R045.rect
  | ⟨46, _⟩ => R046.rect
  | ⟨47, _⟩ => R047.rect
  | ⟨48, _⟩ => R048.rect
  | ⟨49, _⟩ => R049.rect
  | ⟨50, _⟩ => R050.rect
  | ⟨51, _⟩ => R051.rect
  | ⟨52, _⟩ => R052.rect
  | ⟨53, _⟩ => R053.rect
  | ⟨54, _⟩ => R054.rect
  | ⟨55, _⟩ => R055.rect
  | ⟨56, _⟩ => R056.rect
  | ⟨57, _⟩ => R057.rect
  | ⟨58, _⟩ => R058.rect
  | ⟨59, _⟩ => R059.rect
  | ⟨60, _⟩ => R060.rect
  | ⟨61, _⟩ => R061.rect
  | ⟨62, _⟩ => R062.rect
  | ⟨63, _⟩ => R063.rect
  | ⟨64, _⟩ => R064.rect
  | ⟨65, _⟩ => R065.rect
  | ⟨66, _⟩ => R066.rect
  | ⟨67, _⟩ => R067.rect
  | ⟨68, _⟩ => R068.rect
  | ⟨69, _⟩ => R069.rect
  | ⟨70, _⟩ => R070.rect
  | ⟨71, _⟩ => R071.rect
  | ⟨72, _⟩ => R072.rect
  | ⟨73, _⟩ => R073.rect
  | ⟨74, _⟩ => R074.rect
  | ⟨75, _⟩ => R075.rect
  | ⟨76, _⟩ => R076.rect
  | ⟨77, _⟩ => R077.rect
  | ⟨78, _⟩ => R078.rect
  | ⟨79, _⟩ => R079.rect
  | ⟨80, _⟩ => R080.rect
  | ⟨81, _⟩ => R081.rect
  | ⟨82, _⟩ => R082.rect
  | ⟨83, _⟩ => R083.rect
  | ⟨84, _⟩ => R084.rect
  | ⟨85, _⟩ => R085.rect
  | ⟨86, _⟩ => R086.rect
  | ⟨87, _⟩ => R087.rect
  | ⟨88, _⟩ => R088.rect
  | ⟨89, _⟩ => R089.rect
  | ⟨90, _⟩ => R090.rect
  | ⟨91, _⟩ => R091.rect
  | ⟨92, _⟩ => R092.rect
  | ⟨93, _⟩ => R093.rect
  | ⟨94, _⟩ => R094.rect
  | ⟨95, _⟩ => R095.rect
  | ⟨96, _⟩ => R096.rect
  | ⟨97, _⟩ => R097.rect
  | ⟨98, _⟩ => R098.rect
  | ⟨99, _⟩ => R099.rect
  | ⟨100, _⟩ => R100.rect
  | ⟨101, _⟩ => R101.rect
  | ⟨102, _⟩ => R102.rect
  | ⟨103, _⟩ => R103.rect
  | ⟨104, _⟩ => R104.rect
  | ⟨105, _⟩ => R105.rect
  | ⟨106, _⟩ => R106.rect
  | ⟨107, _⟩ => R107.rect
  | ⟨108, _⟩ => R108.rect
  | ⟨109, _⟩ => R109.rect
  | ⟨110, _⟩ => R110.rect
  | ⟨111, _⟩ => R111.rect
  | ⟨112, _⟩ => R112.rect
  | ⟨113, _⟩ => R113.rect
  | ⟨114, _⟩ => R114.rect
  | ⟨115, _⟩ => R115.rect
  | ⟨116, _⟩ => R116.rect
  | ⟨117, _⟩ => R117.rect
  | ⟨118, _⟩ => R118.rect
  | ⟨119, _⟩ => R119.rect
  | ⟨n + 120, h⟩ => absurd h (by omega)

theorem hqTAll : ∀ i : Fin 120, NPTL1.PT.qchkK 3 (cenT i) (widT i) (NPAMMW1.FNR4.LKQ (469 / 512 : ℚ) (1877 / 2048 : ℚ) (169 / 200 : ℚ) (17 / 20 : ℚ) (187 / 250 : ℚ) (94 / 125 : ℚ) (base5U (tag i))) (NPAMMW1.FNR4.HKQ (1877 / 2048 : ℚ) (169 / 200 : ℚ) (17 / 20 : ℚ) (187 / 250 : ℚ) (94 / 125 : ℚ) (base5U (tag i))) = true := fun i => match i with
  | ⟨0, _⟩ => R000.qT
  | ⟨1, _⟩ => R001.qT
  | ⟨2, _⟩ => R002.qT
  | ⟨3, _⟩ => R003.qT
  | ⟨4, _⟩ => R004.qT
  | ⟨5, _⟩ => R005.qT
  | ⟨6, _⟩ => R006.qT
  | ⟨7, _⟩ => R007.qT
  | ⟨8, _⟩ => R008.qT
  | ⟨9, _⟩ => R009.qT
  | ⟨10, _⟩ => R010.qT
  | ⟨11, _⟩ => R011.qT
  | ⟨12, _⟩ => R012.qT
  | ⟨13, _⟩ => R013.qT
  | ⟨14, _⟩ => R014.qT
  | ⟨15, _⟩ => R015.qT
  | ⟨16, _⟩ => R016.qT
  | ⟨17, _⟩ => R017.qT
  | ⟨18, _⟩ => R018.qT
  | ⟨19, _⟩ => R019.qT
  | ⟨20, _⟩ => R020.qT
  | ⟨21, _⟩ => R021.qT
  | ⟨22, _⟩ => R022.qT
  | ⟨23, _⟩ => R023.qT
  | ⟨24, _⟩ => R024.qT
  | ⟨25, _⟩ => R025.qT
  | ⟨26, _⟩ => R026.qT
  | ⟨27, _⟩ => R027.qT
  | ⟨28, _⟩ => R028.qT
  | ⟨29, _⟩ => R029.qT
  | ⟨30, _⟩ => R030.qT
  | ⟨31, _⟩ => R031.qT
  | ⟨32, _⟩ => R032.qT
  | ⟨33, _⟩ => R033.qT
  | ⟨34, _⟩ => R034.qT
  | ⟨35, _⟩ => R035.qT
  | ⟨36, _⟩ => R036.qT
  | ⟨37, _⟩ => R037.qT
  | ⟨38, _⟩ => R038.qT
  | ⟨39, _⟩ => R039.qT
  | ⟨40, _⟩ => R040.qT
  | ⟨41, _⟩ => R041.qT
  | ⟨42, _⟩ => R042.qT
  | ⟨43, _⟩ => R043.qT
  | ⟨44, _⟩ => R044.qT
  | ⟨45, _⟩ => R045.qT
  | ⟨46, _⟩ => R046.qT
  | ⟨47, _⟩ => R047.qT
  | ⟨48, _⟩ => R048.qT
  | ⟨49, _⟩ => R049.qT
  | ⟨50, _⟩ => R050.qT
  | ⟨51, _⟩ => R051.qT
  | ⟨52, _⟩ => R052.qT
  | ⟨53, _⟩ => R053.qT
  | ⟨54, _⟩ => R054.qT
  | ⟨55, _⟩ => R055.qT
  | ⟨56, _⟩ => R056.qT
  | ⟨57, _⟩ => R057.qT
  | ⟨58, _⟩ => R058.qT
  | ⟨59, _⟩ => R059.qT
  | ⟨60, _⟩ => R060.qT
  | ⟨61, _⟩ => R061.qT
  | ⟨62, _⟩ => R062.qT
  | ⟨63, _⟩ => R063.qT
  | ⟨64, _⟩ => R064.qT
  | ⟨65, _⟩ => R065.qT
  | ⟨66, _⟩ => R066.qT
  | ⟨67, _⟩ => R067.qT
  | ⟨68, _⟩ => R068.qT
  | ⟨69, _⟩ => R069.qT
  | ⟨70, _⟩ => R070.qT
  | ⟨71, _⟩ => R071.qT
  | ⟨72, _⟩ => R072.qT
  | ⟨73, _⟩ => R073.qT
  | ⟨74, _⟩ => R074.qT
  | ⟨75, _⟩ => R075.qT
  | ⟨76, _⟩ => R076.qT
  | ⟨77, _⟩ => R077.qT
  | ⟨78, _⟩ => R078.qT
  | ⟨79, _⟩ => R079.qT
  | ⟨80, _⟩ => R080.qT
  | ⟨81, _⟩ => R081.qT
  | ⟨82, _⟩ => R082.qT
  | ⟨83, _⟩ => R083.qT
  | ⟨84, _⟩ => R084.qT
  | ⟨85, _⟩ => R085.qT
  | ⟨86, _⟩ => R086.qT
  | ⟨87, _⟩ => R087.qT
  | ⟨88, _⟩ => R088.qT
  | ⟨89, _⟩ => R089.qT
  | ⟨90, _⟩ => R090.qT
  | ⟨91, _⟩ => R091.qT
  | ⟨92, _⟩ => R092.qT
  | ⟨93, _⟩ => R093.qT
  | ⟨94, _⟩ => R094.qT
  | ⟨95, _⟩ => R095.qT
  | ⟨96, _⟩ => R096.qT
  | ⟨97, _⟩ => R097.qT
  | ⟨98, _⟩ => R098.qT
  | ⟨99, _⟩ => R099.qT
  | ⟨100, _⟩ => R100.qT
  | ⟨101, _⟩ => R101.qT
  | ⟨102, _⟩ => R102.qT
  | ⟨103, _⟩ => R103.qT
  | ⟨104, _⟩ => R104.qT
  | ⟨105, _⟩ => R105.qT
  | ⟨106, _⟩ => R106.qT
  | ⟨107, _⟩ => R107.qT
  | ⟨108, _⟩ => R108.qT
  | ⟨109, _⟩ => R109.qT
  | ⟨110, _⟩ => R110.qT
  | ⟨111, _⟩ => R111.qT
  | ⟨112, _⟩ => R112.qT
  | ⟨113, _⟩ => R113.qT
  | ⟨114, _⟩ => R114.qT
  | ⟨115, _⟩ => R115.qT
  | ⟨116, _⟩ => R116.qT
  | ⟨117, _⟩ => R117.qT
  | ⟨118, _⟩ => R118.qT
  | ⟨119, _⟩ => R119.qT
  | ⟨n + 120, h⟩ => absurd h (by omega)

noncomputable def LNL : List Int := [(1048576), (1048576), (1048576), (1048576), (1048576), (1048576)]
noncomputable def LDL : List Int := [(3404852641), (2017921384), (162231854), (1769269), (22007063), (13042715)]
noncomputable def Lf : Nat → Int := fun k => LNL.getD k 0
noncomputable def Df : Nat → Int := fun k => LDL.getD k 0
noncomputable def LN2L : List Int := [(1048576), (1048576), (1048576), (1048576), (1048576), (1048576)]
noncomputable def LD2L : List Int := [(273), (462), (6075), (619465), (47153), (79816)]
noncomputable def L2f : Nat → Int := fun k => LN2L.getD k 0
noncomputable def D2f : Nat → Int := fun k => LD2L.getD k 0

noncomputable def check (i j : Nat) : Bool :=
  pairM9 (RL.getD i R000.R) (RL.getD j R000.R) (decide (tagL.getD i 0 = tagL.getD j 0))
    (commQU (tagL.getD i 0) (tagL.getD j 0)) (NPAMH1.BNRU.kfQI2BU (tagL.getD j 0)).sg (NPAMH1.BNRU.kfQI2BU (tagL.getD j 0)).kd.n
    (tieQ6U Lf Df 1048576 22007063 (tagL.getD i 0) (tagL.getD j 0)) (tieQ6rU L2f D2f (tagL.getD i 0) (tagL.getD j 0)) (crossQLU (tagL.getD i 0) (tagL.getD j 0)) (ySignQU (tagL.getD i 0) (tagL.getD j 0))
    (tieAQU 6883634538305484651439626 (tagL.getD i 0) (tagL.getD j 0)) (prod4QBU 43730620104603875689 73786976294838206464 18014398509481984 10642338203800681 (tagL.getD i 0) (tagL.getD j 0)) (prod4QU 43730620104603875689 73786976294838206464 18014398509481984 10642338203800681 (tagL.getD i 0) (tagL.getD j 0))

theorem pairsOK : pairsB 120 check = true := by decide +kernel

/-- **the route (c) U-chart mixed MM NR piece (order-4 U, Fin 9: plain/inv + B2QR + B2U)** -/
noncomputable def piece : RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1) :=
  NPAMH1.PI2BU.pieceNR5kT43I2BU NPTL1.CO43E.certO43E (469 / 512 : ℚ) (1877 / 2048 : ℚ) (169 / 200 : ℚ) (17 / 20 : ℚ) (187 / 250 : ℚ) (94 / 125 : ℚ) (by decide +kernel) (by norm_num)
    D4 cs hcs rfl rfl hUq (by decide +kernel) aU (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Lf Df (by decide +kernel) (by decide +kernel)
    1048576 22007063 (by decide) (by decide +kernel)
    L2f D2f (by decide +kernel) (by decide +kernel)
    6883634538305484651439626 (by decide +kernel)
    43730620104603875689 73786976294838206464 18014398509481984 10642338203800681 (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    120 tag kc T Qs cenT widT hqTAll okAll cPhAll R cRAll
    (fun i j h => pairs_of_pairsB 120 check pairsOK i j h) (by norm_num)

end

end NPAMH1.PCUS914.C6271sw0t1N1

#print axioms NPAMH1.PCUS914.C6271sw0t1N1.piece

import NPAMC1.WT.B.W942Q85T50w1N2.B0
import NPAMC1.WT.B.W942Q85T50w1N2.B1
import NPAMC1.WT.B.W942Q85T50w1N2.B2
import NPAMC1.WT.B.W942Q85T50w1N2.B3
import NPAMC1.WT.B.W942Q85T50w1N2.B4
import NPAMC1.WT.B.W942Q85T50w1N2.B5

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! # NPAMC1.WT.B.W942Q85T50w1N2.Piece (hpAL2r1e1 npamh_emit_v5c --cubic): mixed-form MM NR piece (118 cubic + 2 shifted records) over w [1885/2048, 943/1024], q [17/20, 43/50], t [4/5, 102/125] on HKD.PieceMMRouteACV1 (definitionally identical PieceC to NPAMH1.PieceNRI2T5RU4V3). -/

namespace NPAMC1.WT.B.W942Q85T50w1N2

open HA1.GK L8B.F1.Iv HA1.GK.TM2 HRA1.RA NPAL1.RAG NPAMM1.FNR

noncomputable section

noncomputable def RL : List NPTL1.PT2.RectZ := [R000.R, R001.R, R002.R, R003.R, R004.R, R005.R, R006.R, R007.R, R008.R, R009.R, R010.R, R011.R, R012.R, R013.R, R014.R, R015.R, R016.R, R017.R, R018.R, R019.R, R020.R, R021.R, R022.R, R023.R, R024.R, R025.R, R026.R, R027.R, R028.R, R029.R, R030.R, R031.R, R032.R, R033.R, R034.R, R035.R, R036.R, R037.R, R038.R, R039.R, R040.R, R041.R, R042.R, R043.R, R044.R, R045.R, R046.R, R047.R, R048.R, R049.R, R050.R, R051.R, R052.R, R053.R, R054.R, R055.R, R056.R, R057.R, R058.R, R059.R, R060.R, R061.R, R062.R, R063.R, R064.R, R065.R, R066.R, R067.R, R068.R, R069.R, R070.R, R071.R, R072.R, R073.R, R074.R, R075.R, R076.R, R077.R, R078.R, R079.R, R080.R, R081.R, R082.R, R083.R, R084.R, R085.R, R086.R, R087.R, R088.R, R089.R, R090.R, R091.R, R092.R, R093.R, R094.R, R095.R, R096.R, R097.R, R098.R, R099.R, R100.R, R101.R, R102.R, R103.R, R104.R, R105.R, R106.R, R107.R, R108.R, R109.R, R110.R, R111.R, R112.R, R113.R, R114.R, R115.R, R116.R, R117.R, R118.R, R119.R]
noncomputable def tagL : List (Fin 5) := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]
noncomputable def kcL : List Nat := [3, 2, 2, 3, 5, 4, 2, 2, 2, 3, 3, 2, 3, 6, 2, 3, 3, 2, 2, 3, 3, 2, 6, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 3, 2, 3, 2, 2, 3, 2, 3, 2, 3, 3, 3, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 3, 6, 3, 2, 3, 3, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 3, 2, 3, 3, 3, 2, 2, 3, 3, 2, 2, 3, 2, 3, 3, 2, 2, 3, 2, 3, 3, 2, 2, 3, 2, 3, 3, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
noncomputable def cenTL : List (Nat → Int) := [R000.D.pc, R001.D.pc, R002.D.pc, R003.D.pc, R004.D.pc, R005.D.pc, R006.D.pc, R007.D.pc, R008.D.pc, R009.D.pc, R010.D.pc, R011.D.pc, R012.D.pc, R013.D.pc, R014.D.pc, R015.D.pc, R016.D.pc, R017.D.pc, R018.D.pc, R019.D.pc, R020.D.pc, R021.D.pc, R022.D.pc, R023.D.pc, R024.D.pc, R025.D.pc, R026.D.pc, R027.D.pc, R028.D.pc, R029.D.pc, R030.D.pc, R031.D.pc, R032.D.pc, R033.D.pc, R034.D.pc, R035.D.pc, R036.D.pc, R037.D.pc, R038.D.pc, R039.D.pc, R040.D.pc, R041.D.pc, R042.D.pc, R043.D.pc, R044.D.pc, R045.D.pc, R046.D.pc, R047.D.pc, R048.D.pc, R049.D.pc, R050.D.pc, R051.D.pc, R052.D.pc, R053.D.pc, R054.D.pc, R055.D.pc, R056.D.pc, R057.D.pc, R058.D.pc, R059.D.pc, R060.D.pc, R061.D.pc, R062.D.pc, R063.D.pc, R064.D.pc, R065.D.pc, R066.D.pc, R067.D.pc, R068.D.pc, R069.D.pc, R070.D.pc, R071.D.pc, R072.D.pc, R073.D.pc, R074.D.pc, R075.D.pc, R076.D.pc, R077.D.pc, R078.D.pc, R079.D.pc, R080.D.pc, R081.D.pc, R082.D.pc, R083.D.pc, R084.D.pc, R085.D.pc, R086.D.pc, R087.D.pc, R088.D.pc, R089.D.pc, R090.D.pc, R091.D.pc, R092.D.pc, R093.D.pc, R094.D.pc, R095.D.pc, R096.D.pc, R097.D.pc, R098.D.pc, R099.D.pc, R100.D.pc, R101.D.pc, R102.D.pc, R103.D.pc, R104.D.pc, R105.D.pc, R106.D.pc, R107.D.pc, R108.D.pc, R109.D.pc, R110.D.pc, R111.D.pc, R112.D.pc, R113.D.pc, R114.D.pc, R115.D.pc, R116.D.pc, R117.D.pc, R118.D.pc, R119.D.pc]
noncomputable def widTL : List (Nat → Int) := [R000.D.h, R001.D.h, R002.D.h, R003.D.h, R004.D.h, R005.D.h, R006.D.h, R007.D.h, R008.D.h, R009.D.h, R010.D.h, R011.D.h, R012.D.h, R013.D.h, R014.D.h, R015.D.h, R016.D.h, R017.D.h, R018.D.h, R019.D.h, R020.D.h, R021.D.h, R022.D.h, R023.D.h, R024.D.h, R025.D.h, R026.D.h, R027.D.h, R028.D.h, R029.D.h, R030.D.h, R031.D.h, R032.D.h, R033.D.h, R034.D.h, R035.D.h, R036.D.h, R037.D.h, R038.D.h, R039.D.h, R040.D.h, R041.D.h, R042.D.h, R043.D.h, R044.D.h, R045.D.h, R046.D.h, R047.D.h, R048.D.h, R049.D.h, R050.D.h, R051.D.h, R052.D.h, R053.D.h, R054.D.h, R055.D.h, R056.D.h, R057.D.h, R058.D.h, R059.D.h, R060.D.h, R061.D.h, R062.D.h, R063.D.h, R064.D.h, R065.D.h, R066.D.h, R067.D.h, R068.D.h, R069.D.h, R070.D.h, R071.D.h, R072.D.h, R073.D.h, R074.D.h, R075.D.h, R076.D.h, R077.D.h, R078.D.h, R079.D.h, R080.D.h, R081.D.h, R082.D.h, R083.D.h, R084.D.h, R085.D.h, R086.D.h, R087.D.h, R088.D.h, R089.D.h, R090.D.h, R091.D.h, R092.D.h, R093.D.h, R094.D.h, R095.D.h, R096.D.h, R097.D.h, R098.D.h, R099.D.h, R100.D.h, R101.D.h, R102.D.h, R103.D.h, R104.D.h, R105.D.h, R106.D.h, R107.D.h, R108.D.h, R109.D.h, R110.D.h, R111.D.h, R112.D.h, R113.D.h, R114.D.h, R115.D.h, R116.D.h, R117.D.h, R118.D.h, R119.D.h]
noncomputable def R : Fin 120 → NPTL1.PT2.RectZ := fun i => RL.getD i.val R000.R
noncomputable def tag : Fin 120 → Fin 5 := fun i => tagL.getD i.val 0
noncomputable def kc : Fin 120 → Nat := fun i => kcL.getD i.val 0
noncomputable def cenT : Fin 120 → Nat → Int := fun i => cenTL.getD i.val R000.D.pc
noncomputable def widT : Fin 120 → Nat → Int := fun i => widTL.getD i.val R000.D.h

noncomputable def memI000 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R000.D.toKDataT.toKDataA R000.D.pc (NPAMH1.FQI2.kfQI2 ⟨0, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨0, by decide⟩).par (HKD.PTC.QsC R000.D R000.D.pc) P z
noncomputable def memI001 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R001.D.toKDataT.toKDataA R001.D.pc (NPAMH1.FQI2.kfQI2 ⟨0, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨0, by decide⟩).par (HKD.PTC.QsC R001.D R001.D.pc) P z
noncomputable def memI002 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R002.D.toKDataT.toKDataA R002.D.pc (NPAMH1.FQI2.kfQI2 ⟨0, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨0, by decide⟩).par (HKD.PTC.QsC R002.D R002.D.pc) P z
noncomputable def memI003 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R003.D.toKDataT.toKDataA R003.D.pc (NPAMH1.FQI2.kfQI2 ⟨0, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨0, by decide⟩).par (HKD.PTC.QsC R003.D R003.D.pc) P z
noncomputable def memI004 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R004.D.toKDataT.toKDataA R004.D.pc (NPAMH1.FQI2.kfQI2 ⟨0, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨0, by decide⟩).par (HKD.PTC.QsC R004.D R004.D.pc) P z
noncomputable def memI005 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R005.D.toKDataT.toKDataA R005.D.pc (NPAMH1.FQI2.kfQI2 ⟨0, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨0, by decide⟩).par (HKD.PTC.QsC R005.D R005.D.pc) P z
noncomputable def memI006 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R006.D.toKDataT.toKDataA R006.D.pc (NPAMH1.FQI2.kfQI2 ⟨0, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨0, by decide⟩).par (HKD.PTC.QsC R006.D R006.D.pc) P z
noncomputable def memI007 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R007.D.toKDataT.toKDataA R007.D.pc (NPAMH1.FQI2.kfQI2 ⟨0, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨0, by decide⟩).par (HKD.PTC.QsC R007.D R007.D.pc) P z
noncomputable def memI008 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R008.D.toKDataT.toKDataA R008.D.pc (NPAMH1.FQI2.kfQI2 ⟨0, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨0, by decide⟩).par (HKD.PTC.QsC R008.D R008.D.pc) P z
noncomputable def memI009 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R009.D.toKDataT.toKDataA R009.D.pc (NPAMH1.FQI2.kfQI2 ⟨0, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨0, by decide⟩).par (HKD.PTC.QsC R009.D R009.D.pc) P z
noncomputable def memI010 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R010.D.toKDataT.toKDataA R010.D.pc (NPAMH1.FQI2.kfQI2 ⟨0, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨0, by decide⟩).par (HKD.PTC.QsC R010.D R010.D.pc) P z
noncomputable def memI011 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R011.D.toKDataT.toKDataA R011.D.pc (NPAMH1.FQI2.kfQI2 ⟨0, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨0, by decide⟩).par (HKD.PTC.QsC R011.D R011.D.pc) P z
noncomputable def memI012 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R012.D.toKDataT.toKDataA R012.D.pc (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).par (HKD.PTC.QsC R012.D R012.D.pc) P z
noncomputable def memI013 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R013.D.toKDataT.toKDataA R013.D.pc (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).par (HKD.PTC.QsC R013.D R013.D.pc) P z
noncomputable def memI014 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R014.D.toKDataT.toKDataA R014.D.pc (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).par (HKD.PTC.QsC R014.D R014.D.pc) P z
noncomputable def memI015 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R015.D.toKDataT.toKDataA R015.D.pc (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).par (HKD.PTC.QsC R015.D R015.D.pc) P z
noncomputable def memI016 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R016.D.toKDataT.toKDataA R016.D.pc (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).par (HKD.PTC.QsC R016.D R016.D.pc) P z
noncomputable def memI017 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R017.D.toKDataT.toKDataA R017.D.pc (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).par (HKD.PTC.QsC R017.D R017.D.pc) P z
noncomputable def memI018 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R018.D.toKDataT.toKDataA R018.D.pc (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).par (HKD.PTC.QsC R018.D R018.D.pc) P z
noncomputable def memI019 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R019.D.toKDataT.toKDataA R019.D.pc (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).par (HKD.PTC.QsC R019.D R019.D.pc) P z
noncomputable def memI020 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R020.D.toKDataT.toKDataA R020.D.pc (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).par (HKD.PTC.QsC R020.D R020.D.pc) P z
noncomputable def memI021 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R021.D.toKDataT.toKDataA R021.D.pc (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).par (HKD.PTC.QsC R021.D R021.D.pc) P z
noncomputable def memI022 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R022.D.toKDataT.toKDataA R022.D.pc (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).par (HKD.PTC.QsC R022.D R022.D.pc) P z
noncomputable def memI023 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R023.D.toKDataT.toKDataA R023.D.pc (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).par (HKD.PTC.QsC R023.D R023.D.pc) P z
noncomputable def memI024 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R024.D.toKDataA R024.D.pc (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).par R024.Qs P z
noncomputable def memI025 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R025.D.toKDataA R025.D.pc (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).par R025.Qs P z
noncomputable def memI026 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R026.D.toKDataT.toKDataA R026.D.pc (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).par (HKD.PTC.QsC R026.D R026.D.pc) P z
noncomputable def memI027 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R027.D.toKDataT.toKDataA R027.D.pc (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).par (HKD.PTC.QsC R027.D R027.D.pc) P z
noncomputable def memI028 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R028.D.toKDataT.toKDataA R028.D.pc (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).par (HKD.PTC.QsC R028.D R028.D.pc) P z
noncomputable def memI029 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R029.D.toKDataT.toKDataA R029.D.pc (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).par (HKD.PTC.QsC R029.D R029.D.pc) P z
noncomputable def memI030 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R030.D.toKDataT.toKDataA R030.D.pc (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).par (HKD.PTC.QsC R030.D R030.D.pc) P z
noncomputable def memI031 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R031.D.toKDataT.toKDataA R031.D.pc (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).par (HKD.PTC.QsC R031.D R031.D.pc) P z
noncomputable def memI032 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R032.D.toKDataT.toKDataA R032.D.pc (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).par (HKD.PTC.QsC R032.D R032.D.pc) P z
noncomputable def memI033 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R033.D.toKDataT.toKDataA R033.D.pc (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).par (HKD.PTC.QsC R033.D R033.D.pc) P z
noncomputable def memI034 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R034.D.toKDataT.toKDataA R034.D.pc (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).par (HKD.PTC.QsC R034.D R034.D.pc) P z
noncomputable def memI035 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R035.D.toKDataT.toKDataA R035.D.pc (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).par (HKD.PTC.QsC R035.D R035.D.pc) P z
noncomputable def memI036 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R036.D.toKDataT.toKDataA R036.D.pc (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).par (HKD.PTC.QsC R036.D R036.D.pc) P z
noncomputable def memI037 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R037.D.toKDataT.toKDataA R037.D.pc (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).par (HKD.PTC.QsC R037.D R037.D.pc) P z
noncomputable def memI038 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R038.D.toKDataT.toKDataA R038.D.pc (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).par (HKD.PTC.QsC R038.D R038.D.pc) P z
noncomputable def memI039 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R039.D.toKDataT.toKDataA R039.D.pc (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).par (HKD.PTC.QsC R039.D R039.D.pc) P z
noncomputable def memI040 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R040.D.toKDataT.toKDataA R040.D.pc (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).par (HKD.PTC.QsC R040.D R040.D.pc) P z
noncomputable def memI041 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R041.D.toKDataT.toKDataA R041.D.pc (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).par (HKD.PTC.QsC R041.D R041.D.pc) P z
noncomputable def memI042 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R042.D.toKDataT.toKDataA R042.D.pc (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).par (HKD.PTC.QsC R042.D R042.D.pc) P z
noncomputable def memI043 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R043.D.toKDataT.toKDataA R043.D.pc (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).par (HKD.PTC.QsC R043.D R043.D.pc) P z
noncomputable def memI044 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R044.D.toKDataT.toKDataA R044.D.pc (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).par (HKD.PTC.QsC R044.D R044.D.pc) P z
noncomputable def memI045 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R045.D.toKDataT.toKDataA R045.D.pc (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).par (HKD.PTC.QsC R045.D R045.D.pc) P z
noncomputable def memI046 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R046.D.toKDataT.toKDataA R046.D.pc (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).par (HKD.PTC.QsC R046.D R046.D.pc) P z
noncomputable def memI047 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R047.D.toKDataT.toKDataA R047.D.pc (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨1, by decide⟩).par (HKD.PTC.QsC R047.D R047.D.pc) P z
noncomputable def memI048 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R048.D.toKDataT.toKDataA R048.D.pc (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).par (HKD.PTC.QsC R048.D R048.D.pc) P z
noncomputable def memI049 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R049.D.toKDataT.toKDataA R049.D.pc (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).par (HKD.PTC.QsC R049.D R049.D.pc) P z
noncomputable def memI050 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R050.D.toKDataT.toKDataA R050.D.pc (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).par (HKD.PTC.QsC R050.D R050.D.pc) P z
noncomputable def memI051 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R051.D.toKDataT.toKDataA R051.D.pc (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).par (HKD.PTC.QsC R051.D R051.D.pc) P z
noncomputable def memI052 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R052.D.toKDataT.toKDataA R052.D.pc (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).par (HKD.PTC.QsC R052.D R052.D.pc) P z
noncomputable def memI053 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R053.D.toKDataT.toKDataA R053.D.pc (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).par (HKD.PTC.QsC R053.D R053.D.pc) P z
noncomputable def memI054 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R054.D.toKDataT.toKDataA R054.D.pc (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).par (HKD.PTC.QsC R054.D R054.D.pc) P z
noncomputable def memI055 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R055.D.toKDataT.toKDataA R055.D.pc (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).par (HKD.PTC.QsC R055.D R055.D.pc) P z
noncomputable def memI056 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R056.D.toKDataT.toKDataA R056.D.pc (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).par (HKD.PTC.QsC R056.D R056.D.pc) P z
noncomputable def memI057 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R057.D.toKDataT.toKDataA R057.D.pc (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).par (HKD.PTC.QsC R057.D R057.D.pc) P z
noncomputable def memI058 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R058.D.toKDataT.toKDataA R058.D.pc (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).par (HKD.PTC.QsC R058.D R058.D.pc) P z
noncomputable def memI059 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R059.D.toKDataT.toKDataA R059.D.pc (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).par (HKD.PTC.QsC R059.D R059.D.pc) P z
noncomputable def memI060 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R060.D.toKDataT.toKDataA R060.D.pc (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).par (HKD.PTC.QsC R060.D R060.D.pc) P z
noncomputable def memI061 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R061.D.toKDataT.toKDataA R061.D.pc (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).par (HKD.PTC.QsC R061.D R061.D.pc) P z
noncomputable def memI062 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R062.D.toKDataT.toKDataA R062.D.pc (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).par (HKD.PTC.QsC R062.D R062.D.pc) P z
noncomputable def memI063 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R063.D.toKDataT.toKDataA R063.D.pc (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).par (HKD.PTC.QsC R063.D R063.D.pc) P z
noncomputable def memI064 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R064.D.toKDataT.toKDataA R064.D.pc (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).par (HKD.PTC.QsC R064.D R064.D.pc) P z
noncomputable def memI065 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R065.D.toKDataT.toKDataA R065.D.pc (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨2, by decide⟩).par (HKD.PTC.QsC R065.D R065.D.pc) P z
noncomputable def memI066 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R066.D.toKDataT.toKDataA R066.D.pc (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).par (HKD.PTC.QsC R066.D R066.D.pc) P z
noncomputable def memI067 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R067.D.toKDataT.toKDataA R067.D.pc (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).par (HKD.PTC.QsC R067.D R067.D.pc) P z
noncomputable def memI068 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R068.D.toKDataT.toKDataA R068.D.pc (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).par (HKD.PTC.QsC R068.D R068.D.pc) P z
noncomputable def memI069 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R069.D.toKDataT.toKDataA R069.D.pc (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).par (HKD.PTC.QsC R069.D R069.D.pc) P z
noncomputable def memI070 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R070.D.toKDataT.toKDataA R070.D.pc (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).par (HKD.PTC.QsC R070.D R070.D.pc) P z
noncomputable def memI071 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R071.D.toKDataT.toKDataA R071.D.pc (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).par (HKD.PTC.QsC R071.D R071.D.pc) P z
noncomputable def memI072 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R072.D.toKDataT.toKDataA R072.D.pc (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).par (HKD.PTC.QsC R072.D R072.D.pc) P z
noncomputable def memI073 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R073.D.toKDataT.toKDataA R073.D.pc (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).par (HKD.PTC.QsC R073.D R073.D.pc) P z
noncomputable def memI074 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R074.D.toKDataT.toKDataA R074.D.pc (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).par (HKD.PTC.QsC R074.D R074.D.pc) P z
noncomputable def memI075 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R075.D.toKDataT.toKDataA R075.D.pc (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).par (HKD.PTC.QsC R075.D R075.D.pc) P z
noncomputable def memI076 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R076.D.toKDataT.toKDataA R076.D.pc (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).par (HKD.PTC.QsC R076.D R076.D.pc) P z
noncomputable def memI077 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R077.D.toKDataT.toKDataA R077.D.pc (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).par (HKD.PTC.QsC R077.D R077.D.pc) P z
noncomputable def memI078 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R078.D.toKDataT.toKDataA R078.D.pc (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).par (HKD.PTC.QsC R078.D R078.D.pc) P z
noncomputable def memI079 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R079.D.toKDataT.toKDataA R079.D.pc (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).par (HKD.PTC.QsC R079.D R079.D.pc) P z
noncomputable def memI080 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R080.D.toKDataT.toKDataA R080.D.pc (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).par (HKD.PTC.QsC R080.D R080.D.pc) P z
noncomputable def memI081 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R081.D.toKDataT.toKDataA R081.D.pc (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).par (HKD.PTC.QsC R081.D R081.D.pc) P z
noncomputable def memI082 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R082.D.toKDataT.toKDataA R082.D.pc (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).par (HKD.PTC.QsC R082.D R082.D.pc) P z
noncomputable def memI083 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R083.D.toKDataT.toKDataA R083.D.pc (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨3, by decide⟩).par (HKD.PTC.QsC R083.D R083.D.pc) P z
noncomputable def memI084 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R084.D.toKDataT.toKDataA R084.D.pc (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).par (HKD.PTC.QsC R084.D R084.D.pc) P z
noncomputable def memI085 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R085.D.toKDataT.toKDataA R085.D.pc (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).par (HKD.PTC.QsC R085.D R085.D.pc) P z
noncomputable def memI086 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R086.D.toKDataT.toKDataA R086.D.pc (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).par (HKD.PTC.QsC R086.D R086.D.pc) P z
noncomputable def memI087 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R087.D.toKDataT.toKDataA R087.D.pc (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).par (HKD.PTC.QsC R087.D R087.D.pc) P z
noncomputable def memI088 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R088.D.toKDataT.toKDataA R088.D.pc (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).par (HKD.PTC.QsC R088.D R088.D.pc) P z
noncomputable def memI089 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R089.D.toKDataT.toKDataA R089.D.pc (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).par (HKD.PTC.QsC R089.D R089.D.pc) P z
noncomputable def memI090 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R090.D.toKDataT.toKDataA R090.D.pc (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).par (HKD.PTC.QsC R090.D R090.D.pc) P z
noncomputable def memI091 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R091.D.toKDataT.toKDataA R091.D.pc (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).par (HKD.PTC.QsC R091.D R091.D.pc) P z
noncomputable def memI092 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R092.D.toKDataT.toKDataA R092.D.pc (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).par (HKD.PTC.QsC R092.D R092.D.pc) P z
noncomputable def memI093 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R093.D.toKDataT.toKDataA R093.D.pc (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).par (HKD.PTC.QsC R093.D R093.D.pc) P z
noncomputable def memI094 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R094.D.toKDataT.toKDataA R094.D.pc (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).par (HKD.PTC.QsC R094.D R094.D.pc) P z
noncomputable def memI095 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R095.D.toKDataT.toKDataA R095.D.pc (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).par (HKD.PTC.QsC R095.D R095.D.pc) P z
noncomputable def memI096 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R096.D.toKDataT.toKDataA R096.D.pc (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).par (HKD.PTC.QsC R096.D R096.D.pc) P z
noncomputable def memI097 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R097.D.toKDataT.toKDataA R097.D.pc (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).par (HKD.PTC.QsC R097.D R097.D.pc) P z
noncomputable def memI098 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R098.D.toKDataT.toKDataA R098.D.pc (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).par (HKD.PTC.QsC R098.D R098.D.pc) P z
noncomputable def memI099 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R099.D.toKDataT.toKDataA R099.D.pc (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).par (HKD.PTC.QsC R099.D R099.D.pc) P z
noncomputable def memI100 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R100.D.toKDataT.toKDataA R100.D.pc (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).par (HKD.PTC.QsC R100.D R100.D.pc) P z
noncomputable def memI101 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R101.D.toKDataT.toKDataA R101.D.pc (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).par (HKD.PTC.QsC R101.D R101.D.pc) P z
noncomputable def memI102 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R102.D.toKDataT.toKDataA R102.D.pc (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).par (HKD.PTC.QsC R102.D R102.D.pc) P z
noncomputable def memI103 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R103.D.toKDataT.toKDataA R103.D.pc (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).par (HKD.PTC.QsC R103.D R103.D.pc) P z
noncomputable def memI104 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R104.D.toKDataT.toKDataA R104.D.pc (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).par (HKD.PTC.QsC R104.D R104.D.pc) P z
noncomputable def memI105 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R105.D.toKDataT.toKDataA R105.D.pc (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).par (HKD.PTC.QsC R105.D R105.D.pc) P z
noncomputable def memI106 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R106.D.toKDataT.toKDataA R106.D.pc (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).par (HKD.PTC.QsC R106.D R106.D.pc) P z
noncomputable def memI107 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R107.D.toKDataT.toKDataA R107.D.pc (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).par (HKD.PTC.QsC R107.D R107.D.pc) P z
noncomputable def memI108 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R108.D.toKDataT.toKDataA R108.D.pc (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).par (HKD.PTC.QsC R108.D R108.D.pc) P z
noncomputable def memI109 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R109.D.toKDataT.toKDataA R109.D.pc (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).par (HKD.PTC.QsC R109.D R109.D.pc) P z
noncomputable def memI110 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R110.D.toKDataT.toKDataA R110.D.pc (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).par (HKD.PTC.QsC R110.D R110.D.pc) P z
noncomputable def memI111 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R111.D.toKDataT.toKDataA R111.D.pc (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).par (HKD.PTC.QsC R111.D R111.D.pc) P z
noncomputable def memI112 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R112.D.toKDataT.toKDataA R112.D.pc (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).par (HKD.PTC.QsC R112.D R112.D.pc) P z
noncomputable def memI113 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R113.D.toKDataT.toKDataA R113.D.pc (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).par (HKD.PTC.QsC R113.D R113.D.pc) P z
noncomputable def memI114 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R114.D.toKDataT.toKDataA R114.D.pc (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).par (HKD.PTC.QsC R114.D R114.D.pc) P z
noncomputable def memI115 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R115.D.toKDataT.toKDataA R115.D.pc (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).par (HKD.PTC.QsC R115.D R115.D.pc) P z
noncomputable def memI116 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R116.D.toKDataT.toKDataA R116.D.pc (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).par (HKD.PTC.QsC R116.D R116.D.pc) P z
noncomputable def memI117 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R117.D.toKDataT.toKDataA R117.D.pc (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).par (HKD.PTC.QsC R117.D R117.D.pc) P z
noncomputable def memI118 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R118.D.toKDataT.toKDataA R118.D.pc (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).par (HKD.PTC.QsC R118.D R118.D.pc) P z
noncomputable def memI119 : (Nat → ℝ) → (Nat → ℂ) → Prop := fun P z => NPTL1.PT2.memS R119.D.toKDataT.toKDataA R119.D.pc (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).k (NPAMH1.FQI2.kfQI2 ⟨4, by decide⟩).par (HKD.PTC.QsC R119.D R119.D.pc) P z
noncomputable def memL : List ((Nat → ℝ) → (Nat → ℂ) → Prop) := [memI000, memI001, memI002, memI003, memI004, memI005, memI006, memI007, memI008, memI009, memI010, memI011, memI012, memI013, memI014, memI015, memI016, memI017, memI018, memI019, memI020, memI021, memI022, memI023, memI024, memI025, memI026, memI027, memI028, memI029, memI030, memI031, memI032, memI033, memI034, memI035, memI036, memI037, memI038, memI039, memI040, memI041, memI042, memI043, memI044, memI045, memI046, memI047, memI048, memI049, memI050, memI051, memI052, memI053, memI054, memI055, memI056, memI057, memI058, memI059, memI060, memI061, memI062, memI063, memI064, memI065, memI066, memI067, memI068, memI069, memI070, memI071, memI072, memI073, memI074, memI075, memI076, memI077, memI078, memI079, memI080, memI081, memI082, memI083, memI084, memI085, memI086, memI087, memI088, memI089, memI090, memI091, memI092, memI093, memI094, memI095, memI096, memI097, memI098, memI099, memI100, memI101, memI102, memI103, memI104, memI105, memI106, memI107, memI108, memI109, memI110, memI111, memI112, memI113, memI114, memI115, memI116, memI117, memI118, memI119]
noncomputable def mem : Fin 120 → (Nat → ℝ) → (Nat → ℂ) → Prop := fun i => memL.getD i.val memI000

abbrev inBox := inBoxQ2 (1885 / 2048 : ℚ) (943 / 1024 : ℚ) (17 / 20 : ℚ) (43 / 50 : ℚ) (4 / 5 : ℚ) (102 / 125 : ℚ)
theorem hB : boxOK2 (1885 / 2048 : ℚ) (943 / 1024 : ℚ) (17 / 20 : ℚ) (43 / 50 : ℚ) (4 / 5 : ℚ) (102 / 125 : ℚ) = true := by decide +kernel
theorem hbaseB : ∀ P, inBox P → baseQ P := fun P hP => baseQ_of_box (box2_facts hB).1 P hP.1

theorem hqTAll : ∀ i : Fin 120, NPTL1.PT.qchkK 3 (cenT i) (widT i)
    (NPAMMW1.FNR4.LKQ (1885 / 2048 : ℚ) (943 / 1024 : ℚ) (17 / 20 : ℚ) (43 / 50 : ℚ) (4 / 5 : ℚ) (102 / 125 : ℚ) (tag i))
    (NPAMMW1.FNR4.HKQ (943 / 1024 : ℚ) (17 / 20 : ℚ) (43 / 50 : ℚ) (4 / 5 : ℚ) (102 / 125 : ℚ) (tag i)) = true :=
  fun i => match i with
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

theorem hqT' : ∀ P, inBox P → ∀ i : Fin 120,
    qOK 3 (widT i) (HRA1.RA.qOf (cenT i) (NPTL1.PT2.parR (NPAMH1.FQI2.kfQI2 (tag i)).k (NPAMH1.FQI2.kfQI2 (tag i)).par) P) := by
  intro P hP i
  rw [NPAMH1.FQI2.kfQI2_k (tag i), NPAMH1.FQI2.kfQI2_par (tag i)]
  exact NPTL1.PT.qOK_of_qchkK 3 (cenT i) (widT i) (NPTL1.PT2.parR 3 (kfQK2 (tag i)).par) P _ _ (hqTAll i)
    (NPAMMW1.FNR43.boundsKQ3 hB (tag i) P hP)

theorem semAll : ∀ i : Fin 120, HKD.PTM.RecSem inBox (NPAMH1.FQI2.kfQI2 (tag i)) (kc i) (mem i) :=
  fun i => match i with
  | ⟨0, _⟩ => HKD.PTM.RecSem_of_RecOK4C R000.ok inBox (fun P hP => hqT' P hP ⟨0, by decide⟩)
  | ⟨1, _⟩ => HKD.PTM.RecSem_of_RecOK4C R001.ok inBox (fun P hP => hqT' P hP ⟨1, by decide⟩)
  | ⟨2, _⟩ => HKD.PTM.RecSem_of_RecOK4C R002.ok inBox (fun P hP => hqT' P hP ⟨2, by decide⟩)
  | ⟨3, _⟩ => HKD.PTM.RecSem_of_RecOK4C R003.ok inBox (fun P hP => hqT' P hP ⟨3, by decide⟩)
  | ⟨4, _⟩ => HKD.PTM.RecSem_of_RecOK4C R004.ok inBox (fun P hP => hqT' P hP ⟨4, by decide⟩)
  | ⟨5, _⟩ => HKD.PTM.RecSem_of_RecOK4C R005.ok inBox (fun P hP => hqT' P hP ⟨5, by decide⟩)
  | ⟨6, _⟩ => HKD.PTM.RecSem_of_RecOK4C R006.ok inBox (fun P hP => hqT' P hP ⟨6, by decide⟩)
  | ⟨7, _⟩ => HKD.PTM.RecSem_of_RecOK4C R007.ok inBox (fun P hP => hqT' P hP ⟨7, by decide⟩)
  | ⟨8, _⟩ => HKD.PTM.RecSem_of_RecOK4C R008.ok inBox (fun P hP => hqT' P hP ⟨8, by decide⟩)
  | ⟨9, _⟩ => HKD.PTM.RecSem_of_RecOK4C R009.ok inBox (fun P hP => hqT' P hP ⟨9, by decide⟩)
  | ⟨10, _⟩ => HKD.PTM.RecSem_of_RecOK4C R010.ok inBox (fun P hP => hqT' P hP ⟨10, by decide⟩)
  | ⟨11, _⟩ => HKD.PTM.RecSem_of_RecOK4C R011.ok inBox (fun P hP => hqT' P hP ⟨11, by decide⟩)
  | ⟨12, _⟩ => HKD.PTM.RecSem_of_RecOK4C R012.ok inBox (fun P hP => hqT' P hP ⟨12, by decide⟩)
  | ⟨13, _⟩ => HKD.PTM.RecSem_of_RecOK4C R013.ok inBox (fun P hP => hqT' P hP ⟨13, by decide⟩)
  | ⟨14, _⟩ => HKD.PTM.RecSem_of_RecOK4C R014.ok inBox (fun P hP => hqT' P hP ⟨14, by decide⟩)
  | ⟨15, _⟩ => HKD.PTM.RecSem_of_RecOK4C R015.ok inBox (fun P hP => hqT' P hP ⟨15, by decide⟩)
  | ⟨16, _⟩ => HKD.PTM.RecSem_of_RecOK4C R016.ok inBox (fun P hP => hqT' P hP ⟨16, by decide⟩)
  | ⟨17, _⟩ => HKD.PTM.RecSem_of_RecOK4C R017.ok inBox (fun P hP => hqT' P hP ⟨17, by decide⟩)
  | ⟨18, _⟩ => HKD.PTM.RecSem_of_RecOK4C R018.ok inBox (fun P hP => hqT' P hP ⟨18, by decide⟩)
  | ⟨19, _⟩ => HKD.PTM.RecSem_of_RecOK4C R019.ok inBox (fun P hP => hqT' P hP ⟨19, by decide⟩)
  | ⟨20, _⟩ => HKD.PTM.RecSem_of_RecOK4C R020.ok inBox (fun P hP => hqT' P hP ⟨20, by decide⟩)
  | ⟨21, _⟩ => HKD.PTM.RecSem_of_RecOK4C R021.ok inBox (fun P hP => hqT' P hP ⟨21, by decide⟩)
  | ⟨22, _⟩ => HKD.PTM.RecSem_of_RecOK4C R022.ok inBox (fun P hP => hqT' P hP ⟨22, by decide⟩)
  | ⟨23, _⟩ => HKD.PTM.RecSem_of_RecOK4C R023.ok inBox (fun P hP => hqT' P hP ⟨23, by decide⟩)
  | ⟨24, _⟩ => HKD.PTM.RecSem_of_RecOK4 NPTL1.CO43E.certO43E R024.ok inBox (fun P hP => hqT' P hP ⟨24, by decide⟩)
  | ⟨25, _⟩ => HKD.PTM.RecSem_of_RecOK4 NPTL1.CO43E.certO43E R025.ok inBox (fun P hP => hqT' P hP ⟨25, by decide⟩)
  | ⟨26, _⟩ => HKD.PTM.RecSem_of_RecOK4C R026.ok inBox (fun P hP => hqT' P hP ⟨26, by decide⟩)
  | ⟨27, _⟩ => HKD.PTM.RecSem_of_RecOK4C R027.ok inBox (fun P hP => hqT' P hP ⟨27, by decide⟩)
  | ⟨28, _⟩ => HKD.PTM.RecSem_of_RecOK4C R028.ok inBox (fun P hP => hqT' P hP ⟨28, by decide⟩)
  | ⟨29, _⟩ => HKD.PTM.RecSem_of_RecOK4C R029.ok inBox (fun P hP => hqT' P hP ⟨29, by decide⟩)
  | ⟨30, _⟩ => HKD.PTM.RecSem_of_RecOK4C R030.ok inBox (fun P hP => hqT' P hP ⟨30, by decide⟩)
  | ⟨31, _⟩ => HKD.PTM.RecSem_of_RecOK4C R031.ok inBox (fun P hP => hqT' P hP ⟨31, by decide⟩)
  | ⟨32, _⟩ => HKD.PTM.RecSem_of_RecOK4C R032.ok inBox (fun P hP => hqT' P hP ⟨32, by decide⟩)
  | ⟨33, _⟩ => HKD.PTM.RecSem_of_RecOK4C R033.ok inBox (fun P hP => hqT' P hP ⟨33, by decide⟩)
  | ⟨34, _⟩ => HKD.PTM.RecSem_of_RecOK4C R034.ok inBox (fun P hP => hqT' P hP ⟨34, by decide⟩)
  | ⟨35, _⟩ => HKD.PTM.RecSem_of_RecOK4C R035.ok inBox (fun P hP => hqT' P hP ⟨35, by decide⟩)
  | ⟨36, _⟩ => HKD.PTM.RecSem_of_RecOK4C R036.ok inBox (fun P hP => hqT' P hP ⟨36, by decide⟩)
  | ⟨37, _⟩ => HKD.PTM.RecSem_of_RecOK4C R037.ok inBox (fun P hP => hqT' P hP ⟨37, by decide⟩)
  | ⟨38, _⟩ => HKD.PTM.RecSem_of_RecOK4C R038.ok inBox (fun P hP => hqT' P hP ⟨38, by decide⟩)
  | ⟨39, _⟩ => HKD.PTM.RecSem_of_RecOK4C R039.ok inBox (fun P hP => hqT' P hP ⟨39, by decide⟩)
  | ⟨40, _⟩ => HKD.PTM.RecSem_of_RecOK4C R040.ok inBox (fun P hP => hqT' P hP ⟨40, by decide⟩)
  | ⟨41, _⟩ => HKD.PTM.RecSem_of_RecOK4C R041.ok inBox (fun P hP => hqT' P hP ⟨41, by decide⟩)
  | ⟨42, _⟩ => HKD.PTM.RecSem_of_RecOK4C R042.ok inBox (fun P hP => hqT' P hP ⟨42, by decide⟩)
  | ⟨43, _⟩ => HKD.PTM.RecSem_of_RecOK4C R043.ok inBox (fun P hP => hqT' P hP ⟨43, by decide⟩)
  | ⟨44, _⟩ => HKD.PTM.RecSem_of_RecOK4C R044.ok inBox (fun P hP => hqT' P hP ⟨44, by decide⟩)
  | ⟨45, _⟩ => HKD.PTM.RecSem_of_RecOK4C R045.ok inBox (fun P hP => hqT' P hP ⟨45, by decide⟩)
  | ⟨46, _⟩ => HKD.PTM.RecSem_of_RecOK4C R046.ok inBox (fun P hP => hqT' P hP ⟨46, by decide⟩)
  | ⟨47, _⟩ => HKD.PTM.RecSem_of_RecOK4C R047.ok inBox (fun P hP => hqT' P hP ⟨47, by decide⟩)
  | ⟨48, _⟩ => HKD.PTM.RecSem_of_RecOK4C R048.ok inBox (fun P hP => hqT' P hP ⟨48, by decide⟩)
  | ⟨49, _⟩ => HKD.PTM.RecSem_of_RecOK4C R049.ok inBox (fun P hP => hqT' P hP ⟨49, by decide⟩)
  | ⟨50, _⟩ => HKD.PTM.RecSem_of_RecOK4C R050.ok inBox (fun P hP => hqT' P hP ⟨50, by decide⟩)
  | ⟨51, _⟩ => HKD.PTM.RecSem_of_RecOK4C R051.ok inBox (fun P hP => hqT' P hP ⟨51, by decide⟩)
  | ⟨52, _⟩ => HKD.PTM.RecSem_of_RecOK4C R052.ok inBox (fun P hP => hqT' P hP ⟨52, by decide⟩)
  | ⟨53, _⟩ => HKD.PTM.RecSem_of_RecOK4C R053.ok inBox (fun P hP => hqT' P hP ⟨53, by decide⟩)
  | ⟨54, _⟩ => HKD.PTM.RecSem_of_RecOK4C R054.ok inBox (fun P hP => hqT' P hP ⟨54, by decide⟩)
  | ⟨55, _⟩ => HKD.PTM.RecSem_of_RecOK4C R055.ok inBox (fun P hP => hqT' P hP ⟨55, by decide⟩)
  | ⟨56, _⟩ => HKD.PTM.RecSem_of_RecOK4C R056.ok inBox (fun P hP => hqT' P hP ⟨56, by decide⟩)
  | ⟨57, _⟩ => HKD.PTM.RecSem_of_RecOK4C R057.ok inBox (fun P hP => hqT' P hP ⟨57, by decide⟩)
  | ⟨58, _⟩ => HKD.PTM.RecSem_of_RecOK4C R058.ok inBox (fun P hP => hqT' P hP ⟨58, by decide⟩)
  | ⟨59, _⟩ => HKD.PTM.RecSem_of_RecOK4C R059.ok inBox (fun P hP => hqT' P hP ⟨59, by decide⟩)
  | ⟨60, _⟩ => HKD.PTM.RecSem_of_RecOK4C R060.ok inBox (fun P hP => hqT' P hP ⟨60, by decide⟩)
  | ⟨61, _⟩ => HKD.PTM.RecSem_of_RecOK4C R061.ok inBox (fun P hP => hqT' P hP ⟨61, by decide⟩)
  | ⟨62, _⟩ => HKD.PTM.RecSem_of_RecOK4C R062.ok inBox (fun P hP => hqT' P hP ⟨62, by decide⟩)
  | ⟨63, _⟩ => HKD.PTM.RecSem_of_RecOK4C R063.ok inBox (fun P hP => hqT' P hP ⟨63, by decide⟩)
  | ⟨64, _⟩ => HKD.PTM.RecSem_of_RecOK4C R064.ok inBox (fun P hP => hqT' P hP ⟨64, by decide⟩)
  | ⟨65, _⟩ => HKD.PTM.RecSem_of_RecOK4C R065.ok inBox (fun P hP => hqT' P hP ⟨65, by decide⟩)
  | ⟨66, _⟩ => HKD.PTM.RecSem_of_RecOK4C R066.ok inBox (fun P hP => hqT' P hP ⟨66, by decide⟩)
  | ⟨67, _⟩ => HKD.PTM.RecSem_of_RecOK4C R067.ok inBox (fun P hP => hqT' P hP ⟨67, by decide⟩)
  | ⟨68, _⟩ => HKD.PTM.RecSem_of_RecOK4C R068.ok inBox (fun P hP => hqT' P hP ⟨68, by decide⟩)
  | ⟨69, _⟩ => HKD.PTM.RecSem_of_RecOK4C R069.ok inBox (fun P hP => hqT' P hP ⟨69, by decide⟩)
  | ⟨70, _⟩ => HKD.PTM.RecSem_of_RecOK4C R070.ok inBox (fun P hP => hqT' P hP ⟨70, by decide⟩)
  | ⟨71, _⟩ => HKD.PTM.RecSem_of_RecOK4C R071.ok inBox (fun P hP => hqT' P hP ⟨71, by decide⟩)
  | ⟨72, _⟩ => HKD.PTM.RecSem_of_RecOK4C R072.ok inBox (fun P hP => hqT' P hP ⟨72, by decide⟩)
  | ⟨73, _⟩ => HKD.PTM.RecSem_of_RecOK4C R073.ok inBox (fun P hP => hqT' P hP ⟨73, by decide⟩)
  | ⟨74, _⟩ => HKD.PTM.RecSem_of_RecOK4C R074.ok inBox (fun P hP => hqT' P hP ⟨74, by decide⟩)
  | ⟨75, _⟩ => HKD.PTM.RecSem_of_RecOK4C R075.ok inBox (fun P hP => hqT' P hP ⟨75, by decide⟩)
  | ⟨76, _⟩ => HKD.PTM.RecSem_of_RecOK4C R076.ok inBox (fun P hP => hqT' P hP ⟨76, by decide⟩)
  | ⟨77, _⟩ => HKD.PTM.RecSem_of_RecOK4C R077.ok inBox (fun P hP => hqT' P hP ⟨77, by decide⟩)
  | ⟨78, _⟩ => HKD.PTM.RecSem_of_RecOK4C R078.ok inBox (fun P hP => hqT' P hP ⟨78, by decide⟩)
  | ⟨79, _⟩ => HKD.PTM.RecSem_of_RecOK4C R079.ok inBox (fun P hP => hqT' P hP ⟨79, by decide⟩)
  | ⟨80, _⟩ => HKD.PTM.RecSem_of_RecOK4C R080.ok inBox (fun P hP => hqT' P hP ⟨80, by decide⟩)
  | ⟨81, _⟩ => HKD.PTM.RecSem_of_RecOK4C R081.ok inBox (fun P hP => hqT' P hP ⟨81, by decide⟩)
  | ⟨82, _⟩ => HKD.PTM.RecSem_of_RecOK4C R082.ok inBox (fun P hP => hqT' P hP ⟨82, by decide⟩)
  | ⟨83, _⟩ => HKD.PTM.RecSem_of_RecOK4C R083.ok inBox (fun P hP => hqT' P hP ⟨83, by decide⟩)
  | ⟨84, _⟩ => HKD.PTM.RecSem_of_RecOK4C R084.ok inBox (fun P hP => hqT' P hP ⟨84, by decide⟩)
  | ⟨85, _⟩ => HKD.PTM.RecSem_of_RecOK4C R085.ok inBox (fun P hP => hqT' P hP ⟨85, by decide⟩)
  | ⟨86, _⟩ => HKD.PTM.RecSem_of_RecOK4C R086.ok inBox (fun P hP => hqT' P hP ⟨86, by decide⟩)
  | ⟨87, _⟩ => HKD.PTM.RecSem_of_RecOK4C R087.ok inBox (fun P hP => hqT' P hP ⟨87, by decide⟩)
  | ⟨88, _⟩ => HKD.PTM.RecSem_of_RecOK4C R088.ok inBox (fun P hP => hqT' P hP ⟨88, by decide⟩)
  | ⟨89, _⟩ => HKD.PTM.RecSem_of_RecOK4C R089.ok inBox (fun P hP => hqT' P hP ⟨89, by decide⟩)
  | ⟨90, _⟩ => HKD.PTM.RecSem_of_RecOK4C R090.ok inBox (fun P hP => hqT' P hP ⟨90, by decide⟩)
  | ⟨91, _⟩ => HKD.PTM.RecSem_of_RecOK4C R091.ok inBox (fun P hP => hqT' P hP ⟨91, by decide⟩)
  | ⟨92, _⟩ => HKD.PTM.RecSem_of_RecOK4C R092.ok inBox (fun P hP => hqT' P hP ⟨92, by decide⟩)
  | ⟨93, _⟩ => HKD.PTM.RecSem_of_RecOK4C R093.ok inBox (fun P hP => hqT' P hP ⟨93, by decide⟩)
  | ⟨94, _⟩ => HKD.PTM.RecSem_of_RecOK4C R094.ok inBox (fun P hP => hqT' P hP ⟨94, by decide⟩)
  | ⟨95, _⟩ => HKD.PTM.RecSem_of_RecOK4C R095.ok inBox (fun P hP => hqT' P hP ⟨95, by decide⟩)
  | ⟨96, _⟩ => HKD.PTM.RecSem_of_RecOK4C R096.ok inBox (fun P hP => hqT' P hP ⟨96, by decide⟩)
  | ⟨97, _⟩ => HKD.PTM.RecSem_of_RecOK4C R097.ok inBox (fun P hP => hqT' P hP ⟨97, by decide⟩)
  | ⟨98, _⟩ => HKD.PTM.RecSem_of_RecOK4C R098.ok inBox (fun P hP => hqT' P hP ⟨98, by decide⟩)
  | ⟨99, _⟩ => HKD.PTM.RecSem_of_RecOK4C R099.ok inBox (fun P hP => hqT' P hP ⟨99, by decide⟩)
  | ⟨100, _⟩ => HKD.PTM.RecSem_of_RecOK4C R100.ok inBox (fun P hP => hqT' P hP ⟨100, by decide⟩)
  | ⟨101, _⟩ => HKD.PTM.RecSem_of_RecOK4C R101.ok inBox (fun P hP => hqT' P hP ⟨101, by decide⟩)
  | ⟨102, _⟩ => HKD.PTM.RecSem_of_RecOK4C R102.ok inBox (fun P hP => hqT' P hP ⟨102, by decide⟩)
  | ⟨103, _⟩ => HKD.PTM.RecSem_of_RecOK4C R103.ok inBox (fun P hP => hqT' P hP ⟨103, by decide⟩)
  | ⟨104, _⟩ => HKD.PTM.RecSem_of_RecOK4C R104.ok inBox (fun P hP => hqT' P hP ⟨104, by decide⟩)
  | ⟨105, _⟩ => HKD.PTM.RecSem_of_RecOK4C R105.ok inBox (fun P hP => hqT' P hP ⟨105, by decide⟩)
  | ⟨106, _⟩ => HKD.PTM.RecSem_of_RecOK4C R106.ok inBox (fun P hP => hqT' P hP ⟨106, by decide⟩)
  | ⟨107, _⟩ => HKD.PTM.RecSem_of_RecOK4C R107.ok inBox (fun P hP => hqT' P hP ⟨107, by decide⟩)
  | ⟨108, _⟩ => HKD.PTM.RecSem_of_RecOK4C R108.ok inBox (fun P hP => hqT' P hP ⟨108, by decide⟩)
  | ⟨109, _⟩ => HKD.PTM.RecSem_of_RecOK4C R109.ok inBox (fun P hP => hqT' P hP ⟨109, by decide⟩)
  | ⟨110, _⟩ => HKD.PTM.RecSem_of_RecOK4C R110.ok inBox (fun P hP => hqT' P hP ⟨110, by decide⟩)
  | ⟨111, _⟩ => HKD.PTM.RecSem_of_RecOK4C R111.ok inBox (fun P hP => hqT' P hP ⟨111, by decide⟩)
  | ⟨112, _⟩ => HKD.PTM.RecSem_of_RecOK4C R112.ok inBox (fun P hP => hqT' P hP ⟨112, by decide⟩)
  | ⟨113, _⟩ => HKD.PTM.RecSem_of_RecOK4C R113.ok inBox (fun P hP => hqT' P hP ⟨113, by decide⟩)
  | ⟨114, _⟩ => HKD.PTM.RecSem_of_RecOK4C R114.ok inBox (fun P hP => hqT' P hP ⟨114, by decide⟩)
  | ⟨115, _⟩ => HKD.PTM.RecSem_of_RecOK4C R115.ok inBox (fun P hP => hqT' P hP ⟨115, by decide⟩)
  | ⟨116, _⟩ => HKD.PTM.RecSem_of_RecOK4C R116.ok inBox (fun P hP => hqT' P hP ⟨116, by decide⟩)
  | ⟨117, _⟩ => HKD.PTM.RecSem_of_RecOK4C R117.ok inBox (fun P hP => hqT' P hP ⟨117, by decide⟩)
  | ⟨118, _⟩ => HKD.PTM.RecSem_of_RecOK4C R118.ok inBox (fun P hP => hqT' P hP ⟨118, by decide⟩)
  | ⟨119, _⟩ => HKD.PTM.RecSem_of_RecOK4C R119.ok inBox (fun P hP => hqT' P hP ⟨119, by decide⟩)
  | ⟨n + 120, h⟩ => absurd h (by omega)

theorem hinAll : ∀ i : Fin 120, HKD.PMMA.HinU4Fact inBox D4.toKDataA cs (tag i) (mem i) :=
  fun i => match i with
  | ⟨0, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨0, by decide⟩ R000.D R000.D.pc R000.D.h 3 R000.ok R000.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨0, by decide⟩)
  | ⟨1, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨0, by decide⟩ R001.D R001.D.pc R001.D.h 2 R001.ok R001.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨1, by decide⟩)
  | ⟨2, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨0, by decide⟩ R002.D R002.D.pc R002.D.h 2 R002.ok R002.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨2, by decide⟩)
  | ⟨3, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨0, by decide⟩ R003.D R003.D.pc R003.D.h 3 R003.ok R003.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨3, by decide⟩)
  | ⟨4, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨0, by decide⟩ R004.D R004.D.pc R004.D.h 5 R004.ok R004.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨4, by decide⟩)
  | ⟨5, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨0, by decide⟩ R005.D R005.D.pc R005.D.h 4 R005.ok R005.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨5, by decide⟩)
  | ⟨6, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨0, by decide⟩ R006.D R006.D.pc R006.D.h 2 R006.ok R006.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨6, by decide⟩)
  | ⟨7, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨0, by decide⟩ R007.D R007.D.pc R007.D.h 2 R007.ok R007.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨7, by decide⟩)
  | ⟨8, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨0, by decide⟩ R008.D R008.D.pc R008.D.h 2 R008.ok R008.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨8, by decide⟩)
  | ⟨9, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨0, by decide⟩ R009.D R009.D.pc R009.D.h 3 R009.ok R009.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨9, by decide⟩)
  | ⟨10, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨0, by decide⟩ R010.D R010.D.pc R010.D.h 3 R010.ok R010.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨10, by decide⟩)
  | ⟨11, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨0, by decide⟩ R011.D R011.D.pc R011.D.h 2 R011.ok R011.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨11, by decide⟩)
  | ⟨12, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨1, by decide⟩ R012.D R012.D.pc R012.D.h 3 R012.ok R012.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨12, by decide⟩)
  | ⟨13, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨1, by decide⟩ R013.D R013.D.pc R013.D.h 6 R013.ok R013.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨13, by decide⟩)
  | ⟨14, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨1, by decide⟩ R014.D R014.D.pc R014.D.h 2 R014.ok R014.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨14, by decide⟩)
  | ⟨15, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨1, by decide⟩ R015.D R015.D.pc R015.D.h 3 R015.ok R015.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨15, by decide⟩)
  | ⟨16, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨1, by decide⟩ R016.D R016.D.pc R016.D.h 3 R016.ok R016.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨16, by decide⟩)
  | ⟨17, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨1, by decide⟩ R017.D R017.D.pc R017.D.h 2 R017.ok R017.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨17, by decide⟩)
  | ⟨18, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨1, by decide⟩ R018.D R018.D.pc R018.D.h 2 R018.ok R018.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨18, by decide⟩)
  | ⟨19, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨1, by decide⟩ R019.D R019.D.pc R019.D.h 3 R019.ok R019.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨19, by decide⟩)
  | ⟨20, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨1, by decide⟩ R020.D R020.D.pc R020.D.h 3 R020.ok R020.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨20, by decide⟩)
  | ⟨21, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨1, by decide⟩ R021.D R021.D.pc R021.D.h 2 R021.ok R021.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨21, by decide⟩)
  | ⟨22, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨1, by decide⟩ R022.D R022.D.pc R022.D.h 6 R022.ok R022.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨22, by decide⟩)
  | ⟨23, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨1, by decide⟩ R023.D R023.D.pc R023.D.h 3 R023.ok R023.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨23, by decide⟩)
  | ⟨24, _⟩ => HKD.PMMA.HinU4Fact_of_S NPTL1.CO43E.certO43E D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨1, by decide⟩ R024.D R024.Qs R024.D.pc R024.D.h 2 R024.ok R024.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨24, by decide⟩)
  | ⟨25, _⟩ => HKD.PMMA.HinU4Fact_of_S NPTL1.CO43E.certO43E D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨1, by decide⟩ R025.D R025.Qs R025.D.pc R025.D.h 3 R025.ok R025.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨25, by decide⟩)
  | ⟨26, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨1, by decide⟩ R026.D R026.D.pc R026.D.h 3 R026.ok R026.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨26, by decide⟩)
  | ⟨27, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨1, by decide⟩ R027.D R027.D.pc R027.D.h 2 R027.ok R027.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨27, by decide⟩)
  | ⟨28, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨1, by decide⟩ R028.D R028.D.pc R028.D.h 3 R028.ok R028.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨28, by decide⟩)
  | ⟨29, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨1, by decide⟩ R029.D R029.D.pc R029.D.h 2 R029.ok R029.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨29, by decide⟩)
  | ⟨30, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨1, by decide⟩ R030.D R030.D.pc R030.D.h 2 R030.ok R030.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨30, by decide⟩)
  | ⟨31, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨1, by decide⟩ R031.D R031.D.pc R031.D.h 3 R031.ok R031.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨31, by decide⟩)
  | ⟨32, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨1, by decide⟩ R032.D R032.D.pc R032.D.h 2 R032.ok R032.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨32, by decide⟩)
  | ⟨33, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨1, by decide⟩ R033.D R033.D.pc R033.D.h 3 R033.ok R033.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨33, by decide⟩)
  | ⟨34, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨1, by decide⟩ R034.D R034.D.pc R034.D.h 3 R034.ok R034.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨34, by decide⟩)
  | ⟨35, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨1, by decide⟩ R035.D R035.D.pc R035.D.h 2 R035.ok R035.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨35, by decide⟩)
  | ⟨36, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨1, by decide⟩ R036.D R036.D.pc R036.D.h 3 R036.ok R036.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨36, by decide⟩)
  | ⟨37, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨1, by decide⟩ R037.D R037.D.pc R037.D.h 2 R037.ok R037.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨37, by decide⟩)
  | ⟨38, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨1, by decide⟩ R038.D R038.D.pc R038.D.h 3 R038.ok R038.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨38, by decide⟩)
  | ⟨39, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨1, by decide⟩ R039.D R039.D.pc R039.D.h 2 R039.ok R039.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨39, by decide⟩)
  | ⟨40, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨1, by decide⟩ R040.D R040.D.pc R040.D.h 3 R040.ok R040.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨40, by decide⟩)
  | ⟨41, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨1, by decide⟩ R041.D R041.D.pc R041.D.h 2 R041.ok R041.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨41, by decide⟩)
  | ⟨42, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨1, by decide⟩ R042.D R042.D.pc R042.D.h 2 R042.ok R042.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨42, by decide⟩)
  | ⟨43, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨1, by decide⟩ R043.D R043.D.pc R043.D.h 3 R043.ok R043.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨43, by decide⟩)
  | ⟨44, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨1, by decide⟩ R044.D R044.D.pc R044.D.h 2 R044.ok R044.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨44, by decide⟩)
  | ⟨45, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨1, by decide⟩ R045.D R045.D.pc R045.D.h 3 R045.ok R045.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨45, by decide⟩)
  | ⟨46, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨1, by decide⟩ R046.D R046.D.pc R046.D.h 2 R046.ok R046.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨46, by decide⟩)
  | ⟨47, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨1, by decide⟩ R047.D R047.D.pc R047.D.h 3 R047.ok R047.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨47, by decide⟩)
  | ⟨48, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨2, by decide⟩ R048.D R048.D.pc R048.D.h 3 R048.ok R048.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨48, by decide⟩)
  | ⟨49, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨2, by decide⟩ R049.D R049.D.pc R049.D.h 3 R049.ok R049.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨49, by decide⟩)
  | ⟨50, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨2, by decide⟩ R050.D R050.D.pc R050.D.h 3 R050.ok R050.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨50, by decide⟩)
  | ⟨51, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨2, by decide⟩ R051.D R051.D.pc R051.D.h 2 R051.ok R051.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨51, by decide⟩)
  | ⟨52, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨2, by decide⟩ R052.D R052.D.pc R052.D.h 2 R052.ok R052.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨52, by decide⟩)
  | ⟨53, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨2, by decide⟩ R053.D R053.D.pc R053.D.h 3 R053.ok R053.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨53, by decide⟩)
  | ⟨54, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨2, by decide⟩ R054.D R054.D.pc R054.D.h 2 R054.ok R054.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨54, by decide⟩)
  | ⟨55, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨2, by decide⟩ R055.D R055.D.pc R055.D.h 3 R055.ok R055.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨55, by decide⟩)
  | ⟨56, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨2, by decide⟩ R056.D R056.D.pc R056.D.h 3 R056.ok R056.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨56, by decide⟩)
  | ⟨57, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨2, by decide⟩ R057.D R057.D.pc R057.D.h 2 R057.ok R057.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨57, by decide⟩)
  | ⟨58, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨2, by decide⟩ R058.D R058.D.pc R058.D.h 3 R058.ok R058.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨58, by decide⟩)
  | ⟨59, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨2, by decide⟩ R059.D R059.D.pc R059.D.h 2 R059.ok R059.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨59, by decide⟩)
  | ⟨60, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨2, by decide⟩ R060.D R060.D.pc R060.D.h 2 R060.ok R060.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨60, by decide⟩)
  | ⟨61, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨2, by decide⟩ R061.D R061.D.pc R061.D.h 3 R061.ok R061.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨61, by decide⟩)
  | ⟨62, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨2, by decide⟩ R062.D R062.D.pc R062.D.h 3 R062.ok R062.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨62, by decide⟩)
  | ⟨63, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨2, by decide⟩ R063.D R063.D.pc R063.D.h 6 R063.ok R063.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨63, by decide⟩)
  | ⟨64, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨2, by decide⟩ R064.D R064.D.pc R064.D.h 3 R064.ok R064.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨64, by decide⟩)
  | ⟨65, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨2, by decide⟩ R065.D R065.D.pc R065.D.h 2 R065.ok R065.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨65, by decide⟩)
  | ⟨66, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨3, by decide⟩ R066.D R066.D.pc R066.D.h 3 R066.ok R066.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨66, by decide⟩)
  | ⟨67, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨3, by decide⟩ R067.D R067.D.pc R067.D.h 3 R067.ok R067.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨67, by decide⟩)
  | ⟨68, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨3, by decide⟩ R068.D R068.D.pc R068.D.h 3 R068.ok R068.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨68, by decide⟩)
  | ⟨69, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨3, by decide⟩ R069.D R069.D.pc R069.D.h 2 R069.ok R069.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨69, by decide⟩)
  | ⟨70, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨3, by decide⟩ R070.D R070.D.pc R070.D.h 2 R070.ok R070.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨70, by decide⟩)
  | ⟨71, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨3, by decide⟩ R071.D R071.D.pc R071.D.h 3 R071.ok R071.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨71, by decide⟩)
  | ⟨72, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨3, by decide⟩ R072.D R072.D.pc R072.D.h 2 R072.ok R072.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨72, by decide⟩)
  | ⟨73, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨3, by decide⟩ R073.D R073.D.pc R073.D.h 3 R073.ok R073.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨73, by decide⟩)
  | ⟨74, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨3, by decide⟩ R074.D R074.D.pc R074.D.h 3 R074.ok R074.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨74, by decide⟩)
  | ⟨75, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨3, by decide⟩ R075.D R075.D.pc R075.D.h 2 R075.ok R075.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨75, by decide⟩)
  | ⟨76, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨3, by decide⟩ R076.D R076.D.pc R076.D.h 3 R076.ok R076.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨76, by decide⟩)
  | ⟨77, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨3, by decide⟩ R077.D R077.D.pc R077.D.h 2 R077.ok R077.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨77, by decide⟩)
  | ⟨78, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨3, by decide⟩ R078.D R078.D.pc R078.D.h 3 R078.ok R078.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨78, by decide⟩)
  | ⟨79, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨3, by decide⟩ R079.D R079.D.pc R079.D.h 2 R079.ok R079.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨79, by decide⟩)
  | ⟨80, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨3, by decide⟩ R080.D R080.D.pc R080.D.h 3 R080.ok R080.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨80, by decide⟩)
  | ⟨81, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨3, by decide⟩ R081.D R081.D.pc R081.D.h 3 R081.ok R081.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨81, by decide⟩)
  | ⟨82, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨3, by decide⟩ R082.D R082.D.pc R082.D.h 3 R082.ok R082.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨82, by decide⟩)
  | ⟨83, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨3, by decide⟩ R083.D R083.D.pc R083.D.h 2 R083.ok R083.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨83, by decide⟩)
  | ⟨84, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨4, by decide⟩ R084.D R084.D.pc R084.D.h 2 R084.ok R084.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨84, by decide⟩)
  | ⟨85, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨4, by decide⟩ R085.D R085.D.pc R085.D.h 3 R085.ok R085.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨85, by decide⟩)
  | ⟨86, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨4, by decide⟩ R086.D R086.D.pc R086.D.h 3 R086.ok R086.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨86, by decide⟩)
  | ⟨87, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨4, by decide⟩ R087.D R087.D.pc R087.D.h 2 R087.ok R087.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨87, by decide⟩)
  | ⟨88, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨4, by decide⟩ R088.D R088.D.pc R088.D.h 2 R088.ok R088.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨88, by decide⟩)
  | ⟨89, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨4, by decide⟩ R089.D R089.D.pc R089.D.h 3 R089.ok R089.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨89, by decide⟩)
  | ⟨90, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨4, by decide⟩ R090.D R090.D.pc R090.D.h 2 R090.ok R090.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨90, by decide⟩)
  | ⟨91, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨4, by decide⟩ R091.D R091.D.pc R091.D.h 3 R091.ok R091.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨91, by decide⟩)
  | ⟨92, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨4, by decide⟩ R092.D R092.D.pc R092.D.h 3 R092.ok R092.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨92, by decide⟩)
  | ⟨93, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨4, by decide⟩ R093.D R093.D.pc R093.D.h 2 R093.ok R093.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨93, by decide⟩)
  | ⟨94, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨4, by decide⟩ R094.D R094.D.pc R094.D.h 2 R094.ok R094.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨94, by decide⟩)
  | ⟨95, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨4, by decide⟩ R095.D R095.D.pc R095.D.h 3 R095.ok R095.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨95, by decide⟩)
  | ⟨96, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨4, by decide⟩ R096.D R096.D.pc R096.D.h 2 R096.ok R096.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨96, by decide⟩)
  | ⟨97, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨4, by decide⟩ R097.D R097.D.pc R097.D.h 3 R097.ok R097.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨97, by decide⟩)
  | ⟨98, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨4, by decide⟩ R098.D R098.D.pc R098.D.h 3 R098.ok R098.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨98, by decide⟩)
  | ⟨99, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨4, by decide⟩ R099.D R099.D.pc R099.D.h 2 R099.ok R099.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨99, by decide⟩)
  | ⟨100, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨4, by decide⟩ R100.D R100.D.pc R100.D.h 2 R100.ok R100.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨100, by decide⟩)
  | ⟨101, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨4, by decide⟩ R101.D R101.D.pc R101.D.h 3 R101.ok R101.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨101, by decide⟩)
  | ⟨102, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨4, by decide⟩ R102.D R102.D.pc R102.D.h 2 R102.ok R102.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨102, by decide⟩)
  | ⟨103, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨4, by decide⟩ R103.D R103.D.pc R103.D.h 3 R103.ok R103.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨103, by decide⟩)
  | ⟨104, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨4, by decide⟩ R104.D R104.D.pc R104.D.h 3 R104.ok R104.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨104, by decide⟩)
  | ⟨105, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨4, by decide⟩ R105.D R105.D.pc R105.D.h 2 R105.ok R105.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨105, by decide⟩)
  | ⟨106, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨4, by decide⟩ R106.D R106.D.pc R106.D.h 2 R106.ok R106.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨106, by decide⟩)
  | ⟨107, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨4, by decide⟩ R107.D R107.D.pc R107.D.h 3 R107.ok R107.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨107, by decide⟩)
  | ⟨108, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨4, by decide⟩ R108.D R108.D.pc R108.D.h 2 R108.ok R108.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨108, by decide⟩)
  | ⟨109, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨4, by decide⟩ R109.D R109.D.pc R109.D.h 2 R109.ok R109.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨109, by decide⟩)
  | ⟨110, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨4, by decide⟩ R110.D R110.D.pc R110.D.h 2 R110.ok R110.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨110, by decide⟩)
  | ⟨111, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨4, by decide⟩ R111.D R111.D.pc R111.D.h 2 R111.ok R111.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨111, by decide⟩)
  | ⟨112, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨4, by decide⟩ R112.D R112.D.pc R112.D.h 2 R112.ok R112.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨112, by decide⟩)
  | ⟨113, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨4, by decide⟩ R113.D R113.D.pc R113.D.h 2 R113.ok R113.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨113, by decide⟩)
  | ⟨114, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨4, by decide⟩ R114.D R114.D.pc R114.D.h 2 R114.ok R114.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨114, by decide⟩)
  | ⟨115, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨4, by decide⟩ R115.D R115.D.pc R115.D.h 2 R115.ok R115.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨115, by decide⟩)
  | ⟨116, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨4, by decide⟩ R116.D R116.D.pc R116.D.h 2 R116.ok R116.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨116, by decide⟩)
  | ⟨117, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨4, by decide⟩ R117.D R117.D.pc R117.D.h 2 R117.ok R117.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨117, by decide⟩)
  | ⟨118, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨4, by decide⟩ R118.D R118.D.pc R118.D.h 2 R118.ok R118.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨118, by decide⟩)
  | ⟨119, _⟩ => HKD.PMMA.HinU4Fact_of_C D4.toKDataA cs hcs rfl rfl aU haU hrRU hrIU hR0U hI0U ⟨4, by decide⟩ R119.D R119.D.pc R119.D.h 2 R119.ok R119.cPh inBox hbaseB (fun P hP => hqT' P hP ⟨119, by decide⟩)
  | ⟨n + 120, h⟩ => absurd h (by omega)

theorem hRAll : ∀ i : Fin 120, HKD.PTM.RectFact inBox (NPAMH1.FQI2.kfQI2 (tag i)) (mem i) (R i) :=
  fun i => match i with
  | ⟨0, _⟩ => HKD.PTM.RectFact_of_rectOKC R000.ok inBox (fun P hP => hqT' P hP ⟨0, by decide⟩) R000.R R000.rect
  | ⟨1, _⟩ => HKD.PTM.RectFact_of_rectOKC R001.ok inBox (fun P hP => hqT' P hP ⟨1, by decide⟩) R001.R R001.rect
  | ⟨2, _⟩ => HKD.PTM.RectFact_of_rectOKC R002.ok inBox (fun P hP => hqT' P hP ⟨2, by decide⟩) R002.R R002.rect
  | ⟨3, _⟩ => HKD.PTM.RectFact_of_rectOKC R003.ok inBox (fun P hP => hqT' P hP ⟨3, by decide⟩) R003.R R003.rect
  | ⟨4, _⟩ => HKD.PTM.RectFact_of_rectOKC R004.ok inBox (fun P hP => hqT' P hP ⟨4, by decide⟩) R004.R R004.rect
  | ⟨5, _⟩ => HKD.PTM.RectFact_of_rectOKC R005.ok inBox (fun P hP => hqT' P hP ⟨5, by decide⟩) R005.R R005.rect
  | ⟨6, _⟩ => HKD.PTM.RectFact_of_rectOKC R006.ok inBox (fun P hP => hqT' P hP ⟨6, by decide⟩) R006.R R006.rect
  | ⟨7, _⟩ => HKD.PTM.RectFact_of_rectOKC R007.ok inBox (fun P hP => hqT' P hP ⟨7, by decide⟩) R007.R R007.rect
  | ⟨8, _⟩ => HKD.PTM.RectFact_of_rectOKC R008.ok inBox (fun P hP => hqT' P hP ⟨8, by decide⟩) R008.R R008.rect
  | ⟨9, _⟩ => HKD.PTM.RectFact_of_rectOKC R009.ok inBox (fun P hP => hqT' P hP ⟨9, by decide⟩) R009.R R009.rect
  | ⟨10, _⟩ => HKD.PTM.RectFact_of_rectOKC R010.ok inBox (fun P hP => hqT' P hP ⟨10, by decide⟩) R010.R R010.rect
  | ⟨11, _⟩ => HKD.PTM.RectFact_of_rectOKC R011.ok inBox (fun P hP => hqT' P hP ⟨11, by decide⟩) R011.R R011.rect
  | ⟨12, _⟩ => HKD.PTM.RectFact_of_rectOKC R012.ok inBox (fun P hP => hqT' P hP ⟨12, by decide⟩) R012.R R012.rect
  | ⟨13, _⟩ => HKD.PTM.RectFact_of_rectOKC R013.ok inBox (fun P hP => hqT' P hP ⟨13, by decide⟩) R013.R R013.rect
  | ⟨14, _⟩ => HKD.PTM.RectFact_of_rectOKC R014.ok inBox (fun P hP => hqT' P hP ⟨14, by decide⟩) R014.R R014.rect
  | ⟨15, _⟩ => HKD.PTM.RectFact_of_rectOKC R015.ok inBox (fun P hP => hqT' P hP ⟨15, by decide⟩) R015.R R015.rect
  | ⟨16, _⟩ => HKD.PTM.RectFact_of_rectOKC R016.ok inBox (fun P hP => hqT' P hP ⟨16, by decide⟩) R016.R R016.rect
  | ⟨17, _⟩ => HKD.PTM.RectFact_of_rectOKC R017.ok inBox (fun P hP => hqT' P hP ⟨17, by decide⟩) R017.R R017.rect
  | ⟨18, _⟩ => HKD.PTM.RectFact_of_rectOKC R018.ok inBox (fun P hP => hqT' P hP ⟨18, by decide⟩) R018.R R018.rect
  | ⟨19, _⟩ => HKD.PTM.RectFact_of_rectOKC R019.ok inBox (fun P hP => hqT' P hP ⟨19, by decide⟩) R019.R R019.rect
  | ⟨20, _⟩ => HKD.PTM.RectFact_of_rectOKC R020.ok inBox (fun P hP => hqT' P hP ⟨20, by decide⟩) R020.R R020.rect
  | ⟨21, _⟩ => HKD.PTM.RectFact_of_rectOKC R021.ok inBox (fun P hP => hqT' P hP ⟨21, by decide⟩) R021.R R021.rect
  | ⟨22, _⟩ => HKD.PTM.RectFact_of_rectOKC R022.ok inBox (fun P hP => hqT' P hP ⟨22, by decide⟩) R022.R R022.rect
  | ⟨23, _⟩ => HKD.PTM.RectFact_of_rectOKC R023.ok inBox (fun P hP => hqT' P hP ⟨23, by decide⟩) R023.R R023.rect
  | ⟨24, _⟩ => HKD.PTM.RectFact_of_rectOK2 NPTL1.CO43E.certO43E R024.ok inBox (fun P hP => hqT' P hP ⟨24, by decide⟩) R024.R R024.rect
  | ⟨25, _⟩ => HKD.PTM.RectFact_of_rectOK2 NPTL1.CO43E.certO43E R025.ok inBox (fun P hP => hqT' P hP ⟨25, by decide⟩) R025.R R025.rect
  | ⟨26, _⟩ => HKD.PTM.RectFact_of_rectOKC R026.ok inBox (fun P hP => hqT' P hP ⟨26, by decide⟩) R026.R R026.rect
  | ⟨27, _⟩ => HKD.PTM.RectFact_of_rectOKC R027.ok inBox (fun P hP => hqT' P hP ⟨27, by decide⟩) R027.R R027.rect
  | ⟨28, _⟩ => HKD.PTM.RectFact_of_rectOKC R028.ok inBox (fun P hP => hqT' P hP ⟨28, by decide⟩) R028.R R028.rect
  | ⟨29, _⟩ => HKD.PTM.RectFact_of_rectOKC R029.ok inBox (fun P hP => hqT' P hP ⟨29, by decide⟩) R029.R R029.rect
  | ⟨30, _⟩ => HKD.PTM.RectFact_of_rectOKC R030.ok inBox (fun P hP => hqT' P hP ⟨30, by decide⟩) R030.R R030.rect
  | ⟨31, _⟩ => HKD.PTM.RectFact_of_rectOKC R031.ok inBox (fun P hP => hqT' P hP ⟨31, by decide⟩) R031.R R031.rect
  | ⟨32, _⟩ => HKD.PTM.RectFact_of_rectOKC R032.ok inBox (fun P hP => hqT' P hP ⟨32, by decide⟩) R032.R R032.rect
  | ⟨33, _⟩ => HKD.PTM.RectFact_of_rectOKC R033.ok inBox (fun P hP => hqT' P hP ⟨33, by decide⟩) R033.R R033.rect
  | ⟨34, _⟩ => HKD.PTM.RectFact_of_rectOKC R034.ok inBox (fun P hP => hqT' P hP ⟨34, by decide⟩) R034.R R034.rect
  | ⟨35, _⟩ => HKD.PTM.RectFact_of_rectOKC R035.ok inBox (fun P hP => hqT' P hP ⟨35, by decide⟩) R035.R R035.rect
  | ⟨36, _⟩ => HKD.PTM.RectFact_of_rectOKC R036.ok inBox (fun P hP => hqT' P hP ⟨36, by decide⟩) R036.R R036.rect
  | ⟨37, _⟩ => HKD.PTM.RectFact_of_rectOKC R037.ok inBox (fun P hP => hqT' P hP ⟨37, by decide⟩) R037.R R037.rect
  | ⟨38, _⟩ => HKD.PTM.RectFact_of_rectOKC R038.ok inBox (fun P hP => hqT' P hP ⟨38, by decide⟩) R038.R R038.rect
  | ⟨39, _⟩ => HKD.PTM.RectFact_of_rectOKC R039.ok inBox (fun P hP => hqT' P hP ⟨39, by decide⟩) R039.R R039.rect
  | ⟨40, _⟩ => HKD.PTM.RectFact_of_rectOKC R040.ok inBox (fun P hP => hqT' P hP ⟨40, by decide⟩) R040.R R040.rect
  | ⟨41, _⟩ => HKD.PTM.RectFact_of_rectOKC R041.ok inBox (fun P hP => hqT' P hP ⟨41, by decide⟩) R041.R R041.rect
  | ⟨42, _⟩ => HKD.PTM.RectFact_of_rectOKC R042.ok inBox (fun P hP => hqT' P hP ⟨42, by decide⟩) R042.R R042.rect
  | ⟨43, _⟩ => HKD.PTM.RectFact_of_rectOKC R043.ok inBox (fun P hP => hqT' P hP ⟨43, by decide⟩) R043.R R043.rect
  | ⟨44, _⟩ => HKD.PTM.RectFact_of_rectOKC R044.ok inBox (fun P hP => hqT' P hP ⟨44, by decide⟩) R044.R R044.rect
  | ⟨45, _⟩ => HKD.PTM.RectFact_of_rectOKC R045.ok inBox (fun P hP => hqT' P hP ⟨45, by decide⟩) R045.R R045.rect
  | ⟨46, _⟩ => HKD.PTM.RectFact_of_rectOKC R046.ok inBox (fun P hP => hqT' P hP ⟨46, by decide⟩) R046.R R046.rect
  | ⟨47, _⟩ => HKD.PTM.RectFact_of_rectOKC R047.ok inBox (fun P hP => hqT' P hP ⟨47, by decide⟩) R047.R R047.rect
  | ⟨48, _⟩ => HKD.PTM.RectFact_of_rectOKC R048.ok inBox (fun P hP => hqT' P hP ⟨48, by decide⟩) R048.R R048.rect
  | ⟨49, _⟩ => HKD.PTM.RectFact_of_rectOKC R049.ok inBox (fun P hP => hqT' P hP ⟨49, by decide⟩) R049.R R049.rect
  | ⟨50, _⟩ => HKD.PTM.RectFact_of_rectOKC R050.ok inBox (fun P hP => hqT' P hP ⟨50, by decide⟩) R050.R R050.rect
  | ⟨51, _⟩ => HKD.PTM.RectFact_of_rectOKC R051.ok inBox (fun P hP => hqT' P hP ⟨51, by decide⟩) R051.R R051.rect
  | ⟨52, _⟩ => HKD.PTM.RectFact_of_rectOKC R052.ok inBox (fun P hP => hqT' P hP ⟨52, by decide⟩) R052.R R052.rect
  | ⟨53, _⟩ => HKD.PTM.RectFact_of_rectOKC R053.ok inBox (fun P hP => hqT' P hP ⟨53, by decide⟩) R053.R R053.rect
  | ⟨54, _⟩ => HKD.PTM.RectFact_of_rectOKC R054.ok inBox (fun P hP => hqT' P hP ⟨54, by decide⟩) R054.R R054.rect
  | ⟨55, _⟩ => HKD.PTM.RectFact_of_rectOKC R055.ok inBox (fun P hP => hqT' P hP ⟨55, by decide⟩) R055.R R055.rect
  | ⟨56, _⟩ => HKD.PTM.RectFact_of_rectOKC R056.ok inBox (fun P hP => hqT' P hP ⟨56, by decide⟩) R056.R R056.rect
  | ⟨57, _⟩ => HKD.PTM.RectFact_of_rectOKC R057.ok inBox (fun P hP => hqT' P hP ⟨57, by decide⟩) R057.R R057.rect
  | ⟨58, _⟩ => HKD.PTM.RectFact_of_rectOKC R058.ok inBox (fun P hP => hqT' P hP ⟨58, by decide⟩) R058.R R058.rect
  | ⟨59, _⟩ => HKD.PTM.RectFact_of_rectOKC R059.ok inBox (fun P hP => hqT' P hP ⟨59, by decide⟩) R059.R R059.rect
  | ⟨60, _⟩ => HKD.PTM.RectFact_of_rectOKC R060.ok inBox (fun P hP => hqT' P hP ⟨60, by decide⟩) R060.R R060.rect
  | ⟨61, _⟩ => HKD.PTM.RectFact_of_rectOKC R061.ok inBox (fun P hP => hqT' P hP ⟨61, by decide⟩) R061.R R061.rect
  | ⟨62, _⟩ => HKD.PTM.RectFact_of_rectOKC R062.ok inBox (fun P hP => hqT' P hP ⟨62, by decide⟩) R062.R R062.rect
  | ⟨63, _⟩ => HKD.PTM.RectFact_of_rectOKC R063.ok inBox (fun P hP => hqT' P hP ⟨63, by decide⟩) R063.R R063.rect
  | ⟨64, _⟩ => HKD.PTM.RectFact_of_rectOKC R064.ok inBox (fun P hP => hqT' P hP ⟨64, by decide⟩) R064.R R064.rect
  | ⟨65, _⟩ => HKD.PTM.RectFact_of_rectOKC R065.ok inBox (fun P hP => hqT' P hP ⟨65, by decide⟩) R065.R R065.rect
  | ⟨66, _⟩ => HKD.PTM.RectFact_of_rectOKC R066.ok inBox (fun P hP => hqT' P hP ⟨66, by decide⟩) R066.R R066.rect
  | ⟨67, _⟩ => HKD.PTM.RectFact_of_rectOKC R067.ok inBox (fun P hP => hqT' P hP ⟨67, by decide⟩) R067.R R067.rect
  | ⟨68, _⟩ => HKD.PTM.RectFact_of_rectOKC R068.ok inBox (fun P hP => hqT' P hP ⟨68, by decide⟩) R068.R R068.rect
  | ⟨69, _⟩ => HKD.PTM.RectFact_of_rectOKC R069.ok inBox (fun P hP => hqT' P hP ⟨69, by decide⟩) R069.R R069.rect
  | ⟨70, _⟩ => HKD.PTM.RectFact_of_rectOKC R070.ok inBox (fun P hP => hqT' P hP ⟨70, by decide⟩) R070.R R070.rect
  | ⟨71, _⟩ => HKD.PTM.RectFact_of_rectOKC R071.ok inBox (fun P hP => hqT' P hP ⟨71, by decide⟩) R071.R R071.rect
  | ⟨72, _⟩ => HKD.PTM.RectFact_of_rectOKC R072.ok inBox (fun P hP => hqT' P hP ⟨72, by decide⟩) R072.R R072.rect
  | ⟨73, _⟩ => HKD.PTM.RectFact_of_rectOKC R073.ok inBox (fun P hP => hqT' P hP ⟨73, by decide⟩) R073.R R073.rect
  | ⟨74, _⟩ => HKD.PTM.RectFact_of_rectOKC R074.ok inBox (fun P hP => hqT' P hP ⟨74, by decide⟩) R074.R R074.rect
  | ⟨75, _⟩ => HKD.PTM.RectFact_of_rectOKC R075.ok inBox (fun P hP => hqT' P hP ⟨75, by decide⟩) R075.R R075.rect
  | ⟨76, _⟩ => HKD.PTM.RectFact_of_rectOKC R076.ok inBox (fun P hP => hqT' P hP ⟨76, by decide⟩) R076.R R076.rect
  | ⟨77, _⟩ => HKD.PTM.RectFact_of_rectOKC R077.ok inBox (fun P hP => hqT' P hP ⟨77, by decide⟩) R077.R R077.rect
  | ⟨78, _⟩ => HKD.PTM.RectFact_of_rectOKC R078.ok inBox (fun P hP => hqT' P hP ⟨78, by decide⟩) R078.R R078.rect
  | ⟨79, _⟩ => HKD.PTM.RectFact_of_rectOKC R079.ok inBox (fun P hP => hqT' P hP ⟨79, by decide⟩) R079.R R079.rect
  | ⟨80, _⟩ => HKD.PTM.RectFact_of_rectOKC R080.ok inBox (fun P hP => hqT' P hP ⟨80, by decide⟩) R080.R R080.rect
  | ⟨81, _⟩ => HKD.PTM.RectFact_of_rectOKC R081.ok inBox (fun P hP => hqT' P hP ⟨81, by decide⟩) R081.R R081.rect
  | ⟨82, _⟩ => HKD.PTM.RectFact_of_rectOKC R082.ok inBox (fun P hP => hqT' P hP ⟨82, by decide⟩) R082.R R082.rect
  | ⟨83, _⟩ => HKD.PTM.RectFact_of_rectOKC R083.ok inBox (fun P hP => hqT' P hP ⟨83, by decide⟩) R083.R R083.rect
  | ⟨84, _⟩ => HKD.PTM.RectFact_of_rectOKC R084.ok inBox (fun P hP => hqT' P hP ⟨84, by decide⟩) R084.R R084.rect
  | ⟨85, _⟩ => HKD.PTM.RectFact_of_rectOKC R085.ok inBox (fun P hP => hqT' P hP ⟨85, by decide⟩) R085.R R085.rect
  | ⟨86, _⟩ => HKD.PTM.RectFact_of_rectOKC R086.ok inBox (fun P hP => hqT' P hP ⟨86, by decide⟩) R086.R R086.rect
  | ⟨87, _⟩ => HKD.PTM.RectFact_of_rectOKC R087.ok inBox (fun P hP => hqT' P hP ⟨87, by decide⟩) R087.R R087.rect
  | ⟨88, _⟩ => HKD.PTM.RectFact_of_rectOKC R088.ok inBox (fun P hP => hqT' P hP ⟨88, by decide⟩) R088.R R088.rect
  | ⟨89, _⟩ => HKD.PTM.RectFact_of_rectOKC R089.ok inBox (fun P hP => hqT' P hP ⟨89, by decide⟩) R089.R R089.rect
  | ⟨90, _⟩ => HKD.PTM.RectFact_of_rectOKC R090.ok inBox (fun P hP => hqT' P hP ⟨90, by decide⟩) R090.R R090.rect
  | ⟨91, _⟩ => HKD.PTM.RectFact_of_rectOKC R091.ok inBox (fun P hP => hqT' P hP ⟨91, by decide⟩) R091.R R091.rect
  | ⟨92, _⟩ => HKD.PTM.RectFact_of_rectOKC R092.ok inBox (fun P hP => hqT' P hP ⟨92, by decide⟩) R092.R R092.rect
  | ⟨93, _⟩ => HKD.PTM.RectFact_of_rectOKC R093.ok inBox (fun P hP => hqT' P hP ⟨93, by decide⟩) R093.R R093.rect
  | ⟨94, _⟩ => HKD.PTM.RectFact_of_rectOKC R094.ok inBox (fun P hP => hqT' P hP ⟨94, by decide⟩) R094.R R094.rect
  | ⟨95, _⟩ => HKD.PTM.RectFact_of_rectOKC R095.ok inBox (fun P hP => hqT' P hP ⟨95, by decide⟩) R095.R R095.rect
  | ⟨96, _⟩ => HKD.PTM.RectFact_of_rectOKC R096.ok inBox (fun P hP => hqT' P hP ⟨96, by decide⟩) R096.R R096.rect
  | ⟨97, _⟩ => HKD.PTM.RectFact_of_rectOKC R097.ok inBox (fun P hP => hqT' P hP ⟨97, by decide⟩) R097.R R097.rect
  | ⟨98, _⟩ => HKD.PTM.RectFact_of_rectOKC R098.ok inBox (fun P hP => hqT' P hP ⟨98, by decide⟩) R098.R R098.rect
  | ⟨99, _⟩ => HKD.PTM.RectFact_of_rectOKC R099.ok inBox (fun P hP => hqT' P hP ⟨99, by decide⟩) R099.R R099.rect
  | ⟨100, _⟩ => HKD.PTM.RectFact_of_rectOKC R100.ok inBox (fun P hP => hqT' P hP ⟨100, by decide⟩) R100.R R100.rect
  | ⟨101, _⟩ => HKD.PTM.RectFact_of_rectOKC R101.ok inBox (fun P hP => hqT' P hP ⟨101, by decide⟩) R101.R R101.rect
  | ⟨102, _⟩ => HKD.PTM.RectFact_of_rectOKC R102.ok inBox (fun P hP => hqT' P hP ⟨102, by decide⟩) R102.R R102.rect
  | ⟨103, _⟩ => HKD.PTM.RectFact_of_rectOKC R103.ok inBox (fun P hP => hqT' P hP ⟨103, by decide⟩) R103.R R103.rect
  | ⟨104, _⟩ => HKD.PTM.RectFact_of_rectOKC R104.ok inBox (fun P hP => hqT' P hP ⟨104, by decide⟩) R104.R R104.rect
  | ⟨105, _⟩ => HKD.PTM.RectFact_of_rectOKC R105.ok inBox (fun P hP => hqT' P hP ⟨105, by decide⟩) R105.R R105.rect
  | ⟨106, _⟩ => HKD.PTM.RectFact_of_rectOKC R106.ok inBox (fun P hP => hqT' P hP ⟨106, by decide⟩) R106.R R106.rect
  | ⟨107, _⟩ => HKD.PTM.RectFact_of_rectOKC R107.ok inBox (fun P hP => hqT' P hP ⟨107, by decide⟩) R107.R R107.rect
  | ⟨108, _⟩ => HKD.PTM.RectFact_of_rectOKC R108.ok inBox (fun P hP => hqT' P hP ⟨108, by decide⟩) R108.R R108.rect
  | ⟨109, _⟩ => HKD.PTM.RectFact_of_rectOKC R109.ok inBox (fun P hP => hqT' P hP ⟨109, by decide⟩) R109.R R109.rect
  | ⟨110, _⟩ => HKD.PTM.RectFact_of_rectOKC R110.ok inBox (fun P hP => hqT' P hP ⟨110, by decide⟩) R110.R R110.rect
  | ⟨111, _⟩ => HKD.PTM.RectFact_of_rectOKC R111.ok inBox (fun P hP => hqT' P hP ⟨111, by decide⟩) R111.R R111.rect
  | ⟨112, _⟩ => HKD.PTM.RectFact_of_rectOKC R112.ok inBox (fun P hP => hqT' P hP ⟨112, by decide⟩) R112.R R112.rect
  | ⟨113, _⟩ => HKD.PTM.RectFact_of_rectOKC R113.ok inBox (fun P hP => hqT' P hP ⟨113, by decide⟩) R113.R R113.rect
  | ⟨114, _⟩ => HKD.PTM.RectFact_of_rectOKC R114.ok inBox (fun P hP => hqT' P hP ⟨114, by decide⟩) R114.R R114.rect
  | ⟨115, _⟩ => HKD.PTM.RectFact_of_rectOKC R115.ok inBox (fun P hP => hqT' P hP ⟨115, by decide⟩) R115.R R115.rect
  | ⟨116, _⟩ => HKD.PTM.RectFact_of_rectOKC R116.ok inBox (fun P hP => hqT' P hP ⟨116, by decide⟩) R116.R R116.rect
  | ⟨117, _⟩ => HKD.PTM.RectFact_of_rectOKC R117.ok inBox (fun P hP => hqT' P hP ⟨117, by decide⟩) R117.R R117.rect
  | ⟨118, _⟩ => HKD.PTM.RectFact_of_rectOKC R118.ok inBox (fun P hP => hqT' P hP ⟨118, by decide⟩) R118.R R118.rect
  | ⟨119, _⟩ => HKD.PTM.RectFact_of_rectOKC R119.ok inBox (fun P hP => hqT' P hP ⟨119, by decide⟩) R119.R R119.rect
  | ⟨n + 120, h⟩ => absurd h (by omega)

noncomputable def LNL : List Int := [(1048576), (1048576), (1048576), (1048576), (1048576), (1048576)]
noncomputable def LDL : List Int := [(2043966392), (1246648926), (117678217), (1719212), (18212836), (11108310)]
noncomputable def Lf : Nat → Int := fun k => LNL.getD k 0
noncomputable def Df : Nat → Int := fun k => LDL.getD k 0
noncomputable def LN2L : List Int := [(1048576), (1048576), (1048576), (1048576), (1048576), (1048576)]
noncomputable def LD2L : List Int := [(396), (651), (7634), (637511), (54397), (89472)]
noncomputable def L2f : Nat → Int := fun k => LN2L.getD k 0
noncomputable def D2f : Nat → Int := fun k => LD2L.getD k 0

noncomputable def check (i j : Nat) : Bool :=
  NPAMH1.PCX3.pairM7 (RL.getD i R000.R) (RL.getD j R000.R) (decide (tagL.getD i 0 = tagL.getD j 0))
    (commQ (tagL.getD i 0) (tagL.getD j 0)) (NPAMH1.FQI2.kfQI2 (tagL.getD j 0)).sg (NPAMH1.FQI2.kfQI2 (tagL.getD j 0)).kd.n
    (NPAMH1.TQ6.tieQ6 Lf Df (tagL.getD i 0) (tagL.getD j 0)) (NPAMH1.TQ6R.tieQ6r L2f D2f (tagL.getD i 0) (tagL.getD j 0)) (NPAMH1.CXQ2.crossQL (tagL.getD i 0) (tagL.getD j 0)) (NPAMH1.CXQ3.ySignQ (tagL.getD i 0) (tagL.getD j 0)) (tieAQ 6499632709604877069240437 (tagL.getD i 0) (tagL.getD j 0))

theorem pairsOK : pairsB 120 check = true := by decide +kernel

/-- **the mixed-form cubic-centre MM NR piece** -/
noncomputable def piece : RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1) :=
  HKD.PMMA.pieceNR5kT43I2t5RU4YM (1885 / 2048 : ℚ) (943 / 1024 : ℚ) (17 / 20 : ℚ) (43 / 50 : ℚ) (4 / 5 : ℚ) (102 / 125 : ℚ) hB (by norm_num)
    D4 cs hcs rfl rfl hUq (by decide +kernel)
    Lf Df (by decide +kernel) (by decide +kernel) L2f D2f (by decide +kernel) (by decide +kernel)
    6499632709604877069240437 (by decide +kernel) 120 tag kc mem semAll hinAll R hRAll
    (fun i j h => pairs_of_pairsB 120 check pairsOK i j h) (by norm_num)

end

end NPAMC1.WT.B.W942Q85T50w1N2

#print axioms NPAMC1.WT.B.W942Q85T50w1N2.piece

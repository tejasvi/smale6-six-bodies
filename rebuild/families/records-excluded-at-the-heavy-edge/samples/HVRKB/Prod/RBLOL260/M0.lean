import HVRK.HvR5ChainV3
import HVRK.HvR5BridgeV1
import JK2KGR5gProgV1

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-! HVRK.Prod.RBLOL260.M0 (merged by rcoutH10 py/ts_mergeG_v1.py): 1 live group modules of batch RBLOL260, each in its own namespace -/

open HA1.GK HA1.GK.TM2 L8B.F1.Iv MinkALeaf RCF2 HVRK.HT HVRK.HC HVRK.TS HVRK.R5C HVRK.R5S

namespace HVRK.Prod.RBLOL260.G0

-- record 0: r86p_260.jsonl line 213 sigma 0
noncomputable def recP_0 : RG.Eng.PCert where
  pc := fun i => [(1221051891858346511068247 : Int), (1221099590141318488239402 : Int)].getD i 0
  h := fun i => [(23834235774500690519 : Int), (23864047197476480637 : Int)].getD i 0
  P := fun a => ([[(0, 0, (-598256111052854068860296 : Int)), (0, 1, (5164678503554972153146613 : Int)), (0, 2, (-128991074277269593768744007 : Int)), (1, 0, (-4582511956087120640228136 : Int)), (1, 1, (-3583575848011076577284250 : Int)), (2, 0, (132755535991871360986236707 : Int))], [(0, 0, (-1525098040355791517284013 : Int)), (0, 1, (16337670220689772433206311 : Int)), (0, 2, (473158817722589477800619299 : Int)), (1, 0, (10362887542264402538991313 : Int)), (1, 1, (-2598852085631219430860951121 : Int)), (2, 0, (843558156288573549369314640 : Int))], [(0, 0, (-1525327676085412365312649 : Int)), (0, 1, (10531562664658235592318726 : Int)), (0, 2, (829804997873377999346345083 : Int)), (1, 0, (16197028131603723795035553 : Int)), (1, 1, (-2604457380905112993224704051 : Int)), (2, 0, (489716094688709516787922490 : Int))], [(0, 0, (-835336858164784321743789 : Int)), (0, 1, (-1286249595157779876387309 : Int)), (0, 2, (136854942142418001795079757 : Int)), (1, 0, (3631563204871339713280353 : Int)), (1, 1, (-145478585519307416693996024 : Int)), (2, 0, (-60776674392883350947007607 : Int))], [(0, 0, (-835142482772373907488903 : Int)), (0, 1, (3632394937810393463779897 : Int)), (0, 2, (-62157290411886611502057119 : Int)), (1, 0, (-1302727691914056058730795 : Int)), (1, 1, (-142552092547128069261801296 : Int)), (2, 0, (136764077097254842292083395 : Int))], [(0, 0, (816804909684248806323291 : Int)), (0, 1, (-7540487928144902201467842 : Int)), (0, 2, (-374301562357866612881362681 : Int)), (1, 0, (-7451671623865992663418804 : Int)), (1, 1, (1493759888638361743556600647 : Int)), (2, 0, (-382960360144474037617755052 : Int))], [(0, 0, (929679986850709128412292 : Int)), (0, 1, (-2360481054295304146363922 : Int)), (0, 2, (-76349218818744529663248767 : Int)), (1, 0, (-3263024989957077299570038 : Int)), (1, 1, (302081885711328629942423171 : Int)), (2, 0, (-74439017965280738762113336 : Int))], [(0, 0, (321424270863757505821942 : Int)), (0, 1, (21595763016217605503362557 : Int)), (0, 2, (-1227015320629485384563095788 : Int)), (1, 0, (-25385997392214793347106864 : Int)), (1, 1, (427647852156124073434774224 : Int)), (2, 0, (1013784818766404989363250551 : Int))], [(0, 0, (-319569630783849851841992 : Int)), (0, 1, (25321732745600018695809755 : Int)), (0, 2, (-1025074179508012449362165026 : Int)), (1, 0, (-21708515915440168728281354 : Int)), (1, 1, (-392535562451794932919832107 : Int)), (2, 0, (1220579405661201579880558812 : Int))], [(0, 0, (-69222967683152865919995 : Int)), (0, 1, (3308149641675447828553435 : Int)), (0, 2, (-4726700930332600223854288 : Int)), (1, 0, (-582774936605492929644684 : Int)), (1, 1, (-228302804511156317702250728 : Int)), (2, 0, (119179995743729508705030346 : Int))], [(0, 0, (69375949730347950807333 : Int)), (0, 1, (564367766606506701941567 : Int)), (0, 2, (-118294702774110179119946590 : Int)), (1, 0, (-3299420317100202646233093 : Int)), (1, 1, (229798932795674805030480121 : Int)), (2, 0, (3082434841029511613100710 : Int))], [(0, 0, (-519178971194367870436 : Int)), (0, 1, (-13133230206112613883142528 : Int)), (0, 2, (646319165446472144772641362 : Int)), (1, 0, (13184032840142312130696222 : Int)), (1, 1, (-10029388035013018838801854 : Int)), (2, 0, (-641257788866759497867701409 : Int))]] : List (List (Nat × Nat × Int))).getD a []
  rR := fun j => [(374507759572591 : Int), (4199410042670032 : Int), (4213061129915534 : Int), (452884189729788 : Int), (453474040705887 : Int), (2424437337485283 : Int)].getD j 0
  rI := fun j => [(360661569631724 : Int), (4649983403892731 : Int), (4632162511304303 : Int), (368835971460937 : Int), (371602182388206 : Int), (2529489125841586 : Int)].getD j 0
noncomputable def cell0_0 : BoxL := ([(1221051891858346511068247 : Int), (1221099590141318488239402 : Int)], [(23834235774500690519 : Int), (23864047197476480637 : Int)])
noncomputable def cells_0 : List BoxL := [cell0_0]
noncomputable def trC_0 : Tr := Tr.lf
noncomputable def ksP : Int × Int × Int := (151115727451828646838272, 1208925819614629174706176, 1208925819614629174706176)
noncomputable def hlP : HullLit := [(2, ((-598256111052854068860296 : Int), (192398973264231690705 : Int)), ((929679986850709128412292 : Int), (111103462096821426970 : Int))), (54, ((-840301309305804415941840 : Int), (487488583662254322133 : Int)), ((-839084079185686059644 : Int), (839558944361245214324 : Int))), (50, ((-1773494506792797702091801 : Int), (782886796288081484851 : Int)), ((-1392737081525523216745 : Int), (1393457030679644227408 : Int))), (51, ((-1791283458078543798658260 : Int), (825704315803025983058 : Int)), ((-1406706863784343764266 : Int), (1407406590616359511249 : Int))), (52, ((-1791353431472660913022460 : Int), (825779017693147055630 : Int)), ((-1406761814358102993259 : Int), (1407510784824434612776 : Int))), (87, ((-1032400911732176319537459 : Int), (197144875515318290570 : Int)), ((-356688989152831446374 : Int), (357295982709517934547 : Int))), (88, ((176524907882452855168717 : Int), (197144875515318290570 : Int)), ((-356688989152831446374 : Int), (357295982709517934547 : Int))), (89, ((-1039558543190270770067649 : Int), (540649978670828752840 : Int)), ((-608557907924993276871589 : Int), (306807493873605831137 : Int))), (90, ((-1040638888608893930528547 : Int), (541704161608535034141 : Int)), ((608148678300392196484709 : Int), (307064006243124868373 : Int))), (93, ((-3746812085908156980748772 : Int), (2995848684220162073343 : Int)), ((-5196088993321200919478 : Int), (5197862559114238356437 : Int))), (86, ((-14476520041984862948542462 : Int), (520352572212954019487065 : Int)), ((17564036167436903053004333 : Int), (404518484413572973509109 : Int)))]
noncomputable def trsP : Int → Int → Nat → Tr := fun sg s zi =>
  if sg = 1 then (if s = 1 then [Tr.lf, Tr.lf, Tr.lf].getD zi Tr.lf else [Tr.lf, Tr.lf, Tr.lf].getD zi Tr.lf)
  else (if s = 1 then [Tr.lf, Tr.lf, Tr.lf].getD zi Tr.lf else [Tr.lf, Tr.lf, Tr.lf].getD zi Tr.lf)

theorem hcells_0 : leafBoxes trC_0 (recBox (dL recP_0 false false)) = cells_0 := by decide +kernel
theorem cok0_0 : stage1PassH5r JK2KG.R5gV1.rootProg false (dL recP_0 false false) cell0_0 hlP ksP := by
  unfold stage1PassH5r; decide +kernel
theorem cellsOK_0 : ∀ cell ∈ cells_0, stage1PassH5r JK2KG.R5gV1.rootProg false (dL recP_0 false false) cell hlP ksP :=
  List.forall_iff_forall_mem.mp (cok0_0)

noncomputable def br0 : BrZ := HVRK.HR.ent trsP (1) (1) 0
noncomputable def bx0 : List BoxL := [([(37778931862957161709568 : Int), (1360041547066457821544448 : Int)], [(37778931862957161709568 : Int), (1360041547066457821544448 : Int)])]
theorem lf0_0 : leaf2H5_3 hlP (1208925819614629174706176) (0) (0) (1) (1) 1 ([(37778931862957161709568 : Int), (1360041547066457821544448 : Int)], [(37778931862957161709568 : Int), (1360041547066457821544448 : Int)]) = true := by
  unfold leaf2H5_3; decide +kernel
theorem hbx0 : leafBoxes br0.tr B2s = bx0 := by decide +kernel
theorem brok0 : brPass2H5Ms hlP ksP br0 bx0 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, hbx0,
    List.forall_iff_forall_mem.mp (leaf5M_of3 _ _ _ _ _ _ _ _ lf0_0)⟩
noncomputable def br1 : BrZ := HVRK.HR.ent trsP (1) (1) 1
noncomputable def bx1 : List BoxL := [([(37778931862957161709568 : Int), (1360041547066457821544448 : Int)], [(37778931862957161709568 : Int), (1360041547066457821544448 : Int)])]
theorem lf1_0 : leaf2H5_4 hlP (-604462909807314587353088) (1046960471077192669696698) (2) (1) (1) 1 ([(37778931862957161709568 : Int), (1360041547066457821544448 : Int)], [(37778931862957161709568 : Int), (1360041547066457821544448 : Int)]) = true := by
  unfold leaf2H5_4; decide +kernel
theorem hbx1 : leafBoxes br1.tr B2s = bx1 := by decide +kernel
theorem brok1 : brPass2H5Ms hlP ksP br1 bx1 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, hbx1,
    List.forall_iff_forall_mem.mp (leaf5M_of4 _ _ _ _ _ _ _ _ lf1_0)⟩
noncomputable def br2 : BrZ := HVRK.HR.ent trsP (1) (1) 2
noncomputable def bx2 : List BoxL := [([(37778931862957161709568 : Int), (1360041547066457821544448 : Int)], [(37778931862957161709568 : Int), (1360041547066457821544448 : Int)])]
theorem lf2_0 : leaf2H5_4 hlP (-604462909807314587353088) (-1046960471077192669696698) (2) (1) (1) 1 ([(37778931862957161709568 : Int), (1360041547066457821544448 : Int)], [(37778931862957161709568 : Int), (1360041547066457821544448 : Int)]) = true := by
  unfold leaf2H5_4; decide +kernel
theorem hbx2 : leafBoxes br2.tr B2s = bx2 := by decide +kernel
theorem brok2 : brPass2H5Ms hlP ksP br2 bx2 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, hbx2,
    List.forall_iff_forall_mem.mp (leaf5M_of4 _ _ _ _ _ _ _ _ lf2_0)⟩
noncomputable def br3 : BrZ := HVRK.HR.ent trsP (1) (-1) 0
noncomputable def bx3 : List BoxL := [([(37778931862957161709568 : Int), (1360041547066457821544448 : Int)], [(37778931862957161709568 : Int), (1360041547066457821544448 : Int)])]
theorem lf3_0 : leaf2H5_3 hlP (1208925819614629174706176) (0) (0) (1) (-1) 1 ([(37778931862957161709568 : Int), (1360041547066457821544448 : Int)], [(37778931862957161709568 : Int), (1360041547066457821544448 : Int)]) = true := by
  unfold leaf2H5_3; decide +kernel
theorem hbx3 : leafBoxes br3.tr B2s = bx3 := by decide +kernel
theorem brok3 : brPass2H5Ms hlP ksP br3 bx3 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, hbx3,
    List.forall_iff_forall_mem.mp (leaf5M_of3 _ _ _ _ _ _ _ _ lf3_0)⟩
noncomputable def br4 : BrZ := HVRK.HR.ent trsP (1) (-1) 1
noncomputable def bx4 : List BoxL := [([(37778931862957161709568 : Int), (1360041547066457821544448 : Int)], [(37778931862957161709568 : Int), (1360041547066457821544448 : Int)])]
theorem lf4_0 : leaf2H5_4 hlP (-604462909807314587353088) (1046960471077192669696698) (2) (1) (-1) 1 ([(37778931862957161709568 : Int), (1360041547066457821544448 : Int)], [(37778931862957161709568 : Int), (1360041547066457821544448 : Int)]) = true := by
  unfold leaf2H5_4; decide +kernel
theorem hbx4 : leafBoxes br4.tr B2s = bx4 := by decide +kernel
theorem brok4 : brPass2H5Ms hlP ksP br4 bx4 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, hbx4,
    List.forall_iff_forall_mem.mp (leaf5M_of4 _ _ _ _ _ _ _ _ lf4_0)⟩
noncomputable def br5 : BrZ := HVRK.HR.ent trsP (1) (-1) 2
noncomputable def bx5 : List BoxL := [([(37778931862957161709568 : Int), (1360041547066457821544448 : Int)], [(37778931862957161709568 : Int), (1360041547066457821544448 : Int)])]
theorem lf5_0 : leaf2H5_4 hlP (-604462909807314587353088) (-1046960471077192669696698) (2) (1) (-1) 1 ([(37778931862957161709568 : Int), (1360041547066457821544448 : Int)], [(37778931862957161709568 : Int), (1360041547066457821544448 : Int)]) = true := by
  unfold leaf2H5_4; decide +kernel
theorem hbx5 : leafBoxes br5.tr B2s = bx5 := by decide +kernel
theorem brok5 : brPass2H5Ms hlP ksP br5 bx5 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, hbx5,
    List.forall_iff_forall_mem.mp (leaf5M_of4 _ _ _ _ _ _ _ _ lf5_0)⟩
noncomputable def br6 : BrZ := HVRK.HR.ent trsP (-1) (1) 0
noncomputable def bx6 : List BoxL := [([(37778931862957161709568 : Int), (1360041547066457821544448 : Int)], [(37778931862957161709568 : Int), (1360041547066457821544448 : Int)])]
theorem lf6_0 : leaf2H5_4 hlP (1208925819614629174706176) (0) (0) (-1) (1) 1 ([(37778931862957161709568 : Int), (1360041547066457821544448 : Int)], [(37778931862957161709568 : Int), (1360041547066457821544448 : Int)]) = true := by
  unfold leaf2H5_4; decide +kernel
theorem hbx6 : leafBoxes br6.tr B2s = bx6 := by decide +kernel
theorem brok6 : brPass2H5Ms hlP ksP br6 bx6 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, hbx6,
    List.forall_iff_forall_mem.mp (leaf5M_of4 _ _ _ _ _ _ _ _ lf6_0)⟩
noncomputable def br7 : BrZ := HVRK.HR.ent trsP (-1) (1) 1
noncomputable def bx7 : List BoxL := [([(37778931862957161709568 : Int), (1360041547066457821544448 : Int)], [(37778931862957161709568 : Int), (1360041547066457821544448 : Int)])]
theorem lf7_0 : leaf2H5_3 hlP (-604462909807314587353088) (1046960471077192669696698) (2) (-1) (1) 1 ([(37778931862957161709568 : Int), (1360041547066457821544448 : Int)], [(37778931862957161709568 : Int), (1360041547066457821544448 : Int)]) = true := by
  unfold leaf2H5_3; decide +kernel
theorem hbx7 : leafBoxes br7.tr B2s = bx7 := by decide +kernel
theorem brok7 : brPass2H5Ms hlP ksP br7 bx7 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, hbx7,
    List.forall_iff_forall_mem.mp (leaf5M_of3 _ _ _ _ _ _ _ _ lf7_0)⟩
noncomputable def br8 : BrZ := HVRK.HR.ent trsP (-1) (1) 2
noncomputable def bx8 : List BoxL := [([(37778931862957161709568 : Int), (1360041547066457821544448 : Int)], [(37778931862957161709568 : Int), (1360041547066457821544448 : Int)])]
theorem lf8_0 : leaf2H5_3 hlP (-604462909807314587353088) (-1046960471077192669696698) (2) (-1) (1) 1 ([(37778931862957161709568 : Int), (1360041547066457821544448 : Int)], [(37778931862957161709568 : Int), (1360041547066457821544448 : Int)]) = true := by
  unfold leaf2H5_3; decide +kernel
theorem hbx8 : leafBoxes br8.tr B2s = bx8 := by decide +kernel
theorem brok8 : brPass2H5Ms hlP ksP br8 bx8 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, hbx8,
    List.forall_iff_forall_mem.mp (leaf5M_of3 _ _ _ _ _ _ _ _ lf8_0)⟩
noncomputable def br9 : BrZ := HVRK.HR.ent trsP (-1) (-1) 0
noncomputable def bx9 : List BoxL := [([(37778931862957161709568 : Int), (1360041547066457821544448 : Int)], [(37778931862957161709568 : Int), (1360041547066457821544448 : Int)])]
theorem lf9_0 : leaf2H5_4 hlP (1208925819614629174706176) (0) (0) (-1) (-1) 1 ([(37778931862957161709568 : Int), (1360041547066457821544448 : Int)], [(37778931862957161709568 : Int), (1360041547066457821544448 : Int)]) = true := by
  unfold leaf2H5_4; decide +kernel
theorem hbx9 : leafBoxes br9.tr B2s = bx9 := by decide +kernel
theorem brok9 : brPass2H5Ms hlP ksP br9 bx9 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, hbx9,
    List.forall_iff_forall_mem.mp (leaf5M_of4 _ _ _ _ _ _ _ _ lf9_0)⟩
noncomputable def br10 : BrZ := HVRK.HR.ent trsP (-1) (-1) 1
noncomputable def bx10 : List BoxL := [([(37778931862957161709568 : Int), (1360041547066457821544448 : Int)], [(37778931862957161709568 : Int), (1360041547066457821544448 : Int)])]
theorem lf10_0 : leaf2H5_3 hlP (-604462909807314587353088) (1046960471077192669696698) (2) (-1) (-1) 1 ([(37778931862957161709568 : Int), (1360041547066457821544448 : Int)], [(37778931862957161709568 : Int), (1360041547066457821544448 : Int)]) = true := by
  unfold leaf2H5_3; decide +kernel
theorem hbx10 : leafBoxes br10.tr B2s = bx10 := by decide +kernel
theorem brok10 : brPass2H5Ms hlP ksP br10 bx10 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, hbx10,
    List.forall_iff_forall_mem.mp (leaf5M_of3 _ _ _ _ _ _ _ _ lf10_0)⟩
noncomputable def br11 : BrZ := HVRK.HR.ent trsP (-1) (-1) 2
noncomputable def bx11 : List BoxL := [([(37778931862957161709568 : Int), (1360041547066457821544448 : Int)], [(37778931862957161709568 : Int), (1360041547066457821544448 : Int)])]
theorem lf11_0 : leaf2H5_3 hlP (-604462909807314587353088) (-1046960471077192669696698) (2) (-1) (-1) 1 ([(37778931862957161709568 : Int), (1360041547066457821544448 : Int)], [(37778931862957161709568 : Int), (1360041547066457821544448 : Int)]) = true := by
  unfold leaf2H5_3; decide +kernel
theorem hbx11 : leafBoxes br11.tr B2s = bx11 := by decide +kernel
theorem brok11 : brPass2H5Ms hlP ksP br11 bx11 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, hbx11,
    List.forall_iff_forall_mem.mp (leaf5M_of3 _ _ _ _ _ _ _ _ lf11_0)⟩

noncomputable def bsP : List BrZ := HVRK.HR.bsMono trsP
theorem bsOK : ∀ b ∈ bsP, ∃ bxs : List BoxL, brPass2H5Ms hlP ksP b bxs :=
  List.forall_iff_forall_mem.mp ⟨⟨bx0, brok0⟩, ⟨bx1, brok1⟩, ⟨bx2, brok2⟩, ⟨bx3, brok3⟩, ⟨bx4, brok4⟩, ⟨bx5, brok5⟩, ⟨bx6, brok6⟩, ⟨bx7, brok7⟩, ⟨bx8, brok8⟩, ⟨bx9, brok9⟩, ⟨bx10, brok10⟩, ⟨bx11, brok11⟩⟩
theorem recKill_0 : RG.RestBoxKillAll (HvCellBoxH5s false (dL recP_0 false false) bsP) :=
  restBoxKillAll_of_hvCellH5Ms JK2KG.R5gV1.rootProg HVRK.R5B.bridge_R5gV1 false (dL recP_0 false false) hlP ksP trC_0 cells_0 hcells_0 cellsOK_0 bsP bsOK

end HVRK.Prod.RBLOL260.G0

#print axioms HVRK.Prod.RBLOL260.G0.recKill_0

import CFEV.MetaV7
import CS1SZ.SizeLeafV3
import P1SZE.SizeJoinV2
import CFEM.WideV1
import SMJ.FastV1
import MixTMKitLok192V1
import MixTMCensusCH1KLP40n80W192p11_1

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-! OLTF376032874381.G0001 (p1cls2h1h1b, sz/size/mk_fresh_v1.py; owner p1cls2, input 3): 1 lift(s) closed by the leaf by sizes (CS1SZ.keS3) on fresh tight certificates inside the census tube, join P1SZE.kill_pieces_e. Standard axioms only. -/

open Lean Elab Term in
/-- the proof inside a census datum: last argument of the application `factData ..` -/
local elab (name := ckpS_OLTF376032874381_G0001) "ckproof% " n:ident : term => do
  let c ← realizeGlobalConstNoOverloadWithInfo n
  let some v := (← getConstInfo c).value? | throwError "ckproof: no value"
  return v.getAppArgs.back!


namespace OLTF376032874381.G0001.CH1KLP40n80W192p11_1_c34B
open MixTM5 MixTMC6 MixTMS MixTMKitsW192 MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.Chk MixHoTM.KG MixHoTM.KEval MixHoTM.DblKit MixHoTM.DblRestr MIXC T85BP1 MixFact MixSE C1PL CBL1.DeadNoDc HA1.GK DQ1bBK.DF DQ1bBK.DFU DQ1bBK.DFLt DQ1bBK.DFR DQ1bBK.PH1

noncomputable def wR : List ℕ := [2822400, 1105208310714741, 540942121777923, 28300682353378617, 40122564955502985, 111668719492437852]
noncomputable def wI : List ℕ := [3009216, 1106403149003733, 541310706455481, 28278959430863676, 40167743410333200, 111801765022875903]
theorem w_le : CFEM.Wide.wleB MixTMCertCH1KLP40n80W192p11_1.c34_rR MixTMCertCH1KLP40n80W192p11_1.c34_rI wR wI = true := by decide +kernel
theorem w_ok : checkE K12 K7 K8 K4 K12_lok K7_lok 3 6 MixHoTM.RowsFM1.prog MixHoTM.RowsFM1.out MixTMCertCH1KLP40n80W192p11_1.c34_pc MixTMCertCH1KLP40n80W192p11_1.c34_h wR wI MixTMCertCH1KLP40n80W192p11_1.c34_nw.1 MixTMCertCH1KLP40n80W192p11_1.c34_nw.2 = true := by first | fast_decide | decide +kernel

noncomputable def p0_pc : List ℤ := [9131802281451688928, 17728977197959855968, 9892156581519294464]
noncomputable def p0_h : List ℤ := [5707375682759456, 5540305194014000, 2251799813685248]
noncomputable def p0_x0 : List (ℤ × ℤ) := [(247595222281325152, (-9274133610339698688)), ((-1031433484204931968), 9073352749424474112), ((-18324590971988160512), (-2137943150310138368)), (31637879692636884992, 23878138655698640896), ((-8997944082605942784), (-158946836288581140480)), (63662190274420948992, 25811042744400605184)]
noncomputable def p0_y0 : List (List (ℤ × ℤ)) := [[((-961779104699383808), 9670846881080541184), ((-1378), (-4170)), (0, 0), ((-126), (-109)), (64, (-45)), ((-8), 1)], [((-29205456555404689408), 9105266895845588992), ((-3097742069863546880), 26863232905451143168), (197343920366026752, 144827946488561664), (291537707128061952, 308175517079568384), (1100824444659564544, 907139973868683264), (24870197106049024, 17564285936861184)], [(41023711218182914048, (-564824070990856192)), (27133484067465461760, (-17773403152859529216)), ((-94850607520677888), (-77143110194298880)), ((-137785574512656384), (-160965478649430016)), ((-526633084355870720), (-479835670454468608)), ((-11970572070158336), (-9378920084275200))], [((-867141086652424781824), 92750367688300167168), ((-346106697913003409408), 559273890225470832640), ((-62124201372320530432), (-38567419833917374464)), (3229138107429289984, 9799815196972154880), (14846749490324439040, 31357051277380943872), (365736600061083648, 643928984807014400)], [((-2852796176758585950208), 423445888413930094592), ((-1739582910066264637440), 1459053689277356441600), (7228866740162134016, 4580556645221793792), (49296964471150870528, (-70145041939923206144)), (40560966356470595584, 29013420252543844352), (909374181496324096, 553279748655022080)], [((-2652836353303335927808), 5824181138905091801088), (2118531545311913967616, 4712035225324457295872), (31736831389707796480, 4008476347243429888), (52868670819376562176, 16682916316524314624), (81513323668057358336, (-78728691723458838528)), (3955954875807825920, 426633051565457408)]]
noncomputable def p0_rR : List ℕ := [14957, 561469460331554, 275368608464275, 14388482344280585, 20354577428997187, 56459281144723908]
noncomputable def p0_rI : List ℕ := [16169, 561875908334168, 275494050505845, 14381103947733770, 20369943643238559, 56504532207481495]
noncomputable def p0_nw : List CT × List (List CT) := newton Ks 3 6 8 4 p0_pc p0_h p0_x0 p0_y0 MixHoTM.RowsFM1.prog MixHoTM.RowsFM1.out
noncomputable def p0_t : CBL1.DeadNoDc.DT := (.node 0 .leaf .leaf)
noncomputable def p0_a0 : P1SZE.LeafSZ := { path := [(0, false)], exL := [(Int.ofNat (nat_lit 1)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1)), (Int.ofNat (nat_lit 1)), (Int.ofNat (nat_lit 1)), (Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 0)), (Int.negSucc (nat_lit 2)), (Int.negSucc (nat_lit 1)), (Int.ofNat (nat_lit 3)), (Int.ofNat (nat_lit 3)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 2)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 2)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 3)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 2)), (Int.ofNat (nat_lit 1)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 3)), (Int.negSucc (nat_lit 8)), (Int.negSucc (nat_lit 5)), (Int.ofNat (nat_lit 3)), (Int.negSucc (nat_lit 8)), (Int.negSucc (nat_lit 8)), (Int.negSucc (nat_lit 17)), (Int.ofNat (nat_lit 3)), (Int.negSucc (nat_lit 17)), (Int.negSucc (nat_lit 14))], shs := [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], rows := [((nat_lit 0), (Int.ofNat (nat_lit 9128948593610309200)), (Int.ofNat (nat_lit 0)), (nat_lit 64), (nat_lit 2853687841380568), (nat_lit 0)), ((nat_lit 1), (Int.ofNat (nat_lit 17728977197959855968)), (Int.ofNat (nat_lit 0)), (nat_lit 64), (nat_lit 5540305194014840), (nat_lit 0)), ((nat_lit 2), (Int.ofNat (nat_lit 9892156581519294464)), (Int.ofNat (nat_lit 0)), (nat_lit 64), (nat_lit 2251799813686088), (nat_lit 0)), ((nat_lit 121), (Int.ofNat (nat_lit 2826616424317613021)), (Int.ofNat (nat_lit 51177621505831406)), (nat_lit 64), (nat_lit 40199104701460031), (nat_lit 50919266661569155)), ((nat_lit 134), (Int.negSucc (nat_lit 916537746458537)), (Int.negSucc (nat_lit 604146027924782)), (nat_lit 64), (nat_lit 136482628425581), (nat_lit 179423541432447))], c := 0, d := 0, g := 0, t1 := 0, ta := 0, ka := 0, kl := 0, ql := 0, qh := 0 }
noncomputable def p0_a1 : P1SZE.LeafSZ := { path := [(0, true)], exL := [(Int.ofNat (nat_lit 1)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1)), (Int.ofNat (nat_lit 1)), (Int.ofNat (nat_lit 1)), (Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 0)), (Int.negSucc (nat_lit 2)), (Int.negSucc (nat_lit 1)), (Int.ofNat (nat_lit 3)), (Int.ofNat (nat_lit 3)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 2)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 2)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 3)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 2)), (Int.ofNat (nat_lit 1)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 3)), (Int.negSucc (nat_lit 8)), (Int.negSucc (nat_lit 5)), (Int.ofNat (nat_lit 3)), (Int.negSucc (nat_lit 8)), (Int.negSucc (nat_lit 8)), (Int.negSucc (nat_lit 17)), (Int.ofNat (nat_lit 3)), (Int.negSucc (nat_lit 17)), (Int.negSucc (nat_lit 14))], shs := [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], rows := [((nat_lit 0), (Int.ofNat (nat_lit 9134655969293068656)), (Int.ofNat (nat_lit 0)), (nat_lit 64), (nat_lit 2853687841380568), (nat_lit 0)), ((nat_lit 1), (Int.ofNat (nat_lit 17728977197959855968)), (Int.ofNat (nat_lit 0)), (nat_lit 64), (nat_lit 5540305194014840), (nat_lit 0)), ((nat_lit 2), (Int.ofNat (nat_lit 9892156581519294464)), (Int.ofNat (nat_lit 0)), (nat_lit 64), (nat_lit 2251799813686088), (nat_lit 0)), ((nat_lit 121), (Int.ofNat (nat_lit 2842233159616002994)), (Int.ofNat (nat_lit 57996057295266933)), (nat_lit 64), (nat_lit 39540685759963978), (nat_lit 50998281123269601)), ((nat_lit 134), (Int.negSucc (nat_lit 926815750478137)), (Int.negSucc (nat_lit 665788195642530)), (nat_lit 64), (nat_lit 147680631639193), (nat_lit 183116977635592))], c := 0, d := 0, g := 0, t1 := 0, ta := 0, ka := 0, kl := 0, ql := 0, qh := 0 }
theorem p0_c0 : [p0_a0, p0_a1].all (fun y => CS1SZ.szChk3 K5 K5_lok (-DQ1bBK.DF.SCi) y (PHCR.castE9 K7 K5 (envB K12 K7 K8 p0_pc p0_h p0_rR p0_rI p0_nw.1 (P1SZE.LeafSZ.path y)))) = true := by first | fast_decide | decide +kernel
noncomputable def p0_L : List (List CS1SZ.keS3.L) := ([[p0_a0, p0_a1]] : List (List P1SZE.LeafSZ))
theorem p0_hc : checkE K12 K7 K8 K4 K12_lok K7_lok 3 6 MixHoTM.RowsFM1.prog MixHoTM.RowsFM1.out p0_pc p0_h p0_rR p0_rI p0_nw.1 p0_nw.2 = true := by first | fast_decide | decide +kernel
theorem p0_hpb : MixHoTM1h1.KInclK.parBk 3 [] MixTMCertCH1KLP40n80W192p11_1.c34_pc MixTMCertCH1KLP40n80W192p11_1.c34_h p0_pc p0_h = true := by first | fast_decide | decide +kernel
theorem p0_hct : MixHoTM.KrawInclChk.contB K12 K8 K8 6 MixTMCertCH1KLP40n80W192p11_1.c34_nw.1 p0_nw.1 [] p0_rR p0_rI wR wI = true := by first | fast_decide | decide +kernel
theorem p0_hv : (CBL1.DeadNoDc.leafPaths p0_t).all (fun p => ([[p0_a0, p0_a1]] : List (List P1SZE.LeafSZ)).flatten.any (fun x => decide (P1SZE.LeafSZ.path x = p))) = true := by first | fast_decide | decide +kernel
theorem p0_hl : ∀ x ∈ ([[p0_a0, p0_a1]] : List (List P1SZE.LeafSZ)), x.all (fun y => CS1SZ.szChk3 K5 K5_lok (-DQ1bBK.DF.SCi) y (PHCR.castE9 K7 K5 (envB K12 K7 K8 p0_pc p0_h p0_rR p0_rI p0_nw.1 (P1SZE.LeafSZ.path y)))) = true := by
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl
  exacts [p0_c0]
theorem p0_ok : SMK1.TJE.PartE CS1SZ.keS3 K12 K7 K8 K4 K5 K12_lok K7_lok K5_lok MixTMCertCH1KLP40n80W192p11_1.c34_pc MixTMCertCH1KLP40n80W192p11_1.c34_h wR wI MixTMCertCH1KLP40n80W192p11_1.c34_nw.1 (-DQ1bBK.DF.SCi) [] :=
  SMK1.TJE.partE_of CS1SZ.keS3 p0_pc p0_h p0_rR p0_rI p0_nw p0_t p0_L p0_hc rfl p0_hpb p0_hct p0_hv p0_hl

theorem hT : P2HB.KLS.SubT.All .leaf (fun path => SMK1.TJE.PartE CS1SZ.keS3 K12 K7 K8 K4 K5 K12_lok K7_lok K5_lok MixTMCertCH1KLP40n80W192p11_1.c34_pc MixTMCertCH1KLP40n80W192p11_1.c34_h wR wI MixTMCertCH1KLP40n80W192p11_1.c34_nw.1 (-DQ1bBK.DF.SCi) path) := p0_ok

/-- **no end over the whole certificate box** of MixTMCertCH1KLP40n80W192p11_1.c34_data (mix1_lit_CH1KLP40n80W192p11_1_c34), lift B, every label, every sign choice, no hypothesis: 1 piece(s) on fresh certificates, leaf by sizes -/
theorem kill : RG.RestBoxKillAll (DQ1bBK.DFR.CellDF MixTMCertCH1KLP40n80W192p11_1.c34_data true) :=
  P1SZE.kill_pieces_e CS1SZ.keS3 MixTMCertCH1KLP40n80W192p11_1.c34_data K12 K7 K8 K4 K5 K12_lok K7_lok K5_lok rfl rfl rfl rfl MixTMCertCH1KLP40n80W192p11_1.c34_pc MixTMCertCH1KLP40n80W192p11_1.c34_h wR wI MixTMCertCH1KLP40n80W192p11_1.c34_nw.1 MixTMCertCH1KLP40n80W192p11_1.c34_nw.2 w_ok (fun _ _ _ _ h => CFEM.Wide.inXOf_wide w_le h) true .leaf hT

end OLTF376032874381.G0001.CH1KLP40n80W192p11_1_c34B

#print axioms OLTF376032874381.G0001.CH1KLP40n80W192p11_1_c34B.kill

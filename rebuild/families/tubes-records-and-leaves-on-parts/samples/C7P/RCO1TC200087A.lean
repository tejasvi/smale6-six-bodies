import C7E.D_TCO1TB20008
import C7P.TCO1TC200087A_1
import C7P.TCO1TC200087A_2
import C7P.TCO1TC200087A_3
import C7P.TCO1TC200087A_4
import C7P.TCO1TC200087A_5
import C7P.TCO1TC200087A_6
import C7P.TCO1TC200087A_7
import C7P.TCO1TC200087A_8
import C7P.TCO1TC200087A_9
import C7P.TCO1TC200087A_10
import C7P.TCO1TC200087A_11
import C7P.TCO1TC200087A_12
import C7P.TCO1TC200087A_13
import C7P.TCO1TC200087A_14
import C7P.TCO1TC200087A_15
import C7P.TCO1TC200087A_16
import C7P.TCO1TC200087A_17
import C7P.TCO1TC200087A_18
import C7P.TCO1TC200087A_19
import C7P.TCO1TC200087A_20
import C7P.TCO1TC200087A_21
import C7P.TCO1TC200087A_22
import C7P.TCO1TC200087A_23
import C7P.TCO1TC200087A_24
import C7P.TCO1TC200087A_25
import C7P.TCO1TC200087A_26
import C7P.TCO1TC200087A_27
import C7P.TCO1TC200087A_28
import C7P.TCO1TC200087A_29
import C7P.TCO1TC200087A_30
import C7P.TCO1TC200087A_31
import C7P.TCO1TC200087A_32
import C7P.TCO1TC200087A_33
import C7P.TCO1TC200087A_34
import C7P.TCO1TC200087A_35
import C7P.TCO1TC200087A_36
import C7P.TCO1TC200087A_37
import C7P.TCO1TC200087A_38
import C7P.TCO1TC200087A_39
import C7P.TCO1TC200087A_40
import C7P.TCO1TC200087A_41
import C7P.TCO1TC200087A_42
import C7P.TCO1TC200087A_43
import C7P.TCO1TC200087A_44
import C7P.TCO1TC200087A_45
import C7P.TCO1TC200087A_46
import C7P.TCO1TC200087A_47
import C7P.TCO1TC200087A_48
import C7P.TCO1TC200087A_49
import C7P.TCO1TC200087A_50
import C7P.TCO1TC200087A_51
import C7P.TCO1TC200087A_52
import C7P.TCO1TC200087A_53
import C7P.TCO1TC200087A_54
import C7P.TCO1TC200087A_55
import C7P.TCO1TC200087A_56
import C7P.TCO1TC200087A_57
import C7P.TCO1TC200087A_58
import C7P.TCO1TC200087A_59
import C7P.TCO1TC200087A_60
import C7P.TCO1TC200087A_61
import C7P.TCO1TC200087A_62
import C7P.TCO1TC200087A_63
import C7P.TCO1TC200087A_64
import CON1S.KitV1

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-! # C7P.RCO1TC200087A (slimLean1, ad_gen_v1.py): 64 tubes on parts of the box of TCO1TC200087 as records -/

namespace C7P

open HE2EQ HE2EQ.TubeSub C1PL C1P2 HA1.GK HA1.GK.TM2 PK2 MixTMKitsW192

noncomputable def tCO1TC200087A_1 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_1.wd
  ts := C7P.TCO1TC200087A_1.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_1.tsY
  c0 := 306244774661193728
  h0 := 18014398509481984
  c1 := 2594073385365405696
  h1 := 288230376151711744
  c2 := 576460752303423488
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_1.cenSt
  radN := C7P.TCO1TC200087A_1.radN
  rinN := C7P.TCO1TC200087A_1.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_1.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_1.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_2 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_2.wd
  ts := C7P.TCO1TC200087A_2.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_2.tsY
  c0 := 306244774661193728
  h0 := 18014398509481984
  c1 := 3170534137668829184
  h1 := 288230376151711744
  c2 := 576460752303423488
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_2.cenSt
  radN := C7P.TCO1TC200087A_2.radN
  rinN := C7P.TCO1TC200087A_2.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_2.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_2.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_3 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_3.wd
  ts := C7P.TCO1TC200087A_3.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_3.tsY
  c0 := 342273571680157696
  h0 := 18014398509481984
  c1 := 2594073385365405696
  h1 := 288230376151711744
  c2 := 576460752303423488
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_3.cenSt
  radN := C7P.TCO1TC200087A_3.radN
  rinN := C7P.TCO1TC200087A_3.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_3.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_3.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_4 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_4.wd
  ts := C7P.TCO1TC200087A_4.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_4.tsY
  c0 := 342273571680157696
  h0 := 18014398509481984
  c1 := 3170534137668829184
  h1 := 288230376151711744
  c2 := 576460752303423488
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_4.cenSt
  radN := C7P.TCO1TC200087A_4.radN
  rinN := C7P.TCO1TC200087A_4.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_4.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_4.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_5 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_5.wd
  ts := C7P.TCO1TC200087A_5.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_5.tsY
  c0 := 306244774661193728
  h0 := 18014398509481984
  c1 := 2594073385365405696
  h1 := 288230376151711744
  c2 := 1729382256910270464
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_5.cenSt
  radN := C7P.TCO1TC200087A_5.radN
  rinN := C7P.TCO1TC200087A_5.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_5.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_5.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_6 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_6.wd
  ts := C7P.TCO1TC200087A_6.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_6.tsY
  c0 := 306244774661193728
  h0 := 18014398509481984
  c1 := 3170534137668829184
  h1 := 288230376151711744
  c2 := 1729382256910270464
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_6.cenSt
  radN := C7P.TCO1TC200087A_6.radN
  rinN := C7P.TCO1TC200087A_6.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_6.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_6.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_7 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_7.wd
  ts := C7P.TCO1TC200087A_7.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_7.tsY
  c0 := 342273571680157696
  h0 := 18014398509481984
  c1 := 2594073385365405696
  h1 := 288230376151711744
  c2 := 1729382256910270464
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_7.cenSt
  radN := C7P.TCO1TC200087A_7.radN
  rinN := C7P.TCO1TC200087A_7.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_7.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_7.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_8 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_8.wd
  ts := C7P.TCO1TC200087A_8.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_8.tsY
  c0 := 342273571680157696
  h0 := 18014398509481984
  c1 := 3170534137668829184
  h1 := 288230376151711744
  c2 := 1729382256910270464
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_8.cenSt
  radN := C7P.TCO1TC200087A_8.radN
  rinN := C7P.TCO1TC200087A_8.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_8.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_8.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_9 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_9.wd
  ts := C7P.TCO1TC200087A_9.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_9.tsY
  c0 := 297237575406452736
  h0 := 9007199254740992
  c1 := 4035225266123964416
  h1 := 576460752303423488
  c2 := 576460752303423488
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_9.cenSt
  radN := C7P.TCO1TC200087A_9.radN
  rinN := C7P.TCO1TC200087A_9.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_9.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_9.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_10 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_10.wd
  ts := C7P.TCO1TC200087A_10.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_10.tsY
  c0 := 315251973915934720
  h0 := 9007199254740992
  c1 := 4035225266123964416
  h1 := 576460752303423488
  c2 := 576460752303423488
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_10.cenSt
  radN := C7P.TCO1TC200087A_10.radN
  rinN := C7P.TCO1TC200087A_10.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_10.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_10.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_11 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_11.wd
  ts := C7P.TCO1TC200087A_11.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_11.tsY
  c0 := 297237575406452736
  h0 := 9007199254740992
  c1 := 4035225266123964416
  h1 := 576460752303423488
  c2 := 1729382256910270464
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_11.cenSt
  radN := C7P.TCO1TC200087A_11.radN
  rinN := C7P.TCO1TC200087A_11.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_11.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_11.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_12 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_12.wd
  ts := C7P.TCO1TC200087A_12.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_12.tsY
  c0 := 315251973915934720
  h0 := 9007199254740992
  c1 := 4035225266123964416
  h1 := 576460752303423488
  c2 := 1729382256910270464
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_12.cenSt
  radN := C7P.TCO1TC200087A_12.radN
  rinN := C7P.TCO1TC200087A_12.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_12.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_12.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_13 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_13.wd
  ts := C7P.TCO1TC200087A_13.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_13.tsY
  c0 := 333266372425416704
  h0 := 9007199254740992
  c1 := 4035225266123964416
  h1 := 576460752303423488
  c2 := 576460752303423488
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_13.cenSt
  radN := C7P.TCO1TC200087A_13.radN
  rinN := C7P.TCO1TC200087A_13.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_13.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_13.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_14 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_14.wd
  ts := C7P.TCO1TC200087A_14.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_14.tsY
  c0 := 351280770934898688
  h0 := 9007199254740992
  c1 := 4035225266123964416
  h1 := 576460752303423488
  c2 := 576460752303423488
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_14.cenSt
  radN := C7P.TCO1TC200087A_14.radN
  rinN := C7P.TCO1TC200087A_14.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_14.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_14.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_15 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_15.wd
  ts := C7P.TCO1TC200087A_15.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_15.tsY
  c0 := 333266372425416704
  h0 := 9007199254740992
  c1 := 4035225266123964416
  h1 := 576460752303423488
  c2 := 1729382256910270464
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_15.cenSt
  radN := C7P.TCO1TC200087A_15.radN
  rinN := C7P.TCO1TC200087A_15.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_15.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_15.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_16 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_16.wd
  ts := C7P.TCO1TC200087A_16.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_16.tsY
  c0 := 351280770934898688
  h0 := 9007199254740992
  c1 := 4035225266123964416
  h1 := 576460752303423488
  c2 := 1729382256910270464
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_16.cenSt
  radN := C7P.TCO1TC200087A_16.radN
  rinN := C7P.TCO1TC200087A_16.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_16.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_16.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_17 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_17.wd
  ts := C7P.TCO1TC200087A_17.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_17.tsY
  c0 := 306244774661193728
  h0 := 18014398509481984
  c1 := 2594073385365405696
  h1 := 288230376151711744
  c2 := 2882303761517117440
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_17.cenSt
  radN := C7P.TCO1TC200087A_17.radN
  rinN := C7P.TCO1TC200087A_17.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_17.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_17.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_18 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_18.wd
  ts := C7P.TCO1TC200087A_18.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_18.tsY
  c0 := 306244774661193728
  h0 := 18014398509481984
  c1 := 3170534137668829184
  h1 := 288230376151711744
  c2 := 2882303761517117440
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_18.cenSt
  radN := C7P.TCO1TC200087A_18.radN
  rinN := C7P.TCO1TC200087A_18.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_18.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_18.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_19 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_19.wd
  ts := C7P.TCO1TC200087A_19.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_19.tsY
  c0 := 297237575406452736
  h0 := 9007199254740992
  c1 := 2882303761517117440
  h1 := 576460752303423488
  c2 := 4035225266123964416
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_19.cenSt
  radN := C7P.TCO1TC200087A_19.radN
  rinN := C7P.TCO1TC200087A_19.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_19.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_19.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_20 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_20.wd
  ts := C7P.TCO1TC200087A_20.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_20.tsY
  c0 := 315251973915934720
  h0 := 9007199254740992
  c1 := 2882303761517117440
  h1 := 576460752303423488
  c2 := 4035225266123964416
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_20.cenSt
  radN := C7P.TCO1TC200087A_20.radN
  rinN := C7P.TCO1TC200087A_20.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_20.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_20.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_21 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_21.wd
  ts := C7P.TCO1TC200087A_21.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_21.tsY
  c0 := 297237575406452736
  h0 := 9007199254740992
  c1 := 4035225266123964416
  h1 := 576460752303423488
  c2 := 2882303761517117440
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_21.cenSt
  radN := C7P.TCO1TC200087A_21.radN
  rinN := C7P.TCO1TC200087A_21.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_21.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_21.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_22 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_22.wd
  ts := C7P.TCO1TC200087A_22.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_22.tsY
  c0 := 315251973915934720
  h0 := 9007199254740992
  c1 := 4035225266123964416
  h1 := 576460752303423488
  c2 := 2882303761517117440
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_22.cenSt
  radN := C7P.TCO1TC200087A_22.radN
  rinN := C7P.TCO1TC200087A_22.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_22.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_22.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_23 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_23.wd
  ts := C7P.TCO1TC200087A_23.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_23.tsY
  c0 := 297237575406452736
  h0 := 9007199254740992
  c1 := 4035225266123964416
  h1 := 576460752303423488
  c2 := 4035225266123964416
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_23.cenSt
  radN := C7P.TCO1TC200087A_23.radN
  rinN := C7P.TCO1TC200087A_23.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_23.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_23.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_24 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_24.wd
  ts := C7P.TCO1TC200087A_24.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_24.tsY
  c0 := 315251973915934720
  h0 := 9007199254740992
  c1 := 4035225266123964416
  h1 := 576460752303423488
  c2 := 4035225266123964416
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_24.cenSt
  radN := C7P.TCO1TC200087A_24.radN
  rinN := C7P.TCO1TC200087A_24.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_24.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_24.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_25 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_25.wd
  ts := C7P.TCO1TC200087A_25.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_25.tsY
  c0 := 342273571680157696
  h0 := 18014398509481984
  c1 := 2594073385365405696
  h1 := 288230376151711744
  c2 := 2882303761517117440
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_25.cenSt
  radN := C7P.TCO1TC200087A_25.radN
  rinN := C7P.TCO1TC200087A_25.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_25.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_25.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_26 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_26.wd
  ts := C7P.TCO1TC200087A_26.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_26.tsY
  c0 := 342273571680157696
  h0 := 18014398509481984
  c1 := 3170534137668829184
  h1 := 288230376151711744
  c2 := 2882303761517117440
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_26.cenSt
  radN := C7P.TCO1TC200087A_26.radN
  rinN := C7P.TCO1TC200087A_26.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_26.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_26.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_27 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_27.wd
  ts := C7P.TCO1TC200087A_27.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_27.tsY
  c0 := 333266372425416704
  h0 := 9007199254740992
  c1 := 2882303761517117440
  h1 := 576460752303423488
  c2 := 4035225266123964416
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_27.cenSt
  radN := C7P.TCO1TC200087A_27.radN
  rinN := C7P.TCO1TC200087A_27.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_27.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_27.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_28 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_28.wd
  ts := C7P.TCO1TC200087A_28.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_28.tsY
  c0 := 351280770934898688
  h0 := 9007199254740992
  c1 := 2882303761517117440
  h1 := 576460752303423488
  c2 := 4035225266123964416
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_28.cenSt
  radN := C7P.TCO1TC200087A_28.radN
  rinN := C7P.TCO1TC200087A_28.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_28.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_28.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_29 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_29.wd
  ts := C7P.TCO1TC200087A_29.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_29.tsY
  c0 := 333266372425416704
  h0 := 9007199254740992
  c1 := 4035225266123964416
  h1 := 576460752303423488
  c2 := 2882303761517117440
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_29.cenSt
  radN := C7P.TCO1TC200087A_29.radN
  rinN := C7P.TCO1TC200087A_29.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_29.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_29.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_30 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_30.wd
  ts := C7P.TCO1TC200087A_30.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_30.tsY
  c0 := 351280770934898688
  h0 := 9007199254740992
  c1 := 4035225266123964416
  h1 := 576460752303423488
  c2 := 2882303761517117440
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_30.cenSt
  radN := C7P.TCO1TC200087A_30.radN
  rinN := C7P.TCO1TC200087A_30.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_30.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_30.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_31 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_31.wd
  ts := C7P.TCO1TC200087A_31.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_31.tsY
  c0 := 333266372425416704
  h0 := 9007199254740992
  c1 := 4035225266123964416
  h1 := 576460752303423488
  c2 := 4035225266123964416
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_31.cenSt
  radN := C7P.TCO1TC200087A_31.radN
  rinN := C7P.TCO1TC200087A_31.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_31.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_31.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_32 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_32.wd
  ts := C7P.TCO1TC200087A_32.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_32.tsY
  c0 := 351280770934898688
  h0 := 9007199254740992
  c1 := 4035225266123964416
  h1 := 576460752303423488
  c2 := 4035225266123964416
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_32.cenSt
  radN := C7P.TCO1TC200087A_32.radN
  rinN := C7P.TCO1TC200087A_32.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_32.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_32.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_33 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_33.wd
  ts := C7P.TCO1TC200087A_33.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_33.tsY
  c0 := 378302368699121664
  h0 := 18014398509481984
  c1 := 2594073385365405696
  h1 := 288230376151711744
  c2 := 576460752303423488
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_33.cenSt
  radN := C7P.TCO1TC200087A_33.radN
  rinN := C7P.TCO1TC200087A_33.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_33.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_33.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_34 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_34.wd
  ts := C7P.TCO1TC200087A_34.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_34.tsY
  c0 := 378302368699121664
  h0 := 18014398509481984
  c1 := 3170534137668829184
  h1 := 288230376151711744
  c2 := 576460752303423488
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_34.cenSt
  radN := C7P.TCO1TC200087A_34.radN
  rinN := C7P.TCO1TC200087A_34.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_34.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_34.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_35 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_35.wd
  ts := C7P.TCO1TC200087A_35.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_35.tsY
  c0 := 414331165718085632
  h0 := 18014398509481984
  c1 := 2594073385365405696
  h1 := 288230376151711744
  c2 := 576460752303423488
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_35.cenSt
  radN := C7P.TCO1TC200087A_35.radN
  rinN := C7P.TCO1TC200087A_35.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_35.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_35.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_36 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_36.wd
  ts := C7P.TCO1TC200087A_36.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_36.tsY
  c0 := 414331165718085632
  h0 := 18014398509481984
  c1 := 3170534137668829184
  h1 := 288230376151711744
  c2 := 576460752303423488
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_36.cenSt
  radN := C7P.TCO1TC200087A_36.radN
  rinN := C7P.TCO1TC200087A_36.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_36.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_36.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_37 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_37.wd
  ts := C7P.TCO1TC200087A_37.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_37.tsY
  c0 := 378302368699121664
  h0 := 18014398509481984
  c1 := 2594073385365405696
  h1 := 288230376151711744
  c2 := 1729382256910270464
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_37.cenSt
  radN := C7P.TCO1TC200087A_37.radN
  rinN := C7P.TCO1TC200087A_37.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_37.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_37.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_38 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_38.wd
  ts := C7P.TCO1TC200087A_38.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_38.tsY
  c0 := 378302368699121664
  h0 := 18014398509481984
  c1 := 3170534137668829184
  h1 := 288230376151711744
  c2 := 1729382256910270464
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_38.cenSt
  radN := C7P.TCO1TC200087A_38.radN
  rinN := C7P.TCO1TC200087A_38.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_38.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_38.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_39 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_39.wd
  ts := C7P.TCO1TC200087A_39.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_39.tsY
  c0 := 414331165718085632
  h0 := 18014398509481984
  c1 := 2594073385365405696
  h1 := 288230376151711744
  c2 := 1729382256910270464
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_39.cenSt
  radN := C7P.TCO1TC200087A_39.radN
  rinN := C7P.TCO1TC200087A_39.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_39.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_39.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_40 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_40.wd
  ts := C7P.TCO1TC200087A_40.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_40.tsY
  c0 := 414331165718085632
  h0 := 18014398509481984
  c1 := 3170534137668829184
  h1 := 288230376151711744
  c2 := 1729382256910270464
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_40.cenSt
  radN := C7P.TCO1TC200087A_40.radN
  rinN := C7P.TCO1TC200087A_40.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_40.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_40.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_41 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_41.wd
  ts := C7P.TCO1TC200087A_41.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_41.tsY
  c0 := 369295169444380672
  h0 := 9007199254740992
  c1 := 4035225266123964416
  h1 := 576460752303423488
  c2 := 576460752303423488
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_41.cenSt
  radN := C7P.TCO1TC200087A_41.radN
  rinN := C7P.TCO1TC200087A_41.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_41.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_41.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_42 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_42.wd
  ts := C7P.TCO1TC200087A_42.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_42.tsY
  c0 := 387309567953862656
  h0 := 9007199254740992
  c1 := 4035225266123964416
  h1 := 576460752303423488
  c2 := 576460752303423488
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_42.cenSt
  radN := C7P.TCO1TC200087A_42.radN
  rinN := C7P.TCO1TC200087A_42.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_42.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_42.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_43 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_43.wd
  ts := C7P.TCO1TC200087A_43.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_43.tsY
  c0 := 378302368699121664
  h0 := 18014398509481984
  c1 := 3746994889972252672
  h1 := 288230376151711744
  c2 := 1729382256910270464
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_43.cenSt
  radN := C7P.TCO1TC200087A_43.radN
  rinN := C7P.TCO1TC200087A_43.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_43.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_43.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_44 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_44.wd
  ts := C7P.TCO1TC200087A_44.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_44.tsY
  c0 := 378302368699121664
  h0 := 18014398509481984
  c1 := 4323455642275676160
  h1 := 288230376151711744
  c2 := 1729382256910270464
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_44.cenSt
  radN := C7P.TCO1TC200087A_44.radN
  rinN := C7P.TCO1TC200087A_44.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_44.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_44.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_45 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_45.wd
  ts := C7P.TCO1TC200087A_45.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_45.tsY
  c0 := 414331165718085632
  h0 := 18014398509481984
  c1 := 3746994889972252672
  h1 := 288230376151711744
  c2 := 576460752303423488
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_45.cenSt
  radN := C7P.TCO1TC200087A_45.radN
  rinN := C7P.TCO1TC200087A_45.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_45.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_45.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_46 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_46.wd
  ts := C7P.TCO1TC200087A_46.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_46.tsY
  c0 := 414331165718085632
  h0 := 18014398509481984
  c1 := 4323455642275676160
  h1 := 288230376151711744
  c2 := 576460752303423488
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_46.cenSt
  radN := C7P.TCO1TC200087A_46.radN
  rinN := C7P.TCO1TC200087A_46.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_46.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_46.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_47 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_47.wd
  ts := C7P.TCO1TC200087A_47.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_47.tsY
  c0 := 414331165718085632
  h0 := 18014398509481984
  c1 := 3746994889972252672
  h1 := 288230376151711744
  c2 := 1729382256910270464
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_47.cenSt
  radN := C7P.TCO1TC200087A_47.radN
  rinN := C7P.TCO1TC200087A_47.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_47.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_47.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_48 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_48.wd
  ts := C7P.TCO1TC200087A_48.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_48.tsY
  c0 := 414331165718085632
  h0 := 18014398509481984
  c1 := 4323455642275676160
  h1 := 288230376151711744
  c2 := 1729382256910270464
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_48.cenSt
  radN := C7P.TCO1TC200087A_48.radN
  rinN := C7P.TCO1TC200087A_48.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_48.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_48.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_49 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_49.wd
  ts := C7P.TCO1TC200087A_49.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_49.tsY
  c0 := 378302368699121664
  h0 := 18014398509481984
  c1 := 2594073385365405696
  h1 := 288230376151711744
  c2 := 2882303761517117440
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_49.cenSt
  radN := C7P.TCO1TC200087A_49.radN
  rinN := C7P.TCO1TC200087A_49.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_49.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_49.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_50 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_50.wd
  ts := C7P.TCO1TC200087A_50.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_50.tsY
  c0 := 378302368699121664
  h0 := 18014398509481984
  c1 := 3170534137668829184
  h1 := 288230376151711744
  c2 := 2882303761517117440
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_50.cenSt
  radN := C7P.TCO1TC200087A_50.radN
  rinN := C7P.TCO1TC200087A_50.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_50.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_50.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_51 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_51.wd
  ts := C7P.TCO1TC200087A_51.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_51.tsY
  c0 := 378302368699121664
  h0 := 18014398509481984
  c1 := 2594073385365405696
  h1 := 288230376151711744
  c2 := 4035225266123964416
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_51.cenSt
  radN := C7P.TCO1TC200087A_51.radN
  rinN := C7P.TCO1TC200087A_51.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_51.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_51.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_52 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_52.wd
  ts := C7P.TCO1TC200087A_52.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_52.tsY
  c0 := 378302368699121664
  h0 := 18014398509481984
  c1 := 3170534137668829184
  h1 := 288230376151711744
  c2 := 4035225266123964416
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_52.cenSt
  radN := C7P.TCO1TC200087A_52.radN
  rinN := C7P.TCO1TC200087A_52.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_52.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_52.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_53 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_53.wd
  ts := C7P.TCO1TC200087A_53.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_53.tsY
  c0 := 414331165718085632
  h0 := 18014398509481984
  c1 := 2594073385365405696
  h1 := 288230376151711744
  c2 := 2882303761517117440
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_53.cenSt
  radN := C7P.TCO1TC200087A_53.radN
  rinN := C7P.TCO1TC200087A_53.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_53.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_53.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_54 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_54.wd
  ts := C7P.TCO1TC200087A_54.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_54.tsY
  c0 := 414331165718085632
  h0 := 18014398509481984
  c1 := 3170534137668829184
  h1 := 288230376151711744
  c2 := 2882303761517117440
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_54.cenSt
  radN := C7P.TCO1TC200087A_54.radN
  rinN := C7P.TCO1TC200087A_54.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_54.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_54.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_55 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_55.wd
  ts := C7P.TCO1TC200087A_55.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_55.tsY
  c0 := 414331165718085632
  h0 := 18014398509481984
  c1 := 2594073385365405696
  h1 := 288230376151711744
  c2 := 4035225266123964416
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_55.cenSt
  radN := C7P.TCO1TC200087A_55.radN
  rinN := C7P.TCO1TC200087A_55.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_55.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_55.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_56 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_56.wd
  ts := C7P.TCO1TC200087A_56.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_56.tsY
  c0 := 414331165718085632
  h0 := 18014398509481984
  c1 := 3170534137668829184
  h1 := 288230376151711744
  c2 := 4035225266123964416
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_56.cenSt
  radN := C7P.TCO1TC200087A_56.radN
  rinN := C7P.TCO1TC200087A_56.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_56.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_56.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_57 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_57.wd
  ts := C7P.TCO1TC200087A_57.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_57.tsY
  c0 := 378302368699121664
  h0 := 18014398509481984
  c1 := 3746994889972252672
  h1 := 288230376151711744
  c2 := 2882303761517117440
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_57.cenSt
  radN := C7P.TCO1TC200087A_57.radN
  rinN := C7P.TCO1TC200087A_57.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_57.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_57.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_58 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_58.wd
  ts := C7P.TCO1TC200087A_58.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_58.tsY
  c0 := 378302368699121664
  h0 := 18014398509481984
  c1 := 4323455642275676160
  h1 := 288230376151711744
  c2 := 2882303761517117440
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_58.cenSt
  radN := C7P.TCO1TC200087A_58.radN
  rinN := C7P.TCO1TC200087A_58.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_58.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_58.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_59 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_59.wd
  ts := C7P.TCO1TC200087A_59.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_59.tsY
  c0 := 369295169444380672
  h0 := 9007199254740992
  c1 := 4035225266123964416
  h1 := 576460752303423488
  c2 := 4035225266123964416
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_59.cenSt
  radN := C7P.TCO1TC200087A_59.radN
  rinN := C7P.TCO1TC200087A_59.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_59.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_59.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_60 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_60.wd
  ts := C7P.TCO1TC200087A_60.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_60.tsY
  c0 := 387309567953862656
  h0 := 9007199254740992
  c1 := 4035225266123964416
  h1 := 576460752303423488
  c2 := 4035225266123964416
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_60.cenSt
  radN := C7P.TCO1TC200087A_60.radN
  rinN := C7P.TCO1TC200087A_60.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_60.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_60.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_61 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_61.wd
  ts := C7P.TCO1TC200087A_61.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_61.tsY
  c0 := 414331165718085632
  h0 := 18014398509481984
  c1 := 3746994889972252672
  h1 := 288230376151711744
  c2 := 2882303761517117440
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_61.cenSt
  radN := C7P.TCO1TC200087A_61.radN
  rinN := C7P.TCO1TC200087A_61.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_61.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_61.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_62 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_62.wd
  ts := C7P.TCO1TC200087A_62.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_62.tsY
  c0 := 414331165718085632
  h0 := 18014398509481984
  c1 := 4323455642275676160
  h1 := 288230376151711744
  c2 := 2882303761517117440
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_62.cenSt
  radN := C7P.TCO1TC200087A_62.radN
  rinN := C7P.TCO1TC200087A_62.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_62.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_62.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_63 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_63.wd
  ts := C7P.TCO1TC200087A_63.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_63.tsY
  c0 := 414331165718085632
  h0 := 18014398509481984
  c1 := 3746994889972252672
  h1 := 288230376151711744
  c2 := 4035225266123964416
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_63.cenSt
  radN := C7P.TCO1TC200087A_63.radN
  rinN := C7P.TCO1TC200087A_63.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_63.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_63.loc
  C := C7E.chCO1T

noncomputable def tCO1TC200087A_64 : TubeD .mix1 .T 0 7 where
  K := K12
  hK := K12_lok
  hS := rfl
  wd := C7P.TCO1TC200087A_64.wd
  ts := C7P.TCO1TC200087A_64.ts6
  hts := CON1S.hts_K12_10
  tsY := C7P.TCO1TC200087A_64.tsY
  c0 := 414331165718085632
  h0 := 18014398509481984
  c1 := 4323455642275676160
  h1 := 288230376151711744
  c2 := 4035225266123964416
  h2 := 576460752303423488
  cenSt := C7P.TCO1TC200087A_64.cenSt
  radN := C7P.TCO1TC200087A_64.radN
  rinN := C7P.TCO1TC200087A_64.rinN
  body := PK2.ChCO1TV1.body
  outB := PK2.ChCO1TV1.outB
  tube := fun q => by
    obtain ⟨y, h1, h2, -, -⟩ := C7P.TCO1TC200087A_64.tube q
    exact ⟨y, h1, h2⟩
  loc := C7P.TCO1TC200087A_64.loc
  C := C7E.chCO1T

end C7P

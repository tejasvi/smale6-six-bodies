import MmDisc1.TileAuxV2M
import MmDisc1.TileSV1M
import MMU_tm27p13_1_5053_S0
import MMU_tm27p13_1_5053_S1
import MMU_tm27p13_1_5053_P0
import MMU_tm27p13_1_5053_H0

set_option autoImplicit false
set_option maxRecDepth 100000

/-! Root-following tiles (mmDisc1 mmd_planwrite_v2 0578577c2f9444cd), F3 box -27+13, root 1: for every node `TILE_ok : MmDisc1.B1.TileSOK ..`, `TB : MmGroup1.TileB` and `TB_ok : TB.OKW`. -/

/-! node 200004: cell m1c 165423260, m2c 409699580, hq 335577, T in [1056561954, 1060853710] over 2^30; classes  -/

namespace MMU.tm27p13_1_5053.n200004

open PTMGb1 PTMF3Leaf

noncomputable section

noncomputable def BOXT : List D3PTM.NP2.TubeF := []

noncomputable def BOX : D3PTM.NP2.NPBox where
  ly0 := LAY6
  ly1 := LAY6
  m1c := 165423260
  m2c := 409699580
  hq := 335577
  acr := 0
  aci := 0
  raq := 1
  P0 := [PM1, PM2, PM3, PA, PB]
  P1 := [PM1, PM2, PM3, PA, PB]
  sb0 := SB
  sb1 := SB
  tubes := BOXT
  oreg := []
  drops := []

noncomputable def XK : List MmDisc1.B1.KX := []

/-- the tile in the form that a chain of cells uses -/
noncomputable def TB : MmGroup1.TileB := MmDisc1.B1.ofS BOX TILEH XK

theorem TUBES_ok : MmGroup1.TubesW D3PTM.NP2.CTF3 BOX where
  DF0 := MmDisc1.B1.DF6
  DF1 := MmDisc1.B1.DF6
  sc0 := rfl
  sc1 := rfl
  grp := by decide +kernel
  clen := by decide +kernel
  tube := fun i hi => absurd hi (Nat.not_lt_zero i)
  nz := by decide +kernel
  kill := fun i hi => absurd hi (Nat.not_lt_zero i)

theorem PINS_ok : MmGroup1.PinsA BOX where
  ly := rfl
  P := rfl
  len := rfl
  pm1 := by decide +kernel
  pm2 := by decide +kernel
  pm3 := by decide +kernel
  sbok := by decide +kernel
  pbev := by decide +kernel
  pb := by decide +kernel

theorem TILE_ok : MmDisc1.B1.TileSOK BOX BOXH TILEH XR XI (nat_lit 6682000790259103744) (nat_lit 5109963) XK where
  tubes := TUBES_ok
  pins := PINS_ok
  root := TILEH_ok
  ly := rfl
  lyh := rfl
  m1 := rfl
  m2 := rfl
  hq := rfl
  rel := by decide +kernel
  pa := rfl
  X := fun i hi => absurd hi (Nat.not_lt_zero i)

theorem TB_ok : TB.OKW := MmDisc1.B1.okW_of_S TILE_ok

/-- the tubes of the cell with a sharp residual -/
noncomputable def SINGS3 : List MmDisc1.B1.SingT := [W20, W21, W22, W23]

theorem SINGS3_ok : ∀ q ∈ SINGS3, ∃ cx yx, MmDisc1.B1.SingOK6 [PM1, PM2, PM3, PA, PB] PINSH TILEH.kl TILEH.kh q cx yx :=
  List.forall_mem_cons.mpr ⟨⟨_, _, W20_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W21_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W22_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W23_ok⟩, List.forall_mem_nil _⟩⟩⟩⟩

end

end MMU.tm27p13_1_5053.n200004

/-! node 1: cell m1c 165423260, m2c 409699580, hq 335577, T in [1056561954, 1065162626] over 2^30; classes  -/

namespace MMU.tm27p13_1_5053.n1

open PTMGb1 PTMF3Leaf

noncomputable section

noncomputable def BOXT : List D3PTM.NP2.TubeF := []

noncomputable def BOX : D3PTM.NP2.NPBox where
  ly0 := LAY6
  ly1 := LAY6
  m1c := 165423260
  m2c := 409699580
  hq := 335577
  acr := 0
  aci := 0
  raq := 1
  P0 := [PM1, PM2, PM3, PA, PB]
  P1 := [PM1, PM2, PM3, PA, PB]
  sb0 := SB
  sb1 := SB
  tubes := BOXT
  oreg := []
  drops := []

noncomputable def XK : List MmDisc1.B1.KX := []

/-- the tile in the form that a chain of cells uses -/
noncomputable def TB : MmGroup1.TileB := MmDisc1.B1.ofS BOX TILEH XK

theorem TUBES_ok : MmGroup1.TubesW D3PTM.NP2.CTF3 BOX where
  DF0 := MmDisc1.B1.DF6
  DF1 := MmDisc1.B1.DF6
  sc0 := rfl
  sc1 := rfl
  grp := by decide +kernel
  clen := by decide +kernel
  tube := fun i hi => absurd hi (Nat.not_lt_zero i)
  nz := by decide +kernel
  kill := fun i hi => absurd hi (Nat.not_lt_zero i)

theorem PINS_ok : MmGroup1.PinsA BOX where
  ly := rfl
  P := rfl
  len := rfl
  pm1 := by decide +kernel
  pm2 := by decide +kernel
  pm3 := by decide +kernel
  sbok := by decide +kernel
  pbev := by decide +kernel
  pb := by decide +kernel

theorem TILE_ok : MmDisc1.B1.TileSOK BOX BOXH TILEH XR XI (nat_lit 6682000790419787776) (nat_lit 5120014) XK where
  tubes := TUBES_ok
  pins := PINS_ok
  root := TILEH_ok
  ly := rfl
  lyh := rfl
  m1 := rfl
  m2 := rfl
  hq := rfl
  rel := by decide +kernel
  pa := rfl
  X := fun i hi => absurd hi (Nat.not_lt_zero i)

theorem TB_ok : TB.OKW := MmDisc1.B1.okW_of_S TILE_ok

/-- the tubes of the cell with a sharp residual -/
noncomputable def SINGS3 : List MmDisc1.B1.SingT := [W50, W51, W52, W53, W66, W67, W68, W69]

theorem SINGS3_ok : ∀ q ∈ SINGS3, ∃ cx yx, MmDisc1.B1.SingOK6 [PM1, PM2, PM3, PA, PB] PINSH TILEH.kl TILEH.kh q cx yx :=
  List.forall_mem_cons.mpr ⟨⟨_, _, W50_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W51_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W52_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W53_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W66_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W67_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W68_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W69_ok⟩, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩

end

end MMU.tm27p13_1_5053.n1

/-! node 2: cell m1c 165423260, m2c 410370732, hq 335577, T in [1056561954, 1065162626] over 2^30; classes  -/

namespace MMU.tm27p13_1_5053.n2

open PTMGb1 PTMF3Leaf

noncomputable section

noncomputable def BOXT : List D3PTM.NP2.TubeF := []

noncomputable def BOX : D3PTM.NP2.NPBox where
  ly0 := LAY6
  ly1 := LAY6
  m1c := 165423260
  m2c := 410370732
  hq := 335577
  acr := 0
  aci := 0
  raq := 1
  P0 := [PM1, PM2, PM3, PA, PB]
  P1 := [PM1, PM2, PM3, PA, PB]
  sb0 := SB
  sb1 := SB
  tubes := BOXT
  oreg := []
  drops := []

noncomputable def XK : List MmDisc1.B1.KX := []

/-- the tile in the form that a chain of cells uses -/
noncomputable def TB : MmGroup1.TileB := MmDisc1.B1.ofS BOX TILEH XK

theorem TUBES_ok : MmGroup1.TubesW D3PTM.NP2.CTF3 BOX where
  DF0 := MmDisc1.B1.DF6
  DF1 := MmDisc1.B1.DF6
  sc0 := rfl
  sc1 := rfl
  grp := by decide +kernel
  clen := by decide +kernel
  tube := fun i hi => absurd hi (Nat.not_lt_zero i)
  nz := by decide +kernel
  kill := fun i hi => absurd hi (Nat.not_lt_zero i)

theorem PINS_ok : MmGroup1.PinsA BOX where
  ly := rfl
  P := rfl
  len := rfl
  pm1 := by decide +kernel
  pm2 := by decide +kernel
  pm3 := by decide +kernel
  sbok := by decide +kernel
  pbev := by decide +kernel
  pb := by decide +kernel

theorem TILE_ok : MmDisc1.B1.TileSOK BOX BOXH TILEH XR XI (nat_lit 6658721516164884480) (nat_lit 5118409) XK where
  tubes := TUBES_ok
  pins := PINS_ok
  root := TILEH_ok
  ly := rfl
  lyh := rfl
  m1 := rfl
  m2 := rfl
  hq := rfl
  rel := by decide +kernel
  pa := rfl
  X := fun i hi => absurd hi (Nat.not_lt_zero i)

theorem TB_ok : TB.OKW := MmDisc1.B1.okW_of_S TILE_ok

/-- the tubes of the cell with a sharp residual -/
noncomputable def SINGS3 : List MmDisc1.B1.SingT := [W20, W21, W22, W23, W50, W51, W52, W53, W66, W67, W68, W69]

theorem SINGS3_ok : ∀ q ∈ SINGS3, ∃ cx yx, MmDisc1.B1.SingOK6 [PM1, PM2, PM3, PA, PB] PINSH TILEH.kl TILEH.kh q cx yx :=
  List.forall_mem_cons.mpr ⟨⟨_, _, W20_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W21_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W22_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W23_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W50_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W51_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W52_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W53_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W66_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W67_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W68_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W69_ok⟩, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end

end MMU.tm27p13_1_5053.n2

/-! node 0: cell m1c 165758836, m2c 410035156, hq 671153, T in [1056561954, 1065162626] over 2^30; classes  -/

namespace MMU.tm27p13_1_5053.n0

open PTMGb1 PTMF3Leaf

noncomputable section

noncomputable def BOXT : List D3PTM.NP2.TubeF := []

noncomputable def BOX : D3PTM.NP2.NPBox where
  ly0 := LAY6
  ly1 := LAY6
  m1c := 165758836
  m2c := 410035156
  hq := 671153
  acr := 0
  aci := 0
  raq := 1
  P0 := [PM1, PM2, PM3, PA, PB]
  P1 := [PM1, PM2, PM3, PA, PB]
  sb0 := SB
  sb1 := SB
  tubes := BOXT
  oreg := []
  drops := []

noncomputable def XK : List MmDisc1.B1.KX := []

/-- the tile in the form that a chain of cells uses -/
noncomputable def TB : MmGroup1.TileB := MmDisc1.B1.ofS BOX TILEH XK

theorem TUBES_ok : MmGroup1.TubesW D3PTM.NP2.CTF3 BOX where
  DF0 := MmDisc1.B1.DF6
  DF1 := MmDisc1.B1.DF6
  sc0 := rfl
  sc1 := rfl
  grp := by decide +kernel
  clen := by decide +kernel
  tube := fun i hi => absurd hi (Nat.not_lt_zero i)
  nz := by decide +kernel
  kill := fun i hi => absurd hi (Nat.not_lt_zero i)

theorem PINS_ok : MmGroup1.PinsA BOX where
  ly := rfl
  P := rfl
  len := rfl
  pm1 := by decide +kernel
  pm2 := by decide +kernel
  pm3 := by decide +kernel
  sbok := by decide +kernel
  pbev := by decide +kernel
  pb := by decide +kernel

theorem TILE_ok : MmDisc1.B1.TileSOK BOX BOXH TILEH XR XI (nat_lit 6682001055672444928) (nat_lit 5133362) XK where
  tubes := TUBES_ok
  pins := PINS_ok
  root := TILEH_ok
  ly := rfl
  lyh := rfl
  m1 := rfl
  m2 := rfl
  hq := rfl
  rel := by decide +kernel
  pa := rfl
  X := fun i hi => absurd hi (Nat.not_lt_zero i)

theorem TB_ok : TB.OKW := MmDisc1.B1.okW_of_S TILE_ok

/-- the class tubes of the cell with the division-free kill -/
noncomputable def SINGS : List MmDisc1.B1.SingT := [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W24, W25, W26, W27, W30, W31, W32, W35, W36, W37, W38, W39, W80, W81, W82, W83, W84, W85, W86, W87, W90, W91, W94, W95, W96, W97, W98, W99, W100, W101, W102, W103, W104, W105, W114, W115]

theorem SINGS_ok : ∀ q ∈ SINGS, MmDisc1.B1.SingOK2 LAY6 [PM1, PM2, PM3, PA, PB] TILEH.kl TILEH.kh q :=
  List.forall_mem_cons.mpr ⟨W0_ok, List.forall_mem_cons.mpr ⟨W1_ok, List.forall_mem_cons.mpr ⟨W2_ok, List.forall_mem_cons.mpr ⟨W3_ok, List.forall_mem_cons.mpr ⟨W4_ok, List.forall_mem_cons.mpr ⟨W5_ok, List.forall_mem_cons.mpr ⟨W6_ok, List.forall_mem_cons.mpr ⟨W7_ok, List.forall_mem_cons.mpr ⟨W8_ok, List.forall_mem_cons.mpr ⟨W9_ok, List.forall_mem_cons.mpr ⟨W10_ok, List.forall_mem_cons.mpr ⟨W11_ok, List.forall_mem_cons.mpr ⟨W12_ok, List.forall_mem_cons.mpr ⟨W13_ok, List.forall_mem_cons.mpr ⟨W14_ok, List.forall_mem_cons.mpr ⟨W15_ok, List.forall_mem_cons.mpr ⟨W16_ok, List.forall_mem_cons.mpr ⟨W17_ok, List.forall_mem_cons.mpr ⟨W18_ok, List.forall_mem_cons.mpr ⟨W19_ok, List.forall_mem_cons.mpr ⟨W24_ok, List.forall_mem_cons.mpr ⟨W25_ok, List.forall_mem_cons.mpr ⟨W26_ok, List.forall_mem_cons.mpr ⟨W27_ok, List.forall_mem_cons.mpr ⟨W30_ok, List.forall_mem_cons.mpr ⟨W31_ok, List.forall_mem_cons.mpr ⟨W32_ok, List.forall_mem_cons.mpr ⟨W35_ok, List.forall_mem_cons.mpr ⟨W36_ok, List.forall_mem_cons.mpr ⟨W37_ok, List.forall_mem_cons.mpr ⟨W38_ok, List.forall_mem_cons.mpr ⟨W39_ok, List.forall_mem_cons.mpr ⟨W80_ok, List.forall_mem_cons.mpr ⟨W81_ok, List.forall_mem_cons.mpr ⟨W82_ok, List.forall_mem_cons.mpr ⟨W83_ok, List.forall_mem_cons.mpr ⟨W84_ok, List.forall_mem_cons.mpr ⟨W85_ok, List.forall_mem_cons.mpr ⟨W86_ok, List.forall_mem_cons.mpr ⟨W87_ok, List.forall_mem_cons.mpr ⟨W90_ok, List.forall_mem_cons.mpr ⟨W91_ok, List.forall_mem_cons.mpr ⟨W94_ok, List.forall_mem_cons.mpr ⟨W95_ok, List.forall_mem_cons.mpr ⟨W96_ok, List.forall_mem_cons.mpr ⟨W97_ok, List.forall_mem_cons.mpr ⟨W98_ok, List.forall_mem_cons.mpr ⟨W99_ok, List.forall_mem_cons.mpr ⟨W100_ok, List.forall_mem_cons.mpr ⟨W101_ok, List.forall_mem_cons.mpr ⟨W102_ok, List.forall_mem_cons.mpr ⟨W103_ok, List.forall_mem_cons.mpr ⟨W104_ok, List.forall_mem_cons.mpr ⟨W105_ok, List.forall_mem_cons.mpr ⟨W114_ok, List.forall_mem_cons.mpr ⟨W115_ok, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- the tubes of the cell with a sharp residual -/
noncomputable def SINGS3 : List MmDisc1.B1.SingT := [W28, W29, W33, W34, W40, W41, W42, W43, W44, W45, W46, W47, W48, W49, W54, W55, W56, W57, W58, W59, W60, W61, W62, W63, W64, W65, W70, W71, W72, W73, W74, W75, W76, W77, W78, W79, W88, W89, W92, W93, W106, W107, W108, W109, W110, W111, W112, W113, W116, W117, W118, W119]

theorem SINGS3_ok : ∀ q ∈ SINGS3, ∃ cx yx, MmDisc1.B1.SingOK6 [PM1, PM2, PM3, PA, PB] PINSH TILEH.kl TILEH.kh q cx yx :=
  List.forall_mem_cons.mpr ⟨⟨_, _, W28_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W29_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W33_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W34_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W40_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W41_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W42_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W43_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W44_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W45_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W46_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W47_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W48_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W49_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W54_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W55_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W56_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W57_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W58_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W59_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W60_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W61_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W62_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W63_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W64_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W65_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W70_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W71_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W72_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W73_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W74_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W75_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W76_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W77_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W78_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W79_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W88_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W89_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W92_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W93_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W106_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W107_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W108_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W109_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W110_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W111_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W112_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W113_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W116_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W117_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W118_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W119_ok⟩, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end

end MMU.tm27p13_1_5053.n0

/-! node 3: cell m1c 166094412, m2c 409699580, hq 335577, T in [1056561954, 1065162626] over 2^30; classes  -/

namespace MMU.tm27p13_1_5053.n3

open PTMGb1 PTMF3Leaf

noncomputable section

noncomputable def BOXT : List D3PTM.NP2.TubeF := []

noncomputable def BOX : D3PTM.NP2.NPBox where
  ly0 := LAY6
  ly1 := LAY6
  m1c := 166094412
  m2c := 409699580
  hq := 335577
  acr := 0
  aci := 0
  raq := 1
  P0 := [PM1, PM2, PM3, PA, PB]
  P1 := [PM1, PM2, PM3, PA, PB]
  sb0 := SB
  sb1 := SB
  tubes := BOXT
  oreg := []
  drops := []

noncomputable def XK : List MmDisc1.B1.KX := []

/-- the tile in the form that a chain of cells uses -/
noncomputable def TB : MmGroup1.TileB := MmDisc1.B1.ofS BOX TILEH XK

theorem TUBES_ok : MmGroup1.TubesW D3PTM.NP2.CTF3 BOX where
  DF0 := MmDisc1.B1.DF6
  DF1 := MmDisc1.B1.DF6
  sc0 := rfl
  sc1 := rfl
  grp := by decide +kernel
  clen := by decide +kernel
  tube := fun i hi => absurd hi (Nat.not_lt_zero i)
  nz := by decide +kernel
  kill := fun i hi => absurd hi (Nat.not_lt_zero i)

theorem PINS_ok : MmGroup1.PinsA BOX where
  ly := rfl
  P := rfl
  len := rfl
  pm1 := by decide +kernel
  pm2 := by decide +kernel
  pm3 := by decide +kernel
  sbok := by decide +kernel
  pbev := by decide +kernel
  pb := by decide +kernel

theorem TILE_ok : MmDisc1.B1.TileSOK BOX BOXH TILEH XR XI (nat_lit 6631137617359030272) (nat_lit 5102710) XK where
  tubes := TUBES_ok
  pins := PINS_ok
  root := TILEH_ok
  ly := rfl
  lyh := rfl
  m1 := rfl
  m2 := rfl
  hq := rfl
  rel := by decide +kernel
  pa := rfl
  X := fun i hi => absurd hi (Nat.not_lt_zero i)

theorem TB_ok : TB.OKW := MmDisc1.B1.okW_of_S TILE_ok

/-- the tubes of the cell with a sharp residual -/
noncomputable def SINGS3 : List MmDisc1.B1.SingT := [W20, W21, W22, W23, W50, W51, W52, W53, W66, W67, W68, W69]

theorem SINGS3_ok : ∀ q ∈ SINGS3, ∃ cx yx, MmDisc1.B1.SingOK6 [PM1, PM2, PM3, PA, PB] PINSH TILEH.kl TILEH.kh q cx yx :=
  List.forall_mem_cons.mpr ⟨⟨_, _, W20_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W21_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W22_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W23_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W50_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W51_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W52_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W53_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W66_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W67_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W68_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W69_ok⟩, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end

end MMU.tm27p13_1_5053.n3

/-! node 4: cell m1c 166094412, m2c 410370732, hq 335577, T in [1056561954, 1065162626] over 2^30; classes  -/

namespace MMU.tm27p13_1_5053.n4

open PTMGb1 PTMF3Leaf

noncomputable section

noncomputable def BOXT : List D3PTM.NP2.TubeF := []

noncomputable def BOX : D3PTM.NP2.NPBox where
  ly0 := LAY6
  ly1 := LAY6
  m1c := 166094412
  m2c := 410370732
  hq := 335577
  acr := 0
  aci := 0
  raq := 1
  P0 := [PM1, PM2, PM3, PA, PB]
  P1 := [PM1, PM2, PM3, PA, PB]
  sb0 := SB
  sb1 := SB
  tubes := BOXT
  oreg := []
  drops := []

noncomputable def XK : List MmDisc1.B1.KX := []

/-- the tile in the form that a chain of cells uses -/
noncomputable def TB : MmGroup1.TileB := MmDisc1.B1.ofS BOX TILEH XK

theorem TUBES_ok : MmGroup1.TubesW D3PTM.NP2.CTF3 BOX where
  DF0 := MmDisc1.B1.DF6
  DF1 := MmDisc1.B1.DF6
  sc0 := rfl
  sc1 := rfl
  grp := by decide +kernel
  clen := by decide +kernel
  tube := fun i hi => absurd hi (Nat.not_lt_zero i)
  nz := by decide +kernel
  kill := fun i hi => absurd hi (Nat.not_lt_zero i)

theorem PINS_ok : MmGroup1.PinsA BOX where
  ly := rfl
  P := rfl
  len := rfl
  pm1 := by decide +kernel
  pm2 := by decide +kernel
  pm3 := by decide +kernel
  sbok := by decide +kernel
  pbev := by decide +kernel
  pb := by decide +kernel

theorem TILE_ok : MmDisc1.B1.TileSOK BOX BOXH TILEH XR XI (nat_lit 6608111738791278592) (nat_lit 5096602) XK where
  tubes := TUBES_ok
  pins := PINS_ok
  root := TILEH_ok
  ly := rfl
  lyh := rfl
  m1 := rfl
  m2 := rfl
  hq := rfl
  rel := by decide +kernel
  pa := rfl
  X := fun i hi => absurd hi (Nat.not_lt_zero i)

theorem TB_ok : TB.OKW := MmDisc1.B1.okW_of_S TILE_ok

/-- the tubes of the cell with a sharp residual -/
noncomputable def SINGS3 : List MmDisc1.B1.SingT := [W20, W21, W22, W23, W50, W51, W52, W53, W66, W67, W68, W69]

theorem SINGS3_ok : ∀ q ∈ SINGS3, ∃ cx yx, MmDisc1.B1.SingOK6 [PM1, PM2, PM3, PA, PB] PINSH TILEH.kl TILEH.kh q cx yx :=
  List.forall_mem_cons.mpr ⟨⟨_, _, W20_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W21_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W22_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W23_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W50_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W51_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W52_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W53_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W66_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W67_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W68_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W69_ok⟩, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end

end MMU.tm27p13_1_5053.n4

/-! node 400004: cell m1c 165423260, m2c 409699580, hq 335577, T in [1060853710, 1065162626] over 2^30; classes  -/

namespace MMU.tm27p13_1_5053.n400004

open PTMGb1 PTMF3Leaf

noncomputable section

noncomputable def BOXT : List D3PTM.NP2.TubeF := []

noncomputable def BOX : D3PTM.NP2.NPBox where
  ly0 := LAY6
  ly1 := LAY6
  m1c := 165423260
  m2c := 409699580
  hq := 335577
  acr := 0
  aci := 0
  raq := 1
  P0 := [PM1, PM2, PM3, PA, PB]
  P1 := [PM1, PM2, PM3, PA, PB]
  sb0 := SB
  sb1 := SB
  tubes := BOXT
  oreg := []
  drops := []

noncomputable def XK : List MmDisc1.B1.KX := []

/-- the tile in the form that a chain of cells uses -/
noncomputable def TB : MmGroup1.TileB := MmDisc1.B1.ofS BOX TILEH XK

theorem TUBES_ok : MmGroup1.TubesW D3PTM.NP2.CTF3 BOX where
  DF0 := MmDisc1.B1.DF6
  DF1 := MmDisc1.B1.DF6
  sc0 := rfl
  sc1 := rfl
  grp := by decide +kernel
  clen := by decide +kernel
  tube := fun i hi => absurd hi (Nat.not_lt_zero i)
  nz := by decide +kernel
  kill := fun i hi => absurd hi (Nat.not_lt_zero i)

theorem PINS_ok : MmGroup1.PinsA BOX where
  ly := rfl
  P := rfl
  len := rfl
  pm1 := by decide +kernel
  pm2 := by decide +kernel
  pm3 := by decide +kernel
  sbok := by decide +kernel
  pbev := by decide +kernel
  pb := by decide +kernel

theorem TILE_ok : MmDisc1.B1.TileSOK BOX BOXH TILEH XR XI (nat_lit 6677128109321838592) (nat_lit 5110903) XK where
  tubes := TUBES_ok
  pins := PINS_ok
  root := TILEH_ok
  ly := rfl
  lyh := rfl
  m1 := rfl
  m2 := rfl
  hq := rfl
  rel := by decide +kernel
  pa := rfl
  X := fun i hi => absurd hi (Nat.not_lt_zero i)

theorem TB_ok : TB.OKW := MmDisc1.B1.okW_of_S TILE_ok

/-- the tubes of the cell with a sharp residual -/
noncomputable def SINGS3 : List MmDisc1.B1.SingT := [W20, W21, W22, W23]

theorem SINGS3_ok : ∀ q ∈ SINGS3, ∃ cx yx, MmDisc1.B1.SingOK6 [PM1, PM2, PM3, PA, PB] PINSH TILEH.kl TILEH.kh q cx yx :=
  List.forall_mem_cons.mpr ⟨⟨_, _, W20_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W21_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W22_ok⟩, List.forall_mem_cons.mpr ⟨⟨_, _, W23_ok⟩, List.forall_mem_nil _⟩⟩⟩⟩

end

end MMU.tm27p13_1_5053.n400004

#print axioms MMU.tm27p13_1_5053.n200004.TB_ok
#print axioms MMU.tm27p13_1_5053.n200004.SINGS3_ok
#print axioms MMU.tm27p13_1_5053.n1.TB_ok
#print axioms MMU.tm27p13_1_5053.n1.SINGS3_ok
#print axioms MMU.tm27p13_1_5053.n2.TB_ok
#print axioms MMU.tm27p13_1_5053.n2.SINGS3_ok
#print axioms MMU.tm27p13_1_5053.n0.TB_ok
#print axioms MMU.tm27p13_1_5053.n0.SINGS_ok
#print axioms MMU.tm27p13_1_5053.n0.SINGS3_ok
#print axioms MMU.tm27p13_1_5053.n3.TB_ok
#print axioms MMU.tm27p13_1_5053.n3.SINGS3_ok
#print axioms MMU.tm27p13_1_5053.n4.TB_ok
#print axioms MMU.tm27p13_1_5053.n4.SINGS3_ok
#print axioms MMU.tm27p13_1_5053.n400004.TB_ok
#print axioms MMU.tm27p13_1_5053.n400004.SINGS3_ok

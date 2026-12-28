# From the two pages PART_A.md and STRIP.md to the Lean names (input 32)

* Every section of both pages has a Lean theorem. Every line marked [H] in STRIP.md was compared with the Lean text (tables 1 and 2).
* 14 numbers or forms differ between page and Lean. No difference touches the last theorem (table 3).
* Two reasons used by the Lean proof are not on the pages (table 4).
* Nothing marked [N] or NUMBERS is used in Lean. The numbers that only the page has were computed again and hold (table 5).
* Table 6a says what the last theorem states. Tables 6b to 6d say what the 262 boxes do.

How to read the tables: `PartA3: Core.EY 166` means line 166 of texts/PartA3.lean. "Same" means: same formula and same numbers. D1 to D14 are the rows of table 3.

How "same" was checked: by reading, line by line. For the formulas of sections 1, 2, 4, 5, 7, 8 and 9 also by a program: page formulas typed from the page, Lean definitions read out of the texts, exact rational numbers at 20 random points. All 10 groups agree. Each of 10 planted sign or factor errors was found.

| namespace | what |
|---|---|
| P32A | PART_A.md |
| P32S | STRIP.md sections 0 to 7 |
| P32L | sections 4, 8, 9, 10: classes, linear layer, rows of the linearised equations, T4 |
| P32T | the tests of the boxes, the meaning of a passed box, 262 data modules |
| P32N | section 10: second order and T4 near the curve H = 0 |
| P32F | goals, case trees, last theorem |
| GK, PTM | tiles for any system |

## 1. PART_A.md

| Page | Lean (file: name line) | In one line | Numbers |
|---|---|---|---|
| Statement | PartA7: `partA_inner` 204, `partA` 218, `partA_caseOnF` 230 | With `Q k l = (A l - A k)(B l - B k)`: `.617^2 Q01 <= Q12`, `Q13 <= .7^2 Q01`, `lam < P01^3 <= 1.002 lam`, `.998 m1 <= m0 <= 1.003 m1`, `m2, m3 <= m0/1000`, mean of A between A0 and A1 | same, except e: D1 |
| Sharper numbers | PartA7: `Hyp.main` 73<br>PartA4: `Red.final` 283 | `x/e >= .6175`, `y/e <= .7`, `y/x <= 1.1241`, `e^3 >= 624/625`, `m1/m0` in `[.9975, 1.0011]`, `m2/m0 <= .00075`, `m3/m0 <= .00082` | `.6175` and `.9975` same, others D2 |
| True range | - | Seen in numbers. Not in Lean, not used | - |
| Units and letters | PartA1: `Del` 19, `al` 59, `det3` 16<br>PartA3: `Core` 24<br>PartA6: `Hyp.core` 117 | All letters of the page and all equations between the letters, `alpha_k = -Del_k/Del_1`. Lean takes m0 = 1, the page M = 1. Only ratios of masses occur | same |
| 0, weights | PartA1: `bary` 83 | `alpha_0, alpha_2, alpha_3 > 0`, sum 1, `alpha0 g01 = alpha2 g12 + alpha3 g13`, also for B | same |
| 0, Dziobek | PartA3: `Core.E1` 107, `Core.X1` 110, `Core.Y1` 113, `Core.prod12` 162, `Core.prod13` 163 | `E, X, Y > 1`, `(E-1)(1+Z) = (1+V)(Y-1) = (1-W)(X-1)` | same |
| 0, masses | PartA1: `mass_ratio` 116<br>PartA7: `Hyp.mass_div` 175<br>PartA3: `Core.mass1_X` 151, `Core.zeta_X` 121, `Core.zeta_Z` 128, `Core.eta_Y` 136, `Core.eta_Z` 143 | The three mass ratios, both forms of zeta and of eta | same |
| 0, triangle | PartA3: `tri` 14, `Core.tri_v` 101, `Core.tri_w` 102, `Core.tri_y` 103 | `e+x <= v`, `e+y <= w`, `x+z <= y` | same |
| 1 | PartA3: `Core.EY` 166, `Core.YX` 177, `Core.xy` 178, `Core.ye` 179, `Core.e1` 180<br>PartA7: `Hyp.order` 162 | `E < Y < X`, so `x < y < e < 1` | same |
| 2 | PartA5: `red_ele` 51<br>PartA2: `Red.ele` 30 | `eta <= F(s-r)/F(1+r)`: the bound of the page at e = 1, where the bound is largest | same |
| 3 | PartA3: `Core.zeta_eta` 191, `Core.N1_ge` 248, `Core.N1_pos` 262<br>PartA7: `centred` 19 | `zeta <= eta`, `A1c >= m0 g01 (1-eta) > 0` | same |
| 4 | PartA6: `T1_first` 17, `T1_second` 40<br>PartA5: `beta_pow` 10, `Core.light` 143, `red_p1` 109<br>PartA2: `Red.p1le` 38, `Red.p2le` 39, `Red.p3le` 40, `Red.mu2` 32, `Red.mu3` 33 | The bounds of p1, p2, p3 against p0, `m2/m0 <= zeta/r`, `m3/m0 <= eta/s` | same |
| 5 | PartA2: `cube_ratio` 48, `sq_ratio` 57, `p3_le_k` 68, `m3_le_k` 100 | `eta s^(-3/2) <= k(r) = F(1-r)/F(1+r)` | same |
| 6 | PartA2: `Red.zr` 130 | `zeta <= r^3` | same |
| 7 | PartA3: `Core.al_lower` 204<br>PartA5: `red_mu1` 68<br>PartA2: `Red.mu1` 31<br>PartA7: `Hyp.al_between` 137 | `alpha0/(1-alpha0) >= r`, `m1/m0 <= M(r)` | same |
| 8, first cut | PartA2: `Red.cutA` 140<br>PartA0: `poly_u` 12, `poly_M` 21, `poly_cut1` 30 | `r > 11/25` | `.44` same, way D3 |
| 9, second cut | PartA4: `Red.t_a` 91, `Red.t_b` 116, `Red.q_c` 122, `Red.t_c` 125, `Red.r_c` 131, `Red.t_d` 208, `Red.q_d` 214, `Red.final` 283, `round` 13, `tnew` 50, `eta_cube` 71<br>PartA5: `red_third` 28, `red_zle` 41 | Three rounds as on the page, end `r >= .6175` | end same, rounds D4 |
| 10 | PartA3: `Core.al_upper` 217<br>PartA5: `red_hs` 93, `red_q` 119<br>PartA4: `Red.s_e` 223<br>PartA0: `poly_s7` 66 | `s <= .7`, `m1/m0 <= 1.0011` | D5 |
| not on the page | PartA8: `hyp_of_main` 265 | The premises of the case in the text of `CaseOnF` give `Hyp`, the hypothesis of all theorems of part A | - |
| not on the page | PartA8: `Core.box` 120, `Hyp.box` 187, `Hyp.meanB` 215, `partA_box` 245 | `d12/d01 <= .635`, `d13/d01 >= .681`, alpha0 in `[.3817, 7/17]`, mean of B between B0 and B1. Not used by the last theorem | - |

Only the first two inequalities of T1 are used, on the page and in Lean (`Hyp.red`, PartA7).

## 2. STRIP.md

First column: line of STRIP.md.

### Before section 0

| Line | Lean (file: name line) | In one line | Numbers |
|---|---|---|---|
| 5 | PartA7: `partA_inner` 204<br>StripHyp: `strip_of_rows` 45 | Part A enters here | same |
| 6 | Input32: `input32` 12<br>L32PartA: `caseOnF_true_any` 75 | `X = True` is proved. Every other X follows | same |

### 0. Normal form

| Line | Lean (file: name line) | In one line | Numbers |
|---|---|---|---|
| 10, 11 | StripDefs: `Rel` 57<br>StripHyp: `strip_of_rows` 45 | `A2 = A1 + (A1-A0) a2` and so on, `P12 = P01 x12`, `P02 = -P01 x02`, `lam = L P01^3`, `m0 = R m1`, `m2 = l2 m1`, `m3 = l3 m1` | same |
| 12 (N1) | StripNorm: `Norm.q12` 24, `Norm.q13` 25, `Norm.q02` 26, `Norm.q03` 27, `Norm.q23` 28 | `x_kl^2 (a_k-a_l)(b_k-b_l) = 1` | same |
| 12 (N2) | StripHyp: `rows_norm` 13<br>StripNorm: `Norm.rA1` 29, `Norm.rA2` 30, `Norm.rB2` 31, `Norm.rA3` 32, `Norm.rB3` 33 | Rows of the bodies 2 and 3 in both coordinates, row of body 1 in A. The other rows are not needed | same |
| 13 (N3) | StripNorm: `Norm.L0` 34, `Norm.L1` 35, `Norm.R0` 36, `Norm.R1` 37, `Norm.l2le` 40, `Norm.l3le` 41, `Norm.h12` 42, `Norm.h13` 43 | Sizes of L, R, l2, l3, a2 b2, a3 b3 | same |
| 14 (N4) | StripNorm: `Norm.sgn` 44<br>StripHyp: `strip_of_rows` step `D2` 150, `strip_of_rows` step `D3` 153 | `Del2 = g g' (b3-a3)`, `Del3 = g g' (a2-b2)`, both signs equal | same |

### 1. Letters

| Line | Lean (file: name line) | In one line | Numbers |
|---|---|---|---|
| 17 to 19 | StripNorm: `letters` 78 | `-1 < S < 1`, `S /= 0`, `u, v > 0`, `a2 = t-u(1+S)`, `b2 = t-u(1-S)`, `a3 = t+v(1+S)`, `b3 = t+v(1-S)` | same |
| 20 | StripNorm: `slope` 47 | `(1+T^2) S = 2T`, `(1+T^2) c = 1-T^2`, `S^2+c^2 = 1`, `-1 < T < 1`, `c > 0` | same |
| 21 | StripDefs: `Pos.q12` 17, `Pos.q13` 18, `Pos.q02` 19, `Pos.q03` 20<br>StripNorm: `strip_of_norm` step `ex` 192 | `x12^2 ((t-u)^2 - (u S)^2) = 1` and so on, `x23 (u+v) c = 1` | same |

### 2. Equations

| Line | Lean (file: name line) | In one line | Numbers |
|---|---|---|---|
| 24, 25 | StripDefs: `Pos.E1` 15, `Pos.E2` 16<br>StripNorm: `strip_of_norm` step `E1` 203, `strip_of_norm` step `E2` 206 | (E1) and (E2) out of the rows, by the combinations of line 24 | same |
| 26 (M2), (M3) | StripNorm: `strip_of_norm` step `M3` 209, `strip_of_norm` step `M2` 212<br>LinRows: `fM3` 198, `fM2` 201 | The two light masses times `x23^3 + L` | same |
| 26 (E3) | StripNorm: `Norm.rA1` 29 | No separate statement. Row 1 goes straight into `Strip.hL` | D6 |
| 27, 28 | LinDefs: `Pt.om` 32, `Pt.ve2` 37, `Pt.ue3` 38, `Pt.l2` 39, `Pt.l3` 40<br>StripDefs: `Strip.hJ` 47, `Strip.hl2` 48, `Strip.hl3` 49, `Strip.hL` 50 | `l2 = om v e2`, `l3 = om u e3`, `1 - L = om rho (1+t) J (L+x02^3)(x13^3-L)` | same |
| 29 | RealEnd: `om_bounds` 189 | `om <= .025`, only for the real classes | D7 |

### 3. A priori box

| Line | Lean (file: name line) | In one line | Numbers |
|---|---|---|---|
| 32, 33 | StripNorm: `box3` 114<br>StripDefs: `Strip.t0` 34, `Strip.t1` 35, `Strip.v1` 32, `Strip.w1` 36 | `617/1000 <= t <= 7/10`, `v <= 886/10000`, `(u+v) c <= 83/1000` | same |
| 33, end | StripSmall: `Strip.eJ_bd` 70 | `L w^3 <= 6/10000` from `w <= 83/1000` | same, 5.72e-4 rounded up |
| 34 | StripSmall: `Strip.a_bd` 60<br>StripDefs: `Strip.b2p` 46 | `0 < a2 <= .7`, `0 < a3 <= .8772` | same for a. For b: D8 |

### 4. T1: the classes

| Line | Lean (file: name line) | In one line | Numbers |
|---|---|---|---|
| 37, 38 | T1Cls: `roots_units` 111, `t1_roots` 211, `RootF` 200 | Every root `D0_k`, `D5_k` is a sign (times i) times one number c times `y_k`, with `nu^2 = n5/n0`, `mu = nu^3` | same. Unit of c: `c^2 (g/M') W0 = -a`, because `y_k` is made with `N_k = A_k M'/g` |
| 39 | T1Cls: `sgn_fix` 66, `t1_roots` 211, `RootF.D00` 201, `RootF.D50` 202 | Real and imaginary part of T1 fix `ta_0 = -sg_1`, `sg_0 = -ta_1` | same |
| 40 | T1Cls: `Cj` 39, `bBr_eq` 316<br>First: `first_of_rows` 89 | `sg_1 = 1`. For `ta_1 = -1` the forcing is the conjugate one | same, 16 classes |
| 41, 42 | T1Cls: `NN` 84, `A_units` 88, `Cls` 17<br>StripAct: `T1eq` 17 | `y_k^2 abs(N_k) = 1` and both equations (T1) | same |

### 5. Small numbers

| Line | Lean (file: name line) | In one line | Numbers |
|---|---|---|---|
| 45 | StripSmall: `small_of_strip` 83 | N1, y0, y1 as stated. In the proof: `abs(N0) <= 1.003589`, `y2, y3 <= 1.0019`, `l2 y2 + l3 y3 <= .00201` | same |
| 46 | StripSmall: `small_of_strip` 83<br>PosBox: `Act.balls` 71<br>TileDefs: `wideB` 96 | mu, Y1S, M', eJ. `wideB` holds the nine intervals in units `2^-40` | same, all nine |
| 47 to 49 | StripSmall: `hats_alg` 36<br>StripAct: `actQ_posF` 71, `actQ_out` 118<br>TileLetters: `posF` 32, `outF` 51 | The four linear equations of the hats, value = base + `c^3` times output | same |

### 6. Positions: one solution

| Line | Lean (file: name line) | In one line | Numbers |
|---|---|---|---|
| 52 | StripUniq: `fall` 12, `no_t_lt` 93 | For fixed S, v, L, R there is one t | same |
| 53, 54 | StripUniq: `cube_diff` 61, `no_u_lt` 107 | For fixed t there is one u | D9 |
| 55, first half | FinalKit: `u_le` 38 | `u <= 7/80` | D10 |
| 55, window | TileDefs: `winB` 105, `compOk` 39 | The zero of the tile lies in the window | D11 |
| 55, end | StripUniq: `pos_unique` 213<br>StripUniqQ: `posF_unique` 38 | `t` in `[.59, .71]`, `u` in `[-.03, .1]` for both solutions | same |
| 56 | StripUniq: `sq_unique` 203<br>StripUniqQ: `hat_unique` 16, `posF_unique` 38 | All 15 letters are equal | same |
| 57 | PosBox: `Act` 69, `pos_box` 218<br>TileDefs: `posOk` 125, `realOk` 32<br>GSound: `gt_good` 252 | The letters of every configuration over the box are the zero of the tile. The 11 outputs lie in the stored balls | no numbers |

### 7. HoldR

| Line | Lean (file: name line) | In one line | Numbers |
|---|---|---|---|
| 60 | StripHold: `hold_units` 38 | `L F^3 < E^3` and `E > 0`, F and E as on the page | same |
| 61 | StripHold: `cube_line` 22, `hold_cut` 86, `hold_cut_hyp` 133<br>FinalKit: `rnh_alg` 112, `rnh_neg` 128<br>TileLetters: `RDs` 66, `RDe` 67, `RNH` 68 | `RNH < 0`, where RNH is R times (left side minus right side) | same |
| 62 | TileLetters: `nhv` 70<br>TileDefs: `ctrOk` 136, `allB` 102<br>RspBox: `boxX_sound` 366<br>Cls_cut: `cls_cut` 19<br>GoalCX: `goalX` 43 | `250 RNH - 1000 v + 52 > 0` on 8 boxes, the four signs in the unit ball | 8 boxes same, ends of v: D12 |

### 8. The linear layer

| Line | Lean (file: name line) | In one line | Numbers |
|---|---|---|---|
| 65 | LinRows: `pr` 68, `rowA` 70, `rowB` 72<br>RowsMain: `InUnits.rows` 97, `units_of_main` 169 | The rows `K4LinRowZ`, `K4LinRowW` of the full proof with right side `m'_i F_i` give `rowA_i`, `rowB_i` `= - sum_j m'_j (F_i - F_j)` and both centres of mass | same |
| 66, 67 | LinRows: `thL` 132, `laL` 133, `sg2L` 134, `nu2L` 135, `letters` 143, `Kin` 148, `kin_letters` 163<br>LinDefs: `Vv` 44, `Nu2` 46, `Nu3` 47, `oL` 45 | Rotation, gap and the regular letters U, La, W, G, Q | same |
| 68, 69 | LinDefs: `K20` 48, `K21` 49, `K30` 50, `K31` 51, `X2` 52, `X3` 53 | The six short forms | same |
| 70 to 72 | LinDefs: `Lin` 56<br>LinRows: `lin_of_kin` 268 | (S2), (S3), (N2), (N3), (Z0) | same, D13 |
| 73 | LinDefs: `f0` 67, `f1` 68, `fk` 69, `ph0` 74, `ph2` 72, `ph3` 73, `rhs1` 77<br>T1Cls: `ff` 35<br>First: `first_of_rows` 89<br>TileLetters: `PH0` 134<br>FinalKit: `ph0_alg` 143, `rhs_glue` 137 | `pa = 0`, `pb = -ph`. `ph_0/om` is written with the hats | same |
| 74, 75 | TileLetters: `un` 82, `linF` 103, `dA` 116, `dB` 117, `dC` 118, `dD` 119<br>LinAlg: `split` 133, `linF_of_Lin` 177<br>TileDefs: `exOk` 62 | Seven equations. A nonzero determinant splits every solution | same, D13 |
| 76 | - | [N], not in Lean | - |
| 77 | RspBox: `lin_zero` 39<br>First: `aug_of_unique` 19<br>LinRows: `zero_of_kin` 392 | One zero in the tube gives one solution of the linear layer. One solution gives `AugInjCore`. Letters 0 give displacement 0 | no numbers |

### 9. H

| Line | Lean (file: name line) | In one line | Numbers |
|---|---|---|---|
| 80, 81 | LinDefs: `HH` 80<br>LinRows: `HH_of_kin` 377<br>First: `T1_ff` 68<br>LinAlg: `HH_eq` 214 | `sum b dz = 0` and T1 give `HH = 0`. `HH = S^2 oB + v oA` with `oA = Ah`, `oB = Bh` | same |
| 82 | TileDefs: `exOk` 62, `rspOk` 131<br>RspBox: `boxC_sound` 194<br>ClassKit: `leafC` 53<br>GoalCX: `goalC` 23 | H is not 0 over the box. The linear layer has one solution at most | same: 12 classes, 140 boxes, 9 to 20 a class. Room: table 5 |
| 83 | TileDefs: `BoxD` 109<br>SysP: `PosS` 60<br>SysR: `RspS` 226 | Two tiles, 15 and 24 unknowns, pins `wideB`, then the 11 balls `bl` | same |

### 10. The four real classes

| Line | Lean (file: name line) | In one line | Numbers |
|---|---|---|---|
| 85 | RealEnd: `mu_one` 365<br>RealA: `mu_one` 18 | `mu = 1` | same |
| 86 | RealEnd: `ph_real` 105, `ls_real` 135, `dC_eq` 145 | Forcing and letters of the box are `1+i` times real ones | same |
| 87 | TileDefsN: `winOk` 20, `rspW` 30<br>RspBoxN: `boxW_sound` 152 | `H = 0` gives `e S^2 < b v`. With `lo` also `a v < e S^2` | same, `e = 8192` |
| 88 | RealKit: `leafH` 129, `geo_pos` 63, `geo_neg` 65, `leafN` 140 | Outer box: `b v <= e S^2` on the rectangle. Inner box: `a <= 8192 r^2 <= b` | same: 47 and 22 boxes, 20 of the 22 touch T = 0, a and b of the inner boxes |
| 89 | RealKit: `xr_point` 72, `leafQ` 123<br>NearBox: `near_box` 395 | `v = x^2`, `S = r x`, `r > 0`, `x /= 0` | same: 45 boxes |
| 90 | NearDefs: `Nd` 18, `Sg2` 33, `Nn2` 35, `sg3` 37, `nn3` 38, `tau` 40, `th` 41, `la` 42, `k21` 52, `n21` 54, `k31` 57, `n31` 59<br>NearKit: `fst_of` 120 | The first order displacements in regular letters | same |
| 91 | NearDefs: `N2` 22, `P2s` 85, `P3s` 93, `P2n` 86, `P3n` 94, `P0s` 96, `Near` 110<br>NearLin: `n2Of` 176, `near_of_second` 185 | The five equations of the second order, letters 4 S U2 and so on | same |
| 92, 93 | RealDefs: `T4L` 55, `RealOrd` 68<br>RealB: `T4_units` 128, `second_rows` 205<br>RealC: `rc_of_link` 77, `orders_of_main` 283<br>NearT4: `T4_regular` 85<br>NearReal: `T4_near_real` 94 | `coreT4 = 0` gives `T4L = 0`. `T4L = 0` is the equation of line 93 | same, all four coefficients and c0 |
| 94, boxes | TileDefsN: `nerOk` 78, `outN` 76<br>NearGoal: `NearFact` 36<br>NearBox: `near_box` 395 | In the letters of the box: `Re(64 q8 + 1) < 0`, `abs(rb1) <= 16`, `abs(e1) <= 80` | same after the factor, D14 |
| 94, end | RealEnd: `om_bounds` 189, `real_bounds` 292<br>RealKit: `leafN` 140 | `b <= 16384` gives `S^2 <= 2v`, then `S^6 <= 10 om` | same |
| 95 | T4Sign: `T4_sign` 41, `sign_alg` 15<br>RealEnd: `real_false` 315 | No `n > 0` solves T4. `-14`, `X/10`, `X^3/100000` | same |
| 96 | SysN: `NerS` 797<br>TileDefsN: `BoxN` 61, `BoxN.tP` 69, `winN` 73 | 29 unknowns, the upper left block is a position tile | same |

### 11. In Lean

| Line | Lean (file: name line) | In one line | Numbers |
|---|---|---|---|
| 99 to 101 | Input32: `input32` 12<br>InputPartB: `partB` 11 | The last theorem and the sentence `L32PartA.PartB` | same: 8 + 140 + 114 = 262 boxes, three axioms |

### Constants at one place

| Page | Lean (file: name line) | Value in Lean | Compared |
|---|---|---|---|
| .617, .70, 1.002, .998, 1.003, 1/1000 | PartA7: `partA_inner` 204<br>StripNorm: `Norm.h12` 42, `Norm.h13` 43, `Norm.L0` 34, `Norm.R0` 36, `Norm.R1` 37, `Norm.l2le` 40 | Part A and (N3) | same |
| .0886 | StripDefs: `Strip.v1` 32<br>Final: `config_of_main` 135 | `886/10000` in the strip, `443/5000` in the last theorem | same number |
| .083 | StripDefs: `Strip.w1` 36 | `83/1000` | same |
| .052 | Goal: `GoalC` 40, `GoalR` 44, `GoalX` 42<br>ClassKit: `v_mid` 81 | `27263/2^19 = 57174654976/2^40 = .05200005`: border between the class boxes and the cut | rounded on the page, D12 |
| .0887 | Goal: `GoalX` 42<br>ClassKit: `v_top` 87 | `93009/2^20 = 97527005184/2^40 = .0887003`: upper end of the cut | rounded on the page, D12 |
| 250, 1000, 52 | TileLetters: `nhv` 70 | `250 RNH - 1000 v + 52` | same |
| e = 8192 | TileDefsN: `rspW` 30 | 8192 in all 69 theorems `okW` | same |
| a, b | RealKit: `leafN` 140, `leafH` 129 | 22 inner boxes: a from 57 to 7045, b from 134 to 12896. `leafN` asks `b <= 16384`. 47 outer boxes: b from 251 to 145187 | same for the inner boxes. No values for the outer boxes on the page |
| x, r | RealKit: `leafQ` 123 | 45 boxes: x from -.22804 to .22804, r from .0834 to 1.2547 | no values on the page |
| q8, rb1, e1: 1/256, 8, 40 | NearGoal: `NearFact` 36<br>TileDefsN: `outN` 76<br>T4Sign: `T4_sign` 41 | Boxes: 1/64, 16, 80 in letters times `1+i`. `T4_sign` asks for 1/300, 8, 40 | same after the factor, D14 |
| -14, 1/10, 1/100000 | T4Sign: `sign_alg` 15 | `c1 <= -14`, `M^2/10`, `M^4/6100` with `M <= 2.01`. The last one gives `X^3/98579` | same, 100000 is rounded |
| balls of section 5 | TileDefs: `wideB` 96<br>PosBox: `Act.balls` 71 | Nine intervals | same |
| windows of section 6 | StripUniq: `pos_unique` 213<br>TileDefs: `winB` 105<br>TileDefsN: `winN` 73 | t, u, x, y as in D11 | rounded on the page, D11 |
| rooms 1.49, 1.08, 1.10 | - | No statement in Lean: a test says yes or no | table 5 |
| 8, 140, 47 + 22, 45 boxes | GoalCX: `goalX` 43, `goalC` 23<br>GoalRe: `goalR` 14 | 262 data modules | same |

## 3. Differences

| | Where | Page | Lean | Weight |
|---|---|---|---|---|
| D1 | PART_A, statement | `e >= .9995` | `P01^3 <= 1.002 lam`, so `e >= .99933`. Sharp form `e^3 >= 624/625`, so `e >= .99946` | None. The strip needs only `L >= .998` |
| D2 | PART_A, sharper numbers | `y/e <= .6992`, `m0/m1` in `[.9988, 1.0025]`, `m2/m0 <= 7.32e-4`, `m3/m0 <= 9.1e-4` | `y/e <= .7`, `m0/m1` in `[.99890, 1.002507]`, `m2/m0 <= 7.5e-4`, `m3/m0 <= 8.2e-4` | None. The strip uses .7, .998, 1.003, 1/1000 |
| D3 | PART_A, step 8 | Psi(r) with a square root, room `.123 r` | Polynomials: `M(r) <= 2.11 r^2`, `1-k >= r (2.7 - 2.1 r)`, margin 1/10 | Other way, same result .44 |
| D4 | PART_A, step 9 | e: `.9147`, `.9896`, `.9959`, `.9995`. `y-x`: `.1304`, `.1031`, `.07667`. `p2 <= .0038`, `p3 <= .0051`, `r >= .616` on the way | `e^3`: `.765`, `.9675`, `.987`, `.9984`. `s/r`: `1.325`, `1.238`, `1.1265`, `1.1241`. `p2 <= .0065`, `p3 <= .0088`, `r >= .614` on the way. `zeta <= (s-r)^3` in place of `F(y-x)` | Weaker numbers on the way, same end .6175 |
| D5 | PART_A, step 10 | `s <= .6992` (`.69906`), one more round to `.69899` | `s <= .7`, no further round | None |
| D6 | STRIP 26 | (E3) as an equation | No statement. Row 1 is used directly | None |
| D7 | STRIP 29 | `om <= .0069`, `.005` after section 7 | `om <= .025`, only in the real classes | None. `.025` is enough for T4_sign |
| D8 | STRIP 34 | Same bounds for b | Only `b2 > 0` and `b3 > b2` | None. The bounds of b are not used |
| D9 | STRIP 54 | `3.9` against `.7`, without the factor 3/2, for `u + u' <= .3` | `3.8` against `1.4` with the factor 3/2 (`2.59` against `.88` without), on the wider window of line 55 | Same argument, wider window |
| D10 | STRIP 55 | `u <= .083` from `a2 b2 >= .617^2` | `u <= 7/80 = .0875` from (E1) and the bound of x02 | None. `u <= 1/10` is needed |
| D11 | STRIP 55 | t `[.594, .703]`, u `[-.027, .098]` | t `[19/32, 45/64] = [.59375, .703125]`, u `[-7/256, 25/256] = [-.02734, .09766]`. For boxes in (x, r) also c in `[1/4, 7/4]` | Rounding on the page |
| D12 | STRIP 59, 62 | v from `.052` to `.0887` | v from `27263/2^19 = .05200005` to `93009/2^20 = .0887003`. The strip ends at `443/5000 = .0886` on both sides | Rounding on the page |
| D13 | STRIP 70 to 75 | Equations as written, determinant about -2.9 | (S2), (S3), (N2), (N3) times `1+t`. The seven equations have more factors. The determinant `dA dD - dB dC` is `4 (1+t)^2` times the determinant of the page, between -35 and -29. The test shows only: not 0 | None |
| D14 | STRIP 94 | `q8 > 1/256`, `abs(rb1) <= 8`, `abs(e1) <= 40` for real letters | Test in letters times `k = 1+i`: `k^4 = -4`, `abs(k^2) = 2`. So `64 (-4 q8) + 1 < 0`, `16 = 2*8`, `80 = 2*40`. `T4_sign` asks only for `q8 >= 1/300` | Same numbers |

The two inner boxes away from T = 0 belong to the class + - + - and cover T in `[.06, .11]`.

## 4. Reasons in Lean that are not on the pages

| Where | Lean | What | Remark |
|---|---|---|---|
| STRIP 86 | RealA: `real_of_unique` 52 | The displacement of a real class is one complex number times a real vector. The reason is: real coefficients and one solution | A reason only |
| STRIP 61 | StripHold: `hold_units` 38 | `E > 0`, the first half of HoldR, before the cube root step | A reason only |

## 5. Numbers that only the page has

Computed again from the formulas (40 digits for part A, doubles for the strip). A yes or no test in Lean shows no room.

| Page | Number on the page | Computed again |
|---|---|---|
| PART_A step 8 | Psi(.44) `<= .946`, `1 - Psi >= .123 r` | .945746, .12331 r |
| PART_A step 9 | `.23443`, `.1304`, `.00222`, `.9896`, `.1031`, `.0011`, `.9959` | .234429, .130396, .002212, .989639, .103042, .001093, .995984 |
| PART_A step 9 | `.0038`, `.0051`, `.991`, `.616` | .003769, .005047, .991135, .616225 |
| PART_A step 9 | `.07667`, `4.505e-4`, `.9995`, `7.313e-4`, `9.1e-4`, `.9975`, `.6175` | .076669, 4.5047e-4, .9995003, 7.3129e-4, 9.067e-4, .997691, .617533 |
| PART_A step 10 | `.9988`, `.69906`, `.6984` | .998902, .699037, .698406 |
| PART_A last round | `.07553`, `4.307e-4`, `.999533`, `6.98e-4`, `8.63e-4`, `.9978`, `.61759`, `.99895`, `.69899` | .075525, 4.3062e-4, .9995337, 6.973e-4, 8.623e-4, .997802, .617594, .998958, .698982 |
| STRIP 29 | om `<= .0069`, `.005` for v up to .052 | w^2 `<= .00689`, largest value on a grid .00481 |
| STRIP 54 | `3.9`, `.7` | 4.58, .696 |
| STRIP 75 | determinant about -2.9 | between -2.98 and -2.76 for v up to .052 |
| STRIP 62, 82, 94 | rooms 1.49, 1.08, 1.10 | 1.494, 1.083, 1.11 in the programs that made the boxes. Window boxes: 1.10 inner, 1.09 outer |

## 6. What the last theorem states, and what the boxes do

### 6a. The sentence

| What | Lean (file: name line) | Meaning |
|---|---|---|
| `P32F.input32`, `P32F.partB` | Input32: `input32` 12<br>InputPartB: `partB` 11 | The last theorem and the sentence `L32PartA.PartB`, axioms propext, Classical.choice, Quot.sound |
| `MinkK2.Vx.CaseOnF` | L32Defs: `MinkK2.Vx.CaseOnF` 500 | For all A, B, m, P, lam, c0, sig: the premises below give False |
| signs | L32Defs: `C127Asm.epsMT_pmmppp` 296 | P02 and P23 negative, the other four positive |
| chain | L32Defs: `C127Asm.MinkChainData` 242 | `A0 < A1 < A2 < A3`, masses positive, `P_kl^2 (A_k-A_l)(B_k-B_l) = c0 > 0`, signs, both rows. The last part (some Del is not 0) is not used |
| HoldR | L32Defs: `C127Asm.HoldR` 263, `C127Asm.EK4R` 259 | Hoelder at the core, used in section 7 |
| T1 | L32Defs: `C127Asm.T1Poly` 279, `C127Asm.mBarA` 275 | Four inequalities, only the first two are used |
| Dziobek and areas | L32Defs: `C127Asm.Del` 228 | `m_k m_l (P_kl^3 - lam) = sig Del_k Del_l`, areas (+, -, +, +) up to a common sign, `sig < 0` |
| link to the germ | L32Defs: `MinkK2.Vx.CoreLinkF` 492, `GBC127A1.TH3.GermCore127F` 464, `C127Asm.GermCore127` 323, `Smale6AllMasses.Class127Dziobek.Complex4BodyCore` 117 | Binary masses, complex positions and roots D0, D5 with T1 and the conditions H, T3, T4. Not used: `hT3`, `he`, `hHold` |
| first order H | L32Defs: `C127Asm.bBr` 308, `C127Asm.HCore` 313, `C127Asm.AugInjCore` 318, `Smale6AllMasses.Class127Dziobek.K4LinRowZ` 151, `Smale6AllMasses.Class127Dziobek.K4LinRowW` 162 | `AugInjCore` (one solution at most) gives `HCore`: a displacement with both rows and `sum b dz = 0`. Used in all 16 classes |
| T4 | L32Defs: `GBC127A1.TH3.T3Data` 456, `GBC127A1.TH2.coreT4` 403, `GBC127A1.TH2.ord2Sys` 427, `GBC127A1.TH2.cA` 382, `GBC127A1.TH2.cBz` 386, `GBC127A1.TH2.cBw` 390, `GBC127A1.TH2.cG64` 394, `GBC127A1.TH2.cqz` 420, `GBC127A1.TH2.cqw` 423<br>L32Defs: `Smale6AllMasses.Class127Asym.Universal4BodyLinSysGen` 73, `Smale6AllMasses.Class127Asym.dzPairQuarticT4` 52, `Smale6AllMasses.Class127Asym.dzPairQuadZ2` 42, `Smale6AllMasses.Class127Asym.dzPairQuadW2` 47, `Smale6AllMasses.Class127Asym.univPairZ` 24, `Smale6AllMasses.Class127Asym.univPairW` 28 | Used in the four real classes. The equation T3 = 0 inside `T3Data` is not used |
| part B | L32PartA: `PartB` 59, `Strip` 38, `caseOnF_of_partB` 69, `caseOnF_true_any` 75 | All premises of `CaseOnF` plus the strip of part A give False. The proof of `P32F.partB` does not use the strip |

The 39 printed definitions of L32Defs.lean equal those of `inputs/INPUT_32_c127c6_resid.txt`, which Lean printed out of the compiled files of the full proof. The premise X (a filter on the chart `cpt`) is `True`.

### 6b. What the kernel runs in a box

| Boxes | Lean (file: name line) | What runs |
|---|---|---|
| complex class, 140 | TileDefs: `posOk` 125, `rspOk` 131 | Theorems `okP`, `okR` of the module B32_(class)_..: position tile, then the tile with 24 unknowns and the direction test |
| cut, 8 | TileDefs: `posOk` 125, `ctrOk` 136 | Theorems `okP`, `okR` of B32_cut_..: position tile, then the tile with 16 unknowns and `nhv > 0` |
| real class in (T, v), 69 | TileDefs: `posOk` 125<br>TileDefsN: `rspW` 30 | Theorems `okP`, `okW` of R32_(class)_H.. (47) and _N.. (22): position tile, then 24 unknowns and the window test |
| real class in (x, r), 45 | TileDefsN: `nerOk` 78 | Theorem `ok` of R32_(class)_Q..: 29 unknowns, position block, three outputs |
| cover | TileDefs: `covOk` 141<br>TileDefsN: `covOkN` 86 | The box contains the rectangle of the case tree. Run in the class modules |
| one tile | GKit: `Sys` 23, `GTile` 38, `tubeOkG` 45 | Krawczyk test in whole numbers: one zero in the inner tube, one at most in the outer tube |
| exclusions | GKit: `dirOk` 57<br>TileDefs: `exOk` 62, `outOk` 54<br>TileDefsN: `winOk` 20<br>F7Prog: `reNegR` 154<br>PTMKill_v1: `loOk` 33 | Signs of real parts, balls of outputs, determinant not 0, over the whole tube |
| zero of the position tile | TileDefs: `realOk` 32, `compOk` 39, `nearOk` 46 | The zero is real and lies in the window. The zero of the second tile lies in the tube of the first |
| constants | TileDefs: `wideB` 96, `winB` 105, `clB` 99, `allB` 102, `LAY` 72<br>TileDefsN: `winN` 73, `outN` 76, `LAYN` 37 | Balls of section 5, windows of section 6, signs of a class, balls 16 and 80. LAY, LAYN: degree 6 in two parameters, scale `2^40` |
| programs | SysP: `PosS` 60, `PosS_ok` 61<br>SysX: `CtrS` 89, `CtrS_ok` 90<br>SysR: `RspS` 226, `RspS_ok` 227<br>SysQ: `PsyS` 67, `PsyS_ok` 68<br>SysN: `NerS` 797, `NerS_ok` 798 | Equations and Jacobians as programs. `.._ok`: the Jacobian is the derivative of the equations |

No program and no stored number has to be trusted. The programs are read by `meansP`, `meansX`, `meansR`, `meansQ`, `meansN` (6c). A wrong number makes a test false.
The data modules run the quick forms of TileFast and TileFastN. `okP_of`, `okR_of`, `okC_of`, `okW_of`, `okN_of` turn the quick form into the tests of the table.

### 6c. What a passed box means

| What | Lean (file: name line) | Meaning |
|---|---|---|
| configuration | PosBox: `Act` 69, `pt2` 63, `cls` 57, `oP` 59<br>TileSound: `InB` 24 | `Act q`: the 15 equations, the nine intervals of section 5, value = base + `c^3` output, t, u, v in the wide window, x and y positive |
| any tile | GSound: `gt_good` 252, `gt_dir` 285<br>WTile1: `ATile.Good` 46 | A passed tile has one zero over every point of the box. A passed direction test holds on the whole tube |
| programs | PosBox: `meansP` 138<br>RspBox: `meansR` 137, `meansX` 344<br>NearBox: `meansQ` 95, `meansN` 124 | The programs compute `posF`, `linF`, `nhv`, `nearF`, `q8` |
| position tile | PosBox: `pos_box` 218<br>RspBox: `second` 86 | `posOk` gives: the letters of every `q` over the box are the zero of the tile. The outputs of q lie in the balls `bl` |
| complex class | RspBox: `lin_zero` 39, `boxC_sound` 194 | `posOk` and `rspOk` give two facts: `Uq q` (one solution at most) and `H0 q z /= 0` for the solution z |
| cut | RspBox: `boxX_sound` 366 | `posOk` and `ctrOk` give: `0 < nhv q` |
| real class, (T, v) | RspBoxN: `boxW_sound` 152 | `posOk` and `rspW` give `Uq q`. `H0 = 0` forces `e S^2 < b v`, with `lo` also `a v < e S^2` |
| real class, (x, r) | NearBox: `near_box` 395 | `nerOk` and `Uq q` give `NearFact q`: the three bounds for the solution of the second order |

### 6d. The goals and the way to the end

| What | Lean (file: name line) | Meaning |
|---|---|---|
| words | Goal: `InC` 20, `Uq` 32, `Ls` 34, `H0` 36 | `InC q`: `Act q`, signs 1 or -1, T in `[-1, 1]`, `u, v > 0`, `S /= 0`. `Uq`: the linear layer has one solution at most. `Ls q z`: z solves the linear layer. `H0 q z`: the value H |
| goal 1 | Goal: `GoalC` 40<br>GoalCX: `goalC` 23 | Complex classes, `v <= 27263/2^19`: `Uq q` and `H0 q z /= 0` for every solution z |
| goal 2 | Goal: `GoalX` 42<br>GoalCX: `goalX` 43 | v from `27263/2^19` to `93009/2^20`: `0 < nhv q`, against HoldR |
| goal 3 | Goal: `GoalR` 44<br>GoalRe: `goalR` 14 | Real classes, `v <= 27263/2^19`: `Uq q` holds. First and second order with T4 = 0 (`RealOrd`) are impossible |
| goal 4, inside goal 3 | NearGoal: `NearFact` 36, `dC` 18<br>RealKit: `GoalAt` 20 | For q in the window: `Re(64 q8 + 1) < 0`, `abs(rb1) <= 16`, `abs(e1) <= 80` for every solution of the second order |
| main to q | Final: `config_of_main` 135 | The premises of the case give a `q` with `InC q`, `v <= 443/5000`, `RNH q < 0`. If `Uq q` holds, there is a solution with H = 0, in the real classes also `RealOrd` |
| H = 0 and T4 in a real class | RealEnd: `real_first` 350, `real_false` 315<br>T4Sign: `T4_sign` 41 | `NearFact q` and `RealOrd` give False |
| end | Final: `caseOnF_of_goals` 164 | `GoalC`, `GoalX`, `GoalR` give `CaseOnF`. No box and no data in the proof |

The hand part alone is `caseOnF_of_goals`. The boxes alone are `goalC`, `goalX`, `goalR`. The case trees between the boxes and the goals stand in Cls_(class), Cls_cut, ClsR_(class).


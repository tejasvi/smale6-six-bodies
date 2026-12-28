# The type of a kite, `K < 4`, the root boxes, and the order four condition

Every formula stands next to the name of the Lean theorem behind it (namespace `KS`, last section `KST.Ty`). Definitions `KD`, `Tyr`, `ChartDom`: `KD.lean`, `KR.lean`. Everything on this page is proved in Lean with the three standard axioms.
Files: TY0, TY1 (one body `Bd`), TY2 (frame `Pr`), TY3, TY4 (pairs), TYPES, TYPES2 (result), KL0 (more on one body), KL1 (reduced kite `Rd`), KL2 (reduction), KL3 (check of a tree), KLD (the tree), CD0 to CD3 (root boxes), PT, T4A to T4K (order four).

## 1. The frame (`Pr`, `KD.prn`, `KD.prp`)

`x3 < x2` and the centre of mass give `x3 > 0` (`KD.x3_pos`). The equations keep their form under `T, b, x, W` to `-T, -b, -W, -x`, so one frame serves both signs of `T`: `t = |T| > 0`, `Ph0j = aj - i bj`, `x2 > x3 > 0`.
Write `E = 1 + t^2`, `K = 4 pi^2`, `t0 = pi^3 - 1`, `Xj = xj - t`, `Yj = Wj - t`, `L = x2 - x3`, `pj = 1 - xj Wj`, `Jj = Re(Ph0j^-2 (1 - i t))`.

| relation | theorem |
|---|---|
| `K Jj = E - Xj Yj` and `Xj Yj < 0`, so `Jj > E/K > 0` | `Bd.Yr_id`, `Pr.XY2`, `Pr.XY3`, `Bd.Yr_big` |
| `X2 Y3 = X3 Y2` (the ray) | `Pr.ray` |
| `2 t0 X3 = m L u E`, `2 t0 X2 = -n L v E` | `Pr.r3`, `Pr.r2` |
| HoldC: `(pi - 1) + 2 m (a2 - 1) + 2 n (a3 - 1) + m n (g - 1) > 0` | field `Pr.hH` |
| the same with the virial identity: `(4/K - 1) + 2 m (p2/K - 1) + 2 n (p3/K - 1) + m n (1/g^2 - 1) > 0` | `Pr.vir`, `Pr.H0` |

## 2. The type of a kite (`KD.types`)

`Ph^3 = 1 + u (1 - i t)` and `J > 0` leave four types of one body (`Bd.typ`):

| type | signs of `a, b, u` | cube root | facts |
|---|---|---|---|
| A | `+ - -` | principal | `a < 1` (`Bd.A_lt`), `-u <= 6 (1 - a)` (`Bd.A6`), `-E u < 3/2` (`Bd.eta32`) |
| B | `+ + +`, `3 b < t a` | principal | `a^2 + b^2 > 1` (`Bd.S1`), `3 (a - 1) <= u (1 + .7 t)` (`Bd.Bt`) |
| C- | `- - -`, `b^2 < 3 a^2` | another | `-E u <= 1 + K (1 - a)` (`Bd.Q`) |
| C+ | `- - +`, `b^2 > 3 a^2` | another | `K > 4`, `u < 2` (`Bd.Cp`) |

**Theorem `KD.types`.** If `x3 < x2`, body 2 is of type A, body 3 is of type B, and `pi < 1` (then `X2 > 0`, and `Pr.r2` gives `t0 < 0`). In the signs of the kite: `a2 > 0`, `a3 > 0`, `u < 0 < v`, `T b2 < 0 < T b3`, `3 T b3 < T^2 a3`. The other 15 pairs (`Pr.main`):

| pair (body 2, body 3) | why the pair is impossible | theorem |
|---|---|---|
| (any, A) | `x3 + W3 < 0`, on the ray also `x2 + W2 < 0` (`Pr.ordA`), so body 2 is of type A, and `Pr.r2`, `Pr.r3` give `t0` two signs | `Pr.c_xA` |
| (B, B), (C+, B) | `Pr.r2`, `Pr.r3` give `t0` two signs | `Pr.main` |
| (C-, B) | the ray gives `b2/a2 < b3/a3` (`Pr.ordB`), the cubes give the opposite (`cub`) | `Pr.c_CmB` |
| (C+, C+), (C+, C-), (C-, C+), (C-, C-) | all terms of one form of the energy are negative (`Pr.c_H0`), or `pi > 1` and `Bd.Q` bounds `pi - 1` (`Pr.e2`, `Pr.e3`), or `p2 > K`, which means `-u t < 1`, `t <= 1` (`Bd.Cr`) | `Pr.c_CpCp`, `Pr.c_CpCm`, `Pr.c_CmCp`, `Pr.c_CmCm` |
| (A, C+) | HoldC gives `m (g - 1) > 2`, so `X3 > L`, against `W3 > 1/2` (`Bd.CpW`) | `Pr.c_ACp` |
| (A, C-) | HoldC and `Bd.A6` bound `2 n (1 - a3)` by `-m u` and `-n v` (`Pr.ac1`), the ray and `K > 3/4 E` (`Bd.AK`, `Pr.ac3`) contradict the bound (`ac2`) | `Pr.c_ACm` |
| (B, C-) | `(a2 - 1)(-v) <= (1 - a3) u` contradicts HoldC and `Bd.Q` (`Pr.bc_G`). For `W3 <= 0`: `3 (a2 - 1) L <= u X2` (`Pr.geoB`) or `Pr.c_H0` | `Pr.c_BCm` |
| (B, C+) | `-X3 v <= t` (`Bd.P1`) and an upper bound of `a2 - 1` (`Bd.P2`) contradict HoldC | `Pr.c_BCp` |

## 3. `K < 4` (`KD.K4`)

For `pi > -1` the bound `pi < 1` is enough. Let `P = -pi >= 1`, `y = -u`, `eta = E y`. HoldC must fail.
**`T > 0`** (`Pr.flip`): `z3 > 0` and the row of body 3 give `1 + P^3 < eta`, but `eta < 3/2`.
**`T < 0`** (`Pr.rd`, structure `Rd`): put `rho = X3/L`, `s = rho/g`, `nu = 1/g + s`, `E z^2 = E + K s^2`, `w = 2 P/z`, `Om = 1 + w + w^2`.

| | inequality | theorem |
|---|---|---|
| exact | `J2 = E/K + nu^2`, `J3 = E/w^2`, `(1 + P^3)(g^3 - 1) = eta v` | `Pr.Kq`, fields `Rd.hJ`, `Rd.hzs`, `Rd.hgv` |
| body 2 | `eta < 3/2`, `y <= 3 (1 - a2)` if `J2 >= 1`, `y (1 + J2) <= 6 (1 - a2)` if `J2 <= 1` | `Bd.eta32`, `A1low` |
| body 3 | `(a3 - 1) Om <= E v`, `E (E v + 1)^4 <= w^12` | `Bd.A2`, `Bd.RB` |
| HoldC, `nu <= 1` | `Om < 4 (P^2 - P + 1)(1 + rho)` | `hold1` |
| HoldC, `nu > 1` | `3 E Om < 4 (P^2 - P + 1)(3 E (1 + rho) + Om (s^2 - (rho - s)(1 - s)))` | `hold2` |
| `z3 > 0` | `X3 (1 + P^3 - eta) < t eta`, `K s^2 <= X3 (X3 + 2 t)` | field `Rd.hX` |

HoldC needs a large `z`. The centre of mass allows a large `z` only for a large `eta`. For a large `eta` the number `J2 = E/K + nu^2` is larger than `J` of any body of type A.
`P >= 4`: `P^3 (z^2 - 1) <= 3.08`, `P rho <= .94`, and HoldC fails (`Rd.big`). `P <= 4`: `E <= K` gives `t <= 8`, and the tree `trK` covers `0 <= t <= 8`, `1 <= P <= 4` with 50 cells.

**What a cell states** (`Rd.tree_sound`): there is no `Rd` with `t0 <= t <= t1`, `P0 <= P <= P1`. Put `q = eta/(1 + P^3)`.
1. `nu <= 1` (`Rd.main_sound`). For `q <= qs` the centre of mass gives `z <= z0` (`Rd.kz`), HoldC gives `z > z0` (`Rd.W`). The other `q`, up to `eta = 3/2`, are cut into pieces (84 in all cells together). On a piece HoldC gives `z > z0`, so `nu > 1/g1 + s1` (`Rd.nu_low`), and `J2` is above the upper bound of `J` for a body of type A on the piece (`Rd.up`, `Rd.pieceJ`).
2. `nu > 1`, only for `t < 1` (field `Rd.hT`, `Bd.AJ`). Here `J2 > 1 + E/K` (`Rd.nu1`). Pieces of `eta` from `3/2` downward (41 in all) fail by the same upper bound (`Rd.pieceU`), the small `eta` below fail by the centre of mass and HoldC (`Rd.K1`).

**What the kernel computes** (`trK_ok : trK.ok 0 8 1 4 = true`, by `decide +kernel`): for each leaf the inequalities `wOK`, `kzOK`, `jOK`, `upOK`, `endOK` between rational numbers, taken at the corners of the cell. A leaf holds its numbers (`qs`, `z0`, `s0`, ...) in thousandths. There is no rounding. Each piece starts where the piece before ends, and the last one must reach `eta = 3/2` (`mainOK`). A cut hands the bounds to both halves (`KTr.ok`), so the cells cover the rectangle. KLBad: 3 good trees, 55 changed ones refused.

## 4. The root boxes (`chart_dom : ChartDom`)

`tau_j = b_j/(T a_j)` (`KD.ta`, `KD.tb`) is the same in the frame for both signs of `T` (`KD.frame`). Then `a^3 (1 - 3 tau - 3 t^2 tau^2 + t^2 tau^3) = 1` (`Bd.tau_q`), and with `K < 4` the inequality `J > E/K` reads `E a^2 (1 + t^2 tau^2)^2 < 4 (1 + 2 t^2 tau - t^2 tau^2)` (`Bd.tau_big`).

| range | reason | theorem |
|---|---|---|
| `T^2 < 3` | `t < 1`, or `J2 <= 1` (`Bd.AJ`) and then `E < K` | `KD.types_bd`, `Pr.rng` |
| `tau2 < 0 < tau3` | types A and B | `Pr.rng` |
| `tau3 < 7/24 < 5/16` | `a3 < 2` and `1/a3^3 <= 1 - 3 tau3` | `Bd.tbB` |
| `tau2 > -6` if `p = abs(Ph02) >= 9/16` | `x = -tau2 >= 6`, `z = t^2 x^2` contradict `p^6 (1 + 3 x - 3 z - z x)^2 = (1 + z)^3` | `taA`, `Bd.taB` |
| `-p/4 <= dk <= 9/4` if `p < 9/16` | `dk = (J2 - J3) + t I + (J3 - r^2)`, `I = abs(Im Ph02^-2)`, `r^3 = 1 - 3 tau3`, with `0 <= J2 - J3 <= 1.42` (`Pr.J23`), `0 < .82 t I <= p` (`smallI`), `-6 t^2 tau3^2 <= J3 - r^2 <= 2 t^2 tau3` (`rsB`), `6 t^2 tau3^2 <= p/4` (`lowp`) | `Pr.dkr` |

## 5. The order four condition at the kite `x2 = 1.7323` of relation 7 (PT, T4A to T4K)

1. `T4S` (the full proof's `T4D`) asks for `ca, cb, cc > 0` and in every gauge for a solution `(dz, dw)` of the rows with forcing `b` and a second solution `(ez, ew)` with forcing `rhsZ2`, `rhsW2`, such that `t4N = pT q1 - ca q2b + cb q2a - cc q4 = 0`. The proof takes the gauge `dz_2 = ez_2 = 0`.
2. The first solution is `theta` times the numbers of the program (`KSB.first_full`). The solution is conjugate symmetric, so `rhsZ2`, `rhsW2` are too (`rhsZ2_cs`, `rhsW2_cs`), and are sums over three pairs of bodies (`pairsZ`, `pairsW`, `row2`).
3. `D3 /= 0`, so the second solution is `theta^2/8` times the numbers of the program (`second_prog`, `second_full`).
4. With `kap = c' theta M la`: `pT q1 = 2 m0^2 c kap^2 t1` (`term1`), `q2b = m0 kap c c' theta t2` (`term2`), `q2a = m0 kap M theta t3` (`term3`), `s q4 = m0^2 theta^4/16 t4` (`term4`).
5. `la < 0` and `c > 0 > c'` give `kap theta > 0`, so `t1, t2, t3 < 0 < t4` give `t4N < 0` (`t4_false`, `t4_core`). The exchange of the bodies 2 and 3 keeps `T4S` (`t4s_sw`).


# From the kite core to three real numbers, and from the boxes to the five statements

Every formula stands next to the name of the Lean definition or theorem behind it. "The full proof" is the proof of the main theorem, of which this folder replaces a part.
Masses are `m0, m0, m2, m3`; the short words (`T1`, `HoldC`, `K4LinRowZ`, ..) are defined in `texts/LKiteDefs.lean`. Everything on this page is proved in Lean with the three standard axioms.

## 1. The core in real numbers (B1a, B1: `exists_KD`, `kd_of_core`, `Frame`)

The core: masses `m0, m0, m2, m3`, distances `P_ij^2 (Z_i - Z_j)(W_i - W_j) = 1`, rows `m_i Z_i = sum_j m_i m_j P_ij^3 (Z_i - Z_j)` and the same for `W`, bodies 0 and 1 conjugate, `Z2, Z3 > 0`.
Put `m = m2/m0`, `n = m3/m0`, `M = 2 + m + n`, `s^3 = m0 M`, `Ph = s P`, `pi = Ph01`, `g = Ph23` (both real), `K = 4 pi^2`. In a frame with bodies 0 and 1 at `i`, `-i`:
`Z_k = c (M zeta_k + z0)`, `W_k = c' (M omega_k + w0)`, `zeta = (i, -i, x2, x3)`, `omega = (i, -i, W2, W3)`, `c > 0 > c'`, `c c' K M^2 = -s^2` (`Frame`).

| fields of `KD` | formula | reason |
|---|---|---|
| `d2r` to `d23` | `Ph0j^2 (i - xj)(i - Wj) = -K`, `g^2 (x2 - x3)(W2 - W3) = -K` | distances, the one of the bodies 0 and 1 gives `K` |
| `c2r` to `c3i` | `Ph02^3 = 1 + u (1 + i T)`, `Ph03^3 = 1 + v (1 + i T)`, one real `T` | the centre of mass is 0, so the rows contain only `Ph^3 - 1`, and rows Z minus rows W give the same ratio Im/Re for body 2 and body 3 |
| `f2z` to `f3w` | `2 u (x2 + T) + n t3 (x2 - x3) = 0`, `2 v (x3 + T) - m t3 (x2 - x3) = 0`, the same with `W` | rows of the bodies 2 and 3, `t0 = pi^3 - 1`, `t3 = g^3 - 1` |
| `ht` | `t0 t3 = u v E`, `E = 1 + T^2` | these rows and the row of body 0 |
| `kz2`, `kz3` | `z2 = 2 x2 + n (x2 - x3) > 0`, `z3 = 2 x3 - m (x2 - x3) > 0` | `Z_j = c z_j`, the full proof's `KiteCore` |
| `hH` | `pi + 2 m a2 + 2 n a3 + m n g > 1 + 2 m + 2 n + m n`, `a_j = Re Ph0j` | the full proof's `HoldC` |

**Three numbers and one equation.** Write `Ph0j = a_j (1 + i T tau_j)`. `Re Ph0j^3 - Im Ph0j^3 / T = 1` gives `a_j^3 (1 - 3 tau_j - 3 T^2 tau_j^2 + T^2 tau_j^3) = 1` (stage `body`). So `(T, tau2, tau3)` gives `u, v` and `h_j = Ph0j^-2`.
Put `X_j = x_j + T`, `Y_j = W_j + T`, `B_j = Im h_j / T + 2/K`, `S_j^2 = Re h_j - T Im h_j - E/K`. The distances say `X_j + Y_j = T K B_j`, `X_j Y_j = -K S_j^2`. The rows say `X2 : X3 = Y2 : Y3`, so both are `B2 : B3`. Hence, one after the other:
1. `S2^2 B3^2 = S3^2 B2^2`, a quadratic equation for `1/K` (the cubic terms cancel), then `pi` and `t0` (stage `chA`).
2. `X_j = xi B_j`, `Y_j = (T K - xi) B_j`, `xi (xi - T K) = K S2^2 / B2^2` (RA: `facts`).
3. `g S2 (B2 - B3) = B2`, `m t3 (B2 - B3) = 2 v B3`, `n t3 (B2 - B3) = -2 u B2` (`Fx.gd`, `Fx.md`, `Fx.nd`).
4. One equation is left, `ht`: **`F = 0`** with `F = t0 (1 - g^-3) - u v E g^-3` (stage `prF`, `PF.F`).

Which root is taken is the subject of PROOF_TYPES.md (`Tyr`). `chart1_link` (CB) and `chartC_link` (CC, near `Ph02 = 0`): at a kite the program computes exactly these numbers.

## 2. The T1 relations (B2: `roots`, T1: `t1_rel`, `relP_of`)

`y_k^2 Z_k = 1`. With `r = c^(-1/2)`: `y0 = +-r (p + i q)`, `(p + i q)^2 (z0 + i M) = 1`, `p > 0 > q`, `z0 = -(m x2 + n x3)`, and body `j` has `+-r yj`, `yj = zj^(-1/2)` (fields of `KT`). The relation of order one `mu sum m alpha y + i sum m beta y = 0` is two real equations. By `alpha0 = +-alpha1`, `beta0 = +-beta1`, with signs `s2, s3`:

| class | relation | `RelP` |
|---|---|---|
| EE | `2 p + s2 m y2 + s3 n y3 = 0` | 1: (+,-), 2: (-,-) |
| Mixed | `m y2 = n y3` | 3 |
| OO | `(m y2)^2 - (n y3)^2 + 4 q^2 = 0`, or this with the bodies 2 and 3 exchanged | 4, 5 |
| antiphase | `-2 q + s2 m y2 + s3 n y3 = 0` | 7: (+,-), 8: (-,-) |

**Why `x3 < x2`.** `x2 /= x3` by `d23`. The exchange of the bodies 2 and 3 (`KD.swap`, `KT.swap`, `Frame.sw`) keeps `D3`, `Abr`, `HH`, `K0`, `T4S` and exchanges the signs and the relations 4 and 5 (Sw, `t3k_swap`, `t4s_sw`). In the class Mixed the full proof's `mv 3 < mv 2` gives `x3 < x2` (`mx_lt`).

## 3. The linear system: `D3` and `HH` (L1 to L5, B4a to B4c)

The rows `K4LinRowZ = 0`, `K4LinRowW = b`, `b_k = m_k beta_k`. The unknown is the first variation `e_ij = 3/(2K) Ph_ij^5 (omega_ij dzeta_ij + zeta_ij domega_ij)` of `Ph_ij^3` (`IsX`).
1. The rows alone (`Rows`) have the solutions `e = eps Xe + om Xw + al Xa` plus multiples of `F2`, `F3` for the forcing (`exists_comb`, five explicit vectors in KF).
2. If `e` is the variation of a displacement with `dzeta_02 = a + i q`, `dzeta_03 = b + i q`, then `Q(e, Y) = 3/2 (2 q f0 + m a f2 + n b f3)` for every solution `Y` of the rows with forcing `f` (`Q_adj`, `Q` an explicit symmetric form). So `Q(e, Xe) = Q(e, Xw) = Q(e, Xa) = 0`: three equations for `eps, om, al` with the determinant **`D3`**.
3. If `D3 /= 0`, the rows with `b = 0` leave only the scaling `(dz, dw) = (t Z, -t W)` (`lin_inj`), and Cramer's rule gives `D3 sum b'_k dz_k = cst HH(beta, beta')`, `cst > 0` (`form_value`, `cst_pos`). **`HH`** is made of `D3` bordered with `F2`, `F3` (`KD.N`, `KD.H`, `KT.HH`). So the full proof's condition `H = sum b_k dz_k = 0` is `HH = 0`.

The numbers `A0 = e m0 c' r Abr`, `C0 = e m0 r^3 Cbr` with `e = +-1` (`A0_val`, `C0_val`), and `Cbr < 0` follows from the centre of mass (`Cbr_neg`). The sign of `Abr` comes from the boxes.

## 4. From the boxes to the five statements (`AllEnds` in KEnd, BF, KFin, HF, HT)

`AllEnds`, for every kite with `x3 < x2`: if `pi < 0`, then `m y2 + 2 p - 2 q < n y3`, and no relation holds (`norel9`). If `pi > 0` and a relation holds, then `D3 /= 0`, `Abr > 0` in the relations 1 and 2, the relation is not 5, the signs (-,+) do not occur, and either the last sign (`EndR`: `HH /= 0`, in the relations 3 and 4 one of the full proof's two equations fails) or the test `spot` of section 5.

| input | reason | theorem |
|---|---|---|
| 34 | `D3 /= 0`, section 3 point 3 | `degKiteCoreN_of`, `KS.deg_of` |
| 36, `m0 /= m5` | `c' < 0`, `Abr > 0`, `Cbr < 0`, so `A0 C0 > 0`: the full proof's first regime `EEReg1` | `ee_reg_of`, `pk4eenen_of` |
| 36, `m0 = m5` | the full proof's `ExtraEq` holds a solution with `H = 0`, so `HH = 0`. Section 5: contradiction | `extraEq_false`, `pk4eeeqn_of` |
| 37 | the full proof's data say `HH(B, B) = HH(C, C)` and `HH(B, C) = 0` for two forcings (`mx_frame`), one of them fails | `normMx_false`, `KS.norm_mx_of` |
| 38 | the same for the class OO (`oo_frame`), relation 4, or 5 which never holds | `normOO_false`, `KS.norm_oo_of` |
| 39 | the full proof's `HSol` is a solution with `H = 0`, so `HH = 0`. Section 5: the full proof's `OO50K` | `pk4a3npcx` |

## 5. The kites with `H = 0` (HA to HD3, PT, T4A to T4K)

They are isolated, on the relations 1, 2, 7, 8. `spot` solves the system of section 3 for the full proof's forcing `b = kap m0 (u0 + i u0', u0 - i u0', m u2, n u3)`, `kap = +-r^3`, in the gauge `dz_2 = 0`: the full proof's solution is `theta` times the numbers of the stages `so`, `di` (`first_full`), and `kap theta > 0` because of `c > 0 > c'` and the first sign `la < 0` of `spot` (`theta_ex`).
The cubic number `K0 = Re k4CoreT3K`, `s K K0 = -m0^2 (5/18 K sum m m e^3 / Ph^8 + 3/2 sum m m e dzeta domega) - 9/8 s K sum b dz^2 / Z` (`t3_real`), is `36 K M^2 K0 = theta^3 s^5 Th` (`K0_prog`), so `kap K0` has the sign of `Th`. If `H = 0`, `K0` is the same in every gauge (`t3k_gauge`).

| relation | signs at the kite | conclusion |
|---|---|---|
| 1, 2 | `e K0 > 0`, and `e A0 < 0`, `e C0 < 0` by section 3 | the full proof's last equation `3 A0 u^6 + 3/4 C0 u^4 = K0` in `ExtraEq` has no solution `u > 0` (`spot_12`, `ee_num`) |
| 8 | `A < 0`, `C < 0`, `K0 < 0` | first case of `OO50K` (`spot_8`, `A_anti`, `C_anti`) |
| 7, `x2 = .8514` | `A > 0 > C`, `K0 < 0`, `cr < 31/12`, `E1 > 0`, `E2 > 0` | fourth case of `OO50K`: its two inequalities are `E1 >= 0`, `E2 >= 0` times positive factors (`alt4_real`, `cr_val`, `spot_7`) |
| 7, `x2 = 1.7323` | `t1, t2, t3 < 0 < t4` | the hypothesis `T4D` fails: it asks for `ca, cb, cc > 0` with `pT q1 - ca q2b + cb q2a - cc q4 = 0`, and with `la < 0` the four terms are positive multiples of `t1, t2, t3, -t4` (`term1` to `term4`, `t4_core`) |

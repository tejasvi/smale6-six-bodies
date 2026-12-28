# Input 32, the strip: letters, localisation, and what the tiles have to show

Before it: part A (Lean, `P32A.partA`): .617 d01 <= d12, d13 <= .70 d01, lam < P01^3 <= 1.002 lam, .998 m1 <= m0 <= 1.003 m1, m2, m3 <= m0/1000, A0 < mean < A1.
Aim: all premises of CaseOnF epsMT_pmmppp 1 (-1) 1 1 (-1) (every X) + these bounds give False.
Marks: [H] a proof by hand; [T] a test of tiles in the kernel; [N] seen in numbers only and not used in the proof.

## 0. Normal form [H]
p = P01 > 0, g = A1-A0, g' = B1-B0.  a_k = (A_k-A_1)/g, b_k = (B_k-B_1)/g' (so a_0 = b_0 = -1, a_1 = b_1 = 0, 0 < a_2 < a_3, 0 < b_2 < b_3).
R = m0/m1, l2 = m2/m1, l3 = m3/m1, L = lam/p^3, x_kl = |P_kl|/p.  Capitals X_k = (a_k, b_k).
(N1) x_kl^2 (a_k-a_l)(b_k-b_l) = 1.  (N2) sum_l m'_l (eps_kl x_kl^3 - L)(X_k - X_l) = 0 for every k, m' = (R, 1, l2, l3).
(N3) .998 <= L < 1, .998 <= R <= 1.003, 0 < l2, l3 <= R/1000, a_2 b_2 >= .617^2, a_3 b_3 <= .49.
(N4) area type: b_3 - a_3 and a_2 - b_2 are not 0 and have the same sign (Del2 = (b_3-a_3) g g', Del3 = -(b_2-a_2) g g').

## 1. Letters [H]. Everything is rational in the data except c and T.
rho = ((a_3-a_2) + (b_3-b_2))/2 > 0,  S = ((a_3-a_2) - (b_3-b_2))/(2 rho), so a_3-a_2 = rho(1+S), b_3-b_2 = rho(1-S), |S| < 1.  2 rho S = (a_3-b_3) + (b_2-a_2) is not 0 by (N4).
v = (a_3-b_3)/(2S) > 0,  u = (b_2-a_2)/(2S) > 0,  u+v = rho,  t = a_2 + u(1+S).  Then
   X_2 = t(1,1) - u(1+S, 1-S),  X_3 = t(1,1) + v(1+S, 1-S).       (t(1,1) = the point where the line 2 3 meets the line 0 1)
c = sqrt(1-S^2) in (0,1],  T = S/(1+c) in (-1,1):  (1+T^2) S = 2T, (1+T^2) c = 1-T^2.  PARAMETERS OF THE TILES: T and v.
s2 = t-u, s3 = t+v.  q12 = s2^2 - u^2 S^2, q02 = (1+s2)^2 - u^2 S^2, q13 = s3^2 - v^2 S^2, q03 = (1+s3)^2 - v^2 S^2, x_kl^2 q_kl = 1, x_23 = 1/w, w = rho c.

## 2. Equations [H]
Row 2: (1-S) a-part - (1+S) b-part, divided by -2S, and a-part - b-part; the same for row 3 and row 1.
(E1) t (x12^3 - L) = R (1+t)(L + x02^3)       (E2) t (x13^3 - L) = R (1+t)(L - x03^3)
(M3) l3 rho (x23^3 + L) = u (x12^3 - L)/(1+t)  (M2) l2 rho (x23^3 + L) = v (x13^3 - L)/(1+t)   (E3) R (1-L) = t (l2 (x12^3-L) + l3 (x13^3-L)).
With om = rho^2 c^3, w^3 = rho om, eJ = 1 + L w^3, J (1+t) eJ = 1, e2 = (x13^3-L) J, e3 = (x12^3-L) J these are
   l2 = om v e2,  l3 = om u e3,  1 - L = om rho (1+t) J (L + x02^3)(x13^3 - L).
So the light masses are om times bounded numbers, and om <= .0069 (section 3, .005 after section 7): that is the whole reason why the strip is a small problem.

## 3. A priori box [H]
t <= .70: a_3 b_3 = t^2 + 2tv + v^2 c^2 >= t^2.   t >= .617: a_2 b_2 = (t-u)^2 - u^2 S^2 <= t^2 (as 0 < u < t).
v <= .0886: .49 >= .617^2 + 2(.617) v.   w <= .083: a_2 b_2 <= (t - uc)^2, a_3 b_3 >= (t + vc)^2, so t - uc >= .617, t + vc <= .70.  w^3 <= 5.72e-4.
0 < a_2 < .70, 0 < a_3 <= .70 + 2(.0886) <= .8772, the same for b.

## 4. T1 exactly: the classes [H]
n0, n5 = the binary masses, mu = (n5/n0)^(3/2), a Z_k = A_k (centred), Y_k = |A_k|^(-1/2).  c0^2 = -a/W0.  D0_k = sg_k c0 Y_k, D5_k = i ta_k (n5/n0)^(1/2) c0 Y_k (k = 1, 2, 3),
D0_0 = i sg_0 c0 Y_0, D5_0 = ta_0 (n5/n0)^(1/2) c0 Y_0, all sg, ta = +-1 (from D0_k^2 (-Z_k W0) = 1, D5_k^2 (-Z_k W5) = 1, n0 W0 + n5 W5 = 0).
T1 divided by n0 c0, real and imaginary part:  ta_0 mu m0 Y0 + sum_k sg_k m_k Y_k = 0,  sg_0 m0 Y0 + mu sum_k ta_k m_k Y_k = 0.  As m1 Y1 > m2 Y2 + m3 Y3: ta_0 = -sg_1, sg_0 = -ta_1.
c0 may be changed in sign: sg_1 = 1.  If ta_1 = -1 take complex conjugates of all linear unknowns (the rows are real): ta_1 = 1.  Classes: s_k = sg_k, t_k = ta_k (k = 2, 3), 16 of them.
Masses in units m1, N_k = A_k M'/g, M' = R+1+l2+l3:  N_1 = R - l2 a_2 - l3 a_3, -N_0 = 1 + l2(1+a_2) + l3(1+a_3), N_k = N_1 + M' a_k (k = 2, 3), y_k = |N_k|^(-1/2):
(T1)  mu R y0 = y1 + s2 l2 y2 + s3 l3 y3,     R y0 = mu (y1 + t2 l2 y2 + t3 l3 y3).

## 5. Small numbers, first bounds [H]
|N_0| in [1, 1.0036], N_1 in [.9964, 1.003], N_2, N_3 >= N_1, so y0 in [.9982, 1], y1 in [.9985, 1.0019], y2, y3 <= 1.0019, l2 y2 + l3 y3 <= .00201,
mu^2 = (y1 + s2 l2 y2 + s3 l3 y3)/(y1 + t2 l2 y2 + t3 l3 y3), mu in [.9978, 1.0022], Y1S := y1 + t2 l2 y2 + t3 l3 y3 in [.9964, 1.004], M' in [1.998, 2.0051], eJ in [1, 1.0006].
Hats (differences divided by om): y0 = 1 + om y0h, y1 = 1 + om y1h, R = 1 + om rr, mu = 1 + om mh. With ve2 = v e2, ue3 = u e3 they solve LINEAR equations whose coefficients are the small numbers:
   y0h (1+y0) + (ve2 (1+a_2) + ue3 (1+a_3)) y0^2 = 0,      y1h (1+y1) + (rr - ve2 a_2 - ue3 a_3) y1^2 = 0,
   rr mu y0 + mh y0 + y0h = y1h + s2 ve2 y2 + s3 ue3 y3,    rr y0 + y0h = mh Y1S + y1h + t2 ve2 y2 + t3 ue3 y3.

## 6. Positions: one solution over (T, v) for given L, R [H]. No box, no localisation of a tile is needed.
(E2) says f(t) := t x13^3 + R (1+t) x03^3 - L (t + R (1+t)) = 0 with v, S fixed. t/q13^(3/2) falls in t (q13 <= s3^2, s3 < 3t), (1+t)/q03^(3/2) falls in t, the last term falls: f falls strictly. So t is unique.
(E1) says h(u) := t x12^3 - R (1+t) x02^3 = L (t + R (1+t)) with t, S fixed. For 0 < u < u': q12 - q12' = (u'-u)(2t - (u+u')c^2), q02 - q02' = (u'-u)(2(1+t) - (u+u')c^2), so
h(u') - h(u) >= (3/2)(u'-u)[ t x12^5 (2t - (u+u')) - R (1+t) x02^5 2(1+t) ] > 0: t (1/t)^5 (2t - .3) >= 3.9 against 1.003 * 1.7 * .12 * 3.4 <= .7.  So u is unique.
(u + u' <= .3: (t-u)^2 >= a_2 b_2 >= .617^2 and t <= .70 give t - u >= .617, u <= .083. For the zero of a tile the same bounds are a test, the window: t in [.594, .703], u in [-.027, .098], x12, x13 in [1/4, 11/4], x02, x03, y2, y3 in [1/4, 5/4]. In Lean `posF_unique` has t in [.59, .71], u in [-.03, .1] for both solutions.)
All other letters are then given (x > 0, y > 0, J, and the hats by a linear system).
A TILE over a box of (T, v) with L, R, mu, y0, .. as numbers inside small balls has exactly one zero in its tube. The conjugate of the zero lies in the tube as well (test realOk), so the zero is real, so, inside the window (test compOk), it is the solution. Nothing else has to be shown.

## 7. HoldR cuts off v >= .052 [H + T]
HoldR in the letters: L (R + (l2+l3)(R+1) + l2 l3)^3 < (R - R l2 x02 + R l3 x03 + l2 x12 + l3 x13 - l2 l3 x23)^3. With S-sum = R(1 + om Ds), E-sum = R(1 + om De) and (1+x)^3 >= 1+3x this gives
   3 L (Ds - De) < ((1-L)/om)(1 + om De),   (1-L)/om = rho (1+t) J (L + x02^3)(x13^3-L).
[T] on v in [.052, .0887], |T| <= 1 the left side is larger: 8 boxes, all classes at once (the four signs are pins in the unit ball), unknown nh = 250 (R times the difference) - 1000 v + 52 > 0, room 1.49. So v <= .052.

## 8. The linear layer [H]
xi_k = (al_k, be_k) = the displacement of body k in units of the gaps. For a right side (pa_i, pb_i):  sum_j m'_j [ (S_ij - L) xi_ij - (3/2) S_ij x_ij^2 (b_ij al_ij + a_ij be_ij) X_ij ] = (pa_i, pb_i),  S_ij = eps_ij x_ij^3.
rotation th = (al_10 - be_10)/2, la = (al_10 + be_10)/2, then for k = 2, 3: sig_k + nu_k = al_k1 - th a_k, sig_k - nu_k = be_k1 + th b_k (the rotation (a, -b) is in the kernel).
REGULAR LETTERS:  S sig_2 = U + u W, S sig_3 = U - v W, S^2 nu_2 = S^2 G + u V, S^2 nu_3 = S^2 G - v V, V = W + c^2 Q, S la = om La.   k2 = (x12^3-L)/(1+t), k3 = (x13^3-L)/(1+t).
K20 = (1+s2)(U + uW + om La) + u (S^2 G + uV),  K21 = s2 (U + uW) + u (S^2 G + uV),  K30 = (1+s3)(U - vW + om La) - v (S^2 G - vV),  K31 = s3 (U - vW) - v (S^2 G - vV)   (= S <X, xi>).
X2 = -R (L+x02^3) om La + 3 R x02^5 (1+s2) K20 - 3 x12^5 s2 K21,   X3 = -R (L-x03^3) om La - 3 R x03^5 (1+s3) K30 - 3 x13^5 s3 K31.   ps_i = (pa_i+pb_i)/2, pn_i = (pa_i-pb_i)/2:
(S2) k2 U + X2 - 3 ue3 Q = S ps_2      (S3) k3 U + X3 + 3 ve2 Q = S ps_3
(N2) k2 G - u (3 R x02^5 K20 - 3 x12^5 K21) - 3 ue3 Q = pn_2     (N3) k3 G - v (3 R x03^5 K30 + 3 x13^5 K31) + 3 ve2 Q = pn_3
(Z0) (2+L) La + ve2 ((L+x02^3)(U+uW+om La) - 3 x02^5 (1+s2) K20) + ue3 ((L-x03^3)(U-vW+om La) + 3 x03^5 (1+s3) K30) = S ps_0/om.
First order: pa = 0, pb_i = - sum_j m'_j (f_i - f_j) =: -ph_i with f_0 = (mu+i) y0^3, f_1 = (1+i mu) y1^3, f_k = (s_k + i mu t_k) y_k^3.  So ps = -ph/2, pn = ph/2, and ph_0/om is bounded (hats).
SPLIT: U = S U1 + v U2, La = S La1 + v La2: v k3 (S2) + u k2 (S3) and (Z0) fall into a part with factor S and a part with factor v (the Q terms cancel in the first). 7 equations for U1 U2 La1 La2 W G Q:
the two parts of each, k3 (S2) - k2 (S3), (N2), (N3). The 2 x 2 matrix of (U1, La1) is the same as that of (U2, La2), its determinant is about -2.9 [T], so U, La of a solution always split.
Condition number of the 7 x 7 system <= 30 on the whole closed rectangle [N].
AugInjCore [H]: if a homogeneous solution existed, zero of the tile + eps times it would be a second zero in the tube. (Back from the letters 0 to the displacement 0: dz_0 = 0 and both centres of mass.)

## 9. H [H]
sum b_k dz_k = 0 becomes, times S^2/(m1 om) (T1 is used here a second time, it takes the rotation out of H):   Hh := S^2 Bh + v Ah = 0,  Fh = ve2 ph_2 + ue3 ph_3,
   Bh = Fh (U1 + G) - R om (ph_0/om) La1,    Ah = u (e2 ph_2 - e3 ph_3)(V + S W) + S Fh U2 - R om S (ph_0/om) La2.      S /= 0 and v > 0.
12 COMPLEX CLASSES [T]: over every box one direction d with Re(d Ah) < 0 and Re(d Bh) < 0, or Re(d Hh) < 0. 140 boxes in (T, v) (9 to 20 a class), smallest room 1.08.
Each box holds two tiles: positions and hats (15 unknowns, the small numbers are pins in the balls of 5), and all letters (24 unknowns, the small numbers are pins in the balls that the first tile gives, value = base + c^3 b).

## 10. The 4 real classes (s_k = t_k, so mu = 1): T4 alone [H, in Lean], and the boxes round the curve H = 0 [T]
Forcing f_k = (1+i) g_k, g_0 = y0^3, g_1 = y1^3, g_k = s_k y_k^3, all letters are (1+i) times real ones. Ah < 0 < Bh near T = 0, so H = 0 is a curve S^2 = -v Ah/Bh on each side of T = 0, through (0, 0).
ONE TEST FOR THE BOXES IN (T, v) ("window"): Re(i (b Bh + e Ah)) < 0 and Re(i Bh) < 0, and for a box round T = 0 also Re(-i Ah) < 0 and Re(-i (a Bh + e Ah)) < 0, whole numbers a, b, e = 8192. Then H = 0 gives a v < e S^2 < b v.
 47 outer boxes: e S^2 >= b v on the whole box, nothing is left.  22 inner boxes, 20 of them round T = 0: what is left is the window r0 <= r <= r1 for r = |S|/sqrt v (a between 57 and 7045, b between 134 and 12896).
NEW PARAMETERS THERE: v = x^2, S = r x. The point x = 0 is an inner point, both signs of T are one chart, wo := v/S^2 = 1/r^2 is a smooth letter. 45 boxes in (x, r).
SECOND ORDER in regular letters. First order displacements (gauge: body 0 fixed), all polynomials (NearDefs.lean):  Uh = U/S, Lh = La/S, S sig_2, S^2 nu_2, sig_3, nu_3, th = om tau, la = om Lh, pairs: S ka and S^4 nu with body 2.
The second order letters Ut = 4 S U2, Lt = 4 S La2, Wt = 4 S^3 W2, Gt = 4 S G2, Qt = 4 S^3 Q2 solve five linear equations (the layer of section 8 times powers of S), right sides P2s, P3s, P2n, P3n, P0s = polynomials of degree 2 in the first order.
T4 = 0 (`coreT4`, n5 = n0) divided by n0, with n = n0 P01^3 > 0, r_n^3 = 2n (r_n is real because P05 is real, from the energy field of the core):
   c0 + n (2 L c0 + om e1) - (1/2) M'^2 om rb1 n r_n^2 - (1/2) M'^4 L^2 (om/S^6) q8 n^3 = 0,     c0 = -4 R y0 (R g_0 + g_1 + l2 g_2 + l3 g_3)/L^2 (about -8).
[T] on every box in (x, r): q8 > 1/256, |rb1| <= 8, |e1| <= 40 (rooms at least 1.10). In all windows b <= 16384 = 2e, so S^2 <= 2v, and with v <= .0521, c^3 >= .8: S^6 <= 8 v^3 <= 10 om, so om/S^6 >= 1/10.
Then the left side is negative for every n > 0 (T4_sign): c0 < 0, 2 L c0 + om e1 <= -14, and with X = M'^2 r_n^2 the rest is at most n(-14 + X/10 - X^3/100000) < 0.
Each box in (x, r) holds ONE tile with 29 unknowns (T in place of S, 14 other position letters, U1 U2 La1 La2 W G Q, wo, the five second order letters, q8); its upper left block is a tile of the position system.

## 11. In Lean
All of this page is in Lean. `P32F.input32 : MinkK2.Vx.CaseOnF C127Asm.epsMT_pmmppp 1 (-1) 1 1 (-1) (fun _ => True)` and `P32F.partB : L32PartA.PartB`
are checked by the kernel with [propext, Classical.choice, Quot.sound] only. 262 boxes: 8 (section 7), 140 (section 9), 114 (section 10).
Lean names for every section, and the 14 places where a number of the page and the number in Lean differ (none touches the theorem): MAP.md. No statement marked [N] is used in the proof.

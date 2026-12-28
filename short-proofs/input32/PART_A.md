# Input 32, part A: T1 leaves only a thin strip (a proof by hand, no boxes)

Statement. Chain data with row pmmppp, Dziobek with sig < 0, areas of signs (+,-,+,+) and T1Poly (only its first two inequalities).
Units M = 1, lam = 1. d_kl := 1/|P_kl| (= sqrt((A_l-A_k)(B_l-B_k)) up to the factor |c0|, the same for all pairs). e = d01, x = d12, y = d13, z = d23, v = d02, w = d03.
Then x/e >= .617, y/e <= .70, .9995 <= e < 1, .998 <= m0/m1 <= 1.003, m2/m0 <= 1e-3, m3/m0 <= 1e-3 (round numbers for Lean).
Sharper, from the steps below: x/e >= .6175, y/e <= .6992, .9988 <= m0/m1 <= 1.0025, m2/m0 <= 7.32e-4, m3/m0 <= 9.1e-4.
True range (seen in numbers, not used): x/e .61804 to .63046, y/e .68766 to .69859, e .99971 to 1, m0/m1 1.0000003 to 1.000685.

Capitals are cubes of inverses: E = e^-3, X = x^-3, Y = y^-3, Z = z^-3, V = v^-3, W = w^-3.  F(d) = d^3/(1+d^3) = 1/(1+d^-3).
g_kl = A_l-A_k, g'_kl = B_l-B_k (> 0). alpha_k = -Del_k/Del_1 > 0 (k = 0,2,3), alpha0+alpha2+alpha3 = 1, alpha0 g01 = alpha2 g12 + alpha3 g13, the same with g'.

0. Dziobek: E, X, Y > 1 > W and  (E-1)(1+Z) = (1+V)(Y-1) = (1-W)(X-1).
   m1/m0 = (1+V)/(alpha0 (X-1)),  m2/m0 = (alpha2/alpha0) zeta,  m3/m0 = (alpha3/alpha0) eta,
   zeta = (E-1)/(X-1) = (1-W)/(1+Z),  eta = (E-1)/(Y-1) = (1+V)/(1+Z).
   Triangle (Cauchy-Schwarz for sqrt(g g')): e+x <= v, x+z <= y, e+y <= w.
1. y < e.  V < E and Z > Y, so (1+E)(Y-1) > (1+V)(Y-1) = (E-1)(1+Z) > (E-1)(1+Y), that is Y > E.   So x < y < e < 1. Put r = x/e, s = y/e.
2. eta <= F(y-x)/F(e+x).
3. A1 lies to the right of the centre of mass: m2 g12 + m3 g13 = (m0/alpha0)(alpha2 zeta g12 + alpha3 eta g13) <= m0 eta g01 (zeta <= eta), so A1c >= m0 g01 (1-eta) > 0,
   |A0c| < g01, A2c >= g12, A3c >= g13.
4. p_k = m_k/sqrt|A_kc|:  p3/p0 <= eta s^(-3/2),  p2/p0 <= zeta r^(-3/2),  m3/m0 <= eta/s,  m2/m0 <= zeta/r,
   (p1/p0)^2 <= (m1/m0)^2 (m1/m0 + m2/m0 + m3/m0 + eta)/(1-eta).
   (alpha3 g13 <= alpha0 g01 and alpha3 g13' <= alpha0 g01': m3/m0 <= eta min(rho,rho'), rho = g01/g13, rho rho' = s^-2, and min(rho,rho')^2 rho <= (rho rho')^(3/2).)
5. eta s^(-3/2) <= k(r) := F(1-r)/F(1+r).
   y^(-3/2) F(y-x) <= e^(-3/2) F(e-x): with a = y-x <= b = e-x, y/e >= a/b, and a^3 (1+b^3)^2 <= b^3 (1+a^3)^2 (difference (b^3-a^3)(1-a^3 b^3)).
   F(e(1-r))/F(e(1+r)) = ((1-r)/(1+r))^3 (1+e^3(1+r)^3)/(1+e^3(1-r)^3) grows with e, so its value at e = 1 is the largest.
6. zeta = r^3 (1-e^3)/(1-x^3) <= r^3.   So p2/p0 <= r^(3/2), m2/m0 <= r^2.
7. alpha0/(1-alpha0) >= min(g12,g13)/g01 = g12/g01 and >= g12'/g01', so >= r.  Hence
   m1/m0 <= (1+(e+x)^-3)(1+r)/(r (X-1)) <= M(r) := r^2 (1+(1+r)^3) / ((1+r)^2 (1-r^3))  (it grows with e).
8. FIRST CUT.  T1, first inequality p0 <= p1+p2+p3, gives  M^2 (M + r^2 + 2k) >= (1-k) (1-k-r^(3/2))^2.  This is FALSE for 0 < r <= .44
   (right side minus left side: room 1-Psi >= .123 r, Psi = k + r^1.5 + M sqrt((M+r^2+2k)/(1-k)) <= .946 at r = .44).  So r > .44.
9. SECOND CUT, r > .44. E-1 = eta (Y-1), eta <= F(y-x)/F(e+x), F(d) <= d^3 and Y-1 < y^-3, y-x <= y (1-r) (as y <= e), so E-1 <= (1-r)^3/F(e+x), then times e^3:
   1-e^3 <= ((1-r)/(1+r))^3 (1+(1+r)^3) <= .23443, e >= .9147, x >= .4024.
   Third product: Y-1 >= G (X-1), G = ((e+x)^3-1)/((e+x)^3+1), so y^3 <= x^3/(x^3+G(1-x^3)). The bound for y-x from this falls when x grows and when e grows,
   so it is taken at the smallest x and e: y-x <= .1304.  zeta <= F(y-x) <= .00222, E-1 <= .00222 (X-1): e >= .9896.
   Once more: y-x <= .1031, F <= .0011, e >= .9959.  Now p2/p0 <= .0038, p3/p0 <= .0051, T1 gives m1/m0 >= .991, so M(r) >= .991, r >= .616.
   Once more with r >= .616: y-x <= .07667, F <= 4.505e-4, e >= .9995, m2/m0 <= 7.313e-4, m3/m0 <= 9.1e-4, m1/m0 >= .9975, r >= .6175 (limit value: the golden ratio .6180).
10. T1, second inequality p1 <= p0+p2+p3: (m0/m1)^(3/2) >= 1 - (m2+m3)/m1, so m0/m1 >= .9988; and alpha0/(1-alpha0) <= s, so
   m0/m1 <= (1+s)^2 (1-s^3 e^3)/(s^2 ((1+s)^3 e^3 - 1)), hence s <= .6992 (exact consequence .69906, limit value .6984).
   One more round of step 9 from e >= .9995, r >= .61757: y-x <= .07553, F <= 4.307e-4, e >= .999533, m2/m0 <= 6.98e-4, m3/m0 <= 8.63e-4, m1/m0 >= .9978, r >= .61759, m0/m1 >= .99895, s <= .69899.

What it says: only body 0 or body 1 can dominate T1 (steps 4 to 6 bound p2 and p3 against p0), and where neither does, m0 = m1 up to .0025.

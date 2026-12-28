// rel_env_v2.h : the energy test RELATIVE TO THE PAIR (1,3) IN THE ORDER OF THE LEAN BOOLEAN U0AN.G.crI (CCHD.EnRelB1, olean f7f34b9cc28c00e4, theorem cr_testR : BoxT1 C sg (crR c rd sg C.cls) EnPt).
// For blocks with a light body 2 and a much lighter body 5 (charts DC1, r2 -> 0). Same input as freeBox (numbers D_ij without the root, Y = the number under the root, w^2 = 1/Y, d_ij = w D_ij).
// al = r2 (D12 + r3 D23) / (r3 D13), be = r2 (1/D12^2 + r3/D23^2) D13^2 / r3, ga = r2 (1 + r3) / r3, nn = |(1 + r2 e + r3 f) / (r3 D13)|^2, yy = |Y|^2 :
// first test Re( 100 (6 ga - 3 ga^2 - 4 al - 2 be - 4 |al|^2 - |be|^2) - r2 (3 + 4 nn + 2 nn yy + yy) ) > 0
// second test 16 tau^6 r2^10 > 10^8 |kappa|^4 |K|^2 |P1|^2 (1 + tau^2)^2 third test r2 < 100.
// Returns the formula n = 0 / 1 of kappa (= the certificate number of the Lean leaf) or -1. Change against rel_env.h: |be|^2 instead of 2 |be|^2, 3 instead of 2 + 3 bb, no test ga + r2 s/(100 r3) <= 1, the factor 100 multiplied out.
#pragma once
static long NR0 = 0, NRa = 0, NRb = 0, NRc = 0;
static int relBox(Inp i, const W &Y, D mar = 2e-3) {
  G R1 = gpar(1), R2 = gmul(R1, R1), iR2 = grcp(R2); if (iR2.bad || Y.a.bad) return -1;
  auto cq = [&](W &x) { int q = x.q; while (q >= 2) { x.a = gmul(x.a, R2); q -= 2; } while (q <= -2) { x.a = gmul(x.a, iR2); q += 2; } if (q) x.a = gbad(); x.q = 0; };
  for (W *p : {&i.r2, &i.r3, &i.ir2, &i.a2, &i.ia2, &i.a3, &i.ia3, &i.e, &i.ie, &i.f, &i.iff, &i.d12, &i.d13, &i.d23}) cq(*p);
  W T = wv(gpar(2)), jt = wv(gcst(0, 1)) * T, x2 = i.ia2 * i.ia2, x3 = i.ia3 * i.ia3, y2 = (i.a2 * i.a2) * (i.ie * i.ie), y3 = (i.a3 * i.a3) * (i.iff * i.iff), w2 = K(1) - x2, w3 = K(1) - x3, xx = x2 - x3, s12 = i.d12 * i.d12, s13 = i.d13 * i.d13, s23 = i.d23 * i.d23;
  W g12 = s12 * i.d12, g13 = s13 * i.d13, g23 = s23 * i.d23, q2 = inv(w2 * s12), q3 = inv(w3 * s13), yy = inv(xx * s23), e2 = i.e * i.e, f2 = i.f * i.f, e31 = e2 * i.e - K(1), f31 = f2 * i.f - K(1);
  W c1 = i.r2 * (g12 * w2) + i.r3 * (g13 * w3), h1 = i.r2 * (g12 * q2) + i.r3 * (g13 * q3), h2 = i.r3 * (g23 * yy) - g12 * q2, h3 = g13 * q3 + i.r2 * (g23 * yy);
  W ig = inv(i.e + i.a2), ih = inv(i.f - i.a3), X = i.r2 * i.a2, Z = i.r3 * i.a3, X0 = jt - K(1), r2c = i.r2 * (i.r2 * i.r2), r3c = i.r3 * (i.r3 * i.r3), ir3 = inv(i.r3), id = inv(i.d13); if (ig.a.bad || ih.a.bad || ir3.a.bad || id.a.bad) return -1;
  W i12 = inv(s12), i23 = inv(s23), al = (i.r2 * (i.d12 + i.r3 * i.d23)) * (id * ir3), be = (i.r2 * (i12 + i.r3 * i23)) * (s13 * ir3), ga = (i.r2 * (K(1) + i.r3)) * ir3;
  W N = ((K(1) + i.r2 * i.e) + i.r3 * i.f) * (id * ir3), nn = N * feCj(N), Yy = Y * feCj(Y);
  W U = K(100) * ((((K(6) * ga - K(3) * (ga * ga)) - K(4) * al) - K(2) * be) - (K(4) * (al * feCj(al)) + be * feCj(be))) - i.r2 * ((K(3) + K(4) * nn) + (K(2) * (nn * Yy) + Yy)), U1 = K(100) - i.r2;
  if (U.a.bad || U1.a.bad) { _Pragma("omp atomic") NRc++; return -1; }
  if (!(glo(U.a) > mar * gsz(U.a) + 1e-20 && glo(U1.a) > 1e-9)) { _Pragma("omp atomic") NRa++; return -1; }
  W Kq = ((i.r2 * x2) * (e2 * ((e2 + i.e * i.a2) + i.a2 * i.a2))) * (ig * q2) + ((i.r3 * x3) * (f2 * ((f2 - i.f * i.a3) + i.a3 * i.a3))) * (ih * q3);
  W P1 = (K(1) - jt) * ((X + X0) * (Z * Z + r3c)) - (K(1) + jt) * ((Z + jt) * (X0 * X0 + r2c)), t2 = T * T, t3 = T * t2, o = K(1) + t2, r5 = r2c * (i.r2 * i.r2), L = K(16) * ((t3 * t3) * (r5 * r5)), KP = ((Kq * feCj(Kq)) * (P1 * feCj(P1))) * (o * o);
  for (int n = 0; n < 2; n++) {
    W iD = inv(n == 0 ? e31 * y2 : f31 * y3 - e31 * y2); if (iD.a.bad) continue; W kp = (n == 0 ? (h1 - h2) - c1 * q2 : (h2 + h3) + (-(c1 * yy))) * iD, k2 = kp * feCj(kp);
    W V = L - (K(100000000) * (k2 * k2)) * KP;
    if (!V.a.bad && glo(V.a) > mar * gsz(V.a) + 1e-20) { _Pragma("omp atomic") NR0++; return n; } }
  _Pragma("omp atomic") NRb++;
  return -1; }

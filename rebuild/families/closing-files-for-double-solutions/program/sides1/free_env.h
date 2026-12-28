// free_env.h : the energy test WITHOUT THE ROOT of U0AN.EnFreeB1 (frR) on a small box of a chart with a common root, CLASS 0 (DC1, DC2, DM1, DM2 of mix2), for the engines over node_ar.h / node_prog.h.
// Input: the chart's input WITHOUT the root (d12, d13, d23 = the numbers D_ij, side sign in them; weights in r allowed) and the number Y under the root (w^2 = 1 / Y). tau = gpar(2).
// Returns the formula n = 0 / 1 of kappa = the certificate of the box, or -1. Order of the operations as in Lean (noR first). Needs nothing else: no root, no label, no network.
#pragma once
static inline W feCj(const W &a) { W r = a; for (int k = 0; k < 10; k++) r.a.y[k] = -r.a.y[k]; return r; }
static int freeBox(Inp i, const W &Y, D mar = 2e-3) {
  G R1 = gpar(1), R2 = gmul(R1, R1), iR2 = grcp(R2); if (iR2.bad || Y.a.bad) return -1;
  auto cq = [&](W &x) { int q = x.q; while (q >= 2) { x.a = gmul(x.a, R2); q -= 2; } while (q <= -2) { x.a = gmul(x.a, iR2); q += 2; } if (q) x.a = gbad(); x.q = 0; };
  for (W *p : {&i.r2, &i.r3, &i.ir2, &i.a2, &i.ia2, &i.a3, &i.ia3, &i.e, &i.ie, &i.f, &i.iff, &i.d12, &i.d13, &i.d23}) cq(*p);
  W T = wv(gpar(2)), jt = wv(gcst(0, 1)) * T, x2 = i.ia2 * i.ia2, x3 = i.ia3 * i.ia3, y2 = (i.a2 * i.a2) * (i.ie * i.ie), y3 = (i.a3 * i.a3) * (i.iff * i.iff), w2 = K(1) - x2, w3 = K(1) - x3, xx = x2 - x3, s12 = i.d12 * i.d12, s13 = i.d13 * i.d13, s23 = i.d23 * i.d23;
  W g12 = s12 * i.d12, g13 = s13 * i.d13, g23 = s23 * i.d23, q2 = inv(w2 * s12), q3 = inv(w3 * s13), yy = inv(xx * s23), e2 = i.e * i.e, f2 = i.f * i.f, e31 = e2 * i.e - K(1), f31 = f2 * i.f - K(1);
  W r23 = i.r2 + i.r3, s = K(1) + r23, q = r23 + i.r2 * i.r3, s2 = s * s, q6 = (q * q) * q, c1 = i.r2 * (g12 * w2) + i.r3 * (g13 * w3), h1 = i.r2 * (g12 * q2) + i.r3 * (g13 * q3), h2 = i.r3 * (g23 * yy) - g12 * q2, h3 = g13 * q3 + i.r2 * (g23 * yy);
  W E1 = i.r2 * (x2 * q2) + i.r3 * (x3 * q3), E2 = E1 * feCj(E1), ig = inv(i.e + i.a2), ih = inv(i.f - i.a3), X = i.r2 * i.a2, Z = i.r3 * i.a3, X0 = jt - K(1), r2c = i.r2 * (i.r2 * i.r2), r3c = i.r3 * (i.r3 * i.r3); if (ig.a.bad || ih.a.bad) return -1;
  W Kq = ((i.r2 * x2) * (e2 * ((e2 + i.e * i.a2) + i.a2 * i.a2))) * (ig * q2) + ((i.r3 * x3) * (f2 * ((f2 - i.f * i.a3) + i.a3 * i.a3))) * (ih * q3);
  W P1 = (K(1) - jt) * ((X + X0) * (Z * Z + r3c)) - (K(1) + jt) * ((Z + jt) * (X0 * X0 + r2c)), t2 = T * T, t3 = T * t2, o = K(1) + t2, L = (K(16) * (s2 * s2)) * ((t3 * t3) * (r2c * r2c)), KP = ((Kq * feCj(Kq)) * (P1 * feCj(P1))) * (o * o);
  for (int n = 0; n < 2; n++) {
    W iD = inv(n == 0 ? e31 * y2 : f31 * y3 - e31 * y2); if (iD.a.bad) continue; W kp = (n == 0 ? (h1 - h2) - c1 * q2 : (h2 + h3) + (-(c1 * yy))) * iD, Gq = c1 + kp * Y, G2 = Gq * feCj(Gq), k2 = kp * feCj(kp);
    W U = q6 * q6 - (G2 * G2) * (s2 * ((E2 * E2) * E2)), V = L - (K(81) * (k2 * k2)) * KP;
    if (!U.a.bad && !V.a.bad && glo(U.a) > mar * gsz(U.a) + 1e-20 && glo(V.a) > mar * gsz(V.a) + 1e-20) return n; }
  return -1; }

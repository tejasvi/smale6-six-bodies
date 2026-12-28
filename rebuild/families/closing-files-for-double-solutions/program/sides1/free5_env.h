// free5_env.h : the free test with the EXACT mass of body 5: v2 K P1 = 2 P0 (class law of class 0) and kappa^2 = m^2 v2 at a real end, so kappa^2 K P1 = 2 m^2 P0; Im (P0 / X0^2) = - 2 tau^3 r2^3 / (1 + tau^2)^2, X0 = i tau - 1:
// 4 m^2 tau^3 r2^3 = - Im( kappa^2 K P1 conj(X0)^2 ). m <= c s0 follows from 4 c^2 s0^2 tau^3 r2^3 + Im( kappa^2 K P1 conj(X0)^2 ) > 0.
// res 0 / 1 : formula n = res: energy number <= 1 for every m (as freeBox) and that inequality with c = 1/3 (U0AN.EnFreeB2.fmR, class 0 only; the kernel also asks tau > 0); res 6 / 7 : mass rule, formula res - 6, number F2Q = q (HvC.mass of U0AN.HvBoxV1)
#pragma once
static thread_local W F2F; static thread_local int F2W = 0; static thread_local D F2Q = 0; 
static int freeBox2(Inp i, const W &Y, D mar = 2e-3) {
  F2W = 4; F2F = Y; G R1 = gpar(1), R2 = gmul(R1, R1), iR2 = grcp(R2); if (iR2.bad || Y.a.bad) return -1;
  auto cq = [&](W &x) { int q = x.q; while (q >= 2) { x.a = gmul(x.a, R2); q -= 2; } while (q <= -2) { x.a = gmul(x.a, iR2); q += 2; } if (q) x.a = gbad(); x.q = 0; };
  for (W *p : {&i.r2, &i.r3, &i.ir2, &i.a2, &i.ia2, &i.a3, &i.ia3, &i.e, &i.ie, &i.f, &i.iff, &i.d12, &i.d13, &i.d23}) cq(*p);
  W T = wv(gpar(2)), jt = wv(gcst(0, 1)) * T, x2 = i.ia2 * i.ia2, x3 = i.ia3 * i.ia3, y2 = (i.a2 * i.a2) * (i.ie * i.ie), y3 = (i.a3 * i.a3) * (i.iff * i.iff), w2 = K(1) - x2, w3 = K(1) - x3, xx = x2 - x3, s12 = i.d12 * i.d12, s13 = i.d13 * i.d13, s23 = i.d23 * i.d23;
  W g12 = s12 * i.d12, g13 = s13 * i.d13, g23 = s23 * i.d23, q2 = inv(w2 * s12), q3 = inv(w3 * s13), yy = inv(xx * s23), e2 = i.e * i.e, f2 = i.f * i.f, e31 = e2 * i.e - K(1), f31 = f2 * i.f - K(1);
  W r23 = i.r2 + i.r3, s = K(1) + r23, q = r23 + i.r2 * i.r3, s2 = s * s, q6 = (q * q) * q, c1 = i.r2 * (g12 * w2) + i.r3 * (g13 * w3), h1 = i.r2 * (g12 * q2) + i.r3 * (g13 * q3), h2 = i.r3 * (g23 * yy) - g12 * q2, h3 = g13 * q3 + i.r2 * (g23 * yy);
  W E1 = i.r2 * (x2 * q2) + i.r3 * (x3 * q3), E2 = E1 * feCj(E1), ig = inv(i.e + i.a2), ih = inv(i.f - i.a3), X = i.r2 * i.a2, Z = i.r3 * i.a3, X0 = jt - K(1), r2c = i.r2 * (i.r2 * i.r2), r3c = i.r3 * (i.r3 * i.r3); if (ig.a.bad || ih.a.bad) return -1;
  W Kq = ((i.r2 * x2) * (e2 * ((e2 + i.e * i.a2) + i.a2 * i.a2))) * (ig * q2) + ((i.r3 * x3) * (f2 * ((f2 - i.f * i.a3) + i.a3 * i.a3))) * (ih * q3);
  W P1 = (K(1) - jt) * ((X + X0) * (Z * Z + r3c)) - (K(1) + jt) * ((Z + jt) * (X0 * X0 + r2c)), P0 = (X0 * X0 + r2c) * (jt * jt) + r3c * (X0 * X0), L = (s2 * s2) * (P0 * feCj(P0)), KP = (Kq * feCj(Kq)) * (P1 * feCj(P1)); int res = -1;
  auto pos = [&](const W &a) { return !a.a.bad && glo(a.a) > mar * gsz(a.a) + 1e-20; }; auto keep = [&](const W &a, int w) { if (w <= F2W) { if (w < F2W || F2F.a.bad || glo(a.a) / gsz(a.a) > glo(F2F.a) / gsz(F2F.a)) F2F = a; F2W = w; } };
  for (int n = 0; n < 2; n++) {
    W iD = inv(n == 0 ? e31 * y2 : f31 * y3 - e31 * y2); if (iD.a.bad) continue; W kp = (n == 0 ? (h1 - h2) - c1 * q2 : (h2 + h3) + (-(c1 * yy))) * iD, Gq = c1 + kp * Y, G2 = Gq * feCj(Gq), k2 = kp * feCj(kp), k4 = (k2 * k2) * KP;
    W cI = wv(gcst(0, -1)), z1 = (kp * kp) * feCj(Y), zi = cI * z1; { bool ok = false; for (D qq : {0., 1., -1., .25, -.25, 4., -4., 16., -16., 64., -64.}) if (pos(zi * wv(gcst(qq)) - z1)) { F2Q = qq; ok = true; break; } if (ok) { res = 6 + n; break; } }     // the mass is not real and positive
    W U = q6 * q6 - (G2 * G2) * (s2 * ((E2 * E2) * E2)), Nm = cI * ((((kp * kp) * Kq) * P1) * (feCj(X0) * feCj(X0))), B0 = (K(4) * s2) * ((T * (T * T)) * r2c), V = B0 + K(9) * Nm;
    if (!pos(U)) { keep(U, 1); continue; } if (pos(V)) { res = n; break; }
    keep(V, 2); }
  return res; }

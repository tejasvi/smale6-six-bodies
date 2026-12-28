// heavy_env.h : the energy test for a HEAVY body 5 WITHOUT THE ROOT on a small box of a chart with a common root, EVERY CLASS. Input as freeBox (free_env.h).
// la / mu = 1 + c1 / (kappa Y) = G / (kappa Y); E = 1 + r2 / e^2 + r3 / f^2; accepted if |G|^4 |E|^6 (121/120)^2 <= |kappa Y|^4 s^6, |kappa|^2 >= 14400 s^2 |Y| (squared), Im( (G / (kappa Y))^2 E^3 ) /= 0.
// Returns 2 n + (0: Im > 0, 1: Im < 0) = certificate, or -1; why: 1 size, 2 mass, 3 phase, 4 inverse
#pragma once
static thread_local W HF; static thread_local D HQ = 0; static thread_local int HWHY = 0; static thread_local D HMX[3];
static int heavyBox(Inp i, const W &Y, D mar = 1e-2) {
  G R1 = gpar(1), R2 = gmul(R1, R1), iR2 = grcp(R2); HWHY = 4; if (iR2.bad || Y.a.bad) return -1;
  auto cq = [&](W &x) { int q = x.q; while (q >= 2) { x.a = gmul(x.a, R2); q -= 2; } while (q <= -2) { x.a = gmul(x.a, iR2); q += 2; } if (q) x.a = gbad(); x.q = 0; };
  for (W *p : {&i.r2, &i.r3, &i.ir2, &i.a2, &i.ia2, &i.a3, &i.ia3, &i.e, &i.ie, &i.f, &i.iff, &i.d12, &i.d13, &i.d23}) cq(*p);
  W x2 = i.ia2 * i.ia2, x3 = i.ia3 * i.ia3, y2 = (i.a2 * i.a2) * (i.ie * i.ie), y3 = (i.a3 * i.a3) * (i.iff * i.iff), w2 = K(1) - x2, w3 = K(1) - x3, xx = x2 - x3, s12 = i.d12 * i.d12, s13 = i.d13 * i.d13, s23 = i.d23 * i.d23;
  W g12 = s12 * i.d12, g13 = s13 * i.d13, g23 = s23 * i.d23, q2 = inv(w2 * s12), q3 = inv(w3 * s13), yy = inv(xx * s23), e31 = (i.e * i.e) * i.e - K(1), f31 = (i.f * i.f) * i.f - K(1);
  W s = K(1) + (i.r2 + i.r3), s2 = s * s, c1 = i.r2 * (g12 * w2) + i.r3 * (g13 * w3), h1 = i.r2 * (g12 * q2) + i.r3 * (g13 * q3), h2 = i.r3 * (g23 * yy) - g12 * q2, h3 = g13 * q3 + i.r2 * (g23 * yy);
  W E = K(1) + (i.r2 * (i.ie * i.ie) + i.r3 * (i.iff * i.iff)), E2 = E * feCj(E), Y2 = Y * feCj(Y); int why = 4, res = -1;
  for (int n = 0; n < 2; n++) {
    W iD = inv(n == 0 ? e31 * y2 : f31 * y3 - e31 * y2); if (iD.a.bad) continue; W kp = (n == 0 ? (h1 - h2) - c1 * q2 : (h2 + h3) + (-(c1 * yy))) * iD, kY = kp * Y, Gq = c1 + kY, G2 = Gq * feCj(Gq), k2 = kp * feCj(kp), kY2 = kY * feCj(kY);
    auto pos = [&](const W &a) { return !a.a.bad && glo(a.a) > mar * gsz(a.a) + 1e-20; };
    { W zm = (kp * kp) * feCj(Y), zi = wv(gcst(0, -1)) * zm; bool ok = false; for (D q : {0., 1., -1., .25, -.25, 4., -4., 16., -16., 64., -64.}) if (pos(zi * wv(gcst(q)) - zm)) { HQ = q; ok = true; break; } if (ok) { res = 4 + n; break; } }     // the mass m5/m1 is not real and positive on the box
    W U = ((kY2 * kY2) * ((s2 * s2) * s2)) * K(14400) - ((G2 * G2) * ((E2 * E2) * E2)) * K(14641), V = k2 * k2 - (((s2 * s2) * Y2) * K(14400)) * K(14400);
    auto keep = [&](const W &a, int w) { if (w <= why) { if (w < why || HF.a.bad || glo(a.a) / gsz(a.a) > glo(HF.a) / gsz(HF.a)) HF = a; why = w; } };
    if (!pos(U)) { keep(U, 1); if (O.verb == 10) printf("size n %d U %.4g +- %.4g | V %.4g\n", n, U.a.x[0], gsz(U.a) - fabs(U.a.x[0]), glo(V.a) / gsz(V.a)); continue; } if (!pos(V)) { keep(V, 2); continue; }
    W Z = (Gq * Gq) * (feCj(kY) * feCj(kY)) * ((E * E) * E), z1 = (kp * kp) * feCj(Y), cI = wv(gcst(0, -1)), a = cI * Z, b = cI * z1; if (a.a.bad || b.a.bad) { keep(Z, 3); continue; }   // Re a = Im Z, Re b = Im (kappa^2 / Y) |Y|^2 = 0 at a real mass
    D best = -1e300, bq = 0; W bw = a; for (int t = 0; t < 4; t++) { D q = t == 0 ? 0 : b.a.x[t] != 0 ? -a.a.x[t] / b.a.x[t] : 0; if (!std::isfinite(q)) continue; q = std::nearbyint(q * 1048576.) / 1048576.; W m = a + b * wv(gcst(q)); for (int sg = 0; sg < 2; sg++) { W mm = sg ? -m : m; D v = glo(mm.a) / gsz(mm.a); if (v > best) { best = v; bq = q; bw = mm; res = 2 * n + sg; } } }
    if (pos(bw)) { HQ = bq; break; } res = -1; keep(bw, 3); }
  HWHY = res >= 0 ? 0 : why; return res; }

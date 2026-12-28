// en2d_env.h : rule EN2 = ENERGY AND FIRST END RELATION TOGETHER, root-free, label-free, outer mass free: one point test for charts with a common root, class 0.
// C MIRROR OF THE LEAN BOOLEAN CCHD.en2I (same operations in the same order). Replaces en2c_env.h (there the test of the sign choices was missing).
// d_ij = m D_ij, m^2 v = 1, mu = m5/m1 = k m > 0, 1/m1 = m^3 G, Y1/m1 = m^3 Z1, N = k^2 K P1 conj(X0)^2, X0 = i t - 1: 4 mu^2 t^3 r2^3 = - Im N.
// sm = 1 : - Im N < 0 on the box: no real mass of body 5.
// sm = 0 : (S) sign choices: Re Z > 0 | Re Z < 0 | |1 - X - Z|^2 > 10^4 |v K|^2 | mL^2 |1 - X - Z|^2 > 10^4 K2^2 |K|^2, X = r2 a2, Z = r3 a3; (L) S0^2 t^3 r2^3 > 144 (- Im N); (H) (1 + h)^6 P0^6 > |G|^4 |E1|^6 S0^2;
// caps K2, G2, W2, J2, E2 (upper), X2, Z2, S2, mL (lower); (U1) Z2 mL^3 > 4 t^2 J2 K2^3; (U2) mL^2 X2 > 4 E2 K2;
// (U3) 419904 (2 (1 - t^2))^6 S2^6 X2^3 Z2^3 mL^15 > 5971968 K2^9 G2^2 W2^6 ( (4 + 2 t)^12 S0^2 N^6 + 419904 t^2 (4 + 2 t)^6 N^8 ), N = (5/8) h S0.
#pragma once
struct En2C { int n, sm, zs; D h, c[8]; int mm; D mL; int mp, mq; };          // c = K2 G2 W2 J2 E2 X2 Z2 S2
static long NV[16] = {0}; static const char *NVn[16] = {"ok", "sign", "input", "kappa", "light", "energy", "inverse", "caps", "mass", "U1", "U2", "U3", "choice", "", "", ""};
static inline W KD_(D c) { return wv(gcst(c)); }
static inline D w_up_(const W &x) { return x.a.bad ? 1e300 : -glo(gneg(x.a)); }
static inline bool rp_(const W &d) { return !d.a.bad && glo(d.a) > 1e-9 * gsz(d.a) + 1e-22; }
static int FM5 = 0; static long NFM = 0;      // FM5 = 1: also the exact mass test (Hoelder number at most 1, 3 m5 < S0), return value 10 + n
static thread_local D SM5[3] = {0, 0, 0};       // spread of the exact mass over the three axes, a hint for the splitting when the rule fails
static int en2d(Inp i, const W &Y0, const D *lo, En2C *C = nullptr, const char **why = nullptr) {
  auto no = [&](int k) { _Pragma("omp atomic") NV[k]++; if (why) *why = NVn[k]; return -1; };
  if (!(lo[2] > 0) || Y0.a.bad) return no(2); G R1 = gpar(1), R2 = gmul(R1, R1), iR2 = grcp(R2); if (iR2.bad) return no(2);
  auto cq = [&](W &x) { int q = x.q; while (q >= 2) { x.a = gmul(x.a, R2); q -= 2; } while (q <= -2) { x.a = gmul(x.a, iR2); q += 2; } if (q) x.a = gbad(); x.q = 0; };
  for (W *p : {&i.r2, &i.r3, &i.ir2, &i.a2, &i.ia2, &i.a3, &i.ia3, &i.e, &i.ie, &i.f, &i.iff, &i.d12, &i.d13, &i.d23}) cq(*p); W Y = Y0; cq(Y);
  auto n2 = [](const W &x) { return x * feCj(x); };
  W T = wv(gpar(2)), cI = wv(gcst(0, 1)), jt = cI * T, x2 = i.ia2 * i.ia2, x3 = i.ia3 * i.ia3, y2 = (i.a2 * i.a2) * (i.ie * i.ie), y3 = (i.a3 * i.a3) * (i.iff * i.iff), w2 = K(1) - x2, w3 = K(1) - x3, xx = x2 - x3, s12 = i.d12 * i.d12, s13 = i.d13 * i.d13, s23 = i.d23 * i.d23;
  W g12 = s12 * i.d12, g13 = s13 * i.d13, g23 = s23 * i.d23, q2 = inv(w2 * s12), q3 = inv(w3 * s13), e2 = i.e * i.e, f2 = i.f * i.f, e3 = e2 * i.e, f3 = f2 * i.f, r23 = i.r2 + i.r3, S0 = K(1) + r23, P0 = r23 + i.r2 * i.r3;
  W cc = i.r2 * (g12 * w2) + i.r3 * (g13 * w3), h1 = i.r2 * (g12 * q2) + i.r3 * (g13 * q3), E1 = i.r2 * (x2 * q2) + i.r3 * (x3 * q3), ig = inv(i.e + i.a2), ih = inv(i.f - i.a3); if (ig.a.bad || ih.a.bad) return no(6);
  W Kq = ((i.r2 * x2) * (e2 * ((e2 + i.e * i.a2) + i.a2 * i.a2))) * (ig * q2) + ((i.r3 * x3) * (f2 * ((f2 - i.f * i.a3) + i.a3 * i.a3))) * (ih * q3), X = i.r2 * i.a2, Z = i.r3 * i.a3, X0 = jt - K(1), r2c = i.r2 * (i.r2 * i.r2), r3c = i.r3 * (i.r3 * i.r3);
  W P1 = (K(1) - jt) * ((X + X0) * (Z * Z + r3c)) - (K(1) + jt) * ((Z + jt) * (X0 * X0 + r2c)), t2 = T * T, t3 = T * t2, xc = feCj(X0), d = t3 * r2c;
  // kappa: formulas 0, 1 of the masses
  W u2 = inv(w2 * s12), u3 = inv(w3 * s13), yy = inv(xx * s23), e31 = e3 - K(1), f31 = f3 - K(1), h2 = i.r3 * (g23 * yy) - g12 * u2, h3 = g13 * u3 + i.r2 * (g23 * yy);
  int bk = 3; auto up = [&](int k) { bk = std::max(bk, k); };
  int zs = rp_(Z) ? 0 : rp_(-Z) ? 1 : -1;
  for (int n = 0; n < 2; n++) { W iD = inv(n == 0 ? e31 * y2 : f31 * y3 - e31 * y2); if (iD.a.bad) continue; W k = (n == 0 ? (h1 - h2) - cc * u2 : (h2 + h3) + (-(cc * yy))) * iD; if (k.a.bad) continue;
    W kv = k * Y, G_ = cc + kv, N = (((k * k) * Kq) * P1) * (xc * xc), iN = cI * N;
    { W hm = iN; SM5[0] = SM5[1] = SM5[2] = 0; smr(hm, SM5); }
    if (rp_(-iN)) { if (C) { *C = En2C(); C->n = n; C->sm = 1; } _Pragma("omp atomic") NV[1]++; return n; }
    if (FM5) { W p2 = P0 * P0, GG = n2(G_), EE = n2(E1); if (rp_((p2 * p2) * p2 - ((GG * GG) * ((EE * EE) * EE)) * (S0 * S0)) && rp_((K(4) * (S0 * S0)) * d - K(9) * iN)) { _Pragma("omp atomic") NFM++; return 10 + n; } }
    if (!rp_((S0 * S0) * d - K(144) * iN)) { up(4); continue; }
    W nQ = n2((K(1) - X) - Z), nK = n2(Kq); int zz = zs >= 0 ? zs : rp_(nQ - K(10000) * (n2(Y) * nK)) ? 2 : 3;      // 3: tested below with |v| = |k|^2 / mu^2 <= K2 / mL
    W P2 = P0 * P0, P6 = (P2 * P2) * P2, GG = n2(G_), EE = n2(E1), EL = ((GG * GG) * ((EE * EE) * EE)) * (S0 * S0); D h = -1; for (int kk = 14; kk >= 4 && h < 0; kk--) for (D q : {1., 1.5}) { D hh = q * exp2(-kk); if (h < 0 && hh <= .1) { W H = K(1) + KD_(hh), H2 = H * H; if (rp_(((H2 * H2) * H2) * P6 - EL)) h = hh; } }
    if (h < 0) { W H = K(1) + KD_(.099609375), H2 = H * H; if (rp_(((H2 * H2) * H2) * P6 - EL)) h = .099609375; } if (h < 0) { up(5); continue; }
    W iy2 = inv(y2), iy3 = inv(y3), iw2 = inv(w2), iw3 = inv(w3), ixx = inv(xx), ir3 = inv(i.r3), s5 = (i.r2 * (q2 * (e2 * ig + i.e * ((K(1) + y2) * (iy2 * iy2)))) + i.r3 * (q3 * (f2 * ih + i.f * ((K(1) + y3) * (iy3 * iy3))))) - Kq, is5 = inv(s5); if (is5.a.bad) { up(6); continue; }
    W fe = f3 - e3, Xx = (fe * fe) * is5, S3 = i.r3 * x3, o2 = i.r2 * (i.e * (iy2 * iy2)), o3 = i.r3 * (i.f * (iy3 * iy3)), O12 = i.r2 * ((s12 * g12) * (w2 * w2)), O13 = i.r3 * ((s13 * g13) * (w3 * w3)), O23 = (i.r2 * i.r3) * ((s23 * g23) * (xx * xx)), a22 = i.a2 * i.a2, a32 = i.a3 * i.a3;
    W Wn = (i.a2 * a22) * (K(1) + jt) - (K(1) - jt), Jn = K(1) + (i.r2 * (e3 * y2) + i.r3 * (f3 * y3)), kvi = kv * is5, p12 = O12 + kvi * o2, p13 = O13 + kvi * o3, p23 = O23 + kvi * (o2 * o3), q5 = (k * fe) * is5;
    W Q2 = ((K(2) * G_ + g12) + (r23 * g23 + kv * e3)) + o2 * q5, Q3 = o3 * q5 - ((K(2) * G_ + g13) + (r23 * g23 + kv * f3)), Dl = p12 * p13 + p23 * (p12 + p13), iDl = inv(Dl); if (iDl.a.bad) { up(6); continue; }
    W F3 = (((Q2 * Q2) * (p13 + p23) + (K(2) * (Q2 * Q3)) * p23) + (Q3 * Q3) * (p12 + p23)) * iDl;
    W E0 = (K(9) * ((i.ir2 * (i.d12 * (iw2 * iw2)) + ir3 * (i.d13 * (iw3 * iw3))) + ((r23 * r23) * (i.ir2 * ir3)) * (i.d23 * (ixx * ixx))) + K(9) * (k * (i.ir2 * (i.e * (a22 * a22)) + ir3 * (i.f * (a32 * a32))))) - F3, Z1 = Y * h1 - cc;
    W nn[8] = {n2(k), GG, n2(Wn), n2(Jn), n2(E0), n2(Xx), n2(Z1), n2(S3)}, cp[8]; D c[8]; W nY = n2(Y), dd = d;
    // one attempt: sl = room of the caps against the ranges of this engine, hh = room of the energy; 0 = accepted, else the reason
    auto att = [&](D sl, D hh) -> int { D u1 = 1 + sl, l1 = 1 / (1 + sl); int bs = 7;
      for (int j = 0; j < 8; j++) { c[j] = j < 5 ? w_up_(nn[j]) * u1 + 1e-15 : glo(nn[j].a) * l1 - 1e-15; if (!(c[j] > 0 && c[j] < 1e60)) return 7; cp[j] = wv(gcst(c[j]), nn[j].p, nn[j].q); if (!rp_(j < 5 ? cp[j] - nn[j] : nn[j] - cp[j])) return 7; }
      for (int mm = 0; mm < 2; mm++) { D mL; int mp, mq = 0; auto up = [&](int q_) { bs = std::max(bs, q_); };
        if (mm == 0) { W m2 = iN * inv(K(4) * dd); if (m2.a.bad || !(glo(m2.a) > 0)) { up(8); continue; } mL = glo(m2.a) * l1 - 1e-15; mp = m2.p; } else { D a = glo(nn[0].a), b = w_up_(nY); if (!(a > 0 && b > 0)) { up(8); continue; } mL = a / sqrt(b) * l1 - 1e-15; int pp = 2 * nn[0].p - nY.p; mp = pp / 2; }
        if (!(mL > 0)) { up(8); continue; } W mW = wv(gcst(mL), mp, mq); if (!rp_(mm == 0 ? iN - (K(4) * mW) * dd : nn[0] * nn[0] - (mW * mW) * nY)) { up(8); continue; }
        W K2 = cp[0], G2 = cp[1], W2 = cp[2], J2 = cp[3], E2 = cp[4], X2 = cp[5], Z2 = cp[6], S2 = cp[7], m3 = mW * (mW * mW), K3 = K2 * (K2 * K2);
        if (zz == 3 && !rp_((mW * mW) * nQ - K(10000) * ((K2 * K2) * nK))) { up(12); continue; }
        if (!rp_(Z2 * m3 - (K(4) * t2) * (J2 * K3))) { up(9); continue; } if (!rp_((mW * mW) * X2 - K(4) * (E2 * K2))) { up(10); continue; }
        W o = K(4) + K(2) * T, o_2 = o * o, o6 = o_2 * (o_2 * o_2), NN = (KD_(.625) * KD_(hh)) * S0, N2 = NN * NN, N6 = N2 * (N2 * N2), oT = K(2) * (K(1) - t2), oT2 = oT * oT, S6 = S2 * (S2 * S2), W6 = W2 * (W2 * W2), XZ = X2 * Z2, m6 = m3 * m3, m15 = m3 * (m6 * m6);
        W LH = (K(419904) * ((oT2 * (oT2 * oT2)) * (S6 * S6))) * ((XZ * (XZ * XZ)) * m15), RH = (K(5971968) * ((K3 * (K3 * K3)) * (G2 * G2))) * ((W6 * W6) * ((o6 * o6) * ((S0 * S0) * N6) + (K(419904) * (t2 * o6)) * (N6 * N2)));
        if (!rp_(LH - RH)) { up(11); continue; }
        if (C) { C->n = n; C->sm = 0; C->zs = zz; C->h = hh; for (int j = 0; j < 8; j++) C->c[j] = c[j]; C->mm = mm; C->mL = mL; C->mp = mp; C->mq = mq; } return 0; }
      return bs; };
    { int bs = att(.001, h); if (bs) { up(bs); continue; } }
    // accepted: now the largest room that still passes, because the ranges in Lean are wider (own tube)
    static const D SLS[6] = {1, .5, .25, .1, .03, .01}, HFS[4] = {4, 2, 1.5, 1.125}; bool best = false;
    for (int a = 0; a < 6 && !best; a++) for (int b = 0; b < 4 && !best; b++) if (h * HFS[b] <= .1) best = att(SLS[a], h * HFS[b]) == 0;
    if (!best) att(.001, h);
    _Pragma("omp atomic") NV[0]++; return n; }
  return no(bk); }

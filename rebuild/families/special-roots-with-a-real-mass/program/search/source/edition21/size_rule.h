// size_rule.h (2026-12-23): the size rule of one label on one box.  Norm intervals [2^lo, 2^hi] sigma^(p/12) r^q of the letters, factor by factor; the relations with common factors taken out:
//   A' = z0 + at3 w^3 + t o w^4,           z0 = (om be)^3 / wl,  wl = 27 mu la^2 w2^3 orz^3 T^3           (z0 by size only, at3 and t o as balls)
//   B' = ycU + Yh w + b2 w^2 + b3 w^3,     b2 = 3 at3 mlw S T / (om be),  b3 = mlw (om g - 3 t o S T E^2) / (om be E^2)
//   R' = r0 + ycU w + Yh w^2 + r4 w^4,     r0 = om^2 S be^2 / (9 w4o T^2),  r4 = mlw g / (be E^2)          (all signs dropped, sizes only)
// segments: one term larger than the sum of the others;  thresholds in w = sigma^(sp/12) r^sq x;  label 1: w = om x near tau = 1.
#pragma once
struct NI { D lo, hi; int p, q; };
static inline NI ni(const W &a) { if (a.a.bad) return {-1e300, 1e300, 0, 0}; return {mlo(a).l, mup(a).l, a.p, a.q}; }
static inline D clp(D x) { return x < -1e299 ? -1e300 : x > 1e299 ? 1e300 : x; }
static inline NI operator*(const NI &a, const NI &b) { return {clp(a.lo + b.lo), clp(a.hi + b.hi), a.p + b.p, a.q + b.q}; }
static inline NI operator/(const NI &a, const NI &b) { return {clp(a.lo - b.hi), clp(a.hi - b.lo), a.p - b.p, a.q - b.q}; }
static inline NI npw(const NI &a, int n) { return {clp(a.lo * n), clp(a.hi * n), a.p * n, a.q * n}; }
static inline NI nk(D c) { return {log2(c), log2(c), 0, 0}; }
static inline D wsup(int P, int Q, const Lg &L) { D e = 0; if (P) { if (P < 0 && L.zs) return 1e300; e += P * (P > 0 ? L.s1 : L.s0); } if (Q) { if (Q < 0 && L.zr) return 1e300; e += Q * (Q > 0 ? L.r1 : L.r0); } return e; }
static inline D l2a(D a, D b) { if (a < b) std::swap(a, b); if (a > 1e299) return 1e300; if (b < -1e299) return a; return a + log2(1 + exp2(b - a)); }
static inline D l2s(D a, D b) { if (b < -1e299) return a; if (!(a > b)) return -1e300; return a + log2(1 - exp2(b - a)); }
// |x - y| from the sizes, weights of x (hi also usable as the sum's bound)
static inline NI nsub(const NI &x, const NI &y, const Lg &L) { D e = wsup(y.p - x.p, y.q - x.q, L), h = clp(y.hi + e); return {l2s(x.lo, h), l2a(x.hi, h), x.p, x.q}; }
static inline NI best(const NI &a, const NI &b, const Lg &L) { NI r = a; D e = wsup(b.p - a.p, b.q - a.q, L), f = wsup(a.p - b.p, a.q - b.q, L); if (b.hi + e < r.hi) r.hi = b.hi + e; if (f < 1e299 && b.lo - f > r.lo) r.lo = b.lo - f; return r; }
struct Cd { int k, i, d, nL, nR; D aL[3], pL[3], aR[3], pR[3]; };
struct Tm4 { int n; int j[4]; NI c[4]; };
static int NTY[4];
static bool addc(std::vector<Cd> &C, int k, int i, int d, D X, int n, const int *j, const D *hi, const int *p, const int *q, const Lg &L, int sp, int sq) {
  if (!(X > -1e299)) return false; Cd c; c.k = k; c.i = i; c.d = d; c.nL = c.nR = 0;
  for (int m = 0; m < n; m++) { if (m == i || hi[m] < -1e299) continue; if (hi[m] > 1e299) return false; int J = j[m] - j[i], P = p[m] - p[i] + J * sp, Q = q[m] - q[i] + J * sq; D e = wsup(P, Q, L); if (e > 1e299) return false; e += hi[m] - X; if (J > 0) { c.aR[c.nR] = e; c.pR[c.nR++] = J; } else { c.aL[c.nL] = e; c.pL[c.nL++] = -J; } }
  C.push_back(c); return true;
}
static const D TOPX = 1 - 1e-5;
static bool greedyL(const std::vector<Cd> &C, int &ns) {
  const D INF = 1e300; D w0 = -INF; ns = 0;
  for (int st = 0; st < 60; st++) { D bestx = w0 + (w0 > -INF ? 16. / 4096 : 0); int bi = -1;
    for (size_t q = 0; q < C.size(); q++) { const Cd &c = C[q]; if (c.nL && w0 <= -INF) continue; D l = 0; for (int m = 0; m < c.nL; m++) l += exp2(c.aL[m] - c.pL[m] * w0); D Y = TOPX - l; if (!(Y > 0)) continue; if (!c.nR) { ns++; return true; }
      D lo = -2000, hi = 2000, lY = log2(Y); for (int m = 0; m < c.nR; m++) hi = std::min(hi, (lY - c.aR[m]) / c.pR[m]); if (hi <= bestx) continue; lo = std::max(bestx, -2000.); if (c.nR > 1) { D a = hi; for (int m = 0; m < c.nR; m++) a = std::min(a, (lY - log2(c.nR) - c.aR[m]) / c.pR[m]); D b = hi; for (int it = 0; it < 20; it++) { D x = (a + b) / 2, s = 0; for (int m = 0; m < c.nR; m++) s += exp2(c.aR[m] + c.pR[m] * x); if (s < Y) a = x; else b = x; } hi = a; }
      if (hi > bestx) { bestx = hi; bi = q; } }
    if (bi < 0) return false; w0 = (floor(bestx * 4096) - 1) / 4096; ns++; }
  return false;
}
static D greedyR(const std::vector<Cd> &C, int &ns) {                  // smallest W0 (log2) with [W0, oo) covered
  const D INF = 1e300; D w1 = INF; bool any = false; ns = 0;
  for (int st = 0; st < 60; st++) { D bestx = any ? w1 - 16. / 4096 : INF; int bi = -1;
    for (size_t q = 0; q < C.size(); q++) { const Cd &c = C[q]; if (c.nR && !any) continue; D l = 0; for (int m = 0; m < c.nR; m++) l += exp2(c.aR[m] + c.pR[m] * w1); D Y = TOPX - l; if (!(Y > 0)) continue; if (!c.nL) return -INF;
      D lY = log2(Y), lo = -INF; for (int m = 0; m < c.nL; m++) lo = std::max(lo, (c.aL[m] - lY) / c.pL[m]); if (lo >= bestx) continue; if (c.nL > 1) { D b = lo; for (int m = 0; m < c.nL; m++) b = std::max(b, (c.aL[m] - lY + log2(c.nL)) / c.pL[m]); D a = lo; for (int it = 0; it < 20; it++) { D x = (a + b) / 2, s = 0; for (int m = 0; m < c.nL; m++) s += exp2(c.aL[m] - c.pL[m] * x); if (s < Y) b = x; else a = x; } lo = b; }
      if (lo < bestx) { bestx = lo; bi = q; } }
    if (bi < 0) break; w1 = (ceil(bestx * 4096) + 1) / 4096; any = true; ns++; }
  return any ? w1 : INF;
}
static FILE *DUMPSZ = nullptr; static D DS = 0, DR0 = 0;
struct SzIn { W t, r, z, al, mu, la, w2, T, E, ie2, yc, y1, S, Yh, ycU, X3, mF0, tF0, ET, q1T, lTh; };
static bool size_rule(const SzIn &I, const Cf &C0, const Lg &L, bool lab1, int mode, int *info) {
  W o = K(1) + I.r, rz = I.r * I.z, orz = o * (K(1) + rz), om = K(1) - I.r * rz, at3 = orz * I.al, V = I.t * I.yc - at3 * I.y1, to = I.t * o;
  NI nV = ni(V), nmu = ni(I.mu), nla = ni(I.la), nw = ni(I.w2), nT = ni(I.T), nE = ni(I.E), nie = ni(I.ie2), nom = ni(om), nat = ni(at3), nto = ni(to), norz = ni(orz), nS = ni(I.S), nY = ni(I.Yh), nyU = ni(I.ycU);
  NI be = nie * nV, mlw = nmu * nla * nw, wl = nk(27) * mlw * nla * nw * nw * npw(norz, 3) * npw(nT, 3), w4o = nla * nw * nw * npw(norz, 3), E2 = npw(nE, 2), T2 = npw(nT, 2);
  NI nX = best(ni(I.X3), nsub(ni(I.q1T), ni(I.lTh), L), L); W h = (at3 - I.t) * I.mF0 + I.tF0; NI g2 = nk(3) * ni(I.ET) * ni(h), g1 = nV * nmu * nX; W gW = (V * I.mu) * I.X3 - (K(3) * I.ET) * h; NI ng = best(ni(gW), best(nsub(g2, g1, L), nsub(g1, g2, L), L), L);
  W sW = ((K(3) * to) * I.S) * ((I.T * I.E) * I.E); NI n3 = nk(3) * nto * nS * nT * E2, ngo = nom * ng, nb3 = best(ni(om * gW - sW), best(nsub(n3, ngo, L), nsub(ngo, n3, L), L), L);
  NI ob = nom * be; Tm4 P[3];
  P[0] = {3, {0, 3, 4}, {npw(ob, 3) / wl, nat, nto}}; P[1] = {4, {0, 1, 2, 3}, {nyU, nY, nk(3) * nat * mlw * nS * nT / ob, mlw * nb3 / (ob * E2)}}; P[2] = {4, {0, 1, 2, 4}, {npw(nom, 2) * nS * npw(be, 2) / (nk(9) * w4o * T2), nyU, nY, mlw * ng / (be * E2)}};
  if (DUMPSZ) { for (int k = 0; k < 3; k++) for (int i = 0; i < P[k].n; i++) { D e = P[k].c[i].p * DS + P[k].c[i].q * DR0; fprintf(DUMPSZ, " %.12g %.12g", P[k].c[i].lo + e, P[k].c[i].hi + e); } fprintf(DUMPSZ, "\n"); return true; }
  auto build = [&](std::vector<Cd> &C, int sp, int sq) { C.clear();
    for (int k = 0; k < 3; k++) { D hi[4]; int p[4], q[4]; for (int m = 0; m < P[k].n; m++) { hi[m] = P[k].c[m].hi; p[m] = P[k].c[m].p; q[m] = P[k].c[m].q; } for (int i = 0; i < P[k].n; i++) if (mode & 16) addc(C, k, i, 48, P[k].c[i].lo, P[k].n, P[k].j, hi, p, q, L, sp, sq); }
    if (mode & 16) for (int d = 0; d < 48; d++) { const W *c[3] = {nullptr, &at3, &to}; D lo[3]; int j[3] = {0, 3, 4}, p[3] = {P[0].c[0].p, at3.p, to.p}, q[3] = {P[0].c[0].q, at3.q, to.q}; for (int m = 1; m < 3; m++) { const G &g = c[m]->a; D dr = nl(g.x) + nq(g.x) + MGE * g.e, di = nl(g.y) + nq(g.y) + MGE * g.f; lo[m] = DA[d] * ((DR[d] ? g.x[0] : -g.x[0]) - dr) + DBb[d] * ((DI[d] ? g.y[0] : -g.y[0]) - di); }
      D hi[3] = {P[0].c[0].hi + .003, lo[1] >= 0 ? -1e300 : log2(-lo[1]), lo[2] >= 0 ? -1e300 : log2(-lo[2])}; for (int i = 1; i < 3; i++) if (lo[i] > 0) addc(C, 3, i, d, log2(lo[i]), 3, j, hi, p, q, L, sp, sq); }
    if (mode & 1) { const W *c[3][4] = {{&C0.a0, &C0.a3, &C0.a4, nullptr}, {&C0.b0, &C0.b1, &C0.b2, &C0.b3}, {&C0.r0, &C0.r1, &C0.r2, &C0.r4}};
      for (int k = 0; k < 3; k++) for (int d = 0; d < 48; d++) { D lo[4], hi[4]; int p[4], q[4]; for (int m = 0; m < P[k].n; m++) { const G &g = c[k][m]->a; p[m] = c[k][m]->p; q[m] = c[k][m]->q; if (g.bad) { lo[m] = -1; hi[m] = 1e300; continue; } D dr = nl(g.x) + nq(g.x) + MGE * g.e, di = nl(g.y) + nq(g.y) + MGE * g.f; lo[m] = DA[d] * ((DR[d] ? g.x[0] : -g.x[0]) - dr) + DBb[d] * ((DI[d] ? g.y[0] : -g.y[0]) - di); hi[m] = lo[m] >= 0 ? -1e300 : log2(-lo[m]); } for (int i = 0; i < P[k].n; i++) if (lo[i] > 0) addc(C, k, i, d, log2(lo[i]), P[k].n, P[k].j, hi, p, q, L, sp, sq); } } };
  W beW = I.ie2 * V, obW = om * beW, mlwW = I.mu * (I.la * I.w2), oz3 = (orz * orz) * orz, w4W = ((I.la * I.w2) * I.w2) * oz3, wlW = ((K(27) * mlwW) * (I.la * (I.w2 * I.w2))) * oz3 * ((I.T * I.T) * I.T), iwl = inv(wlW), z1 = ((beW * beW) * beW) * iwl, E2W = I.E * I.E, T2W = I.T * I.T, iob = inv(obW), ibe = inv(beW), iE2 = inv(E2W), i9 = inv((K(9) * w4W) * T2W);
  W rA[3] = {-(((om * om) * om) * z1), at3, to}, rB[4] = {I.ycU, I.Yh, (((K(3) * at3) * mlwW) * (I.S * I.T)) * iob, -((mlwW * (om * gW - sW)) * (iob * iE2))}, rR[4] = {((om * om) * (I.S * (beW * beW))) * i9, I.ycU, I.Yh, -((mlwW * gW) * (ibe * iE2))};
  if (lab1 && (mode & 4) && !z1.a.bad) { const G &g = z1.a; D dr = nl(g.x) + nq(g.x) + MGE * g.e, di = nl(g.y) + nq(g.y) + MGE * g.f; bool im = fabs(g.y[0]) > di * 1.0001, any = im; for (int dd = 0; dd < 48 && !any; dd++) if (!DR[dd]) any = DA[dd] * (-g.x[0] - dr) + DBb[dd] * ((DI[dd] ? g.y[0] : -g.y[0]) - di) > 0; const G &a3 = at3.a, &rk = om.a; bool omp = glo(rk) >= 0 && rk.re; if (im || (any && a3.x[0] > 0 && omp)) { info[0] = 0; info[1] = 1; return true; } }
  auto addW = [&](std::vector<Cd> &C, int sp, int sq) { const W *c[3][4] = {{&rA[0], &rA[1], &rA[2], nullptr}, {&rB[0], &rB[1], &rB[2], &rB[3]}, {&rR[0], &rR[1], &rR[2], &rR[3]}};
    for (int k = 0; k < 3; k++) for (int d = 0; d < 48; d++) { D lo[4], hi[4]; int p[4], q[4]; for (int m = 0; m < P[k].n; m++) { const G &g = c[k][m]->a; p[m] = c[k][m]->p; q[m] = c[k][m]->q; if (g.bad) { lo[m] = -1; hi[m] = P[k].c[m].hi + (P[k].c[m].hi < 1e299 ? .003 : 0); p[m] = P[k].c[m].p; q[m] = P[k].c[m].q; continue; } D dr = nl(g.x) + nq(g.x) + MGE * g.e, di = nl(g.y) + nq(g.y) + MGE * g.f; lo[m] = DA[d] * ((DR[d] ? g.x[0] : -g.x[0]) - dr) + DBb[d] * ((DI[d] ? g.y[0] : -g.y[0]) - di); hi[m] = lo[m] >= 0 ? -1e300 : log2(-lo[m]); if (p[m] == P[k].c[m].p && q[m] == P[k].c[m].q) hi[m] = std::min(hi[m], P[k].c[m].hi + .003); }
      for (int i = 0; i < P[k].n; i++) if (lo[i] > 0) addc(C, k, i, d, log2(lo[i]), P[k].n, P[k].j, hi, p, q, L, sp, sq); } };
  std::vector<int> SP, SQ; auto add = [](std::vector<int> &v, int x) { for (int y : v) if (y == x) return; v.push_back(x); }; SP.push_back(0); SQ.push_back(0);
  for (int k = 0; k < 3; k++) for (int i = 0; i < P[k].n; i++) for (int m = i + 1; m < P[k].n; m++) { int J = P[k].j[m] - P[k].j[i]; D a = (D)(P[k].c[i].p - P[k].c[m].p) / J, b = (D)(P[k].c[i].q - P[k].c[m].q) / J; if (L.zs) { add(SP, (int)floor(a)); add(SP, (int)ceil(a)); } if (L.zr) { add(SQ, (int)floor(b)); add(SQ, (int)ceil(b)); } }
  std::vector<Cd> C; int ns; if (!(mode & 32)) { SP.resize(1); SQ.resize(1); } for (int sp : SP) for (int sq : SQ) { build(C, sp, sq); if (mode & 8) addW(C, sp, sq); if (greedyL(C, ns)) { info[0] = 1 + (sp || sq); info[1] = ns; return true; } }
  if (DBG) { fprintf(DBG, "\n   [size z%+.1f al%+.1f] om %.2f..%.2f |", I.z.a.y[0], I.al.a.x[0], nom.lo, nom.hi); for (int k = 0; k < 3; k++) { fprintf(DBG, " %c'", "ABR"[k]); for (int i = 0; i < P[k].n; i++) fprintf(DBG, " %.1f..%.1f[%d,%d]", std::max(-999., P[k].c[i].lo), std::min(999., P[k].c[i].hi), P[k].c[i].p, P[k].c[i].q); } build(C, 0, 0); D W = greedyR(C, ns); fprintf(DBG, " | W0 %.2f", std::min(9999., W)); NI q[] = {nla, nw, nT, nE, nV, nX, ni(h), ng, nS, be, wl}; const char *nm[] = {"la", "w2", "T", "E", "V", "X3", "h", "g", "S", "be", "wl"}; fprintf(DBG, " |"); for (int i = 0; i < 11; i++) if (q[i].hi - q[i].lo > .5) fprintf(DBG, " %s %.1f..%.1f", nm[i], std::max(-999., q[i].lo), std::min(999., q[i].hi)); }
  if (lab1 && (mode & 2)) { build(C, 0, 0); if (mode & 8) addW(C, 0, 0); D W0 = greedyR(C, ns); if (W0 > 1e299) return false; if (W0 < -1e299) return true;
    // w <= x0 om excluded by A', then ycU leads in R' on [x0 om, W0]:  om^1 S be^2 / (9 w4o T^2) / x0 + Yh W0 + r4 W0^3 < ycU
    D o1 = nom.hi; NI z = npw(be, 3) / wl, r0 = nS * npw(be, 2) / (nk(9) * w4o * T2); D e3 = wsup(-z.p, -z.q, L), zl = -1e300; if (e3 < 1e299) zl = z.lo - e3; if (zl < -1e299) return false; D a = -2000, b = 2000; for (int it = 0; it < 60; it++) { D x = (a + b) / 2; if (l2a(nat.hi + 3 * x, nto.hi + o1 + 4 * x) < zl - 1e-4) a = x; else b = x; } D x0 = a; if (x0 < -1999) return false;
    D s = -1e300; const NI &yy = P[2].c[1]; auto in = [&](const NI &m, D ex) { D e = wsup(m.p - yy.p, m.q - yy.q, L); s = l2a(s, e > 1e299 ? 1e300 : clp(m.hi + e + ex)); }; in(r0, o1 - x0); in(P[2].c[2], W0); in(P[2].c[3], 3 * W0); if (s < yy.lo - 1e-4) { info[0] = 3; info[1] = ns + 2; return true; } }
  return false;
}

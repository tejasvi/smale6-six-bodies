// prog2.h : the node's program WITHOUT the reciprocals of the network determinant T and of E2: potentials v' = T v, E2' = T^2 E2, Th' = T^3 Th, e1' = T e1, l1' = T l1;
// polynomials multiplied through: A * T^6, B * T^2 E2'^2, R * T^6 E2'^2.  Only one pivot (iS) is left.
#pragma once
#include "node_prog.h"
static inline D gab(const W &a) { return gab(a.a); }
struct Vt { W v12, v13, v23, v15, v25, v35, iS, T; };
struct El2 { W vab, vac, vbc, vna, vnb, vnc, iS, T; };
static El2 elim2(const W &wna, const W &wnb, const W &wnc, const W &wab, const W &wac, const W &wbc, const W &cn, const W &ca, const W &cb, const W &cc) {
  W iS = inv(wna + (wnb + wnc)), pa = wna * iS, pb = wnb * iS, pc = wnc * iS, ab = wab + wna * pb, ac = wac + wna * pc, bc = wbc + wnb * pc, ka = ca + pa * cn, kb = cb + pb * cn, kc = cc + pc * cn;
  W T = ab * (ac + bc) + ac * bc, vab = ka * bc - kb * ac, vac = ka * bc - kc * ab, vbc = kb * ac - kc * ab, s = (cn * iS) * T;
  return El2{vab, vac, vbc, s - (pb * vab + pc * vac), s + (pa * vab - pc * vbc), s + (pa * vac + pb * vbc), iS, T};
}
static Vt pots2v(const Nw &N, int net) {
  if (net == 0) { El2 z = elim2(N.w15, N.w25, N.w35, N.w12, N.w13, N.w23, N.c5, N.c1, N.c2, N.c3); return Vt{z.vab, z.vac, z.vbc, -z.vna, -z.vnb, -z.vnc, z.iS, z.T}; }
  if (net == 1) { El2 z = elim2(N.w12, N.w13, N.w15, N.w23, N.w25, N.w35, N.c1, N.c2, N.c3, N.c5); return Vt{z.vna, z.vnb, z.vab, z.vnc, z.vac, z.vbc, z.iS, z.T}; }
  if (net == 2) { El2 z = elim2(N.w12, N.w23, N.w25, N.w13, N.w15, N.w35, N.c2, N.c1, N.c3, N.c5); return Vt{-z.vna, z.vab, z.vnb, z.vac, z.vnc, z.vbc, z.iS, z.T}; }
  El2 z = elim2(N.w13, N.w23, N.w35, N.w12, N.w15, N.w25, N.c3, N.c1, N.c2, N.c5); return Vt{z.vab, -z.vna, -z.vnb, z.vac, z.vbc, z.vnc, z.iS, z.T};
}
static int UEL = 1;
struct Rg2 { W E2, Th, e1, l1, T; };                       // E2 = T e2 (simple pole), Th = T^3 th, e1 = T e1, l1 = T l1
static Rg2 sums2(const Ed &E, const Ms &M, const Nw &N, const Vt &V, int &qf) {
  const W &T = V.T; W U12 = (E.r2 * E.g12) * (E.w2 * E.u2), U13 = (E.r3 * E.g13) * (E.w3 * E.u3), U23 = ((E.r2 * E.r3) * E.g23) * (E.xx * E.yy), U25 = ((E.r2 * M.mu) * E.e3) * (E.x2 * E.y2), U35 = ((E.r3 * M.mu) * E.f3) * (E.x3 * E.y3);
  W P12 = -(K(3) * ((K(1) + E.r2) * E.i12)), P13 = -(K(3) * (E.r2 * E.i13)), P15 = -(K(3) * E.r2), P23 = K(3) * E.i23, P25 = K(3) * E.a22, p12 = P12 * T, p13 = P13 * T, p15 = P15 * T, p23 = P23 * T, p25 = P25 * T;
  W q12 = V.v12 * E.j12, q13 = V.v13 * E.j13, q23 = V.v23 * E.j23, q25 = V.v25 * E.j25, q35 = V.v35 * E.j35, v15 = V.v15, s35 = U35 * (q35 * q35);
  W C = (U12 * (P12 * P12) + U13 * (P13 * P13)) + (U23 * (P23 * P23) + (M.mu * (P15 * P15) + U25 * (P25 * P25)));
  W Q[4] = {N.c1 * V.v15 + (N.c2 * V.v25 + N.c3 * V.v35), N.c2 * V.v12 + (N.c3 * V.v13 + N.c5 * V.v15), N.c1 * V.v12 - (N.c3 * V.v23 + N.c5 * V.v25), N.c1 * V.v13 + (N.c2 * V.v23 - N.c5 * V.v35)}; Q[1] = -Q[1];
  W E2; D br = 1e301; qf = 0; for (int k = 0; k < 4; k++) { W e = T * C - Q[k]; D r = rel(e); if (r < br || !k) { br = r; E2 = e; qf = k; } }
  auto cu = [](const W &p, const W &q) { return K(5) * (p * p + q * q) - K(2) * (p * q); };
  W Th = ((U12 * (p12 + q12)) * cu(p12, q12) + (U13 * (p13 + q13)) * cu(p13, q13)) + (((U23 * (p23 + q23)) * cu(p23, q23) + (M.mu * (p15 + v15)) * cu(p15, v15)) + ((U25 * (p25 + q25)) * cu(p25, q25) + K(5) * (s35 * q35)));
  W ml = (U12 * (q12 + K(3) * p12)) * E.i12 + ((U13 * (q13 + K(3) * p13)) * E.i13 + M.mu * (v15 + K(3) * p15));
  return Rg2{E2, Th, ml + K(2) * (M.la * v15), (K(1) + (E.r2 + E.r3)) * ml + K(2) * (M.la * (E.r2 * V.v12 + E.r3 * V.v13)), T};
}
struct Lt2 { W t, mu, y1, yc, ycU, s0, s1, t0, t1, X3, mF, tF, ie2, lw2, w2, la, T2, T3, E22, TE; };
static thread_local W LUV; static thread_local int LFU = 0;      // form of U of the last lets2 (0, 1, 2 = U_elim)
static Lt2 lets2(const Ed &E, const Ms &M, const Rg2 &G, Fl &F, bool fix, const W &t, bool sa2, bool sa3, bool se2, bool se3, bool sr) {
  W c = sr ? -(wv(gcst(0, 1)) * t) : wv(gcst(0, 1)) * t, W1 = K(1) - c, A2 = sa2 ? -E.a2 : E.a2, A3 = sa3 ? -E.a3 : E.a3, a23 = E.a22 * A2, a33 = E.a32 * A3, W2 = a23 * (K(1) - (se2 ? -c : c)), w = W2 - W1, q2 = E.r2 * A2, q3 = E.r3 * A3;
  W U0 = K(1) + (q2 + q3), U1 = c * (K(1) + ((se2 ? -q2 : q2) + (se3 ? -q3 : q3))); if (!fix) F.uU = rel(U1) < rel(U0); W U2_ = se2 && se3 ? (K(2) * c) * inv(K(1) + c) : se2 ? -(((K(2) * c) * q2) * inv(K(1) - c)) : -(((K(2) * c) * q3) * inv(K(1) - c)); const W &U3_ = F.uU ? U1 : U0; const bool u2_ = UEL && rel(U2_) < rel(U3_); LFU = u2_ ? 2 : F.uU; const W &U = u2_ ? U2_ : U3_; LUV = U;      // third form: U_elim of Parallel
  W m2 = E.r2 * a23, m3 = E.r3 * a33, Y1 = M.y1 + M.la, Y2 = q2 * (M.y1 + M.la * E.y2), Y3 = q3 * (M.y1 + M.la * E.y3), T2 = G.T * G.T, wr = w * E.r2, ww = w * w, E22 = G.E2 * G.E2, ET = G.T * G.E2, WE = W1 * G.E2;
  W X3 = K(27) * ((E.r2 * (W2 * E.a22 + E.r2 * W1)) * (T2 * G.E2)) - wr * G.Th;
  return Lt2{t, M.mu, M.y1, M.yc, M.yc * U, K(1) + (m2 + m3), c * (K(1) + ((se2 ? -m2 : m2) + (se3 ? -m3 : m3))), Y1 + (Y2 + Y3), c * (Y1 + ((se2 ? -Y2 : Y2) + (se3 ? -Y3 : Y3))), X3, (M.mu * ET) * (WE - wr * G.e1), (t * ET) * (wr * G.l1 - (K(1) + (E.r2 + E.r3)) * WE), (E.ir2 * E.ir2) * G.E2, M.la * ww, ww, M.la, T2, T2 * G.T, E22, G.T * E22};
}
static thread_local bool XYON = false; static thread_local W XYom, XYs1, XYyh;      // exact forms at the end r = 0, see yexact
static Cf coef2(const Lt2 &L, const W &r, const W &z, const W &al) {
  const bool z1_ = z.a.x[0] == 1 && z.a.y[0] == 0 && z.p == 0 && z.q == 0;
  W o = K(1) + r, rz = r * z, orz = o * (K(1) + rz), om = XYON && z1_ ? XYom : K(1) - r * rz, S = XYON && z1_ ? XYs1 : L.s0 + rz * L.s1, Yh = XYON ? XYyh : L.t0 + r * L.t1, at3 = orz * al, V = L.t * L.yc - at3 * L.y1, be = L.ie2 * V, ob = om * be;
  W g = (V * L.mu) * L.X3 - K(3) * ((at3 - L.t) * L.mF + L.tF), oz3 = (orz * orz) * orz, mlw = L.mu * L.lw2, wl = (((K(27) * mlw) * (L.la * (L.w2 * L.w2))) * oz3) * L.T3, w4o = (L.lw2 * L.w2) * oz3, oE = ob * L.E22;
  W w9 = (K(9) * (w4o * be)) * (L.T2 * L.E22);
  return Cf{-((ob * ob) * ob), at3 * wl, (L.t * o) * wl, -(oE * L.ycU), -(oE * Yh), -(((K(3) * (at3 * mlw)) * S) * L.TE), mlw * (om * g - (K(3) * ((L.t * o) * S)) * L.TE), -((((om * om) * S) * ((be * be) * be)) * L.E22), -(w9 * L.ycU), -(w9 * Yh), (((K(9) * mlw) * w4o) * L.T2) * g};
}

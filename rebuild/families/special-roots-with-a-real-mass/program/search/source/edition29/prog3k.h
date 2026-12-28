// prog3.h (2026-12-23): the network part of the node's program with the earlier formulas without cancellation (pot_v4.py, Net4), division-free in T.
// bodies 0..3 = 1, 2, 3, 5;  gauge xi = 3 (0, -1/r2, 1/r3, 0);  masses relative to m1, conductances w / m1^2, sources s_i = la m_i x_i of y and K_i of P.
#pragma once
#include "prog2k.h"
// patch_dch_v1: 1 / r3; a pure scale gives a pure scale, any other number its enclosure
static inline W rcp3(const W &r) { const G &g = r.a; bool one = !g.bad && g.x[0] == 1 && g.y[0] == 0 && g.e == 0 && g.f == 0; for (int k = 1; k < 10 && one; k++) one = g.x[k] == 0 && g.y[k] == 0; return one ? wv(gcst(1), -r.p, -r.q) : inv(r); }
static thread_local FILE *EDB = nullptr; static int EFB = 0; static int R5F = 1; static FILE *R5C = nullptr; static thread_local W RW[4]; static int LAF = 1; static thread_local FILE *LFC = nullptr; static int SPV = 1; static int MLF = 1; static FILE *MLC = nullptr; static D MLS = 0, MLR = 0;
static inline W bst(const W &a, const W &b) { return rel(b) < rel(a) ? b : a; }
static int CPX = 0;      // special roots, T only by the pair (2, 5) (the kernel refuses the labels with the pairs (1, 5) and (3, 5):)
static int FCM = 1, FMM = 1; static thread_local int LWF = 0, LFE = 0, LFT = 0;      // patch: allowed forms, choice of l
static thread_local int GVF = 0;                        // 2: the network with body 5 eliminated
static FILE *GVC = nullptr;
struct Net3 { int gvn = 0; W starT, starQ;
  bool laf = false; int lt = 0, lc[4][4] = {{0}}; int lcode() const { return ((((((lt * 10 + lc[0][1]) * 10 + lc[0][2]) * 10 + lc[1][2]) * 10 + lc[0][3]) * 10 + lc[1][3]) * 10 + lc[2][3]); } mutable int kb[4] = {0, 0, 0, 0}; W SB[2]; W m[4], w[4][4], c[4][4], dx[4][4], ix[4][4], dy[4][4], iy[4][4], s[4], K1[4], s2[4][4], K2[4][4], k[4][4], tr[4], eps[4][4], P[4][4], T, xi[4], e[4][4], u[4][4]; int ft; bool ok; int ct[4], cp, ce, cf, cm, zt;
  static int f4(int a, int b, int c) { return 6 - a - b - c; }
  void sym(W a[4][4], int i, int j, const W &v, bool anti) { a[i][j] = v; a[j][i] = anti ? -v : v; }
  void init(const Ed &E, const Ms &M, const Nw &N) {
    W one = K(1); m[0] = one; m[1] = E.r2; m[2] = E.r3; m[3] = M.mu;
    sym(w, 0, 1, N.w12, 0); sym(w, 0, 2, N.w13, 0); sym(w, 1, 2, N.w23, 0); sym(w, 0, 3, N.w15, 0); sym(w, 1, 3, N.w25, 0); sym(w, 2, 3, N.w35, 0);
    sym(c, 0, 1, E.g12, 0); sym(c, 0, 2, E.g13, 0); sym(c, 1, 2, E.g23, 0); sym(c, 0, 3, one, 0); sym(c, 1, 3, E.e3, 0); sym(c, 2, 3, E.f3, 0);
    sym(dx, 0, 1, E.w2, 1); sym(dx, 0, 2, E.w3, 1); sym(dx, 1, 2, E.xx, 1); sym(dx, 0, 3, one, 1); sym(dx, 1, 3, E.x2, 1); sym(dx, 2, 3, E.x3, 1);
    sym(ix, 0, 1, E.i12, 1); sym(ix, 0, 2, E.i13, 1); sym(ix, 1, 2, E.i23, 1); sym(ix, 0, 3, one, 1); sym(ix, 1, 3, E.a22, 1); sym(ix, 2, 3, E.a32, 1);
    sym(dy, 0, 1, E.u2, 1); sym(dy, 0, 2, E.u3, 1); sym(dy, 1, 2, E.yy, 1); sym(dy, 0, 3, one, 1); sym(dy, 1, 3, E.y2, 1); sym(dy, 2, 3, E.y3, 1);
    sym(iy, 0, 1, E.j12, 1); sym(iy, 0, 2, E.j13, 1); sym(iy, 1, 2, E.j23, 1); sym(iy, 0, 3, one, 1); sym(iy, 1, 3, E.j25, 1); sym(iy, 2, 3, E.j35, 1);
    W S2 = E.r2 * E.x2, S3 = E.r3 * E.x3, r23 = (E.r2 + E.r3) * E.g23, l2 = K(2) * M.la, me = M.mu * E.e3, mf = M.mu * E.f3; const W &la = M.la;
    s[0] = la; s[1] = la * S2; s[2] = la * S3; s[3] = K(0);
    K1[0] = E.g13 - E.g12; K1[1] = l2 + (E.g12 + (r23 + me)); K1[2] = -(l2 + (E.g13 + (r23 + mf))); K1[3] = M.mu * (E.f3 - E.e3);
    sym(s2, 0, 1, -s[2], 0); sym(s2, 0, 2, -s[1], 0); sym(s2, 1, 2, -s[0], 0); sym(s2, 0, 3, s[0], 0); sym(s2, 1, 3, s[1], 0); sym(s2, 2, 3, s[2], 0);
    W k12 = l2 + (E.g13 + (r23 + me)), k13 = -(l2 + (E.g12 + (r23 + mf))), k15 = K1[0] + K1[3]; sym(K2, 0, 1, k12, 0); sym(K2, 2, 3, -k12, 0); sym(K2, 0, 2, k13, 0); sym(K2, 1, 3, -k13, 0); sym(K2, 0, 3, k15, 0); sym(K2, 1, 2, -k15, 0);
    W cr = S3 * E.g12 + S2 * E.g13; sym(k, 0, 1, la * (cr - (l2 + (r23 + me))), 1); sym(k, 0, 2, la * ((l2 + (r23 + mf)) - cr), 1); sym(k, 1, 2, la * ((cr - (l2 + r23)) + M.mu * (E.e3 * S3 + E.f3 * S2)), 1);
    sym(k, 0, 3, -(K1[3] * s[0]), 1); sym(k, 1, 3, -(K1[3] * s[1]), 1); sym(k, 2, 3, -(K1[3] * s[2]), 1);
    for (int a = 0; a < 4; a++) for (int f = 0; f < 4; f++) if (a != f) eps[a][f] = s[a] - w[a][f] * dy[a][f];
    for (int f = 0; f < 4; f++) { ct[f] = 0; int q[3], n = 0; for (int i = 0; i < 4; i++) if (i != f) q[n++] = i; W b = w[q[0]][q[1]] * (w[q[0]][q[2]] + w[q[1]][q[2]]) + w[q[0]][q[2]] * w[q[1]][q[2]];
      for (int z = 0; z < 3; z++) { int h = q[z], i = q[(z + 1) % 3], j = q[(z + 2) % 3]; { W nb = ((w[i][j] * (eps[i][f] * dy[i][h] + eps[j][f] * dy[j][h]) + eps[i][f] * eps[j][f]) * iy[i][h]) * iy[j][h]; if (rel(nb) < rel(b)) { b = nb; ct[f] = z + 1; } } } tr[f] = b; }          // tr[f]: triangle without f
    T = FN(s, s2, 0, 3); ft = 0; cp = 0; static const int PC[4][4] = {{0, 1, 2, 0}, {1, 0, 3, 4}, {2, 3, 0, 5}, {0, 4, 5, 0}}; if (CPX) { T = FN(s, s2, 1, 3) * iy[1][3]; ft = 7; cp = 4; } else for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) if (!(i == 0 && j == 3)) { W t = FN(s, s2, i, j) * iy[i][j]; if (rel(t) < rel(T)) { T = t; ft = 4 * i + j; cp = PC[i][j]; } }
    for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) sym(P, i, j, FN(K1, K2, i, j), 1);
    // la = 1/m1 taken out , for boxes where la runs through 0: s = la sg, sg = (1, r2 x2, r3 x3, 0), so T = la T0 with T0 = N_ij(sg) / dy_ij;  p = beta y + p', beta = 3 (y2 - y3) / J0, J0 = sum sg_a y_a,
    // L p' = K' = K - beta la sg, sg . p' = 0: two node equations (bodies a, b) and sg . p' = 0, determinant y_c T0;   P0_ij = T0 beta dy_ij + (det_i - det_j) / y_c = P_ij / la.   T0, P0 take the places of T, P (all later forms are homogeneous in them)
    laf = false; { auto spr = [](const W &a) { return a.a.bad ? 1e300 : gdev(a.a) / std::max(gab(a.a), 1e-300); }; if (GVF != 2) if (LAF == 2 || (LAF == 1 && spr(M.la) > .05)) { W sg[4] = {one, S2, S3, K(0)}, sg2[4][4]; sym(sg2, 0, 1, -sg[2], 0); sym(sg2, 0, 2, -sg[1], 0); sym(sg2, 1, 2, -sg[0], 0); sym(sg2, 0, 3, sg[0], 0); sym(sg2, 1, 3, sg[1], 0); sym(sg2, 2, 3, sg[2], 0);
        lt = 0; W T0 = FN(sg, sg2, 0, 3); for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) if (!(i == 0 && j == 3)) { W t = FN(sg, sg2, i, j) * iy[i][j]; if (spr(t) < spr(T0)) { T0 = t; lt = PC[i][j]; } } W J0 = one + (S2 * E.y2 + S3 * E.y3), be = (K(3) * E.yy) * inv(J0), bl = be * la; W Q0[4][4]; bool ok = !T0.a.bad && !be.a.bad;
        W Kp[3] = {K1[0] - bl, K1[1] - bl * S2, K1[2] - bl * S3}; for (int c_ = 0; c_ < 3; c_++) { int a = (c_ + 1) % 3, b = (c_ + 2) % 3; W La = w[a][b] + (w[a][c_] + w[a][3]), Lb = w[b][a] + (w[b][c_] + w[b][3]), iyc = c_ == 0 ? one : iy[c_][3], q[4]; q[a] = (Kp[a] * (Lb * sg[c_] + w[b][c_] * sg[b]) + Kp[b] * (w[a][b] * sg[c_] - w[a][c_] * sg[b])) * iyc; q[b] = (Kp[b] * (La * sg[c_] + w[a][c_] * sg[a]) + Kp[a] * (w[a][b] * sg[c_] - w[b][c_] * sg[a])) * iyc; q[c_] = -((Kp[b] * (La * sg[b] + w[a][b] * sg[a]) + Kp[a] * (w[a][b] * sg[b] + Lb * sg[a])) * iyc); q[3] = K(0);
          for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) { W v = (T0 * be) * dy[i][j] + (q[i] - q[j]); if (c_ == 0 || spr(v) < spr(Q0[i][j])) { Q0[i][j] = v; lc[i][j] = c_; } } }
        for (int i = 0; i < 4 && ok; i++) for (int j = i + 1; j < 4; j++) if (Q0[i][j].a.bad) ok = false;
        if (LFC) { fprintf(LFC, "la %.3g(%.2g) T0 %.2g T %.2g | ratios P0 la / P:", gab(M.la.a), spr(M.la), spr(T0), spr(T)); for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) fprintf(LFC, " %.8g(%.1g)", gab(Q0[i][j].a) * gab(la.a) / gab(P[i][j].a) * exp2((Q0[i][j].p + la.p - P[i][j].p) * MLS + (Q0[i][j].q + la.q - P[i][j].q) * MLR), spr(Q0[i][j])); fprintf(LFC, " T0: %.8g\n", gab(T0.a) * gab(la.a) / gab(T.a) * exp2((T0.p + la.p - T.p) * MLS + (T0.q + la.q - T.q) * MLR)); }
        if (ok) { laf = true; T = T0;   /* the pair sources k carry the factor la; they go with T, P and must lose it too (else the grouped sums f >= 0 and the rows mlf are wrong by la) */
          sym(k, 0, 1, cr - (l2 + (r23 + me)), 1); sym(k, 0, 2, (l2 + (r23 + mf)) - cr, 1); sym(k, 1, 2, (cr - (l2 + r23)) + M.mu * (E.e3 * S3 + E.f3 * S2), 1); sym(k, 0, 3, -(K1[3] * sg[0]), 1); sym(k, 1, 3, -(K1[3] * sg[1]), 1); sym(k, 2, 3, -(K1[3] * sg[2]), 1);
          for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) sym(P, i, j, Q0[i][j], 1); } } }
    // (2026-12-23), gv = 2: THE NETWORK WITH BODY 5 ELIMINATED AND THE LARGEST CONDUCTANCE DIVIDED OUT.
    //   common potential V of 1, 2, 3 against 5:  R_a = K_a - V w_a5,  A = 1 + q25 + q35 (w_a5 = mu q_a);  U_a = w_bc + mu q_b q_c / A (conductance between b and c after 5 is gone);  p_ab = (R_a U_a - R_b U_b) / (U1 U2 + U1 U3 + U2 U3)
    //   t = the body opposite the tightest pair, k = 1 / U_t, T0 = U_b + U_c + U_b U_c k = T / (W5 U_t);  P0 = T0 p:  no large factor and no cancellation is left.  P_a5 = G + d_a, G = T0 V, sum q_a d_a = 0
    gvn = 0; if (GVF == 2 && !laf) { W q25 = (S2 * E.e3) * E.j25, q35 = (S3 * E.f3) * E.j35, gd = E.g13 - E.g12, fe = E.f3 - E.e3, Da = E.u3 + q25 * E.yy, Db = E.u2 - q35 * E.yy; const int fm = 0; W &D_ = fm ? Db : Da; W iD = D_.a.bad ? wv(gbad()) : inv(D_);
      if (!iD.a.bad) { W A_ = -(D_ * (fm ? E.j25 : E.j35)), iA = -((fm ? E.y2 : E.y3) * iD), V = -(fe * iA), Bc = fm ? (E.g13 - E.g23) * E.a32 + gd * q35 : (E.g12 - E.g23) * E.a22 - gd * q25, R1 = -((E.yy * Bc) * iD), Ra = K1[1] - V * w[1][3], Rb = K1[2] - V * w[2][3], R_[3] = {R1, Ra, -(R1 + Ra)}; (void)Rb;
        W z_[3] = {M.mu * ((q25 * q35) * iA), M.mu * (q35 * iA), M.mu * (q25 * iA)}, n_[3] = {(E.r2 * E.r3) * (E.g23 * E.xx), E.r3 * (E.g13 * E.w3), E.r2 * (E.g12 * E.w2)}; const W *dy_[3] = {&E.yy, &E.u3, &E.u2}; W U_[3], iU[3]; int t = -1; D br_ = 1e301; bool any = false;
        for (int a = 0; a < 3; a++) { U_[a] = (a == 0 ? w[1][2] : a == 1 ? w[0][2] : w[0][1]) + z_[a]; W q = n_[a] + *dy_[a] * z_[a]; iU[a] = q.a.bad ? wv(gbad()) : *dy_[a] * inv(q); }
        for (int a = 0; a < 3; a++) { if (iU[a].a.bad) continue; const int b = a == 0 ? 1 : 0, c = 3 - a - b; W s_ = U_[b] + (U_[c] + (U_[b] * U_[c]) * iU[a]); D q = rel(s_); if (q < br_) { br_ = q; t = a; any = true; } }
        if (any) { const int b = t == 0 ? 1 : 0, c = 3 - t - b; W T0 = U_[b] + (U_[c] + (U_[b] * U_[c]) * iU[t]), S_[3]; for (int a = 0; a < 3; a++) S_[a] = a == t ? R_[a] : (R_[a] * U_[a]) * iU[t];      // R_a U_a / U_t
          W p01 = S_[0] - S_[1], p02 = S_[0] - S_[2], p12 = S_[1] - S_[2], G_ = T0 * V, d0 = (q25 * p01 + q35 * p02) * iA, d1 = (q35 * p12 - p01) * iA, d2 = -((p02 + q25 * p12) * iA); if (!T0.a.bad && !G_.a.bad && !d0.a.bad) {
            if (GVC) { D k_ = gab(T0.a) / gab(T.a) * exp2((T0.p - T.p) * MLS + (T0.q - T.q) * MLR); auto pr_ = [&](const char *n, const W &x, const W &o) { fprintf(GVC, " %s %.8g (%.2g -> %.2g)", n, gab(x.a) / gab(o.a) * exp2((x.p - o.p) * MLS + (x.q - o.q) * MLR) / k_, rel(o), rel(x)); }; fprintf(GVC, "gv2 t %d fm %d", t + 1, fm); pr_("T", T0, T); pr_("P12", p01, P[0][1]); pr_("P13", p02, P[0][2]); pr_("P23", p12, P[1][2]); W h0 = G_ + d0, h1 = G_ + d1, h2 = G_ + d2; pr_("P15", h0, P[0][3]); pr_("P25", h1, P[1][3]); pr_("P35", h2, P[2][3]); fprintf(GVC, "\n"); }
            T = T0; sym(P, 0, 1, p01, 1); sym(P, 0, 2, p02, 1); sym(P, 1, 2, p12, 1); sym(P, 0, 3, G_ + d0, 1); sym(P, 1, 3, G_ + d1, 1); sym(P, 2, 3, G_ + d2, 1); gvn = 1 + t + 3 * fm;
            // star of body 5 taken together: Th star = mu { T G^2 c1 + 9 T [f3 j3 (2 G d3 + d3^2) - e3 j2 (2 G d2 + d2^2)] + 15 G^2 s1 + 15 G s2 + 5 s3 + 27 T^2 (e3 H2 / (r2 x2) + f3 H3 / (r3 x3)) + 135 T^3 (f3 y3 / (r3 x3)^2 - e3 y2 / (r2 x2)^2) }
            const W &j2 = E.j25, &j3 = E.j35; W kk = fm ? -((fe * (q35 * E.yy)) * ((E.u3 * j3) * iD)) : (fe * (q25 * E.yy)) * ((E.u2 * j2) * iD); W c1 = fm ? (K(4) * (fe * (E.u2 * j2)) - fe) + K(9) * (E.f3 * (E.yy * (j2 * j3))) - K(5) * kk : (K(4) * (fe * (E.u3 * j3)) - fe) + K(9) * (E.e3 * (E.yy * (j2 * j3))) - K(5) * kk;
            W i2 = E.ir2 * E.a22, ir3_ = rcp3(E.r3), i3 = ir3_ * E.a32, H2 = G_ + d1, H3 = G_ + d2, G2 = G_ * G_, d12 = d1 * d1, d22 = d2 * d2, d02 = d0 * d0;
            W s1 = (q25 * d1) * (E.u2 * j2) + (q35 * d2) * (E.u3 * j3), s2 = d02 + ((q25 * j2) * d12 + (q35 * j3) * d22), s3 = d02 * d0 + ((q25 * j2) * (d12 * d1) + (q35 * j3) * (d22 * d2));
            starT = M.mu * ((T * (G2 * c1) + (K(9) * T) * ((E.f3 * j3) * ((K(2) * G_) * d2 + d22) - (E.e3 * j2) * ((K(2) * G_) * d1 + d12))) + ((K(15) * (G2 * s1) + (K(15) * G_) * s2) + K(5) * s3) + (K(27) * (T * T)) * (E.e3 * (H2 * i2) + E.f3 * (H3 * i3)) + (K(135) * ((T * T) * T)) * ((E.f3 * E.y3) * (i3 * i3) - (E.e3 * E.y2) * (i2 * i2)));
            starQ = (K(9) * (M.mu * (T * T))) * ((E.e3 * E.y2) * i2 + (E.f3 * E.y3) * i3) - M.mu * (G2 * A_ + (d02 + (q25 * d12 + q35 * d22))); } } } }
    // u + v of the pairs (2, 5) and (3, 5) without cancellation : currents at body a: w_a5 dy_a5 (u + v) T = T (K_a + m_a m_5 c_a5 X_a5) - sum over the other two of w_ab P_ab, and the equation of motion of body a:
    // K_2 - 3 mu e^3 = 2 c2 + g12 + (r2 + r3) g23,  c2 = la - mu e^3 = (r3 g23 (x2 - x3) - g12 (1 - x2)) / x2;   - (K_3 + 3 mu f^3) = 2 c3 + g13 + (r2 + r3) g23,  c3 = la - mu f^3 = - (g13 (1 - x3) + r2 g23 (x2 - x3)) / x3
    { W c2 = (E.r3 * (E.g23 * E.xx) - E.g12 * E.w2) * E.a22, c3 = -((E.g13 * E.w3 + E.r2 * (E.g23 * E.xx)) * E.a32); SB[0] = (T * (K(2) * c2 + (E.g12 + r23)) - (w[1][0] * P[1][0] + w[1][2] * P[1][2])) * inv(E.r2 * (M.mu * (E.e3 * E.x2))); SB[1] = -((T * (K(2) * c3 + (E.g13 + r23)) + (w[2][0] * P[2][0] + w[2][1] * P[2][1])) * inv(E.r3 * (M.mu * (E.f3 * E.x3)))); }
    W ir3 = rcp3(E.r3); xi[0] = K(0); xi[1] = -(K(3) * E.ir2); xi[2] = K(3) * ir3; xi[3] = K(0);
    for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) { sym(e, i, j, (m[i] * m[j]) * (c[i][j] * (dx[i][j] * dy[i][j])), 0); W X = i == 0 ? (j == 3 ? K(0) : -xi[j]) : (j == 3 ? xi[i] : -(K(3) * (E.ir2 + ir3))); sym(u, i, j, X * ix[i][j], 0); }
  }
  W upv(int i, int j, const W &uu, const W &vv) const { W r = uu + vv; if (!SPV || j != 3 || i == 0) { if (j == 3) kb[i] = 0; return r; } const W &q = SB[i - 1]; bool c_ = rel(q) < rel(r); kb[i] = c_; return c_ ? q : r; }
  // sum over components A with i in A, j not in A
  W FN(const W *D, W (*D2)[4], int i, int j) { int a = -1, b = -1; for (int q = 0; q < 4; q++) if (q != i && q != j) { if (a < 0) a = q; else b = q; }
    return (D[i] * tr[i] - D[j] * tr[j]) + ((D2[i][a] * (w[i][a] * w[j][b])) + (D2[i][b] * (w[i][b] * w[j][a]))); }
  W X(int i, int j) { return i == 0 || j == 0 ? (i == 0 ? (j == 3 ? K(0) : -xi[j]) : (i == 3 ? K(0) : xi[i])) : (i == 3 ? -xi[j] : j == 3 ? xi[i] : (i == 1 ? xi[1] - xi[2] : xi[2] - xi[1])); }
  static W P3(const W &a, const W &b) { return (a + b) * (K(5) * (a * a + b * b) - K(2) * (a * b)); }
  // Th' = T^3 Th, E2' = T^2 E2 with the triangle without f taken together (f < 0: plain)
  void sums(int f, W &Th, W &Q) { bool z0 = true; auto add = [&](const W &a, const W &b) { if (z0) { Th = a; Q = b; z0 = false; } else { Th = Th + a; Q = Q + b; } };
    for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) { if (f >= 0 && i != f && j != f) continue; W uu = u[i][j] * T, vv = P[i][j] * iy[i][j], ue = e[i][j] * upv(i, j, uu, vv); add(ue * (K(5) * (uu * uu + vv * vv) - K(2) * (uu * vv)), ue * (uu - vv)); }
    if (f < 0) return; int q[3], n = 0; for (int i = 0; i < 4; i++) if (i != f) q[n++] = i; W bT, bQ; bool first = true;
    for (int z = 0; z < 3; z++) { int h = q[z], i = q[(z + 1) % 3], j = q[(z + 2) % 3]; W lam = P[i][j] * iy[i][j], Om = (w[f][i] * k[j][h] + (w[f][j] * k[h][i] + w[f][h] * k[i][j])), pk = -(Om * iy[i][j]), djh = pk * iy[j][h], dih = pk * iy[i][h];
      W Ec = eps[i][f] * dy[i][h] + eps[j][f] * dy[j][h], Ed = -(eps[h][f] * pk), fi = (m[i] * m[j]) * (c[i][j] * dy[i][j]) + (m[i] * m[h]) * (c[i][h] * dy[i][h]), fj = (m[j] * m[i]) * (c[i][j] * dy[j][i]) + (m[j] * m[h]) * (c[j][h] * dy[j][h]), Eu = (fi * X(i, h) + fj * X(j, h)) * T, l2 = lam * lam;
      W U3 = e[i][j] * (((u[i][j] * T) * (u[i][j] * T)) * (K(5) * (u[i][j] * T) + K(3) * lam)), U2 = e[i][j] * ((u[i][j] * T) * (u[i][j] * T));
      for (int r = 0; r < 2; r++) { int a = r ? j : i; const W &dl = r ? djh : dih; W uu = u[a][h] * T, d2 = dl * dl, u2 = uu * uu; U3 = U3 + e[a][h] * (((K(5) * (u2 * uu) + (K(3) * u2) * (lam + dl)) + ((K(6) * uu) * (lam * dl) + (K(3) * uu) * d2)) + (K(15) * (lam * d2) + K(5) * (d2 * dl))); U2 = U2 + e[a][h] * (u2 - d2); }
      W tT = (K(5) * (l2 * lam)) * Ec + ((K(15) * l2) * Ed + ((K(3) * l2) * Eu + U3)), tQ = U2 - (l2 * Ec + (K(2) * lam) * Ed);
      if (first || rel(tT) < rel(bT)) zt = z; if (first) { bT = tT; bQ = tQ; first = false; } else { bT = bst(bT, tT); bQ = bst(bQ, tQ); } }
    if (z0) { Th = bT; Q = bQ; } else { Th = Th + bT; Q = Q + bQ; } }
  // the row of body 1 with the triangle without the far body f taken together : P_ab = (lam + del_ab) dy_ab there, and sum_b m_b c_1b dy_1b = y1 + la is the equation of motion of body 1
  int mf = -1;
  W mlf(const Ms &M, int f, int z) { int q[3], n = 0; for (int i = 0; i < 4; i++) if (i != f) q[n++] = i; int h = q[z], i = q[(z + 1) % 3], j = q[(z + 2) % 3];
    W lam = P[i][j] * iy[i][j], Om = (w[f][i] * k[j][h] + (w[f][j] * k[h][i] + w[f][h] * k[i][j])), pk = -(Om * iy[i][j]), djh = pk * iy[j][h], dih = pk * iy[i][h];
    W s = (m[f] * c[0][f]) * (P[0][f] - lam * dy[0][f]) + lam * (M.y1 + M.la);
    for (int b : q) { if (b == 0 || (b == i && 0 == j) || (b == j && 0 == i)) continue; const W &dl = (b == j && 0 == h) || (b == h && 0 == j) ? djh : dih; s = s + (m[b] * c[0][b]) * (dl * dy[0][b]); }
    for (int b = 1; b < 3; b++) s = s + K(3) * ((m[b] * c[0][b]) * ((dy[0][b] * u[0][b]) * T)); return s; }
  // Th = -5 lam T E + Thr : far body f, rotation z; Thr = Th_f + 5 lam (U2 + Q_f) + 5 lam^2 Ed + 3 lam^2 Eu + U3 has no term with the energy Ec of the triangle
  void thr(int f, int z, W &lam, W &R) { int q[3], n = 0; for (int i = 0; i < 4; i++) if (i != f) q[n++] = i; int h = q[z], i = q[(z + 1) % 3], j = q[(z + 2) % 3]; W Tf, Qf; bool z0 = true;
    for (int a = 0; a < 4; a++) if (a != f) { int x = std::min(a, f), y = std::max(a, f); W uu = u[x][y] * T, vv = P[x][y] * iy[x][y], ue = e[x][y] * upv(x, y, uu, vv), p = ue * (K(5) * (uu * uu + vv * vv) - K(2) * (uu * vv)), r = ue * (uu - vv); if (z0) { Tf = p; Qf = r; z0 = false; } else { Tf = Tf + p; Qf = Qf + r; } }
    lam = P[i][j] * iy[i][j]; W Om = (w[f][i] * k[j][h] + (w[f][j] * k[h][i] + w[f][h] * k[i][j])), pk = -(Om * iy[i][j]), djh = pk * iy[j][h], dih = pk * iy[i][h];
    W Ed = -(eps[h][f] * pk), fi = (m[i] * m[j]) * (c[i][j] * dy[i][j]) + (m[i] * m[h]) * (c[i][h] * dy[i][h]), fj = (m[j] * m[i]) * (c[i][j] * dy[j][i]) + (m[j] * m[h]) * (c[j][h] * dy[j][h]), Eu = (fi * X(i, h) + fj * X(j, h)) * T, l2 = lam * lam;
    W U3 = e[i][j] * (((u[i][j] * T) * (u[i][j] * T)) * (K(5) * (u[i][j] * T) + K(3) * lam)), U2 = e[i][j] * ((u[i][j] * T) * (u[i][j] * T));
    for (int r = 0; r < 2; r++) { int a = r ? j : i; const W &dl = r ? djh : dih; W uu = u[a][h] * T, d2 = dl * dl, u2 = uu * uu; U3 = U3 + e[a][h] * (((K(5) * (u2 * uu) + (K(3) * u2) * (lam + dl)) + ((K(6) * uu) * (lam * dl) + (K(3) * uu) * d2)) + (K(15) * (lam * d2) + K(5) * (d2 * dl))); U2 = U2 + e[a][h] * (u2 - d2); }
    R = (Tf + (K(5) * lam) * (U2 + Qf)) + (l2 * (K(5) * Ed + K(3) * Eu) + U3); }
  int ceq = 1;
  Rg2 run(const Ed &E, const Ms &M, int &fb) {
    W Th, Q, EE, EB; D br = 1e301; fb = -1; W iT = inv(T);
    for (int f = -1; f < (FCM && !gvn ? 4 : 0); f++) { W a, b; sums(f, a, b); { W e1 = b * iT; if (EDB) fprintf(EDB, " E(f%d) [%d,%d] %.3g rel %.2g;", f, e1.p, e1.q, gab(e1.a), rel(e1)); if (f < 0 || (EFB == 1 && rel(e1) < rel(EB))) { EB = e1; ceq = f < 0 ? 1 : 3 * f + zt + 2; } } if (f < 0 || rel(a) < rel(Th)) { Th = a; fb = f; cf = f < 0 ? 0 : 3 * f + zt + 1; } }
    // triangle 1, 2, 3 (plain) + star of 5 taken together
    if (gvn) { W tr_; bool z0 = true; for (int i = 0; i < 3; i++) for (int j = i + 1; j < 3; j++) { W uu = u[i][j] * T, vv = P[i][j] * iy[i][j], a = (e[i][j] * (uu + vv)) * (K(5) * (uu * uu + vv * vv) - K(2) * (uu * vv)); if (z0) { tr_ = a; z0 = false; } else tr_ = tr_ + a; } W Tn_ = tr_ + starT; if (rel(Tn_) < rel(Th)) { Th = Tn_; cf = 20; } }
    W C = e[0][1] * (u[0][1] * u[0][1]); C = C + e[0][2] * (u[0][2] * u[0][2]); C = C + e[1][2] * (u[1][2] * u[1][2]); C = C + e[1][3] * (u[1][3] * u[1][3]); C = C + e[2][3] * (u[2][3] * u[2][3]);
    { const W qp[4] = {K1[1] * P[0][1] + (K1[2] * P[0][2] + K1[3] * P[0][3]), (K1[2] * P[1][2] + K1[3] * P[1][3]) - K1[0] * P[0][1], K1[3] * P[2][3] - (K1[0] * P[0][2] + K1[1] * P[1][2]), -((K1[0] * P[0][3] + K1[1] * P[1][3]) + K1[2] * P[2][3])}; for (int g = 0; g < 4; g++) { W e2 = T * C + qp[g]; if (EDB) fprintf(EDB, " E(g%d) [%d,%d] %.3g rel %.2g;", g, e2.p, e2.q, gab(e2.a), rel(e2)); if (g == 0 || rel(e2) < rel(EE)) { EE = e2; ce = g; } } }
    if (EFB && !gvn && rel(EB) < rel(EE)) { EE = EB; ce = 4; }
    W ml = E.r2 * (E.g12 * P[0][1] + (K(3) * (e[0][1] * ix[0][1])) * ((u[0][1] * T) * E.ir2)) ;
    // ML1 = sum_j m_j (c_1j P_1j + 3 h_1j xi_1j), h = c dy / dx
    ml = (E.r2 * E.g12) * (P[0][1] + (K(3) * (dy[0][1] * u[0][1])) * T) + ((E.r3 * E.g13) * (P[0][2] + (K(3) * (dy[0][2] * u[0][2])) * T) + M.mu * P[0][3]);
    cm = 0; mf = -1; if (MLF && FMM && !gvn) for (int f = 1; f < 4; f++) for (int z = 0; z < 3; z++) { W q = mlf(M, f, z); if (MLC) fprintf(MLC, "%d%d %.12g %.12g  ", f, z, q.a.bad ? 0 : (q.a.x[0] / ml.a.x[0]) * exp2((q.p - ml.p) * MLS + (q.q - ml.q) * MLR), rel(q) / rel(ml)); if (rel(q) < rel(ml)) { ml = q; mf = 3 * f + z; cm = 3 * (f - 1) + z + 1; } } if (MLC) fprintf(MLC, "\n");
    // rows of the bodies 2, 3, 5: ml_a = sum_b m_b c_ab (P_ab + 3 dy_ab u_ab T);  e_a = ml_a + 2 la P_a5 (a = 1, 2, 3):  W_a E - l e_a is the same number for the three bodies (checked to 1e-140)
    if (R5F) for (int a = 1; a < 4; a++) { W q = K(0); for (int b = 0; b < 4; b++) if (b != a) { W v = P[a][b]; if (!((a == 0 && b == 3) || (a == 3 && b == 0))) v = v + K(3) * ((dy[a][b] * u[a][b]) * T); q = q + (m[b] * c[a][b]) * v; } if (a < 3) q = q + K(2) * (M.la * P[a][3]); RW[a] = q; }
    return Rg2{EE, Th, ml + K(2) * (M.la * P[0][3]), (K(1) + (E.r2 + E.r3)) * ml + K(2) * (M.la * (E.r2 * P[0][1] + E.r3 * P[0][2])), T};
  }
};
// patch_runs_v2: sa2, sa3 = the sign choice of the end (Lean lets2 / Prg.run; true = sign of a2 resp. a3 changed), default the chart's own choice
struct LEx { W s32; }; static thread_local LEx LX;      // ie2 = s32 E
static Lt2 lets3(const Ed &E, const Ms &M, const Rg2 &G, Fl &F, const W &t, bool se2, bool se3, bool sr, bool sa2 = false, bool sa3 = false) {
  LFE = LFT = 0; Lt2 L = lets2(E, M, G, F, false, t, sa2, sa3, se2, se3, sr); W c = sr ? -(wv(gcst(0, 1)) * t) : wv(gcst(0, 1)) * t, W1 = K(1) - c, W2 = (E.a22 * (sa2 ? -E.a2 : E.a2)) * (K(1) - (se2 ? -c : c)), W3 = (E.a32 * (sa3 ? -E.a3 : E.a3)) * (K(1) - (se3 ? -c : c)), ir3 = rcp3(E.r3);
  W lA = W3 - W2, lB = (W2 - W1) * (E.a32 * ir3); LWF = rel(lB) < rel(lA); W l = LWF ? lB : lA, q1 = (W2 * E.a22) * E.ir2 + (W3 * E.a32) * ir3, ET = G.T * G.E2, WE = W1 * G.E2;
  L.X3 = K(27) * (q1 * (L.T2 * G.E2)) - l * G.Th; L.mF = (M.mu * ET) * (WE - l * G.e1); L.tF = (t * ET) * (l * G.l1 - (K(1) + (E.r2 + E.r3)) * WE); W S3 = E.r3 * E.x3; L.ie2 = (S3 * S3) * G.E2; LX.s32 = S3 * S3;   // W1 E - l e1 = W2 E - l e2 = W3 E - l e3 (rows of the three bodies);  l l1 - (1 + r2 + r3) W1 E = - (E (s0 - s1) + l mu ml5) (sum of the rows)
  if (R5F) { W F = WE - l * G.e1, F2 = W2 * G.E2 - l * RW[1], F3 = W3 * G.E2 - l * RW[2]; int fe_ = 0; { int z_ = rel(F3) < rel(F2) ? 2 : 1; const W &b_ = z_ == 2 ? F3 : F2; if (rel(b_) < rel(F)) { F = b_; fe_ = z_; } } W a = (M.mu * ET) * F, b = -((t * ET) * (G.E2 * (L.s0 - L.s1) + l * (M.mu * RW[3])));
    if (R5C) fprintf(R5C, "mF ratio %.10g rel new/old %.3g   tF ratio %.10g rel new/old %.3g\n", a.a.bad || L.mF.a.bad ? 0. : gab(a.a) / gab(L.mF.a) * exp2((a.p - L.mF.p) * MLS + (a.q - L.mF.q) * MLR), rel(a) / rel(L.mF), b.a.bad || L.tF.a.bad ? 0. : gab(b.a) / gab(L.tF.a) * exp2((b.p - L.tF.p) * MLS + (b.q - L.tF.q) * MLR), rel(b) / rel(L.tF)); if (rel(a) < rel(L.mF)) { L.mF = a; LFE = fe_; } if (rel(b) < rel(L.tF)) { L.tF = b; LFT = 1; } }
  return L;
}

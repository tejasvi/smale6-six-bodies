typedef struct { int w, e1, e2; i64 R[2][4][4][2]; } nlp_t; static __thread nlp_t NLP;
typedef struct { reg iM, q[4], al, c[5]; } nlg;
static inline void sgf_(reg *z, int b, const reg *x) { if (b) neg_(z, x); else *z = *x; }
static inline void dbl_(reg *z, const reg *x) { *z = *x; z->k += 1; }
static inline double marg_(const reg *x) { if (x->g >= GX) return 0; double a = (double)x->d[5], b = (double)x->d[11]; u128 h = x->S + x->r; return sqrt(a * a + b * b) / (h > 1 ? (double)h : 1.0); }
static void d4_(reg *z, const reg *x, const reg *y) { reg a, b; mul(&a, x, y); for (int i = 1; i < 4; i++) { mul(&b, x + i, y + i); add_(&a, &a, &b, 1); } *z = a; }
static void nl_geo(int cl, int kind, const reg *in, nlg *G) {
  const reg *m0 = in, *m1 = in + 1, *m2 = in + 2, *z2 = in + 3, *z3 = in + 4; reg t, u, zb, i5[5], a[5];
  add_(&t, m0, m1, 1); add_(&t, &t, m2, 1); add_(&t, &t, &ONE, 1); inv_(&G->iM, &t); mul(&t, m2, z2); add_(&t, m1, &t, 1); add_(&t, &t, z3, 1); mul(&zb, &t, &G->iM);
  neg_(G->q, &zb); add_(G->q + 1, &ONE, &zb, -1); add_(G->q + 2, z2, &zb, -1); add_(G->q + 3, z3, &zb, -1);
  neg_(&t, z2); inv_(i5, &t); neg_(&t, z3); inv_(i5 + 1, &t); add_(&t, &ONE, z2, -1); inv_(i5 + 2, &t); add_(&t, &ONE, z3, -1); inv_(i5 + 3, &t); add_(&t, z2, z3, -1); inv_(i5 + 4, &t);
  for (int i = 0; i < 5; i++) { mul(&t, i5 + i, i5 + i); sgf_(a + i, cl >> (4 - i) & 1, &t); }
  if (kind) { reg x, y; add_(&t, &ONE, m2, 1); mul(&t, a + 4, &t); add_(&x, a, a + 1, -1); mul(&x, m0, &x); add_(&y, a + 2, a + 3, -1); mul(&y, m1, &y); add_(&x, &x, &y, 1); add_(&t, &t, &x, -1); mul(&G->al, &t, i5 + 4); }
  else { mul(&t, m2, a + 2); add_(&t, &t, m0, -1); add_(&t, &t, a + 3, 1); mul(&u, m2, a); add_(&u, m1, &u, 1); add_(&u, &u, a + 1, 1); add_(&G->al, &t, &u, -1); }
  for (int i = 0; i < 5; i++) mul(G->c + i, a + i, i5 + i); }
static int nl_mats(const reg *in, const nlg *G, reg H1[4][4], reg H2[4][4]) {
  const reg *m = in, *c = G->c; reg v[4], t, aM, C_[4][4], s[4], u[4]; for (int i = 0; i < 3; i++) mul(v + i, m + i, G->q + i); v[3] = G->q[3]; d4_(&t, v, G->q); if (!test_(&t, 2)) return 0; mul(&aM, &G->al, &G->iM);
  neg_(&C_[0][1], m + 1); mul(&C_[0][2], c, m + 2); C_[0][3] = c[1]; neg_(&C_[1][0], m); mul(&C_[1][2], c + 2, m + 2); C_[1][3] = c[3]; mul(&C_[2][0], c, m); mul(&C_[2][1], c + 2, m + 1); C_[2][3] = c[4]; mul(&C_[3][0], c + 1, m); mul(&C_[3][1], c + 3, m + 1); mul(&C_[3][2], c + 4, m + 2);
  for (int i = 0; i < 4; i++) { int o[3], n = 0; for (int j = 0; j < 4; j++) if (j != i) o[n++] = j; add_(&t, &C_[i][o[0]], &C_[i][o[1]], 1); add_(s + i, &t, &C_[i][o[2]], 1); mul(u + i, &aM, G->q + i); }
  for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) { reg x, y; if (i == j) { dbl_(&x, s + i); add_(&H1[i][j], &G->al, &x, 1); add_(&x, &G->al, s + i, -1); mul(&y, u + i, v + i); add_(&H2[i][j], &x, &y, 1); } else { dbl_(&x, &C_[i][j]); neg_(&H1[i][j], &x); mul(&y, u + i, v + j); add_(&H2[i][j], &C_[i][j], &y, 1); } }
  return 1; }
static int nl_inv4(reg M[4][4], cd R[4][4]) {
  cd a[4][8]; for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) { if (M[i][j].g >= GX) return 0; double q = p2(M[i][j].k - KB); a[i][j] = C((double)M[i][j].d[5] * q, (double)M[i][j].d[11] * q); a[i][4 + j] = C(i == j, 0); }
  for (int c = 0; c < 4; c++) { int p = c; for (int r = c + 1; r < 4; r++) if (cabs_(a[r][c]) > cabs_(a[p][c])) p = r; if (p != c) for (int j = 0; j < 8; j++) { cd t = a[c][j]; a[c][j] = a[p][j]; a[p][j] = t; } cd d = a[c][c]; if (cz(d)) return 0; for (int j = 0; j < 8; j++) a[c][j] = cdivc(a[c][j], d);
    for (int r = 0; r < 4; r++) if (r != c) { cd f = a[r][c]; for (int j = 0; j < 8; j++) a[r][j] = csub(a[r][j], cmul(f, a[c][j])); } }
  for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) { R[i][j] = a[i][4 + j]; if (!isfinite(R[i][j].re) || !isfinite(R[i][j].im)) return 0; } return 1; }
static int nl_quant(cd R[4][4], int W, i64 Q[4][4][2], int *eo) { double mx = 0; for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) { if (fabs(R[i][j].re) > mx) mx = fabs(R[i][j].re); if (fabs(R[i][j].im) > mx) mx = fabs(R[i][j].im); } if (!(mx > 0)) return 0; int x; frexp(mx, &x); int e = W - 2 - x; if (e < 0) e = 0; if (e > 255) return 0; *eo = e;
  for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) { double a = rint(ldexp(R[i][j].re, e)), b = rint(ldexp(R[i][j].im, e)); if (fabs(a) > 1e15 || fabs(b) > 1e15) return 0; Q[i][j][0] = (i64)a; Q[i][j][1] = (i64)b; } return 1; }
static int nl_pre(int e, i64 R[4][4][2], reg h[4][4], reg X[3][3]) {
  reg c[4][4], d[4][4], t, col[4]; u128 n[4][4], nu = 0; for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) cst_(&c[i][j], R[i][j][0], R[i][j][1], -e);
  for (int i = 0; i < 4; i++) { u128 s = 0; for (int j = 0; j < 4; j++) { for (int k = 0; k < 4; k++) col[k] = c[k][j]; d4_(&t, h[i], col); if (i == j) add_(&d[i][j], &ONE, &t, -1); else neg_(&d[i][j], &t); n[i][j] = rho60(&d[i][j]); s += n[i][j]; } if (s > nu) nu = s; }
  if (nu > (u128)1 << 59) return 0; ubig nn = (ubig)nu * nu * nu * 2; u128 tt = (u128)(nn >> 120) + 1, T[4][3]; for (int k = 0; k < 4; k++) for (int j = 0; j < 3; j++) { u128 s = 0; for (int l = 0; l < 4; l++) s += n[k][l] * n[l][j]; T[k][j] = (s >> 60) + 1 + tt; }
  for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++) { for (int k = 0; k < 4; k++) col[k] = d[k][b]; d4_(&t, c[a], col); reg x; add_(&x, &c[a][b], &t, 1); u128 S = 0; for (int k = 0; k < 4; k++) S += (u128)((R[a][k][0] < 0 ? -R[a][k][0] : R[a][k][0]) + (R[a][k][1] < 0 ? -R[a][k][1] : R[a][k][1])) * T[k][b]; u128 u = shl_sat(S, (long)KB - x.k - 60 - e) + 1; x.r += u; x.g += u; if (x.r > SAT) x.r = SAT; if (x.g > SAT) x.g = SAT; X[a][b] = x; }
  return 1; }
static void nl_gt(reg *z, const reg *F, const reg *w, const reg *y, int i, int j) {
  int s[3] = {i >> 2 & 1, i >> 1 & 1, i & 1}, d[3] = {s[0] != (j >> 2 & 1), s[1] != (j >> 1 & 1), s[2] != (j & 1)}; reg t[3], Sp = y[0], Sm, f[3], x, b3, B0, B1, B2, a, b; for (int k = 0; k < 3; k++) sgf_(t + k, s[k], y + k + 1); for (int k = 0; k < 3; k++) if (!d[k]) add_(&Sp, &Sp, t + k, 1);
  if (d[0]) { Sm = t[0]; if (d[1]) add_(&Sm, &Sm, t + 1, 1); if (d[2]) add_(&Sm, &Sm, t + 2, 1); } else if (d[1]) { Sm = t[1]; if (d[2]) add_(&Sm, &Sm, t + 2, 1); } else Sm = t[2];
  for (int k = 0; k < 3; k++) sgf_(f + k, d[k] ? s[k] : !s[k], d[k] ? &Sp : &Sm);
  mul(&b3, w + 3, f + 2); neg_(&x, &Sm); mul(&x, w, &x); add_(&B0, &x, &b3, -1); mul(&x, w + 1, f); add_(&B1, &x, &b3, -1); mul(&x, w + 2, f + 1); add_(&B2, &x, &b3, -1);
  mul(&a, F, &B0); mul(&b, F + 1, &B1); add_(&a, &a, &b, 1); mul(&b, F + 2, &B2); add_(&a, &a, &b, 1); mul(&x, &B0, &a); mul(&a, F + 3, &B1); mul(&b, F + 4, &B2); add_(&a, &a, &b, 1); mul(&a, &B1, &a); add_(&x, &x, &a, 1); mul(&b, F + 5, &B2); mul(&b, &B2, &b); add_(z, &x, &b, 1); }
static int nl_core(const reg *in, int cl, int preq, big *L, double *mg, int *wa);
static int nl_solve(const big *T, int cl, int iv, int preq, big *L, double *mg) {
  ensure(); if (!ONE.k) { cst_(&ONE, 1, 0, 0); cst_(&TWO, 2, 0, 0); } static __thread reg in[8]; int wa; forms(in, T); if (iv) { reg t; inv_(&t, in + 4); in[4] = t; } return nl_core(in, cl, preq, L, mg, &wa); }
static int nl_ax(const reg *x) { dg t = digs(x); int a = 0; double m = -1; for (int j = 0; j < 5; j++) { double q = cabs_(t.L[j]); if (q > m) { m = q; a = j; } } return a; }
static int nl_core(const reg *in, int cl, int preq, big *L, double *mg, int *wa) {
  *mg = 0; *wa = -1; reg TR[28]; int have = 0, le = 0; big li[8]; reg c3[4], y[4], P[8]; uint32_t mask = 0; double gT = 1e300;
  for (int kind = 0; kind < 2; kind++) {
    nlg G; nl_geo(cl, kind, in, &G);
    if (!have) {
      cd lf[4]; double mx = 0; for (int k = 0; k < 4; k++) { if (G.q[k].g >= GX) return 0; double q = p2(G.q[k].k - KB); cd z = C((double)G.q[k].d[5] * q, (double)G.q[k].d[11] * q); if (cz(z)) return 0; lf[k] = cdivc(C(1, 0), csqrtd(z)); if (fabs(lf[k].re) > mx) mx = fabs(lf[k].re); if (fabs(lf[k].im) > mx) mx = fabs(lf[k].im); }
      if (!isfinite(mx) || mx <= 0) return 0; int x; frexp(mx, &x); le = x - 24 + 1; reg w[4], Lc, s, t; for (int k = 0; k < 4; k++) { li[2 * k] = (big)rint(ldexp(lf[k].re, -le)); li[2 * k + 1] = (big)rint(ldexp(lf[k].im, -le)); cst_(&Lc, li[2 * k], li[2 * k + 1], le); mul(&t, &Lc, &Lc); mul(&t, &t, G.q + k); side_(&s, &t); if (!test_(&s, 0)) { *mg = .02 * marg_(&t); *wa = nl_ax(&t); return 0; } csqrt_(&s, &t); inv_(&t, &s); mul(w + k, &Lc, &t); }
      for (int k = 0; k < 4; k++) { mul(&t, w + k, w + k); mul(c3 + k, &t, w + k); } for (int k = 0; k < 3; k++) mul(y + k, in + k, w + k); y[3] = w[3]; reg a, b, c, d; add_(&a, y, y + 1, 1); add_(&b, y, y + 1, -1); add_(&c, y + 2, y + 3, 1); add_(&d, y + 2, y + 3, -1);
      add_(P, &a, &c, 1); add_(P + 1, &a, &d, 1); add_(P + 2, &a, &d, -1); add_(P + 3, &a, &c, -1); add_(P + 4, &b, &c, 1); add_(P + 5, &b, &d, 1); add_(P + 6, &b, &d, -1); add_(P + 7, &b, &c, -1); if (preq) for (int i = 0; i < 8; i++) if (!test_(P + i, 2)) { *mg = marg_(P + i); return 0; }
      for (int i = 0, p = 0; i < 8; i++) for (int j = i + 1; j < 8; j++, p++) { reg cj; conj_(&cj, P + j); mul(&t, P + i, &cj); re_(&s, &t); TR[p] = s; double g = marg_(&s); if (g > 1 && test_(&s, 2)) { mask |= 1u << p; if (g < gT) gT = g; } }
      have = 1; if (mask == (1u << 28) - 1) { if (L) { L[0] = 0; for (int i = 0; i < 8; i++) L[1 + i] = li[i]; L[9] = le; L[10] = mask; L[11] = 0; } *mg = gT; return 1; } }
    reg H1[4][4], H2[4][4], X[3][3], Y[3][3], F[6], t, s; cd I1[4][4], I2[4][4]; i64 R1[4][4][2], R2[4][4][2]; int e1, e2; if (!nl_mats(in, &G, H1, H2) || !nl_inv4(H1, I1) || !nl_inv4(H2, I2) || !nl_quant(I1, 18, R1, &e1) || !nl_quant(I2, 18, R2, &e2) || !nl_pre(e1, R1, H1, X) || !nl_pre(e2, R2, H2, Y)) continue;
    reg D[3][3]; for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++) { add_(&t, &X[a][b], &Y[a][b], -1); mul(&D[a][b], in + a, &t); } F[0] = D[0][0]; add_(F + 1, &D[0][1], &D[1][0], 1); add_(F + 2, &D[0][2], &D[2][0], 1); F[3] = D[1][1]; add_(F + 4, &D[1][2], &D[2][1], 1); F[5] = D[2][2];
    double g = 9e9; int ok = 1, wb = -1; for (int i = 0, p = 0; i < 8; i++) for (int j = i + 1; j < 8; j++, p++) if (!(mask >> p & 1)) { nl_gt(&s, F, c3, y, i, j); double m = marg_(&s), mt = marg_(TR + p), mm = m > mt ? m : mt; if (mm < g) { g = mm; wb = nl_ax(m > mt ? &s : TR + p); } ok &= m > 1 && test_(&s, 2); }
    if (g > *mg || *wa < 0) { *mg = g; *wa = wb; }
    if (ok) { if (L) { int w = 0; for (int r = 0; r < 2; r++) for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) for (int c = 0; c < 2; c++) { i64 v = (r ? R2 : R1)[i][j][c]; u64 z = v >= 0 ? 2 * (u64)v : 2 * (u64)(-v) - 1; int b = z ? 64 - __builtin_clzll(z) : 0; if (b > w) w = b; }
        L[0] = kind; for (int i = 0; i < 8; i++) L[1 + i] = li[i]; L[9] = le; L[10] = mask; NLP.w = w; NLP.e1 = e1; NLP.e2 = e2; memcpy(NLP.R[0], R1, sizeof R1); memcpy(NLP.R[1], R2, sizeof R2); L[11] = -1; } *mg = g < gT ? g : gT; return 1; } }
  return 0; }

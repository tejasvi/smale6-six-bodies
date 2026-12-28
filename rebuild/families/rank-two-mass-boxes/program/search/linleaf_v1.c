static reg M_(reg a, reg b) { reg z; mul(&z, &a, &b); return z; }
static reg A_(reg a, reg b) { reg z; add_(&z, &a, &b, 1); return z; }
static reg S_(reg a, reg b) { reg z; add_(&z, &a, &b, -1); return z; }
static reg I_(reg a) { reg z; inv_(&z, &a); return z; }
static reg G_(int s, reg a) { if (!s) return a; reg z; neg_(&z, &a); return z; }
static reg D_(reg a) { a.k += 1; return a; }
static reg T3_(reg a) { return A_(D_(a), a); }
static reg Q_(reg a) { return M_(a, a); }
typedef unsigned _BitInt(256) U256;
static U256 up_(U256 n) { int l = 0; { U256 t = n; while (t >>= 1) l++; } U256 s = (U256)1 << (l / 2 + 1); for (int i = 0; i < 4; i++) s = (s + n / s) / 2 + 1; return s; }
typedef struct { reg m[4], p[4]; } lbd;
static void lbodies(int ch, const unsigned __int128 *lo, const unsigned __int128 *hi, lbd *o) {
  const big C4 = (big)4 << 96; big l[5][2]; for (int i = 0; i < 3; i++) { memset(l, 0, sizeof l); l[i][0] = (big)hi[i] - (big)lo[i]; inreg(o->m + i, -97, (big)lo[i] + (big)hi[i], 0, l); } o->m[3] = ONE;
  for (int i = 0; i < 4; i++) { int j = i == (ch == 0 ? 2 : 1) ? 3 : 4, w = -1; if (ch == 0) w = i == 2 ? 0 : i == 3 ? 1 : -1; else if (ch == 1) w = i == 1 ? 0 : i == 3 ? 1 : -1; else w = i == 1 ? 0 : i == 2 ? 1 : -1; memset(l, 0, sizeof l); big x = C4, y = C4; if (w < 0) { if (i) x = (big)6 << 96; } else { int a = 3 + 2 * w; U256 d = (U256)(hi[a] - lo[a]), e = (U256)(hi[a + 1] - lo[a + 1]); l[j][0] = (big)up_(d * d + e * e); x = (big)lo[a] + (big)hi[a]; y = (big)lo[a + 1] + (big)hi[a + 1]; } inreg(o->p + i, -97, x - C4, y - C4, l); } }
static int sb_(int cl, int i, int j) { static const int K[4][4] = {{0, 0, 1, 2}, {0, 0, 3, 4}, {0, 0, 0, 5}}; return i < j ? (cl >> (5 - K[i][j])) & 1 : !((cl >> (5 - K[j][i])) & 1); }
static int lk0(int s1, int s2, int s3, int s4, reg ma, reg mb, reg mc, reg md, reg pa, reg pb, reg pc, reg pd, reg *Fo) {
  reg dca = S_(pc, pa), dcb = S_(pc, pb), dcd = S_(pc, pd), dda = S_(pd, pa), ddb = S_(pd, pb), qc = A_(A_(M_(ma, dca), M_(mb, dcb)), M_(md, dcd)), qd = S_(A_(M_(ma, dda), M_(mb, ddb)), M_(mc, dcd)), ia = I_(ma), iq = I_(qd);
  reg be = M_(mb, ia), ga = M_(qc, iq), ta = M_(M_(A_(M_(mc, qc), M_(md, qd)), ia), iq), rb = M_(dca, I_(dcb)), ra2 = M_(dca, I_(dda)), rb2 = M_(dca, I_(ddb)), rd = M_(dca, I_(dcd));
  reg F = A_(A_(A_(ONE, G_(s1, M_(be, Q_(rb)))), M_(ga, A_(G_(s2, Q_(ra2)), G_(s3, M_(be, Q_(rb2)))))), G_(s4, M_(ta, Q_(rd)))); if (Fo) *Fo = F; return test_(&qd, 2) && test_(&F, 2); }
static int lk4(int s1, int s2, int s3, int s4, reg ma, reg mb, reg mc, reg md, reg pa, reg pb, reg pc, reg pd, reg *Fo) {
  reg dca = S_(pc, pa), dcb = S_(pc, pb), dcd = S_(pc, pd), dda = S_(pd, pa), ddb = S_(pd, pb), qc = A_(A_(M_(ma, dca), M_(mb, dcb)), M_(md, dcd)), qd = S_(A_(M_(ma, dda), M_(mb, ddb)), M_(mc, dcd)), u = A_(M_(mc, qc), M_(md, qd));
  reg rca = M_(dcd, I_(dca)), rcb = M_(dcd, I_(dcb)), rda = M_(dcd, I_(dda)), rdb = M_(dcd, I_(ddb));
  reg F = A_(ONE, M_(I_(u), A_(M_(qd, A_(G_(s1, M_(ma, Q_(rca))), G_(s2, M_(mb, Q_(rcb))))), M_(qc, A_(G_(s3, M_(ma, Q_(rda))), G_(s4, M_(mb, Q_(rdb)))))))); if (Fo) *Fo = F; return test_(&u, 2) && test_(&F, 2); }
static reg nut(reg mk, reg ml, reg mkl, reg x) { return S_(S_(M_(mkl, Q_(x)), mk), D_(M_(ml, x))); }
static int lhl(int si, int sj, reg mk, reg ml, reg mi, reg mj, reg pk, reg pl, reg pi, reg pj, reg *Do) {
  static reg THREE, MI; if (!THREE.k) { cst_(&THREE, 3, 0, 0); cst_(&MI, 0, -1, 0); }
  reg dl = S_(pk, pl), di = S_(pk, pi), dj = S_(pk, pj), il = I_(dl), iml = I_(ml), mkl = A_(mk, ml), bi = M_(mi, iml), bj = M_(mj, iml), ri = M_(dl, I_(di)), rj = M_(dl, I_(dj)), xi = M_(di, il), xj = M_(dj, il), iS = I_(A_(A_(M_(mk, ml), M_(mkl, A_(mi, mj))), M_(mi, mj)));
  reg al = A_(G_(si, M_(bi, Q_(ri))), G_(sj, M_(bj, Q_(rj)))), be = A_(M_(bi, xi), M_(bj, xj)), nu = M_(iS, A_(A_(M_(mi, nut(mk, ml, mkl, xi)), M_(mj, nut(mk, ml, mkl, xj))), M_(M_(mi, mj), S_(Q_(S_(xj, xi)), ONE))));
  reg pa = M_(al, A_(TWO, al)), pb = M_(be, A_(TWO, be)), pn = M_(nu, A_(THREE, M_(nu, A_(THREE, nu)))), ib = I_(A_(ONE, be)), D = M_(S_(S_(pb, pa), M_(pn, A_(ONE, pa))), Q_(ib)), x, y, t; re_(&x, &D); t = M_(MI, D); re_(&y, &t); if (Do) *Do = D;
  reg z = S_(M_(x, D_(D_(D_(S_(THREE, x))))), T3_(T3_(Q_(y)))); return test_(&x, 0) && test_(&z, 0); }
static __thread lbd LB; static __thread unsigned __int128 LKEY[14]; static __thread int LCH = -1;
static void lset(int ch, const unsigned __int128 *lo, const unsigned __int128 *hi) { if (ch == LCH && !memcmp(LKEY, lo, 112) && !memcmp(LKEY + 7, hi, 112)) return; ensure(); if (!ONE.k) { cst_(&ONE, 1, 0, 0); cst_(&TWO, 2, 0, 0); } lbodies(ch, lo, hi, &LB); memcpy(LKEY, lo, 112); memcpy(LKEY + 7, hi, 112); LCH = ch; }
int lin_try(int cl, int ch, const unsigned __int128 *lo, const unsigned __int128 *hi, int kd, const int *i) {
  lset(ch, lo, hi); const reg *m = LB.m, *p = LB.p; int a = i[0], b = i[1], c = i[2], d = i[3];
  if (kd == 0) return lk0(sb_(cl, a, d) ^ sb_(cl, a, c), !(sb_(cl, b, c) ^ sb_(cl, a, c)), !(sb_(cl, b, d) ^ sb_(cl, a, c)), sb_(cl, a, b) ^ sb_(cl, a, c), m[c], m[d], m[a], m[b], p[c], p[d], p[a], p[b], 0);
  if (kd == 1) return lk4(sb_(cl, a, b) ^ sb_(cl, a, c), sb_(cl, a, b) ^ sb_(cl, a, d), !(sb_(cl, a, b) ^ sb_(cl, b, c)), !(sb_(cl, a, b) ^ sb_(cl, b, d)), m[c], m[d], m[a], m[b], p[c], p[d], p[a], p[b], 0);
  return lhl(sb_(cl, a, c) ^ sb_(cl, a, b), sb_(cl, a, d) ^ sb_(cl, a, b), m[a], m[b], m[c], m[d], p[a], p[b], p[c], p[d], 0); }

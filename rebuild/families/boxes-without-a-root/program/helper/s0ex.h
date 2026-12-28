#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdbool.h>
typedef __int128 I; typedef signed _BitInt(256) W; typedef unsigned __int128 U1;
static int OVF = 0; static long long NMUL = 0;
#define LIM (((I)1) << 118)
static inline I nar(W v) { if (v >= (W)LIM || v <= -(W)LIM) { OVF = 1; return 0; } return (I)v; }
typedef struct { I x, y, r; } D;
#define ONE (((I)1) << 40)
static inline I ab(I a) { return a < 0 ? -a : a; }
static inline I nu1(I M, I m) { return 5 * m <= 2 * M ? (5 * m <= M ? M + ((26 * m) >> 8) + 1 : ((247 * M + 75 * m) >> 8) + 1) : (3 * m <= 2 * M ? ((227 * M + 122 * m) >> 8) + 1 : ((199 * M + 164 * m) >> 8) + 1); }
static inline I nl1(I M, I m) { return 5 * m <= 2 * M ? (5 * m <= M ? (254 * M + 25 * m) >> 8 : (245 * M + 74 * m) >> 8) : (3 * m <= 2 * M ? (226 * M + 120 * m) >> 8 : (198 * M + 162 * m) >> 8); }
static inline I nub(I x, I y) { x = ab(x); y = ab(y); return x <= y ? nu1(y, x) : nu1(x, y); }
static inline I nlb(I x, I y) { x = ab(x); y = ab(y); return x <= y ? nl1(y, x) : nl1(x, y); }
static inline D mk(I x, I y, I r) { D d = {x, y, r}; return d; }
static inline D add(D d, D e) { return mk(d.x + e.x, d.y + e.y, d.r + e.r); }
static inline D neg(D d) { return mk(-d.x, -d.y, d.r); }
static inline D sub(D d, D e) { return mk(d.x - e.x, d.y - e.y, d.r + e.r); }
static inline D conj_(D d) { return mk(d.x, -d.y, d.r); }
static inline bool sm(D d) { const I L = ((I)1) << 61; return d.x < L && d.x > -L && d.y < L && d.y > -L && d.r < L; }
static inline D mul(D d, D e) {
  NMUL++;
  I nd = nub(d.x, d.y), ne = nub(e.x, e.y);
  if (sm(d) && sm(e)) return mk((d.x * e.x - d.y * e.y) >> 40, (d.x * e.y + d.y * e.x) >> 40, ((nd * e.r + ne * d.r + d.r * e.r) >> 40) + 3);
  return mk(nar(((W)d.x * e.x - (W)d.y * e.y) >> 40), nar(((W)d.x * e.y + (W)d.y * e.x) >> 40), nar(((W)nd * e.r + (W)ne * d.r + (W)d.r * e.r) >> 40) + 3);
}
static inline I hi(D d) { return nub(d.x, d.y) + d.r; }
static inline I lo(D d) { I v = nlb(d.x, d.y) - d.r; return v < 0 ? 0 : v; }
static inline bool nz(D d) { if (sm(d)) return d.r * d.r + 1 <= d.x * d.x + d.y * d.y; return (W)d.r * d.r + 1 <= (W)d.x * d.x + (W)d.y * d.y; }
static inline bool nray(D d) { return d.r + 1 <= ab(d.y) || (d.x < 0 && d.r + 1 <= -d.x); }
static inline D cst(I x, I y) { return mk(x, y, 0); }
static const D one = {((I)1) << 40, 0, 0}, zero = {0, 0, 0};
static inline D cube(D z) { return mul(mul(z, z), z); }
static inline D mz(bool m, D d, D e) { return m ? d : mul(d, e); }
static inline W dv(W a, W b) { return b == 0 ? (W)0 : a / b; }
static inline I rootRho(D dp, D dq, I sx, I sy) { D s = cst(sx, sy); return nar(dv((W)hi(sub(dq, mul(mul(s, s), dp))) << 40, lo(dp))) + 1; }
static inline I rootR_(I rho, I sx, I sy) { W q = (W)rho << 40; W n = 2 * (W)nlb(sx, sy); W d = n - 2 * dv(q, n); if (d < 0) d = 0; return nar(dv(q, d)) + 2; }
static inline I rootR(D dp, D dq, I sx, I sy) { return rootR_(rootRho(dp, dq, sx, sy), sx, sy); }
static inline bool rootOK_(D dp, I rho, I sx, I sy, I dl) { I n = nlb(sx, sy); if (lo(dp) < 1 || dl > n) return false; return ((W)rho << 40) <= (W)dl * (2 * (W)n - dl); }
static inline bool rootOK(D dp, D dq, I sx, I sy, I dl) { return rootOK_(dp, rootRho(dp, dq, sx, sy), sx, sy, dl); }
static inline I quoR(D dp, D dq, I sx, I sy) { return nar(dv((W)hi(sub(dq, mul(cst(sx, sy), dp))) << 40, lo(dp))) + 1; }
static inline D quo(D dp, D dq, I sx, I sy) { return mk(sx, sy, quoR(dp, dq, sx, sy)); }
static inline bool quoOK(D dp) { return 1 <= lo(dp); }
static const D om1 = {-(((I)1) << 39), (I)952205001410LL, 2}, om2 = {-(((I)1) << 39), -(I)952205001410LL, 2};
#define CB1 ((W)400 * ((W)1 << 80))
#define CB2 ((W)10000 * ((W)1 << 80))
typedef struct { bool ok; I R; } CB;
static inline CB cbrt_(D dp, D dq, I sx, I sy) {
  CB c = {false, 0}; if (lo(dp) < 1) return c; W rho = dv((W)hi(sub(dq, mul(cube(cst(sx, sy)), dp))) << 40, lo(dp)) + 1; W n = nlb(sx, sy); W E = dv(CB1 * rho, 297 * n * n) + 1; W G = 173 * n - 100 * E; if (G < 0) G = 0; W R = dv(CB2 * rho, G * G) + 1;
  c.ok = 100 * E + 1 <= 173 * n && CB1 * rho <= 297 * n * n * E && CB2 * rho <= R * G * G; if (R >= (W)LIM) { c.ok = false; R = 0; } c.R = (I)R; return c; }
static inline CB cbrtE(D dp, D de, I sx, I sy) {
  CB c = {false, 0}; if (lo(dp) < 1) return c; W rho = dv((W)hi(add(mul(sub(one, cube(cst(sx, sy))), dp), de)) << 40, lo(dp)) + 1; W n = nlb(sx, sy); W E = dv(CB1 * rho, 297 * n * n) + 1; W G = 173 * n - 100 * E; if (G < 0) G = 0; W R = dv(CB2 * rho, G * G) + 1;
  c.ok = 100 * E + 1 <= 173 * n && CB1 * rho <= 297 * n * n * E && CB2 * rho <= R * G * G; if (R >= (W)LIM) { c.ok = false; R = 0; } c.R = (I)R; return c; }
static inline I sqR(I h) { return h + ((107 * h) >> 8) + 1; }
typedef struct { D a, a1, a2, f, f1, nu, kap, ik, K, b, b2, qa, qb, qa3, qb3, am, bm, ab, nk; } BD;
typedef struct { I p1, p2, a1, a2, b1, b2; } WB;
static inline D mkP(D M, D A, D a) { return add(mul(sub(one, M), add(one, mul(A, M))), mul(add(M, M), a)); }
static inline BD mkBDf(D a, D a1, D kap, D ik, D mu, D f, WB w) {
  BD B; B.a = a; B.a1 = a1; B.a2 = mul(a, a); B.f = f; B.f1 = add(one, f); B.nu = neg(mul(mu, a)); B.kap = kap; B.ik = ik; B.K = mul(mul(a, add(a1, a)), add(one, f)); B.b = neg(mul(a, f)); B.b2 = mul(mul(a, a), mul(f, f));
  B.qa = add(one, quo(sub(a, one), one, w.a1, w.a2)); B.qb = add(one, quo(sub(neg(mul(a, f)), one), one, w.b1, w.b2)); B.am = sub(a, one); B.bm = sub(neg(mul(a, f)), one); B.ab = mul(a, add(one, f)); B.qa3 = cube(B.qa); B.qb3 = cube(B.qb); B.nk = mul(B.nu, B.K); return B; }
static inline D mkMu(D M, D A, D a, WB w) { return mul(add(M, M), quo(mkP(M, A, a), one, w.p1, w.p2)); }
static inline BD mkBD(D M, D A, D a, D kap, D ik, WB w) { D mu = mkMu(M, A, a, w), a1 = mul(sub(one, M), A); return mkBDf(a, a1, kap, ik, mu, sub(one, mul(mu, add(a1, a))), w); }
static inline I fl(I v) { return v >> 1; }
static inline D rng(I l, I h) { I c = fl(l + h); return mk(c, 0, ab(h - c) + 1); }
static inline D mM(I s0, I s1) { return rng((s0 * s0) >> 40, ((s1 * s1) >> 40) + 1); }
static inline D mKd(D M, D T) { I h = hi(mul(M, T)); return mk((I)9895604649984LL, 0, ((2 * h * h) >> 40) + 1); }
static inline bool mKok(D M, D T) { return hi(mul(M, T)) <= (I)274877906944LL && quoOK(mKd(M, T)); }
static inline D mI(D k) { return quo(k, one, (I)122167958641LL, 0); }
static inline bool bdOK(D M, D A, D a, D kap, D ik, WB w) { return quoOK(mkP(M, A, a)) && quoOK(sub(a, one)) && quoOK(sub(mkBD(M, A, a, kap, ik, w).b, one)); }
typedef struct { D sg, p2, p3, p0, d3, d0, cu, cv, kr, qs, qt, r, r2; } QE;
static inline D lq(D r, D r2) { return add(add(one, r), r2); }
static QE mkQ0(const BD *B, D r, D iq, D k) {
  QE Q; D r2 = mul(r, r), t = mul(cube(k), r), q1 = mul(add(r, one), iq), f2 = mul(B->f, B->f), u = mul(B->a2, mul(add(r, one), iq)), nt = mul(B->nu, mul(cube(k), r)); D fi = mul(f2, iq);
  D p3 = mul(B->a, add(mul(B->a, add(mul(add(fi, B->f), B->ik), mul(t, sub(q1, B->f1)))), mul(B->a1, mul(B->f1, sub(B->ik, t))))), p0 = neg(mul(B->a2, add(mul(fi, B->ik), mul(t, q1))));
  Q.sg = one; Q.p2 = B->ik; Q.p3 = p3; Q.p0 = p0; Q.d3 = add(p3, mul(nt, sub(u, B->K))); Q.d0 = add(p0, neg(mul(nt, u))); Q.cu = mul(nt, sub(u, B->K)); Q.cv = neg(mul(nt, u)); Q.kr = mul(mul(t, r2), B->ab); Q.qs = B->qa3; Q.qt = mul(r2, B->qb3); Q.r = r; Q.r2 = r2; return Q; }
static QE mkQ1(const BD *B, D r, D k) {
  QE Q; D r2 = mul(r, r), t = mul(cube(k), r), e = mul(sub(sub(mul(mul(B->f, B->f), r), one), B->nu), B->ik), g = mul(mul(cube(k), r), sub(mul(r, r), mul(B->f, B->f))), n2 = mul(B->nu, B->nu);
  Q.sg = B->nu; Q.p2 = mul(B->nu, B->ik); Q.p3 = mul(B->a2, add(e, g)); Q.p0 = zero; Q.d3 = mul(B->a2, add(e, add(g, mul(B->nu, g)))); Q.d0 = zero; Q.cu = mul(mul(B->nu, B->a2), g); Q.cv = zero; Q.kr = mul(mul(t, r2), B->ab); Q.qs = mul(n2, B->qa3); Q.qt = mul(mul(n2, r2), B->qb3); Q.r = r; Q.r2 = r2; return Q; }
static inline D eL(bool m, D p2, D p3, D p0, D x2, D x3, D Zd) { D s = add(mul(mz(m, x2, Zd), p2), mul(p3, x3)); return add(s, m ? p0 : mul(p0, cube(Zd))); }
static inline bool et1(bool m, const BD *B, const QE *Q, D x2, D x3, D Zd) {
  D L = eL(m, Q->p2, Q->p3, Q->p0, x2, x3, Zd), z2 = m ? one : mul(Zd, Zd), s = sub(mz(m, B->a2, z2), x2);
  return nz(sub(mul(mul(L, L), cube(sub(x2, mz(m, B->a, z2)))), mz(m, mul(mul(Q->qs, mul(x3, x3)), mul(s, s)), z2))); }
static inline bool et2(bool m, const BD *B, const QE *Q, D x2, D x3, D y2, D Zd) {
  D L = eL(m, Q->p2, Q->d3, Q->d0, x2, x3, Zd), z2 = m ? one : mul(Zd, Zd), s = sub(mz(m, B->b2, z2), y2);
  return nz(sub(mul(mul(L, L), cube(sub(y2, mz(m, B->b, z2)))), mz(m, mul(mul(Q->qt, mul(x3, x3)), mul(s, s)), z2))); }
typedef signed _BitInt(640) V6;
static inline I idv(I a, W n) { W q = dv((W)ab(a) << 80, n); return a < 0 ? -nar(q) : nar(q); }
static inline D dinv(D d) { W n = (W)d.x * d.x + (W)d.y * d.y - (W)d.r * d.r; if (n < 0) n = 0; return mk(idv(d.x, n), -idv(d.y, n), nar(dv((W)d.r << 80, n)) + 3); }
static inline I rtRho(D dw, I sx, I sy) { return hi(sub(dw, mul(cst(sx, sy), cst(sx, sy)))); }
static inline bool rtOK_(I rho, I sx, I sy, I dl) { I n = nlb(sx, sy); return dl <= n && ((W)rho << 40) <= (W)dl * (2 * (W)n - dl); }
static inline bool lbt(D A, D B, I c) { return ((W)c << 40) + 1 <= (W)lo(A) * lo(B); }
static inline bool szt(bool m, D qs, D L, D xa, D ax, D X, D Z) {
  V6 xh = hi(X), xl = lo(X), zh = m ? ONE : hi(Z), zl = m ? ONE : lo(Z), Lh = hi(L), Ll = lo(L), ah = hi(xa), al = lo(xa), dh = hi(ax), dl = lo(ax); if (OVF) return false; V6 x3h = xh * xh * xh, x3l = xl * xl * xl;
  return (V6)hi(qs) * (x3h * x3h) * (dh * dh) * (zh * zh) + 1 <= ((Ll * Ll * (al * al * al)) << 240) || ((Lh * Lh * (ah * ah * ah)) << 240) + 1 <= (V6)lo(qs) * (x3l * x3l) * (dl * dl) * (zl * zl); }
static inline bool es1(bool m, const BD *B, const QE *Q, D X, D x2, D x3, D Zd) { D z2 = m ? one : mul(Zd, Zd); return szt(m, Q->qs, eL(m, Q->p2, Q->p3, Q->p0, x2, x3, Zd), sub(x2, mz(m, B->a, z2)), sub(mz(m, B->a2, z2), x2), X, Zd); }
static inline bool es2(bool m, const BD *B, const QE *Q, D X, D x2, D x3, D y2, D Zd) { D z2 = m ? one : mul(Zd, Zd); return szt(m, Q->qt, eL(m, Q->p2, Q->d3, Q->d0, x2, x3, Zd), sub(y2, mz(m, B->b, z2)), sub(mz(m, B->b2, z2), y2), X, Zd); }
static inline bool es(D L, D M, D xw, D sx, D Y, D kr, D H2, D HA, D XA, D MA, D PA, D G3, D HB, D XB, D MB) {
  return nz(add(L, XA)) || nz(add(M, XB)) || nray(mul(add(sub(MB, MA), kr), xw)) || lbt(sub(H2, G3), M, hi(mul(G3, add(PA, Y)))) || lbt(sx, sub(HA, HB), hi(Y)); }
static inline bool er(bool m, const BD *B, const QE *Q, D x2, D x3, D y2, D Zd, D g2, D g3) {
  D z2 = m ? one : mul(Zd, Zd), z3 = m ? one : cube(Zd), c2 = cube(g2), c3 = cube(g3), L = eL(m, Q->p2, Q->p3, Q->p0, x2, x3, Zd), M = eL(m, Q->p2, Q->d3, Q->d0, x2, x3, Zd), xw = mul(x3, conj_(mul(B->b, sub(x3, mz(m, one, z3))))), sx = mul(Q->sg, x3), Y = add(mul(Q->cu, x3), mz(m, Q->cv, z3));
  D HA = mz(m, mul(c2, sub(mz(m, B->a2, z2), x2)), Zd), XA = mul(sx, HA), MA = mz(m, mul(c2, B->am), z3), PA = mul(mz(m, mul(sx, c2), Zd), sub(mz(m, B->nk, z2), mul(sub(Q->r2, one), x2))), G3 = mul(Q->r, c3), HB = mz(m, mul(G3, sub(mz(m, B->b2, z2), y2)), Zd), XB = mul(sx, HB), MB = mz(m, mul(Q->r2, mul(G3, B->bm)), z3);
  return es(L, M, xw, sx, Y, Q->kr, c2, HA, XA, MA, PA, G3, HB, XB, MB) && es(L, M, xw, sx, Y, Q->kr, neg(c2), neg(HA), neg(XA), neg(MA), neg(PA), G3, HB, XB, MB) && es(L, M, xw, sx, Y, Q->kr, c2, HA, XA, MA, PA, neg(G3), neg(HB), neg(XB), neg(MB)) && es(L, M, xw, sx, Y, Q->kr, neg(c2), neg(HA), neg(XA), neg(MA), neg(PA), neg(G3), neg(HB), neg(XB), neg(MB)); }
static inline I wfv(unsigned f) { return ((I)(long long)f - 8388608) * 1048576; }
static inline bool et6(bool m, const BD *B, const QE *Q, D x2, D x3, D y2, D Zd, const unsigned w[4]) {
  D z2 = m ? one : mul(Zd, Zd), xa = sub(x2, mz(m, B->a, z2)), yb = sub(y2, mz(m, B->b, z2)); if (!nz(xa) || !nz(yb)) return false; D w2 = mul(B->qa, dinv(xa)), w3 = mul(B->qb, dinv(yb)); if (OVF) return false; I s2 = wfv(w[0]), t2 = wfv(w[1]), s3 = wfv(w[2]), t3 = wfv(w[3]);
  I e2 = rtRho(w2, s2, t2), R2 = rootR_(e2, s2, t2); if (!rtOK_(e2, s2, t2, R2)) return false; I e3 = rtRho(w3, s3, t3), R3 = rootR_(e3, s3, t3); if (!rtOK_(e3, s3, t3, R3)) return false; return er(m, B, Q, x2, x3, y2, Zd, mk(s2, t2, R2), mk(s3, t3, R3)); }
static inline I wgv(unsigned f) { return wfv(f) * 1024; }
static inline D qw(const BD *B, D x3, D z3, unsigned a, unsigned b) { return add(one, mul(B->nu, sub(one, quo(x3, z3, wgv(a), wgv(b))))); }
static inline I lwr(I l, I cx, I cy, I h) { I v = nlb(cx, cy) - sqR(h); if (v < 0) v = 0; return l <= v ? v : l; }
static inline I wbd(I L) { return nar(dv((W)1 << 160, (W)L * L * L)) + 1; }
static inline D qb_(const BD *B, I L) { return add(one, mul(B->nu, sub(one, mk(0, 0, wbd(L))))); }
static inline bool eout(I l, I h_, I cx, I cy, I h) { return h_ + sqR(h) + 1 <= nlb(cx, cy) || nub(cx, cy) + sqR(h) + 1 <= l; }
typedef struct { D b2, w1, a2, xw, f, g3, kf, ab, kA, kB, mA, mB; } LD;
static inline D lW(const LD *B, D r, D r2) { return sub(B->b2, mul(lq(r, r2), B->w1)); }
static inline D lV(const LD *B, D r, D r2) { return add(mul(B->a2, add(r, one)), mul(lq(r, r2), B->xw)); }
static inline bool lbox1(const LD *B, D r) { D r2 = mul(r, r), W_ = lW(B, r, r2), V = lV(B, r, r2); return nz(sub(mul(mul(W_, W_), mul(B->g3, cube(add(r2, B->f)))), mul(B->kf, mul(r2, mul(V, V))))); }
static inline bool lt2(D r, D r2, D r3, D W_, D V, D ab_, D kA, D kB, D mA, D mB) { return nz(add(sub(kA, mul(r, kB)), mul(sub(r, one), W_))) || nray(mul(sub(mul(sub(mul(r3, mB), mA), V), mul(r2, mul(ab_, W_))), conj_(mul(V, sub(r3, one))))); }
static inline bool lbox2p(const LD *B, D r) { D r2 = mul(r, r), r3 = mul(r2, r), W_ = lW(B, r, r2), V = lV(B, r, r2); return lt2(r, r2, r3, W_, V, B->ab, B->kA, B->kB, B->mA, B->mB) && lt2(r, r2, r3, W_, V, B->ab, B->kA, neg(B->kB), B->mA, neg(B->mB)); }
static LD mkLD(const BD *B, D x, D w2, D H2, D H3, D SA, D SB) {
  LD L; L.b2 = B->b2; L.w1 = mul(w2, add(one, mul(x, add(sub(B->K, B->a2), mul(B->kap, SA))))); L.a2 = B->a2; L.xw = mul(mul(x, w2), B->K); L.f = B->f; L.g3 = cube(B->f1); L.kf = mul(mul(B->kap, B->kap), cube(B->f)); L.ab = B->ab; L.kA = mul(B->kap, SA); L.kB = mul(B->kap, SB); L.mA = mul(B->kap, mul(H2, B->am)); L.mB = mul(B->kap, mul(H3, B->bm)); return L; }
static inline bool lout(const BD *B, I xh, D dp) { return (W)xh * xh * xh * hi(dp) + 1 <= ((W)1 << 120) * lo(B->nu); }
typedef struct { D c0, c1, c2, c3, c4; } RC;
static inline D cI(I n) { return mk(0, n, 0); }
static inline D cR(I n) { return mk(n, 0, 0); }
static RC rcoef(I s0, I s1, I A0, I A1, I T0, I T1) {
  D M = mM(s0, s1), A = rng(A0, A1), T = rng(T0, T1), P = mk(3 * A.x, T.x, nub(3 * A.r, T.r)), am = mul(A, M), q2 = sub(sub(A, one), am), q3 = sub(sub(am, A), one), h = cR(ONE / 2), m2 = mul(mul(sub(one, M), add(one, am)), h), Tp = add(sub(one, mul(M, T)), cI(ONE)), Tp2 = mul(Tp, Tp), T2 = mul(T, T);
  D q22 = mul(q2, q2), q32 = mul(q3, q3), q23 = mul(q22, q2), q33 = mul(q32, q3), three = cR(3 * ONE), Q2 = add(mul(three, add(q2, mul(M, q22))), mul(mul(M, M), q23)), Q3 = add(mul(three, add(q3, mul(M, q32))), mul(mul(M, M), q33)), P2 = add(mul(mk(-2 * ONE, -2 * ONE, 0), T), mul(M, T2)), P3 = add(mul(mk(-2 * ONE, 2 * ONE, 0), T), mul(M, T2));
  D W1 = mul(add(add(mul(cI(2 * ONE), add(add(mul(cR(-6 * ONE), A), mul(three, sub(q22, q32))), mul(M, sub(q23, q33)))), mul(cR(2 * ONE), T2)), add(mul(Q2, P2), mul(Q3, P3))), cR(ONE / 8)), W = add(mul(cI(ONE / 2), P), mul(M, W1)), m22 = mul(mul(m2, m2), Tp2), m12 = mul(mul(M, m2), Tp2);
  RC c = {m12, mul(cR(2 * ONE), m22), add(mul(mul(M, M), Tp2), W), mul(cR(2 * ONE), m12), m22}; return c; }
static inline D rF(const RC *c, D u) { return add(c->c0, mul(u, add(c->c1, mul(u, add(c->c2, mul(u, add(c->c3, mul(u, c->c4)))))))); }
static inline D rG(const RC *c, D u, D v) { D s = add(u, v), uv = mul(u, v), s2 = sub(mul(s, s), uv); return add(add(c->c1, mul(c->c2, s)), add(mul(c->c3, s2), mul(c->c4, mul(s, sub(mul(s, s), add(uv, uv)))))); }
static inline I rstep(const RC *c, D V, I ux, I uy) { D v = cst(ux, uy); D g = rG(c, V, v); if (lo(g) < 1) { OVF = 1; return 0; } return nar(dv((W)hi(rF(c, v)) << 40, lo(g))) + 1; }
typedef struct { D s[3], t[3], r31, eb, r2; I qah, qbh, cuh, cvh; } FE;
static inline I mx(I a, I b) { return a >= b ? a : b; }
static FE mkFE(const BD *B, D r, D dq, const QE *Qp, const QE *Qm) {
  FE F; D om_[3] = {one, om1, om2}; F.r2 = Qp->r2; D ar = mul(B->qa, F.r2), ab = mul(B->qa, B->b), ba = mul(B->qb, B->a); F.s[0] = sub(ar, B->qb); F.t[0] = sub(ba, ab); for (int j = 1; j < 3; j++) { F.s[j] = sub(ar, mul(om_[j], B->qb)); F.t[j] = sub(mul(om_[j], ba), ab); }
  F.r31 = sub(dq, one); F.eb = neg(add(B->nk, mul(sub(r, one), B->b2))); F.qah = hi(B->qa); F.qbh = hi(B->qb); F.cuh = mx(hi(Qp->cu), hi(Qm->cu)); F.cvh = mx(hi(Qp->cv), hi(Qm->cv)); return F; }
static long long NNAT = 0;
static bool ft(bool m, const BD *B, const FE *F, D V, I xl, int w) {
  D x2, z2; W zl, zh; if (m) { x2 = mul(V, V); z2 = one; zl = zh = ONE; } else { x2 = one; z2 = mul(V, V); I a = lo(V), b = hi(V); zl = ((W)a * a) >> 40; zh = (((W)b * b) >> 40) + 1; }
  D y2 = m ? mul(F->r2, x2) : F->r2, u = sub(x2, mz(m, B->a, z2)), v = sub(y2, mz(m, B->b, z2)), d = sub(mz(m, B->a2, z2), x2), e = add(mz(m, F->eb, z2), m ? mul(F->r31, x2) : F->r31); W l = 1; for (int j = 0; j < 3; j++) l *= lo(add(m ? mul(F->s[j], x2) : F->s[j], mz(m, F->t[j], z2)));
  if (OVF) return false; W uh = hi(u), vh = hi(v), dl = lo(d), dh = hi(d), eh = hi(e), ph = (((W)F->qah * vh) >> 40) + 1, qh = (((W)F->qbh * uh) >> 40) + 1; NNAT += 40; if (xl < 1 || l == 0 || dl == 0) return false;
  W ch = F->cuh + (m ? ((W)F->cvh << 120) / ((W)xl * xl * xl) + 1 : (W)F->cvh); if (!m && hi(V) > ONE) return false;
  typedef signed _BitInt(640) V6; V6 L = (V6)zl * dl * dl * l; V6 q3 = (V6)qh * qh * qh, p3 = (V6)ph * ph * ph, uv = (V6)uh * uh * uh * ((V6)vh * vh * vh), ld = (V6)1 << w; V6 R1 = (V6)zh * q3 * eh * (2 * dh + eh), R2 = 2 * uv + ld * ld * ((V6)zh * (dh * dh * p3 + (dh + eh) * (dh + eh) * q3));
  return ((L * ld) << 41) > ((R1 * ld) << 41) + ch * R2; }

// node_ar.h : order-2 values of RT0A.P384 (.r / .g) in double, NORMALIZED coordinates (box deviations in [-1, 1]: all half widths 1), with the same error formulas;
// weights sigma^p r^q as in U0AN.WvV1 (mul, inv, add with alignment by powers of U = sigma^eU and R). A failed step gives bad = true and is handed on.
#pragma once
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <string>
#include <algorithm>
typedef double D;
static thread_local int FIX = 0, FLT = 0; static const D AU = 48 * 8.271806125530277e-25, BIG = 1.2676506002282294e30;      // FIX: the packed numbers are fixed point at 2^-80 (about 24 units per product), below 2^108; FLT: this run is for the floating arithmetic
static const D RND = 1e-15;          // reserve per product for the rounding of double, relative to the size of the factors
struct G { D x[10], y[10]; D e, f; bool re, bad; };          // real part x + e, imaginary part y + f; re: y = 0
struct Box { D lim[10]; D c[3], h[3]; int eU; G Rp[48], Up[48]; int nR, nU; long nm; };
extern thread_local Box *BB;
// patch_range_v1: a packed number must have all raw coefficients below 2^108 (Lean: okM), and e + f below 2^107
static inline void rchk(G &r) { const D *l = BB->lim; int o = 0; for (int i = 0; i < 10; i++) o |= (fabs(r.x[i]) > l[i]) | (fabs(r.y[i]) > l[i]); if (o || r.e + r.f > .5 * l[0]) r.bad = true; }

static inline void pmul(const D *__restrict a, const D *__restrict b, D *__restrict o) {
  D a0 = a[0], b0 = b[0];
  for (int i = 0; i < 10; i++) o[i] = a0 * b[i] + b0 * a[i];
  o[0] = a0 * b0;
  o[4] += a[1] * b[1]; o[5] += a[1] * b[2] + a[2] * b[1]; o[6] += a[1] * b[3] + a[3] * b[1];
  o[7] += a[2] * b[2]; o[8] += a[2] * b[3] + a[3] * b[2]; o[9] += a[3] * b[3];
}
static inline D nl(const D *a) { return fabs(a[1]) + fabs(a[2]) + fabs(a[3]); }
static inline D nq(const D *a) { D s = 0; for (int i = 4; i < 10; i++) s += fabs(a[i]); return s; }
struct Nm { D c, l, q, m; };
static inline Nm nrm(const D *a, D e) { Nm n; n.c = fabs(a[0]); n.l = nl(a); n.q = nq(a); n.m = n.c + n.l + n.q + e; return n; }
static inline D nu(const Nm &p, D e, const Nm &q, D f) { return p.c * f + p.l * (q.q + f) + p.q * (q.l + q.q + f) + e * q.m; }

static inline G gcst(D a, D b = 0) { G r; memset(&r, 0, sizeof r); r.x[0] = a; r.y[0] = b; r.re = b == 0; return r; }
static inline G gbad() { G r = gcst(0); r.bad = true; return r; }
static inline G gpar(int t) { G r = gcst(BB->c[t]); r.x[1 + t] = BB->h[t]; return r; }
static inline G gneg(const G &a) { G r; for (int i = 0; i < 10; i++) { r.x[i] = -a.x[i]; r.y[i] = -a.y[i]; } r.e = a.e; r.f = a.f; r.re = a.re; r.bad = a.bad; return r; }
static inline G gadd(const G &a, const G &b) { G r; for (int i = 0; i < 10; i++) { r.x[i] = a.x[i] + b.x[i]; r.y[i] = a.y[i] + b.y[i]; } r.e = a.e + b.e; r.f = a.f + b.f; r.re = a.re && b.re; r.bad = a.bad || b.bad; if (FIX) rchk(r); return r; }
static inline G gsub(const G &a, const G &b) { G r; for (int i = 0; i < 10; i++) { r.x[i] = a.x[i] - b.x[i]; r.y[i] = a.y[i] - b.y[i]; } r.e = a.e + b.e; r.f = a.f + b.f; r.re = a.re && b.re; r.bad = a.bad || b.bad; if (FIX) rchk(r); return r; }
static inline bool gz0(const G &a) { if (a.x[0] != 0 || a.e != 0 || a.f != 0) return false; for (int i = 0; i < 10; i++) if (a.x[i] != 0 || a.y[i] != 0) return false; return true; }
static inline G gmul(const G &a, const G &b) {
  if (a.bad || b.bad) return gbad();
  if (gz0(a) || gz0(b)) return gcst(0);      // patch_zero_v1: an exact zero stays exact (Lean's text has no such term)
  BB->nm++;
  G r; r.bad = false; r.re = a.re && b.re;
  Nm ax = nrm(a.x, a.e), bx = nrm(b.x, b.e);
  if (r.re) {
    pmul(a.x, b.x, r.x); memset(r.y, 0, sizeof r.y);
    r.e = nu(ax, a.e, bx, b.e) + a.f * b.f + RND * ax.m * bx.m; r.f = ax.m * b.f + bx.m * a.f; if (FIX) { r.e += AU; r.f += AU; if (ax.m * bx.m > BIG) r.bad = true; rchk(r); } return r;
  }
  if (a.re || b.re) {                                   // real x complex
    const G &p = a.re ? a : b, &g = a.re ? b : a; const Nm &px = a.re ? ax : bx, &gx = a.re ? bx : ax; Nm gy = nrm(g.y, g.f);
    pmul(p.x, g.x, r.x); pmul(p.x, g.y, r.y);
    r.e = nu(gx, g.e, px, p.e) + gy.m * p.f + RND * px.m * gx.m; r.f = nu(gy, g.f, px, p.e) + gx.m * p.f + RND * px.m * gy.m; if (FIX) { r.e += AU; r.f += AU; if (px.m * (gx.m + gy.m) > BIG) r.bad = true; rchk(r); } return r;
  }
  Nm ay = nrm(a.y, a.f), by = nrm(b.y, b.f); D t[10], s[10];
  pmul(a.x, b.x, r.x); pmul(a.y, b.y, t); pmul(a.x, b.y, r.y); pmul(a.y, b.x, s);
  for (int i = 0; i < 10; i++) { r.x[i] -= t[i]; r.y[i] += s[i]; }
  r.e = nu(ax, a.e, bx, b.e) + nu(ay, a.f, by, b.f) + RND * (ax.m * bx.m + ay.m * by.m);
  r.f = nu(ax, a.e, by, b.f) + nu(ay, a.f, bx, b.e) + RND * (ax.m * by.m + ay.m * bx.m); if (FIX) { r.e += AU; r.f += AU; if ((ax.m + ay.m) * (bx.m + by.m) > BIG) r.bad = true; rchk(r); }
  return r;
}
static inline D mgR(const G &a) { return nrm(a.x, a.e).m; }
static inline D mgI(const G &a) { return nrm(a.y, a.f).m; }
static inline D gsz(const G &a) { return mgR(a) + mgI(a); }
static inline D glo(const G &a) { return a.x[0] - (nl(a.x) + nq(a.x) + a.e); }     // lower bound of the real part
static inline G gwid(G a, D r) { a.e += r; a.f += r; return a; }
static inline D gab(const G &a) { return hypot(a.x[0], a.y[0]); }
static inline D grel(const G &a) { if (a.bad) return 1e300; D c = gab(a); return c > 0 ? (a.e + a.f) / c : 1e299; }
static inline D gdev(const G &a) { D s = a.e + a.f; for (int i = 1; i < 10; i++) s += hypot(a.x[i], a.y[i]); return s; }
extern thread_local int RCP;                                                        // 0: size of e = |Re| + |Im| (Lean, rcpM); 1: Euclidean
static inline G grcp(const G &a) {
  if (a.bad) return a;
  D u = a.x[0], v = a.y[0], d = u * u + v * v; if (!(d > 0) || !std::isfinite(d)) return gbad();
  D cr = u / d, ci = -v / d; if (FIX) { cr = ldexp(std::nearbyint(ldexp(cr, 80)), -80); ci = ldexp(std::nearbyint(ldexp(ci, 80)), -80); } G c = gcst(cr, ci), e = gsub(gcst(1), gmul(c, a));
  D m = RCP ? hypot(mgR(e), mgI(e)) : gsz(e); if (!(m < 1)) return gbad();
  G r = gmul(c, gadd(gcst(1), gadd(e, gmul(e, e))));
  return gwid(r, (RCP ? hypot(cr, ci) : fabs(cr) + fabs(ci)) * m * m * m / (1 - m));
}
// ---- roots, as in U0AN.RootV1 (hints c = t0^(2/3), k = 1 / t0 and K = 1 / sqrt x0)
static inline G grk(const G &T, D c, D k) {
  if (T.bad) return T;
  G Y = gsub(gmul(gcst(k), T), gcst(1)), M = gmul(gcst(c), gadd(gcst(1), gsub(gmul(gcst(2. / 3), Y), gmul(gcst(1. / 9), gmul(Y, Y)))));
  G Q = gsub(gmul(T, T), gmul(M, gmul(M, M))); D l = glo(M), p = gsz(Q); if (!(l > 0)) return gbad();
  D d = p / (l * l); if (!(d < l)) return gbad();
  return gwid(M, p / (3 * l * (l - d)));
}
static inline G gsq(const G &X0, D cr, D ci) {
  if (X0.bad) return X0;
  G X = X0; D rm = X.e + X.f; X.e = X.f = 0; G K = gcst(cr, ci), E = gsub(gmul(gmul(K, K), X), gcst(1));
  G M = gmul(K, gmul(X, gadd(gcst(1), gadd(gmul(gcst(-.5), E), gmul(gcst(.375), gmul(E, E)))))), V = gmul(K, M), Q = gsub(X, gmul(M, M));
  D l = glo(V) / hypot(cr, ci), p = gsz(Q) + rm; if (!(l > 0) || !(4 * p <= l * l)) return gbad();
  D d = 2 * p / (3 * l); if (!(d < 2 * l)) return gbad();
  return gwid(M, p / (2 * l - d));
}
// ---- values with weights
struct W { G a; int p, q; };
static inline W wv(const G &a, int p = 0, int q = 0) { W r; r.a = a; r.p = p; r.q = q; return r; }
static inline W K(int n) { return wv(gcst(n)); }
static inline G gpow(G *P, int &n, int k) { while (n < k) { P[n + 1] = gmul(P[n], P[1]); n++; } return P[k]; }
static inline G wsh(const W &x, int p0, int q0) {
  int dp = x.p - p0, dq = x.q - q0; if (dp == 0 && dq == 0) return x.a;
  if (dp < 0 || dq < 0 || dp % BB->eU || dq > 40 || dp / BB->eU > 40) return gbad();
  G r = x.a; if (dq) r = gmul(gpow(BB->Rp, BB->nR, dq), r); if (dp) r = gmul(gpow(BB->Up, BB->nU, dp / BB->eU), r); return r;
}
static inline W operator*(const W &a, const W &b) { return wv(gmul(a.a, b.a), a.p + b.p, a.q + b.q); }
static int ZR0 = 1; static inline bool wz(const W &a) { if (!ZR0 || a.a.bad || a.a.e != 0 || a.a.f != 0) return false; for (int i = 0; i < 10; i++) if (a.a.x[i] != 0 || a.a.y[i] != 0) return false; return true; }      // exact zero: the other operand keeps its weights 
static inline W operator+(const W &a, const W &b) { if (wz(a)) return b; if (wz(b)) return a; int p = std::min(a.p, b.p), q = std::min(a.q, b.q); return wv(gadd(wsh(a, p, q), wsh(b, p, q)), p, q); }
static inline W operator-(const W &a) { return wv(gneg(a.a), a.p, a.q); }
static inline W operator-(const W &a, const W &b) { if (wz(b)) return a; if (wz(a)) return -b; int p = std::min(a.p, b.p), q = std::min(a.q, b.q); return wv(gsub(wsh(a, p, q), wsh(b, p, q)), p, q); }
static inline W inv(const W &a) { return wv(grcp(a.a), -a.p, -a.q); }
static inline W wt(const W &a, int p, int q) { return wv(a.a, a.p + p, a.q + q); }
static inline W pick(bool f, const W &x, const W &y) { return f ? y : x; }
static inline D rel(const W &a) { return grel(a.a); }
static inline void box_init(Box &B, const D *lo, const D *hi, int eU) {
  BB = &B; B.eU = eU; B.nm = 0;
  for (int t = 0; t < 3; t++) { B.c[t] = (lo[t] + hi[t]) / 2; B.h[t] = (hi[t] - lo[t]) / 2; }
  { const D L = 3.2e32, *h = B.h; const D hh[10] = {1, h[0], h[1], h[2], h[0] * h[0], h[0] * h[1], h[0] * h[2], h[1] * h[1], h[1] * h[2], h[2] * h[2]}; for (int i = 0; i < 10; i++) B.lim[i] = L * hh[i]; }      // 3.2e32 < 2^108 = 3.245e32
  B.Rp[0] = B.Up[0] = gcst(1); B.Up[1] = gpar(0); B.Rp[1] = gpar(1); B.nR = B.nU = 1;
}

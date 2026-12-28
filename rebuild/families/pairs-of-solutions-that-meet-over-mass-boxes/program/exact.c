/* exact.c: a pair of solutions at one point (m2, m3) with some fifty digits, the inverse of its twelve by twelve derivatives, and both as the certificate cp_<k> of a block.
   Numbers: whole numbers of 256 bits in units of 2^-192. */
#include <stdio.h>
typedef unsigned __int128 u128; typedef __int128 i128;
typedef struct { uint64_t v[4]; } W;                    /* two's complement */
typedef struct { W a, b, c, d; } R;                     /* a + b s with s^2 = w, and the derivative c + d s of it by w */
static inline W wa(W x, W y) { u128 t = 0; W z; for (int i = 0; i < 4; i++) { t += (u128)x.v[i] + y.v[i]; z.v[i] = (uint64_t)t; t >>= 64; } return z; }
static inline W wn(W x) { u128 t = 1; W z; for (int i = 0; i < 4; i++) { t += (u128)~x.v[i]; z.v[i] = (uint64_t)t; t >>= 64; } return z; }
static inline int neg(W x) { return x.v[3] >> 63; }
static inline W ws(W x, W y) { return wa(x, wn(y)); }
static inline W wm(W x, W y) { int s = neg(x) ^ neg(y); if (neg(x)) x = wn(x); if (neg(y)) y = wn(y); uint64_t p[8] = {0};
  for (int i = 0; i < 4; i++) { u128 t = 0; for (int j = 0; j < 4; j++) { t += (u128)x.v[i] * y.v[j] + p[i + j]; p[i + j] = (uint64_t)t; t >>= 64; } p[i + 4] = (uint64_t)t; }
  W z = {{p[3], p[4], p[5], p[6]}}; return s ? wn(z) : z; }
static inline W wt(W x, int c) { int s = neg(x) ^ (c < 0); if (neg(x)) x = wn(x); uint64_t k = c < 0 ? -(int64_t)c : c; u128 t = 0; W z; for (int i = 0; i < 4; i++) { t += (u128)x.v[i] * k; z.v[i] = (uint64_t)t; t >>= 64; } return s ? wn(z) : z; }
static inline W wi(W x, int c) { x.v[3] += (uint64_t)(int64_t)c; return x; }
static W of(double d) { W z = {{0, 0, 0, 0}}; if (d == 0) return z; int e; uint64_t m = (uint64_t)ldexp(frexp(fabs(d), &e), 53); int s = e - 53 + 192; if (s < 0) { m = s > -64 ? m >> -s : 0; s = 0; } int l = s / 64, r = s % 64;
  if (l < 4) z.v[l] |= m << r; if (r && l + 1 < 4) z.v[l + 1] |= m >> (64 - r); return d < 0 ? wn(z) : z; }
static double to(W x) { int s = neg(x); if (s) x = wn(x); double d = ldexp((double)x.v[3], 0) + ldexp((double)x.v[2], -64) + ldexp((double)x.v[1], -128) + ldexp((double)x.v[0], -192); return s ? -d : d; }
static W inv(W x) { W y = of(1 / to(x)); for (int k = 0; k < 4; k++) y = wa(y, wm(y, wi(wn(wm(x, y)), 1))); return y; }
static inline R rn(W x) { R z = {x, {{0}}, {{0}}, {{0}}}; return z; }
static inline R ra(R x, R y) { R z = {wa(x.a, y.a), wa(x.b, y.b), wa(x.c, y.c), wa(x.d, y.d)}; return z; }
static inline R rt(R x, int k) { R z = {wt(x.a, k), wt(x.b, k), wt(x.c, k), wt(x.d, k)}; return z; }
static inline R rk(R x, W k) { R z = {wm(x.a, k), wm(x.b, k), wm(x.c, k), wm(x.d, k)}; return z; }
static inline R rs(R x, W k) { x.a = wa(x.a, k); return x; }
static inline R ri(R x, int k) { x.a = wi(x.a, k); return x; }
static inline R rm(R x, R y, W w) { W bb = wm(x.b, y.b); R z; z.a = wa(wm(x.a, y.a), wm(w, bb)); z.b = wa(wm(x.a, y.b), wm(x.b, y.a));
  z.c = wa(wa(wa(wm(x.c, y.a), wm(x.a, y.c)), bb), wm(w, wa(wm(x.d, y.b), wm(x.b, y.d)))); z.d = wa(wa(wm(x.c, y.b), wm(x.a, y.d)), wa(wm(x.d, y.a), wm(x.b, y.c))); return z; }
#include "chart.c"
static const int OTHER[5] = {0, 1, 3, 4, 5};            /* V2 = 1 */
static void pair(W m2, W m3, const W *Z, W *E, W (*J)[12]) { R y[6], F[6], D[6][6]; W o = {{0}}, one = {{0, 0, 0, 1}}, w = Z[6];
  for (int i = 0; i < 6; i++) { y[i].a = Z[i]; y[i].b = one; y[i].c = y[i].d = o; } for (int i = 0; i < 5; i++) y[OTHER[i]].b = Z[7 + i]; chart(m2, m3, w, y, F, D);
  for (int k = 0; k < 6; k++) { E[k] = F[k].a; E[6 + k] = F[k].b; for (int j = 0; j < 6; j++) { J[k][j] = D[k][j].a; J[6 + k][j] = D[k][j].b; } J[k][6] = F[k].c; J[6 + k][6] = F[k].d;
    for (int i = 0; i < 5; i++) { J[k][7 + i] = wm(w, D[k][OTHER[i]].b); J[6 + k][7 + i] = D[k][OTHER[i]].a; } } }
/* B = A^-1 B for n columns; rows are exchanged so that the largest number stands on the diagonal */
static int eliminate(W (*A)[12], W *B, int n) { for (int c = 0; c < 12; c++) { int p = c; for (int r = c + 1; r < 12; r++) if (fabs(to(A[r][c])) > fabs(to(A[p][c]))) p = r; if (to(A[p][c]) == 0) return 1;
    if (p != c) { for (int j = 0; j < 12; j++) { W t = A[c][j]; A[c][j] = A[p][j]; A[p][j] = t; } for (int j = 0; j < n; j++) { W t = B[c * n + j]; B[c * n + j] = B[p * n + j]; B[p * n + j] = t; } }
    W q = inv(A[c][c]); for (int j = c; j < 12; j++) A[c][j] = wm(A[c][j], q); for (int j = 0; j < n; j++) B[c * n + j] = wm(B[c * n + j], q);
    for (int r = 0; r < 12; r++) if (r != c) { W f = A[r][c]; for (int j = c; j < 12; j++) A[r][j] = ws(A[r][j], wm(f, A[c][j])); for (int j = 0; j < n; j++) B[r * n + j] = ws(B[r * n + j], wm(f, B[c * n + j])); } } return 0; }
/* the nearest whole number to x 2^60, halves to the even one */
static i128 whole(W x) { int s = neg(x); if (s) x = wn(x); u128 h = ((u128)x.v[3] << 60) | (x.v[2] >> 4); uint64_t r = x.v[2] & 15; int up = r > 8 || (r == 8 && (x.v[1] || x.v[0] || (h & 1))); h += up; return s ? -(i128)h : (i128)h; }
static char *put(char *o, i128 n) { char b[48]; int k = 0; int s = n < 0; u128 u = s ? -(u128)n : (u128)n; do { b[k++] = '0' + (int)(u % 10); u /= 10; } while (u); if (s) { *o++ = '('; *o++ = '-'; } while (k) *o++ = b[--k]; if (s) *o++ = ')'; return o; }
static char *say(char *o, const char *s) { while (*s) *o++ = *s++; return o; }
static char *cint(char *o, i128 n) { o = say(o, "(CInt.mk "); o = put(o, n); return say(o, " 0)"); }
static char *vec(char *o, const i128 *x) { o = say(o, "(Vec6CInt.mk"); for (int i = 0; i < 6; i++) { *o++ = ' '; o = cint(o, x[i]); } *o++ = ')'; return o; }
/* a2, a3 whole numbers in units of 2^-60; z: the pair nearby, afterwards the pair (twelve doubles); rad: the radii of the certificate; text: its numbers as Lean wants them.  Answer 0 = found */
int certificate(int64_t a2, int64_t a3, double *z, int64_t *rad, char *text) {
  W m2 = {{0, 0, (uint64_t)a2 << 4, (uint64_t)a2 >> 60}}, m3 = {{0, 0, (uint64_t)a3 << 4, (uint64_t)a3 >> 60}}, Z[12], E[12], J[12][12], X[144]; if (!newton((double)a2 / 0x1p60, (double)a3 / 0x1p60, z, 0)) return 1; for (int i = 0; i < 12; i++) Z[i] = of(z[i]);
  for (int k = 0;; k++) { if (k == 12) return 2; pair(m2, m3, Z, E, J); if (eliminate(J, E, 1)) return 3; double a = 0; for (int i = 0; i < 12; i++) { Z[i] = ws(Z[i], E[i]); if (fabs(to(E[i])) > a) a = fabs(to(E[i])); } if (a < 1e-40) break; if (!(a < 1)) return 4; }
  pair(m2, m3, Z, E, J); memset(X, 0, sizeof X); for (int i = 0; i < 12; i++) X[13 * i].v[3] = 1; if (eliminate(J, X, 12)) return 5;
  W K; { u128 r = 0; uint64_t n[4] = {0, 0, 0, 1ull << 46}; for (int i = 3; i >= 0; i--) { r = r << 64 | n[i]; K.v[i] = (uint64_t)(r / 6103515625u); r %= 6103515625u; } }      /* 2^60 / 10^14 */
  for (int i = 0; i < 12; i++) { W s = {{0}}; for (int j = 0; j < 12; j++) s = wa(s, neg(X[12 * i + j]) ? wn(X[12 * i + j]) : X[12 * i + j]); s = wm(s, K); rad[i] = (int64_t)s.v[3] + ((s.v[2] | s.v[1] | s.v[0]) ? 1 : 0) + 4096; z[i] = to(Z[i]); }
  i128 x[6], v[6], w[6] = {0}, o[6] = {0}; for (int i = 0; i < 6; i++) x[i] = whole(Z[i]); w[0] = whole(Z[6]); v[2] = (i128)1 << 60; for (int i = 0; i < 5; i++) v[OTHER[i]] = whole(Z[7 + i]);
  char *t = say(text, "7 2 "); t = vec(t, x); for (int i = 0; i < 5; i++) { *t++ = ' '; t = vec(t, o); } *t++ = ' '; t = vec(t, w); *t++ = ' '; t = vec(t, v); for (int i = 0; i < 5; i++) { *t++ = ' '; t = vec(t, o); }
  t = say(t, " (Vec6Int.mk"); for (int i = 0; i < 6; i++) { *t++ = ' '; t = put(t, rad[i]); } t = say(t, ") "); t = put(t, rad[6]); t = say(t, " (Vec6Int.mk"); for (int i = 0, k = 7; i < 6; i++) { *t++ = ' '; t = put(t, i == 2 ? 1 : rad[k++]); } t = say(t, ") [");
  for (int i = 0; i < 12; i++) { if (i) t = say(t, ", "); *t++ = '['; for (int j = 0; j < 12; j++) { if (j) t = say(t, ", "); t = cint(t, whole(X[12 * i + j])); } *t++ = ']'; } t = say(t, "] 1"); *t = 0; return 0; }
/* how well the ball of the certificate lies inside of the tube of a box: smallest (radius - distance) / radius over the twelve numbers; c: its 78 coefficients, r: its 13 radii, both in units of 2^-60 as in the text */
double inside(const double *z, const int64_t *rad, const double *c, const double *r, double a, double b) {
  double q[6] = {1, a, b, a * a, a * b, b * b}, best = 99; for (int j = 0; j < 12; j++) { double s = 0, u; if (j < 6) { for (int m = 0; m < 6; m++) s += c[6 * m + j] * q[m]; u = r[j]; } else if (j == 6) { for (int m = 0; m < 6; m++) s += c[36 + m] * q[m]; u = r[6]; }
    else { int k = OTHER[j - 7]; for (int m = 0; m < 6; m++) s += c[42 + 6 * m + k] * q[m]; u = r[7 + k]; } double d = fabs(z[j] * 0x1p60 - s) + (double)rad[j] + 8; if ((u - d) / u < best) best = (u - d) / u; } return best; }

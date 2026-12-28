#include <lean/lean.h>
/* multipliers for the combined test of a square (only a choice, no proof): X = a f + b V + l R + m J, wanted Im X = -1 at the centre and little variation.
   in: 4 functions (f, V, R, J), each 71 numbers: present (0/1 in the last place as rest >= 0, -1 = absent), 35 coefficients (re, im), rest; out: margin, then 7 numbers a, br, bi, lr, li, mr, mi */
extern char *getenv(const char *);
extern int atoi(const char *);
static double fabs_(double x) { return x < 0 ? -x : x; }
static double sqrt_(double x) { return __builtin_sqrt(x); }
LEAN_EXPORT lean_object *scl_mode(lean_object *x);
#define NS 35
/* monomials in the order of the places 0 30 35 37 43 60 65 67 70 72 73 74 78 80 86 90 95 97 100 102 103 104 105 107 108 109 110 111 113 115 116 117 121 123 129; 1 = has the unknown */
static const int hz[NS] = {0,0,0,0,1,0,0,0,0,0,1,0,1,1,1,0,0,0,0,0,1,0,0,0,1,0,1,0,1,0,1,1,1,1,1};
static int solve(int n, double A[7][7], double *b) { /* Gauss with pivot, solution in b */
  for (int i = 0; i < n; i++) { int p = i; for (int j = i + 1; j < n; j++) if (fabs_(A[j][i]) > fabs_(A[p][i])) p = j; if (fabs_(A[p][i]) < 1e-280) return 0;
    if (p != i) { for (int k = 0; k < n; k++) { double t = A[i][k]; A[i][k] = A[p][k]; A[p][k] = t; } double t = b[i]; b[i] = b[p]; b[p] = t; }
    for (int j = i + 1; j < n; j++) { double f = A[j][i] / A[i][i]; if (f == 0) continue; for (int k = i; k < n; k++) A[j][k] -= f * A[i][k]; b[j] -= f * b[i]; } }
  for (int i = n - 1; i >= 0; i--) { double s = b[i]; for (int k = i + 1; k < n; k++) s -= A[i][k] * b[k]; b[i] = s / A[i][i]; }
  return 1; }
/* rows of the variation for the variables in use; returns the best margin 1 - variation */
static double lp(int nv, int nr, double r[][7], const double *h, const double *rest, double *best) {
  double c[7], w[2 * NS + 8]; double bm = -1e9; for (int i = 0; i < nr; i++) w[i] = 1; double wr[7]; for (int k = 0; k < nv; k++) wr[k] = 1;
  for (int it = 0; it < 24; it++) { double A[7][7]; for (int a = 0; a < nv; a++) for (int b = 0; b < nv; b++) A[a][b] = 0;
    for (int i = 0; i < nr; i++) for (int a = 0; a < nv; a++) { double t = w[i] * r[i][a]; if (t != 0) for (int b = 0; b < nv; b++) A[a][b] += t * r[i][b]; }
    double tr = 0; for (int a = 0; a < nv; a++) { A[a][a] += wr[a] * rest[a] * rest[a]; tr += A[a][a]; } for (int a = 0; a < nv; a++) A[a][a] += 1e-13 * tr + 1e-300;
    for (int a = 0; a < nv; a++) c[a] = h[a]; if (!solve(nv, A, c)) break; double s = 0; for (int a = 0; a < nv; a++) s += h[a] * c[a]; if (!(s > 0)) break; for (int a = 0; a < nv; a++) c[a] = -c[a] / s;
    double v = 0; for (int i = 0; i < nr; i++) { double x = 0; for (int a = 0; a < nv; a++) x += r[i][a] * c[a]; x = fabs_(x); v += x; w[i] = 1 / (x + 1e-5); } for (int a = 0; a < nv; a++) { double x = fabs_(c[a]) * rest[a]; v += x; wr[a] = 1 / (x + 1e-5); }
    if (1 - v > bm) { bm = 1 - v; for (int a = 0; a < nv; a++) best[a] = c[a]; } }
  return bm; }
extern int printf(const char *, ...);
static const int plc_[NS] = {0,30,35,37,43,60,65,67,70,72,73,74,78,80,86,90,95,97,100,102,103,104,105,107,108,109,110,111,113,115,116,117,121,123,129};
static int dbg_(void) { static int m = -1; if (m < 0) { const char *s = getenv("SCLDBG"); m = s ? atoi(s) : 0; } return m; }
LEAN_EXPORT lean_object *scl_lp(lean_object *d_, uint32_t use) {
  const double *d = lean_float_array_cptr(d_); lean_object *o = lean_mk_empty_float_array(lean_box(8)); double *q = lean_float_array_cptr(o); lean_sarray_set_size(o, 8); for (int i = 0; i < 8; i++) q[i] = 0; q[0] = -1;
  double sc[4]; int on[4]; for (int k = 0; k < 4; k++) { const double *x = d + 71 * k; on[k] = x[70] >= 0 && ((use >> k) & 1); double m = 0; for (int i = 0; i < 70; i++) if (fabs_(x[i]) > m) m = fabs_(x[i]); sc[k] = m > 0 ? 1 / m : 0; if (!(m > 0)) on[k] = 0; }
  /* variables: 0 a, 1 br, 2 bi, 3 lr, 4 li, 5 mr, 6 mi; function and whether the multiplier is i */
  static const int fk[7] = {0, 1, 1, 2, 2, 3, 3}, im[7] = {0, 0, 1, 0, 1, 0, 1}; double best = -1; double bc[7] = {0};
  for (int z = 0; z < 2; z++) { int id[7], nv = 0; for (int v = 0; v < 7; v++) if (on[fk[v]] && !(v == 2 && z == 0)) id[nv++] = v; if (z == 1 && !on[1]) break; if (nv == 0) break;
    double r[2 * NS][7], h[7], rs[7]; int nr = 0; for (int a = 0; a < nv; a++) { const double *x = d + 71 * fk[id[a]]; double s = sc[fk[id[a]]]; h[a] = s * (im[id[a]] ? x[0] : x[1]); rs[a] = s * x[70]; }
    for (int i = 1; i < NS; i++) { for (int a = 0; a < nv; a++) { const double *x = d + 71 * fk[id[a]]; double s = sc[fk[id[a]]]; r[nr][a] = s * (im[id[a]] ? x[2 * i] : x[2 * i + 1]); } nr++;
      if (hz[i]) { for (int a = 0; a < nv; a++) { const double *x = d + 71 * fk[id[a]]; double s = sc[fk[id[a]]]; r[nr][a] = s * (im[id[a]] ? -x[2 * i + 1] : x[2 * i]); } nr++; } }
    double c[7] = {0}; double m = lp(nv, nr, r, h, rs, c); int ok = 1; if (z == 1) for (int a = 0; a < nv; a++) if (id[a] == 2 && c[a] < 0) ok = 0;
    if (ok && m > best) { best = m; for (int v = 0; v < 7; v++) bc[v] = 0; for (int a = 0; a < nv; a++) bc[id[a]] = c[a] * sc[fk[id[a]]]; } }
  if (dbg_() == 2) { static int nd = 0; if (nd++ < 3000 && nd % 5 == 0) { printf("# LD %u %.6f", use, best); for (int i = 0; i < 284; i++) printf(" %.9g", d[i]); printf("\n"); } }
  if (dbg_() == 1 && use >= 12) { double g[8] = {0}; for (int i = 1; i < NS; i++) { double re = 0, im_ = 0; for (int v = 0; v < 7; v++) { const double *x = d + 71 * fk[v]; double c = bc[v]; if (c == 0) continue; if (im[v]) { re -= c * x[2 * i + 1]; im_ += c * x[2 * i]; } else { re += c * x[2 * i]; im_ += c * x[2 * i + 1]; } }
      double a = fabs_(im_) + (hz[i] ? fabs_(re) : 0); int p = plc_[i]; int k = p == 43 ? 1 : p < 60 ? 0 : p == 86 ? 4 : (p == 73 || p == 78 || p == 80) ? 3 : p < 90 ? 2 : p == 129 ? 6 : 5; g[k] += a; }
    double rs = 0, rk[4] = {0}; for (int v = 0; v < 7; v++) { double c = fabs_(bc[v]) * d[71 * fk[v] + 70]; rs += c; rk[fk[v]] += c; }
    printf("# LP use %u margin %.4f | t %.4f z %.4f tt %.4f tz %.4f zz %.4f d3 %.4f zzz %.4f rest %.4f (f %.4f V %.4f R %.4f J %.4f) | size f %.3g V %.3g R %.3g J %.3g | mult %.3g %.3g %.3g %.3g %.3g %.3g %.3g\n", use, best, g[0], g[1], g[2], g[3], g[4], g[5], g[6], rs, rk[0], rk[1], rk[2], rk[3], on[0] ? 1 / sc[0] : 0, on[1] ? 1 / sc[1] : 0, on[2] ? 1 / sc[2] : 0, on[3] ? 1 / sc[3] : 0, bc[0], bc[1], bc[2], bc[3], bc[4], bc[5], bc[6]); }
  q[0] = best; for (int v = 0; v < 7; v++) q[v + 1] = bc[v]; lean_dec_ref(d_); return o; }

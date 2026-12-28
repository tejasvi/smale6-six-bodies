/* tracker_c.c: Newton continuation of many points of one straight-line program (complex double). A program has nslot slots; slots 0 .. nin-1 hold the
   inputs (unknowns first, then parameters), the next slots the constants, the rest results. Instruction: op, dst, a, b (slots), r (real factor for op 5).
   ops: 0 add, 1 sub, 2 neg, 3 mul, 4 square, 5 multiply by the real number r. Points are handled in blocks of BL, stored as re[BL], im[BL] per slot.
   Only used for centre polynomials: every record is checked afterwards in exact arithmetic.
   The fused operations stand written out (fma), so that every compiler gives the same digits:  cc -O2 -ffp-contract=off -mfma -fPIC -shared -o libtracker_c.so tracker_c.c -lm  (without -mfma the same digits, only slower) */
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#define BL 32
#define PP(a, b, c, d) fma((a), (b), (c) * (d))      /* a b + c d, the first product fused */
#define PM(a, b, c, d) fma((a), (b), -((c) * (d)))   /* a b - c d, the first product fused */
static inline double mag(double a, double b) { return sqrt(PP(a, a, b, b)); }
typedef struct { double re[BL], im[BL]; } slot_t;
typedef struct { int nslot, nin, nw, np, nconst, nins; const int32_t *op, *d, *a, *b; const double *r; const double *con; const int32_t *fo; const int32_t *jo; } prog_t; /* fo[nw] slots of F (-1 = 0), jo[nw*nw] slots of dF/dw */
static void run(const prog_t *P, slot_t *S, int L) {
  for (int i = 0; i < P->nins; i++) {
    slot_t *restrict D = S + P->d[i]; const slot_t *A = S + P->a[i], *B = S + P->b[i];
    switch (P->op[i]) {
      case 0: for (int l = 0; l < L; l++) { double x = A->re[l] + B->re[l], y = A->im[l] + B->im[l]; D->re[l] = x; D->im[l] = y; } break;
      case 1: for (int l = 0; l < L; l++) { double x = A->re[l] - B->re[l], y = A->im[l] - B->im[l]; D->re[l] = x; D->im[l] = y; } break;
      case 2: for (int l = 0; l < L; l++) { double x = -A->re[l], y = -A->im[l]; D->re[l] = x; D->im[l] = y; } break;
      case 3: for (int l = 0; l < L; l++) { double x = PM(A->re[l], B->re[l], A->im[l], B->im[l]), y = PP(A->im[l], B->re[l], A->re[l], B->im[l]); D->re[l] = x; D->im[l] = y; } break;
      case 4: for (int l = 0; l < L; l++) { double x = PM(A->re[l], A->re[l], A->im[l], A->im[l]), y = 2 * A->re[l] * A->im[l]; D->re[l] = x; D->im[l] = y; } break;
      case 5: { double q = P->r[i]; for (int l = 0; l < L; l++) { double x = q * A->re[l], y = q * A->im[l]; D->re[l] = x; D->im[l] = y; } } break;
    }
  }
}
static int csolve(int n, double *R, double *I, double *xr, double *xi) {       /* A x = b in place, partial pivoting; returns 1 when singular */
  for (int k = 0; k < n; k++) {
    int p = k; double m = -1; for (int i = k; i < n; i++) { double v = fabs(R[i * n + k]) + fabs(I[i * n + k]); if (v > m) { m = v; p = i; } }
    if (!(m > 0)) return 1;
    if (p != k) { for (int j = k; j < n; j++) { double t = R[k * n + j]; R[k * n + j] = R[p * n + j]; R[p * n + j] = t; t = I[k * n + j]; I[k * n + j] = I[p * n + j]; I[p * n + j] = t; } double t = xr[k]; xr[k] = xr[p]; xr[p] = t; t = xi[k]; xi[k] = xi[p]; xi[p] = t; }
    double a = R[k * n + k], b = I[k * n + k], q = PP(a, a, b, b), ir = a / q, ii = -b / q;
    for (int i = k + 1; i < n; i++) { double c = R[i * n + k], e = I[i * n + k]; if (c == 0 && e == 0) continue; double fr = PM(c, ir, e, ii), fi = PP(c, ii, e, ir);
      for (int j = k + 1; j < n; j++) { R[i * n + j] -= PM(fr, R[k * n + j], fi, I[k * n + j]); I[i * n + j] -= PP(fr, I[k * n + j], fi, R[k * n + j]); }
      xr[i] -= PM(fr, xr[k], fi, xi[k]); xi[i] -= PP(fr, xi[k], fi, xr[k]); }
  }
  for (int k = n - 1; k >= 0; k--) { double c = xr[k], e = xi[k]; const int pairs = (n - k - 1) & ~1;
    for (int j = k + 1; j < n; j++) { c -= PM(R[k * n + j], xr[j], I[k * n + j], xi[j]); e -= j - k - 1 < pairs ? PP(I[k * n + j], xr[j], R[k * n + j], xi[j]) : PP(R[k * n + j], xi[j], I[k * n + j], xr[j]); }
    double a = R[k * n + k], b = I[k * n + k], q = PP(a, a, b, b); xr[k] = PP(c, a, e, b) / q; xi[k] = PM(e, a, c, b) / q; }
  return 0;
}
static slot_t *mk(const prog_t *P) { slot_t *S = aligned_alloc(64, sizeof(slot_t) * (size_t)P->nslot); if (!S) return 0; memset(S, 0, sizeof(slot_t) * (size_t)P->nslot); for (int c = 0; c < P->nconst; c++) for (int l = 0; l < BL; l++) { S[P->nin + c].re[l] = P->con[2 * c]; S[P->nin + c].im[l] = P->con[2 * c + 1]; } return S; }
/* one Newton step for lanes 0 .. L-1; dn[l] = max |dw|, wn[l] = max |w| after the step (nan / inf when it failed), act[l] = 0: lane is left alone */
static void nstep(const prog_t *P, slot_t *S, int L, const char *act, double *dn, double *wn) {
  const int n = P->nw; run(P, S, L);
  for (int l = 0; l < L; l++) { if (act && !act[l]) continue; double R[256], I[256], xr[16], xi[16];
    for (int i = 0; i < n; i++) { int f = P->fo[i]; xr[i] = f < 0 ? 0 : -S[f].re[l]; xi[i] = f < 0 ? 0 : -S[f].im[l]; for (int j = 0; j < n; j++) { int q = P->jo[i * n + j]; R[i * n + j] = q < 0 ? 0 : S[q].re[l]; I[i * n + j] = q < 0 ? 0 : S[q].im[l]; } }
    double md = 0, mw = 0; if (csolve(n, R, I, xr, xi)) { dn[l] = NAN; wn[l] = NAN; for (int i = 0; i < n; i++) S[i].re[l] = S[i].im[l] = NAN; continue; }
    for (int i = 0; i < n; i++) { S[i].re[l] += xr[i]; S[i].im[l] += xi[i]; double a = mag(xr[i], xi[i]), b = mag(S[i].re[l], S[i].im[l]); if (!(a <= md)) md = a; if (!(b <= mw)) mw = b; }
    dn[l] = md; wn[l] = mw; }
}
/* w: N x nw complex (in / out), p0, p1: N x np real parameters; steps = 0: Newton at p1 only. A step takes Newton iterations until |dw| < tol max(1, |w|), at most maxit; if that is not
   reached, the residual must be below 1e-9, else the point becomes nan. */
int ng_follow(const prog_t *P, int N, double *w, const double *p0, const double *p1, int steps, int maxit, double tol) {
  slot_t *S = mk(P); if (!S) return 1; const int nw = P->nw, np = P->np;
  for (int s = 0; s < N; s += BL) { int L = N - s < BL ? N - s : BL; double dn[BL], wn[BL]; char act[BL], dead[BL];
    for (int l = 0; l < L; l++) { dead[l] = 0; for (int i = 0; i < nw; i++) { S[i].re[l] = w[2 * ((s + l) * nw + i)]; S[i].im[l] = w[2 * ((s + l) * nw + i) + 1]; if (!isfinite(S[i].re[l]) || !isfinite(S[i].im[l])) dead[l] = 1; } }
    for (int t = steps ? 1 : 0; t <= steps; t++) { double lam = steps ? (double)t / steps : 1.0; int left = 0;
      for (int l = 0; l < L; l++) { for (int q = 0; q < np; q++) { double a = p0[(s + l) * np + q], b = p1[(s + l) * np + q]; S[nw + q].re[l] = steps ? fma(lam, b - a, a) : b; S[nw + q].im[l] = 0; } act[l] = !dead[l]; left += act[l]; }
      for (int it = 0; it < maxit && left; it++) { nstep(P, S, L, act, dn, wn); left = 0;
        for (int l = 0; l < L; l++) if (act[l]) { if (!isfinite(dn[l]) || !isfinite(wn[l])) { dead[l] = 1; act[l] = 0; } else if (dn[l] < tol * (wn[l] > 1 ? wn[l] : 1)) act[l] = 0; else left++; } }
      if (left) { run(P, S, L); for (int l = 0; l < L; l++) if (act[l]) { double m = 0; for (int i = 0; i < nw; i++) { int f = P->fo[i]; double a = f < 0 ? 0 : mag(S[f].re[l], S[f].im[l]); if (!(a <= m)) m = a; } if (!(m < 1e-9)) dead[l] = 1; } } }
    for (int l = 0; l < L; l++) for (int i = 0; i < nw; i++) { w[2 * ((s + l) * nw + i)] = dead[l] ? NAN : S[i].re[l]; w[2 * ((s + l) * nw + i) + 1] = dead[l] ? NAN : S[i].im[l]; } }
  free(S); return 0;
}
/* ptmc1_gen_v1.track: N points; pins[t] = parameter arrays (np x N complex) of step t = 0 .. nst-1; it4 Newton steps each, at the end it3 more on the last ones.
   z: nw x N complex (out), seed: nw complex. err[t] = max |dz| of the last iteration of step t; err[nst] = the same after the final iterations. */
int ng_track(const prog_t *P, int N, const double *seed, int nst, const double *pins, int it4, int it3, double *z, double *err) {
  slot_t *S = mk(P); if (!S) return 1; const int nw = P->nw, np = P->np; for (int t = 0; t <= nst; t++) err[t] = 0;
  for (int s = 0; s < N; s += BL) { int L = N - s < BL ? N - s : BL; double dn[BL], wn[BL];
    for (int i = 0; i < nw; i++) for (int l = 0; l < L; l++) { S[i].re[l] = seed[2 * i]; S[i].im[l] = seed[2 * i + 1]; }
    for (int t = 0; t <= nst; t++) { int u = t < nst ? t : nst - 1, ni = t < nst ? it4 : it3;
      if (t < nst) for (int q = 0; q < np; q++) { const double *a = pins + 2 * (((size_t)u * np + q) * N + s); for (int l = 0; l < L; l++) { S[nw + q].re[l] = a[2 * l]; S[nw + q].im[l] = a[2 * l + 1]; } }
      for (int it = 0; it < ni; it++) nstep(P, S, L, 0, dn, wn);
      for (int l = 0; l < L; l++) if (!(dn[l] <= err[t])) err[t] = dn[l]; }
    for (int i = 0; i < nw; i++) for (int l = 0; l < L; l++) { z[2 * ((size_t)i * N + s + l)] = S[i].re[l]; z[2 * ((size_t)i * N + s + l) + 1] = S[i].im[l]; } }
  free(S); return 0;
}
/* values of the outputs only (F and J slots) at N given points: x = nin x N complex; out = nout x N complex for the slots os[] */
int ng_values(const prog_t *P, int N, const double *x, int nout, const int32_t *os, double *out) {
  slot_t *S = mk(P); if (!S) return 1; const int ni = P->nin;
  for (int s = 0; s < N; s += BL) { int L = N - s < BL ? N - s : BL;
    for (int i = 0; i < ni; i++) for (int l = 0; l < L; l++) { S[i].re[l] = x[2 * ((size_t)i * N + s + l)]; S[i].im[l] = x[2 * ((size_t)i * N + s + l) + 1]; }
    run(P, S, L); for (int o = 0; o < nout; o++) for (int l = 0; l < L; l++) { out[2 * ((size_t)o * N + s + l)] = os[o] < 0 ? 0 : S[os[o]].re[l]; out[2 * ((size_t)o * N + s + l) + 1] = os[o] < 0 ? 0 : S[os[o]].im[l]; } }
  free(S); return 0;
}

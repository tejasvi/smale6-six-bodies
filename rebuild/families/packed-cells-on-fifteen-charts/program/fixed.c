/* The numbers of fixed.py in C: only + - * / on 64-bit numbers, each rounded by itself, in the same order; no fused operations (compile with -ffp-contract=off).
   Q points are worked on side by side, which changes nothing in the results. make_c.py puts in the tables and the equations of the charts. */
#include <math.h>
#include <string.h>
#define N 11
#define Q 8
#define E(...) for (int q = 0; q < Q; q++) { __VA_ARGS__ }
typedef struct { double r[Q], i[Q], gr[N][Q], gi[N][Q]; } C;
typedef void (*ROWS)(const C *, const C *, C *);
typedef struct { double r[N][Q], i[N][Q]; } Z;
typedef struct { double r[3][Q], i[3][Q]; } P;

/*TABLES*/

/*ROWS*/

static ROWS rows_of(const char *chart) {
/*CHARTS*/
  return 0;
}

/* the equations f and their derivatives J at Q points */
static void jet(ROWS rows, const Z *z, const P *p, double fr[N][Q], double fi[N][Q], double Mr[N][2 * N][Q], double Mi[N][2 * N][Q]) {
  C u[N], v[3], f[N];
  memset(u, 0, sizeof u);
  for (int k = 0; k < N; k++) {
    memcpy(u[k].r, z->r[k], sizeof u[k].r);
    memcpy(u[k].i, z->i[k], sizeof u[k].i);
    E(u[k].gr[k][q] = 1.0;)
  }
  for (int b = 0; b < 3; b++) {
    memcpy(v[b].r, p->r[b], sizeof v[b].r);
    memcpy(v[b].i, p->i[b], sizeof v[b].i);
  }
  rows(u, v, f);
  for (int a = 0; a < N; a++) {
    memcpy(fr[a], f[a].r, sizeof fr[a]);
    memcpy(fi[a], f[a].i, sizeof fi[a]);
    for (int k = 0; k < N; k++) {
      memcpy(Mr[a][k], f[a].gr[k], sizeof Mr[a][k]);
      memcpy(Mi[a][k], f[a].gi[k], sizeof Mi[a][k]);
    }
  }
}

/* elimination with row pivots at every point; K right sides behind the matrix, the solutions take their place */
static void solve(double Mr[N][2 * N][Q], double Mi[N][2 * N][Q], int K) {
  int m = N + K;
  for (int k = 0; k < N; k++) {
    int p[Q];
    double best[Q];
    E(p[q] = k; best[q] = Mr[k][k][q] * Mr[k][k][q] + Mi[k][k][q] * Mi[k][k][q];)
    for (int a = k + 1; a < N; a++)
      for (int q = 0; q < Q; q++) {
        double t = Mr[a][k][q] * Mr[a][k][q] + Mi[a][k][q] * Mi[a][k][q];
        if (t > best[q]) best[q] = t, p[q] = a;
      }
    for (int q = 0; q < Q; q++)
      if (p[q] != k)
        for (int j = 0; j < m; j++) {
          double t = Mr[p[q]][j][q];
          Mr[p[q]][j][q] = Mr[k][j][q];
          Mr[k][j][q] = t;
          t = Mi[p[q]][j][q];
          Mi[p[q]][j][q] = Mi[k][j][q];
          Mi[k][j][q] = t;
        }
    double ir[Q], ii[Q];
    E(double pr = Mr[k][k][q], pi = Mi[k][k][q], d = pr * pr + pi * pi; ir[q] = pr / d; ii[q] = -pi / d;)
    for (int j = k + 1; j < m; j++) E(double xr = Mr[k][j][q], xi = Mi[k][j][q]; Mr[k][j][q] = xr * ir[q] - xi * ii[q]; Mi[k][j][q] = xr * ii[q] + xi * ir[q];)
    for (int a = 0; a < N; a++)
      if (a != k) {
        double *fr = Mr[a][k], *fi = Mi[a][k];
        for (int j = k + 1; j < m; j++) {
          double *yr = Mr[k][j], *yi = Mi[k][j], *mr = Mr[a][j], *mi = Mi[a][j];
          E(mr[q] = mr[q] - (fr[q] * yr[q] - fi[q] * yi[q]); mi[q] = mi[q] - (fr[q] * yi[q] + fi[q] * yr[q]);)
        }
      }
  }
}

/* Newton steps at B blocks of points until every point is still */
static void newton(ROWS rows, Z *z, const P *p, int B, int its, double tol) {
  for (int it = 0; it < its; it++) {
    int still = 1;
    for (int b = 0; b < B; b++) {
      double fr[N][Q], fi[N][Q];
      static double Mr[N][2 * N][Q], Mi[N][2 * N][Q];
      jet(rows, &z[b], &p[b], fr, fi, Mr, Mi);
      for (int a = 0; a < N; a++) memcpy(Mr[a][N], fr[a], sizeof fr[a]), memcpy(Mi[a][N], fi[a], sizeof fi[a]);
      solve(Mr, Mi, 1);
      double s[Q], d[Q];
      E(s[q] = 1.0; d[q] = 0.0;)
      for (int k = 0; k < N; k++)
        for (int q = 0; q < Q; q++) {
          z[b].r[k][q] -= Mr[k][N][q];
          z[b].i[k][q] -= Mi[k][N][q];
          double u = fabs(z[b].r[k][q]), v = fabs(z[b].i[k][q]);
          if (u > s[q]) s[q] = u;
          if (v > s[q]) s[q] = v;
          u = fabs(Mr[k][N][q]), v = fabs(Mi[k][N][q]);
          if (!(u <= d[q])) d[q] = u;
          if (!(v <= d[q])) d[q] = v;
        }
      for (int q = 0; q < Q; q++) still &= d[q] <= tol * s[q];
    }
    if (still) break;
  }
}

/* Taylor coefficients of degree at most D (D + 1 = n) of the values X + iY at the 1000 points; result [k0][k1][k2] */
static void fourier(const double *X, const double *Y, int n, double *Rr, double *Ri) {
  static double ar[2][1000], ai[2][1000];
  /* third index */
  for (int k = 0; k < n; k++) {
    double r[100] = {0}, i[100] = {0};
    for (int a = 0; a < 10; a++) {
      double w = WR[a * k % 10], v = -WI[a * k % 10];
      for (int g = 0; g < 100; g++) {
        double x = X[10 * g + a], y = Y[10 * g + a];
        r[g] = r[g] + (x * w - y * v);
        i[g] = i[g] + (x * v + y * w);
      }
    }
    for (int g = 0; g < 100; g++) ar[0][k * 100 + g] = r[g] / 10, ai[0][k * 100 + g] = i[g] / 10;
  }
  /* second index: ar[0][k2 * 100 + 10 * a0 + a1] */
  for (int k2 = 0; k2 < n; k2++)
    for (int k = 0; k < n; k++) {
      double r[10] = {0}, i[10] = {0};
      for (int a = 0; a < 10; a++) {
        double w = WR[a * k % 10], v = -WI[a * k % 10];
        for (int g = 0; g < 10; g++) {
          double x = ar[0][k2 * 100 + 10 * g + a], y = ai[0][k2 * 100 + 10 * g + a];
          r[g] = r[g] + (x * w - y * v);
          i[g] = i[g] + (x * v + y * w);
        }
      }
      for (int g = 0; g < 10; g++) ar[1][(k2 * n + k) * 10 + g] = r[g] / 10, ai[1][(k2 * n + k) * 10 + g] = i[g] / 10;
    }
  /* first index */
  for (int k2 = 0; k2 < n; k2++)
    for (int k1 = 0; k1 < n; k1++)
      for (int k = 0; k < n; k++) {
        double r = 0.0, i = 0.0;
        for (int a = 0; a < 10; a++) {
          double w = WR[a * k % 10], v = -WI[a * k % 10], x = ar[1][(k2 * n + k1) * 10 + a], y = ai[1][(k2 * n + k1) * 10 + a];
          r = r + (x * w - y * v);
          i = i + (x * v + y * w);
        }
        Rr[(k * n + k1) * n + k2] = r / 10;
        Ri[(k * n + k1) * n + k2] = i / 10;
      }
}

/* box p0 +- H, root z0 (11 complex numbers), followed to the edge in steps -> ce[11][2][84], ye[11][11][2][10]; 0 = done */
int coefficients(const char *chart, int steps, const double *p0, const double *H, const double *z0, double *ce, double *ye) {
  ROWS rows = rows_of(chart);
  if (!rows) return 1;
  static Z z[125];
  static P p[125];
  static double Xr[N * N][1000], Xi[N * N][1000];
  memset(p, 0, sizeof p);
  for (int k = 0; k < N; k++) E(z[0].r[k][q] = z0[2 * k]; z[0].i[k][q] = z0[2 * k + 1];)
  for (int b = 0; b < 3; b++) E(p[0].r[b][q] = p0[b];)
  newton(rows, z, p, 1, 30, 1e-15);
  /* 27 points in 4 blocks, the last point repeated */
  for (int g = 1; g < 4; g++) z[g] = z[0];
  for (int t = 1; t <= steps; t++) {
    for (int g = 0; g < 32; g++)
      for (int b = 0; b < 3; b++) {
        double h = H[b] * ((double)t / steps);
        p[g / Q].r[b][g % Q] = p0[b] + h * P27[g < 27 ? g : 26][b];
        p[g / Q].i[b][g % Q] = 0;
      }
    newton(rows, z, p, 4, 12, 1e-12);
  }
  static double zr[N][27], zi[N][27];
  for (int k = 0; k < N; k++)
    for (int g = 0; g < 27; g++) zr[k][g] = z[g / Q].r[k][g % Q], zi[k][g] = z[g / Q].i[k][g % Q];
  for (int k = 0; k < N; k++) {
    for (int g = 0; g < 1000; g++) Xr[k][g] = Xi[k][g] = 0;
    for (int m = 0; m < 10; m++) {
      double a = 0.0, b = 0.0;
      for (int g = 0; g < 27; g++) a = a + FIT[m][g] * zr[k][g], b = b + FIT[m][g] * zi[k][g];
      for (int g = 0; g < 1000; g++) {
        double x = Q2[m][0][g], y = Q2[m][1][g];
        Xr[k][g] += a * x - b * y;
        Xi[k][g] += a * y + b * x;
      }
    }
    for (int g = 0; g < 1000; g++) z[g / Q].r[k][g % Q] = Xr[k][g], z[g / Q].i[k][g % Q] = Xi[k][g];
  }
  for (int g = 0; g < 1000; g++)
    for (int b = 0; b < 3; b++) p[g / Q].r[b][g % Q] = p0[b] + H[b] * UR[g][b], p[g / Q].i[b][g % Q] = H[b] * UI[g][b];
  newton(rows, z, p, 125, 14, 1e-14);
  double Fr[343], Fi[343];
  for (int k = 0; k < N; k++) {
    for (int g = 0; g < 1000; g++) Xr[k][g] = z[g / Q].r[k][g % Q], Xi[k][g] = z[g / Q].i[k][g % Q];
    fourier(Xr[k], Xi[k], 7, Fr, Fi);
    for (int m = 0; m < 84; m++) {
      int j = (M6[m][0] * 7 + M6[m][1]) * 7 + M6[m][2];
      ce[(k * 2) * 84 + m] = Fr[j];
      ce[(k * 2 + 1) * 84 + m] = Fi[j];
    }
  }
  for (int g = 0; g < 125; g++) {
    double fr[N][Q], fi[N][Q];
    static double Mr[N][2 * N][Q], Mi[N][2 * N][Q];
    jet(rows, &z[g], &p[g], fr, fi, Mr, Mi);
    for (int a = 0; a < N; a++)
      for (int k = 0; k < N; k++) E(Mr[a][N + k][q] = a == k; Mi[a][N + k][q] = 0;)
    solve(Mr, Mi, N);
    for (int a = 0; a < N; a++)
      for (int k = 0; k < N; k++) E(Xr[a * N + k][g * Q + q] = Mr[a][N + k][q]; Xi[a * N + k][g * Q + q] = Mi[a][N + k][q];)
  }
  for (int a = 0; a < N * N; a++) {
    fourier(Xr[a], Xi[a], 3, Fr, Fi);
    for (int m = 0; m < 10; m++) {
      int j = (M2[m][0] * 3 + M2[m][1]) * 3 + M2[m][2];
      ye[(a * 2) * 10 + m] = Fr[j];
      ye[(a * 2 + 1) * 10 + m] = Fi[j];
    }
  }
  return 0;
}

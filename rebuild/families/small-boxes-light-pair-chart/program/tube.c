/* tube.c: the zero of the chart equations over a small box of the three parameters, as polynomials in the box coordinates.
   Newton steps at the centre, at 27 and at 11^3 Chebyshev points; least squares polynomials of total degree 8 for the unknowns and of degree 3 for the inverse Jacobian.
   Only + - * / on IEEE doubles in a fixed order: the same bits on every machine.  Compile with  -O2 -ffp-contract=off  and never with -ffast-math. */
#include <math.h>
#include <stdlib.h>
#include <string.h>
#define N 12
#define NN 11
#define NP (NN * NN * NN)
typedef struct { double re, im; } C;
enum { VAR = 0, CST = 1, ADD = 2, SUB = 3, MUL = 4, NEG = 5, KMUL = 6, CSTD = 8 };
static inline C mul(C a, C b) { C r = {a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re}; return r; }
static inline C add(C a, C b) { C r = {a.re + b.re, a.im + b.im}; return r; }
static inline C sub(C a, C b) { C r = {a.re - b.re, a.im - b.im}; return r; }
static inline C inv(C a) { double d = a.re * a.re + a.im * a.im; C r = {a.re / d, -a.im / d}; return r; }
static inline double n1(C a) { return fabs(a.re) + fabs(a.im); }
/* values and gradients of the program at the point x (unknowns), p (parameters) */
static void eval(int np, const int *op, const int *a, const int *b, const double *kr, const double *ki, const C *x, const double *p, C *v, C (*g)[N], unsigned *m) {
  for (int i = 0; i < np; i++) { int s = a[i], t = b[i]; C *z = g[i]; m[i] = 0; switch (op[i]) {
    case VAR: if (s < N) { v[i] = x[s]; m[i] = 1u << s; for (int j = 0; j < N; j++) z[j].re = z[j].im = 0; z[s].re = 1; } else { v[i].re = p[s - N]; v[i].im = 0; } break;
    case CST: case CSTD: v[i].re = kr[i]; v[i].im = ki[i]; break;
    case ADD: v[i] = add(v[s], v[t]); m[i] = m[s] | m[t]; for (int j = 0; j < N; j++) { C r = {0, 0}; if (m[s] >> j & 1) r = g[s][j]; if (m[t] >> j & 1) r = add(r, g[t][j]); z[j] = r; } break;
    case SUB: v[i] = sub(v[s], v[t]); m[i] = m[s] | m[t]; for (int j = 0; j < N; j++) { C r = {0, 0}; if (m[s] >> j & 1) r = g[s][j]; if (m[t] >> j & 1) r = sub(r, g[t][j]); z[j] = r; } break;
    case MUL: v[i] = mul(v[s], v[t]); m[i] = m[s] | m[t]; for (int j = 0; j < N; j++) { C r = {0, 0}; if (m[s] >> j & 1) r = mul(g[s][j], v[t]); if (m[t] >> j & 1) r = add(r, mul(v[s], g[t][j])); z[j] = r; } break;
    case NEG: v[i].re = -v[s].re; v[i].im = -v[s].im; m[i] = m[s]; for (int j = 0; j < N; j++) { C r = {0, 0}; if (m[s] >> j & 1) { r.re = -g[s][j].re; r.im = -g[s][j].im; } z[j] = r; } break;
    case KMUL: { C k = {kr[i], ki[i]}; v[i] = mul(k, v[s]); m[i] = m[s]; for (int j = 0; j < N; j++) { C r = {0, 0}; if (m[s] >> j & 1) r = mul(k, g[s][j]); z[j] = r; } } break; } } }
/* A X = B with nb right sides, partial pivoting; X in B; 0 = done */
static int solve(C A[N][N], C *B, int nb) {
  for (int k = 0; k < N; k++) { int q = k; double w = -1; for (int i = k; i < N; i++) { double e = n1(A[i][k]); if (e > w) { w = e; q = i; } } if (!(w > 0)) return 1;
    if (q != k) { for (int j = 0; j < N; j++) { C s = A[k][j]; A[k][j] = A[q][j]; A[q][j] = s; } for (int j = 0; j < nb; j++) { C s = B[k * nb + j]; B[k * nb + j] = B[q * nb + j]; B[q * nb + j] = s; } }
    C r = inv(A[k][k]); for (int i = k + 1; i < N; i++) { if (A[i][k].re == 0 && A[i][k].im == 0) continue; C f = mul(A[i][k], r); for (int j = k + 1; j < N; j++) A[i][j] = sub(A[i][j], mul(f, A[k][j])); for (int j = 0; j < nb; j++) B[i * nb + j] = sub(B[i * nb + j], mul(f, B[k * nb + j])); } }
  for (int i = N - 1; i >= 0; i--) { C r = inv(A[i][i]); for (int j = 0; j < nb; j++) { C s = B[i * nb + j]; for (int k = i + 1; k < N; k++) s = sub(s, mul(A[i][k], B[k * nb + j])); B[i * nb + j] = mul(s, r); } } return 0; }
typedef struct { int np; const int *op, *a, *b, *out; const double *kr, *ki; C *v; C (*g)[N]; unsigned *m; } Prog;
static void jac(Prog *P, const C *x, const double *p, C *F, C J[N][N]) { eval(P->np, P->op, P->a, P->b, P->kr, P->ki, x, p, P->v, P->g, P->m); for (int i = 0; i < N; i++) { int o = P->out[i]; F[i] = P->v[o]; for (int j = 0; j < N; j++) { C z = {0, 0}; J[i][j] = P->m[o] >> j & 1 ? P->g[o][j] : z; } } }
static int newton(Prog *P, C *x, const double *p, int its, double tol) {
  for (int k = 0; k < its; k++) { C F[N], J[N][N]; jac(P, x, p, F, J); if (solve(J, F, 1)) return 1; double d = 0, q = 1; for (int i = 0; i < N; i++) { x[i] = sub(x[i], F[i]); if (n1(F[i]) > d) d = n1(F[i]); if (n1(x[i]) > q) q = n1(x[i]); } if (!(d < 1e6)) return 2; if (d <= tol * q) return 0; } return 0; }
static double gs[NN], *PC, *PY; static int nC, nY;
/* the matrix (monomials) x (points) of the least squares fit of total degree D: Chebyshev polynomials are orthogonal on the points */
static double *fit(int D, int nm, const int *ex) {
  double t[9][9]; memset(t, 0, sizeof t); t[0][0] = 1; t[1][1] = 1; for (int a = 2; a <= 8; a++) for (int i = 0; i <= a; i++) t[a][i] = (i ? 2 * t[a - 1][i - 1] : 0) - t[a - 2][i];
  double T[NN][9]; for (int k = 0; k < NN; k++) { T[k][0] = 1; T[k][1] = gs[k]; for (int a = 2; a <= 8; a++) T[k][a] = 2 * gs[k] * T[k][a - 1] - T[k][a - 2]; }
  double *P = malloc(sizeof(double) * nm * NP); for (int m = 0; m < nm; m++) { int e0 = ex[3 * m], e1 = ex[3 * m + 1], e2 = ex[3 * m + 2]; for (int k = 0; k < NP; k++) { int i = k / (NN * NN), j = k / NN % NN, l = k % NN; double s = 0;
    for (int a = e0; a <= D; a += 2) for (int b = e1; a + b <= D; b += 2) for (int c = e2; a + b + c <= D; c += 2) s += (t[a][e0] * t[b][e1] * t[c][e2] * ((a ? 2 : 1) * (b ? 2 : 1) * (c ? 2 : 1))) * (T[i][a] * T[j][b] * T[l][c]); P[(size_t)m * NP + k] = s / NP; } } return P; }
void tube_init(const double *g, int nc, const int *ec, int ny, const int *ey) { memcpy(gs, g, sizeof gs); nC = nc; nY = ny; PC = fit(8, nc, ec); PY = fit(3, ny, ey); }
/* start: 12 complex numbers near the zero at the centre; cen: 12 x nC x 2; Y: 12 x 12 x nY x 2; returns 0 when done */
int tube(int np, const int *op, const int *a, const int *b, const double *kr, const double *ki, const int *out, const double *p0, const double *H, const double *start, double *cen, double *Y) {
  Prog P = {np, op, a, b, out, kr, ki, malloc(sizeof(C) * np), malloc(sizeof(C) * np * N), malloc(sizeof(unsigned) * np)}; C x[N], (*Z)[N] = malloc(sizeof(C) * NP * N), (*W)[N * N] = malloc(sizeof(C) * NP * N * N), z27[27][N]; int rc = 0; memcpy(x, start, sizeof x); rc = newton(&P, x, p0, 40, 1e-15); static const double q3[3] = {-.9, 0, .9};
  for (int k = 0; k < 27 && !rc; k++) { double u[3] = {q3[k / 9], q3[k / 3 % 3], q3[k % 3]}; memcpy(z27[k], x, sizeof x); for (int s = 1; s <= 4 && !rc; s++) { double p[3]; for (int i = 0; i < 3; i++) p[i] = p0[i] + H[i] * (.25 * s) * u[i]; rc = newton(&P, z27[k], p, 20, 1e-12); } }
  for (int k = 0; k < NP && !rc; k++) { double u[3] = {gs[k / (NN * NN)], gs[k / NN % NN], gs[k % NN]}, L[3][3], p[3]; for (int i = 0; i < 3; i++) { double r = u[i] / .9; L[i][0] = r * (r - 1) / 2; L[i][1] = 1 - r * r; L[i][2] = r * (r + 1) / 2; p[i] = p0[i] + H[i] * u[i]; }
    for (int l = 0; l < N; l++) { C s = {0, 0}; for (int q = 0; q < 27; q++) { double w = L[0][q / 9] * L[1][q / 3 % 3] * L[2][q % 3]; s.re += w * z27[q][l].re; s.im += w * z27[q][l].im; } Z[k][l] = s; }
    rc = newton(&P, Z[k], p, 12, 1e-14); if (rc) break; C F[N], J[N][N]; jac(&P, Z[k], p, F, J); memset(W[k], 0, sizeof W[k]); for (int i = 0; i < N; i++) W[k][i * N + i].re = 1; rc = solve(J, W[k], N); }
  if (!rc) { for (int m = 0; m < nC; m++) { const double *w = PC + (size_t)m * NP; for (int l = 0; l < N; l++) { double r = 0, i = 0; for (int k = 0; k < NP; k++) { r += w[k] * Z[k][l].re; i += w[k] * Z[k][l].im; } cen[2 * (l * nC + m)] = r; cen[2 * (l * nC + m) + 1] = i; } }
    for (int m = 0; m < nY; m++) { const double *w = PY + (size_t)m * NP; for (int e = 0; e < N * N; e++) { double r = 0, i = 0; for (int k = 0; k < NP; k++) { r += w[k] * W[k][e].re; i += w[k] * W[k][e].im; } Y[2 * (e * nY + m)] = r; Y[2 * (e * nY + m) + 1] = i; } } }
  free(P.v); free(P.g); free(P.m); free(Z); free(W); return rc; }

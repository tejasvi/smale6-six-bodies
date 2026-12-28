// coefficients.cpp: the coefficients of a box certificate (centre polynomials and approximate inverse), computed again from the box and one root of the system.
//
// The system has 20 equations with 20 unknowns and 3 parameters; it is a list of steps (file SYSTEMS).  The parameters run through a small box, p = p(u) with u in the cube [-1, 1]^3.
//   1. The root over the centre of the cube is followed to the 11 x 11 x 11 nodes u of a product grid (zeros of the Chebyshev polynomial of degree 11) by Newton's method.
//   2. centre  = the polynomials of degree 8 in u that fit the 20 unknowns at the nodes best (least squares, with the matrix PC).
//   3. inverse = the polynomials of degree 3 that fit the 400 entries of the inverse of the Jacobian matrix at the nodes best (matrix PY).
// Only additions, subtractions, multiplications and divisions of doubles in a fixed order are used, so every machine gives the same doubles.
//   c++ -O3 -std=c++17 -ffp-contract=off -o coefficients coefficients.cpp          (never with -ffast-math)
//   coefficients SYSTEMS < INPUT > ANSWERS          INPUT: 246,516 doubles (the 11 nodes on an axis, a 10 x 27 matrix for the start, PC, PY; row by row), then the requests
//   request: 4-byte number of the system; for each of the 3 parameters a 4-byte number of terms and the terms (three 4-byte exponents, 8-byte double); 40 doubles, the root (real part, imaginary part of each unknown)
//   answer:  22,600 doubles: for each unknown 165 real parts and 165 imaginary parts, then for each entry of the inverse (row by row) 20 real parts and 20 imaginary parts;
//            coefficients by total degree, inside a degree the first variable falling, then the second
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
static const int N = 20, NC = 165, NY = 20, G = 11, NN = G * G * G, M = 400;

// ---- the systems
struct Step { char o; int a, b; };
struct System { std::vector<Step> s; int out[N]; bool slope[M]; };
static System SYS[16];
static double GS[G], P27[10][27], PC[NC][NN], PY[NY][NN], U[NN][3];

// ---- sums of two doubles (about 32 decimal digits)
struct dd { double h, l; };
static inline dd two(double a, double b) { double s = a + b, t = s - a; return {s, (a - (s - t)) + (b - t)}; }
static inline dd quick(double a, double b) { double s = a + b; return {s, b - (s - a)}; }
static inline dd add(dd a, dd b) { dd s = two(a.h, b.h); s.l += a.l + b.l; return quick(s.h, s.l); }
static inline dd neg(dd a) { return {-a.h, -a.l}; }
static inline dd mul(dd a, dd b) {
    double p = a.h * b.h, c = 134217729.0 * a.h, ah = c - (c - a.h), al = a.h - ah, d = 134217729.0 * b.h, bh = d - (d - b.h), bl = b.h - bh;
    double e = ((ah * bh - p) + ah * bl + al * bh) + al * bl; return quick(p, e + (a.h * b.l + a.l * b.h));
}

// ---- values and slopes of all steps at one point
static double vr[M], vi[M], gr[M][N], gi[M][N];
static void values(const System& S, const double* x, const double* p) {
    for (size_t k = 0; k < S.s.size(); k++) {
        const Step& t = S.s[k];
        switch (t.o) {
            case 'v': vr[k] = t.a < N ? x[2 * t.a] : p[t.a - N]; vi[k] = t.a < N ? x[2 * t.a + 1] : 0; break;
            case 'c': vr[k] = t.a; vi[k] = t.b; break;
            case 'a': vr[k] = vr[t.a] + vr[t.b]; vi[k] = vi[t.a] + vi[t.b]; break;
            case 's': vr[k] = vr[t.a] - vr[t.b]; vi[k] = vi[t.a] - vi[t.b]; break;
            case 'm': { double a = vr[t.a], b = vi[t.a], c = vr[t.b], d = vi[t.b]; vr[k] = a * c - b * d; vi[k] = a * d + b * c; break; }
        }
    }
}
static void slopes(const System& S) {
    for (size_t k = 0; k < S.s.size(); k++) {
        const Step& t = S.s[k]; if (!S.slope[k]) continue;
        double *R = gr[k], *I = gi[k];
        if (t.o == 'v') { for (int j = 0; j < N; j++) R[j] = j == t.a, I[j] = 0; continue; }
        const double *A = gr[t.a], *B = gi[t.a], *C = gr[t.b], *D = gi[t.b]; bool p = S.slope[t.a], q = S.slope[t.b];
        if (t.o == 'a') { if (p && q) for (int j = 0; j < N; j++) R[j] = A[j] + C[j], I[j] = B[j] + D[j]; else if (p) for (int j = 0; j < N; j++) R[j] = A[j], I[j] = B[j]; else for (int j = 0; j < N; j++) R[j] = C[j], I[j] = D[j]; }
        else if (t.o == 's') { if (p && q) for (int j = 0; j < N; j++) R[j] = A[j] - C[j], I[j] = B[j] - D[j]; else if (p) for (int j = 0; j < N; j++) R[j] = A[j], I[j] = B[j]; else for (int j = 0; j < N; j++) R[j] = -C[j], I[j] = -D[j]; }
        else {
            double a = vr[t.a], b = vi[t.a], c = vr[t.b], d = vi[t.b];
            if (p && q) for (int j = 0; j < N; j++) R[j] = (A[j] * c - B[j] * d) + (a * C[j] - b * D[j]), I[j] = (A[j] * d + B[j] * c) + (a * D[j] + b * C[j]);
            else if (p) for (int j = 0; j < N; j++) R[j] = A[j] * c - B[j] * d, I[j] = A[j] * d + B[j] * c;
            else for (int j = 0; j < N; j++) R[j] = a * C[j] - b * D[j], I[j] = a * D[j] + b * C[j];
        }
    }
}
// the equations at a point, computed with sums of two doubles, rounded to doubles at the end
static void exact(const System& S, const double* x, const double* p, double* f) {
    static dd r[M], i[M];
    for (size_t k = 0; k < S.s.size(); k++) {
        const Step& t = S.s[k];
        switch (t.o) {
            case 'v': r[k] = {t.a < N ? x[2 * t.a] : p[t.a - N], 0}; i[k] = {t.a < N ? x[2 * t.a + 1] : 0, 0}; break;
            case 'c': r[k] = {(double)t.a, 0}; i[k] = {(double)t.b, 0}; break;
            case 'a': r[k] = add(r[t.a], r[t.b]); i[k] = add(i[t.a], i[t.b]); break;
            case 's': r[k] = add(r[t.a], neg(r[t.b])); i[k] = add(i[t.a], neg(i[t.b])); break;
            case 'm': r[k] = add(mul(r[t.a], r[t.b]), neg(mul(i[t.a], i[t.b]))); i[k] = add(mul(r[t.a], i[t.b]), mul(i[t.a], r[t.b])); break;
        }
    }
    for (int q = 0; q < N; q++) f[2 * q] = r[S.out[q]].h, f[2 * q + 1] = i[S.out[q]].h;
}

// ---- complex matrices: elimination with row exchanges
struct Mat { double r[N][N], i[N][N]; int row[N]; };
static void jacobian(const System& S, Mat& A) { for (int k = 0; k < N; k++) { int o = S.out[k]; if (S.slope[o]) { memcpy(A.r[k], gr[o], sizeof gr[o]); memcpy(A.i[k], gi[o], sizeof gi[o]); } else { memset(A.r[k], 0, sizeof A.r[k]); memset(A.i[k], 0, sizeof A.i[k]); } } }
static void factor(Mat& A) {                // afterwards: below the diagonal the multipliers, on the diagonal the reciprocals of the pivots
    for (int c = 0; c < N; c++) {
        int p = c; double best = -1; for (int k = c; k < N; k++) { double q = std::fabs(A.r[k][c]) + std::fabs(A.i[k][c]); if (q > best) best = q, p = k; }
        A.row[c] = p; if (p != c) for (int j = 0; j < N; j++) { double t = A.r[c][j]; A.r[c][j] = A.r[p][j]; A.r[p][j] = t; t = A.i[c][j]; A.i[c][j] = A.i[p][j]; A.i[p][j] = t; }
        double a = A.r[c][c], b = A.i[c][c], n = a * a + b * b, e = a / n, f = (0 - b) / n; A.r[c][c] = e; A.i[c][c] = f;
        for (int k = c + 1; k < N; k++) {
            double x = A.r[k][c], y = A.i[k][c], u = x * e - y * f, v = x * f + y * e; A.r[k][c] = u; A.i[k][c] = v; if (u == 0 && v == 0) continue;
            double *R = A.r[k], *I = A.i[k]; const double *C = A.r[c], *D = A.i[c];
            for (int j = c + 1; j < N; j++) { R[j] = R[j] - (u * C[j] - v * D[j]); I[j] = I[j] - (u * D[j] + v * C[j]); }
        }
    }
}
template <int W> static void solve(const Mat& A, double (*R)[W], double (*I)[W]) {      // W right-hand sides side by side, solved in place
    for (int c = 0; c < N; c++) { int p = A.row[c]; if (p != c) for (int j = 0; j < W; j++) { double t = R[c][j]; R[c][j] = R[p][j]; R[p][j] = t; t = I[c][j]; I[c][j] = I[p][j]; I[p][j] = t; } }
    for (int c = 0; c < N; c++) for (int k = c + 1; k < N; k++) { double u = A.r[k][c], v = A.i[k][c]; if (u == 0 && v == 0) continue; for (int j = 0; j < W; j++) { R[k][j] = R[k][j] - (u * R[c][j] - v * I[c][j]); I[k][j] = I[k][j] - (u * I[c][j] + v * R[c][j]); } }
    for (int c = N - 1; c >= 0; c--) {
        double e = A.r[c][c], f = A.i[c][c]; for (int j = 0; j < W; j++) { double a = R[c][j], b = I[c][j]; R[c][j] = a * e - b * f; I[c][j] = a * f + b * e; }
        for (int k = 0; k < c; k++) { double u = A.r[k][c], v = A.i[k][c]; if (u == 0 && v == 0) continue; for (int j = 0; j < W; j++) { R[k][j] = R[k][j] - (u * R[c][j] - v * I[c][j]); I[k][j] = I[k][j] - (u * I[c][j] + v * R[c][j]); } }
    }
}

// ---- Newton's method at one point; the matrix is factored once more whenever the steps do not shrink fast
static bool newton(const System& S, double* x, const double* p, int most) {
    Mat A; double last = 1e300;
    for (int it = 0, old = 9; it < most; it++) {
        values(S, x, p); if (old > 3 || last > 1e-3) { slopes(S); jacobian(S, A); factor(A); old = 0; }
        double r[N][1], i[N][1], d = 0; for (int k = 0; k < N; k++) r[k][0] = vr[S.out[k]], i[k][0] = vi[S.out[k]];
        solve<1>(A, r, i); old++;
        for (int k = 0; k < N; k++) { x[2 * k] = x[2 * k] - r[k][0]; x[2 * k + 1] = x[2 * k + 1] - i[k][0]; double z = std::fabs(x[2 * k]) + std::fabs(x[2 * k + 1]), q = (std::fabs(r[k][0]) + std::fabs(i[k][0])) / (z > 1 ? z : 1); if (q > d) d = q; }
        if (!(d < 1e6)) return false;
        if (d < 1e-14 || (d < 1e-12 && d > .5 * last)) return true;
        last = d;
    }
    return last < 1e-9;
}

struct Term { int m[3]; double c; };
static double power(double u, int k) { double r = 1; for (int j = 0; j < k; j++) r = r * u; return r; }
static void parameters(const std::vector<Term>* B, double a, double b, double c, double* p) {
    for (int k = 0; k < 3; k++) { double s = 0; for (const Term& t : B[k]) s = s + t.c * ((power(a, t.m[0]) * power(b, t.m[1])) * power(c, t.m[2])); p[k] = s; }
}
static void squares(double a, double b, double c, double* q) { q[0] = 1; q[1] = c; q[2] = b; q[3] = a; q[4] = c * c; q[5] = b * c; q[6] = b * b; q[7] = a * c; q[8] = a * b; q[9] = a * a; }

static double ZH[NN][2 * N], ZL[NN][2 * N], YY[NN][2 * N * N], SC[NC][2 * N], SY[NY][2 * N * N];
template <int W, int K> static void fit(const double (*P)[NN], const double (*Z)[W], double (*O)[W], bool first) {     // O = P Z, added up in pieces of 32 nodes
    for (int i = 0; i < K; i++) {
        double s[W], t[W]; for (int c = 0; c < W; c++) s[c] = first ? 0 : O[i][c];
        for (int a = 0; a < NN; a += 32) { for (int c = 0; c < W; c++) t[c] = 0; for (int k = a; k < NN && k < a + 32; k++) { double q = P[i][k]; const double* z = Z[k]; for (int c = 0; c < W; c++) t[c] = t[c] + q * z[c]; } for (int c = 0; c < W; c++) s[c] = s[c] + t[c]; }
        for (int c = 0; c < W; c++) O[i][c] = s[c];
    }
}
static int place(int a, int b, int c) { int g = a + b + c, n = 0; for (int e = 0; e < g; e++) n += (e + 1) * (e + 2) / 2; for (int e = 0; e < a; e++) n += g - e + 1; return n + b; }       // place of a monomial among the rows of PC and PY

static bool certificate(const System& S, const std::vector<Term>* B, const double* root, std::vector<double>& out) {
    double x0[2 * N], p[3], Z27[27][2 * N], q[10], C[10][2 * N]; memcpy(x0, root, sizeof x0); parameters(B, 0, 0, 0, p); if (!newton(S, x0, p, 30)) return false;
    static const double E[3] = {-.9, 0, .9};
    for (int k = 0; k < 27; k++) { memcpy(Z27[k], x0, sizeof x0); for (int t = 1; t <= 4; t++) { double w = t * .25; parameters(B, w * E[k / 9], w * E[k / 3 % 3], w * E[k % 3], p); if (!newton(S, Z27[k], p, 30)) return false; } }
    for (int i = 0; i < 10; i++) for (int c = 0; c < 2 * N; c++) { double s = 0; for (int k = 0; k < 27; k++) s = s + P27[i][k] * Z27[k][c]; C[i][c] = s; }
    for (int k = 0; k < NN; k++) {
        double x[2 * N], f[2 * N]; squares(U[k][0], U[k][1], U[k][2], q); for (int c = 0; c < 2 * N; c++) { double s = 0; for (int i = 0; i < 10; i++) s = s + q[i] * C[i][c]; x[c] = s; }
        parameters(B, U[k][0], U[k][1], U[k][2], p); if (!newton(S, x, p, 30)) return false;
        values(S, x, p); slopes(S); Mat A; jacobian(S, A); factor(A); exact(S, x, p, f);                       // one step more with the equations to 32 digits: the root = ZH + ZL
        double r[N][1], i[N][1]; for (int j = 0; j < N; j++) r[j][0] = f[2 * j], i[j][0] = f[2 * j + 1];
        solve<1>(A, r, i); for (int j = 0; j < N; j++) { dd a = two(x[2 * j], -r[j][0]), b = two(x[2 * j + 1], -i[j][0]); ZH[k][2 * j] = a.h; ZL[k][2 * j] = a.l; ZH[k][2 * j + 1] = b.h; ZL[k][2 * j + 1] = b.l; }
        values(S, ZH[k], p); slopes(S); jacobian(S, A); factor(A); static double R[N][N], I[N][N]; for (int a = 0; a < N; a++) for (int b = 0; b < N; b++) R[a][b] = a == b, I[a][b] = 0;
        solve<N>(A, R, I); for (int a = 0; a < N; a++) for (int b = 0; b < N; b++) YY[k][2 * (N * a + b)] = R[a][b], YY[k][2 * (N * a + b) + 1] = I[a][b];
    }
    fit<2 * N, NC>(PC, ZL, SC, true); fit<2 * N, NC>(PC, ZH, SC, false); fit<2 * N * N, NY>(PY, YY, SY, true);
    out.clear(); static int o8[NC], o3[NY]; int n = 0; for (int g = 0; g <= 8; g++) for (int i = 0; i <= g; i++) for (int j = 0; j <= i; j++) { o8[n] = place(g - i, i - j, j); if (g <= 3) o3[n] = o8[n]; n++; }
    for (int l = 0; l < N; l++) for (int c = 0; c < 2; c++) for (int k = 0; k < NC; k++) out.push_back(SC[o8[k]][2 * l + c]);
    for (int l = 0; l < N * N; l++) for (int c = 0; c < 2; c++) for (int k = 0; k < NY; k++) out.push_back(SY[o3[k]][2 * l + c]);
    return true;
}

static bool get(void* p, size_t n) { return fread(p, 1, n, stdin) == n; }
int main(int c, char** v) {
    if (c < 2) { fprintf(stderr, "coefficients SYSTEMS < INPUT > ANSWERS\n"); return 2; }
    FILE* f = fopen(v[1], "r"); if (!f) return 2; char w[8]; int j, n;
    while (fscanf(f, " %7s %d %d", w, &j, &n) == 3) {
        if (w[0] != 'S' || j < 0 || j > 15 || n > M) return 2; System& S = SYS[j];
        for (int k = 0; k < n; k++) { Step t; if (fscanf(f, " %c %d %d", &t.o, &t.a, &t.b) != 3) return 2; S.s.push_back(t); S.slope[k] = t.o == 'v' ? t.a < N : t.o != 'c' && (S.slope[t.a] || S.slope[t.b]); }
        if (fscanf(f, " %7s", w) != 1 || w[0] != 'O') return 2; for (int& q : S.out) if (fscanf(f, "%d", &q) != 1) return 2;
    }
    fclose(f); if (!get(GS, sizeof GS) || !get(P27, sizeof P27) || !get(PC, sizeof PC) || !get(PY, sizeof PY)) return 2;
    for (int k = 0; k < NN; k++) U[k][0] = GS[k / (G * G)], U[k][1] = GS[k / G % G], U[k][2] = GS[k % G];
    std::vector<double> out; int32_t s;
    while (get(&s, 4)) {
        std::vector<Term> B[3]; double root[2 * N];
        for (int k = 0; k < 3; k++) { int32_t m; if (!get(&m, 4) || m < 0 || m > 100) return 3; for (int i = 0; i < m; i++) { int32_t e[3]; Term t; if (!get(e, 12) || !get(&t.c, 8)) return 3; for (int q = 0; q < 3; q++) t.m[q] = e[q]; B[k].push_back(t); } }
        if (!get(root, sizeof root) || s < 0 || s > 15 || SYS[s].s.empty()) return 3;
        if (!certificate(SYS[s], B, root, out)) out.assign(2 * N * NC + 2 * N * N * NY, 0.0);
        if (fwrite(out.data(), 8, out.size(), stdout) != out.size()) return 4; fflush(stdout);
    }
    return 0;
}

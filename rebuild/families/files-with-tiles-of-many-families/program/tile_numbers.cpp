// tile_numbers.cpp: the centre and the nearly right inverse of a tile, computed again from its box and its root with double operations in a fixed order, so that every machine gives the same
// whole numbers; the saved numbers are then this result plus small differences in units of the last place.
// The system is a straight-line program over k parameters (variables 0 .. k-1) and n unknowns (variables k .. k+n-1). X = truncated power series (degree CD) of the solution through the root in
// the scaled parameters (parameter - centre) / half width; Y = truncated series (degree YD) of the inverse of the Jacobian along X. All numbers are whole numbers in the unit 2^-UNIT.
//   tile_numbers PROGRAMS CD YD UNIT differences < IN > OUT      IN: a tile = int32 number of the program (+ 256 for a symmetric tile, + 512 x the way of the products), k centres, k half widths, then the P saved numbers (16 bytes each)
//                                                               OUT: a tile = P differences (8 bytes each; the least number = "not a multiple of the last place"), at the end those: int64 count,
//                                                               then (int64 place in the whole table, 16 bytes difference)
//   tile_numbers PROGRAMS CD YD UNIT numbers < IN > OUT          IN: int64 tiles, int64 count, a tile = int32 program, k centres, k half widths, 2 n numbers of the root, P differences, at the end the
//                                                               count pairs; OUT: a tile = its P numbers (16 bytes each)
// order of the P numbers: for each unknown the real parts of its coefficients, then the imaginary parts; then Y row by row, each entry the same way.
// Order of the coefficients: by total degree, inside a degree the first parameter falling.
//   c++ -O2 -std=c++17 -ffp-contract=off -o tile_numbers tile_numbers.cpp        (never with -ffast-math)
//
// Foreign source: the functions library_inverse, times, chain, reciprocal, product and row_times follow, step by step, the order of operations of the matrix routines of OpenBLAS 0.3.34
// (https://github.com/OpenMathLib/OpenBLAS/, licence BSD-3-Clause), which numpy uses. Its notice:
//
// Copyright (c) 2011-2014, The OpenBLAS Project
// All rights reserved.
//
// Redistribution and use in source and binary forms, with or without
// modification, are permitted provided that the following conditions are
// met:
//
//    1. Redistributions of source code must retain the above copyright
//       notice, this list of conditions and the following disclaimer.
//
//    2. Redistributions in binary form must reproduce the above copyright
//       notice, this list of conditions and the following disclaimer in
//       the documentation and/or other materials provided with the
//       distribution.
//    3. Neither the name of the OpenBLAS project nor the names of
//       its contributors may be used to endorse or promote products
//       derived from this software without specific prior written
//       permission.
//
// THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
// AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
// IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE
// ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT OWNER OR CONTRIBUTORS BE
// LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL
// DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR
// SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER
// CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY,
// OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE
// USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <string>
#include <vector>
typedef __int128 i128;
typedef std::vector<int> Mono;
static int U = 80;
static bool UP = false;      // the writer of the tiles with a block C rounded halves up, the others to the even neighbour
static i128 unit(double v) { const double y = std::ldexp(v, U); if (!UP) return (i128)std::nearbyint(y); const double f = std::floor(y); return (i128)f + (y - f >= 0.5 ? 1 : 0); }
static double back(i128 n) { return std::ldexp((double)n, -U); }

// ---- polynomials in k variables up to a total degree
struct Basis { int k, g, n; std::vector<Mono> m; std::vector<int> I, J, T, u; };
static void monos(int k, int d, Mono& a, std::vector<Mono>& out) { if ((int)a.size() == k - 1) { a.push_back(d); out.push_back(a); a.pop_back(); return; } for (int v = d; v >= 0; v--) { a.push_back(v); monos(k, d - v, a, out); a.pop_back(); } }
static const Basis& basis(int k, int g) {
    static std::map<std::pair<int, int>, Basis> M; auto f = M.find({k, g}); if (f != M.end()) return f->second;
    Basis& B = M[{k, g}]; B.k = k; B.g = g; std::map<Mono, int> ix; for (int d = 0; d <= g; d++) { Mono a; monos(k, d, a, B.m); }
    B.n = (int)B.m.size(); for (int i = 0; i < B.n; i++) ix[B.m[i]] = i;
    for (int t = 0; t < k; t++) { Mono a(k, 0); a[t] = 1; B.u.push_back(g ? ix[a] : 0); }
    for (int i = 0; i < B.n; i++) for (int j = 0; j < B.n; j++) { Mono c = B.m[i]; int d = 0; for (int t = 0; t < k; t++) { c[t] += B.m[j][t]; d += c[t]; } if (d <= g) { B.I.push_back(i); B.J.push_back(j); B.T.push_back(ix[c]); } }
    return B;
}
struct S { std::vector<double> a, b; S(int n = 0) : a(n), b(n) {} };       // real parts, imaginary parts
static S add(const S& x, const S& y) { S z((int)x.a.size()); for (size_t i = 0; i < x.a.size(); i++) z.a[i] = x.a[i] + y.a[i], z.b[i] = x.b[i] + y.b[i]; return z; }
static S sub(const S& x, const S& y) { S z((int)x.a.size()); for (size_t i = 0; i < x.a.size(); i++) z.a[i] = x.a[i] - y.a[i], z.b[i] = x.b[i] - y.b[i]; return z; }
static S scale(const S& x, double p, double q) { S z((int)x.a.size()); for (size_t i = 0; i < x.a.size(); i++) z.a[i] = x.a[i] * p - x.b[i] * q, z.b[i] = x.a[i] * q + x.b[i] * p; return z; }
static S mul(const Basis& B, const S& x, const S& y) {
    S z(B.n);
    for (size_t k = 0; k < B.I.size(); k++) { int i = B.I[k], j = B.J[k], t = B.T[k]; z.a[t] = z.a[t] + (x.a[i] * y.a[j] - x.b[i] * y.b[j]); z.b[t] = z.b[t] + (x.a[i] * y.b[j] + x.b[i] * y.a[j]); }
    return z;
}

// ---- the straight-line program: values, and slopes with respect to the unknowns
struct Ins { char o; int x, y, z; };
struct Prog { std::string name; std::vector<Ins> p; std::vector<int> out; int k, n; };
static S cst(const Basis& B, double a, double b) { S s(B.n); s.a[0] = a; s.b[0] = b; return s; }
static void run(const Prog& P, const Basis& B, const std::vector<S>& env, bool jac, std::vector<S>& F, std::vector<S>& Jc) {
    size_t N = P.p.size(); const int n = P.n; std::vector<S> V(N), PW(N);
    for (size_t r = 0; r < N; r++) {
        const Ins& t = P.p[r];
        switch (t.o) {
            case 'v': V[r] = env[t.x]; break;
            case 'c': V[r] = cst(B, t.x, t.y); break;
            case 'a': V[r] = add(V[t.x], V[t.y]); break;
            case 's': V[r] = sub(V[t.x], V[t.y]); break;
            case 'm': V[r] = mul(B, V[t.x], V[t.y]); break;
            case 'n': V[r] = scale(V[t.x], -1.0, 0.0); break;
            case 'h': V[r] = scale(V[t.x], 0.5, 0.0); break;
            case 'k': V[r] = scale(V[t.x], (double)t.y, (double)t.z); break;
            case 'p': { S acc = V[t.x]; for (int i = 0; i < t.y - 2; i++) acc = mul(B, acc, V[t.x]); PW[r] = acc; V[r] = mul(B, acc, V[t.x]); break; }
            default: fprintf(stderr, "unknown instruction %c\n", t.o); exit(4);
        }
    }
    F.clear(); for (int i = 0; i < n; i++) F.push_back(V[P.out[i]]);
    if (!jac) return;
    std::vector<std::vector<S>> D(N, std::vector<S>(n)); auto has = [](const S& s) { return !s.a.empty(); };
    for (size_t r = 0; r < N; r++) {
        const Ins& t = P.p[r]; if (t.o == 'c') continue;
        for (int j = 0; j < n; j++) {
            S& d = D[r][j];
            switch (t.o) {
                case 'v': if (t.x - P.k == j) d = cst(B, 1, 0); break;
                case 'a': case 's': { const S &p = D[t.x][j], &q = D[t.y][j]; if (has(p) && has(q)) d = t.o == 'a' ? add(p, q) : sub(p, q); else if (has(p)) d = p; else if (has(q)) d = t.o == 'a' ? q : scale(q, -1.0, 0.0); break; }
                case 'n': if (has(D[t.x][j])) d = scale(D[t.x][j], -1.0, 0.0); break;
                case 'h': if (has(D[t.x][j])) d = scale(D[t.x][j], 0.5, 0.0); break;
                case 'k': if (has(D[t.x][j])) d = scale(D[t.x][j], (double)t.y, (double)t.z); break;
                case 'm': { bool p = has(D[t.x][j]), q = has(D[t.y][j]); if (q) d = mul(B, V[t.x], D[t.y][j]); if (p) { S u = mul(B, D[t.x][j], V[t.y]); d = q ? add(d, u) : u; } break; }
                case 'p': if (has(D[t.x][j])) d = mul(B, scale(PW[r], (double)t.y, 0.0), D[t.x][j]); break;
            }
        }
    }
    Jc.clear(); for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) Jc.push_back(has(D[P.out[i]][j]) ? D[P.out[i]][j] : S(B.n));
}

// ---- the inverse of a complex n x n matrix (row by row)
struct C { double a, b; C(double x = 0.0, double y = 0.0) : a(x), b(y) {} };
static C operator*(C p, C q) { return C(p.a * q.a - p.b * q.b, p.a * q.b + p.b * q.a); }
static C operator-(C p, C q) { return C(p.a - q.a, p.b - q.b); }
static C inv(C p) { double n = p.a * p.a + p.b * p.b; return C(p.a / n, (0.0 - p.b) / n); }
static void inverse(int n, const std::vector<S>& J, std::vector<C>& Y) {
    const int w = 2 * n; std::vector<C> M(n * w);
    for (int i = 0; i < n; i++) for (int j = 0; j < w; j++) M[i * w + j] = j < n ? C(J[n * i + j].a[0], J[n * i + j].b[0]) : C(j - n == i ? 1.0 : 0.0);
    for (int c = 0; c < n; c++) {
        int p = c; double best = -1;
        for (int i = c; i < n; i++) { double q = std::fabs(M[i * w + c].a) + std::fabs(M[i * w + c].b); if (q > best) best = q, p = i; }
        if (p != c) for (int j = 0; j < w; j++) std::swap(M[c * w + j], M[p * w + j]);
        C q = inv(M[c * w + c]); for (int j = 0; j < w; j++) M[c * w + j] = M[c * w + j] * q;
        for (int i = 0; i < n; i++) if (i != c) { C f = M[i * w + c]; for (int j = 0; j < w; j++) M[i * w + j] = M[i * w + j] - f * M[c * w + j]; }
    }
    Y.assign(n * n, C()); for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) Y[n * i + j] = M[i * w + n + j];
}

// the same inverse in the order of operations of the library routine that made the saved numbers (LU factors column by column with fused steps, then L y = e, U x = y for one column e of the
// unit matrix after the other, in blocks of rows), so that the last digits come out the same; sky: the first kind of processors, else the second
static C times(C p, C q, bool sky) { return sky ? C(std::fma(p.a, q.a, -(p.b * q.b)), std::fma(p.a, q.b, p.b * q.a)) : p * q; }
template <class X, class Y> static C chain(int m, X x, Y y, int form) {      // sum of x(k) y(k): form 0 four real sums apart, 2 one chain
    if (form == 0) {
        double p = 0, q = 0, r = 0, s = 0;
        for (int k = 0; k < m; k++) { const C u = x(k), v = y(k); if (!k) p = u.a * v.a, q = u.b * v.b, r = u.b * v.a, s = u.a * v.b; else p = std::fma(u.a, v.a, p), q = std::fma(u.b, v.b, q), r = std::fma(u.b, v.a, r), s = std::fma(u.a, v.b, s); }
        return C(p - q, r + s);
    }
    double c = 0, d = 0; for (int k = 0; k < m; k++) { const C u = x(k), v = y(k); c = std::fma(u.a, v.a, -std::fma(u.b, v.b, -c)); d = std::fma(u.b, v.a, std::fma(u.a, v.b, d)); }
    return C(c, d);
}
static C reciprocal(C z, bool sky) {
    const bool r = std::fabs(z.a) >= std::fabs(z.b); const double q = r ? z.b / z.a : z.a / z.b, d = 1.0 / ((r ? z.a : z.b) * (sky ? std::fma(q, q, 1.0) : 1.0 + q * q)); return r ? C(d, -q * d) : C(q * d, -d);
}
static void library_inverse(int n, const std::vector<S>& J, std::vector<C>& Y, bool sky) {
    std::vector<C> A(n * n), X(n * n); std::vector<int> piv; for (int j = 0; j < n; j++) for (int i = 0; i < n; i++) A[n * j + i] = C(J[n * i + j].a[0], J[n * i + j].b[0]);      // by columns
    for (int j = 0; j < n; j++) {
        C* b = &A[n * j]; for (int i = 0; i < j; i++) std::swap(b[i], b[piv[i]]);
        for (int i = 0; i < j; i++) { const C x(-b[i].a, -b[i].b); for (int t = i + 1; t < j; t++) { C u = times(x, A[n * i + t], sky); b[t].a = b[t].a + u.a; b[t].b = b[t].b + u.b; } }
        if (j) for (int t = j, m = n - j; t < n; t++) {
            double r = 0, w = 0;
            if (t < n - m % 4) for (int s = 0, g; s < j; s += g) { g = j - s >= 4 ? 4 : j - s >= 2 ? 2 : 1; C u = chain(g, [&](int k) { return A[n * (s + k) + t]; }, [&](int k) { return b[s + k]; }, 0); r = r + u.a; w = w + u.b; }
            else for (int c = 0; c < j; c++) { C u = times(A[n * c + t], b[c], sky); r = r + u.a; w = w + u.b; }
            b[t].a = b[t].a - r; b[t].b = b[t].b - w;
        }
        int p = j; for (int t = j + 1; t < n; t++) if (std::fabs(b[t].a) + std::fabs(b[t].b) > std::fabs(b[p].a) + std::fabs(b[p].b)) p = t;
        piv.push_back(p); if (p != j) for (int c = 0; c <= j; c++) std::swap(A[n * c + j], A[n * c + p]);
        const C q = reciprocal(b[j], false); for (int t = j + 1; t < n; t++) b[t] = q * b[t];
    }
    std::vector<C> diag; for (int j = 0; j < n; j++) diag.push_back(reciprocal(A[n * j + j], sky));
    std::vector<int> cut(1, 0); while (cut.back() < n) { int m = n - cut.back(); cut.push_back(cut.back() + (m >= 4 ? 4 : m >= 2 ? 2 : 1)); }
    for (int j = 0; j < n; j++) {
        C* c = &X[n * j]; for (int i = 0; i < n; i++) c[i] = C(i == j ? 1.0 : 0.0); for (int i = 0; i < n; i++) std::swap(c[i], c[piv[i]]);
        for (size_t k = 0; k + 1 < cut.size(); k++) {
            const int lo = cut[k], hi = cut[k + 1], form = hi - lo == 4 || !sky ? 0 : 2;
            if (lo) for (int t = lo; t < hi; t++) { C u = chain(lo, [&](int s) { return A[n * s + t]; }, [&](int s) { return c[s]; }, form); c[t] = c[t] - u; }
            for (int s = lo; s < hi; s++) { c[s] = times(C(1.0, 0.0), c[s], sky); for (int t = s + 1; t < hi; t++) c[t] = c[t] - times(c[s], A[n * s + t], sky); }
        }
        for (size_t k = cut.size() - 1; k-- > 0;) {
            const int lo = cut[k], hi = cut[k + 1], form = hi - lo == 4 || !sky ? 0 : 2;
            if (hi < n) for (int t = lo; t < hi; t++) { C u = chain(n - hi, [&](int s) { return A[n * (hi + s) + t]; }, [&](int s) { return c[hi + s]; }, form); c[t] = c[t] - u; }
            for (int s = hi - 1; s >= lo; s--) { c[s] = times(diag[s], c[s], sky); for (int t = lo; t < s; t++) c[t] = c[t] - times(c[s], A[n * s + t], sky); }
        }
    }
    Y.assign(n * n, C()); for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) Y[n * i + j] = X[n * j + i];
}

// ---- products of 7 x 7 complex matrices in the order of operations of the routine that made the saved numbers (OpenBLAS, two kinds of processors), so that the last digits come out the same:
// way 0: one complex product after the other; way 1: columns 0-3 four real sums apart, columns 4-6 one chain; way 2: the other kind
static std::vector<C> product(int n, const std::vector<C>& A, const std::vector<C>& B, int way, int columns = 0) {      // B: n rows, as many columns as said (0 = n)
    const int c = columns ? columns : n; std::vector<C> T(n * c);
    for (int i = 0; i < n; i++) for (int j = 0; j < c; j++) {
        double r = 0, w = 0, q = 0, v = 0; const bool four = way == 1 ? j < c / 4 * 4 : i == 6 || j >= c / 4 * 4;
        for (int l = 0; l < n; l++) {
            const C &x = A[n * i + l], &y = B[c * l + j];
            if (!way) { C z = x * y; r += z.a; w += z.b; }
            else if (four) { r = std::fma(x.a, y.a, r); q = std::fma(x.b, y.b, q); w = std::fma(x.a, y.b, w); v = std::fma(x.b, y.a, v); }
            else if (way == 1) { r = std::fma(x.a, y.a, std::fma(-x.b, y.b, r)); w = std::fma(x.a, y.b, std::fma(x.b, y.a, w)); }
            else { r = std::fma(-x.b, y.b, std::fma(x.a, y.a, r)); w = std::fma(x.b, y.a, std::fma(x.a, y.b, w)); }
        }
        T[c * i + j] = way && four ? C(r - q, w + v) : C(r, w);
    }
    return T;
}
// a row of a 7 x 7 matrix times a vector, in the order of the same routines: the first four terms in two lanes, the last three apart
static C row_times(const C* A, const C* x, int way) {
    if (!way) { C d; for (int l = 0; l < 7; l++) { C z = A[l] * x[l]; d.a += z.a; d.b += z.b; } return d; }
    double P[2][4] = {{0, 0, 0, 0}, {0, 0, 0, 0}}, r = 0, w = 0;
    for (int l = 0; l < 4; l++) { double* p = P[l & 1]; p[0] = std::fma(A[l].a, x[l].a, p[0]); p[1] = std::fma(A[l].b, x[l].b, p[1]); p[2] = std::fma(A[l].a, x[l].b, p[2]); p[3] = std::fma(A[l].b, x[l].a, p[3]); }
    for (int l = 4; l < 7; l++) { const C &a = A[l], &y = x[l]; r += way == 1 ? std::fma(a.a, y.a, -(a.b * y.b)) : a.a * y.a - a.b * y.b; w += way == 1 ? std::fma(a.a, y.b, a.b * y.a) : a.a * y.b + a.b * y.a; }
    return C(((P[0][0] - P[0][1]) + (P[1][0] - P[1][1])) + r, ((P[0][2] + P[0][3]) + (P[1][2] + P[1][3])) + w);
}
// ---- the slopes of the inverse as the saved numbers were made: the Jacobian at two points beside the centre (step 1e-6 in the scaled parameters), their difference, and -Y J' Y. The centre and
// the constant part of the inverse are taken as they are saved, so nothing but the rounding of the two products is left as a difference.
static void slopes(int way, const Prog& Q, const double* pc, const double* h, const std::vector<double>& X, const std::vector<C>& Y0, std::vector<C>* out) {      // X: 7 x 10 complex numbers; two parameters
    const int n = 7; const double e = 1e-6; std::vector<C> A[2], V(Q.p.size());
    for (int t = 0; t < 2; t++) {
        for (int s = 0; s < 2; s++) {
            const double d = s ? -e : e, par[2] = {t ? pc[0] + h[0] * 0.0 : pc[0] + h[0] * d, t ? pc[1] + h[1] * d : pc[1] + h[1] * 0.0}; C w[7];
            // the sum of the four terms that are not zero, added the way the saved numbers were: the terms with an even number and those with an odd number apart
            for (int i = 0; i < n; i++) for (int c = 0; c < 2; c++) {
                const double* x = &X[20 * i + c]; const double d2 = d * d, d3 = d2 * d;
                (c ? w[i].b : w[i].a) = t ? (x[0] + x[4] * d) + (x[10] * d2 + x[18] * d3) : (x[0] + x[12] * d3) + (x[2] * d + x[6] * d2);
            }
            for (size_t r = 0; r < Q.p.size(); r++) {
                const Ins& q = Q.p[r];
                switch (q.o) {
                    case 'v': V[r] = q.x < 2 ? C(par[q.x]) : w[q.x - 2]; break;
                    case 'c': V[r] = C(q.x, q.y); break;
                    case 'a': V[r] = C(V[q.x].a + V[q.y].a, V[q.x].b + V[q.y].b); break;
                    case 's': V[r] = V[q.x] - V[q.y]; break;
                    case 'm': V[r] = V[q.x] * V[q.y]; break;
                    case 'n': V[r] = C(-V[q.x].a, -V[q.x].b); break;
                    case 'h': V[r] = C(V[q.x].a * 0.5, V[q.x].b * 0.5); break;
                    case 'k': V[r] = C(q.y, q.z) * V[q.x]; break;
                    case 'p': V[r] = q.y == 2 ? V[q.x] * V[q.x] : V[q.x] * (V[q.x] * V[q.x]); break;
                    default: exit(4);
                }
            }
            A[s].resize(n * n); for (int i = 0; i < n * n; i++) A[s][i] = V[Q.out[i]];
        }
        const double f = 1.0 / (2 * e); std::vector<C> D(n * n), T(n * n); out[t].assign(n * n, C());
        for (int i = 0; i < n * n; i++) { C d = A[0][i] - A[1][i]; D[i] = C(d.a * f, d.b * f); }
        T = product(n, product(n, Y0, D, way), Y0, way); for (int i = 0; i < n * n; i++) out[t][i] = C(-T[i].a, -T[i].b);
    }
}
// puts the slopes into m, computed from the saved centre and the saved constant part (both in s)
static void with_slopes(int way, const Prog& Q, const double* pc, const double* h, const i128* s, i128* m) {
    std::vector<double> X(140); std::vector<C> Y(49), Z[2]; for (int i = 0; i < 7; i++) for (int k = 0; k < 10; k++) X[20 * i + 2 * k] = back(s[20 * i + k]), X[20 * i + 2 * k + 1] = back(s[20 * i + 10 + k]);
    for (int i = 0; i < 49; i++) Y[i] = C(back(s[140 + 6 * i]), back(s[140 + 6 * i + 3]));
    slopes(way, Q, pc, h, X, Y, Z); for (int i = 0; i < 49; i++) for (int t = 0; t < 2; t++) m[140 + 6 * i + 1 + t] = unit(Z[t][i].a), m[140 + 6 * i + 4 + t] = unit(Z[t][i].b);
}

// ---- one tile, in the order in which the saved numbers were made: the inverse at the root; the centre degree by degree out of the lower degrees; for the programs with a block J two corrections
// of all degrees together, and for a symmetric tile (its zero is its own mirror image: unknowns 0, 1, 6 real, 3 the conjugate of 2, 5 of 4) the mean with the mirror image; then the slopes of the inverse,
// from two points beside the centre (block J) or from the linear parts (block L). A block C holds the formulas of the Jacobian at the root, where the writer had its own.
// fix(j) turns the computed number j into the saved one (it takes the difference when tables are written, adds it when texts are written); what comes later is computed out of saved numbers.
static std::vector<S> params(const Basis& B, const double* pc, const double* h) { std::vector<S> e; for (int t = 0; t < B.k; t++) { S s(B.n); s.a[0] = pc[t]; if (B.g) s.a[B.u[t]] = h[t]; e.push_back(s); } return e; }
template <class Fix> static void tile(const Prog& P, const Prog* Q, const Prog* L, const Prog* C0, int way, bool sym, int cd, int yd, const double* pc, const double* h, const double* x0, std::vector<i128>& m, Fix fix) {
    const int n = P.n, K = P.k; const Basis &B0 = basis(K, 0), &B = basis(K, cd), &BY = basis(K, yd); std::vector<S> F, J; std::vector<C> Y0; const int NX = B.n, NY = BY.n; const size_t off = 2 * (size_t)n * NX;
    UP = C0 != nullptr; std::vector<S> e = params(B0, pc, h);
    for (int j = 0; j < n; j++) { S s(1); s.a[0] = x0[2 * j]; s.b[0] = x0[2 * j + 1]; e.push_back(s); }
    run(P, B0, e, !C0, F, J); if (C0) { Prog q = *C0; q.n = n * n; run(q, B0, e, false, J, F); } if (way) library_inverse(n, J, Y0, way % 2 == 1); else inverse(n, J, Y0);
    m.assign(off + 2 * (size_t)n * n * NY, 0); for (int j = 0; j < n; j++) m[2 * NX * j] = unit(x0[2 * j]), m[2 * NX * j + NX] = unit(x0[2 * j + 1]);
    auto constants = [&]() { for (int q = 0; q < n * n; q++) { size_t j = off + 2 * NY * q; m[j] = unit(Y0[q].a); m[j + NY] = unit(Y0[q].b); fix(j); fix(j + NY); Y0[q] = C(back(m[j]), back(m[j + NY])); } };
    e = params(B, pc, h); for (int j = 0; j < n; j++) { S s(NX); s.a[0] = x0[2 * j]; s.b[0] = x0[2 * j + 1]; e.push_back(s); }
    constants();
    auto column = [&](int k, std::vector<C>& d) { std::vector<C> x(n); for (int j = 0; j < n; j++) x[j] = C(F[j].a[k], F[j].b[k]); d.resize(n); for (int i = 0; i < n; i++) d[i] = row_times(&Y0[n * i], x.data(), way > 2 ? way - 2 : way); };
    std::vector<C> d; const auto save = [&](int k0, int k1) {
        for (int i = 0; i < n; i++) for (int k = k0; k < k1; k++) { size_t j = 2 * NX * i + k; m[j] = unit(e[K + i].a[k]); m[j + NX] = unit(e[K + i].b[k]); fix(j); fix(j + NX); e[K + i].a[k] = back(m[j]); e[K + i].b[k] = back(m[j + NX]); } };
    for (int g = 1, k0 = 1; g <= cd; g++) {
        const int k1 = basis(K, g).n; run(P, B, e, false, F, J);
        for (int k = k0; k < k1; k++) { column(k, d); for (int i = 0; i < n; i++) e[K + i].a[k] = 0.0 - d[i].a, e[K + i].b[k] = 0.0 - d[i].b; }
        if (!Q) save(k0, k1);
        k0 = k1;
    }
    if (Q) {
        for (int it = 0; it < 2; it++) {
            run(P, B, e, false, F, J); std::vector<C> G(n * NX), D; for (int i = 0; i < n; i++) for (int k = 0; k < NX; k++) G[NX * i + k] = C(F[i].a[k], F[i].b[k]);
            D = product(n, Y0, G, way, NX); for (int i = 0; i < n; i++) for (int k = 1; k < NX; k++) e[K + i].a[k] = e[K + i].a[k] - D[NX * i + k].a, e[K + i].b[k] = e[K + i].b[k] - D[NX * i + k].b;      // the constant terms stay
        }
        if (sym) {
            const int mate[7] = {0, 1, 3, 2, 5, 4, 6}; std::vector<S> o(e.begin() + K, e.end());
            for (int i = 0; i < n; i++) for (int k = 0; k < NX; k++) e[K + i].a[k] = (o[i].a[k] + o[mate[i]].a[k]) * 0.5, e[K + i].b[k] = (o[i].b[k] + -o[mate[i]].b[k]) * 0.5;
        }
        save(1, NX); with_slopes(way, *Q, pc, h, m.data(), m.data());
    } else {
        std::vector<S> f = params(BY, pc, h); for (int j = 0; j < n; j++) { S s(NY); for (int k = 0; k < NY; k++) s.a[k] = e[K + j].a[k], s.b[k] = e[K + j].b[k]; f.push_back(s); }
        if (L) { Prog q = *L; q.n = n * n; run(q, BY, f, false, J, F); } else run(P, BY, f, true, F, J);
        for (int k = 1; k < NY; k++) {
            std::vector<C> D(n * n), T; for (int i = 0; i < n * n; i++) D[i] = C(J[i].a[k], J[i].b[k]);
            T = product(n, product(n, Y0, D, way > 2 ? 0 : way), Y0, way > 2 ? way - 2 : way); for (int i = 0; i < n * n; i++) { size_t w = off + 2 * NY * i + k; m[w] = unit(-T[i].a); m[w + NY] = unit(-T[i].b); }
        }
    }
    for (size_t j = off; j < m.size(); j++) if ((j - off) % NY) fix(j);      // the slopes
}
static i128 last(i128 v) { if (v < 0) v = -v; int b = 0; while (b < 126 && (v >> b) != 0) b++; return b > 53 ? (i128)1 << (b - 53) : 1; }
static bool in(void* p, size_t n) { size_t g = fread(p, 1, n, stdin); if (g == 0) return false; if (g != n) { fprintf(stderr, "input ends in the middle\n"); exit(5); } return true; }
static void need(void* p, size_t n) { if (!in(p, n)) { fprintf(stderr, "input ends too early\n"); exit(5); } }
static void put(const void* p, size_t n) { if (fwrite(p, 1, n, stdout) != n) { fprintf(stderr, "output cannot be written\n"); exit(6); } }
int main(int c, char** v) {
    if (c < 6) return 2;
    std::vector<Prog> M; std::map<std::string, Prog> JM, LM, CM; FILE* f = fopen(v[1], "r"); if (!f) return 2;
    char t[64], n[128]; int k;
    while (fscanf(f, " %63s", t) == 1) {
        Prog P; if (fscanf(f, "%127s %d %d %d", n, &k, &P.k, &P.n) != 4) return 2;
        P.name = n; P.out.resize(P.n);
        for (int i = 0; i < k; i++) { Ins q; if (fscanf(f, " %c %d %d %d", &q.o, &q.x, &q.y, &q.z) != 4) return 2; P.p.push_back(q); }
        { char o; if (fscanf(f, " %c", &o) != 1 || o != 'O') return 2; for (int& q : P.out) if (fscanf(f, "%d", &q) != 1) return 2; }
        if (!strcmp(t, "J")) JM[P.name] = P; else if (!strcmp(t, "L")) LM[P.name] = P; else if (!strcmp(t, "C")) CM[P.name] = P; else M.push_back(P);
    }
    fclose(f); const int cd = atoi(v[2]), yd = atoi(v[3]); U = atoi(v[4]); const bool write = !strcmp(v[5], "differences"); const int K = M[0].k, u = M[0].n; const size_t NX = basis(K, cd).n, NY = basis(K, yd).n, P = 2 * u * NX + 2 * (size_t)u * u * NY;
    std::vector<i128> box(2 * K), a(P), r(2 * u), m; std::vector<int64_t> d(P, 0); std::vector<double> pc(K), h(K), x0(2 * u); int32_t g; const int64_t none = INT64_MIN;
    if (write) {
        std::vector<std::pair<int64_t, i128>> E; int64_t at = 0;
        while (in(&g, 4)) {
            need(box.data(), 16 * box.size()); need(a.data(), 16 * P); const bool sym = g & 256; const int way = g >> 9; g &= 255; if (g < 0 || g >= (int)M.size()) return 3;
            for (int i = 0; i < K; i++) pc[i] = back(box[i]), h[i] = back(box[K + i]);
            for (int j = 0; j < u; j++) x0[2 * j] = back(a[2 * NX * j]), x0[2 * j + 1] = back(a[2 * NX * j + NX]);
            tile(M[g], JM.count(M[g].name) ? &JM[M[g].name] : nullptr, LM.count(M[g].name) ? &LM[M[g].name] : nullptr, CM.count(M[g].name) ? &CM[M[g].name] : nullptr, way, sym, cd, yd, pc.data(), h.data(), x0.data(), m, [&](size_t i) {
                i128 e = a[i] - m[i], l = last(m[i]); if (e % l == 0 && e / l < ((i128)1 << 62) && e / l > -((i128)1 << 62)) d[i] = (int64_t)(e / l); else d[i] = none, E.push_back({at + (int64_t)i, e}); m[i] = a[i]; });
            at += P;
            put(d.data(), 8 * P);
        }
        int64_t z = (int64_t)E.size(); put(&z, 8); for (auto& e : E) { put(&e.first, 8); put(&e.second, 16); }
    } else {
        int64_t N, z; need(&N, 8); need(&z, 8); std::vector<int32_t> G(N); std::vector<i128> A(N * (2 * K + 2 * u)); std::vector<int64_t> Q(N * P); std::map<int64_t, i128> E;
        for (int64_t i = 0; i < N; i++) { need(&G[i], 4); need(&A[i * (2 * K + 2 * u)], 16 * (2 * K + 2 * u)); need(&Q[i * P], 8 * P); }
        for (int64_t i = 0; i < z; i++) { int64_t w; i128 e; need(&w, 8); need(&e, 16); E[w] = e; }
        for (int64_t i = 0; i < N; i++) {
            const i128* q = &A[i * (2 * K + 2 * u)]; for (int j = 0; j < K; j++) pc[j] = back(q[j]), h[j] = back(q[K + j]); for (int j = 0; j < 2 * u; j++) x0[j] = back(q[2 * K + j]);
            const bool sym = G[i] & 256; const int way = G[i] >> 9; G[i] &= 255; if (G[i] < 0 || G[i] >= (int)M.size()) return 3;
            tile(M[G[i]], JM.count(M[G[i]].name) ? &JM[M[G[i]].name] : nullptr, LM.count(M[G[i]].name) ? &LM[M[G[i]].name] : nullptr, CM.count(M[G[i]].name) ? &CM[M[G[i]].name] : nullptr, way, sym, cd, yd, pc.data(), h.data(), x0.data(), m, [&](size_t j) { int64_t w = Q[i * P + j]; m[j] += w == none ? E.at(i * P + j) : (i128)w * last(m[j]); });
            put(m.data(), 16 * P);
        }
    }
    return fflush(stdout) ? 6 : 0;
}

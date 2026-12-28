/* NOTICES.  This file was written for these texts, but its operations stand in the order of two free libraries, so that the last digits are theirs:
   OpenBLAS 0.3 (https://github.com/OpenMathLib/OpenBLAS; lapack/getf2, lapack/getrf, kernel/generic/trsm_kernel, and the kernels Haswell and SkylakeX in kernel/x86_64) for products, elimination and linear systems.
   Changed: plain C for small matrices in place of assembler and of blocks for the cache.
   NumPy (https://github.com/numpy/numpy; numpy/_core/src/umath/loops_unary_complex.dispatch.c.src) for the absolute value of a complex number.  Changed: one number at a time, without the cases of infinite numbers.
   Their notices:

   Copyright 2009, 2010 The University of Texas at Austin.
   All rights reserved.

   Redistribution and use in source and binary forms, with or
   without modification, are permitted provided that the following
   conditions are met:

   1. Redistributions of source code must retain the above
   copyright notice, this list of conditions and the following
   disclaimer.

   2. Redistributions in binary form must reproduce the above
   copyright notice, this list of conditions and the following
   disclaimer in the documentation and/or other materials
   provided with the distribution.

   THIS  SOFTWARE IS PROVIDED  BY THE  UNIVERSITY OF  TEXAS AT
   AUSTIN  ``AS IS''  AND ANY  EXPRESS OR  IMPLIED WARRANTIES,
   INCLUDING, BUT  NOT LIMITED  TO, THE IMPLIED  WARRANTIES OF
   MERCHANTABILITY  AND FITNESS FOR  A PARTICULAR  PURPOSE ARE
   DISCLAIMED.  IN  NO EVENT SHALL THE UNIVERSITY  OF TEXAS AT
   AUSTIN OR CONTRIBUTORS BE  LIABLE FOR ANY DIRECT, INDIRECT,
   INCIDENTAL,  SPECIAL, EXEMPLARY,  OR  CONSEQUENTIAL DAMAGES
   (INCLUDING, BUT  NOT LIMITED TO,  PROCUREMENT OF SUBSTITUTE
   GOODS  OR  SERVICES; LOSS  OF  USE,  DATA,  OR PROFITS;  OR
   BUSINESS INTERRUPTION) HOWEVER CAUSED  AND ON ANY THEORY OF
   LIABILITY, WHETHER  IN CONTRACT, STRICT  LIABILITY, OR TORT
   (INCLUDING NEGLIGENCE OR OTHERWISE)  ARISING IN ANY WAY OUT
   OF  THE  USE OF  THIS  SOFTWARE,  EVEN  IF ADVISED  OF  THE
   POSSIBILITY OF SUCH DAMAGE.

   The views and conclusions contained in the software and
   documentation are those of the authors and should not be
   interpreted as representing official policies, either expressed
   or implied, of The University of Texas at Austin.

   Copyright (c) 2011-2014, The OpenBLAS Project
   All rights reserved.

   Redistribution and use in source and binary forms, with or without
   modification, are permitted provided that the following conditions are
   met:

      1. Redistributions of source code must retain the above copyright
         notice, this list of conditions and the following disclaimer.

      2. Redistributions in binary form must reproduce the above copyright
         notice, this list of conditions and the following disclaimer in
         the documentation and/or other materials provided with the
         distribution.
      3. Neither the name of the OpenBLAS project nor the names of
         its contributors may be used to endorse or promote products
         derived from this software without specific prior written
         permission.

   THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
   AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
   IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE
   ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT OWNER OR CONTRIBUTORS BE
   LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL
   DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR
   SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER
   CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY,
   OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE
   USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.

   Copyright (c) 2005-2025, NumPy Developers.
   All rights reserved.

   Redistribution and use in source and binary forms, with or without
   modification, are permitted provided that the following conditions are
   met:

       * Redistributions of source code must retain the above copyright
          notice, this list of conditions and the following disclaimer.

       * Redistributions in binary form must reproduce the above
          copyright notice, this list of conditions and the following
          disclaimer in the documentation and/or other materials provided
          with the distribution.

       * Neither the name of the NumPy Developers nor the names of any
          contributors may be used to endorse or promote products derived
          from this software without specific prior written permission.

   THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
   "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
   LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
   A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
   OWNER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
   SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
   LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
   DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
   THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
   (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
   OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE. */
// fit_numbers.cpp: the centre polynomials and the approximate inverse of a certified tube, computed from its box and a rounded root by least squares over nodes; plain double
// operations in a fixed order (no BLAS; fused operations only where std::fma is written), so that every machine gives the same whole numbers.
//   fit_numbers PROGRAMS MATRICES < REQUESTS
// The system: a straight-line program over n unknowns (variables 0 .. n-1) and three parameters (variables n .. n+2).
// PROGRAMS: "P name count n", then count instructions "op a b c", then "O o0 .. o<n-1>"; op: v i | c x y (x + i y) | d x y z ((x + i y) / 2^z) | a p q | s p q | m p q | n p | k p x y ;
//           missing numbers are written 0; an operand p counts the instructions of the list from 0
// MATRICES: one line "nn DC DY PIECE" (PIECE: length of the blocks of the sums), then nn nodes, then the least-squares matrix of the centre (rows = monomials up to degree DC, columns = nodes), then that of the inverse (hex floats)
// a request (one line): name (or name@K: go out to the nodes in K steps instead of four) p0 p1 p2 h0 h1 h2 x0re x0im .. (centre and half widths of the box and 2n numbers of the root, hex floats)
// the answer (one line): the coefficients of the centre (for each unknown the real parts, then the imaginary parts, monomials in the order of MATRICES), then those of the inverse
//           (row by row), whole numbers, unit 2^-64; "BAD .." if Newton's method does not settle
// g++ -O3 -std=c++17 -ffp-contract=off -o fit_numbers fit_numbers.cpp        (never with -ffast-math; -mfma or -march=native only make it faster, the numbers stay the same)
#include <cmath>
#include <cstdio>
#include <cctype>
#include <cstdlib>
#include <cstring>
#include <map>
#include <string>
#include <vector>
using namespace std;
typedef __int128 i128;
struct Ins { char o; long long x, y; int z; };
struct Prog {
    vector<Ins> p; vector<int> out; int n;
    vector<int> at; int places = 0;          // a register needs its place in the memory only until it is used for the last time; then another one gets it (long programs stay in the cache of the processor)
    void share() {
        const int N = (int)p.size(); vector<int> last(N, -1), free_; at.assign(N, 0);
        auto uses = [&](const Ins& t, auto f) { if (t.o == 'n' || t.o == 'k') f((int)t.x); else if (t.o == 'a' || t.o == 's' || t.o == 'm') f((int)t.x), f((int)t.y); };
        for (int r = 0; r < N; r++) uses(p[r], [&](int q) { last[q] = r; });
        for (int o : out) last[o] = N;
        for (int r = 0; r < N; r++) {
            if (free_.empty()) at[r] = places++; else at[r] = free_.back(), free_.pop_back();          // never the place of an operand: those are given back afterwards
            uses(p[r], [&](int q) { if (last[q] == r) free_.push_back(at[q]), last[q] = -2; });
            if (last[r] == -1) free_.push_back(at[r]);
        }
    }
};
static map<string, Prog> PR;
static int nn, DC, DY, G, NC, NY;            // nodes on an axis, degrees, number of nodes, numbers of monomials
static vector<double> U, PC, PY;             // nodes (G x 3), matrices (NC x G), (NY x G)
static bool BIN = false;                  // answers in binary: 8 bytes length, then 16 bytes a number (length 0 = BAD); for the maker of the tables
static i128 unit(double v) { return (i128)nearbyint(v * 18446744073709551616.0); }
static void put(string& s, i128 v) { if (v < 0) { s += '-'; v = -v; } char b[48]; int k = 0; do { b[k++] = '0' + (int)(v % 10); v /= 10; } while (v); while (k) s += b[--k]; s += ' '; }

// values and slopes over B points side by side; arrays of B real and B imaginary parts
struct Work {
    int B; vector<double> v, g; vector<char> has;      // v: places x 2 x B ; g: places x n x 2 x B
};
static void run(const Prog& P, int B, const double* X, const double* Q, Work& W) {      // X: n x 2 x B, Q: 3 x B
    const int N = (int)P.p.size(), n = P.n; W.B = B; if (W.v.size() < (size_t)P.places * 2 * B) W.v.resize((size_t)P.places * 2 * B); if (W.g.size() < (size_t)P.places * n * 2 * B) W.g.resize((size_t)P.places * n * 2 * B); W.has.assign((size_t)N * n, 0);
    auto V = [&](long long r) { return &W.v[(size_t)P.at[r] * 2 * B]; }; auto D = [&](long long r, long long j) { return &W.g[((size_t)P.at[r] * n + j) * 2 * B]; };
    for (int r = 0; r < N; r++) {
        const Ins& t = P.p[r]; double *a = V(r), *b = a + B;
        if (t.o == 'v') {
            if (t.x < n) { memcpy(a, X + (size_t)t.x * 2 * B, sizeof(double) * 2 * B); double* d = D(r, t.x); for (int i = 0; i < B; i++) d[i] = 1.0, d[B + i] = 0.0; W.has[r * n + t.x] = 1; }
            else { memcpy(a, Q + (size_t)(t.x - n) * B, sizeof(double) * B); for (int i = 0; i < B; i++) b[i] = 0.0; }
            continue;
        }
        if (t.o == 'c' || t.o == 'd') { double x = t.x, y = t.y; if (t.o == 'd') x = ldexp(x, -t.z), y = ldexp(y, -t.z); for (int i = 0; i < B; i++) a[i] = x, b[i] = y; continue; }
        const double *p = V(t.x), *pi = p + B;
        if (t.o == 'n') { for (int i = 0; i < B; i++) a[i] = -p[i], b[i] = -pi[i]; }
        else if (t.o == 'k') { const double x = t.y, y = t.z; for (int i = 0; i < B; i++) a[i] = x * p[i] - y * pi[i], b[i] = x * pi[i] + y * p[i]; }
        else {
            const double *q = V(t.y), *qi = q + B;
            if (t.o == 'a') for (int i = 0; i < 2 * B; i++) a[i] = p[i] + q[i];
            else if (t.o == 's') for (int i = 0; i < 2 * B; i++) a[i] = p[i] - q[i];
            else if (t.o == 'm') for (int i = 0; i < B; i++) a[i] = p[i] * q[i] - pi[i] * qi[i], b[i] = p[i] * qi[i] + pi[i] * q[i];
            else { fprintf(stderr, "unknown instruction %c\n", t.o); exit(4); }
        }
        for (int j = 0; j < n; j++) {
            const bool hp = W.has[t.x * n + j], hq = (t.o == 'a' || t.o == 's' || t.o == 'm') && W.has[t.y * n + j]; if (!hp && !hq) continue;
            W.has[r * n + j] = 1; double *d = D(r, j), *di = d + B; const double *u = D(t.x, j), *ui = u + B;
            if (t.o == 'n') { for (int i = 0; i < 2 * B; i++) d[i] = -u[i]; continue; }
            if (t.o == 'k') { const double x = t.y, y = t.z; for (int i = 0; i < B; i++) d[i] = x * u[i] - y * ui[i], di[i] = x * ui[i] + y * u[i]; continue; }
            const double *w = D(t.y, j), *wi = w + B;
            if (t.o == 'a') { if (hp && hq) for (int i = 0; i < 2 * B; i++) d[i] = u[i] + w[i]; else memcpy(d, hp ? u : w, sizeof(double) * 2 * B); }
            else if (t.o == 's') { if (hp && hq) for (int i = 0; i < 2 * B; i++) d[i] = u[i] - w[i]; else if (hp) memcpy(d, u, sizeof(double) * 2 * B); else for (int i = 0; i < 2 * B; i++) d[i] = -w[i]; }
            else {
                const double *q = V(t.y), *qi = q + B;
                if (hp) for (int i = 0; i < B; i++) d[i] = u[i] * q[i] - ui[i] * qi[i], di[i] = u[i] * qi[i] + ui[i] * q[i];
                else for (int i = 0; i < 2 * B; i++) d[i] = 0.0;
                if (hq) for (int i = 0; i < B; i++) d[i] += p[i] * w[i] - pi[i] * wi[i], di[i] += p[i] * wi[i] + pi[i] * w[i];
            }
        }
    }
}
// Gauss-Jordan with row pivots: M (n x w, real and imaginary parts apart) with the matrix in its first n columns becomes (1 | inverse times the rest)
static void solve(int n, int w, double* A, double* Ai) {
    for (int c = 0; c < n; c++) {
        int p = c; double best = -1; for (int i = c; i < n; i++) { double q = fabs(A[i * w + c]) + fabs(Ai[i * w + c]); if (q > best) best = q, p = i; }
        if (p != c) for (int j = 0; j < w; j++) swap(A[c * w + j], A[p * w + j]), swap(Ai[c * w + j], Ai[p * w + j]);
        const double a = A[c * w + c], b = Ai[c * w + c], m = a * a + b * b, r = a / m, s = -b / m;
        for (int j = c; j < w; j++) { const double x = A[c * w + j], y = Ai[c * w + j]; A[c * w + j] = x * r - y * s; Ai[c * w + j] = x * s + y * r; }
        for (int i = 0; i < n; i++) if (i != c) { const double f = A[i * w + c], h = Ai[i * w + c]; for (int j = c; j < w; j++) { const double x = A[c * w + j], y = Ai[c * w + j]; A[i * w + j] -= f * x - h * y; Ai[i * w + j] -= f * y + h * x; } }
    }
}
// one step of Newton's method at B points; returns the largest step relative to max(1, largest unknown) of the point; Y (if given): the inverses, n x n x 2 x B.
// The points are taken in groups of 24, so that values and slopes stay in the cache of the processor; no number depends on the grouping.
static double step(const Prog& P, int B, vector<double>& X, const vector<double>& Q, Work& W, vector<double>* Y, bool move) {
    const int n = P.n, w = Y ? 2 * n : n + 1, S = 24; double worst = 0; static vector<double> A, Ai, x, q; A.resize(n * w); Ai.resize(n * w);
    for (int o = 0; o < B; o += S) {
        const int b = min(S, B - o); x.resize((size_t)2 * n * b); q.resize((size_t)3 * b);
        for (int j = 0; j < 2 * n; j++) for (int i = 0; i < b; i++) x[(size_t)j * b + i] = X[(size_t)j * B + o + i];
        for (int j = 0; j < 3; j++) for (int i = 0; i < b; i++) q[(size_t)j * b + i] = Q[(size_t)j * B + o + i];
        run(P, b, x.data(), q.data(), W);
        for (int i = 0; i < b; i++) {
            for (int r = 0; r < n; r++) {
                const double* f = &W.v[(size_t)P.at[P.out[r]] * 2 * b]; for (int j = 0; j < n; j++) { const bool e = W.has[(size_t)P.out[r] * n + j]; const double* d = &W.g[((size_t)P.at[P.out[r]] * n + j) * 2 * b]; A[r * w + j] = e ? d[i] : 0.0; Ai[r * w + j] = e ? d[b + i] : 0.0; }   // a slope that is zero is not written
                if (Y) for (int j = 0; j < n; j++) A[r * w + n + j] = r == j, Ai[r * w + n + j] = 0; else A[r * w + n] = f[i], Ai[r * w + n] = f[b + i];
            }
            solve(n, w, A.data(), Ai.data());
            if (Y) { for (int r = 0; r < n; r++) for (int j = 0; j < n; j++) (*Y)[((size_t)r * n + j) * 2 * B + o + i] = A[r * w + n + j], (*Y)[((size_t)r * n + j) * 2 * B + B + o + i] = Ai[r * w + n + j]; }
            else if (move) {
                double m = 0, s = 1; for (int j = 0; j < n; j++) { double &a = X[(size_t)j * 2 * B + o + i], &c = X[(size_t)j * 2 * B + B + o + i]; a -= A[j * w + n]; c -= Ai[j * w + n]; m = max(m, fabs(A[j * w + n]) + fabs(Ai[j * w + n])); s = max(s, max(fabs(a), fabs(c))); }
                worst = max(worst, m / s);
            }
        }
    }
    return worst;
}
static bool settle(const Prog& P, int B, vector<double>& X, const vector<double>& Q, Work& W, int most) {
    double last = 1e300; for (int it = 0; it < most; it++) { double d = step(P, B, X, Q, W, nullptr, true); if (!(d < 1e30)) return false; if (d < 1e-13) { step(P, B, X, Q, W, nullptr, true); return true; } last = d; } return last < 1e-6; }   // near a double root the steps stay above rounding; any fixed number of steps will do, the numbers only have to be the same everywhere
// The sums over the nodes run in the order of the matrix product that made the stored numbers first: blocks of 256 nodes (a remainder between 256 and 512 is halved, the first half
// rounded up to a multiple of 4), inside a block one exact fused multiply-add after the other (std::fma: the same value on every machine), then the blocks are added.  With another order the
// numbers are as good, but the differences that have to be stored are larger.
static vector<pair<int, int>> BL;
static int PIECE = 256;                    // length of the blocks; 256, 128 and 192 are those of three kinds of processors
static void blocks() { for (int a = 0; a < G;) { int m = G - a; if (m >= 2 * PIECE) m = PIECE; else if (m > PIECE) m = (m / 2 + 3) / 4 * 4; BL.push_back({a, a + m}); a += m; } }
static void fit(const vector<double>& M, int rows, const vector<double>& Z, int cols, string& out) {   // Z: cols x G
    const int R = 8; vector<double> T((size_t)rows * cols);
    vector<double> Mt((size_t)rows * G); for (int r = 0; r < rows; r++) for (int i = 0; i < G; i++) Mt[(size_t)i * rows + r] = M[(size_t)r * G + i];
    (void)R; vector<double> acc(rows);
    for (int c = 0; c < cols; c++) { const double* z = &Z[(size_t)c * G]; double* t = &T[(size_t)c * rows];
        for (size_t b = 0; b < BL.size(); b++) { fill(acc.begin(), acc.end(), 0.0);
            for (int i = BL[b].first; i < BL[b].second; i++) { const double x = z[i]; const double* m = &Mt[(size_t)i * rows]; for (int r = 0; r < rows; r++) acc[r] = std::fma(m[r], x, acc[r]); }
            for (int r = 0; r < rows; r++) t[r] = b ? t[r] + acc[r] : acc[r]; } }
    for (int c = 0; c < cols; c++) for (int r = 0; r < rows; r++) { i128 v = unit(T[(size_t)c * rows + r]); if (BIN) out.append((const char*)&v, 16); else put(out, v); }
}
// a whole file as text; numbers are taken from it one after the other
static bool whole(const char* name, string& s) { FILE* f = fopen(name, "rb"); if (!f) return false; char b[1 << 16]; size_t k; while ((k = fread(b, 1, sizeof b, f)) > 0) s.append(b, k); fclose(f); return true; }
static long long integer(const char*& p) { char* e; long long v = strtoll(p, &e, 10); if (e == p) exit(3); p = e; return v; }
static string TEXT; static map<string, size_t> AT;          // the programs, and where each begins: a program is read when it is asked for first
static bool programs(const char* file) {
    if (!whole(file, TEXT)) return false;
    for (size_t a = 0; a < TEXT.size();) { size_t e = TEXT.find('\n', a); if (e == string::npos) e = TEXT.size(); if (TEXT.compare(a, 2, "P ") == 0) { size_t q = TEXT.find(' ', a + 2); if (q > e) return false; AT[TEXT.substr(a + 2, q - a - 2)] = q; } a = e + 1; }
    return true;
}
static const Prog* program(const string& name) {
    auto it = PR.find(name); if (it != PR.end()) return &it->second; auto at = AT.find(name); if (at == AT.end()) return nullptr;
    Prog& P = PR[name]; const char* p = TEXT.c_str() + at->second; const long long cnt = integer(p); P.n = (int)integer(p); P.p.reserve(cnt);
    for (long long i = 0; i < cnt; i++) { while (isspace((unsigned char)*p)) p++; Ins t; t.o = *p++; t.x = integer(p); t.y = integer(p); t.z = (int)integer(p); P.p.push_back(t); }
    while (isspace((unsigned char)*p)) p++;
    if (*p++ != 'O') exit(3);
    for (int i = 0; i < P.n; i++) P.out.push_back((int)integer(p));
    P.share();
    return &P;
}
static void bad(const char* w) { if (BIN) { long long k = 0; fwrite(&k, 8, 1, stdout); } else printf("BAD %s\n", w); }
int main(int ac, char** av) {
    if (ac < 3) return 2; BIN = ac > 3 && !strcmp(av[3], "binary"); 
    if (!programs(av[1])) return 3;
    { string m; if (!whole(av[2], m)) return 3; const char* p = m.c_str(); nn = (int)integer(p); DC = (int)integer(p); DY = (int)integer(p); PIECE = (int)integer(p); auto rd = [&]() { char* e; double v = strtod(p, &e); if (e == p) exit(3); p = e; return v; };
    vector<double> gs(nn); for (auto& x : gs) x = rd(); G = nn * nn * nn; NC = (DC + 1) * (DC + 2) * (DC + 3) / 6; NY = (DY + 1) * (DY + 2) * (DY + 3) / 6; PC.resize((size_t)NC * G); PY.resize((size_t)NY * G); for (auto& x : PC) x = rd(); for (auto& x : PY) x = rd();
    for (int a = 0; a < nn; a++) for (int b = 0; b < nn; b++) for (int c = 0; c < nn; c++) { U.push_back(gs[a]); U.push_back(gs[b]); U.push_back(gs[c]); } }
    blocks();
    char* line = nullptr; size_t cap = 0; ssize_t len; Work W; string out;
    while ((len = getline(&line, &cap, stdin)) > 0) {
        char* s = strtok(line, " \n"); if (!s) continue; int steps = 4; if (char* a = strchr(s, '@')) { steps = atoi(a + 1); *a = 0; } const Prog* the = program(s); if (!the) { bad("no program"); fflush(stdout); continue; }
        const Prog& P = *the; const int N = P.n; double p0[3], h[3]; vector<double> r(2 * N); bool ok = true; auto nx = [&]() { char* q = strtok(nullptr, " \n"); if (!q) { ok = false; return 0.0; } return strtod(q, nullptr); };
        for (auto& x : p0) x = nx(); for (auto& x : h) x = nx(); for (auto& x : r) x = nx(); if (!ok) { bad("request"); fflush(stdout); continue; }
        vector<double> X(r), Q(p0, p0 + 3); if (!settle(P, 1, X, Q, W, 30)) { bad("centre"); fflush(stdout); continue; }
        vector<double> root(X), Z((size_t)2 * N * G), PM((size_t)3 * G); bool good = true;
        if (steps == 4) for (int st = 1; st <= 4 && good; st++) {          // out to the nodes in four steps, every node from the middle with its last value
            const double t = st / 4.0; for (int b = 0; b < 3; b++) for (int i = 0; i < G; i++) PM[(size_t)b * G + i] = st == 4 ? p0[b] + h[b] * U[3 * i + b] : p0[b] + h[b] * t * U[3 * i + b];
            if (st == 1) for (int j = 0; j < 2 * N; j++) for (int i = 0; i < G; i++) Z[(size_t)j * G + i] = root[j];
            good = settle(P, G, Z, PM, W, 12);
        } else {                                                           // name@K: in K steps, each begun on the line through the last two values (cells near a double root)
            vector<double> Z0(Z.size()), Z1; for (int j = 0; j < 2 * N; j++) for (int i = 0; i < G; i++) Z0[(size_t)j * G + i] = root[j];
            Z = Z0; for (int st = 1; st <= steps && good; st++) {
                const double t = (double)st / steps; for (int b = 0; b < 3; b++) for (int i = 0; i < G; i++) PM[(size_t)b * G + i] = st == steps ? p0[b] + h[b] * U[3 * i + b] : p0[b] + h[b] * t * U[3 * i + b];
                if (st > 1) { Z1 = Z; for (size_t i = 0; i < Z.size(); i++) Z[i] = 2.0 * Z1[i] - Z0[i]; Z0 = Z1; }
                good = settle(P, G, Z, PM, W, 12);
            }
        }
        if (!good) { bad("nodes"); fflush(stdout); continue; }
        vector<double> Y((size_t)2 * N * N * G); step(P, G, Z, PM, W, &Y, false); out.clear();
        fit(PC, NC, Z, 2 * N, out); fit(PY, NY, Y, 2 * N * N, out); if (!BIN) out.back() = '\n'; else { long long k = (long long)out.size(); fwrite(&k, 8, 1, stdout); } fwrite(out.data(), 1, out.size(), stdout); fflush(stdout);
    }
    return 0;
}

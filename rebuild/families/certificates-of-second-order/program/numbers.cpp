/* NOTICE.  This file was written for these certificates, but its rounding, its elimination with pivots, its quotients and powers of complex numbers follow, step by step, those of the free
   library mpmath 1.3.0 (https://mpmath.org; libmp/libmpf.py, libmp/libmpc.py, libmp/libelefun.py, matrices/linalg.py, matrices/matrices.py), so that the last digits are the same.
   Changed: C++ with the whole numbers of GMP in place of Python, and only what is needed here.  Its notice:

   Copyright (c) 2005-2021 Fredrik Johansson and mpmath contributors

   All rights reserved.

   Redistribution and use in source and binary forms, with or without
   modification, are permitted provided that the following conditions are met:

     a. Redistributions of source code must retain the above copyright notice,
        this list of conditions and the following disclaimer.
     b. Redistributions in binary form must reproduce the above copyright
        notice, this list of conditions and the following disclaimer in the
        documentation and/or other materials provided with the distribution.
     c. Neither the name of the copyright holder nor the names of its
        contributors may be used to endorse or promote products derived
        from this software without specific prior written permission.

   THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
   AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
   IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE
   ARE DISCLAIMED. IN NO EVENT SHALL THE REGENTS OR CONTRIBUTORS BE LIABLE FOR
   ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL
   DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR
   SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER
   CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT
   LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY
   OUT OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH
   DAMAGE. */
/* numbers.cpp: the whole numbers of the certificates.   g++ -O2 -o numbers numbers.cpp -lgmp   ;   numbers CHARTS < lines > numbers in hexadecimal digits

A line:   system way kinds  pc(3) h(3)  k start(2n)  radii(2n)      (whole numbers at the scale 2^80; start = real, then imaginary parts of the n unknowns, in units of 2^-k)
For each line the certificate is computed and packed into one natural number. How it is computed:
  1. Newton's method from the start to the root at the middle pc of the box (203 bits, until a step is below 10^-55, in the ways 2 and 3 below 10^-50);
  2. way 1: with d = h / 1024 the root is computed at the 26 points pc + g d, g over the 13 directions (1,0,0) .. (1,-1,-1) and their opposites (153 bits, from the first-order guess, until
     a step is below 10^-39), the inverse matrix of derivatives at the middle and at the six points on the axes;
     the terms of second order of the root are the least-squares fit to the even parts over the 13 directions, those of third order the fit to the odd parts without the linear term;
     way 2: the terms of second order are second differences with the step d = 10^-15 on and between the axes (203 bits, until a step is below 10^-55), those of third order are zero;
     way 3: the same with d = 10^-12, and the terms of third order come from the odd parts over the 13 directions of these points;
     in all three the inverse matrix gets its linear term as a central difference;
  3. everything is rounded to whole numbers at the scale 2^80. The radii are given.
The steps and their order are those of the first programs (Python with mpmath). Every sum, product, quotient and root is rounded once to the nearest number with 153 (inside linear systems 163, with
203 bits 213) bits, ties to even; the quotient of two complex numbers goes over sums cut off at ten bits more. So the last digits of the third-order terms of way 1, which hang on this rounding, repeat too. */
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <gmp.h>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <vector>
using namespace std;

static int P = 153;                                   /* bits of a result */
static int N = 7;                                     /* unknowns of the system */

struct R {                                            /* m 2^e */
    mpz_t m; long e;
    R() { mpz_init(m); e = 0; }
    R(const R &a) { mpz_init_set(m, a.m); e = a.e; }
    R(long v) { mpz_init_set_si(m, v); e = 0; }
    R &operator=(const R &a) { if (this != &a) { mpz_set(m, a.m); e = a.e; } return *this; }
    ~R() { mpz_clear(m); }
    int sgn() const { return mpz_sgn(m); }
};
static void odd(R &a) { if (!a.sgn()) { a.e = 0; return; } unsigned long z = mpz_scan1(a.m, 0); if (z) { mpz_tdiv_q_2exp(a.m, a.m, z); a.e += z; } }
static void nearest(R &a, int p)
{
    long n = (long)mpz_sizeinbase(a.m, 2) - p;
    if (!a.sgn()) { a.e = 0; return; }
    if (n <= 0) return;
    int s = a.sgn(); mpz_abs(a.m, a.m);
    bool half = mpz_tstbit(a.m, n - 1), more = half && (long)mpz_scan1(a.m, 0) < n - 1;
    mpz_tdiv_q_2exp(a.m, a.m, n); a.e += n;
    if (half && (more || mpz_odd_p(a.m))) mpz_add_ui(a.m, a.m, 1);
    if (s < 0) mpz_neg(a.m, a.m);
}
static void cut(R &a, int p)
{
    long n = (long)mpz_sizeinbase(a.m, 2) - p;
    if (!a.sgn()) { a.e = 0; return; }
    if (n > 0) { mpz_tdiv_q_2exp(a.m, a.m, n); a.e += n; }
}
static R t1, t2, t3, t4;
static void sum(R &r, const R &a, const R &b, int s)  /* r = a + s b, exact; r is neither a nor b */
{
    if (!a.sgn()) { mpz_set(r.m, b.m); r.e = b.e; if (s < 0) mpz_neg(r.m, r.m); return; }
    if (!b.sgn()) { mpz_set(r.m, a.m); r.e = a.e; return; }
    if (a.e >= b.e) { mpz_mul_2exp(r.m, a.m, a.e - b.e); r.e = b.e; if (s > 0) mpz_add(r.m, r.m, b.m); else mpz_sub(r.m, r.m, b.m); }
    else { mpz_mul_2exp(r.m, b.m, b.e - a.e); r.e = a.e; if (s < 0) mpz_neg(r.m, r.m); mpz_add(r.m, r.m, a.m); }
}
static void prod(R &r, const R &a, const R &b) { mpz_mul(r.m, a.m, b.m); r.e = a.e + b.e; }
static R quot(R a, const R &b, int p)                 /* a / b rounded once */
{
    R q; if (!b.sgn()) { fprintf(stderr, "division by zero\n"); exit(2); }
    if (!a.sgn()) return q;
    long x = p - (long)mpz_sizeinbase(a.m, 2) + (long)mpz_sizeinbase(b.m, 2) + 5; if (x < 5) x = 5;
    mpz_t r; mpz_init(r); mpz_mul_2exp(a.m, a.m, x); mpz_tdiv_qr(q.m, r, a.m, b.m); q.e = a.e - x - b.e;
    if (mpz_sgn(r)) { int s = mpz_sgn(a.m) * mpz_sgn(b.m); mpz_mul_2exp(q.m, q.m, 1); if (s > 0) mpz_add_ui(q.m, q.m, 1); else mpz_sub_ui(q.m, q.m, 1); q.e--; }
    mpz_clear(r); nearest(q, p); return q;
}
static R root(R a, int p)
{
    if (!a.sgn()) return a;
    odd(a); if (a.e & 1) { a.e--; mpz_mul_2exp(a.m, a.m, 1); }
    long s = 2 * p - (long)mpz_sizeinbase(a.m, 2) + 4; if (s < 4) s = 4;
    s += s & 1; mpz_mul_2exp(a.m, a.m, s); R q; mpz_t r; mpz_init(r); mpz_sqrtrem(q.m, r, a.m); q.e = (a.e - s) / 2;
    if (mpz_sgn(r)) { mpz_mul_2exp(q.m, q.m, 1); mpz_add_ui(q.m, q.m, 1); q.e--; }
    mpz_clear(r); nearest(q, p); return q;
}
static R power(R a, unsigned n, int p)                /* as mpmath: exact when the digits are few, else by squares cut off at some bits more */
{
    odd(a); long bc = mpz_sizeinbase(a.m, 2); R r;
    if (!a.sgn()) return r;
    if (n == 2 || bc == 1 || bc * (long)n < 1000) { mpz_pow_ui(r.m, a.m, n); r.e = a.e * (long)n; nearest(r, p); return r; }
    int b = 0; for (unsigned k = n; k; k >>= 1) b++;
    int w = p + 4 * b + 4, s = a.sgn() < 0 && (n & 1); mpz_abs(a.m, a.m); mpz_set_ui(r.m, 1);
    for (;;) {
        if (n & 1) { prod(t4, r, a); r = t4; cut(r, w); if (!--n) break; }
        prod(t4, a, a); a = t4; cut(a, w); n /= 2;
    }
    if (s) mpz_neg(r.m, r.m);
    nearest(r, p); return r;
}

struct C { R r, i; bool c; C() : c(false) {} };       /* c: a complex number also where the imaginary part is zero */
static void add(C &z, const C &a, const C &b, int s)  /* a + s b */
{
    sum(t1, a.r, b.r, s); nearest(t1, P); bool c = a.c || b.c;
    if (a.c && b.c) { sum(t2, a.i, b.i, s); nearest(t2, P); z.i = t2; }
    else if (a.c) z.i = a.i;                          /* a real second term leaves the imaginary part as it is */
    else if (b.c) { z.i = b.i; if (s < 0) { mpz_neg(z.i.m, z.i.m); nearest(z.i, P); } }
    z.r = t1; z.c = c;
}
static void mul(C &z, const C &a, const C &b)
{
    bool c = a.c || b.c;
    if (!c) { prod(t1, a.r, b.r); nearest(t1, P); z.r = t1; }
    else if (!a.c || !b.c) { const C &x = a.c ? a : b, &y = a.c ? b : a; prod(t1, x.r, y.r); prod(t2, x.i, y.r); nearest(t1, P); nearest(t2, P); z.r = t1; z.i = t2; }
    else {
        prod(t1, a.r, b.r); prod(t2, a.i, b.i); sum(t3, t1, t2, -1); nearest(t3, P);
        prod(t1, a.r, b.i); prod(t2, a.i, b.r); sum(t4, t1, t2, 1); nearest(t4, P); z.r = t3; z.i = t4;
    }
    z.c = c;
}
static C over(const C &a, const C &b)
{
    C z; z.c = a.c || b.c;
    if (!b.c) { z.r = quot(a.r, b.r, P); if (a.c) z.i = quot(a.i, b.r, P); return z; }
    R g; prod(t1, b.r, b.r); prod(t2, b.i, b.i); sum(g, t1, t2, 1); cut(g, P + 10);
    if (!a.c) { prod(t1, b.r, a.r); prod(t2, b.i, a.r); mpz_neg(t2.m, t2.m); z.r = quot(t1, g, P); z.i = quot(t2, g, P); return z; }
    R u, v; prod(t1, a.r, b.r); prod(t2, a.i, b.i); sum(u, t1, t2, 1); cut(u, P + 10); prod(t1, a.i, b.r); prod(t2, a.r, b.i); sum(v, t1, t2, -1); cut(v, P + 10);
    z.r = quot(u, g, P); z.i = quot(v, g, P); return z;
}
static C power(const C &a, unsigned n)
{
    C z; z.c = a.c;
    if (!a.c || !a.i.sgn()) { z.r = power(a.r, n, P); return z; }
    if (!a.r.sgn()) { R v = power(a.i, n, P); if (n % 4 >= 2) mpz_neg(v.m, v.m); (n & 1 ? z.i : z.r) = v; return z; }
    R x = a.r, y = a.i, p, q, u, v; long e = min(x.e, y.e); mpz_mul_2exp(x.m, x.m, x.e - e); mpz_mul_2exp(y.m, y.m, y.e - e); x.e = y.e = 0; p = x; q = y;
    for (unsigned k = 1; k < n; k++) { prod(t1, p, x); prod(t2, q, y); sum(u, t1, t2, -1); prod(t1, p, y); prod(t2, q, x); sum(v, t1, t2, 1); p = u; q = v; }
    p.e += e * (long)n; q.e += e * (long)n; nearest(p, P); nearest(q, P); z.r = p; z.i = q; return z;
}
static C minus_(const C &a) { C z = a; mpz_neg(z.r.m, z.r.m); mpz_neg(z.i.m, z.i.m); nearest(z.r, P); nearest(z.i, P); return z; }
static R size(const C &a)
{
    if (!a.c || !a.i.sgn() || !a.r.sgn()) { R r = !a.c || !a.i.sgn() ? a.r : a.i; mpz_abs(r.m, r.m); nearest(r, P); return r; }
    R h; prod(t1, a.r, a.r); prod(t2, a.i, a.i); sum(h, t1, t2, 1); cut(h, P + 4); return root(h, P);
}
static bool zero(const C &a) { return !a.r.sgn() && !a.i.sgn(); }
static bool less_(const R &a, const R &b) { sum(t1, a, b, -1); return t1.sgn() < 0; }
static double value(const R &a) { long x; double d = mpz_get_d_2exp(&x, a.m); return ldexp(d, (int)(x + a.e)); }

/* ---- matrices: an entry that is zero is a real zero ---- */
struct M {
    int n, k; vector<C> a;
    M(int n_ = 0, int k_ = 0) : n(n_), k(k_), a(n_ * k_) {}
    const C &operator()(int i, int j) const { return a[i * k + j]; }
    void set(int i, int j, const C &z) { a[i * k + j] = z; if (zero(z)) a[i * k + j].c = false; }
};
struct Bits { int old; Bits(int p) : old(P) { P = p; } ~Bits() { P = old; } };
static void rows(M &A, int i, int j) { if (i != j) for (int l = 0; l < A.k; l++) swap(A.a[i * A.k + l], A.a[j * A.k + l]); }
static vector<int> eliminate(M &A)
{
    int n = A.n; vector<int> p(n - 1); C z, w;
    for (int j = 0; j < n - 1; j++) {
        R best; p[j] = -1;
        for (int k = j; k < n; k++) {
            R s, x, u; for (int l = j; l < n; l++) { sum(u, s, size(A(k, l)), 1); s = u; }
            nearest(s, P); x = quot(R(1), s, P); prod(u, x, size(A(k, j))); nearest(u, P);
            if (less_(best, u)) { best = u; p[j] = k; }
        }
        if (p[j] < 0) { fprintf(stderr, "a matrix without inverse\n"); exit(2); }
        rows(A, j, p[j]);
        for (int i = j + 1; i < n; i++) {
            A.set(i, j, over(A(i, j), A(j, j)));
            for (int k = j + 1; k < n; k++) { mul(z, A(i, j), A(j, k)); add(w, A(i, k), z, -1); A.set(i, k, w); }
        }
    }
    return p;
}
static void solve(const M &A, const vector<int> &p, vector<C> &b, bool list)      /* list: the entries keep their kind (columns of the unit matrix) */
{
    int n = A.n; C z, w; auto put = [&](int i, const C &v) { b[i] = v; if (!list && zero(v)) b[i].c = false; };
    for (int k = 0; k < n - 1; k++) swap(b[k], b[p[k]]);
    for (int i = 1; i < n; i++) for (int j = 0; j < i; j++) { mul(z, A(i, j), b[j]); add(w, b[i], z, -1); put(i, w); }
    for (int i = n - 1; i >= 0; i--) { for (int j = i + 1; j < n; j++) { mul(z, A(i, j), b[j]); add(w, b[i], z, -1); put(i, w); } put(i, over(b[i], A(i, i))); }
}
static M inverse(M A)
{
    M X(A.n, A.n); Bits b(P + 10); vector<int> p = eliminate(A);
    for (int j = 0; j < A.n; j++) { vector<C> e(A.n); e[j].r = R(1); solve(A, p, e, true); for (int i = 0; i < A.n; i++) X.set(i, j, e[i]); }
    return X;
}
static C dot(const vector<const C *> &a, const vector<const C *> &b)              /* one rounding at the end */
{
    R x, y, u; bool c = false; C z;
    for (size_t k = 0; k < a.size(); k++) {
        prod(t1, a[k]->r, b[k]->r); sum(u, x, t1, 1); x = u;
        if (a[k]->c && b[k]->c) { prod(t1, a[k]->i, b[k]->i); sum(u, x, t1, -1); x = u; }
        if (b[k]->c) { prod(t1, a[k]->r, b[k]->i); sum(u, y, t1, 1); y = u; c = true; }
        if (a[k]->c) { prod(t1, a[k]->i, b[k]->r); sum(u, y, t1, 1); y = u; c = true; }
    }
    nearest(x, P); nearest(y, P); z.r = x; z.i = y; z.c = c; return z;
}

/* ---- a chart: its equations F, their derivatives J by the unknowns and D by the parameters as one list of operations ---- */
struct Op { char k; int a, b; };                      /* v variable a, n whole number a, q constant a (a 2^b in the list), c complex constant (a + b i) 2^-80, i the imaginary unit, * + - of a and b, ~ minus a, ^ a to the power b */
struct Chart { vector<Op> op; vector<R> q; vector<int> F, J, D; int n, nj; vector<C> v; };
static map<string, Chart> charts;
static Chart &chart(const string &dir, const string &name)
{
    auto it = charts.find(name); if (it != charts.end()) return it->second;
    Chart &c = charts[name]; ifstream f(dir + "/" + name + ".txt"); string w; if (!f) { fprintf(stderr, "no chart %s\n", name.c_str()); exit(2); }
    int n; f >> n >> c.n; N = c.n;
    for (int i = 0; i < n; i++) {
        f >> w; Op o{w[0], 0, 0};
        if (w[0] == 'q') { R x; f >> w >> x.e; mpz_set_str(x.m, w.c_str(), 10); o.a = c.q.size(); c.q.push_back(x); c.op.push_back(o); continue; }
        if (w[0] == 'c') { for (int *q : {&o.a, &o.b}) { R x; f >> w; mpz_set_str(x.m, w.c_str(), 10); x.e = -80; odd(x); *q = c.q.size(); c.q.push_back(x); } c.op.push_back(o); continue; }
        if (w[0] != 'i') f >> o.a;
        if (w[0] == '*' || w[0] == '+' || w[0] == '-' || w[0] == '^') f >> o.b;
        c.op.push_back(o);
    }
    auto get = [&](vector<int> &x, int m) { x.resize(m); for (int &q : x) f >> q; }; get(c.F, N); get(c.J, N * N); get(c.D, 3 * N); if (!f) { fprintf(stderr, "chart %s ends early\n", name.c_str()); exit(2); }
    int m = 0; for (int q : c.F) m = max(m, q + 1); for (int q : c.J) m = max(m, q + 1); c.nj = m; c.v.resize(n); return c;
}
static void evaluate(Chart &c, const vector<C> &x, bool all)                       /* x: three parameters, then the unknowns */
{
    int n = all ? (int)c.op.size() : c.nj;
    for (int i = 0; i < n; i++) {
        const Op &o = c.op[i]; C &z = c.v[i];
        switch (o.k) {
        case 'v': z = x[o.a]; break;
        case 'n': z.r = R(o.a); z.c = false; break;
        case 'q': z.r = c.q[o.a]; z.c = false; break;
        case 'i': z.r = R(0); z.i = R(1); z.c = true; break;
        case 'c': z.r = c.q[o.a]; z.i = c.q[o.b]; z.c = true; break;
        case '*': mul(z, c.v[o.a], c.v[o.b]); break;
        case '+': add(z, c.v[o.a], c.v[o.b], 1); break;
        case '-': add(z, c.v[o.a], c.v[o.b], -1); break;
        case '~': z = minus_(c.v[o.a]); break;
        case '^': z = power(c.v[o.a], o.b); break;
        }
    }
}
static M jacobian(Chart &c) { M A(N, N); for (int i = 0; i < N * N; i++) A.set(i / N, i % N, c.v[c.J[i]]); return A; }
static bool newton(Chart &c, const vector<R> &p, vector<C> &x, int digits)
{
    vector<C> w(3 + N); C z; double eps = pow(10., -digits);
    for (int t = 0; t < 3; t++) w[t].r = p[t];
    for (int it = 0; it < 40; it++) {
        for (int j = 0; j < N; j++) w[3 + j] = x[j];
        evaluate(c, w, false); M A = jacobian(c); vector<C> b(N);
        for (int i = 0; i < N; i++) { b[i] = c.v[c.F[i]]; if (zero(b[i])) b[i].c = false; }
        { Bits q(P + 10); vector<int> s = eliminate(A); solve(A, s, b, false); }
        double worst = 0; for (int j = 0; j < N; j++) { add(z, x[j], b[j], -1); x[j] = z; worst = max(worst, value(size(b[j])) / (value(size(x[j])) + eps)); }
        if (worst < eps) return true;
    }
    return false;
}

static const int G[13][3] = {{1, 0, 0}, {0, 1, 0}, {0, 0, 1}, {1, 1, 0}, {1, -1, 0}, {1, 0, 1}, {1, 0, -1}, {0, 1, 1}, {0, 1, -1}, {1, 1, 1}, {1, 1, -1}, {1, -1, 1}, {1, -1, -1}};
static const int E2[6][3] = {{2, 0, 0}, {1, 1, 0}, {1, 0, 1}, {0, 2, 0}, {0, 1, 1}, {0, 0, 2}};
static const int E3[10][3] = {{3, 0, 0}, {2, 1, 0}, {2, 0, 1}, {1, 2, 0}, {1, 1, 1}, {1, 0, 2}, {0, 3, 0}, {0, 2, 1}, {0, 1, 2}, {0, 0, 3}};
static int mono(const int *g, const int *m) { int r = 1; for (int t = 0; t < 3; t++) for (int k = 0; k < m[t]; k++) r *= g[t]; return r; }
static void fit(const int (*E)[3], int ne, const vector<vector<C>> &rhs, const vector<R> &d, vector<vector<C>> &out)     /* least squares over the 13 directions, then the units of d */
{
    M A(13, ne), B(ne, ne); for (int i = 0; i < 13; i++) for (int m = 0; m < ne; m++) { C z; z.r = R(mono(G[i], E[m])); A.set(i, m, z); }
    for (int a = 0; a < ne; a++) for (int b = 0; b < ne; b++) { long s = 0; for (int i = 0; i < 13; i++) s += (long)mono(G[i], E[a]) * mono(G[i], E[b]); C z; z.r = R(s); B.set(a, b, z); }
    vector<int> p; { Bits q(P + 10); p = eliminate(B); }
    out.assign(ne, vector<C>(N));
    for (int j = 0; j < N; j++) {
        vector<C> b(ne);
        for (int m = 0; m < ne; m++) { vector<const C *> u, v; for (int i = 0; i < 13; i++) { u.push_back(&A(i, m)); v.push_back(&rhs[i][j]); } b[m] = dot(u, v); if (zero(b[m])) b[m].c = false; }
        { Bits q(P + 10); solve(B, p, b, false); }
        for (int m = 0; m < ne; m++) { C s; s.r = R(1); for (int t = 0; t < 3; t++) { C w, dt; dt.r = d[t]; if (E[m][t]) w = power(dt, E[m][t]); else w.r = R(1); C z; mul(z, s, w); s = z; } out[m][j] = over(b[m], s); }
    }
}

/* ---- the terms of a certificate ---- */
struct Terms { M Y, V, Y1[3]; vector<vector<C>> X2, X3; };      /* the inverse matrix at the middle and its linear terms, the terms of first, second and third order of the root */
static void first_order(Chart &c, const vector<R> &p, const vector<C> &x, Terms &T)
{
    vector<C> y(3 + N); for (int i = 0; i < 3; i++) y[i].r = p[i];
    for (int j = 0; j < N; j++) y[3 + j] = x[j];
    evaluate(c, y, true); T.Y = inverse(jacobian(c)); T.V = M(N, 3);
    for (int i = 0; i < N; i++) for (int s = 0; s < 3; s++) { vector<const C *> a, b; for (int l = 0; l < N; l++) { a.push_back(&T.Y(i, l)); b.push_back(&c.v[c.D[l * 3 + s]]); } T.V.set(i, s, minus_(dot(a, b))); }
}
static bool moved(Chart &c, const vector<R> &p, const vector<C> &x, const M &V, const vector<R> &q, int digits, vector<C> &xp, M *Y)      /* the root at p + q, from the first-order guess, and the inverse there */
{
    vector<R> pp(3); C z, u; xp.assign(N, C());
    for (int i = 0; i < 3; i++) { sum(pp[i], p[i], q[i], 1); nearest(pp[i], P); odd(pp[i]); }
    for (int j = 0; j < N; j++) { C a; for (int i = 0; i < 3; i++) { C b; b.r = q[i]; mul(z, V(j, i), b); add(u, a, z, 1); a = u; } add(xp[j], x[j], a, 1); }
    if (!newton(c, pp, xp, digits)) return false;
    if (Y) { vector<C> r(3 + N); for (int i = 0; i < 3; i++) r[i].r = pp[i]; for (int j = 0; j < N; j++) r[3 + j] = xp[j]; evaluate(c, r, false); *Y = inverse(jacobian(c)); }
    return true;
}
static M difference(const M &Yp, const M &Ym, const R &d)       /* (Yp - Ym) / 2 d */
{
    M A(N, N); C dd, one; dd.r = d; dd.r.e++; one.r = R(-1);
    for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) { C a, b; mul(a, one, Ym(i, j)); if (zero(a)) a.c = false; add(b, Yp(i, j), a, 1); if (zero(b)) b.c = false; A.set(i, j, over(b, dd)); }
    return A;
}
static bool thirteen_directions(Chart &c, const vector<R> &p, const vector<R> &h, const vector<C> &x, Terms &T)
{
    vector<R> d = h; for (R &r : d) r.e -= 10;
    vector<vector<C>> plus(13), minus(13); C z, u;
    for (int g = 0; g < 13; g++) {
        M Yp, Ym;
        for (int s = 1; s >= -1; s -= 2) {
            vector<R> q(3); for (int i = 0; i < 3; i++) { prod(q[i], R(s * G[g][i]), d[i]); nearest(q[i], P); }
            if (!moved(c, p, x, T.V, q, 39, (s > 0 ? plus : minus)[g], g < 3 ? (s > 0 ? &Yp : &Ym) : nullptr)) return false;
        }
        if (g < 3) T.Y1[g] = difference(Yp, Ym, d[g]);
    }
    vector<vector<C>> ev(13, vector<C>(N)), od(13, vector<C>(N)); C two; two.r = R(2);
    for (int g = 0; g < 13; g++) for (int j = 0; j < N; j++) {
        add(z, plus[g][j], minus[g][j], 1); C b; mul(b, two, x[j]); add(u, z, b, -1); ev[g][j] = over(u, two);
        add(z, plus[g][j], minus[g][j], -1); C a = over(z, two), s; for (int i = 0; i < 3; i++) { C gi, di; gi.r = R(G[g][i]); di.r = d[i]; mul(z, T.V(j, i), gi); mul(b, z, di); add(u, s, b, 1); s = u; } add(od[g][j], a, s, -1);
    }
    fit(E2, 6, ev, d, T.X2); fit(E3, 10, od, d, T.X3); return true;
}
static bool small_steps(Chart &c, const vector<R> &p, const vector<C> &x, bool third, Terms &T)       /* step d = 10^-15, or 10^-12 with the terms of third order */
{
    const R d = quot(R(1), R(third ? 1000000000000L : 1000000000000000L), P); C z, u, w, two, four, dc, d2, d4, d3; two.r = R(2); four.r = R(4); dc.r = d;
    mul(z, two, dc); mul(d2, z, dc); mul(z, four, dc); mul(d4, z, dc); d3 = power(dc, 3);
    T.X2.assign(6, vector<C>(N)); T.X3.assign(10, vector<C>(N));
    map<vector<int>, vector<C>> root;
    auto at = [&](vector<int> e, M *Y) { vector<R> q(3); for (int t = 0; t < 3; t++) if (e[t]) { q[t] = d; if (e[t] < 0) mpz_neg(q[t].m, q[t].m); } return moved(c, p, x, T.V, q, 55, root[e], Y); };
    auto back = [](vector<int> e) { for (int &v : e) v = -v; return e; };
    auto odd_part = [&](const vector<int> &e, vector<C> &o) {                                                    /* ((x(e) - x(-e)) / 2 - d V e) / d^3 */
        const vector<C> &a = root[e], &b = root[back(e)]; o.assign(N, C());
        for (int j = 0; j < N; j++) { C s, g; for (int t = 0; t < 3; t++) { g.r = R(e[t]); mul(z, T.V(j, t), g); add(u, s, z, 1); s = u; } mul(w, dc, s); add(z, a[j], b[j], -1); u = over(z, two); add(z, u, w, -1); o[j] = over(z, d3); }
    };
    const int cube[3] = {0, 6, 9}, square[3] = {0, 3, 5};
    for (int t = 0; t < 3; t++) {
        vector<int> e(3); e[t] = 1; M Yp, Ym; if (!at(e, &Yp) || !at(back(e), &Ym)) return false;
        T.Y1[t] = difference(Yp, Ym, d); const vector<C> &a = root[e], &b = root[back(e)];
        for (int j = 0; j < N; j++) { mul(z, two, x[j]); add(u, a[j], z, -1); add(w, u, b[j], 1); T.X2[square[t]][j] = over(w, d2); }
        if (third) odd_part(e, T.X3[cube[t]]);
    }
    for (int s = 0; s < 3; s++) for (int t = s + 1; t < 3; t++) {
        vector<int> a(3), b(3); a[s] = a[t] = b[s] = 1; b[t] = -1; if (!at(a, nullptr) || !at(b, nullptr) || !at(back(b), nullptr) || !at(back(a), nullptr)) return false;
        const vector<C> &xa = root[a], &xb = root[b], &xc = root[back(b)], &xd = root[back(a)];
        for (int j = 0; j < N; j++) { add(z, xa[j], xb[j], -1); add(u, z, xc[j], -1); add(w, u, xd[j], 1); T.X2[s == 1 ? 4 : t][j] = over(w, d4); }
        if (!third) continue;
        vector<C> oa, ob; odd_part(a, oa); odd_part(b, ob); const int sst = s == 1 ? 7 : t, stt = s == 1 ? 8 : t == 1 ? 3 : 5;
        for (int j = 0; j < N; j++) { add(z, oa[j], ob[j], -1); u = over(z, two); add(T.X3[sst][j], u, T.X3[cube[t]][j], -1); add(z, oa[j], ob[j], 1); u = over(z, two); add(T.X3[stt][j], u, T.X3[cube[s]][j], -1); }
    }
    if (!third) return true;
    if (!at({1, 1, 1}, nullptr) || !at({-1, -1, -1}, nullptr)) return false;
    vector<C> o; odd_part({1, 1, 1}, o);
    for (int j = 0; j < N; j++) { C s; for (int m = 0; m < 10; m++) if (m != 4) { add(u, s, T.X3[m][j], 1); s = u; } add(T.X3[4][j], o[j], s, -1); }
    return true;
}

static void whole(mpz_t o, const R &a, int s)         /* the nearest whole number to s a 2^80, ties to even */
{
    long e = a.e + 80; if (e >= 0) mpz_mul_2exp(o, a.m, e);
    else {
        mpz_t t; mpz_init(t); mpz_abs(t, a.m); bool half = mpz_tstbit(t, -e - 1), more = half && (long)mpz_scan1(t, 0) < -e - 1; mpz_tdiv_q_2exp(o, t, -e);
        if (half && (more || mpz_odd_p(o))) mpz_add_ui(o, o, 1);
        if (a.sgn() < 0) mpz_neg(o, o);
        mpz_clear(t);
    }
    if (s < 0) mpz_neg(o, o);
}

int main(int argc, char **argv)
{
    if (argc < 2) return 2;
    string line; vector<mpz_t> v(9000); for (auto &x : v) mpz_init(x); mpz_t big, t; mpz_init(big); mpz_init(t);
    while (getline(cin, line)) {
        istringstream f(line); string name, w; int way; f >> name >> way; Chart &c = chart(argv[1], name); N = c.n; const int L = 7 + 42 * N + 16 * N * N; vector<R> p(3), h(3); vector<C> x(N); int k = 0; auto num = [&]() { f >> w; mpz_set_str(t, w.c_str(), 10); };
        num(); mpz_set(v[k++], t);
        for (int i = 0; i < 6; i++) { num(); mpz_set(v[k++], t); R &r = i < 3 ? p[i] : h[i - 3]; mpz_set(r.m, t); r.e = -80; odd(r); }
        num(); long unit = mpz_get_si(t);
        for (int i = 0; i < 2 * N; i++) { num(); C &z = x[i % N]; R &r = i < N ? z.r : z.i; mpz_set(r.m, t); r.e = -unit; odd(r); z.c = true; }
        P = 203; if (!newton(c, p, x, way == 1 ? 55 : 50)) { cout << "NO_ROOT\n"; continue; }
        if (argc > 2) { for (int i = 0; i < 2 * N; i++) { whole(t, i < N ? x[i].r : x[i - N].i, 1); char *q = mpz_get_str(nullptr, 10, t); cout << q << (i < 2 * N - 1 ? ' ' : '\n'); free(q); } continue; }      /* a second argument: only the root */
        if (way == 1) P = 153;
        Terms T; first_order(c, p, x, T);
        if (!(way == 1 ? thirteen_directions(c, p, h, x, T) : small_steps(c, p, x, way == 3, T))) { cout << "NO_ROOT\n"; continue; }
        for (int j = 0; j < N; j++) whole(v[k++], x[j].r, 1);
        for (int j = 0; j < N; j++) whole(v[k++], x[j].i, 1);
        for (int j = 0; j < 2 * N; j++) for (int s = 0; s < 3; s++) whole(v[k++], j < N ? T.V(j, s).r : T.V(j - N, s).i, 1);
        for (int j = 0; j < 2 * N; j++) { num(); mpz_set(v[k++], t); }
        auto real = [&](const M &A) { for (int a = 0; a < 2 * N; a++) for (int b = 0; b < 2 * N; b++) { const C &q = A(a % N, b % N); if ((a < N) == (b < N)) whole(v[k++], q.r, 1); else whole(v[k++], q.i, a < N ? -1 : 1); } };
        real(T.Y); for (int s = 0; s < 3; s++) real(T.Y1[s]);
        for (int a = 0; a < 2 * N; a++) { for (int m = 0; m < 6; m++) whole(v[k++], a < N ? T.X2[m][a].r : T.X2[m][a - N].i, 1); for (int m = 0; m < 10; m++) whole(v[k++], a < N ? T.X3[m][a].r : T.X3[m][a - N].i, 1); }
        size_t bits = 0; for (int i = 0; i < L; i++) if (mpz_sgn(v[i])) bits = max(bits, mpz_sizeinbase(v[i], 2));
        long W = max(96L, (long)((bits + 2 + 15) / 16 * 16)); mpz_set_ui(big, 0);
        for (int i = L - 1; i >= 0; i--) { mpz_mul_2exp(big, big, W); mpz_set_ui(t, 1); mpz_mul_2exp(t, t, W - 1); mpz_add(t, t, v[i]); mpz_add(big, big, t); }
        char *s = mpz_get_str(nullptr, 16, big); cout << W << ' ' << s << '\n'; cout.flush(); free(s);
    }
    return 0;
}

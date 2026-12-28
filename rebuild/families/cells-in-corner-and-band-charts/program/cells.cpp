// cells.cpp: the long numbers of certified cells, written small and written out again.
//
// A cell holds, for a box of three parameters, polynomials `cenSt` for the zero of a system with N complex unknowns and polynomials `ySt` for the inverse of its derivative.
// They are least-squares fits at Chebyshev nodes, computed once in double precision; the numbers are whole, in units of 2^-64.  This program computes the same fits anew from the
// box and a rough start for the zero, more exactly than double precision needs, and stores only the differences to the saved numbers.  All operations stand in a fixed order and
// are plain double operations (or sums of two doubles made of them), so every machine gives the same whole numbers.
//
//   cells dec SYSTEMS < TABLE > TEXTS      writes texts out.  TEXTS: for each text u32 length, name, u32 length, text (numbers with the lowest byte first)
//   cells enc SYSTEMS < TEXTS > TABLE      the way back, by which the tables were made: name, text without the long numbers, the packed cells (bytes of seven bits with the highest bit set),
//                                          and a sign: 1 = packed; 2 = packed, and numbers that repeat a row of a centre stand as %cell,row,monomials%; 3 = a text without cells that opens (`open ..`) a text
//                                          with cells before it in the table and writes rows of its centres once more, as they are (%cell,row,+%) or with the other sign (%cell,row,-%), beside further rows
//                                          (%number of fields%, their digits in the packed part); 0 = the text as it is.  Every text is opened again and compared
//   cells stat SYSTEMS < TEXTS             sizes, the form of the differences, and why a text stays as it is
// SYSTEMS: one system a line: name, number of unknowns, number of instructions, instructions, outputs (data/systems.txt; its form stands at the head of write_cells.py)
//
// Forms it reads: lists of long numbers (`nat_lit 0x..`, `0x..` or decimal) with fields of 72 to 104 bits for each monomial, lowest field first, 2 |v| + (1 if negative); the inverse also in the
// short form `unpY width bits shifts fields`; the box in `pcs`, in `D : Cell`, or as `cx` and `hx`; several boxes in one text as `c0 h0 cen0 y0`, `c1 h1 cen1 y1` ..; the system by a name behind `open`, or as NAME.body or NAME.prog2 behind the numbers.
//
// Compile:  g++ -O3 -march=native -ffp-contract=off -std=c++17 -o cells cells.cpp        (never with -ffast-math; -march changes the speed only)
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <memory>
#include <sstream>
#include <string>
#include <vector>
#if defined(__AVX512F__) || (defined(__AVX2__) && defined(__FMA__))
#include <immintrin.h>
#endif
using std::string;
using std::vector;
typedef double V __attribute__((vector_size(64)));  // eight nodes at a time
typedef __int128 i128;
typedef unsigned __int128 u128;
typedef uint64_t u64;
typedef uint32_t u32;
typedef uint8_t u8;

// ---------------------------------------------------------------- numbers: doubles and sums of two doubles, eight at a time
struct D { V h, l; };
static inline V all(double a) { return V{a, a, a, a, a, a, a, a}; }
static inline D two(V a, V b) { V s = a + b, t = s - a; return {s, (a - (s - t)) + (b - t)}; }
static inline D quick(V a, V b) { V s = a + b; return {s, b - (s - a)}; }
static inline V rest(V a, V b, V p) {  // a b - p without an error; both ways give the same bits
#if defined(__AVX512F__)
    return (V)_mm512_fmsub_pd((__m512d)a, (__m512d)b, (__m512d)p);
#elif defined(__AVX2__) && defined(__FMA__)
    V r;
    for (int k = 0; k < 8; k += 4) _mm256_storeu_pd((double*)&r + k, _mm256_fmsub_pd(_mm256_loadu_pd((double*)&a + k), _mm256_loadu_pd((double*)&b + k), _mm256_loadu_pd((double*)&p + k)));
    return r;
#else
    V c = 134217729.0 * a, ah = c - (c - a), al = a - ah, d = 134217729.0 * b, bh = d - (d - b), bl = b - bh;
    return ((ah * bh - p) + ah * bl + al * bh) + al * bl;
#endif
}
static inline D operator+(D a, D b) { D s = two(a.h, b.h), t = two(a.l, b.l); s.l += t.h; s = quick(s.h, s.l); s.l += t.l; return quick(s.h, s.l); }
static inline D operator-(D a) { return {-a.h, -a.l}; }
static inline D operator-(D a, D b) { return a + (-b); }
static inline D operator*(D a, D b) { V p = a.h * b.h; return quick(p, rest(a.h, b.h, p) + (a.h * b.l + a.l * b.h)); }
static inline D times(D a, V b) { V p = a.h * b; return quick(p, rest(a.h, b, p) + a.l * b); }
template <class T> struct C { T re, im; };
template <class T> static inline C<T> operator+(const C<T>& a, const C<T>& b) { return {a.re + b.re, a.im + b.im}; }
template <class T> static inline C<T> operator-(const C<T>& a, const C<T>& b) { return {a.re - b.re, a.im - b.im}; }
template <class T> static inline C<T> operator-(const C<T>& a) { return {-a.re, -a.im}; }
template <class T> static inline C<T> operator*(const C<T>& a, const C<T>& b) { return {a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re}; }
static inline V num(double a, V*) { return all(a); }
static inline D num(double a, D*) { return {all(a), all(0)}; }
static inline double biggest(V a) { double m = 0; for (int i = 0; i < 8; i++) { double t = std::fabs(a[i]); if (!(t <= m)) m = t; } return m; }  // a value that is no number comes through

// ---------------------------------------------------------------- the system of a chart: a straight-line program over N unknowns and three parameters
enum { CST, ADD, SUB, MUL, NEG, KMUL };
struct Ins { int op, a, b; double re, im; };
struct Chart {
    int N = 0;
    vector<Ins> p;                  // instruction i gives the value N + 3 + i
    vector<int> out;
    vector<vector<int>> col;        // for each value the unknowns it depends on
    vector<vector<std::pair<int, int>>> from;  // for each of them the place in the first and in the second operand, or -1
    vector<int> at;                 // where the derivatives of a value begin
    int ng = 0;
    void ready() {
        col.assign(N + 3, {});
        for (int i = 0; i < N; i++) col[i] = {i};
        from.assign(N + 3, {});
        for (auto& t : p) {
            vector<int> c;
            vector<std::pair<int, int>> f;
            static const vector<int> none;
            const vector<int>&x = t.op == CST ? none : col[t.a], &y = (t.op == ADD || t.op == SUB || t.op == MUL) ? col[t.b] : none;
            for (int j = 0; j < N; j++) {
                auto u = std::find(x.begin(), x.end(), j), v = std::find(y.begin(), y.end(), j);
                if (u == x.end() && v == y.end()) continue;
                c.push_back(j);
                f.push_back({u == x.end() ? -1 : int(u - x.begin()), v == y.end() ? -1 : int(v - y.begin())});
            }
            col.push_back(c);
            from.push_back(f);
        }
        for (auto& c : col) { at.push_back(ng); ng += c.size(); }
    }
};
// values and derivatives; v and g hold the unknowns and the parameters already
template <class T> static void run(const Chart& c, C<T>* v, C<T>* g, bool der) {
    const int n0 = c.N + 3;
    for (size_t i = 0; i < c.p.size(); i++) {
        const Ins& t = c.p[i];
        const int k = n0 + i;
        C<T>& r = v[k];
        switch (t.op) {
            case CST: r = {num(t.re, (T*)0), num(t.im, (T*)0)}; break;
            case ADD: r = v[t.a] + v[t.b]; break;
            case SUB: r = v[t.a] - v[t.b]; break;
            case MUL: r = v[t.a] * v[t.b]; break;
            case NEG: r = -v[t.a]; break;
            default: r = C<T>{num(t.re, (T*)0), num(t.im, (T*)0)} * v[t.a];
        }
        if (!der || t.op == CST) continue;
        C<T>*q = g + c.at[k], *x = g + c.at[t.a], *y = (t.op == ADD || t.op == SUB || t.op == MUL) ? g + c.at[t.b] : nullptr;
        for (auto& f : c.from[k]) {
            switch (t.op) {
                case ADD: *q = f.first < 0 ? y[f.second] : f.second < 0 ? x[f.first] : x[f.first] + y[f.second]; break;
                case SUB: *q = f.first < 0 ? -y[f.second] : f.second < 0 ? x[f.first] : x[f.first] - y[f.second]; break;
                case MUL: *q = f.first < 0 ? v[t.a] * y[f.second] : f.second < 0 ? x[f.first] * v[t.b] : x[f.first] * v[t.b] + v[t.a] * y[f.second]; break;
                case NEG: *q = -x[f.first]; break;
                default: *q = C<T>{num(t.re, (T*)0), num(t.im, (T*)0)} * x[f.first];
            }
            q++;
        }
    }
}

// ---------------------------------------------------------------- the fit for one order (DC, DY)
struct Order {
    int n, D;                       // nodes on an axis, total degree
    vector<double> B;               // B[k][i]: Chebyshev coefficient k out of the values at the nodes
    vector<double> X;               // the nodes
    vector<vector<double>> T;       // T[k][a]: coefficient of x^a in the k-th Chebyshev polynomial
    vector<std::array<int, 3>> mono;  // the monomials in the order of the texts
    vector<int> W;                  // 2 log2 of the length of the row of the fit that belongs to a monomial, rounded
};
static double cospi(int a, int b) {  // cos(pi a / b) for 0 <= a <= b, correct to the last digit but for rare cases: its own series, so that it does not depend on a library
    if (2 * a == b) return 0;
    if (2 * a > b) return -cospi(b - a, b);
    const long double pi = 3.14159265358979323846264338327950288L;
    double ph = 3.141592653589793116, pl = 1.2246467991473531772e-16;
    (void)pi;
    // x = pi a / b as a sum of two doubles
    D P = times(D{all(ph), all(pl)}, all(a));
    double q = P.h[0] / b;
    V bq = all(q) * all(b);
    D r = P - D{bq, rest(all(q), all(b), bq)};
    D x = quick(all(q), all(r.h[0] / b)), x2 = x * x, s = {all(1), all(0)}, t = s;
    for (int k = 1; k < 30; k++) {
        double m = -(2.0 * k - 1) * (2.0 * k);
        t = t * x2;
        double u = t.h[0] / m;
        V um = all(u) * all(m);
        D w = t - D{um, rest(all(u), all(m), um)};
        t = quick(all(u), all(w.h[0] / m));
        s = s + t;
    }
    return s.h[0];
}
static const Order& order(int n, int D) {
    static std::map<std::pair<int, int>, Order> M;
    auto k = std::make_pair(n, D);
    auto it = M.find(k);
    if (it != M.end()) return it->second;
    Order o;
    o.n = n; o.D = D;
    for (int i = 0; i < n; i++) o.X.push_back(cospi(2 * i + 1, 2 * n));
    for (int k_ = 0; k_ <= D; k_++) for (int i = 0; i < n; i++) {
        int a = (k_ * (2 * i + 1)) % (4 * n);
        if (a > 2 * n) a = 4 * n - a;
        o.B.push_back(cospi(a, 2 * n) * (k_ ? 2.0 : 1.0) / n);
    }
    o.T.assign(D + 1, vector<double>(D + 1, 0));
    o.T[0][0] = 1;
    if (D) o.T[1][1] = 1;
    for (int k_ = 2; k_ <= D; k_++) for (int a = 0; a <= k_; a++) o.T[k_][a] = (a ? 2 * o.T[k_ - 1][a - 1] : 0) - o.T[k_ - 2][a];
    for (int d = 0; d <= D; d++) for (int i = 0; i <= d; i++) for (int j = 0; j <= i; j++) o.mono.push_back({d - i, i - j, j});
    for (auto& m : o.mono) {
        double s = 0;
        for (int i = m[0]; i <= D; i++) for (int j = m[1]; i + j <= D; j++) for (int l = m[2]; i + j + l <= D; l++) {
            double t = o.T[i][m[0]] * o.T[j][m[1]] * o.T[l][m[2]];
            s += t * t * ((i ? 2.0 : 1.0) * (j ? 2.0 : 1.0) * (l ? 2.0 : 1.0) / (double(n) * n * n));
        }
        int w = 0;
        while (s >= std::ldexp(1.4142135623730951, w)) w++;
        while (s < std::ldexp(0.7071067811865476, w)) w--;
        o.W.push_back(w);
    }
    return M[k] = o;
}
// f: values at the n^3 nodes (first axis slowest); g: the coefficients of the monomials
static void fit(const Order& o, const double* f, double* g) {
    const int n = o.n, D = o.D, E = D + 1;
    static thread_local vector<double> a, b, c;
    a.assign(E * n * n, 0); b.assign(E * E * n, 0); c.assign(E * E * E, 0);
    for (int i = 0; i <= D; i++) for (int u = 0; u < n; u++) {
        const double q = o.B[i * n + u], *s = f + u * n * n;
        double* t = &a[i * n * n];
        for (int w = 0; w < n * n; w++) t[w] += q * s[w];
    }
    for (int i = 0; i <= D; i++) for (int j = 0; i + j <= D; j++) for (int v = 0; v < n; v++) {
        const double q = o.B[j * n + v], *s = &a[(i * n + v) * n];
        double* t = &b[(i * E + j) * n];
        for (int w = 0; w < n; w++) t[w] += q * s[w];
    }
    for (int i = 0; i <= D; i++) for (int j = 0; i + j <= D; j++) for (int l = 0; i + j + l <= D; l++) {
        double s = 0;
        for (int w = 0; w < n; w++) s += o.B[l * n + w] * b[(i * E + j) * n + w];
        c[(i * E + j) * E + l] = s;
    }
    for (int ax = 0; ax < 3; ax++) {  // Chebyshev polynomials to powers, one axis after the other, in place
        const int st = ax == 0 ? E * E : ax == 1 ? E : 1;
        for (int i = 0; i <= D; i++) for (int j = 0; i + j <= D; j++) {
            double* q = &c[ax == 0 ? i * E + j : ax == 1 ? i * E * E + j : (i * E + j) * E];
            for (int r = 0; i + j + r <= D; r++) {
                double s = 0;
                for (int l = r; i + j + l <= D; l += 2) s += o.T[l][r] * q[l * st];
                q[r * st] = s;
            }
        }
    }
    for (size_t m = 0; m < o.mono.size(); m++) g[m] = c[(o.mono[m][0] * E + o.mono[m][1]) * E + o.mono[m][2]];
}

// ---------------------------------------------------------------- zeros and inverse matrices at the nodes
struct Cell { double p0[3], H[3]; int DC, DY; vector<double> z; int wd = 96, w = 0; vector<int> sh; };   // z: rough start for the zero, real and imaginary parts; wd: bits of a field; w: 0, or bits of a short field of the inverse, sh: its shifts, one a row
struct Fit { vector<double> h, l; };                                // the numbers of centre and inverse, each a sum of two doubles
static thread_local string where;                                   // the step that did not end, for the statistics
struct Solver {
    double seen = 0;
    const Chart& c;
    int N;
    vector<C<V>> v, g, J, Y, A;
    vector<C<D>> vd, gd, R;
    vector<int> piv;
    Solver(const Chart& c_) : c(c_), N(c_.N) { int k = N + 3 + c.p.size(); v.resize(k); g.resize(c.ng); vd.resize(k); gd.resize(c.ng); J.resize(N * N); Y.resize(N * N); A.resize(2 * N * N); R.resize(N * N); }
    template <class T> void put(C<T>* a, C<T>* b, const C<T>* X, const V* P) {
        for (int i = 0; i < N; i++) { a[i] = X[i]; b[i] = {num(1, (T*)0), num(0, (T*)0)}; }
        for (int i = 0; i < 3; i++) { a[N + i].re = num(0, (T*)0); a[N + i].im = num(0, (T*)0); lane(a[N + i].re, P[i]); }
    }
    static void lane(V& a, V p) { a = p; }
    static void lane(D& a, V p) { a.h = p; }
    // the inverse of the derivative at eight points, rows exchanged in one order for all of them
    bool inverse() {
        const V zero = all(0);
        for (int i = 0; i < N; i++) for (int j = 0; j < 2 * N; j++) A[i * 2 * N + j] = j < N ? J[i * N + j] : C<V>{all(j - N == i), zero};
        const bool find = piv.empty();
        for (int k = 0; k < N; k++) {
            int r = k;
            if (find) {
                double b = -1;
                for (int i = k; i < N; i++) { double t = std::fabs(A[i * 2 * N + k].re[0]) + std::fabs(A[i * 2 * N + k].im[0]); if (t > b) { b = t; r = i; } }
                piv.push_back(r);
            } else r = piv[k];
            if (r != k) for (int j = 0; j < 2 * N; j++) std::swap(A[r * 2 * N + j], A[k * 2 * N + j]);
            C<V> q = A[k * 2 * N + k];
            V d = q.re * q.re + q.im * q.im;
            q = {q.re / d, -q.im / d};
            for (int j = k; j < 2 * N; j++) A[k * 2 * N + j] = A[k * 2 * N + j] * q;
            for (int i = 0; i < N; i++) if (i != k) {
                C<V> f = A[i * 2 * N + k];
                for (int j = k; j < 2 * N; j++) A[i * 2 * N + j] = A[i * 2 * N + j] - f * A[k * 2 * N + j];
            }
        }
        for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) Y[i * N + j] = A[i * 2 * N + N + j];
        return true;
    }
    void derivative() {
        for (auto& t : J) t = {all(0), all(0)};
        for (int i = 0; i < N; i++) { int o = c.out[i]; for (size_t k = 0; k < c.col[o].size(); k++) J[i * N + c.col[o][k]] = g[c.at[o] + k]; }
    }
    // Newton's method in double precision from X; false if it does not settle
    bool newton(C<V>* X, const V* P, int its, double tol) {
        double last = 1e300;
        for (int it = 0; it < its; it++) {
            put(v.data(), g.data(), X, P);
            run(c, v.data(), g.data(), true);
            derivative();
            inverse();
            double m = 0, big = 1;
            for (int i = 0; i < N; i++) {
                C<V> d = {all(0), all(0)};
                for (int j = 0; j < N; j++) d = d + Y[i * N + j] * v[c.out[j]];
                X[i] = X[i] - d;
                double a = std::max(biggest(d.re), biggest(d.im));
                if (!(a <= m)) m = a;
                big = std::max(big, std::max(biggest(X[i].re), biggest(X[i].im)));
            }
            seen = m / big;
            if (!(m < 1e30)) return false;
            if (m <= tol * big || (it > 2 && m <= 1e-6 * big && m > 0.3 * last)) return true;   // settled, or as near as double precision goes
            last = m;
        }
        return false;
    }
    // from a zero in double precision (with Y from its neighbourhood) to about thirty digits, and the inverse to more than twenty
    bool sharpen(C<V>* X, const V* P, C<D>* Z, C<D>* Q) {
        for (int i = 0; i < N; i++) Z[i] = {{X[i].re, all(0)}, {X[i].im, all(0)}};
        double last = 1e300;
        for (int it = 0;; it++) {
            put(vd.data(), gd.data(), Z, P);
            run(c, vd.data(), gd.data(), it > 0);
            double m = 0, big = 1;
            for (int i = 0; i < N; i++) {
                C<V> d = {all(0), all(0)};
                for (int j = 0; j < N; j++) { const C<D>& f = vd[c.out[j]]; d = d + Y[i * N + j] * C<V>{f.re.h, f.im.h}; }
                Z[i].re = Z[i].re - D{d.re, all(0)};
                Z[i].im = Z[i].im - D{d.im, all(0)};
                double a = std::max(biggest(d.re), biggest(d.im));
                if (!(a <= m)) m = a;
                big = std::max(big, std::max(biggest(Z[i].re.h), biggest(Z[i].im.h)));
            }
            seen = m;
            if (!(m < 1e-4 * big)) return false;
            if (it > 0 && (m < 1e-20 || (it > 3 && m < 1e-16 && m > 0.1 * last))) break;     // the derivatives of this round belong to a point that was right to more than twenty digits (or as near as it goes)
            if (it > 20) return false;
            if (it > 0 && m > 1e-4 * last) {    // too slow: a new inverse from the derivatives of this round
                for (auto& t : J) t = {all(0), all(0)};
                for (int i = 0; i < N; i++) { int o = c.out[i]; for (size_t k = 0; k < c.col[o].size(); k++) { const C<D>& t = gd[c.at[o] + k]; J[i * N + c.col[o][k]] = {t.re.h, t.im.h}; } }
                inverse();
            }
            last = m;
        }
        last = 1e300;
        for (int s = 0; s < 8; s++) {  // Y + Y (1 - J Y)
            double m = 0;
            for (int i = 0; i < N; i++) {
                const int o = c.out[i];
                for (int j = 0; j < N; j++) {
                    C<D> r = {{all(i == j), all(0)}, {all(0), all(0)}};
                    for (size_t k = 0; k < c.col[o].size(); k++) {
                        const C<D>& a = gd[c.at[o] + k];
                        const C<V>& y = Y[c.col[o][k] * N + j];
                        r.re = r.re - (times(a.re, y.re) - times(a.im, y.im));
                        r.im = r.im - (times(a.re, y.im) + times(a.im, y.re));
                    }
                    R[i * N + j] = r;
                    double b = std::max(biggest(r.re.h), biggest(r.im.h));
                    if (!(b <= m)) m = b;
                }
            }
            seen = m;
            if (!(m < 0.5 / N)) return false;
            const bool end = m < 1e-8 / N || (m < 1e-2 / N && m > 0.1 * last);   // small, or as small as it gets with Y in double precision
            last = m;
            for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) {
                C<V> d = {all(0), all(0)};
                for (int k = 0; k < N; k++) d = d + Y[i * N + k] * C<V>{R[k * N + j].re.h, R[k * N + j].im.h};
                Q[i * N + j] = {two(Y[i * N + j].re, d.re), two(Y[i * N + j].im, d.im)};
            }
            if (end) return true;
            for (int i = 0; i < N * N; i++) Y[i] = {Q[i].re.h, Q[i].im.h};
        }
        return false;
    }
};
static bool compute(const Chart& c, const Cell& e, Fit& r) {
    const int N = c.N, n = e.DC + 3, M = n * n * n;
    const Order &oc = order(n, e.DC), &oy = order(n, e.DY), &o2 = order(3, 2);
    static thread_local std::map<const Chart*, std::unique_ptr<Solver>> S;
    auto& sp = S[&c];
    if (!sp) sp.reset(new Solver(c));
    Solver& s = *sp;
    s.piv.clear();
    vector<C<V>> X(N);
    vector<C<D>> Z(N), Q(N * N), Zc(N), Qc(N * N);
    V P[3];
    for (int b = 0; b < 3; b++) P[b] = all(e.p0[b]);
    for (int i = 0; i < N; i++) X[i] = {all(e.z[2 * i]), all(e.z[2 * i + 1])};
    auto fail = [&](const char* w) { char b[80]; snprintf(b, sizeof b, "%s %.1e", w, s.seen); where = b; return false; };
    if (!s.newton(X.data(), P, 30, 1e-11)) return fail("centre");
    s.piv.clear();
    s.newton(X.data(), P, 1, 1);
    if (!s.sharpen(X.data(), P, Zc.data(), Qc.data())) return fail("centre, sharper");
    // 27 points of the box, then a polynomial of degree two as the start at the nodes
    vector<double> f27(2 * N * 27), q2(10);
    vector<vector<double>> K(2 * N, vector<double>(10));
    for (int b0 = 0; b0 < 27; b0 += 8) {
        double u[8][3];
        for (int k = 0; k < 8; k++) { int t = std::min(b0 + k, 26); u[k][0] = o2.X[t / 9]; u[k][1] = o2.X[t / 3 % 3]; u[k][2] = o2.X[t % 3]; }
        bool there = false;
        for (int n = 2; !there && n <= 128; n *= 4) {   // 2, 8, 32, 128 steps
            for (int i = 0; i < N; i++) X[i] = {all(Zc[i].re.h[0]), all(Zc[i].im.h[0])};
            there = true;
            for (int h = 1; h <= n && there; h++) {
                for (int b = 0; b < 3; b++) for (int k = 0; k < 8; k++) P[b][k] = e.p0[b] + e.H[b] * (double(h) / n) * u[k][b];
                there = s.newton(X.data(), P, 14, 1e-10);
            }
        }
        if (!there) return fail("27 points");
        for (int k = 0; k < 8 && b0 + k < 27; k++) for (int i = 0; i < N; i++) { f27[2 * i * 27 + b0 + k] = X[i].re[k]; f27[(2 * i + 1) * 27 + b0 + k] = X[i].im[k]; }
    }
    for (int i = 0; i < 2 * N; i++) fit(o2, &f27[i * 27], K[i].data());
    vector<double> F((2 * N + 2 * N * N) * size_t(M));
    for (int b0 = 0; b0 < M; b0 += 8) {
        V U[3];
        for (int k = 0; k < 8; k++) { int t = std::min(b0 + k, M - 1); U[0][k] = oc.X[t / (n * n)]; U[1][k] = oc.X[t / n % n]; U[2][k] = oc.X[t % n]; }
        for (int b = 0; b < 3; b++) P[b] = all(e.p0[b]) + all(e.H[b]) * U[b];
        for (int i = 0; i < N; i++) {
            V w[2];
            for (int a = 0; a < 2; a++) {
                const vector<double>& k = K[2 * i + a];     // 1, u, v, w, u u, u v, u w, v v, v w, w w
                w[a] = k[0] + U[0] * (k[1] + k[4] * U[0] + k[5] * U[1] + k[6] * U[2]) + U[1] * (k[2] + k[7] * U[1] + k[8] * U[2]) + U[2] * (k[3] + k[9] * U[2]);
            }
            X[i] = {w[0], w[1]};
        }
        if (!s.newton(X.data(), P, 14, 1e-9)) {     // no good start: from the centre in steps
            bool there = false;
            for (int n = 8; !there && n <= 128; n *= 4) {
                for (int i = 0; i < N; i++) X[i] = {all(Zc[i].re.h[0]), all(Zc[i].im.h[0])};
                there = true;
                for (int h = 1; h <= n && there; h++) {
                    for (int b = 0; b < 3; b++) P[b] = all(e.p0[b]) + all(e.H[b] * (double(h) / n)) * U[b];
                    there = s.newton(X.data(), P, 14, 1e-9);
                }
            }
            if (!there) return fail("nodes");
        }
        if (!s.sharpen(X.data(), P, Z.data(), Q.data())) return fail("nodes, sharper");
        const int m = std::min(8, M - b0);
        auto keep = [&](int q, const D& a, const D& b) { D t = a - D{all(b.h[0]), all(b.l[0])}; memcpy(&F[q * size_t(M) + b0], &t.h, m * sizeof(double)); };
        for (int i = 0; i < N; i++) { keep(2 * i, Z[i].re, Zc[i].re); keep(2 * i + 1, Z[i].im, Zc[i].im); }
        for (int i = 0; i < N * N; i++) { keep(2 * N + 2 * i, Q[i].re, Qc[i].re); keep(2 * N + 2 * i + 1, Q[i].im, Qc[i].im); }
    }
    const int nc = oc.mono.size(), ny = oy.mono.size();
    r.h.assign(2 * N * nc + 2 * N * N * ny, 0);
    r.l.assign(r.h.size(), 0);
    for (int q = 0; q < 2 * N + 2 * N * N; q++) {
        const bool cen = q < 2 * N;
        const size_t at = cen ? q * size_t(nc) : 2 * N * size_t(nc) + (q - 2 * N) * size_t(ny);
        fit(cen ? oc : oy, &F[q * size_t(M)], &r.h[at]);
        const C<D>& b = cen ? Zc[q / 2] : Qc[(q - 2 * N) / 2];
        const D& t = q % 2 ? b.im : b.re;
        D k = D{all(t.h[0]), all(t.l[0])} + D{all(r.h[at]), all(0)};
        r.h[at] = k.h[0];
        r.l[at] = k.l[0];
    }
    return true;
}

// ---------------------------------------------------------------- packing: a range coder with fixed tables
struct Out {
    vector<u8> b;
    u64 low = 0, range = ~0ull;
    void put(u32 cum, u32 freq, int bits) {
        u64 r = range >> bits, n = low + r * cum;
        if (n < low) { size_t i = b.size(); while (++b[--i] == 0) {} }
        low = n;
        range = r * freq;
        while (range < (1ull << 32)) { b.push_back(low >> 56); low <<= 8; range <<= 8; }
    }
    void raw(u64 v, int bits) { while (bits > 16) { bits -= 16; put(v >> bits & 65535, 1, 16); } if (bits) put(v & ((1u << bits) - 1), 1, bits); }
    void end() {  // as few bytes as the reader needs, who takes zeros behind the end
        u64 r = range - 1, t = low + r;
        for (int k = 56; k >= 0; k -= 8) {
            u64 m = k == 0 ? ~0ull : ~((1ull << k) - 1), x = t & m;
            bool over = t < low;
            if (over || x >= low) { if (over) { size_t i = b.size(); while (++b[--i] == 0) {} } for (int j = 56; j >= k; j -= 8) b.push_back(x >> j); break; }
        }
        while (!b.empty() && b.back() == 0) b.pop_back();
    }
};
struct In {
    const u8 *p, *e;
    u64 code = 0, range = ~0ull;
    In(const u8* a, const u8* z) : p(a), e(z) { for (int i = 0; i < 8; i++) next(); }
    void next() { code = code << 8 | (p < e ? *p : 0); p++; }
    u32 look(int bits) { u64 v = code / (range >> bits), m = (1ull << bits) - 1; return v < m ? v : m; }
    void take(u32 cum, u32 freq, int bits) { u64 r = range >> bits; code -= r * cum; range = r * freq; while (range < (1ull << 32)) { next(); range <<= 8; } }
    u64 raw(int bits) { u64 v = 0; while (bits > 16) { u32 t = look(16); take(t, 1, 16); v = v << 16 | t; bits -= 16; } if (bits) { u32 t = look(bits); take(t, 1, bits); v = v << bits | t; } return v; }
};
static double expneg(double x) {  // exp(-x), x >= 0, by its series: the same on every machine
    int k = 0;
    while (x > 0.25) { x *= 0.5; k++; }
    double s = 1, t = 1;
    for (int i = 1; i < 16; i++) { t *= -x / i; s += t; }
    while (k--) s *= s;
    return s;
}
// table for a size class t (spread 2^(t/2) in units of the last place) and the place f/16 of the computed number between two whole numbers; symbols -SY .. SY, 2 SY + 1 = something else
enum { SY = 31, NS = 2 * SY + 2, T0 = -9, T1 = 5, NF = 16 };
struct Tables {
    u32 cum[T1 - T0 + 1][NF][NS + 1];
    Tables() {
        for (int t = T0; t <= T1; t++) for (int f = 0; f < NF; f++) {
            double sg = std::ldexp(t & 1 ? 1.4142135623730951 : 1.0, (t - (t & 1)) / 2), w[NS], sum = 0;
            for (int k = 0; k < NS - 1; k++) {
                const int Q = 16;
                w[k] = 0;
                for (int q = 0; q < Q; q++) {
                    double x = ((k - SY) - 0.5 + (q + 0.5) / Q - (f + 0.5) / NF + 0.5) / sg, y = x * x * 0.5;   // the computed number is rounded down to the grid at f, symbol 0 = the nearest whole number to it
                    w[k] += (y < 700 ? 0.86 * expneg(y) : 0) + (y < 2000 ? 0.12 * 0.5 * expneg(y / 4) : 0) + 0.02 * 0.2 * expneg(y / 25 < 700 ? y / 25 : 700);
                }
                sum += w[k];
            }
            w[NS - 1] = 0;
            u32 a = 0, big = 0, fr[NS];
            for (int k = 0; k < NS; k++) { fr[k] = 1 + (u32)(w[k] / sum * (65536 - NS)); a += fr[k]; if (fr[k] > fr[big]) big = k; }
            fr[big] += 65536 - a;
            u32* c = cum[t - T0][f];
            c[0] = 0;
            for (int k = 0; k < NS; k++) c[k + 1] = c[k] + fr[k];
        }
    }
};
static const Tables& tables() { static const Tables t; return t; }
struct Grid { i128 base; int k, f; };       // what is known of a number before its difference is read: the nearest value on the grid 2^k, and the place between grid points
static Grid grid(double h, double l) {
    Grid g;
    int e = 0;
    std::frexp(h, &e);                       // 2^(e-1) <= |h| < 2^e
    g.k = h == 0 ? 0 : std::max(0, e - 1 + 12);
    i128 fine = (i128)std::nearbyint(std::ldexp(h, 68)) + (i128)std::nearbyint(std::ldexp(l, 68));  // in sixteenths of 2^-64
    i128 half = (i128)8 << g.k, u = fine + half;
    g.base = (u >> (g.k + 4)) << g.k;
    g.f = int(u >> g.k & 15);                // 0 .. 15: place of the number in the cell of its nearest grid point
    return g;
}
static Grid grid_at(double h, double l, int k) {   // the same for a number that was rounded to a multiple of 2^k
    Grid g;
    g.k = k;
    i128 fine = (i128)std::nearbyint(std::ldexp(h, 68)) + (i128)std::nearbyint(std::ldexp(l, 68)), u = fine + ((i128)8 << k);
    g.base = (u >> (k + 4)) << k;
    g.f = int(u >> k & 15);
    return g;
}
static Grid grid_of(const Cell& e, int y, double h, double l) { return y < 0 || !e.w ? grid(h, l) : grid_at(h, l, e.sh[y]); }   // y: row of the inverse, or -1
// the shift a row of the inverse gets when its largest number shall fit into w - 1 bits
static int shift_of(const Cell& e, const double* h, size_t m) {
    double b = 0;
    for (size_t i = 0; i < m; i++) b = std::max(b, std::fabs(h[i]));
    if (b == 0) return 0;
    int k = 0;
    std::frexp(b, &k);
    return std::max(0, k + 64 - (e.w - 1));
}
static void gamma_out(Out& o, u64 v) { int n = 0; while (v >> n) n++; o.raw(n, 7); if (n > 1) o.raw(v & ((1ull << (n - 1)) - 1), n - 1); }
static u64 gamma_in(In& r) { int n = r.raw(7); return n < 2 ? n : 1ull << (n - 1) | r.raw(n - 1); }
static void send(Out& o, const Grid& g, int size, i128 S) {
    const int t = size - 2 * g.k, j = t > T1 ? (t - T1 + 1) / 2 : 0, c = std::max<int>(T0, t - 2 * j);
    const i128 d = S - g.base;
    i128 q = d >> g.k, hi = j ? (q + ((i128)1 << (j - 1))) >> j : q;
    const bool plain = !(d & (((i128)1 << g.k) - 1)) && hi >= -SY && hi <= SY;
    const u32* m = tables().cum[c - T0][j ? 7 : g.f];
    const int s = plain ? int(hi) + SY : NS - 1;
    o.put(m[s], m[s + 1] - m[s], 16);
    if (plain) { if (j) o.raw(u64(q + ((i128)1 << (j - 1)) - (hi << j)), j); }
    else { o.raw(d < 0, 1); u128 a = d < 0 ? -d : d; gamma_out(o, u64(a >> 40)); o.raw(u64(a) & ((1ull << 40) - 1), 40); }
}
static i128 receive(In& r, const Grid& g, int size) {
    const int t = size - 2 * g.k, j = t > T1 ? (t - T1 + 1) / 2 : 0, c = std::max<int>(T0, t - 2 * j);
    const u32* m = tables().cum[c - T0][j ? 7 : g.f];
    const u32 v = r.look(16);
    int s = int(std::upper_bound(m, m + NS + 1, v) - m) - 1;
    r.take(m[s], m[s + 1] - m[s], 16);
    if (s < NS - 1) { i128 q = s - SY; if (j) q = (q << j) + (i128)r.raw(j) - ((i128)1 << (j - 1)); return g.base + (q << g.k); }
    bool neg = r.raw(1);
    u128 a = (u128)gamma_in(r) << 40;
    a |= r.raw(40);
    return neg ? g.base - (i128)a : g.base + (i128)a;
}

// ---------------------------------------------------------------- one cell: numbers <-> bytes
typedef vector<i128> Ints;
static const i128 MINUS0 = (i128)1 << 120;   // stands for a zero with the sign of a negative number
static double back(i128 v) { return std::ldexp((double)v, -64); }
static int rows(const Chart& c) { return 2 * c.N + 2 * c.N * c.N; }
struct Stat { long n = 0, zero = 0, cells = 0, failed = 0, bytes = 0, side = 0; double sum2 = 0, sum4 = 0; std::map<int, long> hist; };
// some texts give the box a little wider (2^-30 on every side) than the one of the fit: `slim` takes that off again
static const double WIDE = 1.0 / (1 << 30);
static Cell slim(Cell e, int w) { if (w) for (double& h : e.H) h -= WIDE; return e; }
// row q of the numbers: real or imaginary part of one entry of `cenSt` (first 2 N) or of `ySt`; given[q]: it stands in the text
static bool pack_cell(const Chart& c, Cell e, int wide, const Ints& S0, const vector<char>& given, vector<u8>& b, Stat* st) {
    vector<size_t> minus;
    Ints S1;
    for (size_t i = 0; i < S0.size(); i++) if (S0[i] == MINUS0) { if (minus.empty()) S1 = S0; minus.push_back(i); S1[i] = 0; }
    const Ints& S = minus.empty() ? S0 : S1;
    e = slim(e, wide);
    const int N = c.N;
    const Order &oc = order(e.DC + 3, e.DC), &oy = order(e.DC + 3, e.DY);
    const size_t nc = oc.mono.size(), ny = oy.mono.size();
    if (S.size() != 2 * N * nc + 2 * N * N * ny) return false;
    e.z.resize(2 * N);
    vector<float> z(2 * N);
    for (int i = 0; i < 2 * N; i++) e.z[i] = z[i] = (float)back(S[i * nc]);
    Fit r;
    b = {(u8)(wide | (e.w ? 4 : 0) | (minus.empty() ? 0 : 8)), (u8)e.DC, (u8)e.DY};
    if (compute(c, e, r)) b.insert(b.end(), (u8*)z.data(), (u8*)(z.data() + 2 * N));
    else {   // the start for the zero in double precision
        for (int i = 0; i < 2 * N; i++) e.z[i] = back(S[i * nc]);
        if (!compute(c, e, r)) return false;
        b[0] |= 2;
        b.insert(b.end(), (u8*)e.z.data(), (u8*)(e.z.data() + 2 * N));
    }
    Out o;
    int last = 24;
    if (e.w) {
        vector<int> d(2 * N * N);
        bool as = true;
        for (int y = 0; y < 2 * N * N; y++) { d[y] = e.sh[y] - shift_of(e, &r.h[2 * N * nc + y * ny], ny); if (d[y]) as = false; }
        o.raw(as ? 0 : 1, 1);
        if (!as) for (int x : d) { if (!x) o.raw(0, 1); else { o.raw(1, 1); o.raw((u32)(x + 128) & 255, 8); } }
    }
    for (int q = 0; q < rows(c); q++) {
        const bool cen = q < 2 * N;
        const Order& w = cen ? oc : oy;
        const size_t at = cen ? q * nc : 2 * N * nc + (q - 2 * N) * ny, m = w.mono.size();
        if (given[q]) continue;
        double s = 0;
        bool same = true;
        for (size_t i = 0; i < m; i++) {
            Grid g = grid_of(e, cen ? -1 : q - 2 * N, r.h[at + i], r.l[at + i]);
            if (S[at + i] != g.base) same = false;
            double d = (double)(S[at + i] - (i128)std::nearbyint(std::ldexp(r.h[at + i], 64)) - (i128)std::nearbyint(std::ldexp(r.l[at + i], 64)));
            s += std::ldexp(d * d, -w.W[i]);
        }
        s /= m;
        int size = 0;
        if (!same) { while (size < 62 && s >= std::ldexp(1.4142135623730951, size)) size++; size++; }   // 1 .. 63, spread 2^((size - 1) / 2)
        // the class: 0 = no difference at all; else the step from the last one
        if (size == 0) o.put(0, 1, 2);
        else { int d = size - last, z = d >= 0 ? 2 * d : -2 * d - 1; o.put(1, 3, 2); if (z < 7) o.raw(z, 3); else { o.raw(7, 3); o.raw(size, 6); } last = size; }
        if (size) for (size_t i = 0; i < m; i++) send(o, grid_of(e, cen ? -1 : q - 2 * N, r.h[at + i], r.l[at + i]), size - 1 + w.W[i], S[at + i]);
        if (st) {
            st->n += m;
            if (!size) st->zero += m;
            else for (size_t i = 0; i < m; i++) {
                double d = (double)(S[at + i] - (i128)std::nearbyint(std::ldexp(r.h[at + i], 64)) - (i128)std::nearbyint(std::ldexp(r.l[at + i], 64))), x = d / std::sqrt(std::ldexp(s, w.W[i]));
                st->sum2 += x * x; st->sum4 += x * x * x * x; st->hist[(int)std::floor(std::fabs(x) * 2)]++;
            }
        }
    }
    if (!minus.empty()) { gamma_out(o, minus.size()); for (size_t i : minus) o.raw(i, 24); }
    o.end();
    b.insert(b.end(), o.b.begin(), o.b.end());
    if (st) { st->cells++; st->bytes += b.size(); }
    return true;
}
static bool open_cell(const Chart& c, Cell& e, const u8* p, const u8* z, Ints& S, vector<char>& given) {
    const int N = c.N;
    if (z - p < 8 * N + 3) return false;
    const bool fine = p[0] & 2, minus = p[0] & 8;
    e = slim(e, p[0] & 1);
    e.DC = p[1]; e.DY = p[2];
    p += 3;
    const Order &oc = order(e.DC + 3, e.DC), &oy = order(e.DC + 3, e.DY);
    const size_t nc = oc.mono.size(), ny = oy.mono.size();
    e.z.resize(2 * N);
    if (z - p < (fine ? 16 : 8) * N) return false;
    for (int i = 0; i < 2 * N; i++) { if (fine) memcpy(&e.z[i], p + 8 * i, 8); else { float f; memcpy(&f, p + 4 * i, 4); e.z[i] = f; } }
    p += (fine ? 16 : 8) * N;
    Fit r;
    if (!compute(c, e, r)) return false;
    S.assign(2 * N * nc + 2 * N * N * ny, 0);
    if (given.empty()) given.assign(rows(c), 0);
    In o(p, z);
    int last = 24;
    if (e.w) {
        e.sh.assign(2 * N * N, 0);
        const bool as = !o.raw(1);
        for (int y = 0; y < 2 * N * N; y++) { e.sh[y] = shift_of(e, &r.h[2 * N * nc + y * ny], ny); if (!as && o.raw(1)) e.sh[y] += int(o.raw(8)) - 128; if (e.sh[y] < 0 || e.sh[y] > 100) return false; }
    }
    for (int q = 0; q < rows(c); q++) {
        const bool cen = q < 2 * N;
        const Order& w = cen ? oc : oy;
        const size_t at = cen ? q * nc : 2 * N * nc + (q - 2 * N) * ny, m = w.mono.size();
        if (given[q]) continue;
        int size = 0;
        u32 t = o.look(2);
        if (t == 0) o.take(0, 1, 2);
        else { o.take(1, 3, 2); int d = o.raw(3); if (d == 7) size = o.raw(6); else size = last + (d & 1 ? -(d + 1) / 2 : d / 2); last = size; }
        for (size_t i = 0; i < m; i++) { Grid g = grid_of(e, cen ? -1 : q - 2 * N, r.h[at + i], r.l[at + i]); S[at + i] = size ? receive(o, g, size - 1 + w.W[i]) : g.base; }
    }
    if (minus) for (u64 n = gamma_in(o); n--;) { const u64 i = o.raw(24); if (i >= S.size() || S[i]) return false; S[i] = MINUS0; }
    return true;
}

// ---------------------------------------------------------------- the texts
static void hex_fields(string& t, const i128* v, size_t n, int wd = 96, const char* before = "nat_lit 0x") {  // fields of wd bits, the lowest first: 2 |v| + (1 if negative)
    size_t i = n;
    while (i && v[i - 1] == 0) i--;
    if (!i) { t += before[0] == '0' ? "0x0" : "0"; return; }
    t += before;
    static const char* H = "0123456789abcdef";
    bool first = true;
    while (i--) {
        u128 f = v[i] == MINUS0 ? 1 : v[i] < 0 ? (u128)(-v[i]) << 1 | 1 : (u128)v[i] << 1;
        for (int k = wd - 4; k >= 0; k -= 4) { int d = int(f >> k & 15); if (first && !d) continue; first = false; t += H[d]; }
    }
}
static string cen_text(const Chart& c, const Ints& S, size_t nc) {
    string t = "[[(";
    for (int i = 0; i < c.N; i++) { if (i) t += ")],\n  [("; hex_fields(t, &S[2 * i * nc], nc); t += ", "; hex_fields(t, &S[(2 * i + 1) * nc], nc); }
    return t + ")]]";
}
static string y_text(const Chart& c, const Ints& S, size_t nc, size_t ny) {
    const int N = c.N;
    string t = "[[[(";
    for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) {
        if (j) t += ")], [("; else if (i) t += ")]],\n  [[(";
        const i128* p = &S[2 * N * nc + 2 * (size_t(i) * N + j) * ny];
        hex_fields(t, p, ny); t += ", "; hex_fields(t, p + ny, ny);
    }
    return t + ")]]]";
}
// one number of a list at p, as fields of 96 bits: `nat_lit 0x..` or a decimal number; kind 'x', 'd', or 's' = a short decimal number that stays in the text
static bool read_fields(const char*& p, const char* e, size_t n, i128* v, char& kind, int wd = 96) {
    static const string L = "nat_lit 0x";
    vector<u64> w;   // the number in pieces of 32 bits, the lowest first
    const bool bare0x = e - p > 2 && p[0] == '0' && p[1] == 'x';
    if (bare0x || (e - p > 10 && !L.compare(0, 10, p, 10))) {
        kind = bare0x ? 'h' : 'x';
        p += bare0x ? 2 : 10;
        const char* a = p;
        while (p < e && ((*p >= '0' && *p <= '9') || (*p >= 'a' && *p <= 'f'))) p++;
        if (p == a || (*a == '0' && !(bare0x && p == a + 1))) return false;
        for (const char* z = p; z > a;) { const char* b = z - a > 8 ? z - 8 : a; u64 f = 0; for (const char* q = b; q < z; q++) f = f << 4 | u64(*q <= '9' ? *q - '0' : *q - 'a' + 10); w.push_back(f); z = b; }
    } else {
        const char* a = p;
        while (p < e && *p >= '0' && *p <= '9') p++;
        if (p == a || (*a == '0' && p > a + 1)) return false;
        kind = p - a > 19 ? 'd' : 's';
        for (const char* q = a; q < p;) {
            u64 f = 0, m = 1;
            for (int k = 0; k < 9 && q < p; k++) { f = f * 10 + (*q++ - '0'); m *= 10; }
            for (u64& x : w) { f += x * m; x = f & 0xffffffffu; f >>= 32; }
            if (f) w.push_back(f);
        }
    }
    while (!w.empty() && !w.back()) w.pop_back();
    if (w.size() * 32 > wd * n + 31) return false;
    w.resize((wd * n + 31) / 32 + 4, 0);
    for (size_t i = 0; i < n; i++) {
        const size_t at = i * wd, k = at / 32, s = at % 32;
        u128 lo = (u128)w[k] | (u128)w[k + 1] << 32 | (u128)w[k + 2] << 64 | (u128)w[k + 3] << 96, f = lo >> s;     // wd + s <= 128 for every width in use
        if (wd < 128) f &= ((u128)1 << wd) - 1;
        i128 m = i128(f >> 1);
        v[i] = f & 1 ? -m : m;
        if (f == 1) v[i] = MINUS0;
    }
    for (size_t b = wd * n; b < w.size() * 32; b++) if (w[b / 32] >> (b % 32) & 1) return false;
    return true;
}
static void decimal(string& t, const i128* v, size_t n, int wd = 96) {
    vector<u64> w((wd * n + 31) / 32 + 4), d;
    for (size_t i = 0; i < n; i++) {
        u128 f = v[i] == MINUS0 ? 1 : v[i] < 0 ? (u128)(-v[i]) << 1 | 1 : (u128)v[i] << 1;
        const size_t at = i * wd, k = at / 32, s = at % 32;
        for (int j = 0; j < 5; j++) { const int from = 32 * j - int(s); const u64 x = from >= 128 ? 0 : from >= 0 ? u64(f >> from) & 0xffffffffu : u64(f << -from) & 0xffffffffu; if (x) w[k + j] |= x; }
    }
    while (true) {
        while (!w.empty() && !w.back()) w.pop_back();
        if (w.empty()) break;
        u64 r = 0;
        for (size_t i = w.size(); i--;) { r = r << 32 | w[i]; w[i] = r / 1000000000u; r %= 1000000000u; }
        d.push_back(r);
    }
    if (d.empty()) { t += "0"; return; }
    char b[16];
    for (size_t i = d.size(); i--;) { snprintf(b, sizeof b, i + 1 == d.size() ? "%llu" : "%09llu", (unsigned long long)d[i]); t += b; }
}
static int degree(const string& t, const char* a, const char* z) {  // the degree of a complete list of monomials in the usual order, or -1
    string s(a, z);
    for (int D = 0; D < 13; D++) {
        string w = "[";
        for (int d = 0; d <= D; d++) for (int i = 0; i <= d; i++) for (int j = 0; j <= i; j++) w += (w.size() > 1 ? ", (" : "(") + std::to_string(d - i) + ", " + std::to_string(i - j) + ", " + std::to_string(j) + ")";
        if (w + "]" == s) return D;
    }
    return -1;
}
static bool box(const char* a, const char* z, Cell& e) {  // the three lines `pcs`: centre and half width of every parameter
    string s(a, z);
    size_t p = 0;
    for (int b = 0; b < 3; b++) {
        e.p0[b] = 0; e.H[b] = 0;
        size_t q = b < 2 ? s.find("],", p) : s.size();
        if (q == string::npos) return false;
        while (true) {
            size_t k = s.find("((", p);
            if (k == string::npos || k >= q) break;
            int m[3], n = 0;
            if (sscanf(s.c_str() + k, "((%d, %d, %d), %n", m, m + 1, m + 2, &n) != 3 || !n) return false;
            k += n;
            if (s[k] != '(') return false;
            k++;
            const bool neg = s[k] == '-';
            if (neg) k++;
            const bool hex = !s.compare(k, 10, "nat_lit 0x");
            if (hex) k += 10;
            if (!(hex ? isxdigit((u8)s[k]) : isdigit((u8)s[k]))) return false;
            u128 v = 0;
            for (; isxdigit((u8)s[k]); k++) v = hex ? v << 4 | u128(s[k] <= '9' ? s[k] - '0' : s[k] - 'a' + 10) : v * 10 + (s[k] - '0');
            double x = back(neg ? -(i128)v : (i128)v);
            if (m[0] + m[1] + m[2] == 0) e.p0[b] = x;
            else if (m[0] + m[1] + m[2] == 1 && m[b] == 1) e.H[b] = x;
            else return false;
            p = k;
        }
        p = q + 2;
    }
    return true;
}
static string why;   // the reason why a text stays as it is
// the end of a list that begins at a: behind its last bracket
static size_t closing(const string& t, size_t a) {
    int d = 0;
    for (size_t p = a; p < t.size(); p++) {
        if (t[p] == '[') d++;
        else if (t[p] == ']' && --d == 0) return p + 1;
        else if (!d) return p == a && t[p] == '@' ? a + 1 : string::npos;
    }
    return string::npos;
}
// goes through a text: calls f(system, cell, begin and end of `cenSt`, begin and end of `ySt`) for every cell
// the degree of the centre out of the longest number of its list (fields of 96 bits), for texts that name the list of monomials instead of writing it
static int degree_by_size(const string& t, size_t a, size_t z, int wd = 96) {
    size_t big = 0;
    const size_t hx = wd / 4;
    for (size_t p = t.find("0x", a); p < z; p = t.find("0x", p + 2)) { size_t q = p + 2; while (q < z && isxdigit((u8)t[q])) q++; big = std::max(big, (q - p - 2 + hx - 1) / hx); }
    if (!big)   // decimal numbers: n digits need at most n log2(10) bits
        for (size_t p = a; p < z;) { if (!isdigit((u8)t[p])) { p++; continue; } size_t q = p; while (q < z && isdigit((u8)t[q])) q++; if (q - p > 19) big = std::max(big, size_t((double(q - p) * 3.321928094887363 + wd - 1) / wd)); p = q; }
    for (int D = 0; D < 13; D++) if (size_t((D + 1) * (D + 2) * (D + 3) / 6) >= big) return D;
    return -1;
}
// three whole numbers of a list behind `fun b => [`, in units of 2^-64
static bool three(const string& t, size_t& p, size_t e, double* x) {
    static const string F = "fun b => [";
    p = t.find(F, p);
    if (p == string::npos || p >= e) return false;
    p += F.size();
    for (int i = 0; i < 3; i++) {
        if (i) { if (t.compare(p, 2, ", ")) return false; p += 2; }
        const bool br = t[p] == '(';
        if (br) p++;
        const bool neg = t[p] == '-';
        if (neg) p++;
        if (!isdigit((u8)t[p])) return false;
        i128 v = 0;
        for (; isdigit((u8)t[p]); p++) v = v * 10 + (t[p] - '0');
        if (br && t[p++] != ')') return false;
        x[i] = back(neg ? -v : v);
    }
    return t[p] == ']';
}
static const Chart* find_system(const std::map<string, Chart>& M, const vector<string>& opened, const string& s) {
    auto it = M.find(s);
    for (size_t i = opened.size(); it == M.end() && i--;) it = M.find(opened[i] + "." + s);
    return it == M.end() ? nullptr : &it->second;
}
// box, width and system of a cell out of what stands between a and z: `def D : Cell := <K, width, .., .., fun b => [centre].., fun b => [half widths].., ..>`,
// `rowRinF K K n n width`, `rowChk NAME.body`, `NAME.prog2`.  false: nothing that can be used
static bool around(const string& t, size_t a, size_t z, const std::map<string, Chart>& M, const vector<string>& opened, Cell& e, const Chart*& c, bool& have) {
    static const string DD = " : Cell := ", RR = "rowRinF ";
    size_t p = t.find(DD, a);
    if (p < z) {
        size_t q = std::min(z, t.find('\n', p)), k = t.find(", ", p);
        if (k < q && isdigit((u8)t[k + 2])) e.wd = atoi(t.c_str() + k + 2);
        const size_t n = t.find(", ", k + 2);
        if (n < q && !t.compare(n, 4, ", ts") && isdigit((u8)t[n + 4])) e.DC = atoi(t.c_str() + n + 4);
        if (!have) { if (!three(t, p, q, e.p0) || !three(t, p, q, e.H)) return false; have = true; }
    }
    p = t.find(RR, a);
    if (p < z) { size_t k = p + RR.size(); for (int i = 0; i < 4 && k < z; i++) k = t.find(' ', k) + 1; if (k < z && isdigit((u8)t[k])) e.wd = atoi(t.c_str() + k); }
    p = t.find("rowChk", a);
    size_t q = t.find(".prog2", a);
    string s;
    if (p < z) for (int i = 0; i < 4; i++) {   // the first word behind it that ends with .body
        p = t.find_first_of(" \n", p);
        if (p >= z || t[p] == '\n') break;
        const size_t m = t.find_first_of(" \n", ++p);
        const string x = t.substr(p, m - p);
        if (x.size() > 5 && !x.compare(x.size() - 5, 5, ".body")) { s = x.substr(0, x.size() - 5); break; }
    }
    if (!s.empty()) if (const Chart* x = find_system(M, opened, s)) { c = x; return true; }
    if (q < z) { size_t b = t.find_last_of(" (\n", q) + 1; s = t.substr(b, q - b); if (const Chart* x = find_system(M, opened, s)) { c = x; return true; } }
    if (!s.empty()) { where = s; c = nullptr; }
    return true;
}
// a number behind `unpY width bits `: shifts of eight bits each, then short fields of w bits, both as 0x..
static bool hex_number(const string& t, size_t& p, vector<u64>& w) {
    if (t.compare(p, 2, "0x")) return false;
    p += 2;
    const size_t a = p;
    while (p < t.size() && ((t[p] >= '0' && t[p] <= '9') || (t[p] >= 'a' && t[p] <= 'f'))) p++;
    if (p == a || t[a] == '0') return false;
    w.assign((p - a + 15) / 16 + 1, 0);
    for (size_t i = 0; i < p - a; i++) { const char ch = t[p - 1 - i]; w[i / 16] |= u64(ch <= '9' ? ch - '0' : ch - 'a' + 10) << (4 * (i % 16)); }
    return true;
}
static u64 bits_at(const vector<u64>& w, size_t at, int n) { const size_t k = at / 64, s = at % 64; u64 v = k < w.size() ? w[k] >> s : 0; if (s && k + 1 < w.size()) v |= w[k + 1] << (64 - s); return v & ((1ull << n) - 1); }
static void put_bits(vector<u64>& w, size_t at, u64 v) { const size_t k = at / 64, s = at % 64; if (k + 2 > w.size()) w.resize(k + 2, 0); w[k] |= v << s; if (s) w[k + 1] |= v >> (64 - s); }
static void hex_out(string& t, const vector<u64>& w) {
    static const char* H = "0123456789abcdef";
    size_t i = w.size() * 16;
    while (i && !(w[(i - 1) / 16] >> (4 * ((i - 1) % 16)) & 15)) i--;
    t += "0x";
    if (!i) t += '0';
    while (i--) t += H[w[i / 16] >> (4 * (i % 16)) & 15];
}
template <class F> static bool walk(const string& t, const std::map<string, Chart>& M, bool packed, F f) {
    const Chart* c = nullptr;
    Cell e;
    e.DC = e.DY = -1;
    bool have = false;
    int half = 0;
    size_t ca = 0, cz = 0;
    vector<string> opened;
    static const string ND = "noncomputable def ", DF = "def ", OP = "open ";
    for (size_t p = 0; p < t.size();) {
        size_t q = t.find('\n', p);
        if (q == string::npos) q = t.size();
        if (!t.compare(p, OP.size(), OP)) {   // the system is the one of the names behind `open` that stands in the list
            for (size_t k = p + 5, m; k < q; k = m + 1) { m = std::min(q, t.find(' ', k)); const string s = t.substr(k, m - k); auto it = M.find(s); if (it != M.end()) c = &it->second; if (std::find(opened.begin(), opened.end(), s) == opened.end()) opened.push_back(s); }
        } else if (!t.compare(p, 10, "namespace ")) {   // what a namespace and those around it hold needs no longer name
            for (size_t k = q; k > p + 10; k = t.rfind('.', k - 1)) { if (k == string::npos || k <= p + 10) break; const string s = t.substr(p + 10, k - p - 10); if (std::find(opened.begin(), opened.end(), s) == opened.end()) opened.push_back(s); }
        } else if (!t.compare(p, ND.size(), ND) || !t.compare(p, DF.size(), DF)) {
            size_t k = p + (t[p] == 'd' ? DF.size() : ND.size()), s = t.find(' ', k), a = t.find(" := ", k);
            string w = t.substr(k, s - k);
            if (w.size() > 1 && isdigit((u8)w.back())) {   // c0 h0 cen0 y0, c1 h1 cen1 y1 ..: several boxes in one text
                size_t d = w.size();
                while (d && isdigit((u8)w[d - 1])) d--;
                const string b = w.substr(0, d);
                if (b == "c" || b == "h") w = b + "x"; else if (b == "cen") w = "cenSt"; else if (b == "y") w = "ySt";
            }
            if ((w == "cx" || w == "hx") && a != string::npos && a + 5 < q && t[a + 4] == '(') {   // centre and half widths of the box
                size_t k = a + 5;
                bool good = true;
                for (int i = 0; i < 3 && good; i++) {
                    const bool neg = t[k] == '-';
                    if (neg) k++;
                    if (!isdigit((u8)t[k])) { good = false; break; }
                    i128 v = 0;
                    for (; isdigit((u8)t[k]); k++) v = v * 10 + (t[k] - '0');
                    (w == "cx" ? e.p0 : e.H)[i] = back(neg ? -v : v);
                    good = !t.compare(k, i < 2 ? 2 : 1, i < 2 ? ", " : ")");
                    k += 2;
                }
                half = good ? half | (w == "cx" ? 1 : 2) : 0;
                if (half == 3) { have = true; half = 0; }
            }
            const bool list = w == "ts6" || w == "tsY" || w == "pcs" || w == "cenSt" || w == "ySt";
            if (list && a != string::npos && a < q) {
                a += 4;
                size_t z = closing(t, a);
                const bool shorty = w == "ySt" && !t.compare(a, 5, "unpY ");
                if (shorty) z = q;
                if (z == string::npos) {
                    if (w != "ts6" && w != "tsY") { why = "the end of " + w; return false; }
                    (w == "ts6" ? e.DC : e.DY) = -1;   // only named
                    p = q + 1;
                    continue;
                }
                const char* B = t.data();
                if (w == "ts6") e.DC = degree(t, B + a, B + z);
                else if (w == "tsY") e.DY = degree(t, B + a, B + z);
                else if (w == "pcs") { have = box(B + a, B + z, e); if (!have) why = "box"; }
                else if (w == "cenSt") { ca = a; cz = z; }
                else {
                    static const string CC = "def cen";
                    const int d0 = e.DC, y0 = e.DY;
                    e.wd = 96;
                    e.w = 0;
                    if (!around(t, z, std::min(t.size(), t.find(CC, z)), M, opened, e, c, have)) { why = "box behind the numbers"; return false; }
                    if (shorty) { int u = 0, v = 0; if (sscanf(t.c_str() + a, "unpY %d %d ", &u, &v) != 2 || v < 2 || v > 48 || u != e.wd) { why = "form of the short fields"; return false; } e.w = v; e.DY = 3; }
                    if (e.wd < 64 || e.wd > 104 || e.wd % 8) { why = "width of the fields"; return false; }
                    if (!packed && cz && e.DC < 0) e.DC = degree_by_size(t, ca, cz, e.wd);   // packed: the degrees stand with the packed cell
                    if (!packed && e.DY < 0) e.DY = degree_by_size(t, a, z, e.wd);
                    if (!c || !have || !cz || (!packed && (e.DC < 0 || e.DY < 0 || e.DY > e.DC))) { why = !c ? "system not in the list: " + where : !have ? "box" : !cz ? "no centre" : "order"; return false; }
                    if (!f(*c, e, ca, cz, a, z)) return false;
                    cz = 0;
                    have = false;
                    e.DC = d0;
                    e.DY = y0;
                }
                q = std::max(q, z);
                if (t[q] != '\n') q = t.find('\n', q);
                if (q == string::npos) q = t.size();
            }
        }
        p = q + 1;
    }
    return cz == 0;
}
// the numbers of a list of pairs, in their order; what stands between them goes to `bare`, with @ for a long number written as `nat_lit 0x..`, $ for `0x..`, # for a long decimal number
static bool numbers(const string& t, size_t a, size_t z, size_t rows, size_t n, i128* v, char* given, string& bare, int wd) {
    const char *p = t.data() + a, *e = t.data() + z;
    size_t q = 0;
    while (p < e) {
        if ((*p >= '0' && *p <= '9') || (*p == 'n' && e - p > 10 && !memcmp(p, "nat_lit 0x", 10))) {
            if (q == rows) return false;
            char k;
            const char* b = p;
            if (!read_fields(p, e, n, v + q * n, k, wd)) return false;
            given[q++] = k == 's';
            if (k == 's') bare.append(b, p - b); else bare += k == 'x' ? '@' : k == 'h' ? '$' : '#';
        } else if (*p == '@' || *p == '#' || *p == '$') return false;
        else bare += *p++;
    }
    return q == rows;
}
struct Again {   // the rows of the centres of a text, for numbers that repeat them
    vector<Ints> rows;      // one a cell: 2 N rows of nc numbers
    vector<int> nc, wd;
    static string number(const i128* v, size_t m, int wd, char kind) { string s; if (kind == 'd') decimal(s, v, m, wd); else hex_fields(s, v, m, wd, kind == 'h' ? "0x" : "nat_lit 0x"); return s; }
    void add(const Ints& S, int N, size_t n, int w) { rows.push_back(Ints(S.begin(), S.begin() + 2 * N * n)); nc.push_back(n); wd.push_back(w); }
    // the long decimal numbers of t that are such rows are written as references; false: nothing found, or the sign % stands in the text already
    bool shorten(string& t) const {
        if (t.find('%') != string::npos) return false;
        std::map<string, string> M;
        string o;
        size_t p = 0;
        bool found = false;
        auto isd = [](char c) { return c >= '0' && c <= '9'; };
        while (p < t.size()) {
            size_t q = p;
            while (q < t.size() && !isd(t[q])) q++;
            o.append(t, p, q - p);
            p = q;
            while (q < t.size() && isd(t[q])) q++;
            if (q - p >= 60 && (q == t.size() || !isalpha((u8)t[q])) && (p == 0 || (!isalpha((u8)t[p - 1]) && t[p - 1] != '_'))) {
                if (M.empty()) for (size_t k = 0; k < rows.size(); k++) for (size_t i = 0; i * nc[k] < rows[k].size(); i++) for (int D = 1; D < 13; D++) {
                    const size_t m = (D + 1) * (D + 2) * (D + 3) / 6;
                    if (m > size_t(nc[k])) break;
                    const string s = number(&rows[k][i * nc[k]], m, wd[k], 'd');
                    if (s.size() >= 60) M.emplace(s, "%" + std::to_string(k) + "," + std::to_string(i) + "," + std::to_string(m) + "%");
                }
                auto it = M.find(t.substr(p, q - p));
                if (it != M.end()) { o += it->second; found = true; p = q; continue; }
            }
            o.append(t, p, q - p);
            p = q;
        }
        if (found) t = o;
        return found;
    }
    bool widen(string& t) const {
        string o;
        size_t p = 0;
        while (true) {
            size_t q = t.find('%', p);
            if (q == string::npos) break;
            o.append(t, p, q - p);
            int k = 0, i = 0, m = 0, n = 0;
            if (sscanf(t.c_str() + q, "%%%d,%d,%d%%%n", &k, &i, &m, &n) != 3 || !n || k < 0 || size_t(k) >= rows.size() || i < 0 || m < 1 || m > nc[k] || size_t(i) * nc[k] >= rows[k].size()) return false;
            o += number(&rows[k][size_t(i) * nc[k]], m, wd[k], 'd');
            p = q + n;
        }
        o.append(t, p, string::npos);
        t = o;
        return true;
    }
};
static void put32(string& o, u32 n) { o.append((char*)&n, 4); }
struct Before {   // the centres of the last texts with cells, for texts that open them and write their rows once more (with the other sign too), beside further rows
    std::vector<std::pair<string, Again>> last;
    void add(const string& name, const Again& a) { if (last.size() == 6) last.erase(last.begin()); last.push_back({name, a}); }
    const Again* find(const string& t) const {   // the one that a line `open ..` of t names
        for (size_t p = 0; p < t.size();) {
            size_t q = std::min(t.size(), t.find('\n', p));
            if (!t.compare(p, 5, "open ")) for (size_t k = p + 5, m; k < q; k = m + 1) { m = std::min(q, t.find(' ', k)); for (size_t i = last.size(); i--;) if (!t.compare(k, m - k, last[i].first)) return &last[i].second; }
            p = q + 1;
        }
        return nullptr;
    }
    // a further row: every number as its length in binary digits, its sign, and what stands behind its first digit (at most 53 digits if the rest are zeros)
    static void row(Out& o, const i128* v, size_t n) {
        for (size_t i = 0; i < n; i++) {
            const bool neg = v[i] == MINUS0 || v[i] < 0;
            u128 a = v[i] == MINUS0 ? 0 : v[i] < 0 ? (u128)-v[i] : (u128)v[i];
            int L = 0;
            while (L < 120 && a >> L) L++;
            o.raw(L, 7); o.raw(neg, 1);
            if (L < 2) continue;
            int k = L - 1;
            a &= ((u128)1 << k) - 1;
            if (L > 53) { const bool z = !(a & (((u128)1 << (L - 53)) - 1)); o.raw(z, 1); if (z) { a >>= L - 53; k = 52; } }
            if (k > 60) { o.raw(u64(a >> 60), k - 60); k = 60; a &= ((u128)1 << 60) - 1; }
            o.raw(u64(a), k);
        }
    }
    static bool row(In& r, i128* v, size_t n) {
        for (size_t i = 0; i < n; i++) {
            const int L = r.raw(7);
            const bool neg = r.raw(1);
            if (L > 120) return false;
            u128 a = L ? 1 : 0;
            if (L > 1) {
                int k = L - 1, up = 0;
                if (L > 53 && r.raw(1)) { up = L - 53; k = 52; }
                if (k > 60) { a = a << (k - 60) | r.raw(k - 60); k = 60; }
                a = (a << k | r.raw(k)) << up;
            }
            v[i] = !a && neg ? MINUS0 : neg ? -(i128)a : (i128)a;
        }
        return true;
    }
    static Ints turned(const i128* v, size_t n) { Ints w(v, v + n); for (i128& x : w) x = x == MINUS0 ? 0 : x == 0 ? 0 : -x; return w; }   // the row with the other sign
    bool shorten(const string& t, string& bare, string& blob) const {
        const Again* a = find(t);
        if (!a || t.find('%') != string::npos) return false;
        std::map<string, string> M;
        for (size_t k = 0; k < a->rows.size(); k++) for (size_t i = 0; i * a->nc[k] < a->rows[k].size(); i++) for (int s = 0; s < 2; s++) {
            const i128* v = &a->rows[k][i * a->nc[k]];
            M.emplace(Again::number(s ? turned(v, a->nc[k]).data() : v, a->nc[k], a->wd[k], 'd'), "%" + std::to_string(k) + "," + std::to_string(i) + "," + (s ? "-" : "+") + "%");
        }
        bare.clear(); blob.clear();
        Out o;
        size_t p = 0, found = 0;
        while (p < t.size()) {
            size_t q = p;
            while (q < t.size() && !isdigit((u8)t[q])) q++;
            bare.append(t, p, q - p);
            p = q;
            while (q < t.size() && isdigit((u8)t[q])) q++;
            if (q - p >= 60 && (q == t.size() || !isalpha((u8)t[q])) && (p == 0 || (!isalpha((u8)t[p - 1]) && t[p - 1] != '_'))) {
                const string x = t.substr(p, q - p);
                auto it = M.find(x);
                if (it != M.end()) { bare += it->second; found++; p = q; continue; }
                const size_t n = size_t(double(q - p) * 3.321928094887363 / 96) + 1;   // fields of 96 bits
                Ints v(n);
                const char* b = x.data();
                char kind;
                if (n < 4000 && read_fields(b, x.data() + x.size(), n, v.data(), kind, 96) && b == x.data() + x.size() && Again::number(v.data(), n, 96, 'd') == x) { row(o, v.data(), n); bare += "%" + std::to_string(n) + "%"; p = q; continue; }
            }
            bare.append(t, p, q - p);
            p = q;
        }
        o.end();
        blob.assign((char*)o.b.data(), o.b.size());
        return found > 0;
    }
    bool widen(const string& bare, const string& blob, string& t) const {
        const Again* a = find(bare);
        if (!a) return false;
        t.clear();
        In r((const u8*)blob.data(), (const u8*)blob.data() + blob.size());
        size_t p = 0;
        while (true) {
            const size_t q = bare.find('%', p), z = q == string::npos ? q : bare.find('%', q + 1);
            if (z == string::npos) { if (q != z) return false; break; }
            t.append(bare, p, q - p);
            int k = 0, i = 0, n = 0;
            char s = 0;
            const string x = bare.substr(q + 1, z - q - 1);
            if (sscanf(x.c_str(), "%d,%d,%c", &k, &i, &s) == 3) {
                if (k < 0 || size_t(k) >= a->rows.size() || i < 0 || size_t(i + 1) * a->nc[k] > a->rows[k].size() || (s != '+' && s != '-')) return false;
                const i128* v = &a->rows[k][size_t(i) * a->nc[k]];
                t += Again::number(s == '-' ? turned(v, a->nc[k]).data() : v, a->nc[k], a->wd[k], 'd');
            } else {
                if (sscanf(x.c_str(), "%d", &n) != 1 || n < 1 || n >= 4000) return false;
                Ints v(n);
                if (!row(r, v.data(), n)) return false;
                t += Again::number(v.data(), n, 96, 'd');
            }
            p = z + 1;
        }
        t.append(bare, p, string::npos);
        return true;
    }
};
// text -> text without the long numbers + packed cells; false = keep it as it is
static bool pack_text(const string& t, const std::map<string, Chart>& M, string& bare, string& blob, Stat* st, bool& refs, Again& again_) {
    again_ = Again();
    refs = false;
    bare.clear(); blob.clear();
    why = "no cell";
    size_t p = 0;
    int n = 0;
    bool ok = walk(t, M, false, [&](const Chart& c, Cell& e, size_t ca, size_t cz, size_t ya, size_t yz) {
        const size_t N = c.N, nc = order(e.DC + 3, e.DC).mono.size(), ny = order(e.DC + 3, e.DY).mono.size();
        Ints S(2 * N * nc + 2 * N * N * ny);
        vector<char> given(2 * N + 2 * N * N);
        string bc, by;
        if (!numbers(t, ca, cz, 2 * N, nc, S.data(), given.data(), bc, e.wd)) { why = "form of cenSt"; return false; }
        if (e.w) {   // the inverse in short fields
            size_t p = t.find(' ', ya + 5);
            p = t.find(' ', p + 1) + 1;
            vector<u64> A, B;
            const size_t p0 = p;
            if (!hex_number(t, p, A) || t[p] != ' ' || !hex_number(t, ++p, B) || p != yz) { why = "form of the short fields"; return false; }
            e.sh.resize(2 * N * N);
            string again;
            vector<u64> A2(1), B2(1);
            for (size_t y = 0; y < 2 * N * N; y++) {
                e.sh[y] = bits_at(A, 8 * y, 8);
                if (e.sh[y] > 100) { why = "shift"; return false; }
                put_bits(A2, 8 * y, e.sh[y]);
                for (size_t i = 0; i < ny; i++) { const u64 f = bits_at(B, (y * ny + i) * e.w, e.w); S[2 * N * nc + y * ny + i] = f == 1 ? MINUS0 : (f & 1 ? -1 : 1) * ((i128)(f >> 1) << e.sh[y]); put_bits(B2, (y * ny + i) * e.w, f); }
            }
            hex_out(again, A2); again += ' '; hex_out(again, B2);
            if (t.compare(p0, yz - p0, again)) { why = "short fields more than the rows need"; return false; }
            by = t.substr(ya, p0 - ya) + "@";
        } else if (!numbers(t, ya, yz, 2 * N * N, ny, &S[2 * N * nc], &given[2 * N], by, e.wd)) { why = "form of ySt"; return false; }
        if (e.wd == 96 && !e.w && !t.compare(ca, cz - ca, cen_text(c, S, nc)) && !t.compare(ya, yz - ya, y_text(c, S, nc, ny))) { bc = by = "@"; std::fill(given.begin(), given.end(), 0); }   // the usual form: one sign for the whole list
        vector<u8> b, b2;
        bool some = pack_cell(c, e, 0, S, given, b, st);
        bool wide = true;
        for (double h : e.H) if (std::fmod(h, 2 * WIDE) != WIDE) wide = false;
        if (wide && pack_cell(c, e, 1, S, given, b2, nullptr) && (!some || b2.size() < b.size())) { b = b2; some = true; }
        if (!some) { if (st) st->failed++; why = "not computed: " + where; return false; }
        again_.add(S, N, nc, e.wd);
        put32(blob, b.size());
        blob.append((char*)b.data(), b.size());
        bare.append(t, p, ca - p); bare += bc; bare.append(t, cz, ya - cz); bare += by;
        p = yz;
        n++;
        return true;
    });
    bare.append(t, p, string::npos);
    if (ok && n) refs = again_.shorten(bare);
    return ok && n;
}
static bool open_text(const string& bare, const string& blob, const std::map<string, Chart>& M, string& t, bool refs, Again& again_) {
    again_ = Again();
    t.clear();
    size_t p = 0, k = 0;
    bool ok = walk(bare, M, true, [&](const Chart& c, Cell& e, size_t ca, size_t cz, size_t ya, size_t yz) {
        const size_t N = c.N;
        u32 n;
        if (k + 4 > blob.size()) return false;
        memcpy(&n, blob.data() + k, 4);
        k += 4;
        if (k + n > blob.size() || n < 3) return false;
        const int DC = (u8)blob[k + 1], DY = (u8)blob[k + 2];
        const size_t nc = order(DC + 3, DC).mono.size(), ny = order(DC + 3, DY).mono.size();
        Ints S;
        vector<char> given(2 * N + 2 * N * N, 0);
        const bool usual = bare[ca] == '@';
        if (!usual) {   // the short numbers stand in the text
            size_t q = 0;
            for (size_t i = ca; i < (e.w ? cz : yz); i = i + 1 == cz ? ya : i + 1) {
                if (bare[i] == '@' || bare[i] == '#' || bare[i] == '$') q++;
                else if (bare[i] >= '0' && bare[i] <= '9') { if (q >= given.size()) return false; given[q++] = 1; while (bare[i + 1] >= '0' && bare[i + 1] <= '9') i++; }
            }
            if (q != (e.w ? 2 * N : given.size())) return false;
        }
        if (!open_cell(c, e, (const u8*)blob.data() + k, (const u8*)blob.data() + k + n, S, given)) return false;
        k += n;
        again_.add(S, N, nc, e.wd);
        t.append(bare, p, ca - p);
        if (usual) { t += cen_text(c, S, nc); t.append(bare, cz, ya - cz); t += y_text(c, S, nc, ny); }
        else {
            size_t q = 0;
            auto fill = [&](size_t a, size_t z) {
                for (size_t i = a; i < z; i++) {
                    const char ch = bare[i];
                    const size_t len = q < 2 * N ? nc : ny, at = q < 2 * N ? q * nc : 2 * N * nc + (q - 2 * N) * ny;
                    if (ch == '@') { hex_fields(t, &S[at], len, e.wd); q++; }
                    else if (ch == '$') { hex_fields(t, &S[at], len, e.wd, "0x"); q++; }
                    else if (ch == '#') { decimal(t, &S[at], len, e.wd); q++; }
                    else { t += ch; if (ch >= '0' && ch <= '9' && !(bare[i + 1] >= '0' && bare[i + 1] <= '9')) q++; }
                }
            };
            fill(ca, cz); t.append(bare, cz, ya - cz);
            if (!e.w) fill(ya, yz);
            else {
                if (bare[yz - 1] != '@') return false;
                t.append(bare, ya, yz - 1 - ya);
                vector<u64> A(1), B(1);
                for (size_t y = 0; y < 2 * N * N; y++) {
                    put_bits(A, 8 * y, e.sh[y]);
                    for (size_t i = 0; i < ny; i++) { const i128 v = S[2 * N * nc + y * ny + i]; const u128 m = v < 0 ? -v : v; const u64 f = v == MINUS0 ? 1 : u64(m >> e.sh[y]) << 1 | (v < 0); if (f >> e.w) return false; put_bits(B, (y * ny + i) * e.w, f); }
                }
                hex_out(t, A); t += ' '; hex_out(t, B);
            }
        }
        p = yz;
        return true;
    });
    t.append(bare, p, string::npos);
    if (ok && refs && !again_.widen(t)) return false;
    return ok && k == blob.size();
}

// ---------------------------------------------------------------- reading and writing
static bool get(string& s) {
    u32 n;
    if (fread(&n, 4, 1, stdin) != 1) return false;
    s.resize(n);
    return n == 0 || fread(&s[0], 1, n, stdin) == n;
}
// packed cells travel as bytes of seven bits with the highest bit set: no byte of them can be read as a letter
static string seven(const string& s) {
    string o; o.reserve(s.size() * 8 / 7 + 2);
    u32 b = 0; int k = 0;
    for (u8 c : s) { b = b << 8 | c; k += 8; while (k >= 7) { k -= 7; o += char(128 | (b >> k & 127)); } b &= (1u << k) - 1; }
    if (k) o += char(128 | (b << (7 - k) & 127));
    return o;
}
static string eight(const string& s) {
    string o; o.reserve(s.size() * 7 / 8 + 1);
    u32 b = 0; int k = 0;
    for (u8 c : s) { b = b << 7 | (c & 127); k += 7; if (k >= 8) { k -= 8; o += char(b >> k & 255); } b &= (1u << k) - 1; }
    return o;   // what is left are less than eight bits of zeros
}
static void give(const string& s) { u32 n = s.size(); fwrite(&n, 4, 1, stdout); fwrite(s.data(), 1, n, stdout); }
static std::map<string, Chart> charts(const char* f) {
    std::map<string, Chart> M;
    FILE* h = fopen(f, "r");
    if (!h) { fprintf(stderr, "no file %s\n", f); exit(2); }
    string l;
    for (int ch; (ch = fgetc(h)) != EOF;) {
        if (ch != '\n') { l += (char)ch; continue; }
        std::istringstream s(l);
        string name, op;
        Chart c;
        int k;
        s >> name >> c.N >> k;
        for (int i = 0; i < k; i++) {   // c re im e | + a b | - a b | * a b | n a | k a re im
            s >> op;
            Ins t = {CST, 0, 0, 0, 0};
            double e = 0;
            if (op == "c") { s >> t.re >> t.im >> e; t.re = std::ldexp(t.re, -(int)e); t.im = std::ldexp(t.im, -(int)e); }
            else if (op == "n") { t.op = NEG; s >> t.a; }
            else if (op == "k") { t.op = KMUL; s >> t.a >> t.re >> t.im; }
            else { t.op = op == "+" ? ADD : op == "-" ? SUB : MUL; s >> t.a >> t.b; }
            c.p.push_back(t);
        }
        for (int i = 0; i < c.N; i++) { int o = -1; s >> o; c.out.push_back(o); }
        if (!s || c.N < 1) { fprintf(stderr, "a chart that cannot be read: %s\n", name.c_str()); exit(2); }
        c.ready();
        M[name] = c;
        l.clear();
    }
    fclose(h);
    return M;
}
int main(int n, char** a) {
    if (n != 3) { fprintf(stderr, "cells enc|dec|stat SYSTEMS\n"); return 2; }
    const string mode = a[1];
    auto M = charts(a[2]);
    string name, text, bare, blob, flag;
    long good = 0, asis = 0, bad = 0;
    Stat st;
    Before before;
    Again a1, a2;
    if (mode == "dec") while (get(name)) {
        if (!get(bare) || !get(blob) || !get(flag)) { fprintf(stderr, "the input ends in the middle\n"); return 1; }
        blob = eight(blob);
        if (flag == "0") text = bare;
        else if (flag == "3" ? !before.widen(bare, blob, text) : !open_text(bare, blob, M, text, flag == "2", a1)) { fprintf(stderr, "cannot be read: %s\n", name.c_str()); bad++; continue; }
        else if (flag != "3") before.add(name, a1);
        give(name); give(text);
        good++;
    }
    else while (get(name)) {
        if (!get(text)) { fprintf(stderr, "the input ends in the middle\n"); return 1; }
        string again;
        bool refs = false, ok = pack_text(text, M, bare, blob, mode == "stat" ? &st : nullptr, refs, a1), link = false;
        if (!ok && mode == "enc" && why == "no cell") ok = link = before.shorten(text, bare, blob);
        if (ok && mode == "enc") { ok = (link ? before.widen(bare, blob, again) : open_text(bare, blob, M, again, refs, a2)) && again == text; if (ok && !link) before.add(name, a1); if (!ok) { fprintf(stderr, "does not come back: %s\n", name.c_str()); bad++; } }
        (ok ? good : asis)++;
        if (!ok) fprintf(stderr, "as it is: %s: %s\n", name.c_str(), why.c_str());
        if (mode == "stat") continue;
        give(name); give(ok ? bare : text); give(ok ? seven(blob) : string()); give(!ok ? "0" : link ? "3" : refs ? "2" : "1");
    }
    fprintf(stderr, "%s: %ld right, %ld as they are, %ld faults\n", mode.c_str(), good, asis, bad);
    if (mode == "stat" && st.cells) {
        long k = st.n - st.zero;
        fprintf(stderr, "cells %ld, not computed %ld, numbers a cell %.0f, of them without any difference %.0f, bytes a cell %.0f, bits a number %.2f, kurtosis %.2f\n", st.cells, st.failed, double(st.n) / st.cells, double(st.zero) / st.cells, double(st.bytes) / st.cells, 8.0 * st.bytes / std::max(1L, k), st.sum4 / k / (st.sum2 / k * st.sum2 / k));
        for (auto& h : st.hist) fprintf(stderr, "%.1f:%.5f ", h.first / 2.0, double(h.second) / k);
        fprintf(stderr, "\n");
    }
    return bad ? 1 : 0;
}

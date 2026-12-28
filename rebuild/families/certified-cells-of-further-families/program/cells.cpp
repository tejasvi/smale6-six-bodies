// cells.cpp: the long numbers of certified cells, written small and written out again.
//
// A cell holds, for a box of three parameters, polynomials `cenSt` for the zero of a system with N complex unknowns and polynomials `ySt` for the inverse of its derivative.
// They are least-squares fits at Chebyshev nodes, computed once in double precision; the numbers are whole, in units of 2^-64.  This program computes the same fits anew from the
// box and a rough start for the zero, more exactly than double precision needs, and stores only the differences to the saved numbers.  All operations stand in a fixed order and
// are plain double operations (or sums of two doubles made of them), so every machine gives the same whole numbers.
//
//   cells enc CHARTS < RECORDS > OUT      a record: u32 length, name, u32 length, text ; out: name, text without the long numbers, the packed cells, one byte (1 = tested, 0 = the text as it is)
//   cells dec CHARTS < OUT > RECORDS
//   cells stat CHARTS < RECORDS           sizes and the form of the differences
// CHARTS: one system of equations a line: name, `#` and its check number, number N of unknowns, number of instructions, the instructions, the N outputs; or `name = other name`, the same system once more.
//         (Without `#..` the check number is worked out; `cells check CHARTS` prints it.) The values 0 .. N-1 are the unknowns, N .. N+2 the three parameters, every instruction adds one value:
//         `+ a b`, `- a b`, `* a b`, `n a` (minus a), `k a re im` (times a whole number), `c re im e` (the constant (re + i im) / 2^e).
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
    u32 id = 0;                     // a check number of its instructions
    void ready() {
        u64 h = 14695981039346656037ull;
        auto add = [&](const void* a, size_t n) { for (size_t i = 0; i < n; i++) h = (h ^ ((const u8*)a)[i]) * 1099511628211ull; };
        add(&N, 4);
        for (auto& t : p) { add(&t.op, 4); add(&t.a, 4); add(&t.b, 4); add(&t.re, 8); add(&t.im, 8); }
        for (int o : out) add(&o, 4);
        id = u32(h ^ h >> 32);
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
struct Cell {
    double p0[3], H[3];             // centre and half width of the box
    int DC, DY;                     // degrees of the polynomials for the zero and for the inverse
    vector<double> z;               // rough start for the zero, real and imaginary parts
    int wd = 96, shortw = 0;        // bits of a field in the text; bits of a short field of the inverse (0 = it is written in full)
    vector<std::pair<std::array<int, 3>, double>> par[3];   // curved boxes: each parameter as a polynomial in the three unit variables (empty = centre and half width)
};
static V parameter(const Cell& e, int b, const V* U) {   // at a point of the unit box
    if (e.par[b].empty()) return all(e.p0[b]) + all(e.H[b]) * U[b];
    D s = {all(0), all(0)};
    for (auto& q : e.par[b]) { D m = {all(q.second), all(0)}; for (int a = 0; a < 3; a++) for (int k = 0; k < q.first[a]; k++) m = times(m, U[a]); s = s + m; }
    return s.h;
}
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
    // for nearly singular derivatives: Q as sums of two doubles, Q + Y (1 - J Q) until the rest is small
    bool finer(C<D>* Q, double m) {
        double last = 1e300;
        for (int s = 0; s < 40; s++) {
            m = 0;
            for (int i = 0; i < N; i++) {
                const int o = c.out[i];
                for (int j = 0; j < N; j++) {
                    C<D> r = {{all(i == j), all(0)}, {all(0), all(0)}};
                    for (size_t k = 0; k < c.col[o].size(); k++) r = r - gd[c.at[o] + k] * Q[c.col[o][k] * N + j];
                    R[i * N + j] = r;
                    double b = std::max(biggest(r.re.h), biggest(r.im.h));
                    if (!(b <= m)) m = b;
                }
            }
            seen = m;
            if (!(m < 1)) return false;
            if (m < 1e-10 || (s > 3 && m > 0.7 * last)) return m < 1e-3;
            last = m;
            for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) {
                C<V> d = {all(0), all(0)};
                for (int k = 0; k < N; k++) d = d + Y[i * N + k] * C<V>{R[k * N + j].re.h, R[k * N + j].im.h};
                Q[i * N + j] = Q[i * N + j] + C<D>{{d.re, all(0)}, {d.im, all(0)}};
            }
        }
        return m < 1e-3;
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
            if (!(m < 0.9)) return false;
            const bool end = m < 1e-8 / N || (s > 0 && m > 0.1 * last);   // small, or as small as it gets with Y in double precision
            last = m;
            for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) {
                C<V> d = {all(0), all(0)};
                for (int k = 0; k < N; k++) d = d + Y[i * N + k] * C<V>{R[k * N + j].re.h, R[k * N + j].im.h};
                Q[i * N + j] = {two(Y[i * N + j].re, d.re), two(Y[i * N + j].im, d.im)};
            }
            if (end) return m < 1e-2 / N || finer(Q, m);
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
        for (int steps = 2; steps <= 128 && !there; steps *= 4) {   // from the centre to the points in two steps; where Newton's method does not follow, in 8, 32 or 128, with a new order of the rows at each
            for (int i = 0; i < N; i++) X[i] = {all(Zc[i].re.h[0]), all(Zc[i].im.h[0])};
            there = true;
            for (int h = 1; h <= steps && there; h++) {
                const double d = double(h) / steps;
                for (int b = 0; b < 3; b++) {
                    if (e.par[b].empty()) for (int k = 0; k < 8; k++) P[b][k] = e.p0[b] + e.H[b] * d * u[k][b];
                    else { V U[3] = {all(0), all(0), all(0)}; for (int a = 0; a < 3; a++) for (int k = 0; k < 8; k++) U[a][k] = d * u[k][a]; P[b] = parameter(e, b, U); }
                }
                if (steps > 2) s.piv.clear();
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
        for (int b = 0; b < 3; b++) P[b] = parameter(e, b, U);
        for (int i = 0; i < N; i++) {
            V w[2];
            for (int a = 0; a < 2; a++) {
                const vector<double>& k = K[2 * i + a];     // 1, u, v, w, u u, u v, u w, v v, v w, w w
                w[a] = k[0] + U[0] * (k[1] + k[4] * U[0] + k[5] * U[1] + k[6] * U[2]) + U[1] * (k[2] + k[7] * U[1] + k[8] * U[2]) + U[2] * (k[3] + k[9] * U[2]);
            }
            X[i] = {w[0], w[1]};
        }
        if (!s.newton(X.data(), P, 14, 1e-9)) return fail("nodes");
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
static Grid grid(double h, double l, int low = 0) {
    Grid g;
    int e = 0;
    std::frexp(h, &e);                       // 2^(e-1) <= |h| < 2^e
    g.k = h == 0 ? low : std::max(low, e - 1 + 12);
    i128 fine = (i128)std::nearbyint(std::ldexp(h, 68)) + (i128)std::nearbyint(std::ldexp(l, 68));  // in sixteenths of 2^-64
    i128 half = (i128)8 << g.k, u = fine + half;
    g.base = (u >> (g.k + 4)) << g.k;
    g.f = int(u >> g.k & 15);                // 0 .. 15: place of the number in the cell of its nearest grid point
    return g;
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
static double back(i128 v) { return std::ldexp((double)v, -64); }
static int rows(const Chart& c) { return 2 * c.N + 2 * c.N * c.N; }
struct Stat { long n = 0, zero = 0, cells = 0, failed = 0, bytes = 0, side = 0; double sum2 = 0, sum4 = 0; std::map<int, long> hist; };
// some texts give the box a little wider (2^-30 on every side) than the one of the fit: `slim` takes that off again
static const double WIDE = 1.0 / (1 << 30);
static Cell slim(Cell e, int w) { if (w) for (double& h : e.H) h -= WIDE; return e; }
// short fields: the shift that brings the largest number of a row to w - 1 bits
static int shift(const Fit& r, size_t at, size_t m, int w) {
    i128 big = 0;
    for (size_t i = 0; i < m; i++) { i128 v = (i128)std::nearbyint(std::ldexp(r.h[at + i], 64)) + (i128)std::nearbyint(std::ldexp(r.l[at + i], 64)); big = std::max(big, v < 0 ? -v : v); }
    int n = 0;
    while (n < 127 && big >> n) n++;
    return std::max(0, n - (w - 1));
}
// row q of the numbers: real or imaginary part of one entry of `cenSt` (first 2 N) or of `ySt`; given[q]: it stands in the text
static bool pack_cell(const Chart& c, Cell e, int wide, bool plain, const Ints& S, const vector<char>& given, const vector<u8>& sh, vector<u8>& b, Stat* st) {
    e = slim(e, wide);
    const int N = c.N;
    const Order &oc = order(e.DC + 3, e.DC), &oy = order(e.DC + 3, e.DY);
    const size_t nc = oc.mono.size(), ny = oy.mono.size();
    if (S.size() != 2 * N * nc + 2 * N * N * ny) return false;
    e.z.resize(2 * N);
    vector<float> z(2 * N);
    for (int i = 0; i < 2 * N; i++) e.z[i] = z[i] = (float)back(S[i * nc]);
    Fit r;
    b = {u8(wide | (plain ? 0 : 4)), (u8)e.DC, (u8)e.DY};
    if (!plain) { b.push_back(e.wd); b.push_back(e.shortw); b.insert(b.end(), (u8*)&c.id, (u8*)&c.id + 4); }
    if (compute(c, e, r)) b.insert(b.end(), (u8*)z.data(), (u8*)(z.data() + 2 * N));
    else {   // the start for the zero in double precision
        for (int i = 0; i < 2 * N; i++) e.z[i] = back(S[i * nc]);
        if (!compute(c, e, r)) return false;
        b[0] |= 2;
        b.insert(b.end(), (u8*)e.z.data(), (u8*)(e.z.data() + 2 * N));
    }
    Out o;
    int last = 24;
    for (int q = 0; q < rows(c); q++) {
        const bool cen = q < 2 * N;
        const Order& w = cen ? oc : oy;
        const size_t at = cen ? q * nc : 2 * N * nc + (q - 2 * N) * ny, m = w.mono.size();
        if (given[q]) continue;
        const bool brief = !cen && e.shortw;
        int low = 0;
        if (brief) {   // the shift of this row, mostly the one that the computed numbers call for
            low = sh[q - 2 * N];
            if (low == shift(r, at, m, e.shortw)) o.put(0, 255, 8); else { o.put(255, 1, 8); o.raw(low, 8); }
        }
        double s = 0;
        bool same = true;
        for (size_t i = 0; i < m; i++) {
            Grid g = grid(r.h[at + i], r.l[at + i], low);
            if (S[at + i] != g.base) same = false;
            double d = (double)(S[at + i] - (i128)std::nearbyint(std::ldexp(r.h[at + i], 64)) - (i128)std::nearbyint(std::ldexp(r.l[at + i], 64)));
            s += std::ldexp(d * d, -w.W[i]);
        }
        s /= m;
        int size = 0;
        if (!same) { while (size < 62 && s >= std::ldexp(1.4142135623730951, size)) size++; size++; }   // 1 .. 63, spread 2^((size - 1) / 2)
        // the class: 0 = no difference at all; else the step from the last one
        if (size == 0) o.put(0, brief ? 15 : 1, brief ? 4 : 2);
        else { int d = size - last, z = d >= 0 ? 2 * d : -2 * d - 1; if (brief) o.put(15, 1, 4); else o.put(1, 3, 2); if (z < 7) o.raw(z, 3); else { o.raw(7, 3); o.raw(size, 6); } last = size; }
        if (size) for (size_t i = 0; i < m; i++) send(o, grid(r.h[at + i], r.l[at + i], low), size - 1 + w.W[i], S[at + i]);
        if (st) {
            st->n += m;
            if (!size) st->zero += m;
            else for (size_t i = 0; i < m; i++) {
                double d = (double)(S[at + i] - (i128)std::nearbyint(std::ldexp(r.h[at + i], 64)) - (i128)std::nearbyint(std::ldexp(r.l[at + i], 64))), x = d / std::sqrt(std::ldexp(s, w.W[i]));
                st->sum2 += x * x; st->sum4 += x * x * x * x; st->hist[(int)std::floor(std::fabs(x) * 2)]++;
            }
        }
    }
    o.end();
    b.insert(b.end(), o.b.begin(), o.b.end());
    if (st) { st->cells++; st->bytes += b.size(); }
    return true;
}
static bool open_cell(const Chart& c, Cell e, const u8* p, const u8* z, Ints& S, vector<char>& given, vector<u8>& sh) {
    const int N = c.N;
    if (z - p < 8 * N + 3) return false;
    const bool fine = p[0] & 2, more = p[0] & 4;
    e = slim(e, p[0] & 1);
    e.DC = p[1]; e.DY = p[2];
    p += more ? 9 : 3;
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
    if (e.shortw) sh.assign(2 * N * N, 0);
    int last = 24;
    for (int q = 0; q < rows(c); q++) {
        const bool cen = q < 2 * N;
        const Order& w = cen ? oc : oy;
        const size_t at = cen ? q * nc : 2 * N * nc + (q - 2 * N) * ny, m = w.mono.size();
        if (given[q]) continue;
        const bool brief = !cen && e.shortw;
        int size = 0, low = 0;
        if (brief) { if (o.look(8) < 255) { o.take(0, 255, 8); low = shift(r, at, m, e.shortw); } else { o.take(255, 1, 8); low = o.raw(8); } sh[q - 2 * N] = low; }
        const u32 t = o.look(brief ? 4 : 2);
        if (t < (brief ? 15u : 1u)) o.take(0, brief ? 15 : 1, brief ? 4 : 2);
        else { if (brief) o.take(15, 1, 4); else o.take(1, 3, 2); int d = o.raw(3); if (d == 7) size = o.raw(6); else size = last + (d & 1 ? -(d + 1) / 2 : d / 2); last = size; }
        for (size_t i = 0; i < m; i++) { Grid g = grid(r.h[at + i], r.l[at + i], low); S[at + i] = size ? receive(o, g, size - 1 + w.W[i]) : g.base; }
    }
    return true;
}

// ---------------------------------------------------------------- the texts
// A list of numbers is written as ONE whole number: fields of `wd` bits, the lowest first, each 2 |v| + (1 if v is negative).
typedef vector<u32> Big;                // pieces of 32 bits, the lowest first
static u128 coded(i128 v) { return v < 0 ? (u128)(-v) << 1 | 1 : (u128)v << 1; }
static void bits_in(Big& w, size_t at, u128 f) {
    for (; f; f >>= 32, at += 32) {
        const u64 x = u64(u32(f)) << (at & 31);
        if (w.size() < (at >> 5) + 2) w.resize((at >> 5) + 2, 0);
        w[at >> 5] |= u32(x);
        w[(at >> 5) + 1] |= u32(x >> 32);
    }
}
static u128 bits_out(const Big& w, size_t at, int n) {
    u128 f = 0;
    for (int k = 0; k < n;) {
        const size_t i = (at + k) >> 5;
        const int s = (at + k) & 31, m = std::min(32 - s, n - k);
        u32 x = i < w.size() ? w[i] >> s : 0;
        if (m < 32) x &= (1u << m) - 1;
        f |= (u128)x << k;
        k += m;
    }
    return f;
}
static size_t bits_of(const Big& w) { for (size_t i = w.size(); i--;) if (w[i]) return 32 * i + 32 - __builtin_clz(w[i]); return 0; }
static Big joined(const i128* v, size_t n, int wd) { Big w; w.reserve(n * wd / 32 + 6); for (size_t i = 0; i < n; i++) if (v[i]) bits_in(w, i * wd, coded(v[i])); return w; }
static void hex_of(string& t, const Big& w) {
    static const char* H = "0123456789abcdef";
    bool first = true;
    for (size_t i = w.size(); i--;) for (int k = 28; k >= 0; k -= 4) { const int d = w[i] >> k & 15; if (first && !d) continue; first = false; t += H[d]; }
    if (first) t += "0";
}
static void decimal_of(string& t, const Big& b) {
    vector<u64> w(b.begin(), b.end()), d;
    while (true) {
        while (!w.empty() && !w.back()) w.pop_back();
        if (w.empty()) break;
        u64 r = 0;
        for (size_t i = w.size(); i--;) { r = r << 32 | w[i]; w[i] = r / 1000000000u; r %= 1000000000u; }
        d.push_back(r);
    }
    if (d.empty()) { t += "0"; return; }
    char s[16];
    for (size_t i = d.size(); i--;) { snprintf(s, sizeof s, i + 1 == d.size() ? "%llu" : "%09llu", (unsigned long long)d[i]); t += s; }
}
// a number of a list at p: its kind (@ = nat_lit 0x.., $ = 0x.., # = decimal, % = nat_lit decimal; s = short, it stays in the text) and its end
static bool token(const char*& p, const char* e, char& kind, Big& w) {
    static const char* NL = "nat_lit ";
    const bool nat = e - p > 8 && !memcmp(p, NL, 8);
    if (nat) p += 8;
    w.clear();
    if (e - p > 2 && p[0] == '0' && p[1] == 'x') {
        const char* a = p += 2;
        while (p < e && ((*p >= '0' && *p <= '9') || (*p >= 'a' && *p <= 'f'))) p++;
        if (p == a || (*a == '0' && p > a + 1)) return false;
        for (const char* z = p; z > a;) { const char* b = z - a > 8 ? z - 8 : a; u32 f = 0; for (const char* q = b; q < z; q++) f = f << 4 | u32(*q <= '9' ? *q - '0' : *q - 'a' + 10); w.push_back(f); z = b; }
        kind = p - a <= 16 ? 's' : nat ? '@' : '$';
    } else {
        const char* a = p;
        while (p < e && *p >= '0' && *p <= '9') p++;
        if (p == a || (*a == '0' && p > a + 1)) return false;
        for (const char* q = a; q < p;) {
            u64 f = 0, m = 1;
            for (int k = 0; k < 9 && q < p; k++) { f = f * 10 + (*q++ - '0'); m *= 10; }
            for (u32& x : w) { f += u64(x) * m; x = u32(f); f >>= 32; }
            if (f) w.push_back(u32(f));
        }
        kind = p - a <= 19 ? 's' : nat ? '%' : '#';
    }
    return true;
}
static void print_as(string& t, char kind, const Big& w) {
    if (kind == '@' || kind == '%') t += "nat_lit ";
    if (kind == '@' || kind == '$') { t += "0x"; hex_of(t, w); } else decimal_of(t, w);
}
static bool sign_char(char ch) { return ch == '@' || ch == '$' || ch == '#' || ch == '%'; }
static bool split(const Big& w, size_t n, int wd, i128* v) {   // the fields; false if the number is longer, or has a zero with a minus sign
    if (bits_of(w) > n * wd) return false;
    for (size_t i = 0; i < n; i++) { const u128 f = bits_out(w, i * wd, wd); if (f == 1) return false; const i128 m = (i128)(f >> 1); v[i] = f & 1 ? -m : m; }
    return true;
}
static string cen_text(const Chart& c, const Ints& S, size_t nc) {   // the usual form
    string t = "[[(";
    auto one = [&](size_t q) { const Big w = joined(&S[q * nc], nc, 96); if (bits_of(w)) print_as(t, '@', w); else t += "0"; };
    for (int i = 0; i < c.N; i++) { if (i) t += ")],\n  [("; one(2 * i); t += ", "; one(2 * i + 1); }
    return t + ")]]";
}
static string y_text(const Chart& c, const Ints& S, size_t nc, size_t ny) {
    const int N = c.N;
    string t = "[[[(";
    auto one = [&](size_t q) { const Big w = joined(&S[2 * N * nc + q * ny], ny, 96); if (bits_of(w)) print_as(t, '@', w); else t += "0"; };
    for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) {
        if (j) t += ")], [("; else if (i) t += ")]],\n  [[(";
        one(2 * (size_t(i) * N + j)); t += ", "; one(2 * (size_t(i) * N + j) + 1);
    }
    return t + ")]]]";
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
// a whole number in units of 2^-64: 123, (-123), nat_lit 0x.., -nat_lit 0x.., with or without brackets
static bool value(const string& s, size_t& k, double& x) {
    const bool par = s[k] == '(';
    if (par) k++;
    const bool neg = s[k] == '-';
    if (neg) k++;
    if (!s.compare(k, 8, "nat_lit ")) k += 8;
    const bool hex = s[k] == '0' && s[k + 1] == 'x';
    if (hex) k += 2;
    if (!(hex ? isxdigit((u8)s[k]) : isdigit((u8)s[k]))) return false;
    u128 v = 0;
    for (; hex ? isxdigit((u8)s[k]) : isdigit((u8)s[k]); k++) v = hex ? v << 4 | u128(s[k] <= '9' ? s[k] - '0' : (s[k] | 32) - 'a' + 10) : v * 10 + (s[k] - '0');
    if (par && s[k++] != ')') return false;
    x = back(neg ? -(i128)v : (i128)v);
    return true;
}
static bool box(const char* a, const char* z, Cell& e) {  // the list `pcs`: every parameter as a polynomial in the three unit variables; mostly centre and half width
    const string s = string(a, z) + "   ";
    size_t p = 0;
    bool curved = false;
    for (int b = 0; b < 3; b++) {
        e.p0[b] = 0; e.H[b] = 0;
        e.par[b].clear();
        const size_t q = b < 2 ? s.find("],", p) : s.size();
        if (q == string::npos) return false;
        while (true) {
            size_t k = s.find("((", p);
            if (k == string::npos || k >= q) break;
            int m[3], n = 0;
            double x;
            if (sscanf(s.c_str() + k, "((%d, %d, %d), %n", m, m + 1, m + 2, &n) != 3 || !n) return false;
            k += n;
            if (!value(s, k, x)) return false;
            e.par[b].push_back({{m[0], m[1], m[2]}, x});
            if (m[0] + m[1] + m[2] == 0) e.p0[b] = x;
            else if (m[0] + m[1] + m[2] == 1 && m[b] == 1) e.H[b] = x;
            else curved = true;
            p = k;
        }
        p = q + 2;
    }
    if (!curved) for (auto& t : e.par) t.clear();
    return true;
}
static string why;   // the reason why a text stays as it is
// the line of the cell behind its numbers: `D : Cell := ⟨K8, 72, .., fun b => [(c0), (c1), (c2)].getD b 0, fun b => [(h0), (h1), (h2)].getD b 0, ..`: bits of a field, box
static bool box_behind(const string& t, size_t from, Cell& e, bool want) {
    static const string L = " D : Cell := ", F = "fun b => [";
    size_t p = t.find(L, from), z = p == string::npos ? p : t.find('\n', p);
    if (z == string::npos) return false;
    size_t a = t.find(", ", p);
    if (a != string::npos && a < z && isdigit((u8)t[a + 2])) { int w = 0; for (a += 2; isdigit((u8)t[a]); a++) w = w * 10 + (t[a] - '0'); if (w >= 32 && w <= 120) e.wd = w; }
    if (!want) return true;
    for (int k = 0; k < 2; k++) {
        p = t.find(F, p);
        if (p == string::npos || p >= z) return false;
        p += F.size();
        for (int b = 0; b < 3; b++) { if (!value(t, p, (k ? e.H : e.p0)[b])) return false; if (b < 2) { if (t.compare(p, 2, ", ")) return false; p += 2; } }
    }
    for (auto& q : e.par) q.clear();
    return true;
}
// `(bx c0 h0 c1 h1 c2 h2)` behind the numbers
static bool box_in_order(const string& t, size_t from, size_t to, Cell& e) {
    size_t p = t.find("(bx ", from);
    if (p == string::npos || p > to) return false;
    p += 4;
    for (int b = 0; b < 3; b++) for (int k = 0; k < 2; k++) { if (!value(t, p, (k ? e.H : e.p0)[b])) return false; if (b < 2 || !k) { if (t[p] != ' ') return false; p++; } }
    for (auto& q : e.par) q.clear();
    return true;
}
// the end of a list that begins at a: behind its last bracket; of the packed form `unpY ..`: the end of the line
static size_t closing(const string& t, size_t a) {
    if (!t.compare(a, 5, "unpY ")) { const size_t z = t.find('\n', a); return z == string::npos ? t.size() : z; }
    int d = 0;
    for (size_t p = a; p < t.size(); p++) {
        if (t[p] == '[') d++;
        else if (t[p] == ']' && --d == 0) return p + 1;
        else if (!d) return p == a && t[p] == '@' ? a + 1 : string::npos;
    }
    return string::npos;
}
static bool long_number(const string& t, size_t a, size_t z) {   // is there a number of more than 19 digits, or a sign for one
    size_t n = 0;
    for (size_t p = a; p < z; p++) { if (sign_char(t[p])) return true; n = isxdigit((u8)t[p]) ? n + 1 : 0; if (n > 19) return true; }
    return false;
}
// the degree of a list out of its longest number, for texts that name the list of monomials instead of writing it
static int degree_by_size(const string& t, size_t a, size_t z, int wd) {
    size_t big = 0;
    const char *p = t.data() + a, *e = t.data() + z;
    while (p < e) {
        if (!(isdigit((u8)*p) || (*p == 'n' && e - p > 8 && !memcmp(p, "nat_lit ", 8)))) { p++; continue; }
        char k;
        Big w;
        if (!token(p, e, k, w)) return -1;
        big = std::max(big, (bits_of(w) + wd - 1) / wd);
    }
    for (int D = 0; D < 13; D++) if (size_t((D + 1) * (D + 2) * (D + 3) / 6) >= big) return D;
    return -1;
}
// ---- which system: by its name, or by its numbers (the constant terms of the centre are a zero of the right one)
struct Systems {
    // the lines of the file are kept as they are and read at the first use: a text needs one or two systems out of thousands
    std::map<string, string> line, second;              // name -> system; name -> another name of the same system
    std::map<u32, string> number;                       // check number of what a system says -> its name
    mutable std::map<string, std::unique_ptr<Chart>> M;
    mutable std::map<int, vector<const Chart*>> N;      // by the number of unknowns, filled when a system has to be found by its numbers
    const Chart* last = nullptr;
    static void read(const string& l, const string& name, Chart& c) {
        std::istringstream s(l);
        string op;
        int k;
        s >> c.N >> k;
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
    }
    const Chart* named(const string& w) const {
        auto a = second.find(w);
        const string& n = a == second.end() ? w : a->second;
        auto m = M.find(n);
        if (m != M.end()) return m->second.get();
        auto l = line.find(n);
        if (l == line.end()) return nullptr;
        std::unique_ptr<Chart> c(new Chart);
        read(l->second, n, *c);
        return (M[n] = std::move(c)).get();
    }
    const Chart* numbered(u32 h) const { auto i = number.find(h); return i == number.end() ? nullptr : named(i->second); }
    const vector<const Chart*>& with(int n) const {
        if (N.empty()) for (auto& l : line) { const Chart* c = named(l.first); N[c->N].push_back(c); }
        return N[n];
    }
};
static double residual(const Chart& c, const Cell& e, const double* z) {   // largest value of the equations at the zero z over the centre of the box
    static thread_local vector<C<V>> v, g;
    v.resize(c.N + 3 + c.p.size());
    g.resize(1);
    for (int i = 0; i < c.N; i++) v[i] = {all(z[2 * i]), all(z[2 * i + 1])};
    for (int b = 0; b < 3; b++) v[c.N + b] = {all(e.p0[b]), all(0)};
    run(c, v.data(), g.data(), false);
    double m = 0;
    for (int o : c.out) m = std::max(m, std::max(biggest(v[o].re), biggest(v[o].im)));
    return m == m ? m : 1e300;
}
static const Chart* by_numbers(Systems& Q, const Chart* c, const Cell& e, const double* z, int N) {
    const double ok = 1e-4;
    if (c && c->N == N && residual(*c, e, z) < ok) return c;
    if (Q.last && Q.last->N == N && residual(*Q.last, e, z) < ok) return Q.last;
    const Chart* b = nullptr;
    double m = ok;
    for (const Chart* s : Q.with(N)) { const double r = residual(*s, e, z); if (r < m) { m = r; b = s; } }
    if (b) Q.last = b;
    return b ? b : c && c->N == N ? c : nullptr;
}
// the system out of a name `X.body` or `X.prog2` behind the numbers of a cell, but before the next cell
static size_t next_cell(const string& t, size_t from) { return std::min(t.find("def cen", from), t.find("\n  cenSt := ", from)); }
static const Chart* system_behind(const Systems& Q, const string& t, size_t from) {
    const size_t n = next_cell(t, from);
    for (const char* tail : {".body", ".prog2"}) {
        size_t p = t.find(tail, from);
        if (p == string::npos || (n != string::npos && n < p)) continue;
        size_t a = p;
        while (a > from && (isalnum((u8)t[a - 1]) || t[a - 1] == '.' || t[a - 1] == '_')) a--;
        string w = t.substr(a, p - a);
        if (const Chart* c = Q.named(w)) return c;
        const size_t k = w.rfind("Cse");
        if (k != string::npos) if (const Chart* c = Q.named(string(w).replace(k, 3, "Ch"))) return c;
    }
    return nullptr;
}
static bool numbered(const string& w, const char* head) {   // the head and then only digits
    const size_t n = strlen(head);
    if (w.size() <= n || w.compare(0, n, head)) return false;
    for (size_t i = n; i < w.size(); i++) if (!isdigit((u8)w[i])) return false;
    return true;
}
static bool triple(const string& t, size_t p, double* v) {   // `(a, b, c)`
    if (t[p++] != '(') return false;
    for (int b = 0; b < 3; b++) { if (!value(t, p, v[b])) return false; if (t.compare(p, b < 2 ? 2 : 1, b < 2 ? ", " : ")")) return false; p += 2; }
    return true;
}
// one cell of a text: its system as far as the names say, its box, where its two lists begin and end
struct Site { const Chart* c; Cell e; size_t ca, cz, ya, yz; };
// goes through a text and calls f for every cell; `packed` = the long numbers are out already
template <class F> static bool walk(const string& t, const Systems& Q, bool packed, F f) {
    Site s;
    s.c = nullptr;
    s.e.DC = s.e.DY = -1;
    s.cz = 0;
    bool have = false, mid = false, half = false;
    for (size_t p = 0; p < t.size();) {
        size_t q = t.find('\n', p);
        if (q == string::npos) q = t.size();
        size_t k = p;
        if (!t.compare(p, 5, "open ")) {   // the system is the one of the names behind `open` that stands in the list
            for (size_t m, i = p + 5; i < q; i = m + 1) { m = std::min(q, t.find(' ', i)); if (const Chart* c = Q.named(t.substr(i, m - i))) s.c = c; }
            p = q + 1;
            continue;
        }
        if (!t.compare(k, 14, "noncomputable ")) k += 14;
        const bool def = !t.compare(k, 4, "def "), field = !def && !t.compare(k, 2, "  ") && isalpha((u8)t[k + 2]);
        if (!def && !field) { p = q + 1; continue; }
        k += def ? 4 : 2;
        size_t a = t.find(" := ", k);
        const size_t w1 = t.find(' ', k);
        if (a == string::npos || a >= q || w1 > a || (field && w1 != a)) { p = q + 1; continue; }
        string w = t.substr(k, w1 - k);
        a += 4;
        if (def) {   // other names of the same things
            if (numbered(w, "cen") && t[a] == '[') w = "cenSt";
            else if (numbered(w, "y") && t[a] == '[') w = "ySt";
            else if ((w == "cx" || numbered(w, "c")) && triple(t, a, s.e.p0)) { half = false; mid = true; }
            else if ((w == "hx" || numbered(w, "h")) && triple(t, a, s.e.H)) half = true;
            if (mid && half) { have = true; mid = half = false; for (auto& r : s.e.par) r.clear(); }
        } else if (w == "tsP") w = "ts6";
        else if (w == "tsL") w = "tsY";
        if (w == "wd" && isdigit((u8)t[a])) s.e.wd = atoi(t.c_str() + a);
        else if (w == "ts6" || w == "tsY") {
            int& d = w == "ts6" ? s.e.DC : s.e.DY;
            d = !t.compare(a, 6, "monos ") && isdigit((u8)t[a + 6]) ? atoi(t.c_str() + a + 6) : t[a] == '[' ? degree(t, t.data() + a, t.data() + closing(t, a)) : -1;
        } else if (w == "pcs" || w == "cenSt" || w == "ySt") {
            const size_t z = closing(t, a);
            if (z == string::npos) {   // only named: the cell of another text
                if (w == "ySt") { s.cz = 0; have = false; }
                p = q + 1;
                continue;
            }
            if (w == "pcs") have = box(t.data() + a, t.data() + z, s.e);
            else if (w == "cenSt") { s.ca = a; s.cz = z; }
            else if (s.cz) {
                s.ya = a; s.yz = z;
                const size_t n = next_cell(t, z);
                const Cell keep = s.e;
                box_behind(t, z, s.e, !have) && (have = true);
                if (!have) have = box_in_order(t, z, n, s.e);
                if (const Chart* c = system_behind(Q, t, z)) s.c = c;
                if (!f(s, have)) return false;
                s.e = keep;
                s.cz = 0;
                have = false;
            }
            q = std::max(q, z);
            if (q < t.size() && t[q] != '\n') q = t.find('\n', q);
            if (q == string::npos) q = t.size();
        }
        p = q + 1;
    }
    return true;
}
static size_t count_numbers(const string& t, size_t a, size_t z) {
    size_t n = 0;
    for (size_t p = a; p < z;) {
        if (sign_char(t[p])) { n++; p++; }
        else if (isdigit((u8)t[p])) { n++; while (p < z && isalnum((u8)t[p])) p++; }
        else p++;
    }
    return n;
}
// the numbers of a list of pairs, in their order; what stands between them goes to `bare`, with a sign in place of every long number
static bool numbers(const string& t, size_t a, size_t z, size_t rows, size_t n, int wd, i128* v, char* given, string& bare) {
    const char *p = t.data() + a, *e = t.data() + z;
    size_t q = 0;
    Big w;
    while (p < e) {
        if (isdigit((u8)*p) || (*p == 'n' && e - p > 8 && !memcmp(p, "nat_lit ", 8))) {
            if (q == rows) return false;
            char k;
            const char* b = p;
            if (!token(p, e, k, w) || !split(w, n, wd, v + q * n)) return false;
            given[q++] = k == 's';
            if (k == 's') bare.append(b, p - b); else bare += k;
        } else if (sign_char(*p)) return false;
        else bare += *p++;
    }
    return q == rows;
}
// the packed form of the inverse: `unpY WD W SH F`: SH = one shift of 8 bits for each of the 2 N^2 polynomials, F = short fields of W bits; a value is its short field times 2^shift
static bool short_fields(const string& t, size_t a, size_t z, size_t rows, size_t n, Cell& e, i128* v, vector<u8>& sh, string& bare) {
    int wd = 0, w = 0, m = 0;
    if (sscanf(t.c_str() + a, "unpY %d %d %n", &wd, &w, &m) != 2 || !m || w < 4 || w > 60) return false;
    const char *p = t.data() + a + m, *q = t.data() + z;
    Big A, B;
    char ka, kb;
    if (!token(p, q, ka, A) || p >= q || *p != ' ') return false;
    p++;
    if (!token(p, q, kb, B) || p != q || ka == 's' || kb == 's' || bits_of(A) > 8 * rows || bits_of(B) > rows * n * w) return false;
    e.shortw = w;
    sh.resize(rows);
    for (size_t r = 0; r < rows; r++) {
        sh[r] = u8(bits_out(A, 8 * r, 8));
        for (size_t i = 0; i < n; i++) { const u128 f = bits_out(B, (r * n + i) * w, w); if (f == 1) return false; const i128 x = (i128)(f >> 1) << sh[r]; v[r * n + i] = f & 1 ? -x : x; }
    }
    bare = t.substr(a, m) + ka + " " + kb;
    return true;
}
static void short_text(string& t, const string& bare, const Cell& e, size_t rows, size_t n, const i128* v, const vector<u8>& sh) {
    Big A, B;
    for (size_t r = 0; r < rows; r++) {
        bits_in(A, 8 * r, sh[r]);
        for (size_t i = 0; i < n; i++) { const i128 x = v[r * n + i]; const u128 f = (u128)(x < 0 ? -x : x) >> sh[r]; bits_in(B, (r * n + i) * e.shortw, f << 1 | (x < 0)); }
    }
    for (size_t i = 0; i < bare.size(); i++) if (sign_char(bare[i])) { print_as(t, bare[i], i + 1 < bare.size() ? A : B); } else t += bare[i];
}
static void put32(string& o, u32 n) { o.append((char*)&n, 4); }
// packed cells are written in bytes of seven bits with the highest bit set, so that no letters appear in them by chance
static string seven(const string& b) {
    string o;
    u32 v = 0;
    int n = 0;
    for (u8 x : b) { v = v << 8 | x; n += 8; while (n >= 7) { n -= 7; o += char(128 | (v >> n & 127)); } }
    if (n) o += char(128 | (v << (7 - n) & 127));
    return o;
}
static string eight(const string& b) {
    string o;
    u32 v = 0;
    int n = 0;
    for (u8 x : b) { v = v << 7 | (x & 127); n += 7; if (n >= 8) { n -= 8; o += char(v >> n & 255); } }
    return o;
}
// text -> text without the long numbers + packed cells; false = keep it as it is. A cell that cannot be packed stays in the text, the others go out all the same.
static bool pack_text(const string& t, Systems& Q, string& bare, string& blob, Stat* st) {
    bare.clear(); blob.clear();
    why = "no cell";
    size_t p = 0;
    int n = 0;
    const bool ok = walk(t, Q, false, [&](Site& s, bool have) {
        const size_t ca = s.ca, cz = s.cz, ya = s.ya, yz = s.yz;
        Cell e = s.e;
        auto no = [&](const string& w) { why = w; return true; };
        if (!long_number(t, ca, cz)) return true;               // nothing to gain
        if (!have) return no("box");
        const bool shortform = !t.compare(ya, 5, "unpY ");
        const size_t rc = count_numbers(t, ca, cz), N = rc / 2, ry = shortform ? 2 * N * N : count_numbers(t, ya, yz);
        if (rc % 2 || !N || ry != 2 * N * N) return no("another number of entries");
        if (e.DC < 0) e.DC = degree_by_size(t, ca, cz, e.wd);
        if (e.DY < 0) e.DY = shortform ? 3 : degree_by_size(t, ya, yz, e.wd);
        if (e.DC < 0 || e.DY < 0 || e.DY > e.DC) return no("order");
        const size_t nc = order(e.DC + 3, e.DC).mono.size(), ny = order(e.DC + 3, e.DY).mono.size();
        Ints S(2 * N * nc + 2 * N * N * ny);
        vector<char> given(2 * N + 2 * N * N, 0);
        vector<u8> sh;
        string bc, by;
        if (!numbers(t, ca, cz, 2 * N, nc, e.wd, S.data(), given.data(), bc)) return no("form of cenSt");
        if (shortform ? !short_fields(t, ya, yz, ry, ny, e, &S[2 * N * nc], sh, by) : !numbers(t, ya, yz, ry, ny, e.wd, &S[2 * N * nc], &given[2 * N], by)) return no("form of ySt");
        vector<double> z(2 * N);
        for (size_t i = 0; i < 2 * N; i++) z[i] = back(S[i * nc]);
        const Chart* c = by_numbers(Q, s.c, e, z.data(), N);
        if (!c) return no("system not in the list");
        if (e.wd == 96 && !shortform && !t.compare(ca, cz - ca, cen_text(*c, S, nc)) && !t.compare(ya, yz - ya, y_text(*c, S, nc, ny))) { bc = by = "@"; std::fill(given.begin(), given.end(), 0); }   // the usual form: one sign for the whole list
        const bool plain = c == s.c && e.wd == 96 && !shortform;
        vector<u8> b, b2;
        bool some = pack_cell(*c, e, 0, plain, S, given, sh, b, st), wide = e.par[0].empty() && e.par[1].empty() && e.par[2].empty();
        for (double h : e.H) if (std::fmod(h, 2 * WIDE) != WIDE) wide = false;
        if (wide && pack_cell(*c, e, 1, plain, S, given, sh, b2, nullptr) && (!some || b2.size() < b.size())) { b = b2; some = true; }
        if (!some) { if (st) st->failed++; return no("not computed: " + where); }
        put32(blob, b.size());
        blob.append((char*)b.data(), b.size());
        bare.append(t, p, ca - p); bare += bc; bare.append(t, cz, ya - cz); bare += by;
        p = yz;
        n++;
        return true;
    });
    bare.append(t, p, string::npos);
    blob = seven(blob);
    return ok && n;
}
static bool open_text(const string& bare, const string& cells, const Systems& Q, string& t) {
    const string blob = eight(cells);
    t.clear();
    size_t p = 0, k = 0;
    const bool ok = walk(bare, Q, true, [&](Site& s, bool have) {
        const size_t ca = s.ca, cz = s.cz, ya = s.ya, yz = s.yz;
        bool any = false;
        for (size_t i = ca; i < cz; i++) any |= sign_char(bare[i]);
        if (!any) return true;                                   // stands whole in the text
        u32 n;
        if (k + 4 > blob.size()) return false;
        memcpy(&n, blob.data() + k, 4);
        k += 4;
        if (k + n > blob.size() || n < 3) return false;
        const u8 *a = (const u8*)blob.data() + k, *b = a + n;
        Cell e = s.e;
        const Chart* c = s.c;
        if (*a & 4) { u32 h; if (n < 9) return false; memcpy(&h, a + 5, 4); c = Q.numbered(h); e.wd = a[3]; e.shortw = a[4]; }
        else e.wd = 96;
        if (!c || !have) return false;
        const size_t N = c->N, nc = order(a[1] + 3, a[1]).mono.size(), ny = order(a[1] + 3, a[2]).mono.size();
        Ints S;
        vector<char> given(2 * N + 2 * N * N, 0);
        vector<u8> sh;
        const bool usual = bare[ca] == '@';
        const auto mark = [&](size_t i, size_t z, size_t q) {    // the short numbers stand in the text
            while (i < z) {
                if (sign_char(bare[i])) { q++; i++; }
                else if (isdigit((u8)bare[i])) { if (q >= given.size()) return size_t(-1); given[q++] = 1; while (i < z && isalnum((u8)bare[i])) i++; }
                else i++;
            }
            return q;
        };
        if (!usual && (mark(ca, cz, 0) != 2 * N || (!e.shortw && mark(ya, yz, 2 * N) != given.size()))) return false;
        if (!open_cell(*c, e, a, b, S, given, sh)) return false;
        k += n;
        t.append(bare, p, ca - p);
        if (usual) { t += cen_text(*c, S, nc); t.append(bare, cz, ya - cz); t += y_text(*c, S, nc, ny); }
        else {
            const auto fill = [&](size_t i, size_t z, size_t q) {
                while (i < z) {
                    const size_t len = q < 2 * N ? nc : ny, at = q < 2 * N ? q * nc : 2 * N * nc + (q - 2 * N) * ny;
                    if (sign_char(bare[i])) { print_as(t, bare[i], joined(&S[at], len, e.wd)); q++; i++; }
                    else if (isdigit((u8)bare[i])) { q++; while (i < z && isalnum((u8)bare[i])) t += bare[i++]; }
                    else t += bare[i++];
                }
            };
            fill(ca, cz, 0); t.append(bare, cz, ya - cz);
            if (e.shortw) short_text(t, bare.substr(ya, yz - ya), e, 2 * N * N, ny, &S[2 * N * nc], sh); else fill(ya, yz, 2 * N);
        }
        p = yz;
        return true;
    });
    t.append(bare, p, string::npos);
    return ok && k == blob.size();
}

// ---------------------------------------------------------------- reading and writing
static bool get(string& s) {
    u32 n;
    if (fread(&n, 4, 1, stdin) != 1) return false;
    s.resize(n);
    return n == 0 || fread(&s[0], 1, n, stdin) == n;
}
static void give(const string& s) { u32 n = s.size(); fwrite(&n, 4, 1, stdout); fwrite(s.data(), 1, n, stdout); }
static void charts(const char* f, Systems& Q) {   // lines `name #check N k ..`, `name N k ..` (the check number is worked out), `name = other name`
    FILE* h = fopen(f, "r");
    if (!h) { fprintf(stderr, "no file %s\n", f); exit(2); }
    string l;
    char b[1 << 16];
    while (fgets(b, sizeof b, h)) {
        l += b;
        if (l.back() != '\n') continue;
        l.pop_back();
        const size_t p = l.find(' ');
        if (p == string::npos) { fprintf(stderr, "a chart that cannot be read: %s\n", l.c_str()); exit(2); }
        const string name = l.substr(0, p);
        if (!l.compare(p + 1, 2, "= ")) Q.second[name] = l.substr(p + 3);
        else if (l[p + 1] == '#') {
            const size_t q = l.find(' ', p + 1);
            Q.number[(u32)strtoul(l.c_str() + p + 2, nullptr, 10)] = name;
            Q.line[name] = l.substr(q + 1);
        } else {
            Q.line[name] = l.substr(p + 1);
            const u32 c = Q.named(name)->id;
            if (!Q.number.count(c)) Q.number[c] = name;
        }
        l.clear();
    }
    fclose(h);
}
int main(int n, char** a) {
    if (n != 3) { fprintf(stderr, "cells enc|dec|stat|check CHARTS\n"); return 2; }
    const string mode = a[1];
    Systems Q;
    charts(a[2], Q);
    if (mode == "check") { for (auto& x : Q.number) printf("%s\t%u\n", x.second.c_str(), x.first); return 0; }
    string name, text, bare, blob, flag;
    long good = 0, asis = 0, bad = 0;
    Stat st;
    if (mode == "dec") while (get(name)) {
        if (!get(bare) || !get(blob) || !get(flag)) { fprintf(stderr, "the input ends in the middle\n"); return 1; }
        if (flag == string(1, '\0')) text = bare;
        else if (!open_text(bare, blob, Q, text)) { fprintf(stderr, "cannot be read: %s\n", name.c_str()); bad++; continue; }
        give(name); give(text);
        good++;
    }
    else while (get(name)) {
        if (!get(text)) { fprintf(stderr, "the input ends in the middle\n"); return 1; }
        string again;
        bool ok = pack_text(text, Q, bare, blob, mode == "stat" ? &st : nullptr);
        if (ok && mode == "enc") { ok = open_text(bare, blob, Q, again) && again == text; if (!ok) { fprintf(stderr, "does not come back: %s\n", name.c_str()); bad++; } }
        (ok ? good : asis)++;
        if (!ok && mode == "stat") fprintf(stderr, "as it is: %s: %s\n", name.c_str(), why.c_str());
        if (mode == "stat") continue;
        give(name); give(ok ? bare : text); give(ok ? blob : string()); give(string(1, ok ? '\1' : '\0'));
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
